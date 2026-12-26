/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Fintype.ScopedTensor
public import CslibFrontier.Logics.Propositional.CSP.FactorTable
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Variable elimination in a supplied order over explicit factor tables

This module implements pure bucket (variable) elimination in an arbitrary supplied order
`order : List V` over explicit `FactorTable R V` tables, together with intermediate-scope width,
bucket-count, and peak live-table size bounds expressed in terms of the actual intermediate scopes
and live tables produced along `order`. Machine-level Word-RAM running-time bounds over
materialized radix-indexed factor tables live in
`CslibFrontier.Algorithms.WordRAM.VariableElimination`.

An elimination state `ElimState R V` records an accumulated scalar factor `scalar : R` (for
eliminated isolated variables), the current list of live factor tables `live`, and the list of
variables `remaining` not yet summed out. Eliminating a variable `x ∈ remaining` partitions
`live` into `bucket := live.filter (x ∈ ·.scope)` and `rest := live.filter (x ∉ ·.scope)`. If
`bucket` is empty (an isolated variable), `scalar` is multiplied by `(d : R)` with zero new
tables; otherwise a new table on `outScope := (bucket.flatMap scope).dedup.filter (· != x)` is
materialized by summing over `0, ..., d - 1` the product of `bucket`, replacing `bucket` in
`live`.

## Main definitions

* `Cslib.Algorithms.Lean.CSP.ElimState`: live tables, scalar accumulator, and uneliminated
  variables.
* `Cslib.Algorithms.Lean.CSP.ElimStepStats`: exact intermediate-scope and live-table statistics for
  one elimination step.
* `Cslib.Algorithms.Lean.CSP.elimVar`, `Cslib.Algorithms.Lean.CSP.eliminateOrder`: pure variable
  elimination along `order : List V`.
* `Cslib.Algorithms.Lean.CSP.traceOrder`, `Cslib.Algorithms.Lean.CSP.maxJointScopeLen`,
  `Cslib.Algorithms.Lean.CSP.maxOutScopeLen`, `Cslib.Algorithms.Lean.CSP.peakLiveEntries`:
  exact intermediate-scope width and peak live-table memory metrics along `order`.

## Main results

* `Cslib.Algorithms.Lean.CSP.weightOn_eliminateOrder`: pointwise partial contraction after
  any prefix of the supplied order.
* `Cslib.Algorithms.Lean.CSP.eval_elimVar`,
  `Cslib.Algorithms.Lean.CSP.eval_eliminateOrder`,
  `Cslib.Algorithms.Lean.CSP.result_eliminateOrder_ofCSP`: invariance of the contracted value
  for arbitrary elimination orders `order`, matching `CSP.partitionFunctionOn` /
  `CSP.partitionFunction`.
* `Cslib.Algorithms.Lean.CSP.sum_bucketFactors_le`,
  `Cslib.Algorithms.Lean.CSP.totalArithOps_le_of_intermediate`: amortized bucket-count invariant
  and scalar operation bounds in terms of the actual intermediate scopes.
* `Cslib.Algorithms.Lean.CSP.liveLength_eliminateOrder_le`,
  `Cslib.Algorithms.Lean.CSP.peakLiveEntries_le`: live table count never increases and peak
  live-table entry count is bounded by
  `init.live.length * max maxInitEntries (d ^ maxOutScopeLen)`.
-/

public section

namespace Cslib.Algorithms.Lean.CSP

open Cslib.Logic.PL Cslib.Logic.PL.CSP

/-! ### Elimination state and intermediate-scope statistics -/

section Definitions

variable {R V : Type*}

/-- State of variable elimination: accumulated scalar from isolated variables, current list of
live factor tables, and variables still to be summed out. -/
structure ElimState (R V : Type*) where
  /-- Scalar contribution from isolated variables eliminated so far. -/
  scalar : R
  /-- Currently active factor tables. -/
  live : List (FactorTable R V)
  /-- Variables not yet eliminated. -/
  remaining : List V
  deriving DecidableEq, Repr

/-- Intermediate-scope and live-memory statistics recorded at a single elimination step. -/
structure ElimStepStats where
  /-- Number of live factors participating in this variable's bucket. -/
  bucketFactors : ℕ
  /-- Distinct variables in the joint intermediate bucket scope (0 if inactive/isolated). -/
  jointScopeVars : ℕ
  /-- Distinct variables in the produced table's scope (`jointScopeVars - 1` if active). -/
  outScopeVars : ℕ
  /-- Number of live factors after the step. -/
  liveFactorsAfter : ℕ
  /-- Total stored entries across all live tables after the step. -/
  liveEntriesAfter : ℕ
  /-- Number of scalar arithmetic operations (multiplications and additions) performed at step. -/
  arithOps : ℕ
  deriving DecidableEq, Repr

/-- Evaluate a list of base-`d` digits aligned with a variable list into an assignment `V → ℕ`
(defaulting to `0` outside bounds). -/
@[expose] def assignScope [DecidableEq V] : List V → List ℕ → V → ℕ
  | [], _, _ => 0
  | _, [], _ => 0
  | u :: us, k :: ks, v => if v = u then k else assignScope us ks v

/-- Total number of stored entries across all live tables. -/
@[expose] def liveEntries (live : List (FactorTable R V)) : ℕ :=
  (live.map fun f => f.entries.size).sum

/-- Maximum single-table entry count in `live`. -/
@[expose] def maxTableEntries (live : List (FactorTable R V)) : ℕ :=
  (live.map fun f => f.entries.size).foldl max 0

/-- Maximum factor scope length in `live`. -/
@[expose] def maxScopeLen (live : List (FactorTable R V)) : ℕ :=
  (live.map fun f => f.scope.length).foldl max 0

/-- Initial elimination state for a factor list over a declared variable list. -/
@[expose] def ElimState.ofFactors [One R] (factors : List (FactorTable R V))
    (declared : List V) : ElimState R V :=
  { scalar := 1, live := factors, remaining := declared }

/-- Contracted value represented by an `ElimState`: `scalar * contractionOn d live remaining`. -/
@[expose] def ElimState.eval [Semiring R] [DecidableEq V] (d : ℕ) (s : ElimState R V) : R :=
  s.scalar * FactorTable.contractionOn d s.live s.remaining.toFinset

/-- Scalar product of a state once all variables have been eliminated. -/
@[expose] def ElimState.result [Monoid R] [Zero R] (s : ElimState R V) : R :=
  s.scalar * (s.live.map fun f => f.entries.getD 0 0).prod

/-- Joint deduplicated scope of the factors in a bucket. -/
@[expose] def bucketJointScope [DecidableEq V] (bucket : List (FactorTable R V)) : List V :=
  (bucket.flatMap FactorTable.scope).dedup

/-- Scope of the output table produced by eliminating `x` from `bucket`. -/
@[expose] def bucketOutScope [DecidableEq V] (x : V)
    (bucket : List (FactorTable R V)) : List V :=
  (bucketJointScope bucket).filter fun v => decide (v ≠ x)

/-- Build the output factor table for eliminating `x` from a nonempty `bucket` at domain
size `d`. -/
@[expose] def elimBucketTable [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (bucket : List (FactorTable R V)) : FactorTable R V :=
  let outScope := bucketOutScope x bucket
  { scope := outScope
    entries := Array.ofFn fun idx : Fin (d ^ outScope.length) =>
      let digits := lsbDecode d outScope.length idx.val
      let assign := assignScope outScope digits
      ∑ a : Fin d,
        (bucket.map fun f => f.evalAt d fun v => if v = x then a.val else assign v).prod }

/-- Perform one elementary variable elimination step on `x`. -/
@[expose] def elimVar [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) : ElimState R V :=
  if x ∈ s.remaining then
    let bucket := s.live.filter fun f => decide (x ∈ f.scope)
    let rest := s.live.filter fun f => decide (x ∉ f.scope)
    let rem' := s.remaining.filter fun v => decide (v ≠ x)
    if bucket.isEmpty then
      { scalar := s.scalar * (d : R), live := s.live, remaining := rem' }
    else
      { scalar := s.scalar, live := elimBucketTable d x bucket :: rest, remaining := rem' }
  else
    s

/-- Eliminate variables sequentially along a supplied order `order : List V`. -/
@[expose] def eliminateOrder [Semiring R] [DecidableEq V] (d : ℕ) :
    List V → ElimState R V → ElimState R V
  | [], s => s
  | x :: xs, s => eliminateOrder d xs (elimVar d x s)

/-- Statistics for a single elimination step `elimVar d x s`. -/
@[expose] def stepStats [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) : ElimStepStats :=
  let s' := elimVar d x s
  if x ∈ s.remaining then
    let bucket := s.live.filter fun f => decide (x ∈ f.scope)
    if bucket.isEmpty then
      { bucketFactors := 0
        jointScopeVars := 0
        outScopeVars := 0
        liveFactorsAfter := s'.live.length
        liveEntriesAfter := liveEntries s'.live
        arithOps := 1 }
    else
      let joint := bucketJointScope bucket
      let out := bucketOutScope x bucket
      { bucketFactors := bucket.length
        jointScopeVars := joint.length
        outScopeVars := out.length
        liveFactorsAfter := s'.live.length
        liveEntriesAfter := liveEntries s'.live
        arithOps := d ^ joint.length * (bucket.length + 1) }
  else
    { bucketFactors := 0
      jointScopeVars := 0
      outScopeVars := 0
      liveFactorsAfter := s'.live.length
      liveEntriesAfter := liveEntries s'.live
      arithOps := 0 }

/-- Sequence of intermediate step statistics produced along `order`. -/
@[expose] def traceOrder [Semiring R] [DecidableEq V] (d : ℕ) :
    List V → ElimState R V → List ElimStepStats
  | [], _ => []
  | x :: xs, s => stepStats d x s :: traceOrder d xs (elimVar d x s)

/-- Maximum joint scope size across all steps along `order`. -/
@[expose] def maxJointScopeLen [Semiring R] [DecidableEq V] (d : ℕ) (order : List V)
    (init : ElimState R V) : ℕ :=
  ((traceOrder d order init).map ElimStepStats.jointScopeVars).foldl max 0

/-- Maximum output table scope size (`outScope.length`) across all steps along `order`. -/
@[expose] def maxOutScopeLen [Semiring R] [DecidableEq V] (d : ℕ) (order : List V)
    (init : ElimState R V) : ℕ :=
  ((traceOrder d order init).map ElimStepStats.outScopeVars).foldl max 0

/-- Peak total entries stored simultaneously in live tables across `order` (including `init`). -/
@[expose] def peakLiveEntries [Semiring R] [DecidableEq V] (d : ℕ) (order : List V)
    (init : ElimState R V) : ℕ :=
  ((traceOrder d order init).map ElimStepStats.liveEntriesAfter).foldl max (liveEntries init.live)

/-- Total arithmetic operations recorded along `order`. -/
@[expose] def totalArithOps [Semiring R] [DecidableEq V] (d : ℕ) (order : List V)
    (init : ElimState R V) : ℕ :=
  ((traceOrder d order init).map ElimStepStats.arithOps).sum

end Definitions

/-! ### Correctness and algebraic invariance -/

section Correctness

variable {R V : Type*}

private theorem assignScope_map [DecidableEq V] (σ : V → ℕ) :
    ∀ (us : List V) {v : V}, v ∈ us → assignScope us (us.map σ) v = σ v
  | [], _, hv => by simp at hv
  | u :: us, v, hv => by
      simp only [List.map_cons, assignScope]
      by_cases hvu : v = u
      · simp [hvu]
      · simp only [hvu, ↓reduceIte]
        exact assignScope_map σ us ((List.mem_cons.mp hv).resolve_left hvu)

private theorem mem_bucketJointScope [DecidableEq V] (bucket : List (FactorTable R V)) (v : V) :
    v ∈ bucketJointScope bucket ↔ ∃ f ∈ bucket, v ∈ f.scope := by
  simp [bucketJointScope, List.mem_dedup]

private theorem mem_bucketOutScope [DecidableEq V] (x : V) (bucket : List (FactorTable R V))
    (v : V) : v ∈ bucketOutScope x bucket ↔ v ≠ x ∧ ∃ f ∈ bucket, v ∈ f.scope := by
  simp only [bucketOutScope, List.mem_filter, mem_bucketJointScope, decide_eq_true_eq]
  exact ⟨fun ⟨⟨f, hf, hv⟩, hne⟩ => ⟨hne, f, hf, hv⟩, fun ⟨hne, f, hf, hv⟩ => ⟨⟨f, hf, hv⟩, hne⟩⟩

private theorem evalAt_elimBucketTable [CommSemiring R] [DecidableEq V] {d : ℕ}
    (x : V) (bucket : List (FactorTable R V)) (σ : V → ℕ)
    (hlt : ∀ v ∈ bucketOutScope x bucket, σ v < d) :
    (elimBucketTable d x bucket).evalAt d σ =
      ∑ a : Fin d,
        (bucket.map fun f => f.evalAt d fun v => if v = x then a.val else σ v).prod := by
  let scope := bucketOutScope x bucket
  refine (FactorTable.evalAt_tabulate d scope (fun digits => ∑ a : Fin d,
    (bucket.map fun f => f.evalAt d fun v =>
      if v = x then a.val else assignScope scope digits v).prod) σ hlt).trans ?_
  refine Finset.sum_congr rfl fun a _ => congrArg List.prod ?_
  refine List.map_congr_left fun f hf => FactorTable.evalAt_congr fun v hv => ?_
  by_cases he : v = x
  · simp [he]
  · simp only [he, ↓reduceIte]
    exact assignScope_map σ scope ((mem_bucketOutScope x bucket v).mpr ⟨he, f, hf, hv⟩)

private theorem evalAt_elimBucketTable_zero [Semiring R] [DecidableEq V] (x : V)
    (bucket : List (FactorTable R V)) (σ : V → ℕ) :
    (elimBucketTable 0 x bucket).evalAt 0 σ = 0 := by
  simp only [FactorTable.evalAt, elimBucketTable, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn]
  split <;> simp

private theorem remaining_elimVar [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) :
    (elimVar d x s).remaining = s.remaining.filter fun v => decide (v ≠ x) := by
  simp only [elimVar]
  split_ifs with hx
  · rfl
  · rfl
  · symm
    exact List.filter_eq_self.mpr fun v hv => decide_eq_true fun e : v = x => hx (e ▸ hv)

private theorem remaining_toFinset_elimVar [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) :
    (elimVar d x s).remaining.toFinset = s.remaining.toFinset.erase x := by
  ext v
  simp [remaining_elimVar, and_comm]

/-- Variable elimination removes exactly the variables appearing in `order` from `remaining`. -/
theorem remaining_toFinset_eliminateOrder [Semiring R] [DecidableEq V] (d : ℕ) :
    ∀ (order : List V) (s : ElimState R V),
      (eliminateOrder d order s).remaining.toFinset = s.remaining.toFinset \ order.toFinset
  | [], s => by simp [eliminateOrder]
  | x :: xs, s => by
      rw [eliminateOrder, remaining_toFinset_eliminateOrder d xs (elimVar d x s),
        remaining_toFinset_elimVar, List.toFinset_cons, Finset.sdiff_insert,
        Finset.erase_sdiff_comm]

open Cslib.BitString

/-- Accumulated scalar times the product of live tables on a boundary assignment. As in
`FactorTable.contractionOn`, sites outside `U` are fixed to digit zero. The scope list,
not its underlying set, supplies each lookup's digits in port order, including repetitions. -/
@[expose] def ElimState.weightOn [Monoid R] [Zero R] [DecidableEq V] (d : ℕ)
    (s : ElimState R V) (U : Finset V) (τ : U → Fin d) : R :=
  s.scalar * (s.live.map fun f => f.evalAt d fun v =>
    if h : v ∈ U then (τ ⟨v, h⟩).val else 0).prod

private theorem marginal_weightOn [CommSemiring R] [DecidableEq V] (d : ℕ) {x : V} {U : Finset V}
    (hx : x ∈ U) (s : ElimState R V) (τ : U.erase x → Fin d) :
    ScopedTensor.marginal (fun _ => Fin d) (Finset.erase_subset x U) (s.weightOn d U) τ =
      s.scalar * ∑ a : Fin d, (s.live.map fun f => f.evalAt d fun v =>
        if v = x then a.val else if h : v ∈ U.erase x then (τ ⟨v, h⟩).val else 0).prod := by
  rw [Finset.mul_sum]
  refine ScopedTensor.marginal_erase (fun _ => Fin d) hx _ τ _ fun z hr => ?_
  subst τ
  refine congrArg (s.scalar * ·) (congrArg List.prod (List.map_congr_left fun f _ =>
    FactorTable.evalAt_congr fun v _ => ?_))
  by_cases hv : v = x
  · subst v
    simp [hx]
  · by_cases hu : v ∈ U <;> simp [hv, hu, Finset.restrict₂]

private theorem weight_elimVar [CommSemiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) {U : Finset V} (hU : U = (elimVar d x s).remaining.toFinset)
    (h : U ⊆ s.remaining.toFinset) :
    (elimVar d x s).weightOn d U = ScopedTensor.marginal (fun _ => Fin d) h
      (s.weightOn d s.remaining.toFinset) := by
  by_cases hx : x ∈ s.remaining
  · have hu := hU.trans (remaining_toFinset_elimVar d x s)
    subst hu
    funext τ
    rw [marginal_weightOn d (List.mem_toFinset.mpr hx)]
    let bucket := s.live.filter fun f => decide (x ∈ f.scope)
    let rest := s.live.filter fun f => decide (x ∉ f.scope)
    let σ (v : V) := if h : v ∈ s.remaining.toFinset.erase x then (τ ⟨v, h⟩).val else 0
    let ext (a : Fin d) (v : V) := if v = x then a.val else σ v
    have hfactor : ∑ a : Fin d, (s.live.map fun f => f.evalAt d (ext a)).prod =
        (∑ a : Fin d, (bucket.map fun f => f.evalAt d (ext a)).prod) *
          (rest.map fun f => f.evalAt d σ).prod := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← List.prod_map_filter_mul_prod_map_filter_not
        (fun f : FactorTable R V => x ∈ f.scope) _ s.live]
      refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun f hf =>
        FactorTable.evalAt_congr fun v hv => ?_))
      have hnx : x ∉ f.scope := by simpa using (List.mem_filter.mp hf).2
      simp [ext, show v ≠ x from fun e => hnx (e ▸ hv)]
    rw [hfactor, elimVar]
    simp only [hx, ↓reduceIte]
    split_ifs with hb
    · have hbnil : bucket = [] := List.isEmpty_iff.mp hb
      have hrest : rest = s.live := List.filter_eq_self.mpr fun f hf => by
        simpa using List.filter_eq_nil_iff.1 hbnil f hf
      simp only [ElimState.weightOn, hbnil, hrest, List.map_nil, List.prod_nil, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_assoc]
      rfl
    · simp only [ElimState.weightOn, List.map_cons, List.prod_cons]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [evalAt_elimBucketTable_zero]
      · have hlt : ∀ v ∈ bucketOutScope x bucket, σ v < d := fun v _ => by
          unfold σ
          split <;> simp [hd]
        rw [evalAt_elimBucketTable x bucket σ hlt]
  · rw [show elimVar d x s = s by simp [elimVar, hx]] at hU ⊢
    subst U
    exact (ScopedTensor.marginal_self (fun _ => Fin d) (s.weightOn d s.remaining.toFinset)).symm

/-- After any order prefix the scalar times the live product is the marginal of the
initial weight onto the remaining variables. Repeated and undeclared entries do nothing.
Even for scopes exceeding the declaration the same zero-digit convention holds on both sides. -/
theorem weightOn_eliminateOrder [CommSemiring R] [DecidableEq V] (d : ℕ) (order : List V)
    (s : ElimState R V) {U : Finset V} (hu : U = s.remaining.toFinset \ order.toFinset) :
    (eliminateOrder d order s).weightOn d U =
      ScopedTensor.marginal (fun _ => Fin d) (hu.le.trans Finset.sdiff_subset)
        (s.weightOn d s.remaining.toFinset) := by
  induction order generalizing s with
  | nil =>
    simp only [List.toFinset_nil, Finset.sdiff_empty] at hu
    subst U
    exact (ScopedTensor.marginal_self (fun _ => Fin d) (s.weightOn d s.remaining.toFinset)).symm
  | cons x xs ih =>
    have hr := remaining_toFinset_elimVar d x s
    have hsub : (elimVar d x s).remaining.toFinset ⊆ s.remaining.toFinset :=
      hr.le.trans (Finset.erase_subset _ _)
    have hu' : U = (elimVar d x s).remaining.toFinset \ xs.toFinset := by
      rw [hu, hr, List.toFinset_cons, Finset.sdiff_insert, Finset.erase_sdiff_comm]
    rw [eliminateOrder, ih _ hu', weight_elimVar d x s rfl hsub]
    exact ScopedTensor.marginal_marginal (fun _ => Fin d) hsub _ _

/-- Sequential variable elimination preserves `ElimState.eval` for every supplied order. -/
theorem eval_eliminateOrder [CommSemiring R] [DecidableEq V] (d : ℕ) (order : List V)
    (s : ElimState R V) : (eliminateOrder d order s).eval d = s.eval d := by
  have he (t : ElimState R V) : t.eval d = ∑ z, t.weightOn d t.remaining.toFinset z := by
    simp only [ElimState.eval, FactorTable.contractionOn, ElimState.weightOn, Finset.mul_sum]
  rw [he, he, weightOn_eliminateOrder d order s (remaining_toFinset_eliminateOrder d order s)]
  exact ScopedTensor.sum_marginal (fun _ => Fin d) _ _

/-- Eliminating one variable preserves `ElimState.eval`. -/
theorem eval_elimVar [CommSemiring R] [DecidableEq V] (d : ℕ) (x : V) (s : ElimState R V) :
    (elimVar d x s).eval d = s.eval d :=
  eval_eliminateOrder d [x] s

/-- Once `s.remaining = []`, `s.eval d` equals the pure scalar table product `s.result`. -/
theorem eval_eq_result_of_remaining_nil [Semiring R] [DecidableEq V] (d : ℕ)
    {s : ElimState R V} (hrem : s.remaining = []) :
    s.eval d = s.result := by
  simp [ElimState.eval, FactorTable.contractionOn, hrem, ElimState.result,
    FactorTable.evalAt]

/-- If `order` covers all initial declared variables `init.remaining`, eliminating along `order`
leaves `remaining = []` and its scalar `result` recovers `init.eval d`. -/
theorem result_eliminateOrder_of_subset [CommSemiring R] [DecidableEq V] (d : ℕ)
    {order : List V} {s : ElimState R V}
    (hcover : s.remaining.toFinset ⊆ order.toFinset) :
    (eliminateOrder d order s).result = s.eval d := by
  have hrem_nil : (eliminateOrder d order s).remaining = [] := by
    rw [← List.toFinset_eq_empty_iff, remaining_toFinset_eliminateOrder,
      Finset.sdiff_eq_empty_iff_subset]
    exact hcover
  rw [← eval_eq_result_of_remaining_nil d hrem_nil, eval_eliminateOrder]

/-- Contracting a weighted CSP by variable elimination in ANY supplied order `order` covering
`declared` recovers `F.partitionFunctionOn wt declared`. -/
theorem result_eliminateOrder_ofCSP {Rel D : Type*} [CommSemiring R] [DecidableEq V] [Fintype D]
    [Inhabited D] (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → R) {F : CSP Rel V}
    {declared order : List V}
    (hvars : F.vars.toFinset ⊆ declared.toFinset)
    (hcover : declared.toFinset ⊆ order.toFinset) :
    (eliminateOrder d order (ElimState.ofFactors (FactorTable.ofCSP d e wt F) declared)).result =
      F.partitionFunctionOn wt declared.toFinset := by
  rw [result_eliminateOrder_of_subset d (order := order)
    (by simpa [ElimState.ofFactors] using hcover)]
  simp only [ElimState.eval, ElimState.ofFactors, one_mul]
  exact FactorTable.contractionOn_ofCSP d e wt hvars

/-- Contracting a weighted CSP in ANY order covering `F.vars` recovers `F.partitionFunction wt`. -/
theorem result_eliminateOrder_ofCSP_vars {Rel D : Type*} [CommSemiring R] [DecidableEq V]
    [Fintype D] [Inhabited D] (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → R) (F : CSP Rel V)
    {order : List V} (hcover : F.vars.toFinset ⊆ order.toFinset) :
    (eliminateOrder d order (ElimState.ofFactors (FactorTable.ofCSP d e wt F) F.vars)).result =
      F.partitionFunction wt := by
  have h := result_eliminateOrder_ofCSP d e wt Finset.Subset.rfl hcover
  simpa [CSP.partitionFunction_eq_partitionFunctionOn] using h

end Correctness

/-! ### Live-table size and intermediate-scope operation bounds -/

section IntermediateScopeBounds

variable {R V : Type*}

/-- A bucket of size `b` removes exactly `b - 1` live factors, with truncated subtraction
covering empty buckets and skipped variables. -/
private theorem live_length_add_bucket [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) :
    (elimVar d x s).live.length + ((stepStats d x s).bucketFactors - 1) = s.live.length := by
  simp only [stepStats, elimVar]
  split_ifs with hx hb
  · simp
  · have hlen := List.length_eq_length_filter_add (l := s.live) fun f => decide (x ∈ f.scope)
    have hpos := List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr hb)
    simp only [List.length_cons, decide_not]
    omega
  · simp

/-- Eliminating one variable never increases the number of live factor tables. -/
theorem length_elimVar_live_le [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) : (elimVar d x s).live.length ≤ s.live.length :=
  (Nat.le_add_right _ _).trans_eq (live_length_add_bucket d x s)

/-- The number of live factor tables never increases along any elimination order. -/
theorem liveLength_eliminateOrder_le [Semiring R] [DecidableEq V] (d : ℕ) :
    ∀ (order : List V) (s : ElimState R V), (eliminateOrder d order s).live.length ≤ s.live.length
  | [], _ => le_rfl
  | x :: xs, s =>
      le_trans (liveLength_eliminateOrder_le d xs (elimVar d x s)) (length_elimVar_live_le d x s)

/-- Amortized bucket-count bound: the sum of bucket sizes across `order` is at most
`init.live.length + order.length`. -/
theorem sum_bucketFactors_le [Semiring R] [DecidableEq V] (d : ℕ) :
    ∀ (order : List V) (init : ElimState R V),
      ((traceOrder d order init).map ElimStepStats.bucketFactors).sum +
          (eliminateOrder d order init).live.length ≤
        init.live.length + order.length
  | [], init => by simp [traceOrder, eliminateOrder]
  | x :: xs, init => by
      have ih := sum_bucketFactors_le d xs (elimVar d x init)
      have hstep := live_length_add_bucket d x init
      simp only [traceOrder, eliminateOrder, List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Every step along `order` has joint scope size at most `maxJointScopeLen d order init`. -/
theorem mem_traceOrder_joint_le [Semiring R] [DecidableEq V] (d : ℕ)
    (order : List V) (init : ElimState R V) {st : ElimStepStats}
    (hst : st ∈ traceOrder d order init) :
    st.jointScopeVars ≤ maxJointScopeLen d order init :=
  List.mem_le_foldl_max (List.mem_map.mpr ⟨st, hst, rfl⟩)

private theorem mem_traceOrder_out_le [Semiring R] [DecidableEq V] (d : ℕ)
    (order : List V) (init : ElimState R V) {st : ElimStepStats}
    (hst : st ∈ traceOrder d order init) :
    st.outScopeVars ≤ maxOutScopeLen d order init :=
  List.mem_le_foldl_max (List.mem_map.mpr ⟨st, hst, rfl⟩)

private theorem mem_traceOrder [Semiring R] [DecidableEq V] {d : ℕ} {order : List V}
    {init : ElimState R V} {st : ElimStepStats} (hst : st ∈ traceOrder d order init) :
    ∃ (x : V) (s : ElimState R V), st = stepStats d x s := by
  induction order generalizing init with
  | nil => simp [traceOrder] at hst
  | cons x xs ih =>
    exact (List.mem_cons.mp hst).elim (fun he => ⟨x, init, he⟩) (fun h => ih h)

/-- Total scalar arithmetic operations along `order` are bounded by the maximum actual
intermediate bucket scope width `maxJointScopeLen d order init` and the amortized bucket factor
sum. -/
theorem totalArithOps_le_of_intermediate [Semiring R] [DecidableEq V] {d : ℕ} (hd : 0 < d)
    (order : List V) (init : ElimState R V) :
    totalArithOps d order init ≤
      order.length +
        (init.live.length + 2 * order.length) * d ^ maxJointScopeLen d order init := by
  have hlen : (traceOrder d order init).length = order.length := by
    induction order generalizing init with
    | nil => rfl
    | cons _ _ ih => simp [traceOrder, ih]
  let W := maxJointScopeLen d order init
  have cost (st) (hst : st ∈ traceOrder d order init) :
      st.arithOps ≤ 1 + (st.bucketFactors + 1) * d ^ W := by
    have hw : st.jointScopeVars ≤ W := mem_traceOrder_joint_le d order init hst
    obtain ⟨x, s, rfl⟩ := mem_traceOrder hst
    simp only [stepStats] at hw ⊢
    split_ifs at hw ⊢
    · simp
    · rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hw)).trans (Nat.le_add_left _ _)
    · simp
  refine (List.sum_le_sum cost).trans ?_
  simp only [List.sum_map_add, List.sum_map_mul_right, List.map_const', List.sum_replicate_nat,
    Nat.mul_one, hlen]
  have hbk := sum_bucketFactors_le d order init
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- Output table dimension never exceeds the joint bucket dimension along any order. -/
theorem maxOutScopeLen_le_maxJointScopeLen [Semiring R] [DecidableEq V] (d : ℕ) (order : List V)
    (init : ElimState R V) :
    maxOutScopeLen d order init ≤ maxJointScopeLen d order init :=
  List.foldl_max_le (Nat.zero_le _) fun _ hn => by
    rcases List.mem_map.mp hn with ⟨st, hst, rfl⟩
    refine le_trans ?_ (mem_traceOrder_joint_le d order init hst)
    obtain ⟨x, s, rfl⟩ := mem_traceOrder hst
    simp only [stepStats]
    split_ifs
    · exact le_rfl
    · exact List.length_filter_le _ _
    · exact le_rfl

/-- For a nonempty bucket of factors containing `x`, the output scope has one fewer variable than
the joint scope. -/
theorem length_bucketOutScope_add_one [DecidableEq V] {x : V} {bucket : List (FactorTable R V)}
    (hb : bucket ≠ []) (hx : ∀ f ∈ bucket, x ∈ f.scope) :
    (bucketOutScope x bucket).length + 1 = (bucketJointScope bucket).length := by
  have hxjoint : x ∈ bucketJointScope bucket := by
    rcases List.exists_mem_of_ne_nil bucket hb with ⟨f, hf⟩
    exact (mem_bucketJointScope bucket x).mpr ⟨f, hf, hx f hf⟩
  have hnodup : (bucketJointScope bucket).Nodup := List.nodup_dedup _
  simp only [bucketOutScope, ← Lean.Grind.bne_eq_decide_not_eq, ← hnodup.erase_eq_filter x,
    List.length_erase_of_mem hxjoint]
  exact Nat.sub_add_cancel (List.length_pos_of_mem hxjoint)

private theorem elimVar_forall_le [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) (P : FactorTable R V → Prop) (hs : ∀ f ∈ s.live, P f)
    (hnew : x ∈ s.remaining → ¬(s.live.filter fun f => decide (x ∈ f.scope)).isEmpty = true →
      P (elimBucketTable d x (s.live.filter fun f => decide (x ∈ f.scope)))) :
    ∀ f ∈ (elimVar d x s).live, P f := by
  simp only [elimVar]
  split_ifs with hx hb
  · exact hs
  · exact List.forall_mem_cons.mpr ⟨hnew hx hb, fun f hf => hs f (List.mem_filter.mp hf).1⟩
  · exact hs

private theorem each_mem_le_maxTableEntries {live : List (FactorTable R V)} :
    ∀ f ∈ live, f.entries.size ≤ maxTableEntries live := fun f hf =>
  List.mem_le_foldl_max (List.mem_map.mpr ⟨f, hf, rfl⟩)

/-- Every factor in `live` has scope length at most `maxScopeLen live`. -/
theorem each_mem_le_maxScopeLen {live : List (FactorTable R V)} :
    ∀ f ∈ live, f.scope.length ≤ maxScopeLen live := fun f hf =>
  List.mem_le_foldl_max (List.mem_map.mpr ⟨f, hf, rfl⟩)

/-- Eliminating one variable never increases `remaining.length`. -/
theorem length_elimVar_remaining_le [Semiring R] [DecidableEq V] (d : ℕ) (x : V)
    (s : ElimState R V) : (elimVar d x s).remaining.length ≤ s.remaining.length := by
  rw [remaining_elimVar]
  exact List.length_filter_le _ _

/-- One elimination step preserves the scope-length envelope `max S W` whenever its joint scope has
at most `W` variables. -/
theorem scope_length_elimVar_le [Semiring R] [DecidableEq V] (d : ℕ) (x : V) (s : ElimState R V)
    {S W : ℕ} (hs : ∀ f ∈ s.live, f.scope.length ≤ max S W)
    (hstep : (stepStats d x s).jointScopeVars ≤ W) :
    ∀ f ∈ (elimVar d x s).live, f.scope.length ≤ max S W :=
  elimVar_forall_le d x s (·.scope.length ≤ max S W) hs fun hx hb =>
    le_trans (List.length_filter_le _ _)
      (le_trans (by simpa [stepStats, hx, hb] using hstep) (le_max_right S W))

private theorem peakLiveEntries_cons [Semiring R] [DecidableEq V] (d : ℕ)
    (x : V) (xs : List V) (s : ElimState R V) :
    peakLiveEntries d (x :: xs) s =
      max (liveEntries s.live) (peakLiveEntries d xs (elimVar d x s)) := by
  have h : (stepStats d x s).liveEntriesAfter = liveEntries (elimVar d x s).live := by
    simp only [stepStats]
    split_ifs <;> rfl
  simp only [peakLiveEntries, traceOrder, List.map_cons, List.foldl_cons, h, List.foldl_assoc]

/-- Peak live-table entry count across `order` is bounded by `init.live.length` times the
maximum of initial single-table sizes and the maximum output table size `d ^ maxOutScopeLen`. -/
theorem peakLiveEntries_le [Semiring R] [DecidableEq V] {d : ℕ} (hd : 0 < d)
    (order : List V) (init : ElimState R V) :
    peakLiveEntries d order init ≤
      init.live.length * max (maxTableEntries init.live) (d ^ maxOutScopeLen d order init) := by
  let W := maxOutScopeLen d order init
  let B := max (maxTableEntries init.live) (d ^ W)
  have bound (ord : List V) (s : ElimState R V) (hs : ∀ f ∈ s.live, f.entries.size ≤ B)
      (hw : ∀ st ∈ traceOrder d ord s, st.outScopeVars ≤ W) :
      peakLiveEntries d ord s ≤ s.live.length * B := by
    induction ord generalizing s with
    | nil => exact List.sum_map_le_length_mul hs
    | cons x xs ih =>
      rw [peakLiveEntries_cons]
      refine max_le (List.sum_map_le_length_mul hs) (le_trans (ih _ ?_ ?_)
        (Nat.mul_le_mul_right B (length_elimVar_live_le d x s)))
      · refine elimVar_forall_le d x s (·.entries.size ≤ B) hs fun hx hb => ?_
        simp only [elimBucketTable, Array.size_ofFn]
        exact (Nat.pow_le_pow_right hd (by
          simpa [stepStats, hx, hb] using hw (stepStats d x s) List.mem_cons_self)).trans
            (le_max_right _ _)
      · exact fun st hst => hw st (List.mem_cons_of_mem _ hst)
  exact bound order init (fun f hf => (each_mem_le_maxTableEntries f hf).trans (le_max_left _ _))
    (fun _ hst => mem_traceOrder_out_le d order init hst)

/-- At every prefix `order.take k`, live-table entry count is bounded by `peakLiveEntries`. -/
theorem liveEntries_eliminateOrder_take_le [Semiring R] [DecidableEq V] (d : ℕ)
    (order : List V) (init : ElimState R V) (k : ℕ) :
    liveEntries (eliminateOrder d (order.take k) init).live ≤ peakLiveEntries d order init := by
  induction order generalizing init k with
  | nil => simp [eliminateOrder, peakLiveEntries, traceOrder]
  | cons x xs ih =>
    rw [peakLiveEntries_cons]
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact (ih (elimVar d x init) k).trans (le_max_right _ _)

end IntermediateScopeBounds

end Cslib.Algorithms.Lean.CSP
