/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Dyadic
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.PhaseTables
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ThreadTables

/-!
# List and report tables for shared phases

The root contains the initial lists of enabled edges, truncated at the root capacity.
Each other node takes its parent's output and one snapshot of the report numbers.
A leaf tests both entries of each edge to compute the next report number. The
physical tables have only two entries per edge. A phase can stop doubling
as soon as its window covers the entire table.

## Main results

* `encodes_rows` interprets the arrays at each node of the tree.
* `publish_eq` gives the pointwise update of the report numbers.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.DyadicTables

open Multigraph Cslib.Algorithms.ChongHanLam
open Cslib.Algorithms.ChongHanLam.Dyadic (received target latest)
open ListPhase (Encodes)

variable {n m H b d q top : ℕ} {ends : Fin m → Sym2 (Fin n)}
  {lv rv : Fin m → Fin n} {S : Finset (Fin m)} {wt : ℕ → ℕ}

/-- Tables saved at a node. Thresholds matter only at stored entries. -/
structure Rows where
  /-- Nonzero for each stored entry. -/
  pres : ℕ → ℕ
  /-- Circular successor on each list. -/
  succ : ℕ → ℕ
  /-- Threshold at each entry. -/
  thr : ℕ → ℕ

/-- Extension of report numbers by zero outside the edge table. -/
@[expose] noncomputable def numbers (B : ℕ → Set (Fin m)) (i e : ℕ) : ℕ :=
  if he : e < m then latest B i ⟨e, he⟩ else 0

/-- Input to a node of width `b` with index `q`, given the parent's rows and the latest
report numbers through `received b q`. -/
@[expose] def input (m top : ℕ) (wt : ℕ → ℕ) (d b q : ℕ) (p : Rows)
    (snapshot : ℕ → ℕ) : ListPhase.Input :=
  ⟨min (Dyadic.window d b) (Nat.clog 2 (2 * m)), Dyadic.cap b q, top, wt, p.pres, p.succ, p.thr,
    fun e => if received (2 * b) (q / 2) < snapshot e then 1 else 0⟩

/-- Save the outputs of one phase, clearing unused thresholds. -/
@[expose] def save (m : ℕ) (a : ListPhase.Input) : Rows :=
  ⟨a.pres', a.succ' m, fun i => if a.pres' i ≠ 0 then a.nthr i else 0⟩

/-- The tables at a node, starting at the root with `seed`. -/
noncomputable def rows (top : ℕ) (wt : ℕ → ℕ) (seed : Rows) (B : ℕ → Set (Fin m)) :
    ℕ → ℕ → ℕ → Rows
  | 0, _, _ => seed
  | d + 1, b, q =>
    save m (input m top wt d b q (rows top wt seed B d (2 * b) (q / 2)) (numbers B (received b q)))

variable {seed : Rows} {B : ℕ → Set (Fin m)}

/-- Depth zero uses the input arrays. -/
theorem rows_zero (b : ℕ) : rows top wt seed B 0 b 0 = seed := by rw [rows]

/-- The recurrence on a child's tables. -/
theorem rows_succ (d b q : ℕ) :
    rows top wt seed B (d + 1) b q =
      save m (input m top wt d b q (rows top wt seed B d (2 * b) (q / 2))
        (numbers B (received b q))) := by rw [rows]

/-- One number per edge suffices even if some reports repeat an edge. -/
theorem incoming (B : ℕ → Set (Fin m)) (p : Rows) (d b q : ℕ) (e : Fin m) :
    (input m top wt d b q p (numbers B (received b q))).inI e ≠ 0 ↔
      e ∈ between B (received (2 * b) (q / 2)) (received b q) := by
  rw [← Dyadic.lt_latest_iff]
  simp [input, numbers]

/-- Conditions on the enabled simple graph. Only enabled edges must be loopless, have
unique ends and lie below the sentinel. -/
structure Graph (ends : Fin m → Sym2 (Fin n)) (lv rv : Fin m → Fin n) (S : Finset (Fin m))
    (top : ℕ) (wt : ℕ → ℕ) : Prop where
  /-- The oriented endpoints represent the unoriented edges. -/
  endpoints (j : Fin m) : ends j = s(lv j, rv j)
  /-- Weights distinguish edge slots. -/
  injective : Function.Injective fun j : Fin m => wt j
  /-- The sentinel is above all enabled weights. -/
  below : ∀ e ∈ S, wt e < top
  /-- Loops have been disabled. -/
  loopless : ∀ e ∈ S, ¬(ends e).IsDiag
  /-- Only one of any parallel edges remains. -/
  simple : Set.InjOn ends S

/-- The stored arrays agree with the shared lists whenever the reports already received
are Borůvka stages. The depth and width satisfy `2 ^ d * b = 2 ^ H`. -/
theorem encodes_rows (g : Graph ends lv rv S top wt)
    (h0 : Encodes top seed.pres seed.succ seed.thr ends lv rv
      (initial ends (fun e : Fin m => wt e) S (Dyadic.cap (2 ^ H) 0)))
    (size : 2 ^ d * b = 2 ^ H) (hq : q < 2 ^ d)
    (staged : IsStaged ends (fun e : Fin m => wt e) S B (received b q)) :
    let r := rows top wt seed B d b q
    Encodes top r.pres r.succ r.thr ends lv rv
      (Dyadic.lists ends (fun e : Fin m => wt e) S B d b q) := by
  induction d generalizing b q with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at size
    obtain rfl : q = 0 := by omega
    rw [size, rows_zero, Dyadic.lists_zero]
    exact h0
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_assoc] at size
    rw [Nat.pow_succ] at hq
    have hp : q / 2 < 2 ^ d := by omega
    have hb : 0 < 2 * b := Nat.pos_of_mul_pos_left (size.symm ▸ Nat.two_pow_pos H)
    have prior := staged.mono (Dyadic.received_parent b q)
    have enc := ih size hp prior
    have req := Dyadic.requirements_lists g.injective g.loopless g.simple hb hp prior
    let p := rows top wt seed B d (2 * b) (q / 2)
    let a := input m top wt d b q p (numbers B (received b q))
    obtain ⟨_, _, hs⟩ := enc.stores
    rw [rows_succ, Dyadic.lists_succ, ← enc.step_min (Nat.le_pow_clog Nat.one_lt_two _)]
    have step := Encodes.step (a := a) enc g.endpoints (fun x _ => incoming B p d b q (edgeOf x))
      (fun d hd => g.below _ (req.external ((hs.mem_darts d).2 hd)).1)
      fun _ he _ _ hxy => Dyadic.not_joins_of_mem_full g.injective staged req he hxy
    refine ⟨step.stores, fun i hi => ?_, step.loopless⟩
    change _ = ListPhase.decode top (if a.pres' i ≠ 0 then a.nthr i else 0)
    rw [ite_eq_left (show a.pres' i ≠ 0 from hi)]
    exact step.threshold i hi

/-- An edge is emitted at a leaf if one of its entries remains below threshold. -/
@[expose] def publish (wt : ℕ → ℕ) (r : Rows) (q : ℕ) (prev : ℕ → ℕ) (e : ℕ) : ℕ :=
  if (r.pres (2 * e) ≠ 0 ∧ wt e < r.thr (2 * e)) ∨
      (r.pres (2 * e + 1) ≠ 0 ∧ wt e < r.thr (2 * e + 1)) then q + 1 else prev e

/-- The local update at leaf `q` writes the snapshot through report `q + 1`. -/
theorem publish_eq (g : Graph ends lv rv S top wt)
    (h0 : Encodes top seed.pres seed.succ seed.thr ends lv rv
      (initial ends (fun e : Fin m => wt e) S (Dyadic.cap (2 ^ H) 0)))
    (hq : q < 2 ^ H) (e : Fin m) :
    let reports := Dyadic.report ends (fun j : Fin m => wt j) S H
    publish wt (rows top wt seed reports H 1 q) q (numbers reports q) e =
      numbers reports (q + 1) e := by
  intro reports
  have hq' : received 1 q ≤ 2 ^ H := by simpa [received] using hq.le
  have staged := Dyadic.isStaged_report g.injective g.loopless g.simple hq'
  have req := Dyadic.requirements_lists g.injective g.loopless g.simple (by decide : 0 < 1)
    hq staged
  have enc := encodes_rows g h0 (Nat.mul_one _) hq staged
  have flag := enc.mem_output (wt := wt) (e := e) fun _ hd =>
    g.below e (req.external hd).1
  classical
  unfold publish numbers
  rw [dite_eq_left e.isLt, dite_eq_left e.isLt, Dyadic.latest_succ]
  change _ = if e ∈ reports (q + 1) then q + 1 else latest reports q e
  have h : reports (q + 1) = _ := Dyadic.report_eq H q
  simp only [h, flag, reports]

end Cslib.PRAM.ComponentLabeling.DyadicTables
