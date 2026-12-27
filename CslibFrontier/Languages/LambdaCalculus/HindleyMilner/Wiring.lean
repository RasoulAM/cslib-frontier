/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Directory
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Iteration

/-!
# Static routing for an iterated solver

The wiring specifies only job boundaries, dependency edges, storage for
each use and addresses for the results. The syntax rows are inputs. A
single program serves all tables with this wiring. In particular neither
the schemes nor the sizes of their representations determine a wire.

## Main results

* `Wiring.rows` gives the caller's table for any assignment of slots.
* `Wiring.Realizes` states correspondence with a compiled list of jobs.
* `Wiring.ready_iff` uses one dependency bit per row to characterize
  readiness in the next snapshot.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow

/-- A row in a fresh copy of a previously inferred signature. -/
structure Wire (m n b : ℕ) where
  /-- Job supplying this signature. -/
  source : Fin m
  /-- Address of its fresh copy at the use site. -/
  base : ℕ
  /-- Which of its rows this processor copies. -/
  index : Fin (b + 1)
  /-- All the rows of the copy fit. -/
  fits : base + (b + 1) ≤ n

variable {m n b : ℕ}

/-- A physical address in this instance. -/
@[expose] def Wire.addr (wire : Wire m n b) (i : Fin (b + 1)) : Fin n :=
  ⟨wire.base + i.val, (Nat.add_lt_add_left i.isLt wire.base).trans_le wire.fits⟩

/-- Job ranges, use sites, and the job responsible for the answer. -/
structure Wiring (m n b : ℕ) extends Directory m n where
  /-- A dependency address, or `none` for a syntax row. -/
  route : Fin n → Option (Wire m n b)
  /-- The top-level job. -/
  last : Fin m

theorem Directory.jobs_le (d : Directory m n) : m ≤ n := by
  have inj : Function.Injective d.result := Function.LeftInverse.injective d.result_inside
  simpa using Fintype.card_le_of_injective _ inj

namespace Wiring

variable (net : Wiring m n b)

/-- One entry of the solver table. Only syntax rows read from `input`. -/
@[expose] def rows (input : Fin n → ScopedRow n) (table : ℕ → Slot b)
    (i : Fin n) : ScopedRow n :=
  match net.route i with
  | none => input i
  | some wire => (table wire.source).edges.row wire.addr wire.index

/-- Every row in a wired slot contributes its supplier's pending bit,
including padding. Syntax rows contribute nothing. -/
@[expose] def pending (rs : List Region) (k : ℕ) (i : Fin n) : Bool :=
  match net.route i with
  | none => false
  | some wire => decide (k < Schedule.time rs wire.source)

/-- Correspondence between the static wiring, the input and all future
snapshots. The last condition connects a job's reads to the wire sources. -/
structure Realizes (rs : List Region) (net : Wiring rs.length n b)
    (input : Fin n → ScopedRow n) : Prop where
  /-- Every snapshot consists of independent, valid jobs at the given addresses. -/
  valid : ∀ table, ∃ v : RoundTable.Valid rs table (net.rows input table),
    ∀ j, v.result j = net.entry j
  /-- A row only mentions its own job. -/
  partition : ∀ table, RowPartition (net.rows input table) net.owner
  /-- The wires name precisely the declared inputs. -/
  uses : ∀ j l, l ∈ (rs.get j).reads ↔ ∃ i w,
    net.owner i = j ∧ net.route i = some w ∧ w.source.val = l

include net in
theorem positive : 0 < n := Nat.zero_lt_of_lt (net.result net.last).isLt

variable {rs : List Region} {net : Wiring rs.length n b} {input : Fin n → ScopedRow n}

theorem ready_iff (wiring : Realizes rs net input) (ord : Plan.Each (Region.Scoped 0) 0 rs)
    (j : Fin rs.length) (k : ℕ) :
    Schedule.time rs j ≤ k + 1 ↔
      ∀ i, net.start j ≤ i.val → i.val < net.stop j → net.pending rs k i = false := by
  have get := List.getElem?_eq_getElem j.isLt
  have scopeOK : Region.Scoped 0 j.val (rs.get j) := by simpa using ord j.val _ get
  rw [Schedule.ready get]
  constructor
  · intro ready i lower upper
    unfold pending
    cases h : net.route i with
    | none => rfl
    | some w =>
      have read := (wiring.uses j w.source.val).mpr
        ⟨i, w, (net.interval _ _).mpr ⟨lower, upper⟩, h, rfl⟩
      have before := ready w.source.val read (scopeOK.read_lt _ read)
      exact decide_eq_false (Nat.not_lt.mpr before)
  · intro all l read _
    obtain ⟨i, w, atJob, uses, rfl⟩ := (wiring.uses _ _).mp read
    obtain ⟨lower, upper⟩ := (net.interval _ _).mp atJob
    have bit := all i lower upper
    simpa [pending, uses] using bit

end Wiring

end Cslib.LambdaCalculus.HindleyMilner
