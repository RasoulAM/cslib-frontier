/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Possible results of an open machine execution

A machine can restrict the replies to a caller's queries. Every result of the caller
after running the machine is therefore possible in the original program. The converse can
fail, for example if a machine always answers a Boolean query with `false`.

The support rules below keep the intermediate machine state explicit. They apply before
choosing an oracle for the machine's own imports. Once one is chosen, `runWith_runFrom`
rewrites the execution as a single run on the product of the two states.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.mem_support_runFrom_fst` projects a possible
  execution result onto a possible result of the caller.
* `Cslib.Crypto.Protocols.UC.Machine.mem_support_runFrom_sample` characterizes the
  possible results and final states of a private sample.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α β : Type}

/-- A returned value leaves the state unchanged. -/
theorem mem_support_runFrom_pure (M : Machine I E) {a : α} {s : M.State} {x : α × M.State} :
    x ∈ OracleComp.support (M.runFrom (pure a) s) ↔ x = (a, s) := by
  rw [runFrom_pure, OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff]

/-- The second program starts with the result and the state reached by the first. -/
theorem mem_support_runFrom_bind (M : Machine I E) {p : ProbOracleComp E α}
    {f : α → ProbOracleComp E β} {s : M.State} {x : β × M.State} :
    x ∈ OracleComp.support (M.runFrom (p >>= f) s) ↔
      ∃ y ∈ OracleComp.support (M.runFrom p s),
        x ∈ OracleComp.support (M.runFrom (f y.1) y.2) := by
  rw [runFrom_bind, OracleComp.mem_supportWith_bind_iff]

/-- Every possible result of the execution is a possible result of the caller. -/
theorem mem_support_runFrom_fst (M : Machine I E) (p : ProbOracleComp E α) (s : M.State)
    {x : α × M.State} (hx : x ∈ OracleComp.support (M.runFrom p s)) :
    x.1 ∈ OracleComp.support p := by
  induction p using OracleComp.induction generalizing s with
  | pure a =>
    rw [M.mem_support_runFrom_pure.mp hx]
    rfl
  | query_bind q cont ih =>
    obtain ⟨y, -, hy⟩ := M.mem_support_runFrom_bind.mp hx
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨y.1, by simp, ih y.1 y.2 hy⟩

/-- A private sample can return precisely the sampled program's possible values and
always leaves the machine state unchanged. -/
theorem mem_support_runFrom_sample (M : Machine I E) (p : ProbComp α) (s : M.State)
    {x : α × M.State} :
    x ∈ OracleComp.support (M.runFrom (ProbOracleComp.sample p) s) ↔
      x.1 ∈ OracleComp.support p ∧ x.2 = s := by
  rw [runFrom_sample, OracleComp.mem_supportWith_map_iff]
  change (∃ a ∈ OracleComp.support (ProbOracleComp.sample (spec := I) p), (a, s) = x) ↔ _
  rw [ProbOracleComp.sample_eq_liftLeft, OracleComp.support_liftLeft]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨x.1, ha, rfl⟩

/-- Running a machine followed by its oracle agrees with running the caller against
a single handler that maintains both states. -/
theorem runWith_runFrom {τ : Type} (M : Machine I E) (oracle : (q : ιI) → StateT τ PMF (I q))
    (p : ProbOracleComp E α) (s : M.State) (t : τ) :
    ProbOracleComp.runWith oracle (M.runFrom p s) t =
      (ProbOracleComp.runWith (fun q (st : M.State × τ) =>
          (ProbOracleComp.runWith oracle ((M.handle q).run st.1) st.2).map
            (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))) p (s, t)).map
        (fun ⟨a, b, c⟩ => ((a, b), c)) :=
  ProbOracleComp.runWith_run_interpret M.handle oracle p s t

-- A machine can rule out a reply even when the caller admits it.
private example :
    let M : Machine OracleSpec.empty (fun _ : Unit => Bool) :=
      ⟨Unit, pure (), fun _ s => pure (false, s)⟩
    let p := ProbOracleComp.query (spec := fun _ : Unit => Bool) ()
    true ∈ OracleComp.support p ∧ (true, ()) ∉ OracleComp.support (M.runFrom p ()) := by
  intro M p
  refine ⟨by simp [p, ProbOracleComp.query], ?_⟩
  unfold p
  rw [runFrom_query]
  intro h
  have hf : (true, ()) = (false, ()) := h
  cases hf

end Cslib.Crypto.Protocols.UC.Machine
