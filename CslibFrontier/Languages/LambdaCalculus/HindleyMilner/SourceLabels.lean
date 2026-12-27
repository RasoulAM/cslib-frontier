/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Gather
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchViews
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SourceMap

/-!
# A contiguous vector of source labels

Specialize the final gather to the source addresses. Each label points
into the shared constructor table. The host computes the port list from
the source index and plan alone. The PRAM transfer reads the solver's
actual final memory, with no intervening decoding or graph traversal.

## Main results

* `Batch.emit_spec` transfers every valid request on a successful run.
* `Batch.address_count` supplies the required space bound for source order.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph RoundTable

namespace Batch

/-- A packed vector of label words and a view of the shared descriptors.
The transfer charge excludes the preceding inference. -/
structure Labels where
  /-- Capacity of the constructor table. -/
  size : ℕ
  /-- Edges of the shared answer. -/
  edges : Arrows size
  /-- Label number at each requested position. -/
  label : ℕ → Option ℕ
  /-- Measured charge for the extra stage. -/
  usage : Usage

/-- Access a signature without searching the source index. -/
@[expose] def Labels.read (out : Labels) (i : ℕ) : Option Signature := do
  let j ← out.label i
  if h : j < out.size then some ⟨_, ⟨_, h⟩, out.edges⟩ else none

/-- The result and every source root share one descriptor table. -/
structure Labels.Matches (labels : Labels) (g : Signature) (v : Graph.Views)
    (req : List Graph.Address) : Prop where
  /-- The inferred result is a root in the returned table. -/
  root : ∃ j : Fin labels.size, g = ⟨_, j, labels.edges⟩
  /-- Every requested address is readable. -/
  valid : ∀ a ∈ req, (a.read v).isSome
  /-- The gathered roots agree with the job windows in request order. -/
  read_eq : ∀ i, labels.read i = req[i]?.bind fun a => a.read v

variable {rule : WriteRule} {n b : ℕ} {p : Plan} {e : Expr} {rs : List Region}

/-- Map a logical source position to a physical solver port. -/
@[expose] def physical (b : ℕ) (rs : List Region) (a : Graph.Address) :
    Option (Fin (2 * volume b rs)) :=
  if h : a.job < rs.length then syntaxPort b rs ⟨_, h⟩ a.port else none

theorem read_eq (a : Graph.Address) (read : Fin (2 * volume b rs) → Option Signature) :
    a.read (views b rs read) = (physical b rs a).bind read := by
  by_cases h : a.job < rs.length <;>
    simp [Graph.Address.read, views, physical, h, window, Graph.Window.view]

/-- The zero port requested at a let binder is the saved signature of
the definition, before any use in the enclosing job. -/
theorem read_binding {i : ℕ} {read : Fin (2 * volume b rs) → Option Signature}
    (decl : i + 1 < rs.length) :
    (Graph.Address.mk i 0).read (views b rs read) = (views b rs read).saved i := by
  have hi : i < rs.length := by omega
  let j : Fin rs.length := ⟨i, hi⟩
  have lt := Nat.mul_lt_mul_of_pos_left (copies_lt b (rs.get j)) (by decide : 0 < 2)
  have eq : syntaxPort b rs j 0 = some (jobRoot b rs j) := by
    simp only [syntaxPort, Nat.add_zero, dite_eq_left lt, jobRoot]
    congr 2
  simp only [views, Graph.Address.read, dite_eq_left hi, dite_eq_left decl, Graph.Window.view,
    window, Option.bind_eq_bind, Option.bind_some]
  exact congrArg (fun x : Option (Fin (2 * volume b rs)) => x.bind read) eq

theorem address_count (eq : plan n e = some p) (loc : Graph.Index e) (b : ℕ) :
    (loc.addresses p.defs.length).length ≤ 2 * p.rowCount n b := by
  refine (loc.length_addresses _).2.trans (Nat.mul_le_mul_left _ ?_)
  have := plan_nodes_le eq
  rw [Plan.rowCount_eq]
  omega

private theorem port_val (j : Fin rs.length) (p : Fin (2 * size b (rs.get j))) :
    (Assembly.ports (addr b rs j) p).val = 2 * (starts b rs).get j + p.val := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (requestEquiv _).surjective p
  rw [Assembly.ports_apply, requestEquiv_val, addr_val, requestEquiv_val]
  omega

/-- Build one relocation per job, then one physical port per gather lane. -/
def requests (b : ℕ) (rs : List Region) (req : List Graph.Address) :=
  let offsets := starts b rs
  let regions := rs.toArray
  let jobs := rs.length
  let ports := Vector.ofFn fun j : Fin jobs =>
    let r := regions[j.val]'(by simp [jobs, regions])
    let row := offsets.get j
    let first := 2 * copies b r
    let stop := 2 * size b r
    have fits : row + size b r ≤ volume b rs := by
      simpa only [r, regions, List.getElem_toArray, List.get_eq_getElem] using bound b rs j
    fun i : ℕ =>
      if h : first + i < stop then
        some (⟨2 * row + (first + i), by omega⟩ : Fin (2 * volume b rs))
      else none
  req.toArray.map fun a => if h : a.job < jobs then ports[a.job] a.port else none

theorem requests_eq (req : List Graph.Address) :
    requests b rs req = req.toArray.map (physical b rs) := by
  refine congrArg (req.toArray.map ·) (funext fun a => ?_)
  simp only [physical, syntaxPort, List.getElem_toArray, Vector.getElem_ofFn,
    List.get_eq_getElem]
  split_ifs <;> simp only [Option.some.injEq, Fin.ext_iff, port_val]

variable (k : Kernel rule (volume b rs))

/-- Issue a gather to the live memory of an accepted batch. Checks on
the addresses are static and can be performed during compilation. -/
def emit (mem : Memory k.memory k.width) (req : List Graph.Address) : Option Labels :=
  if fit : req.length ≤ 2 * volume b rs then
    let table := requests b rs req
    let cell (i : Fin req.length) := table[i.val]'(by simp [table, requests_eq])
    if valid : ∀ i, (cell i).isSome then
      let port i := (cell i).get (valid i)
      ((k.gather fit port).run rule mem).map fun out =>
        ⟨_, k.solver.layout.finish.peel.binary.children out.memory, fun i =>
          if h : i < req.length then some (out.memory ((k.destination fit).cell ⟨i, h⟩)).val
          else none, out.usage⟩
    else none
  else none

variable {k} {net : Wiring rs.length (volume b rs) b}
  {start : Fin (volume b rs) → ScopedRow (volume b rs)}
  {mem : Memory k.memory k.width} {g : Signature} {req : List Graph.Address}

theorem emit_work {labels : Labels} (ok : emit k mem req = some labels) :
    labels.usage.work ≤ k.workers * labels.usage.time := by
  unfold emit at ok
  split at ok
  case isFalse => contradiction
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp ok
  have cap := k.capacity_solver
  simpa only [max_eq_right (show 1 ≤ k.workers by omega)] using (Program.work_bounds ran).2

private theorem table_of_complete (done : k.verdict net mem = .complete g) :
    k.solver.layout.Accepts mem ∧
      ∃ j : Fin (3 * volume b rs), g = ⟨_, j, k.solver.layout.finish.peel.binary.children mem⟩ := by
  by_cases ok : k.solver.layout.Accepts mem
  · simp only [Kernel.verdict, output, ite_eq_left ok] at done
    split at done
    · cases done
      exact ⟨ok, _, rfl⟩
    · contradiction
  · simp [Kernel.verdict, output, ok] at done

theorem emit_spec {Base X : Type*} (finish : k.Finished net start Base X mem)
    (done : k.verdict net mem = .complete g) (fit : req.length ≤ 2 * volume b rs)
    (readable : ∀ a ∈ req, (a.read (views b rs (output k.solver.layout mem))).isSome) :
    ∃ out, emit k mem req = some out ∧
      out.usage ≤ Kernel.gatherLimit req.length k.memory ∧
      out.Matches g (views b rs (output k.solver.layout mem)) req := by
  obtain ⟨accepted, root⟩ := table_of_complete done
  have valid (i : Fin req.length) : (physical b rs (req.get i)).isSome := by
    have ok := readable _ (List.get_mem req i)
    rw [read_eq] at ok
    cases eq : physical b rs (req.get i) with
    | none => rw [eq] at ok; contradiction
    | some => rfl
  let port (i) := (physical b rs (req.get i)).get (valid i)
  obtain ⟨out, ran, _, cost, keep, copied⟩ := k.gather_spec fit port mem
  unfold emit
  rw [dite_eq_left fit]
  dsimp only
  simp only [requests_eq, Array.getElem_map, List.getElem_toArray, ← List.get_eq_getElem,
    dite_eq_left valid]
  rw [show (k.gather fit _).run rule mem = some out from ran, Option.map_some]
  refine ⟨_, rfl, cost, ⟨?_, readable, fun i => ?_⟩⟩
  · dsimp only
    rw [keep]
    exact root
  dsimp only [Labels.read]
  split
  · rename_i h
    let j : Fin req.length := ⟨i, h⟩
    have pos : physical b rs (req.get j) = some (port j) := (Option.some_get _).symm
    rw [copied j]
    simp only [keep, List.getElem?_eq_getElem h, Option.bind_eq_bind,
      Option.bind_some, read_eq]
    rw [show physical b rs req[i] = some (port j) from pos, Option.bind_some, output,
      ite_eq_left accepted]
    have good := finish.labels_lt done (port j)
    dsimp only
    split_ifs <;> first | rfl | contradiction
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

end Batch

end Cslib.LambdaCalculus.HindleyMilner
