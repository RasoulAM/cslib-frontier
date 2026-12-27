/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Placement
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Wiring

/-!
# Executable routing for polymorphic uses

The job containing a reference knows which signature it reads. In the
combined table each copy occupies the same addresses on every pass.
Routing these addresses requires no information from type inference.

## Main results

* `RoundTable.network` computes the wiring, with the specified output job.
* `RoundTable.realizes` proves that all snapshots have the correct solver
  input rows and dependencies.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped ScopedRow IndexedTypeGraph

namespace RoundTable

section

variable {b : ℕ} {r : Region}

/-- Relative row of the `i`-th descriptor at use `j`. -/
private def atUse (j : Fin r.reads.length) (i : Fin (b + 1)) : Fin (size b r) :=
  (finProdFinEquiv (j, i)).castAdd (Region.term 0 0 r).nodeCount

private theorem atUse_val (j : Fin r.reads.length) (i : Fin (b + 1)) :
    (atUse (r := r) j i).val = (b + 1) * j.val + i.val := by
  change i.val + (b + 1) * j.val = _
  omega

private theorem refresh_use (table : ℕ → Slot b) (j : Fin r.reads.length) (i : Fin (b + 1)) :
    (refresh table r).rows (atUse j i) =
      (table (r.reads.get j)).edges.row (atUse j) i := by
  have eq : (refresh table r).rows (atUse j i) =
      (inputs table r).edges.row (Fin.castAdd (Region.term 0 0 r).nodeCount)
        (finProdFinEquiv (j, i)) := by
    dsimp only [refresh, atUse]
    erw [Fin.addCases_left]
  erw [eq, Arrows.row, Arrows.row]
  simp only [inputs, Pool.uniform_edges, List.getElem_toArray, ← List.get_eq_getElem]
  cases (table (r.reads.get j)).edges i with
  | none => rfl
  | some ab => cases ab; rfl

end

variable (b : ℕ) (rs : List Region) (last : Fin rs.length)

/-- Each row stores the index of its job. -/
private def owners := column b rs fun j => Vector.replicate _ j

private theorem owners_addr (j : Fin rs.length) (i : Fin (size b (rs.get j))) :
    (owners b rs).get (addr b rs j i) = j := by
  rw [owners, column_addr, Vector.getElem_replicate]

private theorem inside (i : Fin (volume b rs)) (j : Fin rs.length) :
    (owners b rs).get i = j ↔
      (starts b rs).get j ≤ i.val ∧ i.val < (starts b rs).get j + size b (rs.get j) := by
  constructor
  · obtain ⟨⟨l, k⟩, rfl⟩ := (place b rs).surjective i
    change (owners b rs).get (addr b rs l k) = j → _
    rw [owners_addr]
    rintro rfl
    change (starts b rs).get l ≤ (addr b rs l k).val ∧
      (addr b rs l k).val < (starts b rs).get l + size b (rs.get l)
    rw [addr_val]
    omega
  · rintro ⟨lo, hi⟩
    let k : Fin (size b (rs.get j)) := ⟨i.val - (starts b rs).get j, by omega⟩
    have eq : addr b rs j k = i := Fin.ext (by rw [addr_val]; dsimp [k]; omega)
    rw [← eq, owners_addr]

private def results : Vector (Fin (volume b rs)) rs.length :=
  let offsets := starts b rs
  Vector.ofFn fun j =>
    let i := resultRow b (rs.get j)
    ⟨offsets.get j + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (bound b rs j)⟩

private theorem results_eq (j : Fin rs.length) :
    (results b rs)[j.val] = addr b rs j (resultRow b (rs.get j)) := by
  apply Fin.ext
  simp only [results, Vector.getElem_ofFn, addr_val]

/-- Layout computed once for all passes. -/
private def directory : Directory rs.length (volume b rs) :=
  let offsets := starts b rs
  let ends := Vector.ofFn fun j => offsets.get j + size b (rs.get j)
  let roots := results b rs
  { owner := (owners b rs).get
    start := offsets.get
    stop j := ends[j.val]
    result j := roots[j.val]
    interval := by simpa only [ends, Vector.getElem_ofFn] using inside b rs
    fits := by simpa only [ends, Vector.getElem_ofFn] using bound b rs
    result_inside j := by
      rw [show roots[j.val] = _ from results_eq b rs j, owners_addr] }

/-- Construct the wires once per job. The references and the block offset
are shared by all rows of the job. Scoped references never need the
fallback to the output job. -/
private def routes :=
  let offsets := starts b rs
  let jobs := rs.length
  column b rs fun j =>
    let r := rs.get j
    let ids := r.reads.toArray
    let offset := offsets.get j
    let count := copies b r
    let copy (x : Fin count) : Option (Wire rs.length (volume b rs) b) :=
      let p := (finProdFinEquiv (m := r.reads.length) (n := b + 1)).symm x
      let id := ids[p.1.val]'(by simp [ids])
      have space : offset + (b + 1) * p.1.val + (b + 1) ≤ volume b rs := by
        have room := Nat.mul_le_mul_left (b + 1) p.1.isLt
        rw [Nat.mul_succ, Nat.mul_comm (b + 1) r.reads.length] at room
        have cap : offset + size b r ≤ volume b rs := bound b rs j
        unfold size at cap
        omega
      some { source := if h : id < jobs then ⟨id, h⟩ else last
             base := offset + (b + 1) * p.1.val
             index := p.2
             fits := space }
    Vector.ofFn (Fin.addCases (m := count) copy (fun _ => none))

private theorem at_term (j : Fin rs.length) (i : Fin (Region.term 0 0 (rs.get j)).nodeCount) :
    (routes b rs last).get (addr b rs j (i.natAdd (copies b (rs.get j)))) = none := by
  erw [routes, column_addr, Vector.getElem_ofFn, Fin.addCases_right]

private theorem cases_row (i : Fin (volume b rs)) :
    (∃ j u k, i = addr b rs j (atUse u k)) ∨
      ∃ j k, i = addr b rs j (Fin.natAdd (copies b (rs.get j)) k) := by
  obtain ⟨⟨j, k⟩, rfl⟩ := (place b rs).surjective i
  change Fin (copies b (rs.get j) + (Region.term 0 0 (rs.get j)).nodeCount) at k
  induction k using Fin.addCases with
  | left x =>
    obtain ⟨⟨u, y⟩, rfl⟩ :=
      (finProdFinEquiv (m := (rs.get j).reads.length) (n := b + 1)).surjective x
    exact .inl ⟨j, u, y, rfl⟩
  | right i => exact .inr ⟨j, i, rfl⟩

/-- Compute the wiring from the compiled jobs and the index of the answer. -/
def network : Wiring rs.length (volume b rs) b where
  toDirectory := directory b rs
  route := (routes b rs last).get
  last := last

/-- The initial table. All reference slots are blank. -/
def input := join b rs (fun j => template b (rs.get j))

private theorem relocate_row {n l a : ℕ} (f : Fin n → Fin l) (atRow : Fin a → Fin n)
    (edges : Arrows a) (i : Fin a) :
    Assembly.relocate f (edges.row atRow i) = edges.row (f ∘ atRow) i := by
  cases eq : edges i <;> simp [Arrows.row, eq, Assembly.relocate]

variable {rs} (ord : Plan.Each (Region.Scoped 0) 0 rs)

include ord in
private theorem at_call (j : Fin rs.length) (u : Fin (rs.get j).reads.length)
    (i : Fin (b + 1)) :
    ∃ w, (routes b rs last).get (addr b rs j (atUse u i)) = some w ∧
      w.source.val = (rs.get j).reads.get u ∧ w.index = i ∧
      w.addr = addr b rs j ∘ atUse u := by
  have h : (rs.get j).Scoped 0 j := by
    simpa using ord j.val _ (List.getElem?_eq_getElem j.isLt)
  have lt := (h.read_lt _ (List.get_mem _ u)).trans j.isLt
  erw [routes, column_addr, Vector.getElem_ofFn]
  dsimp only [atUse]
  erw [Fin.addCases_left]
  simp only [Equiv.symm_apply_apply, List.getElem_toArray, ← List.get_eq_getElem, dite_eq_left lt]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  funext k
  apply Fin.ext
  rw [Function.comp_apply, addr_val, atUse_val]
  exact Nat.add_assoc ..

include ord in
theorem update_rows (table : ℕ → Slot b) :
    (network b rs last).rows (input b rs).get table =
      (join b rs (fun j => refresh table (rs.get j))).get := by
  funext i
  simp only [Wiring.rows, network]
  rcases cases_row b rs i with ⟨j, u, k, rfl⟩ | ⟨j, k, rfl⟩
  · obtain ⟨w, get, src, idx, route⟩ := at_call b last ord j u k
    rw [get, join_addr]
    dsimp only
    erw [refresh_use, relocate_row, src, idx, route]
  · erw [at_term, join_addr]
    dsimp only [input]
    erw [join_addr, refresh_term]

include ord in
private theorem valid (table : ℕ → Slot b) :
    ∃ v : Valid rs table ((network b rs last).rows (input b rs).get table),
      ∀ j, v.result j = (network b rs last).entry j := by
  rw [update_rows b last ord]
  obtain ⟨v, ports⟩ := valid_batch b ord table
  refine ⟨v, fun j => ?_⟩
  rw [ports, jobRoot, Assembly.ports_result, Directory.entry, network]
  exact congrArg resultPort (results_eq b rs j).symm

include ord in
private theorem partition (table : ℕ → Slot b) :
    RowPartition ((network b rs last).rows (input b rs).get table) (network b rs last).owner := by
  rw [update_rows b last ord]
  let arr := assembly b rs (fun j => refresh table (rs.get j))
  have eq : arr.owner = some ∘ (network b rs last).owner := by
    funext i
    obtain ⟨⟨j, x⟩, rfl⟩ := (place b rs).surjective i
    have own := arr.owner_addr j x
    exact own.trans (congrArg some (owners_addr b rs j x).symm)
  have h := arr.partition
  rw [eq] at h
  intro i
  have a := h i
  cases row : (join b rs (fun j => refresh table (rs.get j))).get i <;>
    rw [row] at a <;> simpa only [Function.comp_apply, Option.some.injEq] using! a

include ord in
theorem realizes : (network b rs last).Realizes rs (input b rs).get := by
  refine ⟨valid b last ord, partition b last ord, ?_⟩
  change ∀ j l, l ∈ (rs.get j).reads ↔ ∃ i w, (owners b rs).get i = j ∧
    (routes b rs last).get i = some w ∧ w.source.val = l
  intro j l
  constructor
  · intro read
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp read
    obtain ⟨w, get, src, _⟩ := at_call b last ord j u 0
    exact ⟨_, w, owners_addr b rs j (atUse u 0), get, src⟩
  · rintro ⟨i, w, job, get, rfl⟩
    rcases cases_row b rs i with ⟨a, u, k, rfl⟩ | ⟨a, k, rfl⟩
    · rw [owners_addr] at job
      subst a
      obtain ⟨v, route, src, _⟩ := at_call b last ord j u k
      rw [route] at get
      obtain rfl := Option.some.inj get
      rw [src]
      exact List.get_mem _ _
    · rw [at_term] at get
      cases get

@[simp] theorem network_last : (network b rs last).last = last := by rfl

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
