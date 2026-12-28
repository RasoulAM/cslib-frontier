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
Routing these addresses requires no information from type inference,
and rejects any out-of-bounds, self, or forward reference.

## Main results

* `RoundTable.network` computes the validated wiring, with the specified output job.
* `RoundTable.network_isSome_iff` characterizes when routing succeeds as strict
  backward-only references.
* `RoundTable.source_lt_owner` certifies that every wire in a validated network reads
  from a strictly earlier job than its row owner.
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

/-- Construct the wires once per job when every reference points to a strictly
earlier job, returning `none` on any out-of-bounds, self, or forward reference. -/
private def routes :
    Option (Vector (Option (Wire rs.length (volume b rs) b)) (volume b rs)) :=
  if h : ∀ j : Fin rs.length, ∀ id ∈ (rs.get j).reads, id < j.val then
    let offsets := starts b rs
    some <| column b rs fun j =>
      let r := rs.get j
      let ids := r.reads.toArray
      let offset := offsets.get j
      let count := copies b r
      let copy (x : Fin count) : Option (Wire rs.length (volume b rs) b) :=
        let p := (finProdFinEquiv (m := r.reads.length) (n := b + 1)).symm x
        let id := ids[p.1.val]'(by simp [ids])
        have id_mem : id ∈ r.reads := by
          simpa only [id, ids, List.getElem_toArray] using List.getElem_mem p.1.isLt
        have id_lt : id < rs.length := (h j id id_mem).trans j.isLt
        have space : offset + (b + 1) * p.1.val + (b + 1) ≤ volume b rs := by
          have room := Nat.mul_le_mul_left (b + 1) p.1.isLt
          rw [Nat.mul_succ, Nat.mul_comm (b + 1) r.reads.length] at room
          have cap : offset + size b r ≤ volume b rs := bound b rs j
          unfold size at cap
          omega
        some { source := ⟨id, id_lt⟩
               base := offset + (b + 1) * p.1.val
               index := p.2
               fits := space }
      Vector.ofFn (Fin.addCases (m := count) copy (fun _ => none))
  else none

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

/-- Compute the validated static wiring from the compiled jobs and the index of
the answer, returning `none` if any job references a non-preceding job index. -/
def network : Option (Wiring rs.length (volume b rs) b) :=
  (routes b rs).map fun r =>
    { toDirectory := directory b rs
      route := r.get
      last := last }

/-- Routing succeeds iff every reference in each job points to a strictly earlier job. -/
theorem network_isSome_iff :
    (network b rs last).isSome ↔ ∀ j : Fin rs.length, ∀ id ∈ (rs.get j).reads, id < j.val := by
  unfold network routes
  by_cases h : ∀ j : Fin rs.length, ∀ id ∈ (rs.get j).reads, id < j.val
  · rw [dite_eq_left h]
    simp only [Option.map_some, Option.isSome_some, true_iff]
    exact h
  · rw [dite_eq_right h]
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact h

/-- The initial table. All reference slots are blank. -/
def input := join b rs (fun j => template b (rs.get j))

private theorem relocate_row {n l a : ℕ} (f : Fin n → Fin l) (atRow : Fin a → Fin n)
    (edges : Arrows a) (i : Fin a) :
    Assembly.relocate f (edges.row atRow i) = edges.row (f ∘ atRow) i := by
  cases eq : edges i <;> simp [Arrows.row, eq, Assembly.relocate]

/-- Every well-scoped job table admits a validated static wiring. -/
theorem exists_network {b : ℕ} {rs : List Region} (last : Fin rs.length)
    (ord : Plan.Each (Region.Scoped 0) 0 rs) :
    ∃ net, network b rs last = some net := by
  apply Option.isSome_iff_exists.mp
  rw [network_isSome_iff]
  intro j id hid
  have h : (rs.get j).Scoped 0 j.val := by
    simpa using ord j.val _ (List.getElem?_eq_getElem j.isLt)
  exact h.read_lt id hid

private theorem at_term {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (hn : network b rs last = some net)
    (j : Fin rs.length) (i : Fin (Region.term 0 0 (rs.get j)).nodeCount) :
    net.route (addr b rs j (i.natAdd (copies b (rs.get j)))) = none := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hn
  unfold routes at hr
  split at hr
  · obtain rfl := Option.some.inj hr.symm
    dsimp only
    erw [column_addr, Vector.getElem_ofFn, Fin.addCases_right]
  · cases hr

private theorem at_call {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (hn : network b rs last = some net)
    (j : Fin rs.length) (u : Fin (rs.get j).reads.length) (i : Fin (b + 1)) :
    ∃ w, net.route (addr b rs j (atUse u i)) = some w ∧
      w.source.val = (rs.get j).reads.get u ∧ w.index = i ∧
      w.addr = addr b rs j ∘ atUse u ∧ w.source.val < j.val := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hn
  unfold routes at hr
  split at hr
  · rename_i hback
    obtain rfl := Option.some.inj hr.symm
    dsimp only [atUse]
    erw [column_addr, Vector.getElem_ofFn, Fin.addCases_left]
    simp only [Equiv.symm_apply_apply, List.getElem_toArray, ← List.get_eq_getElem]
    refine ⟨_, rfl, rfl, rfl, ?_, hback j _ (List.get_mem _ u)⟩
    funext k
    apply Fin.ext
    rw [Function.comp_apply, addr_val, atUse_val]
    exact Nat.add_assoc ..
  · cases hr

/-- Every wire in a validated network reads from a strictly earlier job than its row owner. -/
theorem source_lt_owner {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (hn : network b rs last = some net)
    {i : Fin (volume b rs)} {w : Wire rs.length (volume b rs) b}
    (hw : net.route i = some w) :
    w.source.val < (net.owner i).val := by
  have hown : net.owner = (owners b rs).get := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hn
    rfl
  rcases cases_row b rs i with ⟨j, u, k, rfl⟩ | ⟨j, k, rfl⟩
  · obtain ⟨v, hv, _, _, _, hlt⟩ := at_call hn j u k
    obtain rfl := Option.some.inj (hw.symm.trans hv)
    rw [hown, owners_addr]
    exact hlt
  · rw [at_term hn] at hw
    cases hw

/-- Refreshing a validated network's rows at any slot table equals the joined refreshed jobs. -/
theorem update_rows {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (hn : network b rs last = some net)
    (table : ℕ → Slot b) :
    net.rows (input b rs).get table =
      (join b rs (fun j => refresh table (rs.get j))).get := by
  funext i
  unfold Wiring.rows
  rcases cases_row b rs i with ⟨j, u, k, rfl⟩ | ⟨j, k, rfl⟩
  · obtain ⟨w, get, src, idx, route, _⟩ := at_call hn j u k
    rw [get, join_addr]
    dsimp only
    erw [refresh_use, relocate_row, src, idx, route]
  · erw [at_term hn, join_addr]
    dsimp only [input]
    erw [join_addr, refresh_term]

private theorem valid {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (ord : Plan.Each (Region.Scoped 0) 0 rs)
    (hn : network b rs last = some net) (table : ℕ → Slot b) :
    ∃ v : Valid rs table (net.rows (input b rs).get table),
      ∀ j, v.result j = net.entry j := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hn
  rw [update_rows (Option.map_eq_some_iff.mpr ⟨r, hr, rfl⟩)]
  obtain ⟨v, ports⟩ := valid_batch b ord table
  refine ⟨v, fun j => ?_⟩
  rw [ports, jobRoot, Assembly.ports_result, Directory.entry]
  exact congrArg resultPort (results_eq b rs j).symm

private theorem partition {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (hn : network b rs last = some net)
    (table : ℕ → Slot b) :
    RowPartition (net.rows (input b rs).get table) net.owner := by
  have hown : net.owner = (owners b rs).get := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hn
    rfl
  rw [update_rows hn]
  let arr := assembly b rs (fun j => refresh table (rs.get j))
  have eq : arr.owner = some ∘ net.owner := by
    funext i
    obtain ⟨⟨j, x⟩, rfl⟩ := (place b rs).surjective i
    have own := arr.owner_addr j x
    rw [hown]
    exact own.trans (congrArg some (owners_addr b rs j x).symm)
  have h := arr.partition
  rw [eq] at h
  intro i
  have a := h i
  cases row : (join b rs (fun j => refresh table (rs.get j))).get i <;>
    rw [row] at a <;> simpa only [Function.comp_apply, Option.some.injEq] using! a

/-- A validated network on a well-scoped job table realizes all snapshots and dependencies. -/
theorem realizes {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (ord : Plan.Each (Region.Scoped 0) 0 rs)
    (hn : network b rs last = some net) :
    net.Realizes rs (input b rs).get := by
  have hown : net.owner = (owners b rs).get := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hn
    rfl
  refine ⟨valid ord hn, partition hn, ?_⟩
  intro j l
  constructor
  · intro read
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp read
    obtain ⟨w, get, src, _⟩ := at_call hn j u 0
    exact ⟨_, w, hown ▸ owners_addr b rs j (atUse u 0), get, src⟩
  · rintro ⟨i, w, job, get, rfl⟩
    rcases cases_row b rs i with ⟨a, u, k, rfl⟩ | ⟨a, k, rfl⟩
    · rw [hown, owners_addr] at job
      subst a
      obtain ⟨v, route, src, _⟩ := at_call hn j u k
      rw [route] at get
      obtain rfl := Option.some.inj get
      rw [src]
      exact List.get_mem _ _
    · rw [at_term hn] at get
      cases get

/-- Any constructed network records `last` as its distinguished answer job. -/
theorem network_last {b : ℕ} {rs : List Region} {last : Fin rs.length}
    {net : Wiring rs.length (volume b rs) b} (hn : network b rs last = some net) :
    net.last = last := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hn
  rfl

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
