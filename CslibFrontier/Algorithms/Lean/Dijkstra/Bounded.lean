/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Client
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Tactic.Linarith

/-!
# Dijkstra's algorithm from several vertices, with a bound

A variant of `Cslib.Algorithms.Lean.Dijkstra.dijkstra` over the same interfaces. It starts from
several vertices at given distances, and it goes on from a vertex only if its distance is below a
bound for that vertex. The bound is the weight of the first edge out of the vertex, which is a loop.
So it needs no table of its own, and reading it is an edge query. Relaxing the loop has no effect.

## Main definitions

* `Cslib.Algorithms.Lean.Dijkstra.boundedDijkstra`: the client.
* `Cslib.Algorithms.Lean.Dijkstra.Passes`: the lengths of the walks that the search may follow.

## Main results

* `Cslib.Algorithms.Lean.Dijkstra.boundedDijkstra_spec`: every operation is admissible, the
  distances found are closed and belong to such walks, and the operations are counted by kind.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Dijkstra

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue

variable {n K V : ℕ}

/-- Reach the given vertices at the given distances: an unreached vertex is inserted into the queue,
and a reached vertex whose distance improves has its key decreased. -/
def seed : List (Fin n × ℕ) → (spec n K V).Client Unit
  | [] => pure ()
  | (v, d) :: l => relaxDist v d >>= fun _ => seed l

/-- Seeding a single entry `(v, d)` relaxes `v` to distance `d`. -/
theorem seed_singleton (v : Fin n) (d : ℕ) :
    seed (K := K) (V := V) [(v, d)] = relaxDist v d := by
  simp [seed]

/-- One round: extract a vertex of least key, and relax the edges out of it if its distance is below
its bound. The answer is the number of rounds left, `0` if the queue was empty. -/
def boundedRound (k : ℕ) : (spec n K V).Client ℕ := do
  match ← queue .extractMin with
  | none => pure 0
  | some (u, du) =>
    let e ← edge u 0
    if du < e.2 then
      scan u du
      pure (k - 1)
    else pure (k - 1)

/-- The main loop, for at most `k` rounds. -/
def boundedLoop : ℕ → (spec n K V).Client Unit
  | 0 => pure ()
  | k + 1 => do
    match ← queue .extractMin with
    | none => pure ()
    | some (u, du) =>
      let e ← edge u 0
      if du < e.2 then
        scan u du
        boundedLoop k
      else boundedLoop k

/-- **Dijkstra's algorithm with a bound**, from the vertices in `l` at the distances there. -/
def boundedDijkstra (l : List (Fin n × ℕ)) : (spec n K V).Client Unit :=
  seed l >>= fun _ => boundedLoop n

/-- A positive loop is one round and the rest. -/
theorem boundedLoop_eq_round {a : ℕ} (ha : a ≠ 0) :
    boundedLoop (n := n) (K := K) (V := V) a = boundedRound a >>= boundedLoop := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [boundedLoop]
  unfold boundedRound
  simp only [bind_assoc]
  congr 1 with e : 1
  rcases e with _ | ⟨u, du⟩
  · rfl
  · simp only [bind_assoc]
    congr 1 with e : 1
    split_ifs <;> simp only [bind_assoc, pure_bind, Nat.succ_sub_one]

/-- `w` is the length of a walk to the vertex from one in `l`, with the distance there added, that
leaves each vertex at a length below its bound. -/
inductive Passes (adj : AdjacencyList.State n) (β : Fin n → ℕ) (l : List (Fin n × ℕ)) :
    Fin n → ℕ → Prop
  | seed {v d} : (v, d) ∈ l → Passes adj β l v d
  | edge {u v d c} : Passes adj β l u d → d < β u → (v, c) ∈ (adj u).tail →
    Passes adj β l v (d + c)

section Proof

variable (rate : OpKind → ℕ) {adj : AdjacencyList.State n} {β : Fin n → ℕ} {l : List (Fin n × ℕ)}

private theorem scanMap_cons (du : ℕ) (e : Fin n × ℕ) (es : List (Fin n × ℕ))
    (dm : Dictionary.State n) : scanMap du (e :: es) dm =
      scanMap du es (Function.update dm e.1 (some (match dm e.1 with
        | none => du + e.2
        | some d => min (du + e.2) d))) := by
  simp only [scanMap, List.foldl_cons]
  congr 2
  cases dm e.1 <;> rfl

/-- A distance after a scan is an old one or goes along an edge. -/
private theorem of_scanMap {du : ℕ} {es : List (Fin n × ℕ)} {dm : Dictionary.State n} {v : Fin n}
    {w : ℕ} (h : scanMap du es dm v = some w) : dm v = some w ∨ ∃ c, (v, c) ∈ es ∧ w = du + c := by
  induction es generalizing dm with
  | nil => exact .inl h
  | cons e es ih =>
    rw [scanMap_cons] at h
    rcases ih h with h | ⟨c, hc, rfl⟩
    · rcases eq_or_ne v e.1 with rfl | hv
      · rw [Function.update_self] at h
        cases hd : dm e.1 with
        | none => exact .inr ⟨e.2, by simp, by simpa [hd] using h.symm⟩
        | some d =>
          rw [hd] at h
          rcases min_choice (du + e.2) d with hm | hm <;> simp only [hm, Option.some.injEq] at h
          exacts [.inr ⟨e.2, by simp, h.symm⟩, .inl (by rw [h])]
      · exact .inl (by rwa [Function.update_of_ne hv] at h)
    · exact .inr ⟨c, List.mem_cons_of_mem _ hc, rfl⟩

/-- A scan does not increase a distance. -/
private theorem scanMap_le {du : ℕ} (es : List (Fin n × ℕ)) {dm : Dictionary.State n} {v : Fin n}
    {w : ℕ} (h : dm v = some w) : ∃ w' ≤ w, scanMap du es dm v = some w' := by
  induction es generalizing dm w with
  | nil => exact ⟨w, le_rfl, h⟩
  | cons e es ih =>
    rw [scanMap_cons]
    rcases eq_or_ne v e.1 with rfl | hv
    · obtain ⟨w', hw, h'⟩ := ih (dm := Function.update dm e.1 (some (min (du + e.2) w)))
        (Function.update_self ..)
      exact ⟨w', hw.trans (min_le_right _ _), by simpa only [h] using h'⟩
    · exact ih (by rwa [Function.update_of_ne hv])

/-- After a scan, every edge is relaxed. -/
private theorem scanMap_edge {du : ℕ} {es : List (Fin n × ℕ)} {dm : Dictionary.State n} {v : Fin n}
    {c : ℕ} (h : (v, c) ∈ es) : ∃ w ≤ du + c, scanMap du es dm v = some w := by
  induction es generalizing dm with
  | nil => simp at h
  | cons e es ih =>
    rw [scanMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · dsimp only
      obtain ⟨x, hx, hx'⟩ : ∃ x ≤ du + c, (match dm v with
          | none => du + c
          | some d => min (du + c) d) = x := by
        cases dm v <;> simp
      obtain ⟨w, hw, h'⟩ := scanMap_le (du := du) es (Function.update_self v (some x) dm)
      exact ⟨w, hw.trans hx, by rw [hx']; exact h'⟩
    · exact ih h

/-- What holds before each round, with `T` the vertices extracted so far. -/
private structure BoundedInv (adj : AdjacencyList.State n) (β : Fin n → ℕ) (l : List (Fin n × ℕ))
    (K : ℕ) (T : Finset (Fin n)) (dm : Dictionary.State n) : Prop where
  reached {v} : v ∈ T → dm v ≠ none
  passes {v d} : dm v = some d → Passes adj β l v d
  le {v d} : dm v = some d → d ≤ K
  start {v d} : (v, d) ∈ l → ∃ d' ≤ d, dm v = some d'
  closed {u v d c} : u ∈ T → dm u = some d → d < β u → (v, c) ∈ adj u →
    ∃ d' ≤ d + c, dm v = some d'
  order {u v d d'} : u ∈ T → v ∉ T → dm u = some d → dm v = some d' → d ≤ d'

private theorem BoundedInv.visit {T : Finset (Fin n)} {dm : Dictionary.State n}
    (h : BoundedInv adj β l K T dm) (hβ : ∀ u, (adj u).head? = some (u, β u))
    (hK : ∀ u v c, (v, c) ∈ adj u → β u + c ≤ K + 1) {u : Fin n}
    {du : ℕ} (hu : u ∉ T) (hdu : dm u = some du)
    (hmin : ∀ v d, v ∉ T → dm v = some d → du ≤ d) :
    (du < β u → ∀ v c, (v, c) ∈ adj u → v ∈ insert u T → ∃ dv, dm v = some dv ∧ dv ≤ du + c) ∧
      BoundedInv adj β l K (insert u T) (if du < β u then scanMap du (adj u) dm else dm) := by
  have hT {v d} (hv : v ∈ insert u T) (hd : dm v = some d) : d ≤ du := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (Option.some.inj (hd.symm.trans hdu)).le
    · exact h.order hv hu hd hdu
  have hr {v} (hv : v ∈ insert u T) : ∃ d, dm v = some d := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    exacts [⟨du, hdu⟩, Option.ne_none_iff_exists'.mp (h.reached hv)]
  refine ⟨fun _ v c _ hv => (hr hv).imp fun d hd =>
    ⟨hd, (hT hv hd).trans (Nat.le_add_right ..)⟩, ?_⟩
  split_ifs with hg
  · -- extracted vertices keep their distances
    have old {v} (hv : v ∈ insert u T) : scanMap du (adj u) dm v = dm v := by
      obtain ⟨d, hd⟩ := hr hv
      obtain ⟨d', hle, hd'⟩ := scanMap_le (du := du) (adj u) hd
      rw [hd', hd]
      rcases of_scanMap hd' with e | ⟨c, -, rfl⟩
      · exact e.symm.trans hd
      · have := hT hv hd
        congr 1
        omega
    refine ⟨fun hv => ?_, fun hd => ?_, fun hd => ?_, fun hl => ?_, fun hv hd hβ hc => ?_,
      fun hv hv' hd hd' => ?_⟩
    · obtain ⟨d, hd⟩ := hr hv
      simp [old hv, hd]
    · rename_i v d
      by_cases hv : v ∈ insert u T
      · exact h.passes (old hv ▸ hd)
      rcases of_scanMap hd with e | ⟨c, hc, rfl⟩
      · exact h.passes e
      refine .edge (h.passes hdu) hg ?_
      rw [← List.cons_head?_tail (hβ u), List.mem_cons] at hc
      exact hc.resolve_left fun e => hv (by obtain ⟨rfl, -⟩ := Prod.ext_iff.mp e; simp)
    · rcases of_scanMap hd with e | ⟨c, hc, rfl⟩
      · exact h.le e
      · have := hK _ _ _ hc
        omega
    · obtain ⟨d, hd, e⟩ := h.start hl
      obtain ⟨d', hd', e'⟩ := scanMap_le (du := du) (adj u) e
      exact ⟨d', hd'.trans hd, e'⟩
    · rw [old hv] at hd
      rcases Finset.mem_insert.mp hv with rfl | hv
      · obtain rfl := Option.some.inj (hd.symm.trans hdu)
        exact scanMap_edge hc
      · obtain ⟨d, hle, e⟩ := h.closed hv hd hβ hc
        obtain ⟨d', hd', e'⟩ := scanMap_le (du := du) (adj u) e
        exact ⟨d', hd'.trans hle, e'⟩
    · rw [old hv] at hd
      refine (hT hv hd).trans ?_
      rcases of_scanMap hd' with e | ⟨c, -, rfl⟩
      exacts [hmin _ _ (fun hw => hv' (Finset.mem_insert_of_mem hw)) e, Nat.le_add_right ..]
  · refine ⟨fun hv => ?_, h.passes, h.le, h.start, fun hv hd hβ hc => ?_, fun hv hv' hd hd' => ?_⟩
    · obtain ⟨d, hd⟩ := hr hv
      simp [hd]
    · rcases Finset.mem_insert.mp hv with rfl | hv
      exacts [absurd (Option.some.inj (hd.symm.trans hdu) ▸ hβ) hg, h.closed hv hd hβ hc]
    · exact (hT hv hd).trans (hmin _ _ (fun hw => hv' (Finset.mem_insert_of_mem hw)) hd')

private theorem boundedLoop_runs (hβ : ∀ u, (adj u).head? = some (u, β u))
    (hK : ∀ u v c, (v, c) ∈ adj u → β u + c ≤ K + 1) (hV : K < V)
    (pU k : ℕ) : ∀ (T : Finset (Fin n)) (dm : Dictionary.State n), BoundedInv adj β l K T dm →
      n - T.card ≤ k → ∃ T' dist, BoundedInv adj β l K T' dist ∧ (∀ v ∉ T', dist v = none) ∧
        ClientRuns rate pU 0 (syncQ T dm, dm, adj) (boundedLoop (K := K) (V := V) k)
          (IndexedMinPQ.empty n, dist, adj)
          (k * (rate .extractMin + 2 * rate .graph) +
            (∑ v ∈ Tᶜ, (adj v).length) * edgeRate rate pU 0) := by
  induction k with
  | zero =>
    intro T dm h hk
    obtain rfl : T = Finset.univ := Finset.eq_univ_of_card T
      (le_antisymm (by simpa using T.card_le_univ) (by simp only [Fintype.card_fin]; omega))
    exact ⟨_, dm, h, fun v hv => absurd (Finset.mem_univ v) hv,
      (funext fun _ => by simp [syncQ, IndexedMinPQ.empty] :
        syncQ Finset.univ dm = IndexedMinPQ.empty n) ▸
        (ClientRuns.pure rate _).mono rate (Nat.zero_le _)⟩
  | succ k ih =>
    intro T dm h hk
    rw [boundedLoop]
    rcases hf : IndexedMinPQ.findMin (syncQ T dm) with _ | ⟨u, du⟩
    · have hq : syncQ T dm = IndexedMinPQ.empty n := funext fun v =>
        IndexedMinPQ.notMem_dom_iff.mp
          (IndexedMinPQ.findMin_eq_none_iff.mp hf ▸ Finset.notMem_empty v)
      refine ⟨T, dm, h, fun v hv => by simpa [syncQ, hv, IndexedMinPQ.empty] using congrFun hq v,
        ClientRuns.lift_bind rate (b := 0) (.inl .extractMin) trivial
          (by simpa only [IndexedMinPQ.step, hf] using hq ▸ ClientRuns.pure rate _)
          (by simp only [IndexedMinPQ.step, hf, kind, add_one_mul]; omega)⟩
    · have hqu := IndexedMinPQ.findMin_eq_some_state hf
      have huT : u ∉ T := fun h => by simp [syncQ, h] at hqu
      have hdu : dm u = some du := by simpa [syncQ, huT] using hqu
      obtain ⟨hset, hinv⟩ := h.visit hβ hK huT hdu fun v d hv hd =>
        IndexedMinPQ.findMin_key_le hf (v := v) (k' := d) (by simp [syncQ, hv, hd])
      obtain ⟨T', dist, hdist, hout, hrest⟩ := ih (insert u T) _ hinv
        (by rw [Finset.card_insert_of_notMem huT]; omega)
      have hsync : Function.update (syncQ T dm) u none = syncQ (insert u T) dm :=
        funext fun v => by rcases eq_or_ne v u with rfl | hv <;> simp [syncQ, *]
      have h0 : 0 < (adj u).length := List.length_pos_iff.mpr fun e => by simpa [e] using hβ u
      have hstep : AdjacencyList.step adj (.edge u 0) = (adj, (u, β u)) := by
        have := hβ u
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.some.injEq] at this
        rw [AdjacencyList.step_edge _ _ h0, this]
      have hvisit : ClientRuns rate pU 0 (syncQ (insert u T) dm, dm, adj)
          (edge u 0 >>= fun e => if du < e.2 then
            scan (K := K) (V := V) u du >>= fun _ => boundedLoop k else boundedLoop k)
          (IndexedMinPQ.empty n, dist, adj)
          (rate .graph + (rate .graph + (adj u).length * edgeRate rate pU 0 +
            (k * (rate .extractMin + 2 * rate .graph) +
              (∑ v ∈ (insert u T)ᶜ, (adj v).length) * edgeRate rate pU 0))) := by
        refine ClientRuns.lift_bind_of_eq rate (.inr (.inr (.edge u 0))) h0 rfl ?_
        dsimp only
        rw [hstep]
        dsimp only
        split_ifs at hrest ⊢ with hg
        · exact (scan_runs rate (insert u T) dm adj u du (hset hg) fun v c hc => by
            have := hK _ _ _ hc
            omega).bind rate hrest
        · exact hrest.mono rate (Nat.le_add_left ..)
      refine ⟨T', dist, hdist, hout, ClientRuns.lift_bind rate (.inl .extractMin) trivial
        (by simpa only [IndexedMinPQ.step, hf, hsync] using hvisit)
        (by
          simp only [IndexedMinPQ.step, hf, hsync, kind,
            ← Finset.add_sum_erase Tᶜ (fun v => (adj v).length) (Finset.mem_compl.mpr huT),
            Finset.compl_insert, add_mul, pot, zero_mul]
          omega)⟩

private theorem seed_runs (hV : K < V) (l : List (Fin n × ℕ)) :
    ∀ dm : Dictionary.State n, (∀ e ∈ l, e.2 ≤ K) →
      unreached (scanMap 0 l dm) ≤ unreached dm ∧
      unreached dm - unreached (scanMap 0 l dm) ≤ l.length ∧
      ClientRuns rate (rate .insert) 0 (syncQ ∅ dm, dm, adj) (seed (K := K) (V := V) l)
        (syncQ ∅ (scanMap 0 l dm), scanMap 0 l dm, adj)
        (2 * l.length * rate .distance +
          (l.length - (unreached dm - unreached (scanMap 0 l dm))) * rate .decreaseKey) := by
  induction l with
  | nil => exact fun dm _ => by simpa [seed, scanMap] using ClientRuns.pure rate _
  | cons e l ih =>
    intro dm hlK
    obtain ⟨v, d⟩ := e
    let dm₁ : Dictionary.State n := Function.update dm v (relaxOpt d (dm v))
    obtain ⟨hle, hdiff, hrest⟩ := ih dm₁ fun e he => hlK e (List.mem_cons_of_mem _ he)
    have hdK : d ≤ K := hlK (v, d) List.mem_cons_self
    have hscan : scanMap 0 ((v, d) :: l) dm = scanMap 0 l dm₁ := by simp [scanMap, dm₁]
    have hunr : unreached dm₁ + (if dm v = none then 1 else 0) = unreached dm := by
      rcases hdm : dm v with _ | dv
      · simpa only [dm₁, hdm, relaxOpt, ↓reduceIte, unreached] using
          Finset.card_filter_apply_update_of_neg_of_pos (Finset.mem_univ v)
            (fun _ o => o = none) dm (some d) (by simp) hdm
      · simpa only [dm₁, hdm, relaxOpt, reduceCtorEq, ↓reduceIte, Nat.add_zero, unreached] using
          congrArg Finset.card (Finset.filter_apply_update_of_iff Finset.univ
            (fun _ o => o = none) dm (some (min d dv)) (by simp [hdm]))
    have hrun := (relaxDist_runs rate (pU := rate .insert) (pQ := 0) ∅ dm adj
      (fun h => absurd h (Finset.notMem_empty v)) hdK (by omega)).bind rate hrest
    rw [hscan]
    refine ⟨by split_ifs at hunr <;> omega,
      by simp only [List.length_cons]; split_ifs at hunr <;> omega, hrun.mono rate ?_⟩
    have hdec : (if dm v = none then rate .insert + 0 - rate .insert else rate .decreaseKey) =
        (1 - if dm v = none then 1 else 0) * rate .decreaseKey := by split_ifs <;> simp
    have hsub : (1 - if dm v = none then 1 else 0) +
        (l.length - (unreached dm₁ - unreached (scanMap 0 l dm₁))) =
        l.length + 1 - (unreached dm - unreached (scanMap 0 l dm₁)) := by
      split_ifs at hunr ⊢ <;> omega
    rw [hdec, List.length_cons, ← hsub]
    nlinarith

private theorem unreached_scanMap_empty (l : List (Fin n × ℕ)) :
    unreached (Dictionary.empty n) - unreached (scanMap 0 l (Dictionary.empty n)) =
      (l.map (·.1)).toFinset.card := by
  have hfilter : (Finset.univ.filter fun v => scanMap 0 l (Dictionary.empty n) v = none) =
      (l.map (·.1)).toFinsetᶜ := Finset.ext fun v => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, List.mem_toFinset,
      List.mem_map, Prod.exists]
    refine ⟨fun hnone ⟨_, d, hm, rfl⟩ => ?_, fun hnot => ?_⟩
    · obtain ⟨_, -, hw⟩ := scanMap_edge (du := 0) (dm := Dictionary.empty n) hm
      exact absurd (hnone.symm.trans hw) (by simp)
    · rcases h : scanMap 0 l (Dictionary.empty n) v with _ | w
      · rfl
      · exact (of_scanMap h).elim (fun e => nomatch e) fun ⟨d, hm, _⟩ => absurd ⟨v, d, hm, rfl⟩ hnot
  have hcard : (l.map (·.1)).toFinset.card ≤ n := by simpa using (l.map (·.1)).toFinset.card_le_univ
  simp only [unreached, hfilter, Finset.card_compl, Fintype.card_fin, Dictionary.empty,
    Finset.filter_true, Finset.card_univ]
  omega

end Proof

/-- **The search is correct, and its operations are few.** Let the first edge out of each vertex `u`
be a loop of weight `β u`. Start from an empty queue and an empty distance map, with the entries of
`l` at distances at most `K`, and let every edge out of a vertex keep a distance below the bound of
the vertex at most `K`. Then every operation is admissible. The distances found are at most those in
`l`, belong to walks that respect the bounds, and are closed under the edges out of vertices below
their bound. There are at most `n` insertions and extractions, at most one key decrease for each
duplicate vertex in `l` and each edge, and at most two distance-map operations for each entry of `l`
and each edge. -/
theorem boundedDijkstra_spec {adj : AdjacencyList.State n} {β : Fin n → ℕ} {l : List (Fin n × ℕ)}
    (hβ : ∀ u, (adj u).head? = some (u, β u)) (hlK : ∀ e ∈ l, e.2 ≤ K)
    (hK : ∀ u v c, (v, c) ∈ adj u → β u + c ≤ K + 1) (hV : K < V) (rate : OpKind → ℕ) :
    let s : (spec n K V).State := (IndexedMinPQ.empty n, Dictionary.empty n, adj)
    let p : (spec n K V).Client Unit := boundedDijkstra l
    ∃ dist : Dictionary.State n, (spec n K V).ValidHistory s ((spec n K V).clientHistory s p) ∧
      (spec n K V).clientState s p = (IndexedMinPQ.empty n, dist, adj) ∧
      (∀ v d, (v, d) ∈ l → ∃ d' ≤ d, dist v = some d') ∧
      (∀ v d, dist v = some d → Passes adj β l v d) ∧
      (∀ u v d c, dist u = some d → d < β u → (v, c) ∈ adj u → ∃ d' ≤ d + c, dist v = some d') ∧
      (((spec n K V).clientHistory s p).map fun o => rate (kind o)).sum ≤
        n * rate .insert + n * rate .extractMin +
          (l.length - (l.map (·.1)).toFinset.card + ∑ v, (adj v).length) * rate .decreaseKey +
          (2 * l.length + 2 * ∑ v, (adj v).length) * rate .distance +
          (2 * n + ∑ v, (adj v).length) * rate .graph := by
  intro s p
  let dm := scanMap 0 l (Dictionary.empty n)
  obtain ⟨-, -, hs⟩ := seed_runs (adj := adj) (K := K) (V := V) rate hV l (Dictionary.empty n) hlK
  have hmem {v d} (hd : dm v = some d) : (v, d) ∈ l :=
    (of_scanMap hd).elim (fun e => nomatch e) fun ⟨_, hc, h⟩ => by simpa [h] using hc
  obtain ⟨T, dist, h, hout, hr⟩ := boundedLoop_runs (l := l) rate hβ hK hV (rate .insert) n ∅ dm
    ⟨by simp, fun hd => .seed (hmem hd), fun hd => hlK _ (hmem hd),
      fun hd => by simpa only [Nat.zero_add] using scanMap_edge (du := 0) hd,
      by simp, by simp⟩ (by simp)
  have hs₀ : s = (syncQ ∅ (Dictionary.empty n), Dictionary.empty n, adj) :=
    Prod.ext (funext fun _ => by simp [s, syncQ, IndexedMinPQ.empty, Dictionary.empty]) rfl
  obtain ⟨hv, hst, hw⟩ := hs₀ ▸ hs.bind rate hr
  refine ⟨dist, hv, hst, fun _ _ => h.start, fun _ _ => h.passes, fun u v d c hd hβ hc => ?_, ?_⟩
  · refine h.closed (by_contra fun hu => ?_) hd hβ hc
    simp [hout u hu] at hd
  · have hsum : ∑ v ∈ (∅ : Finset (Fin n))ᶜ, (adj v).length = ∑ v, (adj v).length := by simp
    have h₀ : pot (rate .insert) 0 s = rate .insert * n := by
      simp [s, pot, unreached, Dictionary.empty]
    replace hw := (Nat.le_add_right _ _).trans hw
    rw [weight, show (seed l >>= fun _ => boundedLoop n) = p from rfl,
      unreached_scanMap_empty, h₀, hsum] at hw
    simp only [edgeRate, add_zero, Nat.sub_self] at hw
    nlinarith

end Cslib.Algorithms.Lean.Dijkstra
