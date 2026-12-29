/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Ring

/-!
# Failover routing on cyclically adjacent arborescences

Static failover routing sends a packet to a root `d` by rules that are fixed before any edge fails.
In **circular arborescence routing**
([ChiesaGurtovMadryMitrovicNikolaevskiyPandaSchapiraShenker2014]) the rules come from `k`
arc-disjoint spanning in-arborescences rooted at `d`, in a cyclic order. A packet follows its
current arborescence. If the next edge has failed, it stays at its vertex and switches to the next
arborescence in the order. No vertex learns about failures elsewhere.

Two arc-disjoint arborescences can use one edge in opposite directions. The order is **cyclically
adjacent** if this happens only for neighbours in the cyclic order. This file proves that with `k`
cyclically adjacent arborescences every packet reaches the root whenever fewer than `k` edges have
failed. The number `k` is best possible: `k` failures can cut off the root.

The proof looks at a packet that never arrives. It hits failed edges forever. Among `k` hits in a
row two are on the same edge, and cyclic adjacency forces them to be the first and the last. For
`k = 2` these are consecutive hits, which are on different edges, since an arborescence has no
cycle. This argument for consecutive hits is from
[ChiesaGurtovMadryMitrovicNikolaevskiyPandaSchapiraShenker2014] (Theorem 1 and Appendix A.1), where
it is used for two and three arborescences. For `k ≥ 3` the hits number `0`, `k - 1` and `2 * k - 2`
are on one edge, in three different arborescences, although arc-disjoint arborescences can use an
edge at most twice.

The indices are elements of `ZMod k`, and an arborescence is given by its parent function
(`Digraph.parentDigraph`). For `k ≤ 3` every order is cyclically adjacent, and the cases `k = 2` and
`k = 3` of the theorem are Theorem 1 of the cited paper. The criterion of cyclic adjacency for
general `k` is original to this development.

## Main definitions

* `Cslib.FailoverRouting.CyclicallyAdjacent`: arc-disjoint spanning in-arborescences in a cyclically
  adjacent order.
* `Cslib.FailoverRouting.Packet`: the vertex of a packet and its current arborescence.
* `Cslib.FailoverRouting.step`: one step of circular arborescence routing.

## Main results

* `Cslib.FailoverRouting.CyclicallyAdjacent.exists_iterate_step_vertex_eq`: **every packet reaches
  the root** if fewer than `k` edges have failed.
* `Cslib.FailoverRouting.cyclicallyAdjacent_completeFour`: three cyclically adjacent arborescences
  of the complete graph on four vertices.
* `Cslib.FailoverRouting.iterate_step_completeFour_ne`: for these three arborescences, three failed
  edges keep every packet that starts elsewhere away from the root forever.

## References

* [ChiesaGurtovMadryMitrovicNikolaevskiyPandaSchapiraShenker2014]
-/

public section

namespace Cslib.FailoverRouting

variable {V : Type*} {k : ℕ} {d : V} {par : ZMod k → V → V}

/-- The parent functions `par i` describe arc-disjoint spanning in-arborescences rooted at `d`, and
an edge that two of them use in opposite directions belongs to neighbours in the cyclic order. -/
structure CyclicallyAdjacent (d : V) (par : ZMod k → V → V) : Prop where
  /-- Every parent function describes a spanning in-arborescence rooted at `d`. -/
  isInArborescence : ∀ i, (Digraph.parentDigraph d (par i)).IsInArborescence d
  /-- Different arborescences have no arc in common. -/
  eq_of_parent_eq : ∀ {i j v}, v ≠ d → par i v = par j v → i = j
  /-- An edge used in both directions is used by neighbours in the cyclic order. -/
  adjacent : ∀ {i j v}, v ≠ d → par i v ≠ d → par j (par i v) = v → j = i + 1 ∨ i = j + 1

variable {F : Finset (Sym2 V)}

/-- An infinite sequence of hits: hit `t` is at `x t ≠ d` on a failed edge of arborescence `c + t`,
and arborescence `c + t + 1` leads from `x t` to `x (t + 1)` without visiting the root. -/
private structure Hits (d : V) (par : ZMod k → V → V) (F : Finset (Sym2 V)) (c : ZMod k)
    (x : ℕ → V) : Prop where
  ne_root : ∀ t, x t ≠ d
  mem_failed : ∀ t : ℕ, s(x t, par (c + t) (x t)) ∈ F
  walk : ∀ t : ℕ, ∃ m, x (t + 1) = (par (c + (t + 1 : ℕ)))^[m] (x t) ∧
    ∀ j ≤ m, (par (c + (t + 1 : ℕ)))^[j] (x t) ≠ d

private theorem index_ne (c : ZMod k) (a : ℕ) {g : ℕ} (h0 : 0 < g) (hg : g < k) :
    c + (a : ZMod k) ≠ c + ((a + g : ℕ) : ZMod k) := by
  intro h
  have h1 : (g : ZMod k) = 0 := by
    have h2 := add_left_cancel h
    rw [Nat.cast_add] at h2
    exact left_eq_add.mp h2
  exact Nat.not_dvd_of_pos_of_lt h0 hg ((ZMod.natCast_eq_zero_iff g k).mp h1)

/-- A periodic orbit that avoids `d` for one period never meets `d`. -/
private theorem iterate_ne_of_cycle {f : V → V} {a : V} {m : ℕ} (hc : f^[m + 1] a = a)
    (hne : ∀ j ≤ m, f^[j] a ≠ d) (n : ℕ) : f^[n] a ≠ d := by
  have hp : Function.IsPeriodicPt f (m + 1) a := hc
  rw [← hp.iterate_mod_apply]
  exact hne _ (Nat.le_of_lt_succ (Nat.mod_lt n m.succ_pos))

namespace Hits

variable {c : ZMod k} {x : ℕ → V}

/-- Two hits on one edge, in different arborescences, use the edge in opposite directions. -/
private theorem opposite (hx : Hits d par F c x) (h : CyclicallyAdjacent d par) {a b : ℕ}
    (hab : c + (a : ZMod k) ≠ c + b)
    (he : s(x a, par (c + a) (x a)) = s(x b, par (c + b) (x b))) :
    x a = par (c + b) (x b) ∧ par (c + a) (x a) = x b := by
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | h'
  · exact absurd (h.eq_of_parent_eq (hx.ne_root a) (by rw [h2, h1])) hab
  · exact h'

/-- Consecutive hits are on different edges, since an arborescence has no cycle. This is the
argument of [ChiesaGurtovMadryMitrovicNikolaevskiyPandaSchapiraShenker2014], Theorem 1. -/
private theorem edge_ne_succ (hx : Hits d par F c x) (h : CyclicallyAdjacent d par) (hk : 1 < k)
    (a : ℕ) :
    s(x a, par (c + a) (x a)) ≠ s(x (a + 1), par (c + (a + 1 : ℕ)) (x (a + 1))) := by
  intro he
  obtain ⟨h1, -⟩ := hx.opposite h (index_ne c a one_pos hk) he
  obtain ⟨m, hm, hne⟩ := hx.walk a
  have hc : (par (c + (a + 1 : ℕ)))^[m + 1] (x a) = x a := by
    rw [Function.iterate_succ_apply', ← hm, ← h1]
  obtain ⟨n, hn⟩ := Digraph.isInArborescence_parentDigraph_iff.mp
    (h.isInArborescence (c + (a + 1 : ℕ))) (x a)
  exact iterate_ne_of_cycle hc hne n hn

/-- Two hits on one edge that are fewer than `k` apart are exactly `k - 1` apart. -/
private theorem gap_eq (hx : Hits d par F c x) (h : CyclicallyAdjacent d par) (hk : 1 < k)
    {a g : ℕ} (h0 : 0 < g) (hg : g < k)
    (he : s(x a, par (c + a) (x a)) = s(x (a + g), par (c + (a + g : ℕ)) (x (a + g)))) :
    g + 1 = k := by
  obtain ⟨h1, h2⟩ := hx.opposite h (index_ne c a h0 hg) he
  rcases h.adjacent (j := c + (a + g : ℕ)) (hx.ne_root a) (h2 ▸ hx.ne_root _)
    (by rw [h2, ← h1]) with h3 | h3
  · by_contra
    have hg1 : g ≠ 1 := by
      rintro rfl
      exact hx.edge_ne_succ h hk a he
    refine index_ne c (a + 1) (g := g - 1) (by omega) (by omega) ?_
    rw [show a + 1 + (g - 1) = a + g by omega, h3]
    push_cast
    ring
  · by_contra
    refine index_ne c a (g := g + 1) (by omega) (by omega) ?_
    rw [h3]
    push_cast
    ring

/-- With fewer than `k` failed edges, hits `t` and `t + (k - 1)` are on one edge. -/
private theorem edge_eq (hx : Hits d par F c x) (h : CyclicallyAdjacent d par) (hk : 1 < k)
    (hF : F.card < k) (t : ℕ) :
    s(x t, par (c + t) (x t)) =
      s(x (t + (k - 1)), par (c + (t + (k - 1) : ℕ)) (x (t + (k - 1)))) := by
  classical
  have key : ∀ i j : ℕ, i < j → j < k →
      s(x (t + i), par (c + (t + i : ℕ)) (x (t + i))) =
        s(x (t + j), par (c + (t + j : ℕ)) (x (t + j))) → i = 0 ∧ j = k - 1 := by
    intro i j hij hj he
    have := hx.gap_eq h hk (a := t + i) (g := j - i) (by omega) (by omega)
      (by rw [show t + i + (j - i) = t + j by omega]; exact he)
    omega
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range k) (t := F) (f := fun j => s(x (t + j), par (c + (t + j : ℕ)) (x (t + j))))
    (by simpa using hF) fun j _ => hx.mem_failed (t + j)
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨rfl, rfl⟩ := key i j hlt hj he
    exact he
  · obtain ⟨rfl, rfl⟩ := key j i hlt hi he.symm
    exact he.symm

/-- Fewer than `k` failed edges do not allow an infinite sequence of hits. -/
private theorem false (hx : Hits d par F c x) (h : CyclicallyAdjacent d par)
    (hF : F.card < k) : False := by
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨_, hx.mem_failed 0⟩
  obtain rfl | hk : k = 2 ∨ 3 ≤ k := by omega
  · exact hx.edge_ne_succ h one_lt_two 0 (hx.edge_eq h one_lt_two hF 0)
  have e1 := hx.edge_eq h (by omega) hF 0
  have e2 := hx.edge_eq h (by omega) hF (0 + (k - 1))
  have n1 := index_ne c 0 (g := k - 1) (by omega) (by omega)
  have n2 := index_ne c (0 + (k - 1)) (g := k - 1) (by omega) (by omega)
  have n3 : c + ((0 : ℕ) : ZMod k) ≠ c + ((0 + (k - 1) + (k - 1) : ℕ) : ZMod k) := by
    have := index_ne c 0 (g := k - 2) (by omega) (by omega)
    rwa [show 0 + (k - 1) + (k - 1) = 0 + (k - 2) + k by omega, Nat.cast_add _ k,
      ZMod.natCast_self, add_zero]
  obtain ⟨a1, a2⟩ := hx.opposite h n1 e1
  obtain ⟨b1, b2⟩ := hx.opposite h n3 (e1.trans e2)
  refine n2 (h.eq_of_parent_eq (hx.ne_root (0 + (k - 1))) ?_)
  rw [← a1, ← a2, b2, ← b1]

end Hits

/-- A packet: the vertex at which it is, and the arborescence that it follows. -/
@[ext]
structure Packet (V : Type*) (k : ℕ) where
  /-- The current vertex. -/
  vertex : V
  /-- The index of the current arborescence. -/
  tree : ZMod k

variable [DecidableEq V]

/-- One step of **circular arborescence routing** with the set `F` of failed edges. A packet stays
at the root. Elsewhere it moves along its arborescence, or switches to the next arborescence if the
edge has failed. -/
@[expose] def step (d : V) (par : ZMod k → V → V) (F : Finset (Sym2 V)) (p : Packet V k) :
    Packet V k :=
  if p.vertex = d then p
  else if s(p.vertex, par p.tree p.vertex) ∈ F then { p with tree := p.tree + 1 }
  else { p with vertex := par p.tree p.vertex }

theorem step_of_mem {p : Packet V k} (hp : p.vertex ≠ d)
    (h : s(p.vertex, par p.tree p.vertex) ∈ F) : step d par F p = ⟨p.vertex, p.tree + 1⟩ := by
  rw [step, ite_eq_right hp, ite_eq_left h]

theorem step_of_notMem {p : Packet V k} (hp : p.vertex ≠ d)
    (h : s(p.vertex, par p.tree p.vertex) ∉ F) :
    step d par F p = ⟨par p.tree p.vertex, p.tree⟩ := by
  rw [step, ite_eq_right hp, ite_eq_right h]

/-- A packet that never reaches the root hits a failed edge of its current arborescence. -/
private theorem exists_hit (h : CyclicallyAdjacent d par) {p : Packet V k}
    (hp : ∀ n, ((step d par F)^[n] p).vertex ≠ d) :
    ∃ m, (∀ j ≤ m, (step d par F)^[j] p = ⟨(par p.tree)^[j] p.vertex, p.tree⟩) ∧
      s((par p.tree)^[m] p.vertex, par p.tree ((par p.tree)^[m] p.vertex)) ∈ F := by
  have walk : ∀ j, (∀ i < j, s((par p.tree)^[i] p.vertex,
      par p.tree ((par p.tree)^[i] p.vertex)) ∉ F) →
      (step d par F)^[j] p = ⟨(par p.tree)^[j] p.vertex, p.tree⟩ := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      have hr := ih fun i hi => hj i (by omega)
      have hne := hp j
      rw [hr] at hne
      rw [Function.iterate_succ_apply', hr, step_of_notMem hne (hj j (by omega)),
        Function.iterate_succ_apply']
  have hex : ∃ j, s((par p.tree)^[j] p.vertex, par p.tree ((par p.tree)^[j] p.vertex)) ∈ F := by
    by_contra! hn
    obtain ⟨n, hn'⟩ :=
      Digraph.isInArborescence_parentDigraph_iff.mp (h.isInArborescence p.tree) p.vertex
    exact hp n (by rw [walk n fun i _ => hn i]; exact hn')
  exact ⟨Nat.find hex, fun j hj => walk j fun i hi => Nat.find_min hex (by omega),
    Nat.find_spec hex⟩

/-- **Circular arborescence routing** on `k` cyclically adjacent arborescences delivers every
packet to the root if fewer than `k` edges have failed, from every vertex and with every initial
arborescence. -/
theorem CyclicallyAdjacent.exists_iterate_step_vertex_eq (h : CyclicallyAdjacent d par)
    (hF : F.card < k) (p : Packet V k) :
    ∃ n, ((step d par F)^[n] p).vertex = d := by
  by_contra! hp
  -- the states of the packet that are reached
  let R : Packet V k → Prop := fun q => ∃ n, (step d par F)^[n] p = q
  have never : ∀ {q}, R q → ∀ n, ((step d par F)^[n] q).vertex ≠ d := by
    rintro _ ⟨m, rfl⟩ n
    rw [← Function.iterate_add_apply]
    exact hp _
  have hit := fun q (hq : R q) => exists_hit h (never hq)
  choose! M hM hF' using hit
  -- `y t` is the vertex at which the packet starts to follow arborescence `p.tree + t`
  let y : ℕ → V := fun t =>
    Nat.rec p.vertex (fun t v => (par (p.tree + t))^[M ⟨v, p.tree + t⟩] v) t
  have hy : ∀ t : ℕ, R ⟨y t, p.tree + t⟩ := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp [y]⟩
    | succ t ih =>
      obtain ⟨n, hn⟩ := ih
      have hr := hM _ ⟨n, hn⟩ _ le_rfl
      have hne := never ⟨n, hn⟩ (M ⟨y t, p.tree + t⟩)
      rw [hr] at hne
      refine ⟨1 + (M ⟨y t, p.tree + t⟩ + n), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, hn, hr, Function.iterate_one,
        step_of_mem hne (hF' _ ⟨n, hn⟩), Nat.cast_succ, add_assoc]
  have hits : Hits d par F p.tree fun t => y (t + 1) := by
    refine ⟨fun t => never (hy (t + 1)) 0, fun t => hF' _ (hy t), fun t =>
      ⟨M ⟨y (t + 1), p.tree + (t + 1 : ℕ)⟩, rfl, fun j hj => ?_⟩⟩
    have := never (hy (t + 1)) j
    rwa [hM _ (hy (t + 1)) j hj] at this
  exact hits.false h hF

/-! ### Three arborescences of the complete graph on four vertices -/

/-- Parent functions of three spanning in-arborescences of the complete graph on `Fin 4`, rooted
at `0`. -/
@[expose] def completeFour : ZMod 3 → Fin 4 → Fin 4 :=
  ![![0, 0, 1, 1], ![0, 2, 0, 2], ![0, 3, 3, 0]]

theorem cyclicallyAdjacent_completeFour : CyclicallyAdjacent 0 completeFour where
  isInArborescence i := Digraph.isInArborescence_parentDigraph_iff.mpr fun v =>
    ⟨2, by revert i v; decide⟩
  eq_of_parent_eq {i j v} := by revert i j v; decide
  adjacent {i j v} := by revert i j v; decide

/-- The bound on the number of failures is sharp: if the three edges at the root fail, no packet
that starts at another vertex reaches the root. -/
theorem iterate_step_completeFour_ne {p : Packet (Fin 4) 3} (hp : p.vertex ≠ 0) (n : ℕ) :
    ((step 0 completeFour {s(1, 0), s(2, 0), s(3, 0)})^[n] p).vertex ≠ 0 := by
  have hcut : ∀ v : Fin 4, v ≠ 0 → s(v, 0) ∈ ({s(1, 0), s(2, 0), s(3, 0)} : Finset _) := by decide
  have inv : ∀ p : Packet (Fin 4) 3, p.vertex ≠ 0 →
      (step 0 completeFour {s(1, 0), s(2, 0), s(3, 0)} p).vertex ≠ 0 := by
    intro p hp
    by_cases h : s(p.vertex, completeFour p.tree p.vertex) ∈
        ({s(1, 0), s(2, 0), s(3, 0)} : Finset _)
    · rwa [step_of_mem hp h]
    · rw [step_of_notMem hp h]
      intro h0
      change completeFour p.tree p.vertex = 0 at h0
      rw [h0] at h
      exact h (hcut _ hp)
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact inv _ ih

/-- With two failed edges at the root, every packet still arrives. -/
example (p : Packet (Fin 4) 3) :
    ∃ n, ((step 0 completeFour {s(1, 0), s(2, 0)})^[n] p).vertex = 0 :=
  cyclicallyAdjacent_completeFour.exists_iterate_step_vertex_eq (by decide) p

end Cslib.FailoverRouting
