/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.AdmissibleNetwork
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Distributed.SelfStabilization.RegisterCut
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-stabilizing shortest paths: few register bits force many rounds

Every self-stabilizing algorithm for shortest path distances with registers of `s` bits needs at
least about `√(n / (72 * s))` rounds to repair its outputs after one edge weight has decreased, on
some networks with `n` nodes and a hop diameter of at most `log₂ n + 5`.

The network of the proof has a row node for each row and a path for each column of a matrix `M`. The
edge from row node `i` to the start of path `j` has the weight `2 ^ L + M i j`. The source has heavy
edges to all row nodes. If the edge to row node `i` becomes light, then the distances at the ends of
the paths are the entries of row `i`, up to a constant. The start configuration does not depend on
`i`. A binary tree with heavy edges and the path nodes as leaves keeps the hop diameter small. In
every round only one register on each level of the tree brings news to the ends of the paths, so
`card_pow_le_of_cut` applies.

## Main results

* `Cslib.Distributed.SelfStabilization.RegisterAlgorithm.exists_not_isCorrect`: the lower bound. By
  `Cslib.Distributed.SelfStabilization.selfStabilizing_distanceUpdate_of_isAdmissible` it applies to
  the distance update rule with registers in `{0, …, n * n}` as soon as `n * n < 2 ^ s` for some `s`
  with `72 * s ≤ n`, for example for `n = 2048` and `s = 23`.

The theorem and its proof are original to this development. An earlier formalization by the same
author is in the repository <https://github.com/ssenge/LAIF>.
-/

namespace Cslib.Distributed.SelfStabilization

variable {n : ℕ} {R : Type*}

/-! ### The networks -/

/-- The nodes: the source, `N` row nodes, `p` column nodes, a path of `2 ^ h` nodes for each column,
a complete binary tree of depth `h`, and `m` further neighbours of the source. -/
private inductive Node (N p h m : ℕ) where
  | src
  | row (i : Fin N)
  | col (j : Fin p)
  | path (j : Fin p) (k : Fin (2 ^ h))
  | tree (d : Fin (h + 1)) (r : Fin (2 ^ (d : ℕ)))
  | pad (q : Fin m)

namespace Node

variable {N p h m L : ℕ}

private def equivSum : Node N p h m ≃ Unit ⊕ Fin N ⊕ Fin p ⊕ (Fin p × Fin (2 ^ h)) ⊕
    (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))) ⊕ Fin m where
  toFun
    | .src => .inl ()
    | .row i => .inr (.inl i)
    | .col j => .inr (.inr (.inl j))
    | .path j k => .inr (.inr (.inr (.inl (j, k))))
    | .tree d r => .inr (.inr (.inr (.inr (.inl ⟨d, r⟩))))
    | .pad q => .inr (.inr (.inr (.inr (.inr q))))
  invFun
    | .inl _ => .src
    | .inr (.inl i) => .row i
    | .inr (.inr (.inl j)) => .col j
    | .inr (.inr (.inr (.inl (j, k)))) => .path j k
    | .inr (.inr (.inr (.inr (.inl ⟨d, r⟩)))) => .tree d r
    | .inr (.inr (.inr (.inr (.inr q)))) => .pad q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl

private instance : Fintype (Node N p h m) := .ofEquiv _ equivSum.symm

private lemma card_tree : Fintype.card (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))) = 2 * 2 ^ h - 1 := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d => 2 ^ d) (h + 1), Nat.geomSum_eq le_rfl, pow_succ]
  omega

private lemma card_eq :
    Fintype.card (Node N p h m) = 1 + N + p + p * 2 ^ h + (2 * 2 ^ h - 1) + m := by
  rw [Fintype.card_congr equivSum]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, card_tree]
  omega

/-- The weight of the heavy edges. -/
private def heavy (L h : ℕ) : ℕ := 2 * 2 ^ L + 2 ^ h + 1

/-- The edge weights. For `o = some i` the edge from the source to row node `i` is light. -/
private def wt (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) :
    Node N p h m → Node N p h m → Option ℕ
  | .src, .row i | .row i, .src => some (if o = some i then 1 else heavy L h)
  | .src, .pad _ | .pad _, .src => some 1
  | .row i, .col j | .col j, .row i => some (2 ^ L + M i j)
  | .col j, .path j' k | .path j' k, .col j => if j = j' ∧ k.val = 0 then some 1 else none
  | .path j k, .path j' k' =>
      if j = j' ∧ (k.val + 1 = k'.val ∨ k'.val + 1 = k.val) then some 1 else none
  | .path _ k, .tree d r | .tree d r, .path _ k =>
      if d.val = h ∧ r.val = k.val then some (heavy L h) else none
  | .tree d r, .tree d' r' =>
      if (d'.val = d.val + 1 ∧ r'.val / 2 = r.val) ∨ (d.val = d'.val + 1 ∧ r.val / 2 = r'.val)
      then some (heavy L h) else none
  | _, _ => none

private lemma wt_symm (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) (a b : Node N p h m) :
    wt M o a b = wt M o b a := by
  cases a <;> cases b <;> simp only [wt] <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- The network on `Fin n` for a numbering `e` of the nodes. -/
private def net (e : Node N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) :
    RegisterNetwork n where
  weight u v := wt M o (e.symm u) (e.symm v)
  source := e .src
  symm _ _ := wt_symm M o _ _

private lemma net_weight (e : Node N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ L))
    (o : Option (Fin N)) (a b : Node N p h m) :
    (net e M o).weight (e a) (e b) = wt M o a b := by
  simp [net]

/-! ### Hop distances -/

section Hops

variable (e : Node N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N))

private lemma edist_step {a b : Node N p h m} {y : Fin n} {k : ℕ} (hab : (wt M o a b).isSome)
    (hb : (net e M o).graph.edist (e b) y ≤ k) :
    (net e M o).graph.edist (e a) y ≤ (k + 1 : ℕ) := by
  have h1 : (net e M o).graph.edist (e a) (e b) ≤ 1 := by
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq, RegisterNetwork.graph, SimpleGraph.fromRel_adj,
      net_weight]
    by_cases heq : e a = e b
    · exact .inr heq
    · exact .inl ⟨heq, .inl hab⟩
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact SimpleGraph.edist_triangle.trans (add_le_add h1 hb)

/-- The root of the tree. -/
private def root : Node N p h m := .tree ⟨0, h.succ_pos⟩ ⟨0, Nat.one_pos⟩

private lemma edist_tree (d : ℕ) (hd : d < h + 1) (r : ℕ) (hr : r < 2 ^ d) :
    (net e M o).graph.edist (e (.tree ⟨d, hd⟩ ⟨r, hr⟩)) (e root) ≤ d := by
  induction d generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    exact SimpleGraph.edist_self.trans_le zero_le
  | succ d ih =>
    have hr' : r / 2 < 2 ^ d := by rw [pow_succ] at hr; omega
    exact edist_step e M o (by simp [wt]) (ih (by omega) (r / 2) hr')

/-- A bound on the hop distance to the root. -/
private def far : Node N p h m → ℕ
  | .src => h + 4
  | .row _ => h + 3
  | .col _ => h + 2
  | .path _ _ => h + 1
  | .tree _ _ => h
  | .pad _ => h + 5

private lemma edist_root (hp : 0 < p) (hN : 0 < N) (a : Node N p h m) :
    (net e M o).graph.edist (e a) (e root) ≤ far a := by
  have hpath (j : Fin p) (k : Fin (2 ^ h)) :=
    edist_step e M o (a := .path j k) (by simp [wt]) (edist_tree e M o h h.lt_succ_self k k.isLt)
  have hcol (j : Fin p) :=
    edist_step e M o (a := .col j) (by simp [wt]) (hpath j ⟨0, Nat.two_pow_pos h⟩)
  have hrow (i : Fin N) := edist_step e M o (a := .row i) (by simp [wt]) (hcol ⟨0, hp⟩)
  have hsrc := edist_step e M o (a := .src) (by simp [wt]) (hrow ⟨0, hN⟩)
  cases a with
  | src => exact hsrc
  | row i => exact hrow i
  | col j => exact hcol j
  | path j k => exact hpath j k
  | tree d r =>
    exact (edist_tree e M o d d.isLt r r.isLt).trans (Nat.cast_le.mpr (Nat.le_of_lt_succ d.isLt))
  | pad q => exact edist_step e M o (by simp [wt]) hsrc

private lemma edist_le (hp : 0 < p) (hN : 0 < N) (u v : Fin n) :
    (net e M o).graph.edist u v ≤ (2 * h + 9 : ℕ) := by
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective v
  by_cases hab : far a + far b ≤ 2 * h + 9
  · have ha := edist_root e M o hp hN a
    have hb := edist_root e M o hp hN b
    rw [SimpleGraph.edist_comm] at hb
    refine (SimpleGraph.edist_triangle.trans (add_le_add ha hb)).trans ?_
    exact_mod_cast hab
  · cases a <;> cases b <;> simp only [far] at hab <;> try omega
    have h0 (y : Fin n) : (net e M o).graph.edist y y ≤ (0 : ℕ) :=
      SimpleGraph.edist_self.trans_le zero_le
    rename_i q q'
    have h1 := edist_step e M o (a := .src) (b := .pad q') (by simp [wt]) (h0 _)
    have h2 := edist_step e M o (a := .pad q) (by simp [wt]) h1
    exact h2.trans (Nat.cast_le.mpr (by omega))

private lemma isAdmissible_net (hp : 0 < p) (hN : 0 < N) (hn : heavy L h ≤ n) :
    (net e M o).IsAdmissible := by
  refine ⟨fun u v c hc => ?_, (SimpleGraph.connected_iff _).mpr
    ⟨fun u v => SimpleGraph.reachable_of_edist_ne_top
      ((edist_le e M o hp hN u v).trans_lt (ENat.natCast_lt_top _)).ne, ⟨e .src⟩⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective v
  rw [net_weight] at hc
  have hM (i j) : (M i j : ℕ) < 2 ^ L := (M i j).isLt
  unfold heavy at hn
  cases a <;> cases b <;> simp only [wt, heavy, reduceCtorEq, Option.some.injEq,
    Option.ite_none_right_eq_some] at hc <;> grind

end Hops

/-! ### Distances after the decrease -/

section Distances

variable (e : Node N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ L)) (i : Fin N)

/-- A potential whose difference along an edge is at most the weight. -/
private def pot : Node N p h m → ℕ
  | .src => 0
  | .row i' => if i = i' then 1 else 2 ^ L
  | .col j => 1 + 2 ^ L + M i j
  | .path j k => 2 + 2 ^ L + M i j + k
  | .tree _ _ => 2 ^ L + 1
  | .pad _ => 1

private lemma pot_le_add {a b : Node N p h m} {c : ℕ} (hc : wt M (some i) a b = some c) :
    pot M i b ≤ pot M i a + c := by
  have hM (i j) : (M i j : ℕ) < 2 ^ L := (M i j).isLt
  cases a <;> cases b <;> simp only [wt, heavy, reduceCtorEq, Option.some.injEq,
    Option.ite_none_right_eq_some] at hc <;> simp only [pot] <;> grind

private lemma pot_le {v : Fin n} {d : ℕ} (hd : (net e M (some i)).Walk v d) :
    pot M i (e.symm v) ≤ d := by
  induction hd with
  | start => simp [net, pot]
  | step _ hw ih => exact (pot_le_add M i hw).trans (Nat.add_le_add_right ih _)

private lemma walk_path (j : Fin p) (k : ℕ) (hk : k < 2 ^ h) :
    (net e M (some i)).Walk (e (.path j ⟨k, hk⟩)) (2 + 2 ^ L + M i j + k) := by
  induction k with
  | zero =>
    have h0 : (net e M (some i)).Walk (e .src) 0 := .start
    have h1 := h0.step (v := e (.row i)) (a := 1) (by simp [net_weight, wt])
    have h2 := h1.step (v := e (.col j)) (a := 2 ^ L + M i j) (by simp [net_weight, wt])
    have h3 := h2.step (v := e (.path j ⟨0, hk⟩)) (a := 1) (by simp [net_weight, wt])
    convert h3 using 1
    omega
  | succ k ih =>
    exact (ih (by omega)).step (v := e (.path j ⟨k + 1, hk⟩)) (a := 1) (by simp [net_weight, wt])

/-- The distance of a path node reveals an entry of row `i`. -/
private lemma eq_of_isDist {j : Fin p} {k : Fin (2 ^ h)} {d : ℕ}
    (hd : (net e M (some i)).IsDist (e (.path j k)) d) : d = 2 + 2 ^ L + M i j + k := by
  have h1 := pot_le e M i hd.1
  rw [e.symm_apply_apply] at h1
  exact (hd.2 _ (walk_path e M i j k k.isLt)).antisymm h1

end Distances

/-! ### The moving cut -/

/-- The region of round `t`: path nodes from position `t` on, and the tree nodes above them. -/
private def Inner (t : ℕ) : Node N p h m → Prop
  | .path _ k => t ≤ k
  | .tree d r => t < (r + 1) * 2 ^ (h - d)
  | _ => False

/-- A set of nodes that contains all nodes outside the region of round `t` that are read from the
region of round `t + 1`: on each level of the tree at most one left child. It can overlap the region
of round `t`. -/
private def Outer (t : ℕ) : Node N p h m → Prop
  | .tree d r => 0 < d.val ∧ r = 2 * (t / 2 ^ (h + 1 - d))
  | _ => False

private lemma inner_or_outer_tree {t : ℕ} {d d' : Fin (h + 1)} {r : Fin (2 ^ (d : ℕ))}
    {r' : Fin (2 ^ (d' : ℕ))} (ha : Inner (t + 1) (.tree d r : Node N p h m))
    (hd : (d'.val = d.val + 1 ∧ r'.val / 2 = r.val) ∨ (d.val = d'.val + 1 ∧ r.val / 2 = r'.val)) :
    Inner t (.tree d' r' : Node N p h m) ∨ Outer t (.tree d' r' : Node N p h m) := by
  simp only [Inner, Outer] at ha ⊢
  rcases hd with ⟨hd, hr⟩ | ⟨hd, hr⟩
  · have hpow : 2 ^ (h - d.val) = 2 * 2 ^ (h - d'.val) := by
      rw [← pow_succ']; congr 1; omega
    rw [show h + 1 - d'.val = h - d.val by omega, hpow]
    rw [hpow] at ha
    generalize 2 ^ (h - d'.val) = y at *
    by_cases hlt : t < (r'.val + 1) * y
    · exact .inl hlt
    · obtain hr' | hr' : r'.val = 2 * r.val ∨ r'.val = 2 * r.val + 1 := by omega
      · refine .inr ⟨by omega, ?_⟩
        rw [hr', Nat.div_eq_of_lt_le (k := r.val)] <;> rw [hr'] at hlt <;> nlinarith
      · rw [hr'] at hlt
        exact absurd (by nlinarith) hlt
  · have hpow : 2 ^ (h - d'.val) = 2 * 2 ^ (h - d.val) := by
      rw [← pow_succ']; congr 1; omega
    have h1 : r.val + 1 ≤ (r'.val + 1) * 2 := by omega
    rw [hpow]
    exact .inl (by nlinarith [Nat.mul_le_mul_right (2 ^ (h - d.val)) h1])

private lemma inner_or_outer (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) {t : ℕ}
    {a b : Node N p h m} (ha : Inner (t + 1) a) (hab : (wt M o a b).isSome) :
    Inner t b ∨ Outer t b := by
  cases a with
  | path j k =>
    cases b <;> simp only [wt, Option.isSome_none, Bool.false_eq_true, Option.isSome_ite] at hab <;>
      simp only [Inner, Outer] at ha ⊢
    · omega
    · omega
    · rename_i d r
      exact .inl (by nlinarith [Nat.two_pow_pos (h - d.val)])
  | tree d r =>
    cases b <;> simp only [wt, Option.isSome_none, Bool.false_eq_true, Option.isSome_ite] at hab
    · have hpow : 2 ^ (h - d.val) = 1 := by rw [hab.1, Nat.sub_self, pow_zero]
      simp only [Inner, hpow] at ha ⊢
      exact .inl (by omega)
    · exact inner_or_outer_tree ha hab
  | _ => simp only [Inner] at ha

/-- At the nodes of the region the weights do not depend on the matrix. -/
private lemma wt_congr (M M' : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N))
    {a : Node N p h m} (ha : Inner 0 a) (b : Node N p h m) : wt M o a b = wt M' o a b := by
  cases a <;> simp only [Inner] at ha <;> cases b <;> simp only [wt]

open Classical in
/-- The numbers of the nodes of the region. -/
private noncomputable def inner (e : Node N p h m ≃ Fin n) (t : ℕ) : Finset (Fin n) :=
  {u | Inner t (e.symm u)}

open Classical in
/-- The numbers of the nodes in `Outer t`. -/
private noncomputable def outer (e : Node N p h m ≃ Fin n) (t : ℕ) : Finset (Fin n) :=
  {u | Outer t (e.symm u)}

private lemma card_inner_le (e : Node N p h m ≃ Fin n) :
    (inner e 0).card ≤ p * 2 ^ h + 2 * 2 ^ h := by
  classical
  let g : (Fin p × Fin (2 ^ h)) ⊕ (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))) → Fin n :=
    Sum.elim (fun q => e (.path q.1 q.2)) fun q => e (.tree q.1 q.2)
  have hsub : inner e 0 ⊆ Finset.univ.image g := by
    intro u hu
    obtain ⟨a, rfl⟩ := e.surjective u
    simp only [inner, Finset.mem_filter_univ, e.symm_apply_apply] at hu
    cases a with
    | path j k => exact Finset.mem_image.mpr ⟨.inl (j, k), Finset.mem_univ _, rfl⟩
    | tree d r => exact Finset.mem_image.mpr ⟨.inr ⟨d, r⟩, Finset.mem_univ _, rfl⟩
    | _ => simp only [Inner] at hu
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_tree]
  omega

/-- The depth of a tree node. -/
private def depth : Node N p h m → ℕ
  | .tree d _ => d
  | _ => 0

private lemma card_outer_le (e : Node N p h m ≃ Fin n) (t : ℕ) : (outer e t).card ≤ h := by
  have hcard := Finset.card_le_card_of_injOn (s := outer e t) (t := Finset.Ioc 0 h)
    (fun u => depth (e.symm u)) ?_ ?_
  · simpa using hcard
  · intro u hu
    simp only [outer, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    cases ha : e.symm u <;> simp only [ha, Outer] at hu
    simp only [ha, depth, Finset.coe_Ioc, Set.mem_Ioc]
    omega
  · intro u hu v hv huv
    simp only [outer, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    apply e.symm.injective
    dsimp only at huv
    cases ha : e.symm u <;> simp only [ha, Outer] at hu
    cases hb : e.symm v <;> simp only [hb, Outer] at hv
    rename_i d r d' r'
    simp only [ha, hb, depth] at huv
    obtain rfl := Fin.ext huv
    rw [Fin.ext (hu.2.trans hv.2.symm)]

/-- If all outputs are correct after `2 ^ h - 1` rounds, for every matrix and every row, then the
registers carry the matrix. -/
private lemma card_pow_le [Fintype R] [Nonempty R] (A : RegisterAlgorithm n R)
    (e : Node N p h m ≃ Fin n) (C : (Fin N → Fin p → Fin (2 ^ L)) → Fin n → R)
    (hC : ∀ M i, A.IsCorrect (net e M (some i))
      ((A.next (net e M (some i)))^[2 ^ h - 1] (C M))) :
    (2 ^ L) ^ (N * p) ≤
      Fintype.card R ^ (p * 2 ^ h + 2 * 2 ^ h + N * ((2 ^ h - 1) * h)) := by
  have hlast : 2 ^ h - 1 < 2 ^ h := Nat.sub_one_lt (Nat.two_pow_pos h).ne'
  have mem {t : ℕ} {a : Node N p h m} : e a ∈ inner e t ↔ Inner t a := by simp [inner]
  have hsrc : e .src ∉ inner e 0 := by simp [mem, Inner]
  have hx (j : Fin p) : e (.path j ⟨2 ^ h - 1, hlast⟩) ∈ inner e (2 ^ h - 1) := by
    simp [mem, Inner]
  have hB : Antitone (inner e) := antitone_nat_of_succ_le fun t u hu => by
    obtain ⟨a, rfl⟩ := e.surjective u
    rw [mem] at hu ⊢
    cases a <;> simp only [Inner] at hu ⊢ <;> omega
  have hw (M M' : Fin N → Fin p → Fin (2 ^ L)) (i : Fin N) :
      ∀ v ∈ inner e 0, (net e M (some i)).weight v = (net e M' (some i)).weight v := by
    intro v hv
    obtain ⟨a, rfl⟩ := e.surjective v
    funext u
    obtain ⟨b, rfl⟩ := e.surjective u
    rw [net_weight, net_weight]
    exact wt_congr M M' _ (mem.mp hv) b
  have key := RegisterAlgorithm.card_pow_le_of_cut A (fun M i => net e M (some i)) C
    (E := outer e) (fun j => e (.path j ⟨2 ^ h - 1, hlast⟩)) hB (fun _ _ => hsrc) hw
    (fun M i t _ v hv u hu => by
      simpa [inner, outer] using inner_or_outer M (some i) (by simpa [inner] using hv) hu)
    hx fun M M' i j hreg => by
      have h1 := hC M i (e (.path j ⟨2 ^ h - 1, hlast⟩))
      have h2 := hC M' i (e (.path j ⟨2 ^ h - 1, hlast⟩))
      rw [hreg, hw M M' i _ (hB (Nat.zero_le _) (hx j))] at h1
      have := (eq_of_isDist e M i h1).symm.trans (eq_of_isDist e M' i h2)
      exact Fin.ext (by omega)
  simp only [Fintype.card_fin] at key
  refine key.trans (Nat.pow_le_pow_right Fintype.card_pos ?_)
  refine Nat.add_le_add (card_inner_le e) (Nat.mul_le_mul_left N ?_)
  simpa using Finset.sum_le_card_nsmul (Finset.range (2 ^ h - 1)) _ h fun t _ => card_outer_le e t

private lemma isDecrease_net (e : Node N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ L))
    (i : Fin N) : (net e M none).IsDecrease (net e M (some i)) := by
  refine ⟨rfl, e .src, e (.row i), heavy L h, 1, by simp, ?_, by simp [net_weight, wt],
    by simp [net_weight, wt], fun x y hxy => ?_⟩
  · have := Nat.two_pow_pos L
    have := Nat.two_pow_pos h
    unfold heavy
    omega
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [net_weight, net_weight]
    cases a <;> cases b <;> simp only [wt]
    all_goals
      simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq, ite_eq_right_iff]
      rintro rfl
      simp [Sym2.eq_swap] at hxy

end Node

/-! ### The choice of the parameters -/

/-- The network has at most `n` nodes. -/
private lemma node_count {n s Y p N : ℕ} (hs : 0 < s) (hY : 2 ≤ Y) (hn : 18 * s * Y ^ 2 ≤ n)
    (hp : 4 * Y * p ≤ n) (hN : N ≤ 4 * s * Y) : 1 + N + p + (p * Y + 2 * Y) ≤ n := by
  have h1 : 2 * (s * Y) ≤ s * Y ^ 2 := by nlinarith [Nat.mul_le_mul_left (s * Y) hY]
  have h2 : 1 * Y ≤ s * Y := Nat.mul_le_mul_right Y hs
  have h3 : 2 * p ≤ Y * p := Nat.mul_le_mul_right p hY
  nlinarith

/-- With at most `2 ^ s` register values, `Y - 1` rounds are too few to carry the matrix. -/
private lemma bits_lt {n s L h Y p N : ℕ} (hs : 0 < s) (hY : 2 ≤ Y) (hh : 0 < h) (hL : h ≤ 2 * L)
    (hn : 18 * s * Y ^ 2 ≤ n) (hp : p = n / (4 * Y)) (hN : 4 * s * Y ≤ L * N) :
    s * (p * Y + 2 * Y + N * ((Y - 1) * h)) < L * (N * p) := by
  have hdiv : n < 4 * Y * (p + 1) := hp ▸ Nat.lt_mul_div_succ n (by omega)
  have hsY : 1 * Y ≤ s * Y := Nat.mul_le_mul_right Y hs
  have h2 : 4 * s * Y ≤ p := by
    by_contra! hcon
    have := Nat.mul_le_mul_left (4 * Y) hcon
    nlinarith
  have hp2 : 2 ≤ p := by nlinarith
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hN; nlinarith)
  have h1 : 2 * (s * (p * Y + 2 * Y)) ≤ L * (N * p) := by
    calc 2 * (s * (p * Y + 2 * Y)) = 2 * s * Y * (p + 2) := by ring
      _ ≤ 2 * s * Y * (2 * p) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * s * Y * p := by ring
      _ ≤ L * N * p := Nat.mul_le_mul_right _ hN
      _ = L * (N * p) := by ring
  have h3 : 2 * (s * ((Y - 1) * h)) < L * p := by
    calc 2 * (s * ((Y - 1) * h)) < 2 * (s * (Y * h)) := by
          gcongr
          omega
      _ ≤ 2 * (s * (Y * (2 * L))) := by gcongr
      _ = L * (4 * s * Y) := by ring
      _ ≤ L * p := Nat.mul_le_mul_left _ h2
  have h4 := Nat.mul_lt_mul_of_pos_left h3 hNpos
  nlinarith

/-- `2 ^ h` is the largest power of two with `18 * s * (2 ^ h) ^ 2 ≤ n`. -/
private lemma exists_height {n s : ℕ} (hs : 0 < s) (hn : 72 * s ≤ n) :
    ∃ h, 1 ≤ h ∧ 18 * s * (2 ^ h) ^ 2 ≤ n ∧ n < 72 * s * (2 ^ h) ^ 2 := by
  have h0 : 0 < 18 * s := by omega
  have hx : 4 ≤ n / (18 * s) := (Nat.le_div_iff_mul_le h0).mpr (by omega)
  have h1 := (Nat.le_div_iff_mul_le h0).mp (Nat.pow_log_le_self 4 (x := n / (18 * s)) (by omega))
  have h2 := (Nat.div_lt_iff_lt_mul h0).mp
    (Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (n / (18 * s)))
  have h3 (k : ℕ) : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [pow_succ] at h2
  refine ⟨Nat.log 4 (n / (18 * s)), Nat.log_pos (by norm_num) hx, ?_, ?_⟩ <;> rw [h3] <;> linarith

open Node in
/-- **Few register bits force many rounds.** Let `A` be an algorithm with at most `2 ^ s` register
values that is self-stabilizing for shortest path distances on all admissible networks with
`n ≥ 72 * s` nodes. Then there are two admissible networks that differ by the decrease of
one weight, the second of hop diameter at most `log₂ n + 5`, and a legitimate configuration of the
first network from which the outputs on the second network are still wrong in some round `t` with
`t + 1 > √(n / (72 * s))`. -/
public theorem RegisterAlgorithm.exists_not_isCorrect [Fintype R] [Nonempty R] {s : ℕ} (hs : 0 < s)
    (hR : Fintype.card R ≤ 2 ^ s) (hsn : 72 * s ≤ n) (A : RegisterAlgorithm n R)
    (hA : ∀ N : RegisterNetwork n, N.IsAdmissible → SelfStabilizing (A.lts N) (A.Legitimate N)) :
    ∃ (N N' : RegisterNetwork n) (c : Fin n → R) (t : ℕ), N.IsAdmissible ∧ N'.IsAdmissible ∧
      N.IsDecrease N' ∧ N'.graph.ediam ≤ (Nat.log 2 n + 5 : ℕ) ∧ c ∈ A.Legitimate N ∧
      n < 72 * s * (t + 1) ^ 2 ∧ ¬ A.IsCorrect N' ((A.next N')^[t] c) := by
  obtain ⟨h, hh, hle, hlt⟩ := exists_height hs hsn
  have hY : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  have hlogh : 2 * h + 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) <| by
    calc 2 ^ (2 * h + 4) = 16 * 1 * (2 ^ h) ^ 2 := by ring
      _ ≤ 18 * s * (2 ^ h) ^ 2 := by gcongr <;> omega
      _ ≤ n := hle
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 n = L + 2 := ⟨Nat.log 2 n - 2, by omega⟩
  have hLn : 4 * 2 ^ L ≤ n := by
    calc 4 * 2 ^ L = 2 ^ Nat.log 2 n := by rw [hL]; ring
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hbits := bits_lt hs hY hh (L := L) (by omega) hle rfl (Nat.le_mul_of_pos_left _ (by omega))
  have hcount := node_count hs hY hle (Nat.mul_div_le n _) le_rfl
  have hN : 0 < 4 * s * 2 ^ h := by positivity
  generalize 4 * s * 2 ^ h = N at hbits hcount hN
  generalize n / (4 * 2 ^ h) = p at hbits hcount
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hbits)
  obtain ⟨e⟩ : Nonempty (Node N p h (n - (N + p + (p * 2 ^ h + 2 * 2 ^ h))) ≃ Fin n) :=
    ⟨Fintype.equivFinOfCardEq (by rw [card_eq]; omega)⟩
  have hheavy : heavy L h ≤ n := by unfold heavy; omega
  have hleg (M : Fin N → Fin p → Fin (2 ^ L)) : ∃ c, c ∈ A.Legitimate (net e M none) := by
    have hss := hA _ (isAdmissible_net e M none hp hN hheavy)
    obtain ⟨ss, _, -, hexec⟩ := hss.exists_omegaExecution fun _ => Classical.arbitrary R
    obtain ⟨T, hT⟩ := hss.eventually_legitimate hexec
    exact ⟨ss T, hT T le_rfl⟩
  choose C hC using hleg
  obtain ⟨M, i, hMi⟩ : ∃ M i, ¬ A.IsCorrect (net e M (some i))
      ((A.next (net e M (some i)))^[2 ^ h - 1] (C M)) := by
    by_contra! hall
    have h1 := (card_pow_le A e C hall).trans (Nat.pow_le_pow_left hR _)
    rw [← pow_mul, ← pow_mul, Nat.pow_le_pow_iff_right (by norm_num)] at h1
    exact absurd h1 hbits.not_ge
  refine ⟨net e M none, net e M (some i), C M, 2 ^ h - 1, isAdmissible_net e M _ hp hN hheavy,
    isAdmissible_net e M _ hp hN hheavy, isDecrease_net e M i,
    SimpleGraph.ediam_le_of_edist_le fun u v => (edist_le e M _ hp hN u v).trans
      (Nat.cast_le.mpr (by omega)), hC M, ?_, hMi⟩
  rwa [Nat.sub_add_cancel (by omega)]

end Cslib.Distributed.SelfStabilization
