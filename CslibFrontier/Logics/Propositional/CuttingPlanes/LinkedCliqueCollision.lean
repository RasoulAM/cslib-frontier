/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes.LinkedCliqueColoring
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Computability.Communication.Lifting.Gadget
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Nonbinary
public import CslibFrontier.Computability.Communication.Lifting.CollisionWidth

/-!
# From linked cutting planes to lifted collision search

We use the complete bipartite case of the grid reduction in
[DeRezendeVinyals2025, Lemma 19]. The result counts *all* nodes in an
integer-weight triangle DAG by assigning one triangle to each wire,
including the input gates. There is no charge for a separate leaf layer.

* `collision_of_separator` works with any grid fitting in the graph.
* `collision_of_clique_helpers` combines this with one-way interpolation.

* `clique_communication_bound` applies nonbinary lifting to get the
  size versus communication tradeoff for this system.
-/

namespace Cslib.Logic.PL.CuttingPlanes
open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.BitString.Graph
open Cslib.Communication.Lifting Finset

variable {n k c m : ℕ}

private theorem grid (hk : 0 < k) (hc : 0 < c) (fit : k * m ≤ n) :
    ∃ (A : (Fin k → Fin m) → BitString (edgeCount n))
      (B : (Fin k → Fin m → Fin c) → BitString (edgeCount n)),
      (∀ x, clique n k (A x) = true) ∧ (∀ y, (graph (B y)).Colorable c) ∧
      ∀ e, ∃ ij, ∀ x y, A x e = true → B y e = false → lift collisionSearch x y ij := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × Fin m) ≤ Fintype.card (Fin n) by simpa)
  let pick (x : Fin k → Fin m) (i : Fin k) := f (i, x i)
  let row := Function.extend f Prod.fst (fun _ => (⟨0, hk⟩ : Fin k))
  let color (y : Fin k → Fin m → Fin c) :=
    Function.extend f (Function.uncurry y) (fun _ => (⟨0, hc⟩ : Fin c))
  refine ⟨fun x => ofFinset (univ.image (pick x)), fun y => ofColoring (color y),
    fun x => clique_ofFinset ?_, fun y => colorable_graph_ofColoring _, ?_⟩
  · have inj : Function.Injective (pick x) := fun _ _ h => (Prod.mk.inj (f.injective h)).1
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  intro e
  let E := (edgeEquiv n).symm e
  obtain ⟨u, v, ne, ends⟩ := card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag E.val E.property)
  refine ⟨(row u, row v), fun x y pos neg => ?_⟩
  change ofFinset (univ.image (pick x)) e = true at pos
  change ofColoring (color y) e = false at neg
  rw [← (edgeEquiv n).apply_symm_apply e, ofFinset_edgeEquiv, decide_eq_true_iff] at pos
  change E.val.toFinset ⊆ univ.image (pick x) at pos
  rw [ends] at pos
  have same : color y u = color y v := by
    by_contra diff
    have hit := (contains_ofColoring_iff (s := E.val.toFinset) (c := color y)).mpr (by
      rw [ends]
      simp [Set.InjOn]
      grind)
    have h := hit E Subset.rfl
    simp [E, neg] at h
  obtain ⟨i, _, rfl⟩ := mem_image.mp (pos (mem_insert_self _ _))
  obtain ⟨j, _, rfl⟩ := mem_image.mp (pos (mem_insert_of_mem (mem_singleton_self _)))
  have distinct : i ≠ j := fun he => ne (congrArg (pick x) he)
  simp only [lift, collisionSearch, ind, row, color, pick,
    f.injective.extend_apply]
    at same ⊢
  exact ⟨distinct, same⟩

/-- Turn any integer monotone separator into an indexed collision protocol.
Each active gate is strictly larger on the clique than on the coloring.
At an active input gate the fixed graph edge determines the answer. -/
public theorem collision_of_separator (hk : 0 < k) (hc : 0 < c) (fit : k * m ≤ n)
    (D : MonRealDAG (edgeCount n) ℤ)
    (pos : ∀ x, clique n k x = true → 0 ≤ D.eval x)
    (neg : ∀ y, (graph y).Colorable c → D.eval y < 0) :
    Nonempty (TriangleDag (lift (m := m) (collisionSearch (k := k) (c := c))) D.size) := by
  obtain ⟨A, B, ok, col, leaf⟩ := grid hk hc fit
  refine ⟨⟨fun t x => -D.evalWire (A x) t, fun t y => -D.evalWire (B y) t,
    ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩, fun x y => neg_lt_neg
      ((neg _ (col y)).trans_le (pos _ (ok x))), ?_⟩⟩
  intro t
  cases h : D.gates t with
  | const z =>
    refine .inl ⟨(⟨0, hk⟩, ⟨0, hk⟩), fun x y bad => ?_⟩
    rw [D.evalWire_const _ _ z h, D.evalWire_const _ _ z h] at bad
    exact (lt_irrefl _ bad).elim
  | var e a b mono =>
    obtain ⟨ij, answer⟩ := leaf e
    refine .inl ⟨ij, fun x y lt => ?_⟩
    rw [D.evalWire_var _ _ _ _ _ _ h, D.evalWire_var _ _ _ _ _ _ h] at lt
    have forced (u v : Bool) : -(if u then b else a) < -(if v then b else a) →
        u = true ∧ v = false := by
      cases u <;> cases v <;> simp
      omega
    exact answer x y (forced _ _ lt).1 (forced _ _ lt).2
  | unary i f mono =>
    refine .inr ⟨i, i, fun x y lt => .inl ?_⟩
    rw [neg_lt_neg_iff, D.evalWire_unary _ _ _ _ _ h, D.evalWire_unary _ _ _ _ _ h] at lt
    exact neg_lt_neg (lt_of_not_ge (fun ge => lt.not_ge (mono ge)))
  | bin i j op mono =>
    refine .inr ⟨i, j, fun x y lt => ?_⟩
    rw [neg_lt_neg_iff, D.evalWire_bin _ _ _ _ _ _ h, D.evalWire_bin _ _ _ _ _ _ h] at lt
    rw [neg_lt_neg_iff, neg_lt_neg_iff]
    exact or_iff_not_imp_left.mpr fun hi => lt_of_not_ge fun hj =>
      lt.not_ge (mono (le_of_not_gt hi) hj)

/-- A proof with g communicated bits yields a triangle DAG for the
large-alphabet pigeonhole search. In particular any lower bound on
the latter transfers with at most a factor 2^g and a factor three. -/
public theorem collision_of_clique_helpers {s g : ℕ} {Y Z : Type}
    (hk : 0 < k) (hc : 0 < c) (fit : k * m ≤ n)
    (f : (Fin k × Fin n → Bool) → Y → Bool)
    (a : Fin g → ((Fin k × Fin n) ⊕ Y))
    (h : BitString (edgeCount n) → (Fin n × Fin c → Bool) → BitString g → Z → Bool)
    (proof : RefutableInSize (LinkedSystem (cliqueWithHelpers f) (coloringWithHelpers h)
      a (Sum.inr ∘ Sum.inl)) s) :
    ∃ d < 2 ^ g * (3 * s + 1),
      Nonempty (TriangleDag (lift (m := m) (collisionSearch (k := k) (c := c))) d) := by
  obtain ⟨D, cost, yes, no⟩ := clique_helpers_separator f a h proof
  exact ⟨D.size, cost, collision_of_separator hk hc fit D yes no⟩

/-- A finite form of the linked clique-coloring tradeoff. Choose m as
the integer part of n/k and w as c minus the integer square root of c.
For k of order n^(1/4) and c = k-1, the ratio of m to the parenthesized
factor grows as n^(1/4-o(1)). -/
public theorem clique_communication_bound {s g w : ℕ} {Y Z : Type}
    (hk : 0 < k) (hm : 0 < m) (fit : k * m ≤ n) (hw : 0 < w) (width : w ≤ c - Nat.sqrt c)
    (f : (Fin k × Fin n → Bool) → Y → Bool)
    (a : Fin g → ((Fin k × Fin n) ⊕ Y))
    (h : BitString (edgeCount n) → (Fin n × Fin c → Bool) → BitString g → Z → Bool)
    (proof : RefutableInSize (LinkedSystem (cliqueWithHelpers f) (coloringWithHelpers h)
      a (Sum.inr ∘ Sum.inl)) s) :
    m ^ w < 2 * (2 ^ g * (3 * s + 1)) * (72 * c * w * (Nat.log 2 (m * k) + 1)) ^ w := by
  have hc : 0 < c := by omega
  obtain ⟨d, bound, ⟨dag⟩⟩ := collision_of_clique_helpers hk hc fit f a h proof
  let p : Fin k → Fin c := fun _ => ⟨0, hc⟩
  have hard : ¬ Narrow collisionSearch (w - 1) ∅ p := by
    intro low
    have := collision_narrow_width low (by simp)
    omega
  exact (nonbinary_lifting hk hm hc hw p hard dag).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left bound (by decide)) (by positivity))

-- A nonbinary instance with a single link, four clique positions and
-- three colors. The width-two estimate rules out proofs of four lines.
private example {Y Z : Type}
    (f : (Fin 4 × Fin 262144 → Bool) → Y → Bool)
    (a : Fin 1 → ((Fin 4 × Fin 262144) ⊕ Y))
    (h : BitString (edgeCount 262144) → (Fin 262144 × Fin 3 → Bool) → BitString 1 → Z → Bool) :
    let Γ := LinkedSystem (cliqueWithHelpers f) (coloringWithHelpers h) a (Sum.inr ∘ Sum.inl)
    (∃ s, RefutableInSize Γ s) ∧ ¬ RefutableInSize Γ 4 := by
  intro Γ
  obtain ⟨s, ref⟩ := clique_helpers_refutable (by decide : 3 < 4) f a h
  have : Nat.sqrt 3 < 2 := Nat.sqrt_lt.mpr (by decide)
  refine ⟨⟨s, ref⟩, fun small => ?_⟩
  have bound := clique_communication_bound (m := 65536) (w := 2)
    (by decide) (by decide) (by decide) (by decide) (by omega) f a h small
  rw [show Nat.log 2 (65536 * 4) = 18 by decide] at bound
  omega

end Cslib.Logic.PL.CuttingPlanes
