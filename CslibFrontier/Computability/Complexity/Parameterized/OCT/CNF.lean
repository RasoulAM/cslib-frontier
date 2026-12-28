/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Counter
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Compression
public import CslibFrontier.Logics.Propositional.CNF.ExactOne
public import Mathlib.Data.List.ProdSigma

/-!
# Width-three CNF for one deletion region

Promote the vertices of a chosen interior region to the boundary. For each boundary vertex
use three indicators for deletion and the two colors. A pair of color choices conflicts
when it violates a boundary edge or requires incompatible flips of one remaining component.
The complement of the region needs no variables. A counter charges every listed deletion,
including repeated occurrences.

## Main definitions

* `Cslib.Complexity.OCT.CNF.promote` computes the lists and edge relations on fixed types.
  The dependent region instance restricts these relations to vertices of the appropriate type.
* `Cslib.Complexity.OCT.CNF.Restricted` asks for an assignment whose interior deletions
  lie in the chosen region.
* `Cslib.Complexity.OCT.CNF.budgeted` combines the color constraints with the deletion budget.

## Main results

* `Cslib.Complexity.OCT.CNF.restricted_iff` characterizes restricted feasibility by
  satisfiability when every interior vertex outside the region is listed.
* `Cslib.Complexity.OCT.CNF.recover_valid` reconstructs an assignment on the original graph
  from a satisfying assignment when both lists are complete.

## References

Adapted from SiliconRaven's [OCT/CNF.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/CNF.lean
-/

public section

namespace Cslib.Complexity.OCT.CNF

open Cslib.Logic

variable {T H : Type*}

section Components

variable (G : Instance T H) [DecidableEq H] [DecidableRel G.outside]

/-- Expand a seed for a given number of steps, adding listed neighbors in either direction. -/
@[expose] def ball (v : H) : ℕ → Finset H
  | 0 => {v}
  | i + 1 =>
    let s := ball v i
    s ∪ G.h.toFinset.filter (fun y => ∃ x ∈ s, G.outside x y ∨ G.outside y x)

/-- When the list is complete, this expansion computes the undirected component. -/
@[expose] def component (v : H) : Finset H := ball G v G.h.toFinset.card

private theorem ball_stable (allH : ∀ x, x ∈ G.h) (v : H) :
    ball G v (G.h.toFinset.card + 1) = component G v := by
  have aux : ∀ n, ball G v (n + 1) = ball G v n ∨ n < (ball G v n).card := by
    intro n
    induction n with
    | zero => exact Or.inr (by simp [ball])
    | succ n ih =>
      by_cases e : ball G v (n + 1) = ball G v n
      · left
        rw [ball, e]
        exact e
      · right
        have small := ih.resolve_left e
        have sub : ball G v n ⊆ ball G v (n + 1) := Finset.subset_union_left
        have lt : (ball G v n).card < (ball G v (n + 1)).card :=
          Nat.lt_of_not_ge fun h => e (Finset.eq_of_subset_of_card_le sub h).symm
        omega
  have bounded : component G v ⊆ G.h.toFinset := fun x _ => List.mem_toFinset.mpr (allH x)
  exact (aux _).resolve_right (Nat.not_lt_of_ge (Finset.card_le_card bounded))

private theorem mem_component (allH : ∀ x, x ∈ G.h) (v z : H) :
    z ∈ component G v ↔ Relation.EqvGen G.outside v z := by
  have sound : ∀ n x, x ∈ ball G v n → Relation.EqvGen G.outside v x := by
    intro n
    induction n with
    | zero => simp [ball, Relation.EqvGen.refl]
    | succ n ih =>
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ih x hx
      obtain ⟨_, y, hy, e | e⟩ := Finset.mem_filter.mp hx
      · exact .trans _ _ _ (ih y hy) (.rel _ _ e)
      · exact .trans _ _ _ (ih y hy) (.symm _ _ (.rel _ _ e))
  have seed : ∀ n, v ∈ ball G v n := by
    intro n
    induction n with
    | zero => simp [ball]
    | succ n ih => exact Finset.mem_union_left _ ih
  have step (x y : H) (h : G.outside x y ∨ G.outside y x)
      (hx : x ∈ component G v) : y ∈ component G v := by
    rw [← ball_stable G allH v]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (allH y), x, hx, h⟩)
  have closed : Relation.EqvGen G.outside ≤
      fun x y => (x ∈ component G v ↔ y ∈ component G v) :=
    Relation.eqvGen_le fun x y e => ⟨step x y (.inl e), step y x (.inr e)⟩
  exact ⟨sound _ _, fun e => (closed _ _ e).mp (seed _)⟩

end Components

section Extension
variable (G : Instance T H) [DecidableEq H] [DecidableRel G.outside] [DecidableRel G.cross]

/-- Flip a component only if some surviving incidence requests a flip. -/
@[expose] def extension (d c : T → Bool) (v : H) : Bool :=
  let C := component G v
  G.base v ^^ G.w.any (fun u =>
    G.h.any (fun z => decide (G.cross u z ∧ z ∈ C ∧ d u = false ∧ (c u == G.base z) = true)))

private theorem extension_valid (allH : ∀ v, v ∈ G.h) (d c : T → Bool)
    (listed : ∀ u, d u = false → u ∈ G.w)
    (hc : ∀ u w v z, G.cross u v → G.cross w z → Relation.EqvGen G.outside v z →
      d u = false → d w = false → (c u == G.base v) = (c w == G.base z)) :
    ProperOff G.outside (fun _ => false) (extension G d c) ∧
      ∀ u v, G.cross u v → d u = false → c u ≠ extension G d c v := by
  classical
  let demand (v : H) := ∃ u z, G.cross u z ∧ Relation.EqvGen G.outside z v ∧
    d u = false ∧ (c u == G.base z) = true
  have formula (v : H) : extension G d c v = (G.base v ^^ decide (demand v)) := by
    have sym (z : H) : Relation.EqvGen G.outside v z ↔ Relation.EqvGen G.outside z v :=
      ⟨.symm _ _, .symm _ _⟩
    unfold extension
    dsimp only
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, allH, true_and, decide_eq_true_iff, mem_component G allH,
      sym, demand]
    exact ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, z, e, h, du, b⟩ =>
      ⟨u, listed u du, z, e, h, du, b⟩⟩
  have transport {v z : H} (e : Relation.EqvGen G.outside v z) : demand v → demand z := by
    rintro ⟨u, y, a, b, f, h⟩
    exact ⟨u, y, a, .trans _ _ _ b e, f, h⟩
  constructor
  · intro v z e _ _
    have eq : demand v = demand z :=
      propext ⟨transport (.rel _ _ e), transport (.symm _ _ (.rel _ _ e))⟩
    have recolor : ∀ a b f : Bool, a ≠ b → (a ^^ f) ≠ (b ^^ f) := by decide
    rw [formula, formula, eq]
    exact recolor _ _ _ (G.bipartite _ _ e)
  · intro u v e hd
    have flip : decide (demand v) = (c u == G.base v) := by
      cases h : c u == G.base v
      · apply decide_eq_false
        rintro ⟨w, z, ew, ez, dw, hw⟩
        rw [hc w u z v ew e ez dw hd, h] at hw
        contradiction
      · exact decide_eq_true ⟨u, v, e, .refl _, hd, h⟩
    have opposite : ∀ a b : Bool, a ≠ (b ^^ (a == b)) := by decide
    rw [formula, flip]
    exact opposite _ _

end Extension

/-- Each vertex has a deletion indicator and one indicator for each surviving color. -/
abbrev Var (T : Type*) := T × Option Bool

/-- Read the deletion indicator. -/
@[expose] def deleted (a : Var T → Bool) (u : T) := a (u, none)

/-- Read the indicator for the second color. A deleted vertex needs no color. -/
@[expose] def color (a : Var T → Bool) (u : T) := a (u, some true)

private theorem sat_one (u : T) (a : Var T → Bool) :
    PL.CNF.eval a (PL.Clause.oneEncoding
      [((u, none), true), ((u, some false), true), ((u, some true), true)]) = true ↔
      ∀ i, a (u, some i) = true ↔ deleted a u = false ∧ color a u = i := by
  simp only [PL.Clause.eval_oneEncoding, PL.Clause.evalOne_eq_true_iff, List.countP_cons,
    List.countP_nil, ← cond_eq_ite, deleted, color, Bool.forall_bool]
  simp only [PL.Literal.eval_mk]
  cases a (u, none) <;> cases a (u, some false) <;> cases a (u, some true) <;> decide

section Formula
variable (G : Instance T H) [DecidableEq H]
  [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]

/-- Test both kinds of conflicts, including incidences at the same terminal. -/
@[expose] def bad (p : (T × Bool) × (T × Bool)) : Bool :=
  let ((u, i), (w, j)) := p
  decide (G.inside u w ∧ i = j) ||
    G.h.any (fun v =>
      let C := component G v
      G.h.any (fun z => decide (G.cross u v ∧ G.cross w z ∧ z ∈ C ∧
        (i == G.base v) ≠ (j == G.base z))))

private theorem bad_iff (allH : ∀ v, v ∈ G.h) (u w : T) (i j : Bool) :
    bad G ((u, i), (w, j)) = true ↔ (G.inside u w ∧ i = j) ∨
      ∃ v z, G.cross u v ∧ G.cross w z ∧ Relation.EqvGen G.outside v z ∧
        (i == G.base v) ≠ (j == G.base z) := by
  simp [bad, List.any_eq_true, allH, mem_component G allH]

/-- Choose exactly one state per vertex and exclude conflicting pairs of colors. -/
@[expose] def formula : PL.CNF (Var T) :=
  let states := G.w ×ˢ [false, true]
  G.w.flatMap (fun u => PL.Clause.oneEncoding
    [((u, none), true), ((u, some false), true), ((u, some true), true)]) ++
    ((states ×ˢ states).filter (bad G)).map fun ((u, i), (w, j)) =>
      [((u, some i), false), ((w, some j), false)]

private theorem sat_parts (a : Var T → Bool) :
    PL.CNF.eval a (formula G) = true ↔
      (∀ u ∈ G.w, ∀ i, a (u, some i) = true ↔ deleted a u = false ∧ color a u = i) ∧
      ∀ u ∈ G.w, ∀ w ∈ G.w, ∀ i j, bad G ((u, i), (w, j)) = true →
        ¬ (a (u, some i) = true ∧ a (w, some j) = true) := by
  simp only [formula, PL.CNF.eval_append, Bool.and_eq_true, PL.CNF.eval_flatMap_eq_true_iff,
    sat_one, PL.CNF.eval_map_eq_true_iff]
  apply and_congr_right
  intro _
  have neg (u w : T) (i j : Bool) :
      PL.Clause.eval a [((u, some i), false), ((w, some j), false)] = true ↔
        ¬ (a (u, some i) = true ∧ a (w, some j) = true) := by
    simp only [PL.Clause.eval_cons, PL.Literal.eval_mk, PL.Clause.eval_nil]
    cases a (u, some i) <;> cases a (w, some j) <;> decide
  constructor
  · intro h u hu w hw i j e
    have mem (x : T) (hx : x ∈ G.w) (b : Bool) : (x, b) ∈ G.w ×ˢ [false, true] :=
      List.mem_product.mpr ⟨hx, by cases b <;> simp⟩
    exact (neg _ _ _ _).mp <| h ((u, i), (w, j)) <| List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨mem u hu i, mem w hw j⟩, e⟩
  · rintro h ⟨⟨u, i⟩, ⟨w, j⟩⟩ hp
    obtain ⟨hu, hw⟩ := List.mem_product.mp (List.mem_filter.mp hp).1
    exact (neg _ _ _ _).mpr <| h u (List.mem_product.mp hu).1 w (List.mem_product.mp hw).1 i j
      (List.mem_filter.mp hp).2

private theorem decode (allH : ∀ v, v ∈ G.h)
    (a : Var T → Bool) (ha : PL.CNF.eval a (formula G) = true)
    (d : T → Bool) (kept : ∀ u, d u = false → u ∈ G.w ∧ deleted a u = false) :
    ProperOff G.inside d (color a) ∧
    ProperOff G.outside (fun _ => false) (extension G d (color a)) ∧
    ∀ u v, G.cross u v → d u = false → color a u ≠ extension G d (color a) v := by
  obtain ⟨ho, hb⟩ := (sat_parts G a).mp ha
  have retained (u : T) (hu : d u = false) : a (u, some (color a u)) = true :=
    (ho u (kept u hu).1 _).mpr ⟨(kept u hu).2, rfl⟩
  constructor
  · intro u w e du dw eq
    exact hb u (kept u du).1 w (kept w dw).1 _ _
      ((bad_iff G allH u w _ _).mpr (.inl ⟨e, eq⟩)) ⟨retained u du, retained w dw⟩
  · apply extension_valid G allH _ _ (fun u hu => (kept u hu).1)
    intro u w v z eu ew ez du dw
    by_contra ne
    exact hb u (kept u du).1 w (kept w dw).1 _ _
      ((bad_iff G allH u w _ _).mpr (.inr ⟨v, z, eu, ew, ez, ne⟩))
      ⟨retained u du, retained w dw⟩

private theorem encode (allH : ∀ v, v ∈ G.h) (d c : T → Bool) (t : H → Bool)
    (hi : ProperOff G.inside d c) (ho : ProperOff G.outside (fun _ => false) t)
    (hc : ∀ u v, G.cross u v → d u = false → c u ≠ t v) :
    ∃ a, PL.CNF.eval a (formula G) = true ∧ deleted a = d := by
  let a : Var T → Bool
    | (u, none) => d u
    | (u, some i) => decide (d u = false ∧ c u = i)
  refine ⟨a, (sat_parts G a).mpr ⟨?_, ?_⟩, rfl⟩
  · intro u _ i
    simp only [deleted, color, a]
    cases d u <;> cases c u <;> cases i <;> decide
  · rintro u _ w _ i j hb ⟨hu, hw⟩
    obtain ⟨du, rfl⟩ := of_decide_eq_true hu
    obtain ⟨dw, rfl⟩ := of_decide_eq_true hw
    rcases (bad_iff G allH u w _ _).mp hb with ⟨e, eq⟩ | ⟨v, z, eu, ew, ez, ne⟩
    · exact hi u w e du dw eq
    · apply ne
      have same : ∀ a b x y : Bool, a ≠ b → x ≠ y → (a ^^ x) = (b ^^ y) := by decide
      have required : ∀ a b x : Bool, a ≠ x → (a == b) = (b ^^ x) := by decide
      rw [required _ _ _ (hc u v eu du), required _ _ _ (hc w z ew dw)]
      exact Relation.eqvGen_le (r := G.outside)
        (r' := fun x y => (G.base x ^^ t x) = (G.base y ^^ t y))
        (fun x y e => same _ _ _ _ (G.bipartite x y e) (ho x y e rfl rfl)) v z ez

private theorem formula_width : Counter.Width3 (formula G) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨u, _, h⟩ := List.mem_flatMap.mp h
    simp only [PL.Clause.oneEncoding, PL.Clause.atMostOneOccurrences, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    simp

private theorem formula_length :
    (formula G).length ≤ 4 * G.w.length + (2 * G.w.length) ^ 2 := by
  let states := G.w ×ˢ [false, true]
  have bound := List.length_filter_le (bad G) (states ×ˢ states)
  simp only [formula, List.length_append, List.length_flatMap, List.length_map]
  apply Nat.add_le_add
  · simp [PL.Clause.oneEncoding, PL.Clause.atMostOneOccurrences, Nat.mul_comm]
  · simpa [states, List.length_product, pow_two, Nat.mul_comm] using bound

end Formula

/-- A feasible assignment with no interior deletions outside the allowed region. -/
@[expose] def Restricted (G : Instance T H) (J : Finset H) (k : ℕ) : Prop :=
  ∃ a, Iterative.Good G k a ∧ ∀ v, v ∉ J → a.deleteInterior v = false

section Region

variable (G : Instance T H) (J : Finset H) [DecidableEq H]

/-- Boundary labels after promoting the chosen interior vertices. -/
abbrev Region (T : Type*) (J : Finset H) := T ⊕ ↥J

/-- Keep the original vertex types while promoting the listed members of the region
to the boundary. Preserve repeated occurrences. A new crossing edge may come
from either orientation of an interior edge. -/
@[expose] def promote : Instance (T ⊕ H) H where
  w := G.w.map Sum.inl ++ (G.h.filter (· ∈ J)).map Sum.inr
  h := G.h.filter (· ∉ J)
  inside := Sum.elim (fun u => Sum.elim (G.inside u) (G.cross u))
    (fun v => Sum.elim (fun w => G.cross w v) (G.outside v))
  outside := G.outside
  cross := Sum.elim G.cross (fun z v => G.outside z v ∨ G.outside v z)
  base := G.base
  bipartite := G.bipartite

instance [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside] :
    DecidableRel (promote G J).inside
  | .inl u, .inl w => inferInstanceAs (Decidable (G.inside u w))
  | .inl u, .inr v => inferInstanceAs (Decidable (G.cross u v))
  | .inr v, .inl u => inferInstanceAs (Decidable (G.cross u v))
  | .inr v, .inr z => inferInstanceAs (Decidable (G.outside v z))

instance [DecidableRel G.outside] : DecidableRel (promote G J).outside :=
  inferInstanceAs (DecidableRel G.outside)

instance [DecidableRel G.cross] [DecidableRel G.outside] : DecidableRel (promote G J).cross
  | .inl u, v => inferInstanceAs (Decidable (G.cross u v))
  | .inr z, v => inferInstanceAs (Decidable (G.outside z v ∨ G.outside v z))

/-- Promote a region into the boundary, preserving the order and multiplicity of both lists.
For an edge split by the promotion, either orientation creates a crossing edge. -/
@[expose] def region : Instance (Region T J) {v // v ∉ J} where
  w := G.w.map Sum.inl ++ ((G.h.filter (· ∈ J)).attachWith (· ∈ J)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)).map Sum.inr
  h := (G.h.filter (· ∉ J)).attachWith (· ∉ J)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  inside x y := (promote G J).inside (x.map id Subtype.val) (y.map id Subtype.val)
  outside x y := (promote G J).outside x.val y.val
  cross x y := (promote G J).cross (x.map id Subtype.val) y.val
  base v := (promote G J).base v.val
  bipartite v z := (promote G J).bipartite v.val z.val

instance [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside] :
    DecidableRel (region G J).inside :=
  fun x y => inferInstanceAs
    (Decidable ((promote G J).inside (x.map id Subtype.val) (y.map id Subtype.val)))

instance [DecidableRel G.outside] : DecidableRel (region G J).outside :=
  fun v z => inferInstanceAs (Decidable (G.outside v z))

instance [DecidableRel G.cross] [DecidableRel G.outside] :
    DecidableRel (region G J).cross :=
  fun x y => inferInstanceAs (Decidable ((promote G J).cross (x.map id Subtype.val) y.val))

/-- Promotion preserves completeness of the two lists, even with repetitions. -/
theorem region_all (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h) :
    (∀ u, u ∈ (region G J).w) ∧ (∀ v, v ∈ (region G J).h) := by
  constructor
  · rintro (u | v)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, allT u, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨v, (List.mem_attachWith _ _).mpr (List.mem_filter.mpr
          ⟨allH _, decide_eq_true v.property⟩), rfl⟩)
  · exact fun v => (List.mem_attachWith _ _).mpr
      (List.mem_filter.mpr ⟨allH _, decide_eq_true v.property⟩)

/-- If the promoted vertices occur once each, the boundary grows by the region size. -/
theorem region_length (allH : ∀ v ∈ J, v ∈ G.h) (nd : (G.h.filter (· ∈ J)).Nodup) :
    (region G J).w.length = G.w.length + J.card := by
  have eq : (G.h.filter (· ∈ J)).toFinset = J := by
    ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨allH v h, h⟩⟩
  simp only [region, List.length_append, List.length_map, List.length_attachWith,
    ← List.toFinset_card_of_nodup nd, eq]

/-- Read the deletion bits of promoted interior vertices. -/
@[expose] def interior (d : Region T J → Bool) (v : H) : Bool :=
  if hv : v ∈ J then d (.inr ⟨v, hv⟩) else false

private theorem region_cost (d : Region T J → Bool) :
    (region G J).w.countP d = G.w.countP (d ∘ Sum.inl) + G.h.countP (interior J d) := by
  simp only [region, List.countP_append, List.countP_map]
  congr 1
  have eq : d ∘ (Sum.inr : ↥J → Region T J) = interior J d ∘ Subtype.val := by
    funext v
    simp [interior, v.property]
  rw [eq, ← List.countP_map, List.attachWith_map_subtype_val, List.countP_filter]
  congr 1
  funext v
  by_cases h : v ∈ J <;> simp [interior, h]

/-- Restore the interior coloring from the promoted and unpromoted parts. -/
@[expose] def combined (c : Region T J → Bool) (f : {v // v ∉ J} → Bool) (v : H) :=
  if h : v ∈ J then c (.inr ⟨v, h⟩) else f ⟨v, h⟩

private theorem region_decode (d c : Region T J → Bool) (f : {v // v ∉ J} → Bool)
    (hi : ProperOff (region G J).inside d c)
    (ho : ProperOff (region G J).outside (fun _ => false) f)
    (hc : ∀ u v, (region G J).cross u v → d u = false → c u ≠ f v) :
    ProperOff G.inside (d ∘ Sum.inl) (c ∘ Sum.inl) ∧
    ProperOff G.outside (interior J d) (combined J c f) ∧
    ∀ u v, G.cross u v → d (.inl u) = false → interior J d v = false →
      c (.inl u) ≠ combined J c f v := by
  refine ⟨fun u w e => hi (.inl u) (.inl w) e, ?_, ?_⟩
  · intro v z e hv hz
    by_cases a : v ∈ J <;> by_cases b : z ∈ J <;>
      simp only [interior, combined, a, b, dite_true, dite_false] at hv hz ⊢
    · exact hi (.inr ⟨v, a⟩) (.inr ⟨z, b⟩) e hv hz
    · exact hc (.inr ⟨v, a⟩) ⟨z, b⟩ (.inl e) hv
    · exact Ne.symm (hc (.inr ⟨z, b⟩) ⟨v, a⟩ (.inr e) hz)
    · exact ho ⟨v, a⟩ ⟨z, b⟩ e rfl rfl
  · intro u v e hu hv
    by_cases a : v ∈ J <;> simp only [interior, combined, a, dite_true, dite_false] at hv ⊢
    · exact hi (.inl u) (.inr ⟨v, a⟩) e hu hv
    · exact hc (.inl u) ⟨v, a⟩ e hu

private theorem region_iff (k : ℕ) : Restricted G J k ↔
    ∃ d c f, (region G J).w.countP d ≤ k ∧ ProperOff (region G J).inside d c ∧
      ProperOff (region G J).outside (fun _ => false) f ∧
      ∀ u v, (region G J).cross u v → d u = false → c u ≠ f v := by
  constructor
  · rintro ⟨⟨d, c, x, t⟩, ⟨hb, hi, ho, hc⟩, hx⟩
    dsimp only at hb hi ho hc hx
    let d' : Region T J → Bool := Sum.elim d (fun v => x v)
    let c' : Region T J → Bool := Sum.elim c (fun v => t v)
    refine ⟨d', c', fun v => t v, ?_, ?_, ?_, ?_⟩
    · have eq : interior J d' = x := by
        funext v
        by_cases h : v ∈ J
        · simp [interior, d', h]
        · simp [interior, h, hx v h]
      rw [region_cost, eq]
      exact hb
    · rintro (u | v) (w | z) e hu hw
      · exact hi u w e hu hw
      · exact hc u z e hu hw
      · exact Ne.symm (hc w v e hw hu)
      · exact ho v z e hu hw
    · exact fun v z e _ _ => ho v z e (hx _ v.property) (hx _ z.property)
    · rintro (u | v) z e h
      · exact hc u z e h (hx _ z.property)
      · rcases e with e | e
        · exact ho v z e h (hx _ z.property)
        · exact Ne.symm (ho z v e (hx _ z.property) h)
  · rintro ⟨d, c, f, hb, hi, ho, hc⟩
    rw [region_cost] at hb
    exact ⟨⟨d ∘ Sum.inl, c ∘ Sum.inl, interior J d, combined J c f⟩,
      ⟨hb, region_decode G J d c f hi ho hc⟩, fun v h => dite_eq_right h⟩

end Region

section Budget
open Counter (Width3)

variable (G : Instance T H)

/-- State indicators and the auxiliary wires of the budget counter. -/
abbrev BudgetVar := Var T ⊕ Fin (20 * G.w.length)

/-- Enumerate the three states of each listed vertex before the counter wires. -/
@[expose] def labels : List (BudgetVar G) :=
  (G.w ×ˢ [none, some false, some true]).map Sum.inl ++
    (List.finRange (20 * G.w.length)).map Sum.inr

/-- Each boundary occurrence contributes three state labels and twenty counter labels. -/
theorem labels_length : (labels G).length = 23 * G.w.length := by
  simp only [labels, List.length_append, List.length_map, List.length_product,
    List.length_finRange, List.length_cons, List.length_nil]
  omega

/-- A full boundary list suffices to enumerate the entire variable type. -/
theorem labels_all (allT : ∀ u, u ∈ G.w) (x : BudgetVar G) : x ∈ labels G := by
  rcases x with ⟨u, i⟩ | z
  · apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨_, List.mem_product.mpr ⟨allT u, ?_⟩, rfl⟩
    rcases i with _ | (_ | _) <;> simp
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨z, List.mem_finRange _, rfl⟩)

variable [DecidableEq H] [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]

/-- The color constraints and the counter share precisely the deletion indicators. -/
@[expose] def budgeted (k : ℕ) : PL.CNF (BudgetVar G) :=
  PL.CNF.relabel Sum.inl (formula G) ++
    PL.CNF.relabel (Sum.map (fun u => (u, none)) id) (Counter.formula G.w k)

/-- The combined formula has width at most three for every budget. -/
theorem budgeted_width (k : ℕ) : Width3 (budgeted G k) := by
  unfold budgeted Width3
  exact List.forall_mem_append.mpr
    ⟨(Counter.width_rename _ _).mpr (formula_width G),
      (Counter.width_rename _ _).mpr (Counter.width_formula _ _)⟩

/-- A quadratic upper bound on the number of clauses in terms of the boundary list length. -/
theorem budgeted_length (k : ℕ) :
    (budgeted G k).length ≤ 104 * G.w.length + (2 * G.w.length) ^ 2 := by
  have := formula_length G
  have := Counter.length_formula G.w k
  simp only [budgeted, PL.CNF.relabel, List.length_append, List.length_map]
  omega

private theorem budget_decode (k : ℕ) (a : BudgetVar G → Bool)
    (ha : PL.CNF.eval a (budgeted G k) = true) :
    PL.CNF.eval (a ∘ Sum.inl) (formula G) = true ∧
      G.w.countP (deleted (a ∘ Sum.inl)) ≤ k := by
  simp only [budgeted, PL.CNF.eval_append, Bool.and_eq_true, PL.CNF.eval_relabel] at ha
  refine ⟨ha.1, (Counter.sat_formula _ _ _).mp ⟨a ∘ Sum.inr, ?_⟩⟩
  have eq : a ∘ Sum.map (fun u => (u, none)) id =
      Sum.elim (deleted (a ∘ Sum.inl)) (a ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  rw [← eq]
  exact ha.2

omit [DecidableEq H] [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem unlisted (d : T → Bool) {k : ℕ} (hb : G.w.countP d ≤ k) :
    ∃ d' : T → Bool, G.w.countP d' ≤ k ∧ ∀ u, d' u = false → u ∈ G.w ∧ d u = false := by
  classical
  let d' := fun u => if u ∈ G.w then d u else true
  refine ⟨d', ?_, fun u h => ?_⟩
  · rwa [List.countP_congr (p := d') (q := d) (fun u hu => by simp [d', hu])]
  · by_cases hu : u ∈ G.w
    · exact ⟨hu, by simpa [d', hu] using h⟩
    · simp [d', hu] at h

/-- Satisfiability characterizes the restricted deletion problem. A missing boundary label
can be deleted for free. Only the vertices that cannot be deleted need to be listed. -/
theorem restricted_iff (J : Finset H) (k : ℕ) (allH : ∀ v ∉ J, v ∈ G.h) :
    Restricted G J k ↔ PL.CNF.Satisfiable (budgeted (region G J) k) := by
  have hh : ∀ v, v ∈ (region G J).h := fun v =>
    (List.mem_attachWith _ _).mpr (List.mem_filter.mpr
      ⟨allH v v.property, decide_eq_true v.property⟩)
  rw [region_iff]
  constructor
  · rintro ⟨d, c, t, hb, hi, ho, hc⟩
    obtain ⟨a, ha, rfl⟩ := encode _ hh d c t hi ho hc
    obtain ⟨b, hb⟩ := (Counter.sat_formula _ _ _).mpr hb
    refine ⟨Sum.elim a b, ?_⟩
    have eq : Sum.elim a b ∘ Sum.map (fun u => (u, none)) id = Sum.elim (deleted a) b := by
      funext i
      cases i <;> rfl
    simp only [budgeted, PL.CNF.eval_append, Bool.and_eq_true, PL.CNF.eval_relabel, eq]
    exact ⟨ha, hb⟩
  · rintro ⟨a, ha⟩
    obtain ⟨hs, hb⟩ := budget_decode _ k a ha
    obtain ⟨d, hd, kept⟩ := unlisted _ _ hb
    exact ⟨d, _, _, hd, decode _ hh _ hs d kept⟩

/-- Recover a deletion mask and coloring on the original graph. -/
@[expose] def recover (J : Finset H) (a : BudgetVar (region G J) → Bool) :
    Iterative.Assignment T H :=
  let d := deleted (a ∘ Sum.inl)
  let c := color (a ∘ Sum.inl)
  { deleteBoundary := d ∘ Sum.inl
    colorBoundary := c ∘ Sum.inl
    deleteInterior := interior J d
    colorInterior := combined J c (extension (region G J) d c) }

/-- With complete lists the recovered bits themselves give a feasible assignment. -/
theorem recover_valid (J : Finset H) (k : ℕ) (allT : ∀ u, u ∈ G.w)
    (allH : ∀ v, v ∈ G.h) (a : BudgetVar (region G J) → Bool)
    (ha : PL.CNF.eval a (budgeted (region G J) k) = true) :
    Iterative.Good G k (recover G J a) := by
  obtain ⟨ht, hh⟩ := region_all G J allT allH
  obtain ⟨hs, hb⟩ := budget_decode _ k a ha
  obtain ⟨hi, ho, hc⟩ := decode _ hh _ hs (deleted (a ∘ Sum.inl)) (fun u h => ⟨ht u, h⟩)
  rw [region_cost] at hb
  exact ⟨hb, region_decode G J _ _ _ hi ho hc⟩

end Budget

-- In this triangle each boundary vertex occurs twice. With budget one,
-- the only feasible deletion is the unique interior vertex.
private example :
    let G : Instance Bool Unit :=
      ⟨[false, false, true, true], [()], (· ≠ ·), fun _ _ => False,
        fun _ _ => True, fun _ => false, fun _ _ h => h.elim⟩
    ¬ PL.CNF.Satisfiable (budgeted (region G ∅) 1) ∧
      PL.CNF.Satisfiable (budgeted (region G {()}) 1) := by
  intro G
  have full (J : Finset Unit) : ∀ v ∉ J, v ∈ G.h := by simp [G]
  rw [← restricted_iff G _ _ (full _), ← restricted_iff G _ _ (full _)]
  constructor
  · rintro ⟨a, ⟨hb, hi, _, hc⟩, hx⟩
    have hf := hx () (by simp)
    have keep : ∀ u, a.deleteBoundary u = false := by
      simp only [G, List.countP_cons, List.countP_nil] at hb
      intro u
      cases u <;> cases h : a.deleteBoundary false <;>
        cases i : a.deleteBoundary true <;> simp_all
    have e (u : Bool) := hc u () trivial (keep u) hf
    exact hi false true (by decide) (keep false) (keep true)
      ((Bool.eq_not_of_ne (e false)).trans (Bool.eq_not_of_ne (e true)).symm)
  · refine ⟨⟨fun _ => false, id, fun _ => true, fun _ => false⟩, ?_, ?_⟩ <;>
      simp [G, Iterative.Good, ProperOff]

end Cslib.Complexity.OCT.CNF
