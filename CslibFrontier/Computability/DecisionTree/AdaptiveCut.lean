/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Prod

/-!
# Counting adaptive decision trees at a cut

At each level a tree chooses a query from a prescribed finite set. Different nodes on the
same level may choose different queries. How many members of a family of Boolean labelings
can such trees compute, allowing a different tree for every member?

Split the levels into a prefix and a suffix. For each prefix query, follow a branch containing
at least half the remaining rows. The branch can be fixed from the query and the rows alone.
This charges just one query choice per prefix level, even though the tree is adaptive.
After the cut we count all query choices and leaf labels in the remaining subtree.

## Main results

* `Cslib.DecisionTree.card_computed_le_of_cut` bounds the number of computable labelings,
  counting multiplicities, given a bound on agreement with any labeling on `D` rows.
* `Cslib.DecisionTree.exists_not_computed_of_cut` gives a missing labeling for a family
  whose restrictions to any `D` rows are uniform.

This is an independent counting argument for the existing Boolean decision tree model.
-/

public section

namespace Cslib.DecisionTree

open Finset

variable {ι X Ω : Type*}

/-- Every path uses exactly one query per level, in order. Each node chooses its own query
from the finite set for its level. Queries may repeat and leaves may carry arbitrary bits. -/
inductive UsesLevels : DecisionTree ι Bool → List (Finset ι) → Prop where
  /-- A leaf has no queries left. -/
  | leaf (b : Bool) : UsesLevels (.leaf b) []
  /-- Both continuations use the remaining levels. -/
  | node {i : ι} {l r : DecisionTree ι Bool} {L : Finset ι} {ls : List (Finset ι)}
      (hi : i ∈ L) (hl : UsesLevels l ls) (hr : UsesLevels r ls) :
      UsesLevels (.node i l r) (L :: ls)

private theorem suffix_cover (post : List (Finset ι)) :
    ∃ ts : Finset (DecisionTree ι Bool),
      #ts ≤ post.foldr (fun L c => #L * c ^ 2) 2 ∧ ∀ t, UsesLevels t post → t ∈ ts := by
  classical
  induction post with
  | nil =>
    refine ⟨{leaf false, leaf true}, ?_, ?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro t ht
      cases ht with
      | leaf b => cases b <;> simp
  | cons L ls ih =>
    obtain ⟨ts, hcard, hmem⟩ := ih
    refine ⟨(L ×ˢ (ts ×ˢ ts)).image (fun (i, l, r) => node i l r), ?_, ?_⟩
    · refine card_image_le.trans ?_
      rw [card_product, card_product, List.foldr_cons, ← sq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2)
    · intro t ht
      cases ht with
      | node hi hl hr =>
        exact mem_image.mpr ⟨(_, _, _), mem_product.mpr
          ⟨hi, mem_product.mpr ⟨hmem _ hl, hmem _ hr⟩⟩, rfl⟩

private theorem exists_large_branch (read : X → ι → Bool) (rows : Finset X) {n : ℕ}
    (hn : 2 * n ≤ #rows) (i : ι) : ∃ b : Bool, n ≤ #{x ∈ rows | read x i = b} := by
  obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := rows) (t := univ) (f := fun x => read x i) (n := n)
    (fun _ _ => mem_univ _) univ_nonempty (by simpa using hn)
  exact ⟨b, hb⟩

open Classical in
/-- Count seeds whose labels on `rows` are computed by some permitted tree. If at most
`m` seeds realize any given pattern on any `D` rows, each retained prefix path and suffix
tree accounts for at most `m` seeds. Both the path and the subtree may depend on the seed. -/
theorem card_computed_le_of_cut (read : X → ι → Bool) (f : Ω → X → Bool)
    (S : Finset Ω) (rows : Finset X) (pre post : List (Finset ι)) (D m : ℕ)
    (hrows : 2 ^ pre.length * D ≤ #rows)
    (hspread : ∀ A ⊆ rows, #A = D → ∀ g : X → Bool, #{s ∈ S | ∀ x ∈ A, f s x = g x} ≤ m) :
    #{s ∈ S | ∃ t : DecisionTree ι Bool, t.UsesLevels (pre ++ post) ∧
      ∀ x ∈ rows, f s x = t.eval (read x)} ≤
      (pre.map Finset.card).prod * post.foldr (fun L c => #L * c ^ 2) 2 * m := by
  induction pre generalizing rows with
  | nil =>
    obtain ⟨A, hA, hD⟩ := exists_subset_card_eq (show D ≤ #rows by simpa using hrows)
    obtain ⟨ts, hcard, hmem⟩ := suffix_cover post
    let seeds := fun t : DecisionTree ι Bool => {s ∈ S | ∀ x ∈ A, f s x = t.eval (read x)}
    rw [List.map_nil, List.prod_nil, one_mul, List.nil_append]
    refine le_trans (b := #(ts.biUnion seeds)) (card_le_card ?_)
      ((card_biUnion_le_card_mul ts seeds m (fun t _ => hspread A hA hD
        (fun x => t.eval (read x)))).trans (Nat.mul_le_mul_right _ hcard))
    intro s hs
    obtain ⟨hsS, t, ht, he⟩ := mem_filter.mp hs
    exact mem_biUnion.mpr ⟨t, hmem t ht, mem_filter.mpr ⟨hsS, fun x hx => he x (hA hx)⟩⟩
  | cons L ls ih =>
    rw [List.length_cons, pow_succ', Nat.mul_assoc] at hrows
    choose branch hbranch using exists_large_branch read rows hrows
    let part := fun i => {x ∈ rows | read x i = branch i}
    let seeds := fun i => {s ∈ S | ∃ t : DecisionTree ι Bool, t.UsesLevels (ls ++ post) ∧
      ∀ x ∈ part i, f s x = t.eval (read x)}
    rw [List.map_cons, List.prod_cons, Nat.mul_assoc (#L), Nat.mul_assoc (#L),
      List.cons_append]
    refine le_trans (b := #(L.biUnion seeds)) (card_le_card ?_)
      (card_biUnion_le_card_mul _ _ _ fun i _ =>
        ih (part i) (hbranch i) (fun A hA => hspread A (hA.trans (filter_subset _ _))))
    intro s hs
    obtain ⟨hsS, t, ht, he⟩ := mem_filter.mp hs
    cases ht with
    | @node i l r _ _ hi hl hr =>
      refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hsS, cond (branch i) r l, ?_, ?_⟩⟩
      · cases branch i
        · exact hl
        · exact hr
      · intro x hx
        obtain ⟨hx', hb⟩ := mem_filter.mp hx
        rw [he x hx', eval_node, hb]
        cases branch i <;> rfl

open Classical in
/-- If every pattern on any `D` rows occurs with frequency at most `2⁻ᴰ` and the cut
count is strictly below `2 ^ D`, some seed defeats every permitted tree. -/
theorem exists_not_computed_of_cut (read : X → ι → Bool) (f : Ω → X → Bool)
    (S : Finset Ω) (rows : Finset X) (pre post : List (Finset ι)) (D : ℕ)
    (hS : S.Nonempty) (hrows : 2 ^ pre.length * D ≤ #rows)
    (hspread : ∀ A ⊆ rows, #A = D → ∀ g : X → Bool,
      #{s ∈ S | ∀ x ∈ A, f s x = g x} * 2 ^ D ≤ #S)
    (hcost : (pre.map Finset.card).prod * post.foldr (fun L c => #L * c ^ 2) 2 < 2 ^ D) :
    ∃ s ∈ S, ∀ t : DecisionTree ι Bool, t.UsesLevels (pre ++ post) →
      ∃ x ∈ rows, f s x ≠ t.eval (read x) := by
  have h := card_computed_le_of_cut read f S rows pre post D (#S / 2 ^ D) hrows
    (fun A hA hD g => (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (hspread A hA hD g))
  have hlt := h.trans_lt (show _ < #S from by
    by_cases hz : #S / 2 ^ D = 0
    · rw [hz, Nat.mul_zero]
      exact card_pos.mpr hS
    · exact (Nat.mul_lt_mul_of_pos_right hcost (Nat.pos_of_ne_zero hz)).trans_le
        (Nat.mul_div_le _ _))
  obtain ⟨s, hs, hbad⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨s, hs, fun t ht => ?_⟩
  by_contra! he
  exact hbad (mem_filter.mpr ⟨hs, t, ht, he⟩)

-- The second query depends on the first answer. One level cannot describe this tree.
private example : ∃ t : DecisionTree (Fin 3) Bool,
    t.UsesLevels [{0}, {1, 2}] ∧ ¬t.UsesLevels [{0}] ∧
    ∀ x, t.eval x = cond (x 0) (x 2) (x 1) := by
  refine ⟨node 0 (node 1 (leaf false) (leaf true)) (node 2 (leaf false) (leaf true)),
    .node (by simp) (.node (by simp) (.leaf _) (.leaf _))
      (.node (by simp) (.leaf _) (.leaf _)), ?_, ?_⟩
  · intro ht
    cases ht with
    | node _ hl _ => cases hl
  · intro x
    simp

-- At equality the two leaves of one query suffice for all four labelings of two rows.
private example :
    let post : List (Finset Unit) := [{()}]
    post.foldr (fun L c => #L * c ^ 2) 2 = 2 ^ 2 ∧
      ∀ f : Bool → Bool, ∃ t : DecisionTree Unit Bool, t.UsesLevels post ∧
        ∀ b, f b = t.eval (fun _ => b) := by
  refine ⟨by simp, fun f => ⟨node () (leaf (f false)) (leaf (f true)),
    .node (by simp) (.leaf _) (.leaf _), fun b => ?_⟩⟩
  cases b <;> rfl

end Cslib.DecisionTree
