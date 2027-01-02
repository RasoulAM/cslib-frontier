/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Knuth's generalization of Dijkstra's algorithm

[Knuth][Knuth1977] uses fully parenthesized production terms. We give their finite tree semantics
directly. Each head has a finite family of productions. Child positions preserve order and
multiplicity. Costs can use any linear order with a greatest element, including extended
nonnegative reals. The order on nonterminals only breaks ties.

An unsettled label is infinity. Superiority forces a production with any such argument to
return infinity, so evaluating all productions implements the readiness test in §3.
-/

@[expose] public section

namespace Cslib.Algorithms.Knuth
open scoped ENNReal

variable {N W : Type} [LinearOrder W] [OrderTop W]

/-- A superior context-free grammar, indexed first by head and then by alternative. -/
structure Grammar (N W : Type) [LinearOrder W] where
  /-- Number of alternatives for each nonterminal. -/
  count : N → ℕ
  /-- Number of children, zero for a constant. -/
  arity : (x : N) → Fin (count x) → ℕ
  /-- Nonterminal required at each argument position. -/
  child : (x : N) → (r : Fin (count x)) → Fin (arity x r) → N
  /-- Cost of applying the production. -/
  cost : (x : N) → (r : Fin (count x)) → (Fin (arity x r) → W) → W
  /-- Increasing any argument cannot decrease the result. -/
  mono : ∀ x r, Monotone (cost x r)
  /-- Each argument is bounded by the result. -/
  superior : ∀ x r a i, a i ≤ cost x r a

namespace Grammar

variable (G : Grammar N W)

/-- A finite derivation rooted at a given nonterminal with the indicated value. -/
inductive Derives : N → W → Prop where
  /-- Assemble the child derivations in production order. -/
  | apply (x) (r : Fin (G.count x)) (a : Fin (G.arity x r) → W)
      (children : ∀ i, Derives (G.child x r i) (a i)) : Derives x (G.cost x r a)

/-- A minimum, with infinity also covering the empty language. -/
def Optimal (x : N) (v : W) : Prop :=
  (v ≠ ⊤ → G.Derives x v) ∧ ∀ w, G.Derives x w → v ≤ w

/-- Right-hand side of the simultaneous equations in §5. -/
def relax (d : N → W) (x : N) : W :=
  Finset.univ.inf fun r => G.cost x r (d ∘ G.child x r)

private theorem realizes {d : N → W} (hd : ∀ x, d x ≠ ⊤ → G.Derives x (d x))
    (x : N) (h : G.relax d x ≠ ⊤) : G.Derives x (G.relax d x) := by
  have hn : (Finset.univ : Finset (Fin (G.count x))).Nonempty := by
    by_contra he
    exact h (by simp [relax, Finset.not_nonempty_iff_eq_empty.mp he])
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf _ hn
    (fun r => G.cost x r (d ∘ G.child x r))
  unfold relax at *
  rw [hr] at h ⊢
  refine .apply _ _ _ fun i => hd _ fun hi => h (top_unique ?_)
  exact hi ▸ G.superior x r (d ∘ G.child x r) i

/-- Any term cheaper than the cheapest tentative value already has a settled root. -/
private theorem cheap {s : Finset N} {d : N → W} {b : W}
    (done : ∀ x ∉ s, G.Optimal x (d x)) (bound : ∀ x ∈ s, b ≤ G.relax d x)
    {x w} (t : G.Derives x w) (hw : w < b) : x ∉ s := by
  induction t with
  | apply x r a children ih =>
    intro hx
    apply hw.not_ge
    refine (bound x hx).trans ((Finset.inf_le (f := fun j =>
      G.cost x j (d ∘ G.child x j)) (Finset.mem_univ r)).trans (G.mono x r ?_))
    exact fun i => (done _ (ih i ((G.superior x r a i).trans_lt hw))).2 _ (children i)

/-- Section 2(B), last interpretation. Max on the two-element chain is disjunction,
with false representing zero and true representing infinity. -/
def emptiness (G : Grammar N W) : Grammar N Bool where
  count := G.count
  arity := G.arity
  child := G.child
  cost _ _ := Finset.univ.sup
  mono _ _ _ _ h := Finset.sup_mono_fun fun i _ => h i
  superior _ _ _ i := Finset.le_sup (Finset.mem_univ i)

omit [OrderTop W] in
private theorem zero_of_derives {x : N} {v : W} (t : G.Derives x v) :
    G.emptiness.Derives x false := by
  induction t with
  | apply x r a _ ih =>
    have h := Derives.apply (G := G.emptiness) x r (fun _ => false) ih
    have he : G.emptiness.cost x r (fun _ => false) = false :=
      bot_unique (Finset.sup_le (s := Finset.univ) (f := fun _ : Fin (G.arity x r) => false)
        fun _ _ => le_rfl)
    rwa [he] at h

omit [OrderTop W] in
private theorem forget_value {x : N} {b : Bool} (t : G.emptiness.Derives x b) :
    ∃ v, G.Derives x v := by
  induction t with
  | apply x r a _ ih =>
    obtain ⟨v, hv⟩ := Classical.axiomOfChoice ih
    exact ⟨_, Derives.apply (G := G) x r v hv⟩

variable [LinearOrder N]

/-- Choose the least nonterminal among minimizers. -/
def pick (s : Finset N) (d : N → W) (h : s.Nonempty) :
    {x // x ∈ s ∧ ∀ y ∈ s, G.relax d x ≤ G.relax d y} :=
  let t := s.filter fun x => G.relax d x = s.inf (G.relax d)
  have ht : t.Nonempty := by
    obtain ⟨x, hx, he⟩ := s.exists_mem_eq_inf h (G.relax d)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, he.symm⟩⟩
  let x := t.min' ht
  have hx := Finset.mem_filter.mp (t.min'_mem ht)
  ⟨x, hx.1, fun _ hy => hx.2.le.trans (Finset.inf_le hy)⟩

/-- Steps 2–5 of §3, with remaining set s and current labels d. -/
def run (s : Finset N) (d : N → W) : N → W :=
  if h : s.Nonempty then
    let x := G.pick s d h
    run (s.erase x.val) (Function.update d x.val (G.relax d x.val))
  else d
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (G.pick s d h).property.1

private theorem run_correct (s : Finset N) (d : N → W)
    (done : ∀ x ∉ s, G.Optimal x (d x)) (todo : ∀ x ∈ s, d x = ⊤) :
    ∀ x, G.Optimal x (G.run s d x) := by
  rw [run]
  split
  · rename_i h
    let y := (G.pick s d h).val
    have hy : y ∈ s := (G.pick s d h).property.1
    have hb := (G.pick s d h).property.2
    apply run_correct
    · intro x hx
      by_cases e : x = y
      · subst x
        rw [Function.update_self]
        refine ⟨G.realizes (fun z hz => ?_) y, fun w t => le_of_not_gt fun hw =>
          G.cheap done hb t hw hy⟩
        exact (done z (fun hzs => hz (todo z hzs))).1 hz
      · rw [Function.update_of_ne e]
        exact done x (fun a => hx (Finset.mem_erase.mpr ⟨e, a⟩))
    · intro x hx
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
      rw [Function.update_of_ne hne, todo x hm]
  · rename_i h
    exact fun x => done x (fun hx => h ⟨x, hx⟩)
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hy

variable [Fintype N]

/-- Initialize the algorithm with no settled nonterminals. -/
def solve : N → W := G.run Finset.univ (fun _ => ⊤)

/-- Knuth §4. Every finite output is attained and no derivation is cheaper. -/
theorem solve_correct (x : N) : G.Optimal x (G.solve x) :=
  G.run_correct Finset.univ (fun _ => ⊤) (by simp) (by simp) x

omit [OrderTop W] in
/-- The max-only algorithm detects productivity even when the original grammar has
derivations whose costs are all infinite. -/
theorem solve_emptiness (x : N) :
    G.emptiness.solve x = false ↔ ∃ v, G.Derives x v := by
  constructor
  · intro h
    exact G.forget_value ((G.emptiness.solve_correct x).1 (by rw [h]; decide))
  · rintro ⟨v, t⟩
    exact bot_unique ((G.emptiness.solve_correct x).2 _ (G.zero_of_derives t))

/-- The computed minima solve the simultaneous equations, even with zero-cost cycles. -/
theorem relax_solve : G.relax G.solve = G.solve := by
  funext x
  apply le_antisymm
  · by_cases h : G.solve x = ⊤
    · exact le_top.trans_eq h.symm
    suffices ∀ w, G.Derives x w → G.relax G.solve x ≤ w from
      this _ ((G.solve_correct x).1 h)
    rintro w t
    cases t with
    | apply _ r a children =>
      exact (Finset.inf_le (f := fun j => G.cost x j (G.solve ∘ G.child x j))
        (Finset.mem_univ r)).trans (G.mono x r fun i =>
          (G.solve_correct _).2 _ (children i))
  · by_cases h : G.relax G.solve x = ⊤
    · exact le_top.trans_eq h.symm
    exact (G.solve_correct x).2 _ (G.realizes (fun z => (G.solve_correct z).1) x h)

/-- Even without strictness the algorithm gives the greatest solution. -/
theorem le_solve {d : N → W} (hd : G.relax d = d) : d ≤ G.solve := by
  have lower : ∀ x w, G.Derives x w → d x ≤ w := by
    intro x w t
    induction t with
    | apply x r a _ ih =>
      exact (congrFun hd.symm x).le.trans ((Finset.inf_le (f := fun j =>
        G.cost x j (d ∘ G.child x j)) (Finset.mem_univ r)).trans (G.mono x r ih))
  intro x
  by_cases h : G.solve x = ⊤
  · exact le_top.trans_eq h.symm
  exact lower x _ ((G.solve_correct x).1 h)

/-- Knuth §5. Strict growth is needed only at finite results, since infinity cannot
strictly exceed itself. -/
theorem unique_solution
    (strict : ∀ x r a, G.cost x r a ≠ ⊤ → ∀ i, a i < G.cost x r a)
    {d : N → W} (hd : G.relax d = d) : d = G.solve := by
  apply le_antisymm (G.le_solve hd)
  intro z
  by_contra! hz
  let s := Finset.univ.filter fun x => d x < G.solve x
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image d
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have lt := (Finset.mem_filter.mp hx).2
  have fin := lt.trans_le le_top
  obtain ⟨r, _, hr⟩ := (Finset.inf_le_iff fin).mp
    (show G.relax d x ≤ d x from (congrFun hd x).le)
  apply lt.not_ge
  refine (congrFun G.relax_solve.symm x).le.trans ((Finset.inf_le (f := fun j =>
    G.cost x j (G.solve ∘ G.child x j)) (Finset.mem_univ r)).trans
      ((G.mono x r ?_).trans hr))
  intro i
  apply le_of_not_gt
  intro hi
  exact ((strict x r _ (hr.trans_lt fin).ne i).trans_le hr).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))

omit [Fintype N] in
/-- As observed at the end of §4, settling a minimum cannot create a smaller candidate. -/
theorem nondecreasing (s : Finset N) (d : N → W) (h : s.Nonempty) (z : N) (hz : z ∈ s) :
    let x := (G.pick s d h).val
    G.relax d x ≤ G.relax (Function.update d x (G.relax d x)) z := by
  let x := (G.pick s d h).val
  let e := Function.update d x (G.relax d x)
  refine Finset.le_inf fun r hr => ?_
  by_cases hc : ∃ i, G.child z r i = x
  · obtain ⟨i, hi⟩ := hc
    exact (show G.relax d x = (e ∘ G.child z r) i by simp [hi, e]).le.trans
      (G.superior z r _ i)
  · have he : e ∘ G.child z r = d ∘ G.child z r := by
      funext i
      exact Function.update_of_ne (fun hi => hc ⟨i, hi⟩) _ _
    exact ((G.pick s d h).property.2 z hz).trans
      ((Finset.inf_le (f := fun j => G.cost z j (d ∘ G.child z j)) hr).trans_eq
        (congrArg (G.cost z r) he.symm))

/-- Section 2(B). A leaf has height one. An internal node adds one to the maximum
child height. -/
def height (G : Grammar N W) : Grammar N (WithTop ℕ) where
  count := G.count
  arity := G.arity
  child := G.child
  cost _ _ a := Finset.univ.sup a + 1
  mono _ _ _ _ h := add_le_add_left (Finset.sup_mono_fun fun i _ => h i) _
  superior _ _ a i := (Finset.le_sup (f := a) (Finset.mem_univ i)).trans le_self_add

omit [OrderTop W] in
/-- The minimum parse heights are uniquely determined even for cyclic grammars. -/
theorem height_unique {d : N → WithTop ℕ} (hd : G.height.relax d = d) :
    d = G.height.solve := by
  refine G.height.unique_solution ?_ hd
  intro x r a h i
  change Finset.univ.sup a + 1 ≠ ⊤ at h
  refine (Finset.le_sup (f := a) (Finset.mem_univ i)).trans_lt ?_
  change Finset.univ.sup a < Finset.univ.sup a + 1
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp
    (WithTop.add_lt_top.mp (lt_top_iff_ne_top.mpr h)).1.ne
  rw [← hn]
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)

/-- Sections 2(A–D). Charge the local weight once and each child occurrence separately.
For shortest yield length the local weight counts terminals in the production. -/
noncomputable def additive (G : Grammar N W) (weight : (x : N) → Fin (G.count x) → ℝ≥0∞) :
    Grammar N ℝ≥0∞ where
  count := G.count
  arity := G.arity
  child := G.child
  cost x r a := weight x r + ∑ i, a i
  mono _ _ _ _ h := add_le_add_right (Finset.sum_le_sum fun i _ => h i) _
  superior _ _ a i :=
    (Finset.single_le_sum (f := a) (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self

omit [OrderTop W] in
/-- The optimal total cost is at most the cost of any decomposition into optimal subtrees. -/
theorem additive_le (weight : (x : N) → Fin (G.count x) → ℝ≥0∞)
    (x : N) (r : Fin (G.count x)) :
    (G.additive weight).solve x ≤ weight x r + ∑ i, (G.additive weight).solve (G.child x r i) :=
  let A := G.additive weight
  (congrFun A.relax_solve.symm x).le.trans
    (Finset.inf_le (f := fun j => A.cost x j (A.solve ∘ A.child x j)) (Finset.mem_univ r))

end Grammar

/-- The two mutually recursive symbols of §5. True represents A. -/
private def cycle : Grammar Bool ℝ≥0∞ where
  count b := if b then 2 else 1
  arity b r := if b && r.val == 0 then 0 else 1
  child b _ _ := !b
  cost b r a := if h : b && r.val == 0 then 5 else a ⟨0, by simp [h]⟩
  mono b r := by
    intro a c hac
    split
    · exact le_rfl
    · exact hac _
  superior b r a i := by
    split
    · rename_i h
      simp only [h, ↓reduceIte] at i
      exact Fin.elim0 i
    · rename_i h
      have hi : i = ⟨0, by simp [h]⟩ := by
        apply Fin.ext
        have := i.isLt
        simp [h] at this
        omega
      exact (congrArg a hi).le

private example (v : ℝ≥0∞) (hv : v ≤ 5) :
    cycle.relax (fun _ => v) = fun _ => v := by
  funext x
  apply le_antisymm
  · cases x
    · exact Finset.inf_le (f := fun r => cycle.cost false r
        ((fun _ => v) ∘ cycle.child false r)) (Finset.mem_univ ⟨0, by decide⟩)
    · exact Finset.inf_le (f := fun r => cycle.cost true r
        ((fun _ => v) ∘ cycle.child true r)) (Finset.mem_univ ⟨1, by decide⟩)
  · refine Finset.le_inf fun r _ => ?_
    simp only [cycle, Function.comp_apply]
    split
    · exact hv
    · exact le_rfl

/-- One nullary production and one unproductive symbol. -/
private def boundary : Grammar Bool ℝ≥0∞ where
  count b := if b then 1 else 0
  arity _ _ := 0
  child _ _ := Fin.elim0
  cost _ _ _ := 5
  mono _ _ _ _ _ := le_rfl
  superior _ _ _ i := Fin.elim0 i

private example : boundary.solve = fun b => if b then 5 else ⊤ := by
  symm
  apply boundary.unique_solution (fun _ _ _ _ i => Fin.elim0 i)
  funext b
  cases b
  · simp [Grammar.relax, boundary]
  · apply le_antisymm
    · exact Finset.inf_le (f := fun r => boundary.cost true r
        ((fun b => if b then 5 else ⊤) ∘ boundary.child true r)) (Finset.mem_univ ⟨0, by decide⟩)
    · exact Finset.le_inf fun _ _ => le_rfl

end Cslib.Algorithms.Knuth
