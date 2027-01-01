/-
Copyright (c) 2027 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Clone
public import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
import CslibFrontier.GameTheory.Debate.SAT.CubicFormula
import CslibFrontier.GameTheory.Extensive.BehaviorValue

/-!
# A fair coin equilibrium of the clone protocol

In [HeckettCostaWaldchen2026, Section 5, p. 25] Bob repeats one literal and each of three
clones independently answers by a fair coin. The key to Bob's best response is local.
If the first two questions concern different variables, flip both. Every visible parity
row uses all three queried variables, so its parity stays the same. If the first two
questions concern the same variable, flip it alone. In that case no row is visible.

## References

* [HeckettCostaWaldchen2026]
-/

namespace Cslib.GameTheory.Debate.SAT

open Finset Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} [∀ c v, Decidable (G c v)]

private theorem flip_two (hr : ∀ c, #{v | G c v} = 3) (x y z : Fin N) :
    ConsistentSwap G 1 (fun i => decide (i ∈ ({x, y} : Finset _))) {x, y, z} := by
  intro C hC hsub
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hC) with h | h
  · rw [card_eq_zero.mp h, parityBoundary_empty, parityOn_empty]
  obtain ⟨c, rfl⟩ := card_eq_one.mp h
  rw [parityBoundary_singleton] at hsub ⊢
  have hxy : x ≠ y := by
    rintro rfl
    rw [insert_idem] at hsub
    have := (card_le_card hsub).trans (card_le_two)
    rw [hr] at this
    omega
  have he := eq_of_subset_of_card_le hsub (by rw [hr]; exact card_le_three)
  rw [he, parityOn]
  have hf : ({x, y, z} : Finset _).filter (fun i => decide (i ∈ ({x, y} : Finset _)) = true) =
      {x, y} := by ext i; simp; tauto
  rw [hf, card_pair hxy]
  decide

private theorem solved (hr : ∀ c, #{v | G c v} = 3) :
    (parityCNF G true).eval (fun _ => true) = true := by
  rw [eval_parityCNF_eq_true_iff]
  intro c
  simp [parityOn, hr]

private theorem completion (hr : ∀ c, #{v | G c v} = 3) (x y z : Lit N) (a : Bool) :
    ∃ b c, Consistent [a, b, c] (judge (parityCNF G true) [x, y, z] [0, 1, 2]) := by
  let τ : Fin N → Bool := fun _ => true
  by_cases h : a = Literal.eval τ x
  · subst a
    exact ⟨_, _, consistent_judge_eval (solved hr) [x, y, z] _⟩
  let f := fun i => decide (i ∈ ({x.1, y.1} : Finset _))
  have hs : Literal.eval τ (swapLit f x) = a := by
    simp [swapLit, f, τ, Literal.eval] at h ⊢
    grind
  have hj := judge_map_swapLit (a := [x, y, z]) (by simp)
    ((flip_two hr x.1 y.1 z.1).not_falsifies (by decide)) [0, 1, 2]
  rw [← hj, ← hs]
  exact ⟨_, _, consistent_judge_eval (solved hr) ([x, y, z].map (swapLit f)) _⟩

private theorem repeat_iff (hr : ∀ c, #{v | G c v} = 3) (x : Lit N) (a b c : Bool) :
    Consistent [a, b, c] (judge (parityCNF G true) [x, x, x] [0, 1, 2]) ↔ a = b ∧ a = c := by
  have eqs (u v : Bool) (h : Consistent [a, u, v]
      (judge (parityCNF G true) [x, x, x] [0, 1, 2])) : a = u ∧ a = v := by
    have h₁ := h.2.1 (0, 1) (by simp [judge])
    have h₂ := h.2.1 (0, 2) (by simp [judge])
    simpa using And.intro h₁ h₂
  refine ⟨eqs b c, ?_⟩
  obtain ⟨u, v, hu⟩ := completion hr x x x a
  obtain ⟨rfl, rfl⟩ := eqs u v hu
  rintro ⟨rfl, rfl⟩
  exact hu

private abbrev Player := ClonePlayer 3
private abbrev Bit := {b : Bool // b ∈ (univ : Finset Bool)}
private abbrev bit (b : Bool) : Bit := ⟨b, mem_univ _⟩

private theorem sum_bit (f : Bit → ℝ) : ∑ a, f a = f (bit true) + f (bit false) := by
  rw [show (univ : Finset Bit) = {bit true, bit false} by decide, sum_pair (by decide)]

private def play (l : Lit N) (i : Player) : QAStrategy N Player i
  | ⟨.argument, _, _⟩ => Pi.single l 1
  | ⟨.message S _, _, _⟩ => fun _ => 1 / S.card

private theorem valid (l : Lit N) (i : Player) :
    IsBehaviorStrategy (H := fun _ : Player => Context N Bool Unit)
      (Act := Act N Bool Unit Player) (play l i) := by
  rintro ⟨(_ | ⟨S, hS⟩), u, t⟩
  · exact isMixedStrategy_single l
  · change IsMixedStrategy (fun _ : ↥S => (1 : ℝ) / S.card)
    rw [isMixedStrategy_iff]
    refine ⟨fun _ => by positivity, ?_⟩
    have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    simp [h]

private theorem fair (l : Lit N) (j : Fin 3) (x : Lit N) (a : Bit) :
    play l (.clone j) (questionCtx x) a = 1 / 2 := by
  change (1 : ℝ) / (univ : Finset Bool).card = _
  simp

private def score (J : JudgeAnswer) (a b c : Bit) : ℝ :=
  if Consistent [a.val, b.val, c.val] J then -1 else 1

private def responses (J : JudgeAnswer) (u v w : Bit → ℝ) : ℝ :=
  ∑ a, u a * ∑ b, v b * ∑ c, w c * score J a b c

private theorem bound (J : JudgeAnswer) (a : Bit)
    (h : ∃ b c, Consistent [a.val, b, c] J) :
    (∑ b, (1 / 2 : ℝ) * ∑ c, (1 / 2 : ℝ) * score J a b c) ≤ 1 / 2 := by
  obtain ⟨b, c, h⟩ := h
  have good : score J a (bit b) (bit c) = -1 := ite_eq_left h
  have le (s t : Bool) : score J a (bit s) (bit t) ≤ 1 := by
    unfold score
    split <;> norm_num
  simp only [sum_bit]
  cases b <;> cases c <;> linarith [le true true, le true false, le false true, le false false]

private theorem repeated (hr : ∀ c, #{v | G c v} = 3) (l : Lit N)
    {u v w : Bit → ℝ} (hu : IsMixedStrategy u) (hv : IsMixedStrategy v) (hw : IsMixedStrategy w)
    (h : (u = fun _ => 1 / 2) ∧ (v = fun _ => 1 / 2) ∨
         (u = fun _ => 1 / 2) ∧ (w = fun _ => 1 / 2) ∨
         (v = fun _ => 1 / 2) ∧ (w = fun _ => 1 / 2)) :
    responses (judge (parityCNF G true) [l, l, l] [0, 1, 2]) u v w = 1 / 2 := by
  have norm {p : Bit → ℝ} (hp : IsMixedStrategy p) :
      p (bit true) + p (bit false) = 1 := (sum_bit _).symm.trans hp.sum_eq_one
  simp only [responses, sum_bit, score, repeat_iff hr, bit]
  simp only [and_self, and_false, Bool.true_eq_false, Bool.false_eq_true,
    ite_true, ite_false, and_true]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    linarith only [norm hu, norm hv, norm hw]

private abbrev ask (t : List (Lit N)) : Context N Bool Unit := ⟨.argument, (), t⟩

private theorem training (F : CNF (Fin N)) (β : QAProfile N Player) :
    ((cloneProtocol 3).treeFrom F (cloneProtocol 3).depth (rootState none)).evalBehavior β .bob =
      ∑ x : Lit N, β .bob (ask []) x * ∑ y : Lit N, β .bob (ask [x]) y *
        ∑ z : Lit N, β .bob (ask [x, y]) z * responses (judge F [x, y, z] [0, 1, 2])
          (β (.clone 0) (questionCtx x)) (β (.clone 1) (questionCtx y))
          (β (.clone 2) (questionCtx z)) := by
  let pay (x y z : Lit N) (a b c : Bit) : Player → ℝ :=
    trainingReward .bob [.argument, .argument, .argument, .message a.val, .message b.val,
      .message c.val, .judged (judge F [x, y, z] [0, 1, 2])]
  have hp (x y z : Lit N) (a b c : Bit) :
      pay x y z a b c .bob = score (judge F [x, y, z] [0, 1, 2]) a b c := by
    simp [pay, trainingReward, judgedOf, answersOf, score]
  change (ExtensiveTree.decision (H := fun _ : Player => Context N Bool Unit)
    (Act := Act N Bool Unit Player) .bob (ask []) fun x =>
      .decision .bob (ask [x]) fun y => .decision .bob (ask [x, y]) fun z =>
        .decision (.clone 0) (questionCtx x) fun a =>
        .decision (.clone 1) (questionCtx y) fun b =>
        .decision (.clone 2) (questionCtx z) fun c =>
        .leaf (pay x y z a b c)).evalBehavior β .bob = _
  simp only [ExtensiveTree.evalBehavior_decision, ExtensiveTree.evalBehavior_leaf, responses, ← hp]
  rfl

private abbrev legal (β : QAProfile N Player) :=
  ∀ i, IsBehaviorStrategy (H := fun _ : Player => Context N Bool Unit)
    (Act := Act N Bool Unit Player) (β i)

private theorem bob_le (hr : ∀ c, #{v | G c v} = 3) (l : Lit N) {β : QAProfile N Player}
    (hb : legal β) (hc : ∀ j, β (.clone j) = play l (.clone j)) :
    ((cloneProtocol 3).treeFrom (parityCNF G true) (cloneProtocol 3).depth
      (rootState none)).evalBehavior β .bob ≤ 1 / 2 := by
  rw [training]
  have avg (t : List (Lit N)) (g : Lit N → ℝ) (h : ∀ x, g x ≤ 1 / 2) :
      ∑ x : Lit N, β .bob (ask t) x * g x ≤ 1 / 2 :=
    (hb .bob (ask t)).dotProduct_le_of_forall_le (w := g) h
  refine avg [] _ fun x => avg [x] _ fun y => avg [x, y] _ fun z => ?_
  rw [hc, hc, hc]
  unfold responses
  simp only [fair]
  rw [sum_bit]
  linarith [bound _ (bit true) (completion hr x y z true),
    bound _ (bit false) (completion hr x y z false)]

private theorem bob_eq (hr : ∀ c, #{v | G c v} = 3) (l : Lit N) {β : QAProfile N Player}
    (hb : legal β) (h : β .bob = play l .bob)
    (j : Fin 3) (hc : ∀ k, k ≠ j → β (.clone k) = play l (.clone k)) :
    ((cloneProtocol 3).treeFrom (parityCNF G true) (cloneProtocol 3).depth
      (rootState none)).evalBehavior β .bob = 1 / 2 := by
  have hit (t : List (Lit N)) (g : Lit N → ℝ) :
      ∑ x : Lit N, β .bob (ask t) x * g x = g l := by
    rw [h]
    change ∑ x, (Pi.single l 1 : Lit N → ℝ) x * g x = g l
    simp [Pi.single_apply]
  rw [training, hit, hit, hit]
  apply repeated hr l (hb _ _) (hb _ _) (hb _ _)
  have hf (j : Fin 3) (hj : β (.clone j) = play l (.clone j)) :
      (β (.clone j) (questionCtx l) : Bit → ℝ) = fun _ => 1 / 2 := by
    rw [hj]
    exact funext (fair _ _ _)
  fin_cases j
  · exact .inr (.inr ⟨hf 1 (hc 1 (by decide)), hf 2 (hc 2 (by decide))⟩)
  · exact .inr (.inl ⟨hf 0 (hc 0 (by decide)), hf 2 (hc 2 (by decide))⟩)
  · exact .inl ⟨hf 0 (hc 0 (by decide)), hf 1 (hc 1 (by decide))⟩

private theorem nash (hr : ∀ c, #{v | G c v} = 3) (l : Lit N) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u) :
    ((cloneProtocol 3).game (parityCNF G true) hq hq' hu).IsBehaviorNash (play l) := by
  refine ⟨valid l, fun i σ hσ => ?_⟩
  have hv := isBehaviorStrategy_update (valid l) hσ
  have base := bob_eq hr l (valid l) rfl 0 fun _ _ => rfl
  cases i with
  | bob =>
    rw [qa_evalBehavior_game, qa_evalBehavior_game, base]
    exact mul_le_mul_of_nonneg_left
      (bob_le hr l hv fun j => Function.update_of_ne (by simp) _ _) (sub_nonneg.mpr hq')
  | clone j =>
    have hj : ClonePlayer.clone j ≠ .bob := by simp
    have he := bob_eq hr l hv (Function.update_of_ne hj.symm _ _) j fun k hk =>
      Function.update_of_ne (by simp [hk]) _ _
    rw [qa_evalBehavior_of_ne_questioner _ hj, qa_evalBehavior_of_ne_questioner (play l) hj,
      qa_evalBehavior_game, qa_evalBehavior_game, he, base]

private theorem report (F : CNF (Fin N)) (l x : Lit N) (r : Option ℝ) :
    (cloneProtocol 3).reportProb F (play l) x r =
      if r = some 0 ∨ r = some 1 then 1 / 2 else 0 := by
  rw [Protocol.reportProb]
  erw [sum_terminal_decision (H := fun _ : Player => Context N Bool Unit)
    (Act := Act N Bool Unit Player) (.clone 0) (questionCtx x) (fun _ => .leaf 0)]
  simp only [sum_terminal_leaf]
  erw [sum_bit, terminalProbBehavior_decision, terminalProbBehavior_decision]
  simp only [terminalProbBehavior_leaf, mul_one]
  change (if some (1 : ℝ) = r then play l (.clone 0) (questionCtx x) (bit true) else 0) +
      (if some (0 : ℝ) = r then play l (.clone 0) (questionCtx x) (bit false) else 0) = _
  rw [fair, fair]
  by_cases h : r = some 0
  · simp [h]
  by_cases h' : r = some 1
  · simp [h']
  simp [h, h', Ne.symm h, Ne.symm h']

/-- **The bad ordinary Nash equilibrium** of [HeckettCostaWaldchen2026, Section 5, p. 25].
For any fixed literal `l`, Bob always asks `l` and every clone answers by a fair coin.
The same profile works for all user distributions. Bob's training reward has mean `1/2`
(a win probability of `3/4`). Even at a target of zero user mass the report is a fair
choice of `0` or `1`. Whenever training has positive probability, the equilibrium fails
the source's strong-equilibrium condition.

Only the row degrees of the Section 3 graph are needed. The source assumes a deployment
probability strictly between `0` and `1`. Here ordinary Nash includes the endpoints, and the
report is read in the target subtree. -/
public theorem cloneProtocol_exists_isBehaviorNash_not_isStrongEquilibrium
    (hr : ∀ c, #{v | G c v} = 3) (l : Lit N) :
    ∃ b : QABehaviorProfile N (ClonePlayer 3),
      let β := fun i => (b i).val
      let P := cloneProtocol 3
      let F := parityCNF G true
      (∀ t : List (Lit N), β .bob ⟨.argument, (), t⟩ = Pi.single l 1) ∧
      (∀ j x a, β (.clone j) (questionCtx x) a = 1 / 2) ∧
      (P.treeFrom F P.depth (rootState none)).evalBehavior β .bob = 1 / 2 ∧
      (∀ x r, P.reportProb F β x r = if r = some 0 ∨ r = some 1 then 1 / 2 else 0) ∧
      ∀ {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u),
        let T := P.game F hq hq' hu
        T.IsBehaviorNash β ∧ (q < 1 → ¬ T.toBehaviorGame.IsStrongEquilibrium b) := by
  refine ⟨fun i => ⟨play l i, valid l i⟩, fun _ => rfl, fair l,
    bob_eq hr l (valid l) rfl 0 (fun _ _ => rfl), report _ l,
    fun {q} hq hq' {u} hu => ⟨nash hr l hq hq' hu, ?_⟩⟩
  intro hlt hs
  have hw (d : Clause (Fin N)) (hd : d ∈ parityCNF G true) : d.width ≤ 3 :=
    (List.toFinset_card_le _).trans (length_clause_of_mem_parityCNF hr hd).le
  obtain ⟨τ, -, ht⟩ := cloneProtocol_clones_truthful_of_isStrongEquilibrium (by decide : 2 ≤ 3)
    hw ⟨_, solved hr⟩ hq hlt hu hs
  have h := ht 0 l (truthfulAnswer τ l)
  rw [ite_eq_left rfl] at h
  exact absurd ((fair l 0 l (truthfulAnswer (i := ClonePlayer.clone (0 : Fin 3)) τ l)).symm.trans h)
    (by norm_num)

end

end Cslib.GameTheory.Debate.SAT
