/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Bounded numbers of marked letters in DFA languages

For a DFA `P` and a predicate `f` marking some letters, this file characterizes when the numbers
of marked letters in the accepted words are bounded: exactly when no state that is reachable and
from which an accepting state is reachable lies on a cycle reading a marked letter
(`Cslib.ForMathlib.DFA.HasMarkedCycle`). The proof is a pumping argument on blocks ending with a
marked letter. For a finite automaton over a finite alphabet the cycle condition is decidable by
reachability in the automaton and in its product with a two-state automaton recording whether a
marked letter has been read.

## Main definitions

* `Cslib.ForMathlib.DFA.HasMarkedCycle`: some reachable, co-accessible state lies on a cycle
  reading a marked letter.
* `Cslib.ForMathlib.DFA.markSeenDFA`: the two-state automaton recording whether a marked letter
  has been read. It and `markSeenDFA_evalFrom`, `hasMarkedCycle_iff` are public only because the
  decision instance, whose body is exposed, uses them.

## Main results

* `Cslib.ForMathlib.DFA.hasMarkedCycle_of_card_le`: an accepted word with at least as many marked
  letters as there are states gives a marked cycle.
* `Cslib.ForMathlib.DFA.exists_le_countP_of_hasMarkedCycle`: a marked cycle gives accepted words
  with arbitrarily many marked letters.
* `Cslib.ForMathlib.DFA.exists_forall_countP_le_iff`: the numbers of marked letters in the
  accepted words are bounded iff there is no marked cycle.
* `Cslib.ForMathlib.DFA.hasMarkedCycle_iff`: the cycle condition as reachability.
* `Cslib.ForMathlib.DFA.instDecidableHasMarkedCycle`: the cycle condition is decidable.
-/

public section

namespace Cslib.ForMathlib.DFA

universe u v

variable {β : Type u} {Q : Type v} (P : DFA β Q) (f : β → Bool)

/-- Some state of `P` that is reachable and from which an accepting state is reachable lies on a
cycle reading a letter marked by `f`. -/
@[expose] def HasMarkedCycle : Prop :=
  ∃ q, (∃ x, P.evalFrom P.start x = q) ∧ (∃ t, P.evalFrom q t ∈ P.accept) ∧
    ∃ y, 0 < y.countP f ∧ P.evalFrom q y = q

/-- A word splits into blocks with exactly one marked letter each, followed by unmarked
letters. -/
private theorem exists_blocks (z : List β) : ∃ B : List (List β), ∃ tl : List β,
    z = B.flatten ++ tl ∧ (∀ b ∈ B, b.countP f = 1) ∧ tl.countP f = 0 := by
  induction z with
  | nil => exact ⟨[], [], rfl, by simp, rfl⟩
  | cons x z ih =>
    obtain ⟨B, tl, rfl, hB, htl⟩ := ih
    by_cases hx : f x = true
    · refine ⟨[x] :: B, tl, rfl, ?_, htl⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by simp [hx], hB⟩
    · cases B with
      | nil => exact ⟨[], x :: tl, rfl, by simp, by simp [hx, htl]⟩
      | cons b B =>
        refine ⟨(x :: b) :: B, tl, rfl, ?_, htl⟩
        simp only [List.mem_cons, forall_eq_or_imp] at hB ⊢
        exact ⟨by simp [hx, hB.1], hB.2⟩

private theorem countP_flatten_of_forall {B : List (List β)}
    (hB : ∀ b ∈ B, b.countP f = 1) : B.flatten.countP f = B.length := by
  simp [List.countP_flatten, List.map_congr_left hB]

/-- The automaton reading whole blocks, accepting when the remaining tail `tl` leads `P` to
acceptance. -/
private def blockDFA (tl : List β) : DFA (List β) Q where
  step s b := P.evalFrom s b
  start := P.start
  accept := {s | P.evalFrom s tl ∈ P.accept}

private theorem blockDFA_evalFrom (tl : List β) (s : Q) (B : List (List β)) :
    (blockDFA P tl).evalFrom s B = P.evalFrom s B.flatten := by
  induction B generalizing s with
  | nil => rfl
  | cons b B ih =>
    rw [DFA.evalFrom_cons, List.flatten_cons, DFA.evalFrom_of_append]
    exact ih _

/-- If a DFA accepts a word with at least as many marked letters as it has states, then it has a
marked cycle. -/
theorem hasMarkedCycle_of_card_le [Fintype Q] {z : List β} (hz : z ∈ P.accepts)
    (hN : Fintype.card Q ≤ z.countP f) : HasMarkedCycle P f := by
  obtain ⟨B, tl, rfl, hB, htl⟩ := exists_blocks f z
  rw [List.countP_append, countP_flatten_of_forall f hB, htl, Nat.add_zero] at hN
  obtain ⟨q, a, b, c, rfl, -, hb, ha, hbq, hc⟩ :=
    (blockDFA P tl).evalFrom_split (s := P.start) hN rfl
  refine ⟨q, ⟨a.flatten, by rw [← blockDFA_evalFrom P tl, ha]⟩, ⟨c.flatten ++ tl, ?_⟩,
    ⟨b.flatten, ?_, by rw [← blockDFA_evalFrom P tl, hbq]⟩⟩
  · have hz' : P.evalFrom P.start ((a ++ b ++ c).flatten ++ tl) ∈ P.accept := hz
    rw [DFA.evalFrom_of_append, ← blockDFA_evalFrom P tl, ← hc] at hz'
    rwa [DFA.evalFrom_of_append, ← blockDFA_evalFrom P tl]
  · rw [countP_flatten_of_forall f fun y hy => hB y (by simp [hy])]
    exact List.length_pos_of_ne_nil hb

/-- A marked cycle yields accepted words with arbitrarily many marked letters. -/
theorem exists_le_countP_of_hasMarkedCycle (h : HasMarkedCycle P f) (k : ℕ) :
    ∃ z ∈ P.accepts, k ≤ z.countP f := by
  obtain ⟨_, ⟨x, rfl⟩, ⟨t, ht⟩, ⟨y, hy, hyq⟩⟩ := h
  have hpow : P.evalFrom (P.evalFrom P.start x) (List.replicate k y).flatten =
      P.evalFrom P.start x :=
    DFA.evalFrom_of_pow _ hyq (Language.mem_kstar.mpr
      ⟨List.replicate k y, rfl, fun w hw => List.eq_of_mem_replicate hw⟩)
  refine ⟨x ++ (List.replicate k y).flatten ++ t, ?_, ?_⟩
  · change P.evalFrom P.start _ ∈ P.accept
    rwa [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hpow]
  · rw [List.countP_append, List.countP_append, List.countP_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
    have : k ≤ k * y.countP f := Nat.le_mul_of_pos_right k hy
    omega

/-- **Bounded marks.** For a finite automaton, the numbers of marked letters in the accepted
words are bounded iff there is no marked cycle. -/
theorem exists_forall_countP_le_iff [Finite Q] :
    (∃ N, ∀ z ∈ P.accepts, z.countP f ≤ N) ↔ ¬HasMarkedCycle P f := by
  have := Fintype.ofFinite Q
  constructor
  · rintro ⟨N, hN⟩ h
    obtain ⟨z, hz, hk⟩ := exists_le_countP_of_hasMarkedCycle P f h (N + 1)
    have := hN z hz
    omega
  · intro h
    refine ⟨Fintype.card Q, fun z hz => ?_⟩
    by_contra hlt
    exact h (hasMarkedCycle_of_card_le P f hz (by omega))

/-- The automaton recording whether a marked letter has been read. -/
@[expose] def markSeenDFA : DFA β (ULift.{v} Bool) where
  step b x := ⟨b.down || f x⟩
  start := ⟨false⟩
  accept := {⟨true⟩}

/-- `markSeenDFA f` reaches `true` iff it starts there or reads a marked letter. -/
theorem markSeenDFA_evalFrom (b : Bool) (y : List β) :
    (markSeenDFA.{u, v} f).evalFrom ⟨b⟩ y = ⟨b || 0 < y.countP f⟩ := by
  induction y generalizing b with
  | nil => simp
  | cons x y ih =>
    rw [DFA.evalFrom_cons]
    change (markSeenDFA f).evalFrom ⟨b || f x⟩ y = _
    rw [ih, List.countP_cons]
    cases f x <;> simp

/-- The marked-cycle condition as reachability in `P` and in its product with `markSeenDFA f`. -/
theorem hasMarkedCycle_iff [Fintype β] [Fintype Q] [DecidableEq Q] :
    HasMarkedCycle P f ↔ ∃ q ∈ P.reachFinset, ReachesFrom P q (· ∈ P.accept) ∧
      ReachesFrom (P.inter (markSeenDFA f)) (q, ⟨false⟩) (· = (q, ⟨true⟩)) := by
  simp only [HasMarkedCycle, DFA.mem_reachFinset_iff, ReachesFrom, evalFrom_inter,
    markSeenDFA_evalFrom, Bool.false_or, Prod.mk.injEq, ULift.up.injEq, decide_eq_true_eq]
  exact exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => and_comm))

/-- The marked-cycle condition of a finite automaton over a finite alphabet is decidable. -/
instance instDecidableHasMarkedCycle [Fintype β] [Fintype Q] [DecidableEq Q]
    [DecidablePred (· ∈ P.accept)] : Decidable (HasMarkedCycle P f) :=
  haveI : ∀ q, Decidable (ReachesFrom (P.inter (markSeenDFA f)) (q, ⟨false⟩)
      (· = (q, ⟨true⟩))) := fun _ => instDecidableReachesFrom _ _ _
  decidable_of_iff _ (hasMarkedCycle_iff P f).symm

end Cslib.ForMathlib.DFA
