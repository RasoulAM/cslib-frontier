/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.RealProtocol
public import CslibFrontier.Logics.Propositional.ResLP.Local
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Search at shared Res(LP) lines

A line can be answered by a true disjunct or by a defect. We charge a long comparison
search to distinct earlier lines, even for an inference with many repeated premises.
The only binary search is at the end, among the premises with cheap answers.
Binary search in a conic combination also appears in [Beame et al.][BeameEtAl2018StabbingPlanes]
(ECCC TR17-151, revision 3, Lemma 17). Here we first scan expensive premises in decreasing
order of proof index. The subtrees below a selected premise cannot test any of the indices
that the scan has already passed.

## Main results

* `Cslib.Logic.PL.ResLP.Search.route` bounds the line-search depth from the number
  of earlier lines outside a given cost budget.

## References

* [P. Beame et al., *Stabbing Planes*][BeameEtAl2018StabbingPlanes]
-/

open Finset
open Cslib.Logic.PL.StabbingPlanes

noncomputable section

namespace Cslib.Logic.PL.ResLP.Search

variable {X Y Z : Type} (R : X → Y → Z → Prop) (u : ℕ → ℕ)
  (f : ℕ → X → ℝ) (g : ℕ → Y → ℝ)

private def Route (s : Finset ℕ) (d : ℕ) : Prop :=
  ∃ p : RealProtocol X Y Z, p.depth ≤ d ∧
    ∀ x y, (∑ j ∈ s, (f j x + g j y)) < 0 → R x y (p.run x y)

private theorem join {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] {d : ℕ}
    (l : Route R f g (s.filter P) d)
    (r : Route R f g (s.filter fun j => ¬ P j) d) : Route R f g s (d + 1) := by
  obtain ⟨p, hp, sp⟩ := l
  obtain ⟨q, hq, sq⟩ := r
  refine ⟨.query (fun x => ∑ j ∈ s with P j, f j x)
    (fun y => -(∑ j ∈ s with P j, g j y)) p q, ?_, ?_⟩
  · rw [RealProtocol.depth]
    omega
  intro x y h
  rw [← sum_filter_add_sum_filter_not s P] at h
  rw [RealProtocol.run]
  split
  · apply sp
    rw [sum_add_distrib]
    linarith
  · apply sq
    rw [sum_add_distrib] at h
    linarith

private def Accept (s : Finset ℕ) (i d : ℕ) : Prop :=
  ∃ p : RealProtocol X Y Z, p.depth ≤ d ∧
    ∀ j ∈ s, u j = i → ∀ x y, f j x + g j y < 0 → R x y (p.run x y)

private theorem single {s t : Finset ℕ} {d i : ℕ} (sub : t ⊆ s)
    (same : ∀ j ∈ t, u j = i) (a : Accept R u f g s i d) : Route R f g t d := by
  obtain ⟨p, hp, h⟩ := a
  refine ⟨p, hp, fun x y neg => ?_⟩
  obtain ⟨j, hj, hj'⟩ := show ∃ j ∈ t, f j x + g j y < 0 from by
    by_contra! h
    exact neg.not_ge (sum_nonneg h)
  exact h j (sub hj) (same j hj) x y hj'

private theorem halve [Nonempty Z] {s : Finset ℕ} {d : ℕ} (l : ℕ)
    (t : Finset ℕ) (sub : t ⊆ s) (lo : ℕ)
    (bound : ∀ j ∈ t, lo ≤ u j ∧ u j < lo + 2 ^ l)
    (cheap : ∀ j ∈ t, Accept R u f g s (u j) d) :
    Route R f g t (d + l) := by
  induction l generalizing t lo with
  | zero =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨.output (Classical.arbitrary Z), Nat.zero_le _, by simp⟩
    apply single R u f g sub _ (cheap j hj)
    intro k hk
    have := bound k hk
    have := bound j hj
    omega
  | succ l ih =>
    rw [← Nat.add_assoc]
    let P := fun j => u j < lo + 2 ^ l
    apply join R f g P
    · apply ih _ ((filter_subset P _).trans sub) lo
      · intro j hj
        exact ⟨(bound j (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩
      · exact fun j hj => cheap j (mem_filter.mp hj).1
    · apply ih _ ((filter_subset _ _).trans sub) (lo + 2 ^ l)
      · intro j hj
        obtain ⟨hj, hn⟩ := mem_filter.mp hj
        have := (bound j hj).2
        rw [pow_succ] at this
        exact ⟨le_of_not_gt hn, by omega⟩
      · exact fun j hj => cheap j (mem_filter.mp hj).1

private theorem scan [Nonempty Z] {s : Finset ℕ} {d l : ℕ}
    (bound : ∀ j ∈ s, u j < 2 ^ l)
    (B t : Finset ℕ) (sub : t ⊆ s)
    (cost : ∀ i ∈ B, Accept R u f g s i (d + l + 2 * #(B.filter (· < i)) + 1))
    (rest : ∀ j ∈ t, u j ∉ B → Accept R u f g s (u j) d) :
    Route R f g t (d + l + 2 * #B) := by
  induction B using Finset.strongInductionOn generalizing t with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simpa only [card_empty, mul_zero, add_zero] using halve R u f g l t sub 0
        (fun j hj => ⟨Nat.zero_le _, by simpa using bound j (sub hj)⟩)
        (fun j hj => rest j hj (notMem_empty _))
    let i := B.max' hB
    have hi : i ∈ B := B.max'_mem hB
    let P := fun j => u j = i
    have next : Route R f g (t.filter (fun j => ¬ P j)) (d + l + 2 * #(B.erase i)) := by
      apply ih (B.erase i) (erase_ssubset hi) _ ((filter_subset _ _).trans sub)
      · intro k hk
        have eq : (B.erase i).filter (· < k) = B.filter (· < k) := by
          ext j
          simp only [mem_filter, mem_erase]
          have hki : k ≤ i := B.le_max' k (mem_erase.mp hk).2
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(h.2.trans_le hki).ne, h.1⟩, h.2⟩⟩
        rw [eq]
        exact cost k (mem_erase.mp hk).2
      · intro j hj h
        obtain ⟨hj, hne⟩ := mem_filter.mp hj
        exact rest j hj fun e => h (mem_erase.mpr ⟨hne, e⟩)
    have first := single R u f g ((filter_subset P t).trans sub)
      (fun j hj => (mem_filter.mp hj).2) (cost i hi)
    have lt := card_lt_card (show B.filter (· < i) ⊂ B from
      ⟨filter_subset .., fun h => (Nat.lt_irrefl i) (mem_filter.mp (h hi)).2⟩)
    obtain ⟨p, hp, sp⟩ := first
    obtain ⟨q, hq, sq⟩ := next
    have := card_erase_add_one hi
    let a := d + l + 2 * #B - 1
    have join' := join R f g (s := t) P (d := a)
      ⟨p, by dsimp [a]; omega, sp⟩ ⟨q, by dsimp [a]; omega, sq⟩
    rw [show a + 1 = d + l + 2 * #B by dsimp [a]; omega] at join'
    exact join'
variable {A V : Type} (bad : X → Y → V → Prop) (score : A → X → Y → ℝ)

/-- Answers for a line are defective vertices or true disjuncts. -/
@[expose] public def Answer (L : Finset A) (x : X) (y : Y) : V ⊕ A → Prop
  | .inl v => bad x y v
  | .inr a => a ∈ L ∧ 0 ≤ score a x y

/-- A comparison search of depth at most `d` for one line. -/
@[expose] public def Can (L : Finset A) (d : ℕ) : Prop :=
  ∃ p : RealProtocol X Y (V ⊕ A), p.depth ≤ d ∧ ∀ x y, Answer bad score L x y (p.run x y)

private theorem inheritAnswer {L K : Finset A} {d d' : ℕ} (p : Can bad score L d)
    (le : d ≤ d') (ok : ∀ a ∈ L, ∀ x y, 0 ≤ score a x y → a ∈ K) :
    Can bad score K d' := by
  obtain ⟨t, ht, run⟩ := p
  refine ⟨t, ht.trans le, fun x y => ?_⟩
  specialize run x y
  generalize t.run x y = z at run ⊢
  cases z with
  | inl v => exact run
  | inr a => exact ⟨ok a run.1 x y run.2, run.2⟩

private theorem fromParent [DecidableEq A] (D : ℕ → Finset A) (L : Finset A)
    (s : Finset ℕ) (a : ℕ → A) (w : ℕ → ℝ)
    (h : ∀ j ∈ s, 0 ≤ w j ∧ D (u j) ⊆ insert (a j) L)
    (eq : ∀ j x y, f j x + g j y = w j * score (a j) x y)
    {i d : ℕ} (hi : Can bad score (D i) d) :
    Accept (Answer bad score L) u f g s i d := by
  obtain ⟨p, hp, run⟩ := hi
  refine ⟨p, hp, fun j hj e x y neg => ?_⟩
  rw [eq] at neg
  specialize run x y
  rw [← e] at run
  generalize p.run x y = z at run ⊢
  cases z with
  | inl v => exact run
  | inr b =>
    refine ⟨?_, run.2⟩
    rcases mem_insert.mp ((h j hj).2 run.1) with rfl | hb
    · exact (neg.not_ge (mul_nonneg (h j hj).1 run.2)).elim
    · exact hb

variable [DecidableEq A] {D : ℕ → Finset A}
  (split : ∀ a, ∃ l : X → ℝ, ∃ r : Y → ℝ, ∀ x y, score a x y = l x + r y)

include split in
private theorem combine (L : Finset A) (b : A) (hb : b ∈ L)
    (s : Finset ℕ) (a : ℕ → A) (w : ℕ → ℝ) {d l : ℕ}
    (h : ∀ j ∈ s, u j < 2 ^ l ∧ 0 ≤ w j ∧ D (u j) ⊆ insert (a j) L)
    (eq : ∀ x y, score b x y = ∑ j ∈ s, w j * score (a j) x y)
    (B : Finset ℕ)
    (cost : ∀ i ∈ B, Can bad score (D i) (d + l + 2 * #(B.filter (· < i)) + 1))
    (rest : ∀ j ∈ s, u j ∉ B → Can bad score (D (u j)) d) :
    Can bad score L (d + l + 2 * #B + 1) := by
  have : Nonempty (V ⊕ A) := ⟨.inr b⟩
  choose f g sep using split
  let left := fun j x => w j * f (a j) x
  let right := fun j y => w j * g (a j) y
  have add (j x y) : left j x + right j y = w j * score (a j) x y := by
    rw [sep, mul_add]
  have get {i k : ℕ} (hh : Can bad score (D i) k) :=
    fromParent u left right bad score D L s a w (fun j hj => (h j hj).2) add hh
  obtain ⟨p, hp, run⟩ := scan (Answer bad score L) u left right
    (d := d) (l := l) (s := s) (fun j hj => (h j hj).1) B s Subset.rfl
    (fun i hi => get (cost i hi)) (fun j hj hn => get (rest j hj hn))
  refine ⟨.query (f b) (fun y => -g b y) p (.output (.inr b)), ?_, fun x y => ?_⟩
  · simp only [RealProtocol.depth]; omega
  rw [RealProtocol.run]
  split
  · apply run
    simp_rw [add]
    rw [← eq, sep]
    linarith
  · exact ⟨hb, by rw [sep]; linarith⟩
omit [DecidableEq A] in
include split in
private theorem inspect (L : Finset A) (v : V) :
    ∃ p : RealProtocol X Y (V ⊕ A), p.depth ≤ L.card ∧
      ∀ x y, (¬ bad x y v → ∃ a ∈ L, 0 ≤ score a x y) →
        Answer bad score L x y (p.run x y) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨.output (.inl v), le_rfl, ?_⟩
    intro x y h
    change bad x y v
    by_contra hn
    obtain ⟨a, ha, _⟩ := h hn
    exact notMem_empty a ha
  | @insert a L ha ih =>
    obtain ⟨p, hp, run⟩ := ih
    obtain ⟨l, r, eq⟩ := split a
    refine ⟨.query l (fun y => -r y) p (.output (.inr a)), ?_, fun x y h => ?_⟩
    · simp only [RealProtocol.depth, card_insert_of_notMem ha]; omega
    rw [RealProtocol.run]
    split
    · have h' := run x y fun hn => by
        obtain ⟨b, hb, ge⟩ := h hn
        rcases mem_insert.mp hb with rfl | hb
        · rw [eq] at ge
          linarith
        exact ⟨b, hb, ge⟩
      generalize p.run x y = z at h' ⊢
      cases z with
      | inl v => exact h'
      | inr b => exact ⟨mem_insert_of_mem h'.1, h'.2⟩
    · exact ⟨mem_insert_self .., by rw [eq]; linarith⟩

open Cslib.Logic.PL.ResLP.Tseitin

private def prior (B : Finset ℕ) (i : ℕ) := B.filter (· < i)

include split in
/-- Route through all earlier expensive lines in reverse index order, paying once per
line. Cheap premises require only one binary search at the end of the route. -/
public theorem route {n d l : ℕ} {W : Type} (T : Tests A W) (init : Finset A → Prop)
    (embed : X → Y → W)
    (valid : T.Valid init D n) (eq : ∀ a x y, T.score a (embed x y) = score a x y)
    (start : ∀ L, init L → L.card ≤ 2 ∧
      ∃ v, ∀ x y, ¬bad x y v → ∃ a ∈ L, 0 ≤ score a x y)
    (hd : 1 ≤ d + l) (hl : n ≤ 2 ^ l) (B : Finset ℕ)
    (gap : ∀ i < n, i ∉ B → Can bad score (D i) (d + l + 2 * #B + 1) →
      Can bad score (D i) d) :
    ∀ i < n, Can bad score (D i) (d + l + 2 * #B + 1) := by
  suffices ∀ i < n, Can bad score (D i) (d + l + 2 * #(prior B i) + 1) from
    fun i hi => inheritAnswer bad score (this i hi)
      (by have := card_filter_le B (· < i); unfold prior; omega) (fun _ ha _ _ _ => ha)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have old {j} (hj : j < i) : #(prior B j) ≤ #(prior B i) :=
      card_le_card fun _ h => mem_filter.mpr
        ⟨(mem_filter.mp h).1, ((mem_filter.mp h).2).trans hj⟩
    rcases valid i hi with ax | ⟨j, hj, h⟩ | ⟨b, hb, s, u, a, w, side, sum⟩
    · obtain ⟨size, v, ok⟩ := start _ ax
      obtain ⟨p, hp, run⟩ := inspect bad score split (D i) v
      exact ⟨p, by omega, fun x y => run x y (ok x y)⟩
    · refine inheritAnswer bad score (ih j hj (hj.trans hi))
        (by have := old hj; omega) ?_
      intro b hb x y hge
      rcases h with sub | ⟨a, sub, neg⟩
      · exact sub hb
      rcases mem_insert.mp (sub hb) with rfl | mem
      · exact ((eq b x y ▸ neg (embed x y) : score b x y < 0).not_ge hge).elim
      exact mem
    · refine combine u bad score split (D := D) _ b hb s a w (d := d) (l := l)
        (fun j hj => ⟨((side j hj).1.trans hi).trans_le hl, (side j hj).2⟩) ?_
        (prior B i) ?_ ?_
      · intro x y
        simpa only [eq] using sum (embed x y)
      · intro j hj
        have lt := (mem_filter.mp hj).2
        have e : (prior B i).filter (· < j) = prior B j := by
          ext x
          simp only [prior, mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans lt⟩, h.2⟩⟩
        rw [e]
        exact ih j lt (lt.trans hi)
      · intro j hj hm
        have lt := (side j hj).1
        apply gap _ (lt.trans hi) (fun h => hm (mem_filter.mpr ⟨h, lt⟩))
        exact inheritAnswer bad score (ih _ lt (lt.trans hi))
          (by have := card_filter_le B (· < u j); unfold prior; omega) (fun _ m _ _ _ => m)

end Cslib.Logic.PL.ResLP.Search
