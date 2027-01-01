/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ResLP.Search
public import CslibFrontier.Logics.Propositional.ResLP.Routing
import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Logics.Propositional.ResLP.PinnedDegree

/-!
# Line search on parallel edges

Alice selects one of sixteen parallel edges, and Bob provides one bit per edge.
The parity of the sixteen products is exactly Bob's selected bit. A disjunction
touching few edge bundles either admits a cheap search, or has a falsifying
restriction on which a hard vertex search remains.

## Main results

* `Cslib.Logic.PL.ResLP.Tseitin.Index.gap` rules out intermediate search depths
  for sparse lines.
-/

open Finset Cslib.Multigraph Cslib.Logic.PL.StabbingPlanes

noncomputable section

namespace Cslib.Logic.PL.ResLP.Tseitin.Index

private theorem readBits {X Y I Z : Type} [Nonempty X] [Nonempty Y]
    (l : I → X → ℝ) (r : I → Y → ℝ) (T : Finset I)
    (R : X → Y → Z → Prop) (P : X → Y → Prop) (d : ℕ)
    (cell : ∀ x y, ∃ p : RealProtocol X Y Z, p.depth ≤ d ∧
      ∀ a b, P a b → (∀ i ∈ T, (l i a < r i b ↔ l i x < r i y)) → R a b (p.run a b)) :
    ∃ p : RealProtocol X Y Z, p.depth ≤ T.card + d ∧
      ∀ x y, P x y → R x y (p.run x y) := by
  classical
  induction T using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨p, hp, ok⟩ := cell (Classical.arbitrary X) (Classical.arbitrary Y)
    exact ⟨p, by simpa, fun x y h => ok x y h (by simp)⟩
  | @insert i T hi ih =>
    have branch (B : Prop) :
        ∃ p : RealProtocol X Y Z, p.depth ≤ T.card + d ∧
        ∀ x y, P x y ∧ (l i x < r i y ↔ B) → R x y (p.run x y) := by
      apply ih
      intro x y
      by_cases exists' : ∃ a b, P a b ∧ (l i a < r i b ↔ B) ∧
          (∀ j ∈ T, (l j a < r j b ↔ l j x < r j y))
      · obtain ⟨a, b, _, hb, ht⟩ := exists'
        obtain ⟨p, hp, ok⟩ := cell a b
        refine ⟨p, hp, fun u v h e => ok u v h.1 ?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | m
        · exact h.2.trans hb.symm
        · exact (e j m).trans (ht j m).symm
      · obtain ⟨p, hp, _⟩ := cell x y
        exact ⟨p, hp, fun a b h e => (exists' ⟨a, b, h.1, h.2, e⟩).elim⟩
    obtain ⟨p, hp, yes⟩ := branch True
    obtain ⟨q, hq, no⟩ := branch False
    refine ⟨.query (l i) (r i) p q, ?_, fun x y h => ?_⟩
    · simp only [RealProtocol.depth, card_insert_of_notMem hi]; omega
    rw [RealProtocol.run]
    split
    · exact yes x y ⟨h, by simp_all⟩
    · exact no x y ⟨h, by simp_all⟩

variable {V E A : Type}

/-- The endpoint map with sixteen separately labelled edges per bundle. -/
@[expose] public def copies (G : E → Sym2 V) (j : E × Fin 16) := G j.1

/-- On a restricted input, the first factors are the indicator of one address. -/
@[expose] public def raw (x : E → Fin 16) (y : E → Fin 16 → Bool) :
    Bits (E × Fin 16)
  | ((e, i), false) => decide (x e = i)
  | ((e, i), true) => y e i

private theorem reveal {Z : Type} (T : Finset E)
    (R : (E → Fin 16) → (E → Fin 16 → Bool) → Z → Prop) (d : ℕ)
    (cell : ∀ (x : E → Fin 16) (y : E → Fin 16 → Bool),
      ∃ p : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) Z, p.depth ≤ d ∧
      ∀ a b, (∀ e ∈ T, a e = x e ∧ b e = y e) → R a b (p.run a b)) :
    ∃ p : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) Z, p.depth ≤ 32 * T.card + d ∧
      ∀ x y, R x y (p.run x y) := by
  let l := fun (i : E × Fin 16 × Bool) (x : E → Fin 16) =>
    if i.2.2 then (0 : ℝ) else if x i.1 = i.2.1 then 0 else 1
  let r := fun (i : E × Fin 16 × Bool) (y : E → Fin 16 → Bool) =>
    if i.2.2 then (if y i.1 i.2.1 then (1 : ℝ) else 0) else 1
  let J := T ×ˢ (univ : Finset (Fin 16 × Bool))
  have read : ∀ x y, ∃ p : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) Z, p.depth ≤ d ∧
      ∀ a b, True → (∀ i ∈ J, (l i a < r i b ↔ l i x < r i y)) → R a b (p.run a b) := by
    intro x y
    obtain ⟨p, hp, ok⟩ := cell x y
    refine ⟨p, hp, fun a b _ h => ok a b fun e he => ?_⟩
    constructor
    · have h' := (h (e, x e, false) (mem_product.mpr ⟨he, mem_univ _⟩)).mpr
      by_contra hn
      simp [l, r, hn] at h'
    · funext j
      have h' := h (e, j, true) (mem_product.mpr ⟨he, mem_univ _⟩)
      cases ab : b e j <;> cases xy : y e j <;> simp_all [l, r]
  obtain ⟨p, hp, ok⟩ := readBits l r J R (fun _ _ => True) d read
  refine ⟨p, ?_, fun x y => ok x y trivial⟩
  simpa [J, Nat.mul_comm] using hp

variable [Fintype E] [DecidableEq V] (G : E → Sym2 V) (χ : V → Bool)

/-- Each incident nonloop edge contributes all sixteen copies. -/
public theorem incidence_copies (v : V) :
    incidence (copies G) v = incidence G v ×ˢ (univ : Finset (Fin 16)) := by
  ext ⟨e, i⟩
  simp [mem_incidence, copies]

/-- Parity of all products in the incident bundles evaluates the lookup gadget. -/
public theorem lookup (v : V) (x : E → Fin 16) (y : E → Fin 16 → Bool) :
    parityOn (incidence (copies G) v) (andBits (raw x y)) =
    parityOn (incidence G v) (fun e => y e (x e)) := by
  rw [incidence_copies, parityOn_eq_sum, sum_product, parityOn_eq_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (x e)]
  · simp [andBits, raw]
  · intro j _ hj
    change (decide (x e = j) && y e j) = false
    simp [Ne.symm hj]
  · simp

/-- Search for a violated equation of the base graph on the selected bits. -/
@[expose] public def bad (x : E → Fin 16) (y : E → Fin 16 → Bool) (v : V) :=
  parityOn (incidence G v) (fun e => y e (x e)) ≠ χ v

variable [Fintype V]
  (score : A → (E → Fin 16) → (E → Fin 16 → Bool) → ℝ)

private theorem smallCut {k d : ℕ} (size : 10 ^ 18 * k ≤ Fintype.card V)
    (ek : 0 < k) (exp : Expands G) (hd : d ≤ 25000000 * k)
    (T : Finset E) (few : T.card ≤ k)
    (x : E → Fin 16) (y : E → Fin 16 → Bool)
    (P : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) V)
    (hp : P.depth ≤ d)
    (ok : ∀ a b, (∀ e ∈ T, a e = x e ∧ b e = y e) → bad G χ a b (P.run a b)) :
    ∃ S : Finset V, 2 * S.card ≤ Fintype.card V ∧ edgeCut G S ⊆ T ∧
      parityOn (edgeCut G S) (fun e => y e (x e)) ≠ parityOn S χ := by
  classical
  by_contra! h
  let l := fun a => T.piecewise x a
  let r := fun b => T.piecewise y b
  have solve (a b) : parityOn (incidence G ((P.comap l r).run a b))
      (T.piecewise (fun e => y e (x e)) fun e => b e (a e)) ≠ χ ((P.comap l r).run a b) := by
    rw [RealProtocol.run_comap]
    have eq : T.piecewise (fun e => y e (x e)) (fun e => b e (a e)) =
        fun e => r b e (l a e) := by
      funext e
      by_cases he : e ∈ T <;> simp [l, r, Finset.piecewise, he]
    rw [eq]
    exact ok _ _ (fun e he => by simp [l, r, he])
  obtain ⟨S, hS, hS', cut⟩ := depth_of_pins G χ T (fun e => y e (x e)) h _ solve
  rw [RealProtocol.depth_comap] at cut
  have := exp S hS
  norm_num at size
  omega

private theorem findError [Nonempty V] (S : Finset V)
    (deg : ∀ v, (incidence G v).card ≤ 120)
    (x : E → Fin 16) (y : E → Fin 16 → Bool)
    (wrong : parityOn (edgeCut G S) (fun e => y e (x e)) ≠ parityOn S χ) :
    ∃ p : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) V, p.depth ≤ 3840 * S.card ∧
      ∀ a b, (∀ e ∈ edgeCut G S, a e = x e ∧ b e = y e) → bad G χ a b (p.run a b) := by
  classical
  let K := S.biUnion (incidence G)
  have size : K.card ≤ S.card * 120 :=
    card_biUnion_le_card_mul S (incidence G) _ (fun v _ => deg v)
  suffices ∃ p : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) V, p.depth ≤ 32 * #K + 0 ∧
      ∀ a b, (∀ e ∈ edgeCut G S, a e = x e ∧ b e = y e) → bad G χ a b (p.run a b) by
    obtain ⟨p, hp, ok⟩ := this
    exact ⟨p, by omega, ok⟩
  apply reveal K (fun a b v =>
    (∀ e ∈ edgeCut G S, a e = x e ∧ b e = y e) → bad G χ a b v) 0
  intro u w
  by_cases exists' : ∃ v ∈ S, bad G χ u w v
  · obtain ⟨v, hv, err⟩ := exists'
    refine ⟨.output v, le_rfl, fun a b read _ => ?_⟩
    change bad G χ a b v
    unfold bad
    intro he
    apply err
    refine Eq.trans (parityOn_congr ?_) he
    intro e mem
    obtain ⟨le, re⟩ := read e (mem_biUnion.mpr ⟨v, hv, mem⟩)
    rw [le, re]
  refine ⟨.output (Classical.arbitrary V), le_rfl, fun a b read agree => ?_⟩
  exfalso
  apply wrong
  refine Eq.trans (b := parityOn (edgeCut G S) (fun e => b e (a e))) (parityOn_congr ?_) ?_
  · intro e mem
    obtain ⟨le, re⟩ := agree e mem
    rw [le, re]
  rw [parityOn_edgeCut_eq_parityOn_incidence]
  apply parityOn_congr
  intro v hv
  have he : ¬bad G χ u w v := fun h => exists' ⟨v, hv, h⟩
  refine Eq.trans (parityOn_congr ?_) (not_not.mp he)
  intro e mem
  obtain ⟨le, re⟩ := read e (mem_biUnion.mpr ⟨v, hv, mem⟩)
  rw [le, re]
private theorem cutOfFailure {k : ℕ} (size : 10 ^ 18 * k ≤ Fintype.card V)
    (ek : 0 < k) (exp : Expands G) (T : Finset E) (few : T.card ≤ k)
    (x : E → Fin 16) (y : E → Fin 16 → Bool) (L : Finset A)
    (fail : ∀ a b, (∀ e ∈ T, a e = x e ∧ b e = y e) → ∀ i ∈ L, score i a b < 0)
    (tree : Search.Can (bad G χ) score L (25000000 * k)) :
    ∃ S : Finset V, 2 * S.card ≤ Fintype.card V ∧ edgeCut G S ⊆ T ∧
      parityOn (edgeCut G S) (fun e => y e (x e)) ≠ parityOn S χ := by
  obtain ⟨P, hp, ok⟩ := tree
  have : Nonempty V := Fintype.card_pos_iff.mp (by norm_num at size; omega)
  let out : V ⊕ A → V := Sum.elim id fun _ => Classical.arbitrary V
  apply smallCut G χ size ek exp (le_refl _) T few x y (P.map out)
    (by simpa using hp)
  intro a b agree
  rw [RealProtocol.run_map]
  specialize ok a b
  generalize P.run a b = z at ok ⊢
  cases z with
  | inl v => exact ok
  | inr i => exact ((fail a b agree i ok.1).not_ge ok.2).elim

/-- On an expanding graph, there is no shallow search for the empty line. -/
public theorem empty_hard {k : ℕ} (size : 10 ^ 18 * k ≤ Fintype.card V)
    (ek : 0 < k) (exp : Expands G) :
    ¬ Search.Can (bad G χ) score ∅ (25000000 * k) := by
  intro tree
  obtain ⟨S, h, sub, wrong⟩ := cutOfFailure G χ score size ek exp ∅ (by simp)
    (fun _ => 0) (fun _ _ => false) ∅ (by simp) tree
  have he := exp S h
  have : S = ∅ := card_eq_zero.mp (by simpa [subset_empty.mp sub] using he)
  subst S
  rw [parityOn_edgeCut_eq_parityOn_incidence] at wrong
  simp at wrong

/-- When all scores on a line depend on few bundles, an intermediate-depth
search can be replaced by a cheap one. -/
public theorem gap {k d : ℕ} (size : 10 ^ 18 * k ≤ Fintype.card V)
    (exp : Expands G) (deg : ∀ v, (incidence G v).card ≤ 120)
    (T : Finset E) (few : T.card ≤ k) (L : Finset A)
    (depends : ∀ x y a b, (∀ e ∈ T, a e = x e ∧ b e = y e) →
      ∀ i ∈ L, score i a b = score i x y)
    (hd : d ≤ 25000000 * k)
    (tree : Search.Can (bad G χ) score L d) :
    Search.Can (bad G χ) score L (24000000 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | ek
  · have : d = 0 := by omega
    simpa only [this, Nat.mul_zero] using tree
  have : Nonempty V := Fintype.card_pos_iff.mp (by norm_num at size; omega)
  have big : Search.Can (bad G χ) score L (25000000 * k) := by
    obtain ⟨P, hp, ok⟩ := tree
    exact ⟨P, hp.trans hd, ok⟩
  let R := Search.Answer (bad G χ) score L
  suffices ∃ p : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) (V ⊕ A),
      p.depth ≤ 32 * T.card + 23040000 * k ∧ ∀ x y, R x y (p.run x y) by
    obtain ⟨p, hp, ok⟩ := this
    exact ⟨p, by omega, ok⟩
  apply reveal T R (23040000 * k)
  intro x y
  by_cases win : ∃ i ∈ L, 0 ≤ score i x y
  · obtain ⟨i, hi, h⟩ := win
    exact ⟨.output (.inr i), Nat.zero_le _,
      fun a b eq => ⟨hi, (depends x y a b eq i hi).symm ▸ h⟩⟩
  push Not at win
  obtain ⟨S, small, sub, wrong⟩ := cutOfFailure G χ score size ek exp T few x y L
    (fun a b eq i hi => by rw [depends x y a b eq i hi]; exact win i hi) big
  obtain ⟨P, hP, ok⟩ := findError G χ S deg x y wrong
  have := exp S small
  have := card_le_card sub
  refine ⟨P.map Sum.inl, ?_, ?_⟩
  · rw [RealProtocol.depth_map]
    omega
  intro a b eq
  rw [RealProtocol.run_map]
  exact ok a b fun e he => eq e (sub he)

end Cslib.Logic.PL.ResLP.Tseitin.Index
