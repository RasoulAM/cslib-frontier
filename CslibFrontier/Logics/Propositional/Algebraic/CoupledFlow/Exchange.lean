/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Closure
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.CNF
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Foundations.Data.Finset.FrequentMember
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation

/-!
# Clause exchange on regular exact cover

The same regular triple systems that have semantic Chvátal–Gomory rank at most two
require large proofs even when algebraic provers exchange arbitrary clauses.
This is an original application of the simultaneous pruning argument in
[Li2026Synchronized], §5, to the instances of [Artsemyeu2026CoupledFlow], Theorem 1.1.

## Main definitions

* `Exchange` counts monomials in polynomial-calculus certificates for published
  clauses and allows binary queries on the original bits.
* `ExchangeInput` permits inputs from a row, temporary pins or an earlier clause.

## Main results

* `exchange_iff_no_cover` proves soundness and completeness.
* `Survives.exchange_size` converts survival at width `d ≥ 4r` into a lower bound of
  `exp (r² / (2N))` on hybrid exchange cost for a system with `N` columns whose rows
  meet at most `d` columns each.
* `coupled_flow_exchange` gives arbitrarily large regular exact-cover instances
  requiring cost at least `exp (Ω(N / log² N))` in this model.

## Proof and scope

The published clause is represented by the literals of its falsifying assignment.
For a path and clause, a certificate is a formal twin-variable `PC.IsProof` deriving
one from `ExchangeInput` premises. An original exact-one row gives one positive
ternary and three negative binary clauses. Even after path restriction, the false
monomial of each vanishes under the row and path. A restricted earlier clause
works the same way, and a temporary unit vanishes under the clause's pins.
Boolean and complement axioms vanish everywhere. Unlike Definition 2.1 of
[Li2026Synchronized], the field may vary without a fixed finite list. We charge
one per query and two plus `PC.size` per publication, including the final leaf.
A publication in the source already pays for a nonempty certificate and a
message, and a native leaf pays for a node and a nonempty certificate.

Saturate the earlier exclusions under rejection. Choose a surviving probe by a
greedy incidence count over signed literals. Simultaneously shorten all live
monomials, paths and published clauses, replacing forced bits by constants.
To test a message, pin the surviving path and message bits. Projected lines now
have low degree on the Boolean cube, so the existing PC comparison lemma yields
a bounded-degree formal refutation under the pins. This contradicts survival.
Pruning query paths directly avoids flattening the proof tree.

The result specializes the lower-bound direction to exact cover. It does not
formalize Li's general two-sided theorem, its algorithmic claims, or the
equivalence between the two syntactic presentations of proofs.

## References

* [U. Artsemyeu, *Low-Rank Cutting Planes versus Local Exclusion Sharing on
  Regular Exact Cover*, Theorem 1.1][Artsemyeu2026CoupledFlow]
* [Y. Li, *Synchronized Algebraic Width, Case Rank, and the Power of Clause
  Exchange*, Definition 2.1, Lemma 5.1 and Theorem 5.2][Li2026Synchronized]
-/

open Finset MvPolynomial Cslib.BitString

namespace Cslib.Logic.PL.CoupledFlow

noncomputable section

variable {I J : Type} [Fintype I] {d : ℕ} {H : I → Finset J} {F : Set (Pattern I d)}
  {a b : Pattern I d} {K : Type} [Field K]

/-! ## The proof model -/

/-- A conjunction of literals, used for query paths and the falsifying assignment
of a published clause. Both polarities may occur, making it inconsistent. -/
@[expose] public def Holds (P : Finset (Literal I)) (x : I → Bool) : Prop :=
  ∀ l ∈ P, x l.1 = l.2

/-- Inputs of a certificate for excluding `C` under path `P`. We allow all Boolean
identities, and any single monomial zero under the path and the temporary pins
together with one exact-cover row or one previous clause. This includes restricted
clause monomials, falsifying units and the Boolean and complement axioms. -/
@[expose] public def ExchangeInput (H : I → Finset J) (P C : Finset (Literal I))
    (Γ : Set (Finset (Literal I))) (f : MvPolynomial (Literal I) K) : Prop :=
  (∀ x, eval (Literal.toPolyAssignment K x) f = 0) ∨
    (#f.support ≤ 1 ∧
      ((∀ x, Holds P x → Holds C x → eval (Literal.toPolyAssignment K x) f = 0) ∨
       (∃ j, (incidentAt H j).Nonempty ∧ ∀ x, Holds P x → Holds C x →
         tally (incidentAt H j) x = 1 → eval (Literal.toPolyAssignment K x) f = 0) ∨
       (∃ T ∈ Γ, ∀ x, Holds P x → Holds C x → ¬ Holds T x →
         eval (Literal.toPolyAssignment K x) f = 0)))

open scoped Classical in
/-- Hybrid clause exchange on exact cover, with the original bits and their
formal twins. Every publication may choose its own field, without a characteristic
restriction. A query costs one. A publication costs its expanded monomial count
plus two for the path and clause. The final empty clause is a publication too.
Flat proofs use no queries. This independent variant of [Li2026Synchronized],
Definition 2.1, omits the per-line and width charges and admits local semantic
premises. No branching variable or clause width bound is imposed. -/
public inductive Exchange (H : I → Finset J) :
    Finset (Literal I) → Set (Finset (Literal I)) → ℕ → Prop
  | stop {P Γ} (h : ∅ ∈ Γ) : Exchange H P Γ 0
  | query {P Γ s t} (i : I) (left : Exchange H (insert (i, false) P) Γ s)
      (right : Exchange H (insert (i, true) P) Γ t) : Exchange H P Γ (s + t + 1)
  | publish {P Γ C s} {K : Type} [Field K] {G ls : List (MvPolynomial (Literal I) K)}
      (input : ∀ f ∈ G, ExchangeInput H P C Γ f)
      (proof : PC.IsProof G ls) (one : 1 ∈ ls)
      (tail : Exchange H P (insert C Γ) s) : Exchange H P Γ (PC.size ls + 2 + s)

/-! ## Saturated exclusions and simultaneous pruning -/

/-- A forbidden-pattern family closed under bounded-degree rejection. -/
@[expose] public def Stable (H : I → Finset J) (F : Set (Pattern I d)) :=
  ∀ b, Reject H F b → b ∈ F

/-- Survival at width `d` yields a saturated exclusion family avoiding the empty pattern. -/
public theorem saturated (h : Survives H d) :
    ∃ F : Set (Pattern I d), Stable H F ∧ empty I d ∉ F := by
  let L : ℕ → Set (Pattern I d) := Nat.rec ∅ (fun _ S => S ∪ {b | Reject H S b})
  have step (i : ℕ) (b : Pattern I d) : b ∈ L (i + 1) ↔ b ∈ L i ∨ Reject H (L i) b := Iff.rfl
  have hn := h L rfl (fun i b => (step i b).mp)
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.Finite.exists_maximalFor id (Set.range L)
    (Set.finite_univ.subset (Set.subset_univ _)) (Set.range_nonempty L)
  have he : L (i + 1) ⊆ L i := hi ⟨i + 1, rfl⟩ (fun _ h' => Or.inl h')
  refine ⟨L i, fun b hb => he ((step i b).mpr (.inr hb)), ?_⟩
  have hx (j : ℕ) : empty I d ∉ L j := by
    induction j with
    | zero => exact fun hx => hx
    | succ j ih => exact fun hx => ((step j _).mp hx).elim ih (hn j)
  exact hx i

/-- Every safe pattern extends to an assignment allowed on any scope of size at most `2 * d`. -/
public theorem realizePattern (stable : Stable H F) (ha : a ∉ F) (U : Finset I) (hu : #U ≤ 2 * d) :
    ∃ x, Allowed H F a U x := by
  by_contra! h
  apply ha
  apply stable
  refine Reject.pc ℚ [1] ?_ ⟨[1], .mem .nil List.mem_cons_self, List.mem_cons_self, ?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨U, hu, fun _ _ _ => by simp, fun x hx => (h x hx).elim⟩
  · simp

/-- Pattern extension: larger scope agreeing on the previously pinned bits. -/
@[expose] public def ExtendsP (a b : Pattern I d) := a.vars ⊆ b.vars ∧ matchesOn a b.bits

omit [Fintype I] in
/-- Any assignment matching an extended pattern matches the original. -/
public theorem ExtendsP.pins (e : ExtendsP a b) {x : I → Bool} (h : matchesOn b x) :
    matchesOn a x := fun i hi => (h i (e.1 hi)).trans (e.2 i hi)

omit [Fintype I] in
/-- Pattern extension is transitive. -/
public theorem ExtendsP.trans {c : Pattern I d} (e : ExtendsP a b) (g : ExtendsP b c) :
    ExtendsP a c := ⟨e.1.trans g.1, e.pins g.2⟩

/-- Restricting a safe pattern to a subset of its variables stays outside a saturated family. -/
public theorem restrict_safe (hb : b ∉ F) (U : Finset I) (hu : #U ≤ d) (sub : U ⊆ b.vars)
    (stable : Stable H F) : (⟨U, hu, b.bits⟩ : Pattern I d) ∉ F := by
  obtain ⟨x, hx⟩ := realizePattern stable hb U (by omega)
  exact fun h => hx.2.2 _ h Subset.rfl fun i hi => hx.1 i (sub hi)

open scoped Classical in
private def Possible (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (l : Literal I) := ∃ x, Allowed H F a (insert l.1 a.vars) x ∧ x l.1 = l.2

private theorem Possible.restrict {l : Literal I} (e : ExtendsP a b) (h : Possible H F b l) :
    Possible H F a l := by
  classical
  obtain ⟨x, ⟨hx, hrow, havoid⟩, eq⟩ := h
  have sub := insert_subset_insert (a := l.1) e.1
  exact ⟨x, ⟨e.pins hx, fun j hj hj' => hrow j hj (hj'.trans sub),
    fun c hc hc' => havoid c hc (hc'.trans sub)⟩, eq⟩

private def Free (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) (i : I) :=
  ∀ v, Possible H F a (i, v)

open scoped Classical in
private def active (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (T : Finset (Literal I)) := T.filter fun l => Free H F a l.1

private def heavy (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) (r : ℕ)
    (T : Finset (Literal I)) :=
  (∀ l ∈ T, Possible H F a l) ∧ r ≤ #(active H F a T)

private theorem heavy.restrict {r : ℕ} {T : Finset (Literal I)} (e : ExtendsP a b)
    (h : heavy H F b r T) : heavy H F a r T := by
  classical
  refine ⟨fun l hl => (h.1 l hl).restrict e, h.2.trans (card_le_card ?_)⟩
  intro l hl
  obtain ⟨hl, hv⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨hl, fun v => (hv v).restrict e⟩

open scoped Classical in
private theorem frequent {r : ℕ} {M : Finset (Finset (Literal I))}
    (hne : M.Nonempty) (hr : 0 < r) (hall : ∀ T ∈ M, r ≤ #(active H F a T)) :
    ∃ l : Literal I, Free H F a l.1 ∧
      r * #M ≤ Fintype.card (Literal I) * #{T ∈ M | l ∈ active H F a T} := by
  obtain ⟨l, -, hl⟩ := ForMathlib.Finset.exists_mul_card_le_mul_card_filter_mem (A := univ)
    (f := active H F a) hne (fun T hT => ⟨hall T hT, subset_univ _⟩) hr.ne'
  rw [card_univ] at hl
  obtain ⟨U, hU⟩ :=
    card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hr hne.card_pos).trans_le hl))
  exact ⟨l, (mem_filter.mp (mem_filter.mp hU).2).2, hl⟩

private theorem prune {r k : ℕ} (hr : 0 < r) (ha : a ∉ F)
    (budget : #a.vars + k ≤ d) (M : Finset (Finset (Literal I)))
    (hs : #M * (Fintype.card (Literal I) - r) ^ k < Fintype.card (Literal I) ^ k) :
    ∃ b : Pattern I d, b ∉ F ∧ ExtendsP a b ∧ #b.vars ≤ #a.vars + k ∧
      ∀ T ∈ M, ¬ heavy H F b r T := by
  classical
  induction k generalizing a M with
  | zero =>
    have : #M = 0 := by simpa using hs
    exact ⟨a, ha, ⟨Subset.rfl, fun _ _ => rfl⟩, by simp, by simp [card_eq_zero.mp this]⟩
  | succ k ih =>
    let B := M.filter (heavy H F a r)
    by_cases h : B.Nonempty
    · obtain ⟨l, hf, hl⟩ := frequent h hr (fun T ht => (mem_filter.mp ht).2.2)
      obtain ⟨x, hx, hv⟩ := hf (!l.2)
      let c : Pattern I d := ⟨insert l.1 a.vars, (card_insert_le _ _).trans (by omega), x⟩
      have hc : c ∉ F := fun bad => hx.2.2 c bad Subset.rfl (fun _ _ => rfl)
      have ext : ExtendsP a c := ⟨subset_insert _ _, hx.1⟩
      let D := B.filter fun T => l ∈ active H F a T
      let L := Fintype.card (Literal I)
      have hD : D ⊆ B := filter_subset _ _
      have bound : #(B \ D) * L ≤ (L - r) * #M := by
        have hB : #B ≤ #M := card_filter_le _ _
        apply le_trans _ (Nat.mul_le_mul_left (L - r) hB)
        rw [card_sdiff_of_subset hD, Nat.sub_mul, Nat.mul_comm _ L, Nat.mul_comm _ L,
          Nat.sub_mul]
        exact tsub_le_tsub_left hl _
      have le : #c.vars ≤ #a.vars + 1 := card_insert_le _ _
      obtain ⟨b, hb, ec, hsize, hsmall⟩ := ih hc (by omega) _
        (Cslib.ForMathlib.Nat.mul_pow_lt_pow_of_mul_le bound hs)
      refine ⟨b, hb, ext.trans ec, by omega, ?_⟩
      -- A surviving term was heavy before and cannot contain the killed literal.
      intro T hT big
      have ba := big.restrict (ext.trans ec)
      apply hsmall T _ big
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hT, ba⟩, fun ht => ?_⟩
      have hlt : l ∈ T := (mem_filter.mp (mem_filter.mp ht).2).1
      obtain ⟨y, hy, he⟩ := (big.restrict ec).1 l hlt
      have eq : y l.1 = x l.1 := hy.1 _ (mem_insert_self _ _)
      have opp : x l.1 = !l.2 := hv
      simp [he, opp] at eq
    · exact ⟨a, ha, ⟨Subset.rfl, fun _ _ => rfl⟩, by omega,
        fun T hT hbig => h ⟨T, mem_filter.mpr ⟨hT, hbig⟩⟩⟩

open scoped Classical in
private def projectBit (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (x : I → Bool) (i : I) := if Free H F a i then x i else decide (Possible H F a (i, true))

private theorem project_possible (st : Stable H F) (ha : a ∉ F) (hs : #a.vars < d)
    (x : I → Bool) (i : I) : Possible H F a (i, projectBit H F a x i) := by
  classical
  obtain ⟨y, hy⟩ := realizePattern st ha (insert i a.vars) ((card_insert_le _ _).trans (by omega))
  unfold projectBit
  split
  · exact ‹Free H F a i› _
  · by_cases ht : Possible H F a (i, true)
    · simp [ht]
    · have eq : y i = false := Bool.eq_false_iff.mpr fun h => ht ⟨y, hy, h⟩
      simp only [ht, decide_false]
      exact ⟨y, hy, eq⟩

private theorem project_eq (x : I → Bool) (i : I) (h : Possible H F a (i, x i)) :
    projectBit H F a x i = x i := by
  unfold projectBit
  split
  · rfl
  · rename_i hn
    cases hx : x i
    · have ht : ¬Possible H F a (i, true) := fun ht =>
        hn (fun v => by
          cases v
          · exact hx ▸ h
          · exact ht)
      simp [ht]
    · have ht : Possible H F a (i, true) := hx ▸ h
      simp [ht]

open scoped Classical in
private def scopeOf (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (P : Finset (Literal I)) := (active H F a P).image Prod.fst

private theorem short_of_hit {T : Finset (Literal I)} {x : I → Bool} {r : ℕ}
    (st : Stable H F) (ha : a ∉ F) (hs : #a.vars < d)
    (small : ¬ heavy H F a r T) (hit : Holds T (projectBit H F a x)) :
    #(scopeOf H F a T) < r := by
  classical
  refine lt_of_le_of_lt card_image_le (lt_of_not_ge fun le => small ⟨?_, le⟩)
  intro l hl
  obtain ⟨i, v⟩ := l
  have he : projectBit H F a x i = v := hit _ hl
  exact he ▸ project_possible st ha hs x i

private theorem move_hit {P : Finset (Literal I)} {x y : I → Bool}
    (hit : Holds P (projectBit H F a x)) (h : ∀ i ∈ scopeOf H F a P, x i = y i) :
    Holds P (projectBit H F a y) := by
  classical
  intro l hl
  rw [← hit l hl]
  by_cases hf : Free H F a l.1
  · exact (show projectBit H F a x l.1 = projectBit H F a y l.1 by
      simp [projectBit, hf, h _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hl, hf⟩))]).symm
  · simp [projectBit, hf]

/-! ## Paths and earlier messages -/

private def Sees (H : I → Finset J) (F : Set (Pattern I d)) (a b : Pattern I d)
    (P : Finset (Literal I)) :=
  scopeOf H F a P ⊆ b.vars ∧ Holds P (projectBit H F a b.bits)

private theorem Sees.on_bits {P : Finset (Literal I)} {x : I → Bool}
    (h : Sees H F a b P) (hx : matchesOn b x) : Holds P (projectBit H F a x) :=
  move_hit h.2 fun i hi => (hx i (h.1 hi)).symm

private theorem Sees.extend {P : Finset (Literal I)} {c : Pattern I d}
    (h : Sees H F a b P) (e : ExtendsP b c) : Sees H F a c P :=
  ⟨h.1.trans e.1, h.on_bits e.2⟩

private def Respects (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (P : Finset (Literal I)) (Γ : Set (Finset (Literal I))) :=
  ∀ b, b ∉ F → ExtendsP a b → Sees H F a b P → ∀ T ∈ Γ, ¬ Sees H F a b T

open scoped Classical in
private theorem Sees.erase {P : Finset (Literal I)} {l : Literal I}
    (h : Sees H F a b (insert l P)) : Sees H F a b P := by
  refine ⟨Subset.trans ?_ h.1, fun v hv => h.2 v (mem_insert_of_mem hv)⟩
  exact image_subset_image (filter_subset_filter _ (subset_insert _ _))

variable {r : ℕ} {P C : Finset (Literal I)} {Γ : Set (Finset (Literal I))}

open scoped Classical in
private theorem choose_bit (st : Stable H F) (ha : a ∉ F) (size : #a.vars ≤ r)
    (hr : 0 < r) (hd : 4 * r ≤ d) (hp : ¬ heavy H F a r P)
    (hb : b ∉ F) (e : ExtendsP a b) (p : Sees H F a b P) (i : I) :
    ∃ (c : Pattern I d) (v : Bool), c ∉ F ∧ ExtendsP a c ∧
      Sees H F a c (insert (i, v) P) := by
  have sm := short_of_hit st ha (by omega) hp p.2
  let U := a.vars ∪ scopeOf H F a P
  have hu : #U ≤ 2 * r := (card_union_le _ _).trans (by omega)
  let t : Pattern I d := ⟨U, by omega, b.bits⟩
  have ht : t ∉ F := restrict_safe hb U _ (union_subset e.1 p.1) st
  have he : ExtendsP a t := ⟨subset_union_left, e.2⟩
  have ht' : Sees H F a t P := ⟨subset_union_right, p.2⟩
  have hi : #(insert i U) ≤ d := (card_insert_le _ _).trans (by omega)
  obtain ⟨x, hx⟩ := realizePattern st ht (insert i U) (by omega)
  let c : Pattern I d := ⟨insert i U, hi, x⟩
  have tc : ExtendsP t c := ⟨subset_insert _ _, hx.1⟩
  refine ⟨c, projectBit H F a x i, fun bad => hx.2.2 c bad Subset.rfl (fun _ _ => rfl),
    he.trans tc, ?_, ?_⟩
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    obtain ⟨h, hf⟩ := mem_filter.mp hl
    rcases mem_insert.mp h with rfl | hm
    · exact mem_insert_self _ _
    · exact (ht'.extend tc).1 (mem_image_of_mem _ (mem_filter.mpr ⟨hm, hf⟩))
  · intro l hl
    rcases mem_insert.mp hl with rfl | hm
    · rfl
    · exact (ht'.extend tc).2 _ hm

private theorem allowed_project {U : Finset I} {x : I → Bool} (e : ExtendsP a b)
    (sub : a.vars ⊆ U) (hx : Allowed H F b U x) {i : I} (hi : i ∈ U) :
    projectBit H F a x i = x i := by
  classical
  have h := insert_subset hi sub
  exact project_eq x i ⟨x, ⟨e.pins hx.1, fun j hj hj' => hx.2.1 j hj (hj'.trans h),
    fun c hc hc' => hx.2.2 c hc (hc'.trans h)⟩, rfl⟩

private theorem earlier {T : Finset (Literal I)} (st : Stable H F)
    (ha : a ∉ F) (size : #a.vars ≤ r) (hd : 4 * r ≤ d) (hr : 0 < r)
    (hs : #b.vars ≤ 3 * r) (e : ExtendsP a b) (p : Sees H F a b P)
    (valid : Respects H F a P Γ) (hT : T ∈ Γ) (ht : ¬ heavy H F a r T) :
    ∃ U : Finset I, #U ≤ 4 * r ∧ ∀ x, Allowed H F b U x → ¬ Holds T (projectBit H F a x) := by
  classical
  by_cases hit : ∃ x, Holds T (projectBit H F a x)
  · obtain ⟨y, hy⟩ := hit
    have sm := short_of_hit st ha (by omega) ht hy
    let U := b.vars ∪ scopeOf H F a T
    have hu : #U ≤ 4 * r := (card_union_le _ _).trans (by omega)
    refine ⟨U, hu, fun x hx hx' => ?_⟩
    let c : Pattern I d := ⟨U, by omega, x⟩
    have ec : ExtendsP b c := ⟨subset_union_left, hx.1⟩
    exact valid c (fun h => hx.2.2 c h Subset.rfl (fun _ _ => rfl))
      (e.trans ec) (p.extend ec) T hT ⟨subset_union_right, hx'⟩
  · exact ⟨∅, by simp, fun x _ hx => hit ⟨x, hx⟩⟩

/-! ## Compressing the polynomial lines -/

private def imageLine (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (f : MvPolynomial (Literal I) K) (x : I → Bool) : K :=
  eval (Literal.toPolyAssignment K (projectBit H F a x)) f

omit [Fintype I] in
open scoped Classical in
/-- Evaluating a literal monomial on a Boolean assignment yields its coefficient when held. -/
public theorem monomial_value (m : Literal I →₀ ℕ) (u : K) (x : I → Bool) :
    eval (Literal.toPolyAssignment K x) (MvPolynomial.monomial m u) =
      if Holds m.support x then u else 0 := by
  rw [eval_monomial, Finsupp.prod]
  split
  · rename_i h
    rw [prod_eq_one (fun i hi => by simp [Literal.toPolyAssignment, Literal.eval, h i hi]), mul_one]
  · rename_i h
    unfold Holds at h
    push Not at h
    obtain ⟨l, hl, ne⟩ := h
    rw [prod_eq_zero hl (by simp [Literal.toPolyAssignment, Literal.eval, ne,
      zero_pow (Finsupp.mem_support_iff.mp hl)]), mul_zero]

private def Thin (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) (r : ℕ)
    (p : MvPolynomial (Literal I) K) := ∀ m ∈ p.support, ¬ heavy H F a r m.support

private theorem monomial_scope (st : Stable H F) (ha : a ∉ F) (size : #a.vars < d)
    {m : Literal I →₀ ℕ} (u : K) (h : ¬ heavy H F a r m.support) :
    ∃ U : Finset I, #U ≤ r ∧ ∀ x y, (∀ i ∈ U, x i = y i) →
      imageLine H F a (MvPolynomial.monomial m u) x =
      imageLine H F a (MvPolynomial.monomial m u) y := by
  classical
  simp only [imageLine, monomial_value]
  by_cases e : ∃ x, Holds m.support (projectBit H F a x)
  · obtain ⟨x, hx⟩ := e
    refine ⟨_, (short_of_hit st ha size h hx).le, fun x y eq => ?_⟩
    exact if_congr ⟨(move_hit · eq), (move_hit · fun i hi => (eq i hi).symm)⟩ rfl rfl
  · push Not at e
    exact ⟨∅, by simp, fun x y _ => by simp [e]⟩

private theorem Thin.low (st : Stable H F) (ha : a ∉ F) (size : #a.vars < d)
    {p : MvPolynomial (Literal I) K} (h : Thin H F a r p) :
    imageLine H F a p ∈ lowDegree K I r := by
  classical
  have he : imageLine H F a p = ∑ m ∈ p.support,
      imageLine H F a (MvPolynomial.monomial m (p.coeff m)) := by
    funext x
    rw [Finset.sum_apply]
    unfold imageLine
    rw [← map_sum, ← p.as_sum]
  rw [he]
  refine sum_mem_lowDegree _ fun m hm => ?_
  obtain ⟨U, hu, dep⟩ := monomial_scope st ha size (p.coeff m) (h m hm)
  exact mem_lowDegree_of_dependsOn (fun x y h => dep x y h) hu

private theorem Thin.local_input (st : Stable H F) (ha : a ∉ F) (size : #a.vars < d)
    {p : MvPolynomial (Literal I) K} (h : Thin H F a r p)
    (hp : #p.support ≤ 1) :
    ∃ U : Finset I, #U ≤ r ∧ ∀ x y, (∀ i ∈ U, x i = y i) →
      imageLine H F a p x = imageLine H F a p y := by
  classical
  rcases Nat.eq_zero_or_pos #p.support with hz | hpos
  · rw [support_eq_empty.mp (card_eq_zero.mp hz)]
    exact ⟨∅, by simp, fun x y _ => by simp [imageLine]⟩
  obtain ⟨m, hm⟩ := card_eq_one.mp (show #p.support = 1 by omega)
  have he : p = MvPolynomial.monomial m (p.coeff m) := by
    simpa only [hm, sum_singleton] using p.as_sum
  have scope := monomial_scope st ha size (p.coeff m) (h m (by simp [hm]))
  rwa [← he] at scope

private theorem symbol_low (l : Literal I) :
    imageLine H F a (X l : MvPolynomial (Literal I) K) ∈ lowDegree K I 1 := by
  refine mem_lowDegree_of_dependsOn (S := {l.1}) (fun x y h => ?_) (by simp)
  have eq := h l.1 (by simp)
  simp [imageLine, Literal.toPolyAssignment, Literal.eval, projectBit, eq]

private theorem premise_zero (st : Stable H F) (hw : ∀ j, #(incidentAt H j) ≤ d)
    (ha : a ∉ F) (size : #a.vars ≤ r) (hd : 4 * r ≤ d) (hr : 0 < r)
    (hs : #b.vars ≤ 3 * r) (e : ExtendsP a b) (p : Sees H F a b P) (c : Sees H F a b C)
    (valid : Respects H F a P Γ) (small : ∀ T ∈ Γ, ¬ heavy H F a r T)
    {f : MvPolynomial (Literal I) K} (input : ExchangeInput H P C Γ f)
    (thin : Thin H F a r f) :
    ∃ U : Finset I, #U ≤ 2 * d ∧
      (∀ x y, (∀ i ∈ U, x i = y i) → imageLine H F a f x = imageLine H F a f y) ∧
      ∀ x, Allowed H F b U x → imageLine H F a f x = 0 := by
  classical
  rcases input with hz | ⟨single, h⟩
  · exact ⟨∅, by simp, fun _ _ _ => (hz _).trans (hz _).symm, fun _ _ => hz _⟩
  obtain ⟨V, hV, hdep⟩ := thin.local_input st ha (by omega) single
  have lift : ∀ U : Finset I, #U ≤ d + r → (∀ x, Allowed H F b U x →
      imageLine H F a f x = 0) → ∃ U : Finset I, #U ≤ 2 * d ∧
        (∀ x y, (∀ i ∈ U, x i = y i) → imageLine H F a f x = imageLine H F a f y) ∧
        ∀ x, Allowed H F b U x → imageLine H F a f x = 0 := by
    intro U hU hzero
    refine ⟨V ∪ U, (card_union_le _ _).trans (by omega),
      fun x y he => hdep x y fun i hi => he i (mem_union_left _ hi), fun x hx => hzero x ?_⟩
    exact ⟨hx.1, fun j hj sub => hx.2.1 j hj (sub.trans subset_union_right),
      fun t ht sub => hx.2.2 t ht (sub.trans subset_union_right)⟩
  rcases h with h | ⟨j, hj, h⟩ | ⟨T, hT, h⟩
  · exact lift ∅ (by simp) fun x hx => h _ (p.on_bits hx.1) (c.on_bits hx.1)
  · have card := hw j
    refine lift (a.vars ∪ incidentAt H j) ((card_union_le _ _).trans (by omega))
      fun x hx => h _ (p.on_bits hx.1) (c.on_bits hx.1) ?_
    have eq : tally (incidentAt H j) (projectBit H F a x) = tally (incidentAt H j) x := by
      unfold tally
      exact congrArg Finset.card (filter_congr fun i hi => by
        rw [allowed_project e subset_union_left hx (mem_union_right _ hi)])
    exact eq.trans (hx.2.1 j hj subset_union_right)
  · obtain ⟨U, hu, hz⟩ := earlier st ha size hd hr hs e p valid hT (small T hT)
    exact lift U (by omega) fun x hx => h _ (p.on_bits hx.1) (c.on_bits hx.1) (hz x hx)

private theorem represent (st : Stable H F) (hw : ∀ j, #(incidentAt H j) ≤ d)
    (ha : a ∉ F) (size : #a.vars ≤ r) (hd : 4 * r ≤ d) (hr : 0 < r)
    (hs : #b.vars ≤ 3 * r) (e : ExtendsP a b) (p : Sees H F a b P) (c : Sees H F a b C)
    (valid : Respects H F a P Γ) (small : ∀ T ∈ Γ, ¬ heavy H F a r T)
    {f : MvPolynomial (Literal I) K} (input : ExchangeInput H P C Γ f)
    (thin : Thin H F a r f) :
    ∃ g : MvPolynomial I K, Input H F b g ∧ g.totalDegree ≤ r ∧
      evalCubeHom I K g = imageLine H F a f := by
  have low := thin.low st ha (by omega)
  rw [lowDegree_eq_map_restrictTotalDegree] at low
  obtain ⟨g, hg, he⟩ := low
  have eq : evalCubeHom I K g = imageLine H F a f := he
  refine ⟨g, ?_, (mem_restrictTotalDegree _ _ _).mp hg, eq⟩
  obtain ⟨U, hu, dep, hz⟩ := premise_zero st hw ha size hd hr hs e p c valid small input thin
  have ev (x : I → Bool) : eval (fieldBit K ∘ x) g = imageLine H F a f x := by
    rw [← eq, evalCubeHom_apply]
    rfl
  exact ⟨U, hu, fun x y h => (ev x).trans ((dep x y h).trans (ev y).symm),
    fun x hx => (ev x).trans (hz x hx)⟩

private theorem certificate (st : Stable H F) (hw : ∀ j, #(incidentAt H j) ≤ d)
    (ha : a ∉ F) (size : #a.vars ≤ r) (hd : 4 * r ≤ d) (hr : 0 < r)
    (hs : #b.vars ≤ 3 * r) (e : ExtendsP a b) (p : Sees H F a b P) (c : Sees H F a b C)
    (valid : Respects H F a P Γ) (small : ∀ T ∈ Γ, ¬ heavy H F a r T)
    {G ls : List (MvPolynomial (Literal I) K)}
    (input : ∀ f ∈ G, ExchangeInput H P C Γ f) (proof : PC.IsProof G ls) (one : 1 ∈ ls)
    (thin : ∀ f ∈ ls, Thin H F a r f) : b ∈ F := by
  classical
  let L := ls.filter (· ∈ G)
  have pick (i : {f // f ∈ L}) := represent st hw ha size hd hr hs e p c valid small
    (input i.val (of_decide_eq_true (List.mem_filter.mp i.property).2))
    (thin i.val (List.mem_filter.mp i.property).1)
  choose g h using pick
  let B := L.attach.map g
  let A := evalCubeHom I K '' {f | f ∈ B}
  have init (f) (hf : f ∈ G) (hl : f ∈ ls) : imageLine H F a f ∈ A := by
    let i : {f // f ∈ L} := ⟨f, List.mem_filter.mpr ⟨hl, decide_eq_true hf⟩⟩
    exact ⟨g i, List.mem_map.mpr ⟨i, List.mem_attach _ _, rfl⟩, (h i).2.2⟩
  have sim (ms) (der : PC.IsProof G ms) (sub : ms ⊆ ls) :
      ∀ f ∈ ms, imageLine H F a f ∈ PC.cubeDerivable A (r + 1) := by
    induction der with
    | nil => simp
    | mem _ hf ih =>
      refine List.forall_mem_cons.mpr ⟨PC.mem_cubeDerivable_of_mem
        (init _ hf (sub List.mem_cons_self)) (lowDegree_mono (Nat.le_succ r)
          ((thin _ (sub List.mem_cons_self)).low st ha (by omega))),
        ih (List.tail_subset _ |>.trans sub)⟩
    | @linear ls' f g' u v _ hf hg ih =>
      have incl := (List.tail_subset _).trans sub
      refine List.forall_mem_cons.mpr ⟨?_, ih incl⟩
      have lin : imageLine H F a (MvPolynomial.C u * f + MvPolynomial.C v * g') =
          u • imageLine H F a f + v • imageLine H F a g' := by
        ext x
        simp [imageLine]
      rw [lin]
      exact add_mem (Submodule.smul_mem _ _ (ih incl _ hf)) (Submodule.smul_mem _ _ (ih incl _ hg))
    | @mulVar ls' f i _ hf ih =>
      have incl := (List.tail_subset _).trans sub
      refine List.forall_mem_cons.mpr ⟨?_, ih incl⟩
      have mul : imageLine H F a (X i * f) =
          imageLine H F a (X i : MvPolynomial (Literal I) K) * imageLine H F a f := by
        ext x
        simp [imageLine]
      rw [mul]
      exact PC.mul_mem_cubeDerivable (ih incl _ hf)
        ((thin _ (incl hf)).low st ha (by omega)) (symbol_low _) le_rfl
  have ref : (1 : (I → Bool) → K) ∈ PC.cubeDerivable A (r + 1) := by
    have ho : imageLine H F a (1 : MvPolynomial (Literal I) K) = 1 := by
      funext x
      simp [imageLine]
    rw [← ho]
    exact sim _ proof (List.Subset.refl _) 1 one
  apply st
  refine Reject.pc K (B ++ Algebraic.boolAxioms I K) ?_
    ((PC.RefutableInDegree.of_one_mem_cubeDerivable ?_ ref).mono (List.Subset.refl _) (by omega))
  · intro f hf
    rcases List.mem_append.mp hf with hB | hax
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
      exact (h i).1
    · obtain ⟨i, rfl⟩ := Algebraic.mem_boolAxioms.mp hax
      exact boolean_input (by omega) i
  · intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact (h i).2.1.trans (by omega)

/-! ## Simultaneous pruning of a hybrid tree -/

open scoped Classical in
/-- Distinct literal supports appearing across a list of polynomials. -/
@[expose] public def footprint (ls : List (MvPolynomial (Literal I) K)) :
    Finset (Finset (Literal I)) :=
  ls.toFinset.biUnion fun p => p.support.image Finsupp.support

omit [Fintype I] in
/-- The number of distinct monomial supports is at most the total PC size. -/
public theorem footprint_bound (ls : List (MvPolynomial (Literal I) K)) :
    #(footprint ls) ≤ PC.size ls := by
  classical
  induction ls with
  | nil => simp [footprint]
  | cons p ls ih =>
    rw [PC.size_cons, footprint, List.toFinset_cons, biUnion_insert]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le ih)

omit [Fintype I] in
/-- Every monomial support appearing in a polynomial of `ls` lies in `footprint ls`. -/
public theorem in_footprint {ls : List (MvPolynomial (Literal I) K)}
    {f : MvPolynomial (Literal I) K} (hf : f ∈ ls) {m : Literal I →₀ ℕ} (hm : m ∈ f.support) :
    m.support ∈ footprint ls := by
  classical
  exact mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, mem_image_of_mem _ hm⟩

private theorem next_valid (st : Stable H F) (hw : ∀ j, #(incidentAt H j) ≤ d)
    (ha : a ∉ F) (size : #a.vars ≤ r) (hd : 4 * r ≤ d) (hr : 0 < r)
    (valid : Respects H F a P Γ) (small : ∀ T ∈ Γ, ¬ heavy H F a r T)
    (hp : ¬ heavy H F a r P) (hq : ¬ heavy H F a r C)
    {G ls : List (MvPolynomial (Literal I) K)}
    (input : ∀ f ∈ G, ExchangeInput H P C Γ f) (proof : PC.IsProof G ls) (one : 1 ∈ ls)
    (thin : ∀ f ∈ ls, Thin H F a r f) : Respects H F a P (insert C Γ) := by
  classical
  intro b hb e p T ht hit
  rcases Set.mem_insert_iff.mp ht with rfl | old
  · have sp := short_of_hit st ha (by omega) hp p.2
    have sc := short_of_hit st ha (by omega) hq hit.2
    let U := a.vars ∪ scopeOf H F a P ∪ scopeOf H F a T
    have hu : #U ≤ 3 * r := (card_union_le _ _).trans (by
      have := card_union_le a.vars (scopeOf H F a P)
      omega)
    have sub : U ⊆ b.vars := union_subset (union_subset e.1 p.1) hit.1
    let t : Pattern I d := ⟨U, hu.trans (by omega), b.bits⟩
    exact restrict_safe hb U t.small sub st (certificate st hw ha size hd hr
      (b := t) hu ⟨subset_union_left.trans subset_union_left, e.2⟩
      ⟨subset_union_right.trans subset_union_left, p.2⟩ ⟨subset_union_right, hit.2⟩
      valid small input proof one thin)
  · exact valid b hb e p T old hit

private theorem tree_bound {s : ℕ} (proof : Exchange H P Γ s) (hw : ∀ j, #(incidentAt H j) ≤ d)
    (st : Stable H F) (hd : 4 * r ≤ d) (hr : 0 < r) :
    ∃ M : Finset (Finset (Literal I)), #M ≤ s ∧
      ∀ a : Pattern I d, a ∉ F → #a.vars ≤ r → (∀ T ∈ M, ¬ heavy H F a r T) →
      (∀ T ∈ Γ, ¬ heavy H F a r T) → Respects H F a P Γ →
      ∀ b, b ∉ F → ExtendsP a b → ¬ Sees H F a b P := by
  classical
  induction proof with
  | stop h =>
    refine ⟨∅, by simp, fun _ _ _ _ _ val b hb e p => val b hb e p ∅ h ?_⟩
    simp [Sees, scopeOf, active, Holds]
  | @query P Γ s t i _ _ il ir =>
    obtain ⟨A, hA, hL⟩ := il
    obtain ⟨B, hB, hR⟩ := ir
    refine ⟨insert P (A ∪ B), (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hA hB)) _),
      fun a ha sz sm hm v b hb e p => ?_⟩
    obtain ⟨c, z, hc', e', hit⟩ := choose_bit st ha sz hr hd (sm _ (mem_insert_self _ _)) hb e p i
    cases z
    · exact hL a ha sz (fun T h => sm _ (mem_insert_of_mem (mem_union_left _ h))) hm
        (fun t ht et pt => v t ht et pt.erase) c hc' e' hit
    · exact hR a ha sz (fun T h => sm _ (mem_insert_of_mem (mem_union_right _ h))) hm
        (fun t ht et pt => v t ht et pt.erase) c hc' e' hit
  | @publish P Γ C s K inst G ls input pr one _ ih =>
    obtain ⟨A, hA, next⟩ := ih
    refine ⟨insert P (insert C (footprint ls ∪ A)), ?_, fun a ha sz sm hm v => ?_⟩
    · have h₁ := card_insert_le P (insert C (footprint ls ∪ A))
      have h₂ := card_insert_le C (footprint ls ∪ A)
      have h₃ := card_union_le (footprint ls) A
      have h₄ := footprint_bound ls
      omega
    · have small (T) (h : T ∈ footprint ls ∪ A) := sm T (mem_insert_of_mem (mem_insert_of_mem h))
      have hC := sm C (mem_insert_of_mem (mem_insert_self _ _))
      refine next a ha sz (fun T ht => small _ (mem_union_right _ ht)) ?_
        (next_valid st hw ha sz hd hr v hm (sm _ (mem_insert_self _ _)) hC input pr one ?_)
      · exact Set.forall_mem_insert.mpr ⟨hC, hm⟩
      · exact fun f hf m hmem => small _ (mem_union_left _ (in_footprint hf hmem))

private theorem cannot_refute {s : ℕ} (tree : Exchange H P Γ s) {x : I → Bool}
    (cover : Cover H x) (path : Holds P x) (valid : ∀ T ∈ Γ, ¬ Holds T x) : False := by
  induction tree with
  | stop h => exact valid ∅ h (by simp [Holds])
  | @query P Γ s t i _ _ left right =>
    classical
    have step : Holds (insert (i, x i) P) x := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      · exact path l hm
    cases h : x i
    · exact left (h ▸ step) valid
    · exact right (h ▸ step) valid
  | @publish P Γ C s K inst G ls input proof one _ ih =>
    refine ih path (Set.forall_mem_insert.mpr ⟨fun hit => ?_, valid⟩)
    obtain ⟨f, hf, ne⟩ := proof.exists_eval_ne_zero one (Literal.toPolyAssignment K x)
    rcases input f hf with hz | ⟨_, h | ⟨j, hj, h⟩ | ⟨T, ht, h⟩⟩
    · exact ne (hz x)
    · exact ne (h x path hit)
    · exact ne (h x path hit (cover j hj))
    · exact ne (h x path hit (valid T ht))

private theorem refute_path (hn : ¬ ∃ x, Cover H x) (P : Finset (Literal I))
    (S : Finset I) (fixed : ∀ i ∉ S, ∃ v, (i, v) ∈ P) :
    ∃ s, Exchange H P ∅ s := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have ex : ∀ i, ∃ v, (i, v) ∈ P := fun i => fixed i (notMem_empty _)
    choose x hx using ex
    have nc : ¬ Cover H x := fun h => hn ⟨x, h⟩
    unfold Cover at nc
    push Not at nc
    obtain ⟨j, hj, bad⟩ := nc
    refine ⟨_, .publish (K := ℚ) (C := ∅) (G := [1]) (ls := [1]) ?_
      (.mem .nil List.mem_cons_self) List.mem_cons_self (.stop (Set.mem_insert_self _ _))⟩
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    refine .inr ⟨by simp, .inr (.inl ⟨j, hj, fun y path _ good => ?_⟩)⟩
    have eq : y = x := funext fun i => path _ (hx i)
    exact (bad (eq ▸ good)).elim
  | @insert i S _ ih =>
    have step (v : Bool) : ∃ s, Exchange H (insert (i, v) P) ∅ s := by
      apply ih
      intro j hj
      by_cases eq : j = i
      · exact ⟨v, by simp [eq]⟩
      obtain ⟨z, hz⟩ := fixed j (by simp [hj, eq])
      exact ⟨z, mem_insert_of_mem hz⟩
    obtain ⟨_, h0⟩ := step false
    obtain ⟨_, h1⟩ := step true
    exact ⟨_, .query i h0 h1⟩

/-- Unbounded hybrid exchange refutes exactly the unsatisfiable instances. -/
public theorem exchange_iff_no_cover :
    (∃ s, Exchange H ∅ ∅ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨_, tree⟩ ⟨x, h⟩
    exact cannot_refute tree h (by simp [Holds]) (by simp)
  · exact fun h => refute_path h ∅ univ (by simp)

/-- Every refutation pays at least one: the empty clause must be published first. -/
private theorem one_le_cost {s : ℕ} (tree : Exchange H P ∅ s) : 1 ≤ s := by
  cases tree with
  | stop h => exact absurd h (Set.notMem_empty _)
  | query => omega
  | publish => omega

/-- A direct lower bound for hybrid exchange from survival at width `d ≥ 4 * r`, when every
row meets at most `d` columns. The two polarities account for the factor two in the
denominator. -/
public theorem Survives.exchange_size (h : Survives H d) (hw : ∀ j, #(incidentAt H j) ≤ d)
    (hd : 4 * r ≤ d) {s : ℕ} (tree : Exchange H ∅ ∅ s) :
    Real.exp ((r : ℝ) ^ 2 / (2 * Fintype.card I)) ≤ s := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using one_le_cost tree
  obtain ⟨F, st, he⟩ := saturated h
  have hn : r ≤ Fintype.card I := by
    by_contra! hsmall
    obtain ⟨x, hx⟩ := realizePattern st he univ (by rw [card_univ]; omega)
    exact exchange_iff_no_cover.mp ⟨s, tree⟩ ⟨x, fun l hl => hx.2.1 l hl (subset_univ _)⟩
  obtain ⟨M, hM, bad⟩ := tree_bound tree hw st hd hr
  have large : ¬ #M * (Fintype.card (Literal I) - r) ^ r < Fintype.card (Literal I) ^ r := by
    intro small
    obtain ⟨a, ha, _, size, ok⟩ := prune hr he (k := r) (by simp only [empty, card_empty]; omega)
      M small
    have le : #a.vars ≤ r := by simpa [empty] using size
    exact bad a ha le ok (by simp) (by simp [Respects]) a ha ⟨Subset.rfl, fun _ _ => rfl⟩
      ⟨by simp [scopeOf, active], by simp [Holds]⟩
  have card : Fintype.card (Literal I) = 2 * Fintype.card I := by
    change Fintype.card (I × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have pos : 0 < #M := by
    by_contra! hM'
    have hz : #M = 0 := by omega
    exact large (by rw [hz, zero_mul, card]; exact pow_pos (by omega) _)
  have bound : (r : ℝ) * r ≤ (Fintype.card (Literal I) : ℝ) * Real.log #M :=
    le_of_not_gt fun lt => large (Cslib.ForMathlib.Nat.mul_sub_pow_lt_pow_of_mul_log_lt
      (by omega) lt)
  rw [card, Nat.cast_mul, Nat.cast_ofNat] at bound
  have hnpos : 0 < Fintype.card I := hr.trans_le hn
  apply le_trans _ (Nat.cast_le.mpr hM)
  rw [← Real.le_log_iff_exp_le (by exact_mod_cast pos), div_le_iff₀ (by positivity), pow_two,
    mul_comm (Real.log _)]
  exact bound

/-- Original size separation. There are arbitrarily large unsatisfiable
3-regular exact covers on distinct triples with semantic CG rank at most two,
admitting hybrid exchange refutations, all of cost at least
`exp(Ω(N / log² N))` on `N` columns. The conclusion concerns the proof model
`Exchange`, not a running-time bound or a syntactic cutting-planes upper bound. -/
public theorem coupled_flow_exchange (r : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧ (∃ s, Exchange H ∅ ∅ s) ∧
      ∀ s, Exchange H ∅ ∅ s →
        Real.exp ((Fintype.card I : ℝ) /
          (2 * (10 ^ 9 * ((Nat.log 2 (Fintype.card I) : ℝ) + 2)) ^ 2)) ≤ s := by
  obtain ⟨q, hq, hrq⟩ : ∃ q, 0 < q ∧ r ≤ q := ⟨max r 1, by simp, le_max_left _ _⟩
  obtain ⟨I, J, fi, H, card, cub, nc, cg, surv, _⟩ := coupled_flow_barrier (4 * q) (by omega)
  have hn : q ≤ Fintype.card I := by omega
  refine ⟨I, J, fi, H, hrq.trans hn, cub, nc, cg, exchange_iff_no_cover.mpr nc,
    fun s tree => ?_⟩
  have logle := Nat.log_mono_right (b := 2)
    (show 2 * (48 * (4 * q) + 1) ≤ Fintype.card I by omega)
  have hn' : Fintype.card I ≤ q * (10 ^ 9 * (Nat.log 2 (Fintype.card I) + 2)) := by
    have step := Nat.mul_le_mul_left (6000000 * (4 * q)) (Nat.add_le_add_right logle 2)
    simp only [Nat.mul_assoc, Nat.mul_add] at step card ⊢
    rw [Nat.mul_left_comm q (10 ^ 9)]
    omega
  have hcast : (Fintype.card I : ℝ) ≤
      q * (10 ^ 9 * ((Nat.log 2 (Fintype.card I) : ℝ) + 2)) := by exact_mod_cast hn'
  have row (j : J) : #(incidentAt H j) ≤ 4 * q := by
    rcases (incidentAt H j).eq_empty_or_nonempty with he | he
    · simp [he]
    · have := cub.2.2 j he
      omega
  refine le_trans (Real.exp_le_exp.mpr ?_) (surv.survives.exchange_size row le_rfl tree)
  have pos : 0 < Fintype.card I := hq.trans_le hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by positivity) hcast 2]

end
end Cslib.Logic.PL.CoupledFlow
