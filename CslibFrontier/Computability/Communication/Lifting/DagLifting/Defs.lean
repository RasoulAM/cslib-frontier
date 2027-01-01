/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.DagProtocol
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Computability.Communication.Rectangle
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle-DAGs, Rectangle-DAGs, and `DagProtocol` Expansion

Core communication-DAG models for the DAG-like query-to-communication lifting theorem of Garg,
Göös, Kamath, and Sokolov [GargGoosKamathSokolov2020].

A binary *triangle-DAG* (`TriangleDag`) over `X × Y` assigns integer weights `aliceWeight v x` and
`bobWeight v y` to each node `v : Fin s` so that node `v` represents the triangle
`{ (x, y) | aliceWeight v x < bobWeight v y }`, the root covers `X × Y`, and every node either
resolves the search relation `R` with a single answer `o` or is covered by two earlier nodes
`i₁, i₂ < v`. Combinatorial *rectangle-DAGs* (`RectangleDag`) embed into triangle-DAGs of the same
size (`RectangleDag.toTriangleDag`), and any `DagProtocol` of `k` inner nodes and local depth at
most `t` expands into a binary triangle-DAG of size at most `(k * 2 ^ t + 1) * 2 ^ (t + 1)`
(`DagProtocol.Solves.exists_triangleDag`).

## Main definitions

* `Cslib.Communication.Lifting.CnfSearch`: the lifted CNF search relation under `ind`.
* `Cslib.Communication.Lifting.TriangleDag`: binary triangle-DAGs solving a search relation.
* `Cslib.Communication.Lifting.RectangleDag`: binary rectangle-DAGs solving a search relation.
* `Cslib.Communication.Lifting.RectangleDag.toTriangleDag`: embedding rectangle-DAGs into
  triangle-DAGs of the same size.

## Main results

* `Cslib.Communication.Lifting.DagProtocol.Solves.exists_triangleDag`: expanding a `DagProtocol`
  of `k` inner nodes and depth `t` into a binary `TriangleDag` of size at most
  `(k * 2 ^ t + 1) * 2 ^ (t + 1)`.

## Implementation notes

To expand a `DagProtocol` into a topologically ordered `TriangleDag`, we index vertices by a
finite type `DagExpandV` carrying a natural-number rank `dagExpandRank`, topologically sort any
ranked finite type into `Fin (Fintype.card V)` using `Prod.Lex` (`RectangleDag.ofRanked`), and
embed the resulting `RectangleDag` via `RectangleDag.toTriangleDag`. Subtrees of a tree protocol
`p` are tracked via `ProtoPos p` together with the structured record `ProtoSub` holding the current
subprotocol and the Alice/Bob rectangle accumulated along the path from the root.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.Communication Cslib.Logic.PL
open Finset

/-! ### Search relation, Triangle-DAGs, and Rectangle-DAGs -/

/-- The lifted CNF search relation on `(Fin n → Fin m) × (Fin n → Fin m → Bool)`: witness a
clause `c ∈ φ` falsified by the gadget evaluation `ind x y`. -/
@[expose] def CnfSearch {n : ℕ} (φ : CNF (Fin n)) (m : ℕ)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) (c : Clause (Fin n)) : Prop :=
  c ∈ φ ∧ c.eval (ind x y) = false

/-- A binary **triangle-DAG** with `s` topologically ordered nodes refuting a search problem `R` on
`X × Y`: each node `v` represents `{ (x, y) | aliceWeight v x < bobWeight v y }`, the root covers
`X × Y`, and every node is either a leaf labelled by a valid answer `o` on its triangle or covered
by the union of two earlier nodes `i₁, i₂ < v`. -/
structure TriangleDag {X Y O : Type*} (R : X → Y → O → Prop) (s : ℕ) where
  /-- Alice's integer weight function at each node. -/
  aliceWeight : Fin s → X → ℤ
  /-- Bob's integer weight function at each node. -/
  bobWeight : Fin s → Y → ℤ
  /-- Root node covering all input pairs `X × Y`. -/
  root : Fin s
  /-- Every `(x, y)` lies in the root triangle. -/
  rootUniv : ∀ x y, aliceWeight root x < bobWeight root y
  /-- Each node either solves `R` with a fixed answer `o` on its triangle, or is covered by two
  earlier nodes `i₁, i₂ < v`. -/
  step : ∀ v : Fin s,
    (∃ o : O, ∀ x y, aliceWeight v x < bobWeight v y → R x y o) ∨
      ∃ i₁ i₂ : Fin v.val, ∀ x y,
        aliceWeight v x < bobWeight v y →
          aliceWeight (Fin.castLE v.isLt.le i₁) x < bobWeight (Fin.castLE v.isLt.le i₁) y ∨
            aliceWeight (Fin.castLE v.isLt.le i₂) x < bobWeight (Fin.castLE v.isLt.le i₂) y

/-- A binary triangle DAG supplies an answer at every pair of inputs. -/
theorem TriangleDag.answer {X Y O : Type*} {s : ℕ} {R : X → Y → O → Prop}
    (D : TriangleDag R s) (x : X) (y : Y) : ∃ o, R x y o := by
  classical
  let B : Finset (Fin s) := {j : Fin s | D.aliceWeight j x < D.bobWeight j y}
  have ne : B.Nonempty := ⟨D.root, mem_filter.mpr ⟨mem_univ _, D.rootUniv _ _⟩⟩
  have lt := (mem_filter.mp (B.min'_mem ne)).2
  rcases D.step (B.min' ne) with ⟨T, leaf⟩ | ⟨i, j, step⟩
  · exact ⟨T, leaf _ _ lt⟩
  · have no (i : Fin (B.min' ne).val) :
        ¬ D.aliceWeight (i.castLE (B.min' ne).isLt.le) x <
          D.bobWeight (i.castLE (B.min' ne).isLt.le) y :=
      fun h => (show i.castLE (B.min' ne).isLt.le < B.min' ne from i.isLt).not_ge
        (B.min'_le _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact ((step _ _ lt).elim (no i) (no j)).elim

/-- Precompose a triangle DAG with maps of both inputs and relabel its answers by `f`. -/
def TriangleDag.comap {X Y O X' Y' O' : Type*} {s : ℕ} {R : X → Y → O → Prop}
    {R' : X' → Y' → O' → Prop} (D : TriangleDag R s) (A : X' → X) (B : Y' → Y) (f : O → O')
    (hf : ∀ x y o, R (A x) (B y) o → R' x y (f o)) : TriangleDag R' s where
  aliceWeight j x := D.aliceWeight j (A x)
  bobWeight j y := D.bobWeight j (B y)
  root := D.root
  rootUniv _ _ := D.rootUniv _ _
  step j := (D.step j).imp (fun ⟨o, h⟩ => ⟨f o, fun x y lt => hf x y o (h _ _ lt)⟩)
    fun ⟨i₁, i₂, h⟩ => ⟨i₁, i₂, fun _ _ => h _ _⟩

/-- A binary **rectangle-DAG** with `s` topologically ordered nodes solving a search problem `R` on
`X × Y`. -/
structure RectangleDag {X Y O : Type*} (R : X → Y → O → Prop) (s : ℕ) where
  /-- Alice's set at each node. -/
  aliceSet : Fin s → Set X
  /-- Bob's set at each node. -/
  bobSet : Fin s → Set Y
  /-- Root node covering all input pairs `X × Y`. -/
  root : Fin s
  /-- Every `(x, y)` lies in the root rectangle. -/
  rootUniv : ∀ x y, x ∈ aliceSet root ∧ y ∈ bobSet root
  /-- Each node either solves `R` with a fixed answer `o` on its rectangle, or is covered by two
  earlier rectangles `i₁, i₂ < v`. -/
  step : ∀ v : Fin s,
    (∃ o : O, ∀ x y, x ∈ aliceSet v ∧ y ∈ bobSet v → R x y o) ∨
      ∃ i₁ i₂ : Fin v.val, ∀ x y,
        x ∈ aliceSet v ∧ y ∈ bobSet v →
          (x ∈ aliceSet (Fin.castLE v.isLt.le i₁) ∧ y ∈ bobSet (Fin.castLE v.isLt.le i₁)) ∨
            (x ∈ aliceSet (Fin.castLE v.isLt.le i₂) ∧ y ∈ bobSet (Fin.castLE v.isLt.le i₂))

/-- Every combinatorial rectangle-DAG embeds into a triangle-DAG of the same size. -/
@[expose] def RectangleDag.toTriangleDag {X Y O : Type*} {R : X → Y → O → Prop} {s : ℕ}
    (D : RectangleDag R s)
    [∀ v x, Decidable (x ∈ D.aliceSet v)] [∀ v y, Decidable (y ∈ D.bobSet v)] :
    TriangleDag R s where
  aliceWeight v x := if x ∈ D.aliceSet v then 0 else 2
  bobWeight v y := if y ∈ D.bobSet v then 1 else -1
  root := D.root
  rootUniv x y := by simp [D.rootUniv x y]
  step v := by
    have hiff : ∀ w x y,
        (if x ∈ D.aliceSet w then (0 : ℤ) else 2) <
            (if y ∈ D.bobSet w then (1 : ℤ) else -1) ↔
          x ∈ D.aliceSet w ∧ y ∈ D.bobSet w := by
      intro w x y
      by_cases hx : x ∈ D.aliceSet w <;> by_cases hy : y ∈ D.bobSet w <;> simp [hx, hy]
    rcases D.step v with ⟨o, ho⟩ | ⟨i₁, i₂, hi⟩
    · exact .inl ⟨o, fun x y h => ho x y ((hiff v x y).1 h)⟩
    · exact .inr ⟨i₁, i₂, fun x y h => by
        rcases hi x y ((hiff v x y).1 h) with h₁ | h₂
        · exact .inl ((hiff _ x y).2 h₁)
        · exact .inr ((hiff _ x y).2 h₂)⟩

/-! ### Converting a ranked DAG into a topologically ordered `RectangleDag` via `Prod.Lex` -/

section RankedDag

variable {V X Y O : Type*} [Fintype V]

private noncomputable def rankedKey (rank : V → ℕ) (v : V) : ℕ ×ₗ Fin (Fintype.card V) :=
  toLex (rank v, Fintype.equivFin V v)

private theorem rankedKey_injective (rank : V → ℕ) : Function.Injective (rankedKey rank) :=
  fun _ _ h => (Fintype.equivFin V).injective (congrArg (fun p => (ofLex p).2) h)

private noncomputable def rankedPreSet (rank : V → ℕ) (v : V) : Finset V :=
  univ.filter fun u => rankedKey rank u < rankedKey rank v

private theorem rankedPreSet_lt (rank : V → ℕ) {u v : V}
    (h : rankedKey rank u < rankedKey rank v) :
    (rankedPreSet rank u).card < (rankedPreSet rank v).card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨u, mem_filter.2 ⟨mem_univ u, h⟩, fun hu => lt_irrefl _ (mem_filter.1 hu).2⟩
  · exact fun w hw => mem_filter.2 ⟨mem_univ w, lt_trans (mem_filter.1 hw).2 h⟩

private theorem rankedPreSet_card_lt (rank : V → ℕ) (v : V) :
    (rankedPreSet rank v).card < Fintype.card V := by
  have hss : rankedPreSet rank v ⊂ univ := by
    dsimp only [rankedPreSet]
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨v, mem_univ v, fun hv => lt_irrefl _ (mem_filter.1 hv).2⟩
  simpa using card_lt_card hss

private theorem rankedPreSet_card_inj (rank : V → ℕ) :
    Function.Injective (fun v : V => (⟨(rankedPreSet rank v).card,
      rankedPreSet_card_lt rank v⟩ : Fin (Fintype.card V))) := by
  intro u v huv
  by_contra hne
  rcases lt_trichotomy (rankedKey rank u) (rankedKey rank v) with h₁ | heq | h₂
  · exact (rankedPreSet_lt rank h₁).ne (congrArg Fin.val huv)
  · exact hne (rankedKey_injective rank heq)
  · exact (rankedPreSet_lt rank h₂).ne (congrArg Fin.val huv).symm

private noncomputable def rankedEquiv (rank : V → ℕ) : V ≃ Fin (Fintype.card V) :=
  Equiv.ofBijective
    (fun v => ⟨(rankedPreSet rank v).card, rankedPreSet_card_lt rank v⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨rankedPreSet_card_inj rank, (Fintype.card_fin (Fintype.card V)).symm⟩)

private theorem rankedEquiv_lt_of_rank_lt (rank : V → ℕ) {u v : V} (h : rank u < rank v) :
    (rankedEquiv (V := V) rank u).val < (rankedEquiv (V := V) rank v).val :=
  rankedPreSet_lt rank (Prod.Lex.lt_iff.2 (.inl h))

private noncomputable def RectangleDag.ofRanked {R : X → Y → O → Prop} (rank : V → ℕ)
    (aliceS : V → Set X) (bobS : V → Set Y) (root : V)
    (hroot : ∀ x y, x ∈ aliceS root ∧ y ∈ bobS root)
    (hstep : ∀ v : V,
      (∃ o : O, ∀ x y, x ∈ aliceS v ∧ y ∈ bobS v → R x y o) ∨
        ∃ i₁ i₂ : V, rank i₁ < rank v ∧ rank i₂ < rank v ∧
          ∀ x y, x ∈ aliceS v ∧ y ∈ bobS v →
            (x ∈ aliceS i₁ ∧ y ∈ bobS i₁) ∨ (x ∈ aliceS i₂ ∧ y ∈ bobS i₂)) :
    RectangleDag R (Fintype.card V) where
  aliceSet idx := aliceS ((rankedEquiv rank).symm idx)
  bobSet idx := bobS ((rankedEquiv rank).symm idx)
  root := rankedEquiv rank root
  rootUniv x y := by simpa using hroot x y
  step idx := by
    set v := (rankedEquiv rank).symm idx
    have hv : rankedEquiv rank v = idx := (rankedEquiv rank).apply_symm_apply idx
    rcases hstep v with ⟨o, ho⟩ | ⟨i₁, i₂, hr₁, hr₂, hi⟩
    · exact .inl ⟨o, ho⟩
    · refine .inr ⟨⟨(rankedEquiv rank i₁).val, hv ▸ rankedEquiv_lt_of_rank_lt rank hr₁⟩,
        ⟨(rankedEquiv rank i₂).val, hv ▸ rankedEquiv_lt_of_rank_lt rank hr₂⟩, fun x y h => ?_⟩
      simpa using hi x y h

end RankedDag

/-! ### Expanding `DagProtocol` into a binary `TriangleDag` -/

section ExpandDagProtocol

variable {X Y Z O : Type*}

private inductive ProtoPos : Protocol X Y Z → Type _
  | here (p : Protocol X Y Z) : ProtoPos p
  | left {send : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₀ → ProtoPos (.alice send p₀ p₁)
  | right {send : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₁ → ProtoPos (.alice send p₀ p₁)
  | leftB {send : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₀ → ProtoPos (.bob send p₀ p₁)
  | rightB {send : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₁ → ProtoPos (.bob send p₀ p₁)

private def protoPosEquivOutput (z : Z) :
    ProtoPos (Protocol.output (X := X) (Y := Y) z) ≃ Unit where
  toFun _ := ()
  invFun _ := .here (.output z)
  left_inv u := by
    cases u
    rfl
  right_inv _ := rfl

private def protoPosEquivAlice (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    ProtoPos (.alice s p₀ p₁) ≃ Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁ where
  toFun
    | .here _ => .inl ()
    | .left u => .inr (.inl u)
    | .right u => .inr (.inr u)
  invFun
    | .inl () => .here (.alice s p₀ p₁)
    | .inr (.inl u) => .left u
    | .inr (.inr u) => .right u
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with ⟨⟩ | (u | u) <;> rfl

private def protoPosEquivBob (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    ProtoPos (.bob s p₀ p₁) ≃ Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁ where
  toFun
    | .here _ => .inl ()
    | .leftB u => .inr (.inl u)
    | .rightB u => .inr (.inr u)
  invFun
    | .inl () => .here (.bob s p₀ p₁)
    | .inr (.inl u) => .leftB u
    | .inr (.inr u) => .rightB u
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with ⟨⟩ | (u | u) <;> rfl

private noncomputable instance instFintypeProtoPos :
    (p : Protocol X Y Z) → Fintype (ProtoPos p)
  | .output z => Fintype.ofEquiv Unit (protoPosEquivOutput z).symm
  | .alice s p₀ p₁ =>
    letI := instFintypeProtoPos p₀
    letI := instFintypeProtoPos p₁
    Fintype.ofEquiv (Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁) (protoPosEquivAlice s p₀ p₁).symm
  | .bob s p₀ p₁ =>
    letI := instFintypeProtoPos p₀
    letI := instFintypeProtoPos p₁
    Fintype.ofEquiv (Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁) (protoPosEquivBob s p₀ p₁).symm

private theorem card_protoPos_le (p : Protocol X Y Z) :
    Fintype.card (ProtoPos p) ≤ 2 * p.leafCount - 1 := by
  classical
  induction p with
  | output z =>
    rw [Fintype.card_congr (protoPosEquivOutput z)]
    simp [Protocol.leafCount]
  | alice s p₀ p₁ ih₀ ih₁ =>
    rw [Fintype.card_congr (protoPosEquivAlice s p₀ p₁)]
    simp only [Fintype.card_sum, Fintype.card_unit, Protocol.leafCount_alice]
    have h0 := p₀.leafCount_pos
    have h1 := p₁.leafCount_pos
    omega
  | bob s p₀ p₁ ih₀ ih₁ =>
    rw [Fintype.card_congr (protoPosEquivBob s p₀ p₁)]
    simp only [Fintype.card_sum, Fintype.card_unit, Protocol.leafCount_bob]
    have h0 := p₀.leafCount_pos
    have h1 := p₁.leafCount_pos
    omega

/-- The subprotocol and accumulated Alice/Bob rectangle at a position inside a tree protocol. -/
private structure ProtoSub (X Y Z : Type*) where
  proto : Protocol X Y Z
  alice : Set X
  bob : Set Y

private def protoSub : {p : Protocol X Y Z} → ProtoPos p → ProtoSub X Y Z
  | p, .here _ => ⟨p, Set.univ, Set.univ⟩
  | .alice send _ _, .left u =>
    { protoSub u with alice := {x | send x = false} ∩ (protoSub u).alice }
  | .alice send _ _, .right u =>
    { protoSub u with alice := {x | send x = true} ∩ (protoSub u).alice }
  | .bob send _ _, .leftB u =>
    { protoSub u with bob := {y | send y = false} ∩ (protoSub u).bob }
  | .bob send _ _, .rightB u =>
    { protoSub u with bob := {y | send y = true} ∩ (protoSub u).bob }

private def protoLeaf : {p : Protocol X Y Z} → ProtoPos p → Fin p.leafCount
  | .output _, .here _ => ⟨0, Nat.zero_lt_one⟩
  | .alice _ p₀ _, .here _ => Fin.castAdd _ ⟨0, p₀.leafCount_pos⟩
  | .bob _ p₀ _, .here _ => Fin.castAdd _ ⟨0, p₀.leafCount_pos⟩
  | .alice _ _ p₁, .left u => Fin.castAdd p₁.leafCount (protoLeaf u)
  | .alice _ p₀ _, .right u => Fin.natAdd p₀.leafCount (protoLeaf u)
  | .bob _ _ p₁, .leftB u => Fin.castAdd p₁.leafCount (protoLeaf u)
  | .bob _ p₀ _, .rightB u => Fin.natAdd p₀.leafCount (protoLeaf u)

private theorem protoSub_eq_leafRect :
    ∀ {p : Protocol X Y Z} (u : ProtoPos p) {z : Z}, (protoSub u).proto = .output z →
      p.leafOutput (protoLeaf u) = z ∧
        (protoSub u).alice = p.leafAlice (protoLeaf u) ∧
        (protoSub u).bob = p.leafBob (protoLeaf u)
  | .output w, .here _, z, hq => by
    simp only [protoSub, Protocol.output.injEq] at hq
    simp [protoSub, Protocol.leafOutput, Protocol.leafAlice, Protocol.leafBob, hq]
  | .alice _ _ _, .here _, _, hq => by simp [protoSub] at hq
  | .bob _ _ _, .here _, _, hq => by simp [protoSub] at hq
  | .alice s p₀ p₁, .left u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf, Protocol.leafOutput_alice_castAdd]
      exact ho
    · simp only [protoSub, protoLeaf, Protocol.leafAlice_alice_castAdd, ha]
    · simp only [protoSub, protoLeaf, Protocol.leafBob_alice_castAdd, hb]
  | .alice s p₀ p₁, .right u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf, Protocol.leafOutput_alice_natAdd]
      exact ho
    · simp only [protoSub, protoLeaf, Protocol.leafAlice_alice_natAdd, ha]
    · simp only [protoSub, protoLeaf, Protocol.leafBob_alice_natAdd, hb]
  | .bob s p₀ p₁, .leftB u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf, Protocol.leafOutput_bob_castAdd]
      exact ho
    · simp only [protoSub, protoLeaf, Protocol.leafAlice_bob_castAdd, ha]
    · simp only [protoSub, protoLeaf, Protocol.leafBob_bob_castAdd, hb]
  | .bob s p₀ p₁, .rightB u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf, Protocol.leafOutput_bob_natAdd]
      exact ho
    · simp only [protoSub, protoLeaf, Protocol.leafAlice_bob_natAdd, ha]
    · simp only [protoSub, protoLeaf, Protocol.leafBob_bob_natAdd, hb]

private theorem protoStep_alice_here (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    ∃ u₀ u₁ : ProtoPos (.alice s p₀ p₁),
      (protoSub u₀).proto.leafCount < (protoSub (.here (.alice s p₀ p₁))).proto.leafCount ∧
      (protoSub u₁).proto.leafCount < (protoSub (.here (.alice s p₀ p₁))).proto.leafCount ∧
      (∀ x ∈ (protoSub (.here (.alice s p₀ p₁))).alice,
        ∀ y ∈ (protoSub (.here (.alice s p₀ p₁))).bob,
          (x ∈ (protoSub u₀).alice ∧ y ∈ (protoSub u₀).bob) ∨
            (x ∈ (protoSub u₁).alice ∧ y ∈ (protoSub u₁).bob)) := by
  refine ⟨.left (.here p₀), .right (.here p₁), ?_, ?_, ?_⟩
  · simp only [protoSub, Protocol.leafCount_alice]
    have := p₁.leafCount_pos
    omega
  · simp only [protoSub, Protocol.leafCount_alice]
    have := p₀.leafCount_pos
    omega
  · intro x _ y _
    cases hs : s x
    · exact .inl ⟨⟨hs, trivial⟩, trivial⟩
    · exact .inr ⟨⟨hs, trivial⟩, trivial⟩

private theorem protoStep_bob_here (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    ∃ u₀ u₁ : ProtoPos (.bob s p₀ p₁),
      (protoSub u₀).proto.leafCount < (protoSub (.here (.bob s p₀ p₁))).proto.leafCount ∧
      (protoSub u₁).proto.leafCount < (protoSub (.here (.bob s p₀ p₁))).proto.leafCount ∧
      (∀ x ∈ (protoSub (.here (.bob s p₀ p₁))).alice,
        ∀ y ∈ (protoSub (.here (.bob s p₀ p₁))).bob,
          (x ∈ (protoSub u₀).alice ∧ y ∈ (protoSub u₀).bob) ∨
            (x ∈ (protoSub u₁).alice ∧ y ∈ (protoSub u₁).bob)) := by
  refine ⟨.leftB (.here p₀), .rightB (.here p₁), ?_, ?_, ?_⟩
  · simp only [protoSub, Protocol.leafCount_bob]
    have := p₁.leafCount_pos
    omega
  · simp only [protoSub, Protocol.leafCount_bob]
    have := p₀.leafCount_pos
    omega
  · intro x _ y _
    cases hs : s y
    · exact .inl ⟨trivial, ⟨hs, trivial⟩⟩
    · exact .inr ⟨trivial, ⟨hs, trivial⟩⟩

private theorem protoStep :
    ∀ {p : Protocol X Y Z} (u : ProtoPos p),
      (∃ z : Z, (protoSub u).proto = .output z) ∨
      ∃ u₀ u₁ : ProtoPos p,
        (protoSub u₀).proto.leafCount < (protoSub u).proto.leafCount ∧
        (protoSub u₁).proto.leafCount < (protoSub u).proto.leafCount ∧
        (∀ x ∈ (protoSub u).alice, ∀ y ∈ (protoSub u).bob,
          (x ∈ (protoSub u₀).alice ∧ y ∈ (protoSub u₀).bob) ∨
            (x ∈ (protoSub u₁).alice ∧ y ∈ (protoSub u₁).bob))
  | .output z, .here _ => .inl ⟨z, rfl⟩
  | .alice s p₀ p₁, .here _ => .inr (protoStep_alice_here s p₀ p₁)
  | .bob s p₀ p₁, .here _ => .inr (protoStep_bob_here s p₀ p₁)
  | .alice s p₀ p₁, .left u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.left u₀, .left u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx.2 y hy with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨⟨hx.1, h0a⟩, h0b⟩
        · exact .inr ⟨⟨hx.1, h1a⟩, h1b⟩⟩
  | .alice s p₀ p₁, .right u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.right u₀, .right u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx.2 y hy with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨⟨hx.1, h0a⟩, h0b⟩
        · exact .inr ⟨⟨hx.1, h1a⟩, h1b⟩⟩
  | .bob s p₀ p₁, .leftB u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.leftB u₀, .leftB u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx y hy.2 with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨h0a, ⟨hy.1, h0b⟩⟩
        · exact .inr ⟨h1a, ⟨hy.1, h1b⟩⟩⟩
  | .bob s p₀ p₁, .rightB u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.rightB u₀, .rightB u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx y hy.2 with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨h0a, ⟨hy.1, h0b⟩⟩
        · exact .inr ⟨h1a, ⟨hy.1, h1b⟩⟩⟩

private theorem protoSub_leafCount_le :
    ∀ {p : Protocol X Y Z} (u : ProtoPos p), (protoSub u).proto.leafCount ≤ p.leafCount
  | _, .here _ => le_rfl
  | .alice _ _ _, .left u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])
  | .alice _ _ _, .right u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])
  | .bob _ _ _, .leftB u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])
  | .bob _ _ _, .rightB u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])

variable {k : ℕ}

private def dagTarget (P : DagProtocol X Y O k)
    (j : Fin k) (ℓ : Fin (P.step j).leafCount) : Fin k :=
  match (P.step j).leafOutput ℓ with
  | some (.inl i) => ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
  | _ => j

private theorem dagTarget_lt (P : DagProtocol X Y O k)
    {j : Fin k} {ℓ : Fin (P.step j).leafCount} {i : Fin j.val}
    (h : (P.step j).leafOutput ℓ = some (.inl i)) :
    (dagTarget P j ℓ).val < j.val := by
  simp [dagTarget, h, i.isLt]

private inductive DagExpandV (P : DagProtocol X Y O k) (j₀ : Fin k) : Type _
  | rootNode (u : ProtoPos (P.step j₀))
  | edgeNode (j : Fin k) (ℓ : Fin (P.step j).leafCount)
      (u : ProtoPos (P.step (dagTarget P j ℓ)))

private def dagExpandVEquiv (P : DagProtocol X Y O k) (j₀ : Fin k) :
    DagExpandV P j₀ ≃
      ProtoPos (P.step j₀) ⊕
        Σ (j : Fin k) (ℓ : Fin (P.step j).leafCount), ProtoPos (P.step (dagTarget P j ℓ)) where
  toFun
    | .rootNode u => .inl u
    | .edgeNode j ℓ u => .inr ⟨j, ℓ, u⟩
  invFun
    | .inl u => .rootNode u
    | .inr ⟨j, ℓ, u⟩ => .edgeNode j ℓ u
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with u | ⟨j, ℓ, u⟩ <;> rfl

private noncomputable instance instFintypeDagExpandV
    (P : DagProtocol X Y O k) (j₀ : Fin k) : Fintype (DagExpandV P j₀) :=
  Fintype.ofEquiv _ (dagExpandVEquiv P j₀).symm

private def dagExpandRank (P : DagProtocol X Y O k) (j₀ : Fin k) (M : ℕ) :
    DagExpandV P j₀ → ℕ
  | .rootNode u => k * M + (protoSub u).proto.leafCount
  | .edgeNode j _ u => j.val * M + (protoSub u).proto.leafCount

private def dagExpandSetA (P : DagProtocol X Y O k) (j₀ : Fin k) :
    DagExpandV P j₀ → Set X
  | .rootNode u => (protoSub u).alice
  | .edgeNode j ℓ u => match (P.step j).leafOutput ℓ with
    | some (.inl _) => (P.step j).leafAlice ℓ ∩ (protoSub u).alice
    | _ => ∅

private def dagExpandSetB (P : DagProtocol X Y O k) (j₀ : Fin k) :
    DagExpandV P j₀ → Set Y
  | .rootNode u => (protoSub u).bob
  | .edgeNode j ℓ u => match (P.step j).leafOutput ℓ with
    | some (.inl _) => (P.step j).leafBob ℓ ∩ (protoSub u).bob
    | _ => ∅

private theorem mul_add_lt_of_lt_of_succ_le {a b c d M : ℕ}
    (ha : a < M) (hbc : b + 1 ≤ c) (hd : 0 < d) : b * M + a < c * M + d := by
  calc b * M + a < b * M + M := Nat.add_lt_add_left ha _
    _ = (b + 1) * M := by ring
    _ ≤ c * M := Nat.mul_le_mul_right M hbc
    _ < c * M + d := Nat.lt_add_of_pos_right hd

/-- The ranked rectangle-DAG local validity condition at a vertex `v` of `DagExpandV P j₀`. -/
private def DagExpandStep (P : DagProtocol X Y O k) (R : X → Y → O → Prop)
    (j₀ : Fin k) (t : ℕ) (v : DagExpandV P j₀) : Prop :=
  (∃ o : O, ∀ x y, x ∈ dagExpandSetA P j₀ v ∧ y ∈ dagExpandSetB P j₀ v → R x y o) ∨
    ∃ i₁ i₂ : DagExpandV P j₀,
      dagExpandRank P j₀ (2 ^ (t + 1)) i₁ < dagExpandRank P j₀ (2 ^ (t + 1)) v ∧
      dagExpandRank P j₀ (2 ^ (t + 1)) i₂ < dagExpandRank P j₀ (2 ^ (t + 1)) v ∧
      ∀ x y, x ∈ dagExpandSetA P j₀ v ∧ y ∈ dagExpandSetB P j₀ v →
        (x ∈ dagExpandSetA P j₀ i₁ ∧ y ∈ dagExpandSetB P j₀ i₁) ∨
          (x ∈ dagExpandSetA P j₀ i₂ ∧ y ∈ dagExpandSetB P j₀ i₂)

private theorem dagExpand_step_rootNode [Nonempty O] {t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop} {j₀ : Fin k}
    (hroot : P.root = .inl j₀) (hP : P.Solves R Set.univ Set.univ)
    (hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)),
      (protoSub u).proto.leafCount < 2 ^ (t + 1))
    (u : ProtoPos (P.step j₀)) :
    DagExpandStep P R j₀ t (.rootNode u) := by
  let o₀ : O := Classical.arbitrary O
  let M : ℕ := 2 ^ (t + 1)
  rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
  -- Leaf of the root tree protocol: check consistency or transition to an edge node.
  · obtain ⟨hout, ha, hb⟩ := protoSub_eq_leafRect u hz
    cases z with
    | none =>
      refine .inl ⟨o₀, fun x y ⟨hx, hy⟩ => ?_⟩
      dsimp only [dagExpandSetA, dagExpandSetB] at hx hy
      rw [ha] at hx
      rw [hb] at hy
      have hrun : (P.step j₀).run x y = none := by
        rw [Protocol.run_eq_leafOutput hx hy, hout]
      have hcons := hP.1 x trivial y trivial
      simp only [DagProtocol.Consistent, hroot] at hcons
      exact absurd hrun hcons
    | some s =>
      cases s with
      | inr o =>
        refine .inl ⟨o, fun x y ⟨hx, hy⟩ => ?_⟩
        dsimp only [dagExpandSetA, dagExpandSetB] at hx hy
        rw [ha] at hx
        rw [hb] at hy
        have hrun : (P.step j₀).run x y = some (.inr o) := by
          rw [Protocol.run_eq_leafOutput hx hy, hout]
        simpa [DagProtocol.Consistent] using hP.2 j₀ x trivial y trivial (.inr o) hrun
      | inl i =>
        let ℓ₀ := protoLeaf u
        let w : DagExpandV P j₀ := .edgeNode j₀ ℓ₀ (.here (P.step (dagTarget P j₀ ℓ₀)))
        have hrank : dagExpandRank P j₀ M w < dagExpandRank P j₀ M (.rootNode u) :=
          mul_add_lt_of_lt_of_succ_le (hleaf_lt (dagTarget P j₀ ℓ₀) (.here _)) j₀.isLt
            (protoSub u).proto.leafCount_pos
        refine .inr ⟨w, w, hrank, hrank, fun x y ⟨hx, hy⟩ => ?_⟩
        dsimp only [dagExpandSetA, dagExpandSetB] at hx hy
        rw [ha] at hx
        rw [hb] at hy
        refine .inl ⟨?_, ?_⟩
        · dsimp only [w, dagExpandSetA]
          rw [hout]
          exact ⟨hx, trivial⟩
        · dsimp only [w, dagExpandSetB]
          rw [hout]
          exact ⟨hy, trivial⟩
  -- Internal node of the root tree protocol: cover by its two children.
  · exact .inr ⟨.rootNode u₀, .rootNode u₁, Nat.add_lt_add_left hl₀ _, Nat.add_lt_add_left hl₁ _,
      fun x y ⟨hx, hy⟩ => hcov x hx y hy⟩

private theorem dagExpand_edge_leaf [Nonempty O] {t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop} {j₀ j : Fin k}
    {ℓ : Fin (P.step j).leafCount} {i : Fin j.val}
    (hP : P.Solves R Set.univ Set.univ)
    (hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)),
      (protoSub u).proto.leafCount < 2 ^ (t + 1))
    (hℓ : (P.step j).leafOutput ℓ = some (.inl i))
    (u : ProtoPos (P.step (dagTarget P j ℓ))) {z : Option (Fin (dagTarget P j ℓ).val ⊕ O)}
    (hz : (protoSub u).proto = .output z) :
    DagExpandStep P R j₀ t (.edgeNode j ℓ u) := by
  let o₀ : O := Classical.arbitrary O
  let M : ℕ := 2 ^ (t + 1)
  let i' : Fin k := dagTarget P j ℓ
  obtain ⟨hout, ha, hb⟩ := protoSub_eq_leafRect u hz
  -- Extract leaf membership for both the incoming edge `(j, ℓ)` and the target protocol `i'`.
  have extractRun : ∀ x y, x ∈ dagExpandSetA P j₀ (.edgeNode j ℓ u) ∧
      y ∈ dagExpandSetB P j₀ (.edgeNode j ℓ u) →
      (x ∈ (P.step j).leafAlice ℓ ∧ x ∈ (P.step i').leafAlice (protoLeaf u)) ∧
      (y ∈ (P.step j).leafBob ℓ ∧ y ∈ (P.step i').leafBob (protoLeaf u)) := by
    rintro x y ⟨hx, hy⟩
    simp only [dagExpandSetA, dagExpandSetB, hℓ] at hx hy
    rw [ha] at hx
    rw [hb] at hy
    exact ⟨hx, hy⟩
  cases z with
  | none =>
    refine .inl ⟨o₀, fun x y h => ?_⟩
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := extractRun x y h
    have hrunj : (P.step j).run x y = some (.inl i) := by
      rw [Protocol.run_eq_leafOutput hx1 hy1, hℓ]
    have hcons : P.Consistent R (.inl (Fin.castLE j.isLt.le i)) x y := by
      simpa [DagProtocol.node] using hP.2 j x trivial y trivial (.inl i) hrunj
    have hieq : Fin.castLE j.isLt.le i = i' := by
      ext
      simp [i', dagTarget, hℓ]
    rw [hieq, DagProtocol.consistent_inl] at hcons
    have hruni : (P.step i').run x y = none := by
      rw [Protocol.run_eq_leafOutput hx2 hy2, hout]
    exact absurd hruni hcons
  | some s =>
    cases s with
    | inr o =>
      refine .inl ⟨o, fun x y h => ?_⟩
      obtain ⟨⟨_, hx2⟩, ⟨_, hy2⟩⟩ := extractRun x y h
      have hruni : (P.step i').run x y = some (.inr o) := by
        rw [Protocol.run_eq_leafOutput hx2 hy2, hout]
      simpa [DagProtocol.Consistent] using hP.2 i' x trivial y trivial (.inr o) hruni
    | inl i₂ =>
      let ℓ' := protoLeaf u
      let w : DagExpandV P j₀ := .edgeNode i' ℓ' (.here (P.step (dagTarget P i' ℓ')))
      have hrank : dagExpandRank P j₀ M w < dagExpandRank P j₀ M (.edgeNode j ℓ u) :=
        mul_add_lt_of_lt_of_succ_le (hleaf_lt (dagTarget P i' ℓ') (.here _)) (dagTarget_lt P hℓ)
          (protoSub u).proto.leafCount_pos
      refine .inr ⟨w, w, hrank, hrank, fun x y h => ?_⟩
      obtain ⟨⟨_, hx2⟩, ⟨_, hy2⟩⟩ := extractRun x y h
      refine .inl ⟨?_, ?_⟩
      · dsimp only [w, dagExpandSetA]
        rw [hout]
        exact ⟨hx2, trivial⟩
      · dsimp only [w, dagExpandSetB]
        rw [hout]
        exact ⟨hy2, trivial⟩

private theorem dagExpand_step_edgeNode [Nonempty O] {t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop} {j₀ : Fin k}
    (hP : P.Solves R Set.univ Set.univ)
    (hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)),
      (protoSub u).proto.leafCount < 2 ^ (t + 1))
    (j : Fin k) (ℓ : Fin (P.step j).leafCount) (u : ProtoPos (P.step (dagTarget P j ℓ))) :
    DagExpandStep P R j₀ t (.edgeNode j ℓ u) := by
  let o₀ : O := Classical.arbitrary O
  cases hℓ : (P.step j).leafOutput ℓ with
  | none =>
    exact .inl ⟨o₀, fun x y ⟨hx, _⟩ => by simp [dagExpandSetA, hℓ] at hx⟩
  | some sℓ =>
    cases sℓ with
    | inr o =>
      exact .inl ⟨o₀, fun x y ⟨hx, _⟩ => by simp [dagExpandSetA, hℓ] at hx⟩
    | inl i =>
      rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
      · exact dagExpand_edge_leaf hP hleaf_lt hℓ u hz
      · refine .inr ⟨.edgeNode j ℓ u₀, .edgeNode j ℓ u₁, Nat.add_lt_add_left hl₀ _,
          Nat.add_lt_add_left hl₁ _, fun x y ⟨hx, hy⟩ => ?_⟩
        simp only [dagExpandSetA, dagExpandSetB, hℓ] at hx hy
        rcases hcov x hx.2 y hy.2 with h0 | h1
        · exact .inl ⟨by simpa [dagExpandSetA, hℓ] using ⟨hx.1, h0.1⟩,
            by simpa [dagExpandSetB, hℓ] using ⟨hy.1, h0.2⟩⟩
        · exact .inr ⟨by simpa [dagExpandSetA, hℓ] using ⟨hx.1, h1.1⟩,
            by simpa [dagExpandSetB, hℓ] using ⟨hy.1, h1.2⟩⟩

private theorem card_dagExpandV_le {t : ℕ}
    (P : DagProtocol X Y O k) (j₀ : Fin k) (ht : P.depth ≤ t) :
    Fintype.card (DagExpandV P j₀) ≤ (k * 2 ^ t + 1) * 2 ^ (t + 1) := by
  rw [Fintype.card_congr (dagExpandVEquiv P j₀), Fintype.card_sum, Fintype.card_sigma]
  have hcard_l : ∀ j : Fin k, (P.step j).leafCount ≤ 2 ^ t := fun j =>
    (P.step j).leafCount_le_two_pow_depth.trans
      (Nat.pow_le_pow_right (by decide) ((P.depth_step_le j).trans ht))
  have hcard_p : ∀ j : Fin k, Fintype.card (ProtoPos (P.step j)) ≤ 2 ^ (t + 1) := fun j => by
    refine (card_protoPos_le (P.step j)).trans ((Nat.sub_le _ 1).trans ?_)
    rw [pow_succ, mul_comm (2 ^ t) 2]
    exact Nat.mul_le_mul_left 2 (hcard_l j)
  have hsum : (∑ j : Fin k, Fintype.card
      (Σ ℓ : Fin (P.step j).leafCount, ProtoPos (P.step (dagTarget P j ℓ)))) ≤
      k * (2 ^ t * 2 ^ (t + 1)) := by
    calc (∑ j : Fin k, Fintype.card
            (Σ ℓ : Fin (P.step j).leafCount, ProtoPos (P.step (dagTarget P j ℓ))))
        = ∑ j : Fin k, ∑ ℓ : Fin (P.step j).leafCount,
            Fintype.card (ProtoPos (P.step (dagTarget P j ℓ))) := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ j : Fin k, ∑ _ℓ : Fin (P.step j).leafCount, 2 ^ (t + 1) := by
          gcongr with j _ ℓ
          exact hcard_p _
      _ ≤ ∑ _j : Fin k, 2 ^ t * 2 ^ (t + 1) := by
          gcongr with j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hcard_l j)
      _ = k * (2 ^ t * 2 ^ (t + 1)) := by
          simp [Finset.sum_const]
  calc Fintype.card (ProtoPos (P.step j₀)) + _
      ≤ 2 ^ (t + 1) + k * (2 ^ t * 2 ^ (t + 1)) := Nat.add_le_add (hcard_p j₀) hsum
    _ = (k * 2 ^ t + 1) * 2 ^ (t + 1) := by ring

end ExpandDagProtocol

/-- Expand a `DagProtocol` with `k` inner nodes and depth at most `t` solving `R` on
`Set.univ × Set.univ` into a binary `TriangleDag` of size at most
`(k * 2 ^ t + 1) * 2 ^ (t + 1)`. -/
theorem DagProtocol.Solves.exists_triangleDag {X Y O : Type*} [Nonempty O] {k t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop}
    (hP : P.Solves R Set.univ Set.univ) (ht : P.depth ≤ t) :
    ∃ (s : ℕ) (_ : TriangleDag R s), s ≤ (k * 2 ^ t + 1) * 2 ^ (t + 1) := by
  classical
  cases hroot : P.root with
  | inr o =>
    -- Constant output root: a 1-node triangle-DAG suffices.
    refine ⟨1, ⟨fun _ _ => 0, fun _ _ => 1, 0, fun _ _ => by omega, fun v => ?_⟩, ?_⟩
    · refine .inl ⟨o, fun x y _ => ?_⟩
      simpa [DagProtocol.Consistent, hroot] using hP.1 x trivial y trivial
    · have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      exact this.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | inl j₀ =>
    -- Inner root node: expand all tree-protocol positions and sort by `dagExpandRank`.
    have hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)),
        (protoSub u).proto.leafCount < 2 ^ (t + 1) := by
      intro j u
      have h1 := protoSub_leafCount_le u
      have h2 := (P.step j).leafCount_le_two_pow_depth
      have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((P.depth_step_le j).trans ht)
      have h4 : 2 ^ t < 2 ^ (t + 1) := by
        rw [pow_succ]
        exact lt_mul_of_one_lt_right (by positivity) (by decide)
      omega
    have hstep : ∀ v : DagExpandV P j₀, DagExpandStep P R j₀ t v := fun v => by
      cases v with
      | rootNode u => exact dagExpand_step_rootNode hroot hP hleaf_lt u
      | edgeNode j ℓ u => exact dagExpand_step_edgeNode hP hleaf_lt j ℓ u
    let RD : RectangleDag R (Fintype.card (DagExpandV P j₀)) :=
      RectangleDag.ofRanked (dagExpandRank P j₀ (2 ^ (t + 1))) (dagExpandSetA P j₀)
        (dagExpandSetB P j₀) (.rootNode (.here (P.step j₀))) (fun _ _ => ⟨trivial, trivial⟩) hstep
    exact ⟨Fintype.card (DagExpandV P j₀), RD.toTriangleDag, card_dagExpandV_le P j₀ ht⟩

end Cslib.Communication.Lifting
