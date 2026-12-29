/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TwoAffineSelectors
public import CslibFrontier.Logics.FirstOrder.Polarity
public import CslibFrontier.Logics.SecondOrder.Horn.FiniteIteration
public import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.CliqueLowerBound
public import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.Counting
public import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.Spec

/-!
# Tests: Negation-bounded SO∃-Horn k-Clique lower bound

Concrete module-encapsulated checks (ordinary `public import`, no `import all`) covering:

* `Cslib.Logic.ESO.Horn.Sentence.iterate_consequence_bot_eq_leastModel` and
  `not_realize_iff_goalFires_iterate` on a 3-vertex reachability sentence (both path graph and
  edgeless graph);
* `Cslib.Logic.FO.IsPositiveIn` holding on positive formulas and failing on negated edge atoms;
* a concrete `EPosSentence` (`hasEdge`) detecting an edge on `Fin 2`, verifying `DerivesGoal` on
  `⊤` vs `⊥`, `mem_sizedGraph_Clique_iff`, and 1-stage `evalNegBits` flipping bit `0`;
* both the sharp-overlap (`card = 1`) witness and a multi-block (`|I| = 3`) cross-block
  phantom-triangle witness at `p = 3, s = 3, h = 3` preserving boundary coverage of
  `Cslib.TwoAffineSelectors` after retiring its temporary client;
* concrete specializations of `boundedTargetStmt_negBudget`, `boundedTargetStmt_of_le_negBudget`,
  and `boundedTargetStmt_of_eventually_le_negBudget` to `b = 0`, `b(v) = Nat.log 2 v`, and the
  non-trivial `EPosSentence` `hasEdge`, plus `cliqueFree_colorGraph`.
-/

public section

namespace CslibFrontierTests.NegationBoundedHorn

open FirstOrder Language Cslib.Logic Cslib.Logic.ESO.Horn
open Cslib.Logic.ESO.Horn.NegationBounded Cslib.ForMathlib.SimpleGraph Cslib.TwoAffineSelectors

/-! ### 1. Finite Kleene iteration (`FiniteIteration.lean`) -/

/-- Unary relation signature for `reachMax`. -/
abbrev reachArity : Unit → ℕ := fun _ => 1

/-- Reachability SO∃-Horn sentence over `GraphStageLang`:
`x = 0 → R(x)`, `adj(x, y) ∧ R(x) → R(y)`, `x = max ∧ R(x) → ⊥`. -/
@[expose]
noncomputable def reachMax : ESO.Horn.Sentence GraphStageLang where
  Var := Unit
  arity := reachArity
  clauses :=
    [ { width := 1
        guard := Term.equal (.var 0) (FO.Ordered.zero _)
        body := []
        head := some ⟨(), ![0]⟩ },
      { width := 2
        guard := Relations.formula₂ adjSym (.var 0) (.var 1)
        body := [⟨(), ![0]⟩]
        head := some ⟨(), ![1]⟩ },
      { width := 1
        guard := Term.equal (.var 0) (FO.Ordered.max _)
        body := [⟨(), ![0]⟩]
        head := none } ]

/-- On `Fin 3`, `reachMax` has `1 * 3 ^ 1 = 3` ground atoms. -/
example :
    let _ : Fintype reachMax.Var := inferInstanceAs (Fintype Unit)
    reachMax.groundAtomCount (Fintype.card (Fin 3)) = 3 := by
  intro _
  simp only [Sentence.groundAtomCount, reachMax, reachArity, Fintype.card_fin, pow_one]
  rfl

/-- The path graph `0 - 1 - 2` on `Fin 3`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- On `path3`, iterating `reachMax.consequence` `3` times equals `reachMax.leastModel`, and a
goal clause fires on that iterate. -/
example :
    let _ : Fact (2 ≤ 3) := ⟨by decide⟩
    let _ : Fintype reachMax.Var := inferInstanceAs (Fintype Unit)
    let _ : GraphStageLang.Structure (Fin 3) :=
      stageStructure path3 ⟨2, by decide⟩ 0 (fun _ => false)
    ((reachMax.consequence (Fin 3))^[reachMax.groundAtomCount (Fintype.card (Fin 3))]) ⊥ =
      reachMax.leastModel (Fin 3) ∧
    reachMax.GoalFires (Fin 3)
      (((reachMax.consequence (Fin 3))^[reachMax.groundAtomCount (Fintype.card (Fin 3))]) ⊥) := by
  intro _ _ _
  refine ⟨reachMax.iterate_consequence_bot_eq_leastModel, ?_⟩
  rw [← Sentence.not_realize_iff_goalFires_iterate]
  rintro ⟨R, hR⟩
  have hc0 := hR _ List.mem_cons_self
  have hc1 := hR _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc2 := hR _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h0 : ![(0 : Fin 3)] ∈ R () := by
    have h := hc0 ![(0 : Fin 3)] rfl (fun _ ha => nomatch ha)
    change (![(0 : Fin 3)] ∘ ![0]) ∈ R () at h
    rwa [show ![(0 : Fin 3)] ∘ ![0] = ![(0 : Fin 3)] from
      funext fun j => by fin_cases j; rfl] at h
  have h1 : ![(1 : Fin 3)] ∈ R () := by
    have h := hc1 ![(0 : Fin 3), (1 : Fin 3)] (Or.inl ⟨rfl, rfl⟩) (by
      refine List.forall_mem_singleton.mpr ?_
      change (![(0 : Fin 3), (1 : Fin 3)] ∘ ![0]) ∈ R ()
      rwa [show ![(0 : Fin 3), (1 : Fin 3)] ∘ ![0] = ![(0 : Fin 3)] from
        funext fun j => by fin_cases j; rfl])
    change (![(0 : Fin 3), (1 : Fin 3)] ∘ ![1]) ∈ R () at h
    rwa [show ![(0 : Fin 3), (1 : Fin 3)] ∘ ![1] = ![(1 : Fin 3)] from
      funext fun j => by fin_cases j; rfl] at h
  have h2 : ![(2 : Fin 3)] ∈ R () := by
    have h := hc1 ![(1 : Fin 3), (2 : Fin 3)] (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by
      refine List.forall_mem_singleton.mpr ?_
      change (![(1 : Fin 3), (2 : Fin 3)] ∘ ![0]) ∈ R ()
      rwa [show ![(1 : Fin 3), (2 : Fin 3)] ∘ ![0] = ![(1 : Fin 3)] from
        funext fun j => by fin_cases j; rfl])
    change (![(1 : Fin 3), (2 : Fin 3)] ∘ ![1]) ∈ R () at h
    rwa [show ![(1 : Fin 3), (2 : Fin 3)] ∘ ![1] = ![(2 : Fin 3)] from
      funext fun j => by fin_cases j; rfl] at h
  exact hc2 ![(2 : Fin 3)] rfl (by
    refine List.forall_mem_singleton.mpr ?_
    change (![(2 : Fin 3)] ∘ ![0]) ∈ R ()
    rwa [show ![(2 : Fin 3)] ∘ ![0] = ![(2 : Fin 3)] from funext fun j => by fin_cases j; rfl])

/-- On the edgeless graph `⊥ : SimpleGraph (Fin 3)`, `reachMax` holds and no goal clause fires
at the 3rd Kleene iterate. -/
example :
    let _ : Fact (2 ≤ 3) := ⟨by decide⟩
    let _ : Fintype reachMax.Var := inferInstanceAs (Fintype Unit)
    let _ : GraphStageLang.Structure (Fin 3) :=
      stageStructure (⊥ : SimpleGraph (Fin 3)) ⟨2, by decide⟩ 0 (fun _ => false)
    ¬ reachMax.GoalFires (Fin 3)
      (((reachMax.consequence (Fin 3))^[reachMax.groundAtomCount (Fintype.card (Fin 3))]) ⊥) := by
  intro _ _ _
  rw [← Sentence.not_realize_iff_goalFires_iterate, not_not]
  refine ⟨fun _ => {x | ∀ i, x i = 0}, fun C hC w hguard hbody => ?_⟩
  rcases List.mem_cons.mp hC with rfl | hC
  · intro i; fin_cases i; exact hguard
  · rcases List.mem_cons.mp hC with rfl | hC
    · exact False.elim hguard
    · rcases List.mem_singleton.mp hC with rfl
      have h0 : w 0 = 0 := hbody ⟨(), ![0]⟩ List.mem_cons_self ⟨0, Nat.zero_lt_one⟩
      have h2 : w 0 = 2 := hguard
      exact absurd (h0.symm.trans h2) (by decide)

/-! ### 2. Base-language syntactic polarity (`FO.Polarity`) -/

/-- Positive edge conjunction `adj(x, y) ⊓ ∼(x = y)` satisfies `IsPositiveIn isMonotoneRel`,
whereas `∼adj(x, y)` fails `IsPositiveIn isMonotoneRel`. -/
example :
    FO.IsPositiveIn isMonotoneRel
      (Relations.formula₂ adjSym (.var (0 : Fin 2)) (.var 1) ⊓
        (Term.equal (.var (0 : Fin 2)) (.var 1)).not) ∧
    ¬ FO.IsPositiveIn isMonotoneRel
      (Relations.formula₂ adjSym (.var (0 : Fin 2)) (.var 1)).not := by
  refine ⟨?_, ?_⟩
  · rw [FO.IsPositiveIn, FO.relPolarityOk_inf, FO.relPolarityOk_not]
    exact ⟨fun _ => rfl, trivial⟩
  · intro h
    rw [FO.IsPositiveIn, FO.relPolarityOk_not] at h
    exact Bool.false_ne_true (h trivial)

/-! ### 3. Stratified `BoundedNegSOHorn` semantics (`NegationBounded.Spec`) -/

/-- A 0-variable `E`-positive quantifier-free `SO∃-Horn` sentence with one goal clause
`adj(x, y) → ⊥`, so `DerivesGoal hasEdge G ...` holds iff `G` has at least one edge. -/
@[expose]
def hasEdge : ESO.Horn.Sentence GraphStageLang where
  Var := Empty
  arity := Empty.elim
  clauses :=
    [ { width := 2
        guard := Relations.formula₂ adjSym (.var 0) (.var 1)
        body := []
        head := none } ]

/-- `hasEdge` is an `EPosSentence`. -/
example : EPosSentence hasEdge := by
  refine ⟨fun C hC => ?_, fun C hC => ?_⟩
  · rcases List.mem_singleton.mp hC with rfl
    exact (BoundedFormula.IsAtomic.rel _ _).isQF
  · rcases List.mem_singleton.mp hC with rfl
    exact fun _ => rfl

/-- On `Fin 2`, `hasEdge` derives the goal on `⊤` (`K_2`) and does not derive it on `⊥`,
so 1-stage `evalNegBits` writes `false` on `⊤` and `true` on `⊥` at bit `0`. -/
example :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    DerivesGoal hasEdge (⊤ : SimpleGraph (Fin 2)) ⟨2, by decide⟩ 0 (fun _ => false) ∧
    ¬ DerivesGoal hasEdge (⊥ : SimpleGraph (Fin 2)) ⟨2, by decide⟩ 0 (fun _ => false) ∧
    evalNegBits hasEdge (⊤ : SimpleGraph (Fin 2)) ⟨2, by decide⟩ 1 0 = false ∧
    evalNegBits hasEdge (⊥ : SimpleGraph (Fin 2)) ⟨2, by decide⟩ 1 0 = true := by
  intro _
  have htop : DerivesGoal hasEdge (⊤ : SimpleGraph (Fin 2)) ⟨2, by decide⟩ 0 (fun _ => false) := by
    rintro ⟨R, hR⟩
    have hc := hR _ List.mem_cons_self
    exact hc ![(0 : Fin 2), (1 : Fin 2)] (show (0 : Fin 2) ≠ 1 by decide) (fun _ ha => nomatch ha)
  have hbot :
      ¬ DerivesGoal hasEdge (⊥ : SimpleGraph (Fin 2)) ⟨2, by decide⟩ 0 (fun _ => false) := by
    intro h
    apply h
    refine ⟨fun i => i.elim, fun C hC => ?_⟩
    rcases List.mem_singleton.mp hC with rfl
    intro w hguard _
    exact False.elim hguard
  refine ⟨htop, hbot, ?_, ?_⟩
  · dsimp only [evalNegBits]
    simp only [Fin.val_zero, ↓reduceIte]
    exact @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr htop)
  · dsimp only [evalNegBits]
    simp only [Fin.val_zero, ↓reduceIte]
    exact @decide_eq_true _ (Classical.propDecidable _) hbot

/-- Bridge check: `sizedGraphStructure (⊤ : SimpleGraph (Fin 2)) ⟨2, _⟩ ∈ FO.sizedGraph.Clique`. -/
example :
    (⟨Fin 2, sizedGraphStructure (⊤ : SimpleGraph (Fin 2)) ⟨2, by decide⟩⟩ :
      CategoryTheory.Bundled FO.sizedGraph.Structure) ∈ FO.sizedGraph.Clique := by
  rw [mem_sizedGraph_Clique_iff]
  exact ⟨Finset.univ, fun _ _ _ _ hne => hne, by decide⟩

/-! ### 4. Boundary check for `TwoAffineSelectors` -/

/-- Sharpness of linearity (`card = 1`): blocks `⟨0, 0, 0, 0⟩` and `⟨0, 1, 0, 0⟩` share
`point 0 0 0`, matching the upper bound `card_inter_blockVertices_le_one`. -/
example :
    (blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3)).card = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : (⟨0, 0, 0, 0⟩ : Block 3) ≠ ⟨0, 1, 0, 0⟩ := fun h =>
    absurd (congrArg Block.b h) (by decide)
  have hle : (blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3)).card ≤ 1 :=
    card_inter_blockVertices_le_one (by decide : 2 ≤ 3) hne
  have hmem : Vertex.point (0 : Fin 2) (0 : ZMod 3) (0 : ZMod 3) ∈
      blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3) := by
    rw [Finset.mem_inter, point_mem_blockVertices_iff, point_mem_blockVertices_iff]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hpos : 0 < (blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3)).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- Multi-block (`|I| = 3`) cross-block phantom-triangle witness (`p = 3, s = 3, h = 3`):
blocks `B₁ = ⟨0, 0, 0, 0⟩`, `B₂ = ⟨0, 1, 0, 1⟩`, and `B₃ = ⟨1, 2, 1, 2⟩` pairwise meet at
`x = point 0 0 0`, `y = point 1 0 0`, and `z = point 2 2 2`, forming a cross-block triangle in `G`
while `G ⊔ selectorGraph 3 3` remains `9`-clique-free. -/
example :
    let x : Vertex 3 3 := .point 0 0 0
    let y : Vertex 3 3 := .point 1 0 0
    let z : Vertex 3 3 := .point 2 2 2
    let G : SimpleGraph (Vertex 3 3) := cliqueOn {x, y} ⊔ cliqueOn {x, z} ⊔ cliqueOn {y, z}
    G.IsNClique 3 {x, y, z} ∧ (G ⊔ selectorGraph 3 3).CliqueFree 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro x y z G
  have hxy : x ≠ y := fun h => absurd (Vertex.point.inj h).1 (by decide)
  have hxz : x ≠ z := fun h => absurd (Vertex.point.inj h).1 (by decide)
  have hyz : y ≠ z := fun h => absurd (Vertex.point.inj h).1 (by decide)
  have hpair_cf : ∀ u v : Vertex 3 3, (cliqueOn ({u, v} : Finset (Vertex 3 3))).CliqueFree 3 :=
    fun u v C hC => by
      have hsub : C ⊆ {u, v} := fun a ha => by
        obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by rw [hC.card_eq]; decide : 1 < C.card) a
        exact (hC.isClique ha hb hba.symm).1
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [hC.card_eq] at hle; omega
  have hpair_supp : ∀ {B : Block 3} {u v : Vertex 3 3}, u ∈ blockVertices 3 B →
      v ∈ blockVertices 3 B →
      (cliqueOn ({u, v} : Finset (Vertex 3 3))).support ⊆ (blockVertices 3 B : Set (Vertex 3 3)) :=
    fun hu hv _ ⟨_, hab⟩ =>
      (Finset.mem_insert.mp hab.1).elim (· ▸ hu) fun h' => Finset.mem_singleton.mp h' ▸ hv
  let B₁ : Block 3 := ⟨0, 0, 0, 0⟩
  let B₂ : Block 3 := ⟨0, 1, 0, 1⟩
  let B₃ : Block 3 := ⟨1, 2, 1, 2⟩
  have h₁ := isBlockUnionCliqueFree_single (I := {B₁}) (Finset.mem_singleton_self B₁)
    (hpair_supp (by simp [x, B₁]) (by simp [y, B₁])) (hpair_cf x y)
  have h₂ := isBlockUnionCliqueFree_single (I := {B₂}) (Finset.mem_singleton_self B₂)
    (hpair_supp (by simp [x, B₂]) (by simp [z, B₂])) (hpair_cf x z)
  have h₃ := isBlockUnionCliqueFree_single (I := {B₃}) (Finset.mem_singleton_self B₃)
    (hpair_supp ((point_mem_blockVertices_iff B₃ 1 0 0).mpr ⟨by decide, by decide⟩)
      ((point_mem_blockVertices_iff B₃ 2 2 2).mpr ⟨by decide, by decide⟩)) (hpair_cf y z)
  have hd12 : Disjoint ({B₁} : Finset (Block 3)) {B₂} :=
    Finset.disjoint_singleton.mpr fun h => absurd (congrArg Block.b h) (by decide)
  have hd123 : Disjoint ({B₁} ∪ {B₂} : Finset (Block 3)) {B₃} :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton.mpr fun h => absurd (congrArg Block.a h) (by decide),
       Finset.disjoint_singleton.mpr fun h => absurd (congrArg Block.a h) (by decide)⟩
  have hG_union : IsBlockUnionCliqueFree 3 3 3 Finset.univ G :=
    isBlockUnionCliqueFree_mono (by decide : 2 ≤ 3) (Finset.subset_univ _)
      (isBlockUnionCliqueFree_sup_of_disjoint hd123
        (isBlockUnionCliqueFree_sup_of_disjoint hd12 h₁ h₂) h₃)
  have hcard3 : ({x, y, z} : Finset (Vertex 3 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  refine ⟨⟨?_, hcard3⟩,
    cliqueFree_sup_selectorGraph (by decide : 3 ≤ 3) (by decide : 2 ≤ 3) hG_union⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl (Or.inl ⟨by simp, by simp, hxy⟩)
  · exact Or.inl (Or.inr ⟨by simp, by simp, hxz⟩)
  · exact Or.inl (Or.inl ⟨by simp, by simp, hxy.symm⟩)
  · exact absurd rfl hab
  · exact Or.inr ⟨by simp, by simp, hyz⟩
  · exact Or.inl (Or.inr ⟨by simp, by simp, hxz.symm⟩)
  · exact Or.inr ⟨by simp, by simp, hyz.symm⟩
  · exact absurd rfl hab

/-! ### 5. Headline k-Clique lower bound (`CliqueLowerBound.lean` & `Counting.lean`) -/

/-- Concrete evaluation of `negBudget` at `v = 2 ^ 64`: `2 * 64 - 14 * 6 = 44`. -/
example : negBudget (2 ^ 64) = 44 := by
  decide

/-- Concrete evaluation of `negBudget` at `v = 2 ^ 128`: `2 * 128 - 14 * 7 = 158`. -/
example : negBudget (2 ^ 128) = 158 := by
  decide

/-- Purely monotone (`b = 0`) `SO∃-Horn` impossibility follows from
`boundedTargetStmt_of_le_negBudget`. -/
example : BoundedTargetStmt (fun _ => 0) :=
  boundedTargetStmt_of_le_negBudget (fun _ => 0) (fun _ => Nat.zero_le _)

/-- Logarithmic (`b v = Nat.log 2 v`) negation-bounded `SO∃-Horn` impossibility follows from
`boundedTargetStmt_of_eventually_le_negBudget` (since `14 * Nat.log 2 m ≤ m` for `m ≥ 128`). -/
example : BoundedTargetStmt (fun v => Nat.log 2 v) := by
  refine boundedTargetStmt_of_eventually_le_negBudget _ ⟨2 ^ 128, fun v hv => ?_⟩
  have hlog : 128 ≤ Nat.log 2 v := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hv
  have hll : 7 ≤ Nat.log 2 (Nat.log 2 v) :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hpow : 2 ^ Nat.log 2 (Nat.log 2 v) ≤ Nat.log 2 v :=
    Nat.pow_log_le_self 2 (by omega)
  have h14 : ∀ k ≥ 7, 14 * k ≤ 2 ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ']
      omega
  have := h14 _ hll
  unfold negBudget
  omega

/-- Non-trivial `EPosSentence` (`hasEdge`) instantiation of the headline theorem. -/
example : ¬ DecidesClique negBudget hasEdge hasEdge :=
  boundedTargetStmt_negBudget hasEdge hasEdge

/-- `colorGraph` on a 4-vertex block with 2 colors is 3-clique-free. -/
example (U : Finset (Fin 4)) (χ : Fin 4 → Fin 2) :
    (colorGraph U χ).CliqueFree 3 :=
  cliqueFree_colorGraph (h := 3) (by decide) U χ

end CslibFrontierTests.NegationBoundedHorn
