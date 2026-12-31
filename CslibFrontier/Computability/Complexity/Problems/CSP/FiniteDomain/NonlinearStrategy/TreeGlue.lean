/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclic Covering Root Gluing and Cycle-Consistent Pair Extension

This submodule provides the tree-gluing and incidence-tree extension primitives for acyclic
coverings of multi-sorted finite-domain CSP instances (`MultiSortedCSP`):

1. **Constraint reindexing and root gluing** (`glue_acyclicCovering_at_root`,
   `singleVar_acyclicCovering`, `singleConstraint_acyclicCovering`): constructs singleton-variable
   and single-constraint star acyclic coverings and glues two connected acyclic coverings at
   roots sharing the same image under their covering morphisms, preserving well-formedness,
   local nonemptiness, acyclicity, connectedness, covering morphisms, and solution pullbacks.
2. **Incidence-tree pair extension** (`acyclic_pair_extends_of_pathRel`): in any 1-consistent,
   well-formed, connected acyclic CSP `T`, any pair of values `(a₁, a₂)` at variables `(v₁, v₂)`
   with `a₂ ∈ T.domSet d v₂.val` that is compatible along every `T`-path from `v₂` to `v₁` extends
   to a global solution of `T`.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.glue_acyclicCovering_at_root`
* `Cslib.Complexity.FinCSP.singleVar_acyclicCovering`
* `Cslib.Complexity.FinCSP.singleConstraint_acyclicCovering`
* `Cslib.Complexity.FinCSP.acyclic_pair_extends_of_pathRel`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP

/-! ### Internal helpers: constraint reindexing and incidence-graph gluing -/

/-- Reindexes a constraint's scope variables along `ι : Fin n → Fin m`, mapping out-of-range
indices to `0` while keeping the tuple table unchanged. -/
def reindexConstraint {n m : ℕ} (ι : Fin n → Fin m) (c : MultiConstraint) : MultiConstraint :=
  ⟨c.scope.map fun x => if hx : x < n then (ι ⟨x, hx⟩).val else 0, c.tuples⟩

/-- Scope membership for a reindexed well-formed constraint. -/
theorem mem_reindexConstraint_scope {d n m : ℕ} {ι : Fin n → Fin m} {c : MultiConstraint}
    (hc : c.WellFormed d n) (x : ℕ) :
    x ∈ (reindexConstraint ι c).scope ↔ ∃ v : Fin n, (ι v).val = x ∧ v.val ∈ c.scope := by
  simp only [reindexConstraint, List.mem_map]
  exact ⟨fun ⟨y, hy, hv⟩ =>
      ⟨⟨y, hc.1 y hy⟩, by simpa only [hc.1 y hy, ↓reduceDIte] using hv, hy⟩,
    fun ⟨v, hv, hm⟩ => ⟨v.val, hm, by simpa only [v.isLt, ↓reduceDIte] using hv⟩⟩

/-- Well-formedness is preserved by `reindexConstraint`. -/
theorem reindexConstraint_wellFormed {d n m : ℕ} {ι : Fin n → Fin m} {c : MultiConstraint}
    (hc : c.WellFormed d n) : (reindexConstraint ι c).WellFormed d m :=
  ⟨fun _ hx => let ⟨v, hv, _⟩ := (mem_reindexConstraint_scope hc _).mp hx; hv ▸ (ι v).isLt,
    fun t ht => ⟨(hc.2 t ht).1.trans (List.length_map _).symm, (hc.2 t ht).2⟩⟩

/-- Covering constraint clause lifted across `reindexConstraint` when `φ ∘ ι = ψ`. -/
theorem reindexConstraint_covering_clause {d : ℕ} {S T I : MultiSortedCSP}
    {ψ : Fin S.numVars → Fin I.numVars} {φ : Fin T.numVars → Fin I.numVars}
    {ι : Fin S.numVars → Fin T.numVars} (hφS : ∀ v, φ (ι v) = ψ v) (hcovS : S.IsCovering d I ψ)
    {c : MultiConstraint} (hc : c ∈ S.constraints) :
    ∃ c' ∈ I.constraints, ∃ hlen : c'.scope.length = (reindexConstraint ι c).scope.length,
      (∀ i : Fin (reindexConstraint ι c).scope.length,
        ∃ hx : (reindexConstraint ι c).scope[i.val] < T.numVars,
          (φ ⟨(reindexConstraint ι c).scope[i.val], hx⟩).val =
            c'.scope[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∀ t : Fin (reindexConstraint ι c).scope.length → Fin d,
        t ∈ (reindexConstraint ι c).relSet d ↔
          (fun i : Fin c'.scope.length => t (i.cast hlen)) ∈ c'.relSet d := by
  obtain ⟨c', hc', hlen, hsc, hrel⟩ := hcovS.2 c hc
  have hmlen : (reindexConstraint ι c).scope.length = c.scope.length := List.length_map _
  refine ⟨c', hc', hlen.trans hmlen.symm, fun i => ?_,
    fun t => (mem_relSet_mk_iff hmlen t).trans (hrel _)⟩
  obtain ⟨hx, heq⟩ := hsc (i.cast hmlen)
  have hget : (reindexConstraint ι c).scope[i.val] = (ι ⟨c.scope[(i.cast hmlen).val], hx⟩).val :=
    (List.getElem_map _).trans (dite_eq_left hx)
  exact ⟨hget ▸ Fin.isLt _, by
    rw [show (⟨(reindexConstraint ι c).scope[i.val], hget ▸ Fin.isLt _⟩ : Fin T.numVars) =
      ι ⟨c.scope[(i.cast hmlen).val], hx⟩ from Fin.ext hget, hφS]
    exact heq⟩

/-- Pulls a solution of `T` back along `ι : Fin S.numVars → Fin T.numVars` when every constraint of
`S` appears reindexed in `T` and domains match via `φ ∘ ι = ψ`. -/
theorem reindexConstraint_solution_pullback {d : ℕ} {S T I : MultiSortedCSP}
    {ψ : Fin S.numVars → Fin I.numVars} {φ : Fin T.numVars → Fin I.numVars}
    {ι : Fin S.numVars → Fin T.numVars} {σ : Fin T.numVars → Fin d}
    (hσ : σ ∈ T.solutionSet d) (hdomT : ∀ w, T.domSet d w.val = I.domSet d (φ w).val)
    (hφS : ∀ v, φ (ι v) = ψ v) (hwfS : S.WellFormed d) (hcovS : S.IsCovering d I ψ)
    (hsub : ∀ c ∈ S.constraints, reindexConstraint ι c ∈ T.constraints) :
    (σ ∘ ι) ∈ S.solutionSet d :=
  ⟨fun v => hcovS.1 v ▸ hφS v ▸ hdomT (ι v) ▸ hσ.1 (ι v),
    fun c hc => by
      obtain ⟨hscope, hrel⟩ := hσ.2 (reindexConstraint ι c) (hsub c hc)
      have hmlen : (reindexConstraint ι c).scope.length = c.scope.length := List.length_map _
      have hscS : ∀ i : Fin c.scope.length, c.scope[i.val] < S.numVars := fun i =>
        (hwfS.2.2 c hc).1 _ (List.getElem_mem i.isLt)
      refine ⟨hscS, ?_⟩
      have heq : (fun i : Fin c.scope.length =>
          σ ⟨(reindexConstraint ι c).scope[(i.cast hmlen.symm).val], hscope (i.cast hmlen.symm)⟩) =
          fun i => (σ ∘ ι) ⟨c.scope[i.val], hscS i⟩ := funext fun i =>
        congrArg σ (Fin.ext ((List.getElem_map _).trans (dite_eq_left (hscS i))))
      exact heq ▸ (mem_relSet_mk_iff hmlen _).mp hrel⟩

/-- Constructs the variable embeddings identifying `u₁ : Fin n₁` and `u₂ : Fin (n₂ + 1)` inside
`Fin (n₁ + n₂)`, together with the drop map `drop₂ : Fin n₂ → Fin (n₂ + 1)`. -/
theorem exists_rootGlue_maps {n₁ n₂ : ℕ} (u₁ : Fin n₁) (u₂ : Fin (n₂ + 1)) :
    ∃ (ι₂ : Fin (n₂ + 1) → Fin (n₁ + n₂)) (drop₂ : Fin n₂ → Fin (n₂ + 1)),
      Function.Injective ι₂ ∧ ι₂ u₂ = Fin.castAdd n₂ u₁ ∧
      (∀ k : Fin n₂, ι₂ (drop₂ k) = Fin.natAdd n₁ k) ∧
      (∀ v : Fin (n₂ + 1), v ≠ u₂ → ∃ k : Fin n₂, v = drop₂ k) := by
  let ι₂ : Fin (n₂ + 1) → Fin (n₁ + n₂) := fun v =>
    if hv : v.val < u₂.val then
      Fin.natAdd n₁ ⟨v.val, Nat.lt_of_lt_of_le hv (Nat.lt_succ_iff.mp u₂.isLt)⟩
    else if he : v.val = u₂.val then Fin.castAdd n₂ u₁
    else Fin.natAdd n₁ ⟨v.val - 1, by omega⟩
  have hdrop : ∀ k : Fin n₂, ι₂ (u₂.succAbove k) = Fin.natAdd n₁ k := fun k => by
    by_cases hk : k.val < u₂.val
    · have hval : (u₂.succAbove k).val = k.val := by
        dsimp only [Fin.succAbove]
        rw [ite_eq_left (show k.castSucc < u₂ from hk)]
        rfl
      apply Fin.ext
      simp only [ι₂, hval, hk, ↓reduceDIte, Fin.val_natAdd]
    · have hval : (u₂.succAbove k).val = k.val + 1 := by
        dsimp only [Fin.succAbove]
        rw [ite_eq_right (show ¬ k.castSucc < u₂ from hk)]
        rfl
      apply Fin.ext
      simp only [ι₂, hval, show ¬ k.val + 1 < u₂.val by omega,
        show ¬ k.val + 1 = u₂.val by omega, ↓reduceDIte, Fin.val_natAdd, Nat.add_sub_cancel]
  have hroot : ι₂ u₂ = Fin.castAdd n₂ u₁ := by simp only [ι₂, lt_self_iff_false, ↓reduceDIte]
  have hne_root (k : Fin n₂) : Fin.castAdd n₂ u₁ ≠ Fin.natAdd n₁ k := fun h =>
    Nat.not_lt.mpr (Nat.le_add_right n₁ k.val)
      (show (Fin.natAdd n₁ k).val < n₁ from (congrArg Fin.val h).symm ▸ u₁.isLt)
  refine ⟨ι₂, u₂.succAbove, fun a b hab => ?_, hroot, hdrop,
    fun v hv => let ⟨k, hk⟩ := Fin.exists_succAbove_eq hv; ⟨k, hk.symm⟩⟩
  by_cases ha : a = u₂ <;> by_cases hb : b = u₂
  · exact ha.trans hb.symm
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
    exact absurd (hroot.symm.trans ((congrArg ι₂ ha.symm).trans (hab.trans (hdrop k)))) (hne_root k)
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
    exact absurd (hroot.symm.trans ((congrArg ι₂ hb.symm).trans (hab.symm.trans (hdrop k))))
      (hne_root k)
  · obtain ⟨ka, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨kb, rfl⟩ := Fin.exists_succAbove_eq hb
    rw [hdrop, hdrop] at hab
    rw [Fin.natAdd_injective _ _ hab]

/-- Graph embedding `S.incidenceGraph ↪g T.incidenceGraph` induced by injective variable and
constraint maps matching `reindexConstraint`. -/
def incidenceGraphEmbeddingOfReindex {d : ℕ} {S T : MultiSortedCSP}
    {ι : Fin S.numVars → Fin T.numVars} {κ : Fin S.constraints.length → Fin T.constraints.length}
    (hinj : Function.Injective ι) (hkinj : Function.Injective κ) (hwfS : S.WellFormed d)
    (hget : ∀ k, T.constraints[(κ k).val] = reindexConstraint ι S.constraints[k.val]) :
    S.incidenceGraph ↪g T.incidenceGraph where
  toFun := Sum.map ι κ
  inj' := Sum.map_injective.mpr ⟨hinj, hkinj⟩
  map_rel_iff' := by
    rintro (v | k) (w | l)
    · exact Iff.rfl
    · exact (iff_of_eq (congrArg (fun c => (ι v).val ∈ c.scope) (hget l))).trans
        ((mem_reindexConstraint_scope (hwfS.2.2 _ (List.getElem_mem l.isLt)) (ι v).val).trans
          ⟨fun ⟨_, hx, hm⟩ => congrArg Fin.val (hinj (Fin.ext hx)) ▸ hm, fun hm => ⟨v, rfl, hm⟩⟩)
    · exact (iff_of_eq (congrArg (fun c => (ι w).val ∈ c.scope) (hget k))).trans
        ((mem_reindexConstraint_scope (hwfS.2.2 _ (List.getElem_mem k.isLt)) (ι w).val).trans
          ⟨fun ⟨_, hx, hm⟩ => congrArg Fin.val (hinj (Fin.ext hx)) ▸ hm, fun hm => ⟨w, rfl, hm⟩⟩)
    · exact Iff.rfl

/-- Edge-set partition and acyclicity for a connected incidence graph built by appending the
reindexed constraints of two tree-incidence CSPs and identifying one root variable. -/
theorem incidenceGraph_edgeSet_and_isAcyclic_of_rootGlue {d : ℕ} {T₁ T₂ T : MultiSortedCSP}
    {ι₁ : Fin T₁.numVars → Fin T.numVars} {ι₂ : Fin T₂.numVars → Fin T.numVars}
    (hnum : T.numVars + 1 = T₁.numVars + T₂.numVars)
    (hlen : T.constraints.length = T₁.constraints.length + T₂.constraints.length)
    (hget₁ : ∀ (k : ℕ) (hk : k < T₁.constraints.length),
      T.constraints[k]'(by omega) = reindexConstraint ι₁ T₁.constraints[k])
    (hget₂ : ∀ (k : ℕ) (hk : k < T₂.constraints.length),
      T.constraints[T₁.constraints.length + k]'(by omega) = reindexConstraint ι₂ T₂.constraints[k])
    (hwf₁ : T₁.WellFormed d) (hwf₂ : T₂.WellFormed d)
    (htree₁ : T₁.incidenceGraph.IsTree) (htree₂ : T₂.incidenceGraph.IsTree)
    (hconnT : T.incidenceGraph.Connected)
    (e₁ : T₁.incidenceGraph ↪g T.incidenceGraph) (e₂ : T₂.incidenceGraph ↪g T.incidenceGraph)
    (he₁ : ∀ v, e₁ (.inl v) = .inl (ι₁ v) ∧ ∀ k, e₁ (.inr k) = .inr ⟨k.val, by omega⟩)
    (he₂ : ∀ v, e₂ (.inl v) = .inl (ι₂ v) ∧
      ∀ k, e₂ (.inr k) = .inr ⟨T₁.constraints.length + k.val, by omega⟩) :
    T.incidenceGraph.IsAcyclic := by
  let E₁ := Sym2.map e₁ '' T₁.incidenceGraph.edgeSet
  let E₂ := Sym2.map e₂ '' T₂.incidenceGraph.edgeSet
  have hE_eq : T.incidenceGraph.edgeSet = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    refine ⟨fun he => ?_, fun h => h.elim
      (fun ⟨e', he', heq⟩ => Sym2.ind (fun _ _ he' heq => heq ▸ e₁.map_rel_iff.mpr he') e' he' heq)
      (fun ⟨e', he', heq⟩ => Sym2.ind (fun _ _ he' heq => heq ▸ e₂.map_rel_iff.mpr he') e' he' heq)⟩
    have hmem (w : Fin T.numVars) (k : Fin T.constraints.length)
        (h : w.val ∈ T.constraints[k.val].scope) : s(.inl w, .inr k) ∈ E₁ ∪ E₂ := by
      by_cases hk : k.val < T₁.constraints.length
      · obtain ⟨v, hv, hvm⟩ := (mem_reindexConstraint_scope (hwf₁.2.2 _ (List.getElem_mem hk))
          w.val).mp (hget₁ k.val hk ▸ h)
        exact Or.inl ⟨s(.inl v, .inr ⟨k.val, hk⟩), hvm, by
          change s(e₁ (.inl v), e₁ (.inr ⟨k.val, hk⟩)) = s(.inl w, .inr k)
          rw [(he₁ v).1, (he₁ v).2, Fin.ext hv]⟩
      · have hsub : T₁.constraints.length + (k.val - T₁.constraints.length) = k.val := by omega
        have hck : T.constraints[k.val] =
            reindexConstraint ι₂ T₂.constraints[k.val - T₁.constraints.length] := by
          simpa only [hsub] using hget₂ (k.val - T₁.constraints.length) (by omega)
        obtain ⟨v, hv, hvm⟩ := (mem_reindexConstraint_scope
          (hwf₂.2.2 _ (List.getElem_mem (by omega))) w.val).mp (hck ▸ h)
        exact Or.inr ⟨s(.inl v, .inr ⟨k.val - T₁.constraints.length, by omega⟩), hvm, by
          change s(e₂ (.inl v), e₂ (.inr ⟨k.val - T₁.constraints.length, by omega⟩)) =
            s(.inl w, .inr k)
          rw [(he₂ v).1, (he₂ v).2, Fin.ext hv,
            show (⟨T₁.constraints.length + (k.val - T₁.constraints.length), by omega⟩ :
              Fin T.constraints.length) = k from Fin.ext hsub]⟩
    match a, b with
    | .inl w, .inr k => exact hmem w k he
    | .inr k, .inl w => exact Sym2.eq_swap ▸ hmem w k he
    | .inl _, .inl _ | .inr _, .inr _ => exact he.elim
  have hdisj : Disjoint E₁ E₂ :=
    Set.disjoint_left.mpr fun _ ⟨e₁', h₁', he₁'⟩ ⟨e₂', h₂', he₂'⟩ => by
      induction e₁' using Sym2.ind with | _ x₁ y₁ =>
      induction e₂' using Sym2.ind with | _ x₂ y₂ =>
      have aux : ∀ {u₁ v₁ u₂ v₂}, T₁.incidenceGraph.Adj u₁ v₁ → T₂.incidenceGraph.Adj u₂ v₂ →
          e₁ u₁ = e₂ u₂ ∧ e₁ v₁ = e₂ v₂ → False := by
        rintro (a₁ | k₁) (b₁ | l₁) (a₂ | k₂) (b₂ | l₂) h1 h2 ⟨ha', hb'⟩
        all_goals try exact h1.elim
        all_goals try exact h2.elim
        · rw [(he₁ a₁).2, (he₂ a₂).2] at hb'
          have hval : l₁.val = T₁.constraints.length + l₂.val :=
            congrArg (Sum.elim (fun _ => 0) Fin.val) hb'
          omega
        · rw [(he₁ a₁).1, (he₂ b₂).2] at ha'
          cases ha'
        · rw [(he₁ b₁).2, (he₂ a₂).1] at ha'
          cases ha'
        · rw [(he₁ b₁).2, (he₂ b₂).2] at ha'
          have hval : k₁.val = T₁.constraints.length + k₂.val :=
            congrArg (Sum.elim (fun _ => 0) Fin.val) ha'
          omega
      exact (Sym2.eq_iff.mp (he₁'.trans he₂'.symm)).elim (aux h₁' h₂') (aux h₁' h₂'.symm)
  have hcardS : ∀ {S : MultiSortedCSP}, S.incidenceGraph.IsTree →
      S.incidenceGraph.edgeSet.ncard + 1 = S.numVars + S.constraints.length := fun ht => by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    rw [Nat.card_coe_set_eq] at h
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] using h
  have hc₁ := hcardS htree₁
  have hc₂ := hcardS htree₂
  refine (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconnT, ?_⟩).isAcyclic
  rw [Nat.card_coe_set_eq, hE_eq, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ (Sym2.map.injective e₁.injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective e₂.injective)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Connectedness of the glued incidence graph built from two connected incidence graphs whose
embedded images cover all vertices and share the glued root `u₀`. -/
theorem glue_acyclicCovering_conn {T₁ T₂ T : MultiSortedCSP}
    {u₁ : Fin T₁.numVars} {u₂ : Fin T₂.numVars} {u₀ : Fin T.numVars}
    {ι₁ : Fin T₁.numVars → Fin T.numVars} {ι₂ : Fin T₂.numVars → Fin T.numVars}
    (hlenT : T.constraints.length = T₁.constraints.length + T₂.constraints.length)
    (hconn₁ : T₁.incidenceGraph.Connected) (hconn₂ : T₂.incidenceGraph.Connected)
    (e₁ : T₁.incidenceGraph ↪g T.incidenceGraph) (e₂ : T₂.incidenceGraph ↪g T.incidenceGraph)
    (he₁v : ∀ v, e₁ (.inl v) = .inl (ι₁ v))
    (he₂v : ∀ v, e₂ (.inl v) = .inl (ι₂ v))
    (he₁c : ∀ k, e₁ (.inr k) = .inr ⟨k.val, by omega⟩)
    (he₂c : ∀ k, e₂ (.inr k) = .inr ⟨T₁.constraints.length + k.val, by omega⟩)
    (hι₁ : ι₁ u₁ = u₀) (hι₂ : ι₂ u₂ = u₀)
    (hrange : ∀ w : Fin T.numVars, (∃ v, ι₁ v = w) ∨ (∃ v, ι₂ v = w)) :
    T.incidenceGraph.Connected :=
  { nonempty := ⟨.inl u₀⟩
    preconnected := by
      have he₁r : e₁ (.inl u₁) = .inl u₀ := (he₁v u₁).trans (congrArg Sum.inl hι₁)
      have he₂r : e₂ (.inl u₂) = .inl u₀ := (he₂v u₂).trans (congrArg Sum.inl hι₂)
      have hreach : ∀ z, T.incidenceGraph.Reachable z (.inl u₀) := by
        rintro (w | k)
        · exact (hrange w).elim
            (fun ⟨v, hv⟩ => hv ▸ he₁v v ▸ he₁r ▸
              (hconn₁.preconnected (.inl v) (.inl u₁)).map e₁.toHom)
            (fun ⟨v, hv⟩ => hv ▸ he₂v v ▸ he₂r ▸
              (hconn₂.preconnected (.inl v) (.inl u₂)).map e₂.toHom)
        · by_cases hk : k.val < T₁.constraints.length
          · have hsrc : e₁ (.inr ⟨k.val, hk⟩) = .inr k := he₁c ⟨k.val, hk⟩
            exact hsrc ▸ he₁r ▸ (hconn₁.preconnected (.inr ⟨k.val, hk⟩) (.inl u₁)).map e₁.toHom
          · have hk' : T₁.constraints.length + (k.val - T₁.constraints.length) = k.val := by omega
            have hsrc : e₂ (.inr ⟨k.val - T₁.constraints.length, by omega⟩) = .inr k :=
              (he₂c ⟨k.val - T₁.constraints.length, by omega⟩).trans
                (congrArg Sum.inr (Fin.ext hk'))
            exact hsrc ▸ he₂r ▸ (hconn₂.preconnected
              (.inr ⟨k.val - T₁.constraints.length, by omega⟩) (.inl u₂)).map e₂.toHom
      exact fun x y => (hreach x).trans (hreach y).symm }

/-- Well-formedness, local nonemptiness, and covering specification for a root-glued CSP whose
domains copy `T₁.domains` on the left block and `T₂.domains` via `drop₂` on the right block. -/
theorem glue_acyclicCovering_wf_loc_cov {d n₂ : ℕ} {I T₁ T₂ : MultiSortedCSP}
    {φ₁ : Fin T₁.numVars → Fin I.numVars} {φ₂ : Fin T₂.numVars → Fin I.numVars}
    {ι₁ : Fin T₁.numVars → Fin (T₁.numVars + n₂)} {ι₂ : Fin T₂.numVars → Fin (T₁.numVars + n₂)}
    (drop₂ : Fin n₂ → Fin T₂.numVars)
    (hwf₁ : T₁.WellFormed d) (hwf₂ : T₂.WellFormed d)
    (hloc₁ : T₁.isLocallyNonempty = true) (hloc₂ : T₂.isLocallyNonempty = true)
    (hcov₁ : T₁.IsCovering d I φ₁) (hcov₂ : T₂.IsCovering d I φ₂)
    (hφ₁ : ∀ v, Fin.addCases φ₁ (φ₂ ∘ drop₂) (ι₁ v) = φ₁ v)
    (hφ₂ : ∀ v, Fin.addCases φ₁ (φ₂ ∘ drop₂) (ι₂ v) = φ₂ v) :
    let φ : Fin (T₁.numVars + n₂) → Fin I.numVars := Fin.addCases φ₁ (φ₂ ∘ drop₂)
    let T : MultiSortedCSP :=
      ⟨T₁.numVars + n₂,
        List.ofFn (Fin.addCases (fun v : Fin T₁.numVars => T₁.domains.getD v.val [])
          (fun k => T₂.domains.getD (drop₂ k).val [])),
        T₁.constraints.map (reindexConstraint ι₁) ++ T₂.constraints.map (reindexConstraint ι₂)⟩
    T.WellFormed d ∧ T.isLocallyNonempty = true ∧ T.IsCovering d I φ := by
  intro φ T
  have hdomT : ∀ w : Fin T.numVars, T.domSet d w.val = I.domSet d (φ w).val := fun w => by
    ext a
    rw [MultiSortedCSP.mem_domSet_iff_of_lt (by simp only [T, List.length_ofFn, w.isLt])]
    simp only [T, List.getElem_ofFn, Fin.eta]
    refine Fin.addCases (fun v => ?_) (fun k => ?_) w
    · simpa only [Fin.addCases_left, φ, MultiSortedCSP.domSet, Set.mem_ofPred_eq] using
        Set.ext_iff.mp (hcov₁.1 v) a
    · simpa only [Fin.addCases_right, φ, Function.comp_apply, MultiSortedCSP.domSet,
        Set.mem_ofPred_eq] using Set.ext_iff.mp (hcov₂.1 (drop₂ k)) a
  have hwfT : T.WellFormed d :=
    ⟨List.length_ofFn, fun _ hd a ha => by
        obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hd
        revert ha
        refine Fin.addCases (fun v ha => ?_) (fun k ha => ?_) w
        · have hlt : v.val < T₁.domains.length := hwf₁.1.symm ▸ v.isLt
          rw [Fin.addCases_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
            Option.getD_some] at ha
          exact hwf₁.2.1 _ (List.getElem_mem hlt) a ha
        · have hlt : (drop₂ k).val < T₂.domains.length := hwf₂.1.symm ▸ (drop₂ k).isLt
          rw [Fin.addCases_right, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
            Option.getD_some] at ha
          exact hwf₂.2.1 _ (List.getElem_mem hlt) a ha,
      fun _ hc => (List.mem_append.mp hc).elim
        (fun h => let ⟨c, hcm, he⟩ := List.mem_map.mp h
          he ▸ reindexConstraint_wellFormed (hwf₁.2.2 c hcm))
        (fun h => let ⟨c, hcm, he⟩ := List.mem_map.mp h
          he ▸ reindexConstraint_wellFormed (hwf₂.2.2 c hcm))⟩
  have hlocT : T.isLocallyNonempty = true :=
    (MultiSortedCSP.isLocallyNonempty_iff hwfT).mpr
      ⟨fun w => by
          rw [hdomT w]
          refine Fin.addCases (fun v => ?_) (fun k => ?_) w
          · rw [show φ (Fin.castAdd n₂ v) = φ₁ v from Fin.addCases_left v, ← hcov₁.1 v]
            exact ((T₁.isLocallyNonempty_iff hwf₁).mp hloc₁).1 v
          · rw [show φ (Fin.natAdd T₁.numVars k) = φ₂ (drop₂ k) from Fin.addCases_right k,
              ← hcov₂.1 (drop₂ k)]
            exact ((T₂.isLocallyNonempty_iff hwf₂).mp hloc₂).1 (drop₂ k),
        fun _ hc => (List.mem_append.mp hc).elim
          (fun h => by
            obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp h
            obtain ⟨t, ht⟩ := ((T₁.isLocallyNonempty_iff hwf₁).mp hloc₁).2 c hcm
            exact ⟨_, (mem_relSet_mk_iff (List.length_map _).symm t).mp ht⟩)
          (fun h => by
            obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp h
            obtain ⟨t, ht⟩ := ((T₂.isLocallyNonempty_iff hwf₂).mp hloc₂).2 c hcm
            exact ⟨_, (mem_relSet_mk_iff (List.length_map _).symm t).mp ht⟩)⟩
  exact ⟨hwfT, hlocT, hdomT, fun _ hc => (List.mem_append.mp hc).elim
    (fun h => let ⟨c, hcm, he⟩ := List.mem_map.mp h
      he ▸ reindexConstraint_covering_clause (T := T) hφ₁ hcov₁ hcm)
    (fun h => let ⟨c, hcm, he⟩ := List.mem_map.mp h
      he ▸ reindexConstraint_covering_clause (T := T) hφ₂ hcov₂ hcm)⟩

public section

/-- Gluing two connected, well-formed, locally nonempty acyclic coverings `(T₁, φ₁)` and
`(T₂, φ₂)` of `I` at roots `u₁, u₂` with `φ₁ u₁ = φ₂ u₂` yields a connected, well-formed, locally
nonempty acyclic covering `(T, φ)` embedding both coverings and preserving `φ` and solutions. -/
theorem glue_acyclicCovering_at_root {d : ℕ} {I T₁ T₂ : MultiSortedCSP}
    {φ₁ : Fin T₁.numVars → Fin I.numVars} {φ₂ : Fin T₂.numVars → Fin I.numVars}
    (u₁ : Fin T₁.numVars) (u₂ : Fin T₂.numVars) (hφ_eq : φ₁ u₁ = φ₂ u₂)
    (hwf₁ : T₁.WellFormed d) (hwf₂ : T₂.WellFormed d)
    (hloc₁ : T₁.isLocallyNonempty = true) (hloc₂ : T₂.isLocallyNonempty = true)
    (hacyc₁ : T₁.incidenceGraph.IsAcyclic) (hacyc₂ : T₂.incidenceGraph.IsAcyclic)
    (hconn₁ : T₁.incidenceGraph.Connected) (hconn₂ : T₂.incidenceGraph.Connected)
    (hcov₁ : T₁.IsCovering d I φ₁) (hcov₂ : T₂.IsCovering d I φ₂) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars)
      (ι₁ : Fin T₁.numVars → Fin T.numVars) (ι₂ : Fin T₂.numVars → Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧
      φ u₀ = φ₁ u₁ ∧ ι₁ u₁ = u₀ ∧ ι₂ u₂ = u₀ ∧
      (∀ v, φ (ι₁ v) = φ₁ v) ∧ (∀ v, φ (ι₂ v) = φ₂ v) ∧
      (∀ σ ∈ T.solutionSet d, (σ ∘ ι₁) ∈ T₁.solutionSet d ∧ (σ ∘ ι₂) ∈ T₂.solutionSet d) := by
  let n₂ := T₂.numVars - 1
  have hn₂ : n₂ + 1 = T₂.numVars := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos u₂).ne')
  obtain ⟨ι₂', drop₂', hι₂'_inj, hι₂'_root, hι₂'_drop, hdrop'_surj⟩ :=
    exists_rootGlue_maps u₁ (u₂.cast hn₂.symm)
  let ι₁ : Fin T₁.numVars → Fin (T₁.numVars + n₂) := Fin.castAdd n₂
  let ι₂ : Fin T₂.numVars → Fin (T₁.numVars + n₂) := fun v => ι₂' (v.cast hn₂.symm)
  let drop₂ : Fin n₂ → Fin T₂.numVars := fun k => (drop₂' k).cast hn₂
  let φ : Fin (T₁.numVars + n₂) → Fin I.numVars := Fin.addCases φ₁ (φ₂ ∘ drop₂)
  let T : MultiSortedCSP :=
    ⟨T₁.numVars + n₂,
      List.ofFn (Fin.addCases (fun v : Fin T₁.numVars => T₁.domains.getD v.val [])
        (fun k => T₂.domains.getD (drop₂ k).val [])),
      T₁.constraints.map (reindexConstraint ι₁) ++ T₂.constraints.map (reindexConstraint ι₂)⟩
  have hι₂_u₂ : ι₂ u₂ = ι₁ u₁ := hι₂'_root
  have hι₂_drop (k : Fin n₂) : ι₂ (drop₂ k) = Fin.natAdd T₁.numVars k := by
    simpa only [ι₂, drop₂, Fin.cast_cast, Fin.cast_eq_self] using hι₂'_drop k
  have hφ₂ (v : Fin T₂.numVars) : φ (ι₂ v) = φ₂ v := by
    by_cases hv : v = u₂
    · rw [hv, hι₂_u₂]
      exact (Fin.addCases_left u₁).trans hφ_eq
    · obtain ⟨k, hk⟩ := hdrop'_surj (v.cast hn₂.symm) fun h =>
        hv (Fin.ext (congrArg (fun x : Fin (n₂ + 1) => x.val) h))
      rw [show v = drop₂ k from Fin.ext (congrArg (fun x : Fin (n₂ + 1) => x.val) hk), hι₂_drop]
      exact Fin.addCases_right k
  obtain ⟨hwfT, hlocT, hcovT⟩ := glue_acyclicCovering_wf_loc_cov drop₂ hwf₁ hwf₂ hloc₁ hloc₂
    hcov₁ hcov₂ Fin.addCases_left hφ₂
  have hlenT : T.constraints.length = T₁.constraints.length + T₂.constraints.length := by
    simp only [T, List.length_append, List.length_map]
  have hget₁ (k : ℕ) (hk : k < T₁.constraints.length) :
      T.constraints[k]'(by omega) = reindexConstraint ι₁ T₁.constraints[k] :=
    (List.getElem_append_left (by simpa only [List.length_map] using hk)).trans (List.getElem_map _)
  have hget₂ (k : ℕ) (hk : k < T₂.constraints.length) :
      T.constraints[T₁.constraints.length + k]'(by omega) =
        reindexConstraint ι₂ T₂.constraints[k] :=
    (List.getElem_append_right (by simp only [List.length_map]; omega)).trans (by
      simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map])
  let e₁ : T₁.incidenceGraph ↪g T.incidenceGraph :=
    incidenceGraphEmbeddingOfReindex (S := T₁) (T := T) (ι := ι₁)
      (κ := fun k => ⟨k.val, by omega⟩) (Fin.castAdd_injective T₁.numVars n₂)
      (fun _ _ h => Fin.ext (congrArg (fun x : Fin T.constraints.length => x.val) h)) hwf₁
      (fun k => hget₁ k.val k.isLt)
  let e₂ : T₂.incidenceGraph ↪g T.incidenceGraph :=
    incidenceGraphEmbeddingOfReindex (S := T₂) (T := T) (ι := ι₂)
      (κ := fun k => ⟨T₁.constraints.length + k.val, by omega⟩)
      (fun _ _ h => Fin.ext (congrArg (fun x : Fin (n₂ + 1) => x.val) (hι₂'_inj h)))
      (fun _ _ h => Fin.ext (Nat.add_left_cancel
        (congrArg (fun x : Fin T.constraints.length => x.val) h)))
      hwf₂ (fun k => hget₂ k.val k.isLt)
  have hconnT := glue_acyclicCovering_conn (u₁ := u₁) (u₂ := u₂) (u₀ := ι₁ u₁) hlenT hconn₁ hconn₂
    e₁ e₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl hι₂_u₂
    (Fin.addCases (fun v => Or.inl ⟨v, rfl⟩) (fun k => Or.inr ⟨drop₂ k, hι₂_drop k⟩))
  have hacycT := incidenceGraph_edgeSet_and_isAcyclic_of_rootGlue (by dsimp only [T]; omega) hlenT
    hget₁ hget₂ hwf₁ hwf₂ ⟨hconn₁, hacyc₁⟩ ⟨hconn₂, hacyc₂⟩ hconnT e₁ e₂
    (fun _ => ⟨rfl, fun _ => rfl⟩) (fun _ => ⟨rfl, fun _ => rfl⟩)
  exact ⟨T, φ, ι₁ u₁, ι₁, ι₂, hwfT, hlocT, hacycT, hconnT, hcovT, Fin.addCases_left u₁, rfl,
    hι₂_u₂, Fin.addCases_left, hφ₂, fun σ hσ =>
      ⟨reindexConstraint_solution_pullback hσ hcovT.1 Fin.addCases_left hwf₁ hcov₁
          (fun _ hc => List.mem_append_left _ (List.mem_map_of_mem hc)),
        reindexConstraint_solution_pullback hσ hcovT.1 hφ₂ hwf₂ hcov₂
          (fun _ hc => List.mem_append_right _ (List.mem_map_of_mem hc))⟩⟩

/-- Single-variable edgeless acyclic covering `(T₀, fun _ => y)` of a locally nonempty CSP `I`. -/
theorem singleVar_acyclicCovering {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    (hloc : I.isLocallyNonempty = true) (y : Fin I.numVars) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = y := by
  have hy : y.val < I.domains.length := hwf.1.symm ▸ y.isLt
  let T : MultiSortedCSP := ⟨1, [I.domains[y.val]], []⟩
  have hdom (v : Fin 1) : T.domSet d v.val = I.domSet d y.val := by
    rw [Nat.lt_one_iff.mp v.isLt]
    simp only [T, MultiSortedCSP.domSet, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_eq_getElem hy, Option.getD_some]
  have hwfT : T.WellFormed d :=
    ⟨rfl, fun _ hd => List.mem_singleton.mp hd ▸ hwf.2.1 _ (List.getElem_mem hy),
      fun _ h => nomatch h⟩
  obtain ⟨a₀, ha₀⟩ := ((I.isLocallyNonempty_iff hwf).mp hloc).1 y
  have hacyc : T.incidenceGraph.IsAcyclic := fun v p hp => by
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w _ h _ =>
      rcases v with _ | ⟨_, hk⟩
      · rcases w with _ | ⟨_, hl⟩
        · exact h
        · exact nomatch hl
      · exact nomatch hk
  refine ⟨T, fun _ => y, 0, hwfT,
    (MultiSortedCSP.isLocallyNonempty_iff hwfT).mpr
      ⟨fun v => (hdom v).symm ▸ ⟨a₀, ha₀⟩, fun _ h => nomatch h⟩,
    hacyc,
    { nonempty := ⟨.inl 0⟩
      preconnected := fun v w => by
        rcases v with v | ⟨_, hk⟩
        · rcases w with w | ⟨_, hl⟩
          · rw [Subsingleton.elim v w]
          · exact nomatch hl
        · exact nomatch hk },
    ⟨hdom, fun _ h => nomatch h⟩, rfl⟩

/-- Star-shaped connected acyclic covering consisting of a single constraint `c ∈ I.constraints`
with one fresh variable per scope position `Fin c.scope.length`. -/
theorem singleConstraint_acyclicCovering {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    (hloc : I.isLocallyNonempty = true) {c : MultiConstraint} (hc : c ∈ I.constraints) :
    let hsc := (hwf.2.2 c hc).1
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars)
      (κ : Fin c.scope.length → Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧
      (∀ j : Fin c.scope.length, φ (κ j) = ⟨c.scope[j.val], hsc _ (List.getElem_mem j.isLt)⟩) ∧
      ∀ σ ∈ T.solutionSet d, (σ ∘ κ) ∈ c.relSet d := by
  intro hsc
  let r := c.scope.length
  let φ : Fin r → Fin I.numVars := fun j => ⟨c.scope[j.val], hsc _ (List.getElem_mem j.isLt)⟩
  let c' : MultiConstraint := ⟨List.ofFn (fun j : Fin r => j.val), c.tuples⟩
  let T : MultiSortedCSP := ⟨r, List.ofFn (fun j => I.domains.getD (φ j).val []), [c']⟩
  have hlen : c'.scope.length = r := List.length_ofFn
  have hdomT (j : Fin r) : T.domSet d j.val = I.domSet d (φ j).val := by
    ext a
    rw [MultiSortedCSP.mem_domSet_iff_of_lt (by simp only [T, List.length_ofFn, j.isLt])]
    simp only [T, List.getElem_ofFn, MultiSortedCSP.domSet, Set.mem_ofPred_eq]
  have hwfT : T.WellFormed d :=
    ⟨List.length_ofFn, fun _ hd a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
        have hlt : (φ j).val < I.domains.length := hwf.1.symm ▸ (φ j).isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at ha
        exact hwf.2.1 _ (List.getElem_mem hlt) a ha,
      fun _ hcm => List.mem_singleton.mp hcm ▸
        ⟨fun _ hx => let ⟨j, hj⟩ := List.mem_ofFn.mp hx; hj ▸ j.isLt,
          fun t ht => ⟨((hwf.2.2 c hc).2 t ht).1.trans hlen.symm, ((hwf.2.2 c hc).2 t ht).2⟩⟩⟩
  have hlocT : T.isLocallyNonempty = true :=
    (MultiSortedCSP.isLocallyNonempty_iff hwfT).mpr
      ⟨fun j => hdomT j ▸ ((I.isLocallyNonempty_iff hwf).mp hloc).1 (φ j),
        fun _ hcm => List.mem_singleton.mp hcm ▸
          let ⟨t, ht⟩ := ((I.isLocallyNonempty_iff hwf).mp hloc).2 c hc
          ⟨_, (mem_relSet_mk_iff hlen.symm t).mp ht⟩⟩
  have hcovT : T.IsCovering d I φ :=
    ⟨hdomT, fun _ hcm => List.mem_singleton.mp hcm ▸
      ⟨c, hc, hlen.symm, fun j => by
          have hget : c'.scope[j.val] = j.val := List.getElem_ofFn j.isLt
          refine ⟨hget.symm ▸ (j.cast hlen).isLt, ?_⟩
          rw [show (⟨c'.scope[j.val], _⟩ : Fin r) = j.cast hlen from Fin.ext hget]
          rfl,
        fun t => mem_relSet_mk_iff hlen t⟩⟩
  let ctr : Fin T.numVars ⊕ Fin T.constraints.length := .inr ⟨0, Nat.zero_lt_one⟩
  have hk0 (k : Fin T.constraints.length) : k = ⟨0, Nat.zero_lt_one⟩ :=
    Fin.ext (Nat.lt_one_iff.mp k.isLt)
  have hreach : ∀ z, T.incidenceGraph.Reachable z ctr := by
    rintro (j | k)
    · exact SimpleGraph.Adj.reachable (List.mem_ofFn.mpr ⟨j, rfl⟩)
    · rw [hk0 k]
  have hconnT : T.incidenceGraph.Connected :=
    { nonempty := ⟨ctr⟩, preconnected := fun x y => (hreach x).trans (hreach y).symm }
  have hE_eq : T.incidenceGraph.edgeSet = (fun j : Fin r => s(Sum.inl j, ctr)) '' Set.univ := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    refine ⟨fun he => ?_, fun ⟨j, _, heq⟩ => heq ▸ List.mem_ofFn.mpr ⟨j, rfl⟩⟩
    match a, b with
    | .inl j, .inr k => exact ⟨j, trivial, by rw [hk0 k]⟩
    | .inr k, .inl j => exact ⟨j, trivial, by rw [hk0 k, Sym2.eq_swap]⟩
    | .inl _, .inl _ | .inr _, .inr _ => exact he.elim
  have hacycT : T.incidenceGraph.IsAcyclic := by
    refine (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconnT, ?_⟩).isAcyclic
    rw [Nat.card_coe_set_eq, hE_eq, Set.ncard_image_of_injective _ fun _ _ h =>
      (Sym2.eq_iff.mp h).elim (fun h1 => Sum.inl.inj h1.1) fun h1 => by
        dsimp only [ctr] at h1
        exact nomatch h1.1]
    simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    rfl
  refine ⟨T, φ, id, hwfT, hlocT, hacycT, hconnT, hcovT, fun _ => rfl, fun σ hσ => ?_⟩
  have hrel' := (mem_relSet_mk_iff hlen _).mp (hσ.2 c' List.mem_cons_self).2
  convert hrel' using 1
  funext i
  exact congrArg σ (Fin.ext (List.getElem_ofFn (i.cast hlen.symm).isLt).symm)

end

/-! ### Internal helpers: incidence-tree propagation and pair extension -/

/-- Data attached to vertices of a CSP's bipartite incidence graph: domain elements on variable
vertices and satisfying tuples on constraint vertices. -/
abbrev IncidenceData (d : ℕ) (T : MultiSortedCSP)
    (u : Fin T.numVars ⊕ Fin T.constraints.length) : Type :=
  Sum.elim (fun x : Fin T.numVars => ↥(T.domSet d x.val))
    (fun k : Fin T.constraints.length => ↥(T.constraints[k].relSet d)) u

/-- Incidence agreement along an edge of `T.incidenceGraph`: the constraint tuple matches the
variable value at its first scope occurrence. -/
def IncidenceAgrees {d : ℕ} {T : MultiSortedCSP}
    {u w : Fin T.numVars ⊕ Fin T.constraints.length} :
    T.incidenceGraph.Adj u w → IncidenceData d T u → IncidenceData d T w → Prop :=
  match u, w with
  | .inl x, .inr k => fun h b t =>
    t.val ⟨T.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr h⟩ = b.val
  | .inr k, .inl x => fun h t b =>
    t.val ⟨T.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr h⟩ = b.val
  | .inl _, .inl _ | .inr _, .inr _ => fun h _ _ => h.elim

/-- One-step 1-consistent propagation of `IncidenceData` across an edge of `T.incidenceGraph`. -/
noncomputable def incidenceStep {d : ℕ} {T : MultiSortedCSP} (h1c : T.Is1Consistent d) :
    ∀ (u w : Fin T.numVars ⊕ Fin T.constraints.length) (h : T.incidenceGraph.Adj u w)
      (dw : IncidenceData d T w), {du : IncidenceData d T u // IncidenceAgrees h du dw}
  | .inl x, .inr k, h, t =>
    let i : Fin _ := ⟨T.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr h⟩
    ⟨⟨t.val i, congrArg (T.domSet d) (List.getElem_idxOf i.isLt) ▸
      (h1c.1 _ (List.getElem_mem k.isLt) t.val t.property).1 i⟩, rfl⟩
  | .inr k, .inl x, h, b =>
    let i : Fin _ := ⟨T.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr h⟩
    let hex := h1c.2 _ (List.getElem_mem k.isLt) i b.val
      (congrArg (T.domSet d) (List.getElem_idxOf i.isLt).symm ▸ b.property)
    ⟨⟨hex.choose, hex.choose_spec.1⟩, hex.choose_spec.2⟩
  | .inl _, .inl _, h, _ | .inr _, .inr _, h, _ => h.elim

/-- Converts a simple path in a 1-consistent tree-incidence CSP `T` from `.inl y` to `.inl v₁`
into a `List PathStep` witnessing `T.IsPath`, and lifts any `(ay, a) ∈ pathRel d ps` to a
parent-consistent `IncidenceData` assignment on `q.support`. -/
theorem incidencePath_exists_pathSteps_and_data {d : ℕ} {T : MultiSortedCSP}
    (h1c : T.Is1Consistent d) (hT : T.incidenceGraph.IsTree) {v₁ : Fin T.numVars} {a : Fin d}
    (n : ℕ) {y : Fin T.numVars} (q : T.incidenceGraph.Walk (.inl y) (.inl v₁))
    (hlen : q.length = n) (hq : q.IsPath) :
    ∃ ps : List PathStep, T.IsPath y.val v₁.val ps ∧
      ∀ {ay : Fin d}, (ay, a) ∈ pathRel d ps → ay ∈ T.domSet d y.val →
      ∃ f : ∀ u, u ∈ q.support → IncidenceData d T u,
        (f (.inl y) q.start_mem_support).val = ay ∧
        (f (.inl v₁) q.end_mem_support).val = a ∧
        ∀ u (hu : u ∈ q.support) (hne : u ≠ .inl v₁),
          ∃ hp : hT.parent (.inl v₁) u ∈ q.support,
            IncidenceAgrees (hT.adj_parent (.inl v₁) hne)
              (f u hu) (f (hT.parent (.inl v₁) u) hp) := by
  classical
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    cases q with
    | nil =>
      exact ⟨[], rfl, fun hrel hay =>
        ⟨fun u hu => List.mem_singleton.mp hu ▸ ⟨_, hay⟩, rfl, hrel,
          fun u hu hne => absurd (List.mem_singleton.mp hu) hne⟩⟩
    | @cons _ m _ h1 q1 =>
      cases m with
      | inl _ => exact h1.elim
      | inr k =>
        cases q1 with
        | @cons _ m2 _ h2 q2 =>
          cases m2 with
          | inr _ => exact h2.elim
          | inl z =>
            let i : Fin _ := ⟨T.constraints[k].scope.idxOf y.val, List.idxOf_lt_length_iff.mpr h1⟩
            let j : Fin _ := ⟨T.constraints[k].scope.idxOf z.val, List.idxOf_lt_length_iff.mpr h2⟩
            obtain ⟨ps2, hps2, hfix2⟩ :=
              ih q2.length (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
                q2 rfl hq.of_cons.of_cons
            refine ⟨⟨T.constraints[k], i.val, j.val⟩ :: ps2,
              ⟨z.val, ⟨List.getElem_mem k.isLt, ⟨i.isLt, List.getElem_idxOf i.isLt⟩,
                ⟨j.isLt, List.getElem_idxOf j.isLt⟩⟩, hps2⟩,
              fun ⟨_, ⟨_, _, t, ht, hti, htj⟩, hrel2⟩ hay => ?_⟩
            dsimp only at hti htj
            obtain ⟨f2, hf2s, hf2e, hf2p⟩ := hfix2 hrel2
              (htj ▸ (incidenceStep h1c (.inl z) (.inr k) h2 ⟨t, ht⟩).val.property)
            have hnd := hq.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
            let f : ∀ u, u ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 q2)).support →
                IncidenceData d T u := fun u hu =>
              if huy : u = .inl y then huy ▸ ⟨_, hay⟩
              else if huk : u = .inr k then huk ▸ ⟨t, ht⟩
              else f2 u
                ((List.mem_cons.mp ((List.mem_cons.mp hu).resolve_left huy)).resolve_left huk)
            have hfy : f (.inl y) (List.mem_cons_self ..) = ⟨_, hay⟩ := dite_eq_left rfl
            have hfk : f (.inr k) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) = ⟨t, ht⟩ :=
              (dite_eq_right (by rintro ⟨⟩)).trans (dite_eq_left rfl)
            let lift {u} (hu : u ∈ q2.support) :=
              List.mem_cons_of_mem (.inl y) (List.mem_cons_of_mem (.inr k) hu)
            have hfq2 {u} (hu : u ∈ q2.support) : f u (lift hu) = f2 u hu := by
              simp only [f, show u ≠ .inl y from fun h => hnd.1.2 (h ▸ hu),
                show u ≠ .inr k from fun h => hnd.2.1 (h ▸ hu), ↓reduceDIte]
            refine ⟨f, congrArg (fun d : IncidenceData d T (.inl y) => d.val) hfy,
              (congrArg (fun d : IncidenceData d T (.inl v₁) => d.val)
                (hfq2 q2.end_mem_support)).trans hf2e, fun u hu hne => ?_⟩
            have hpar_ok {u w} (hp : hT.parent (.inl v₁) u = w) (hu) (hne : u ≠ .inl v₁) (hw)
                (hag : IncidenceAgrees (hp ▸ hT.adj_parent (.inl v₁) hne) (f u hu) (f w hw)) :
                ∃ hp', IncidenceAgrees (hT.adj_parent (.inl v₁) hne)
                  (f u hu) (f (hT.parent (.inl v₁) u) hp') := by
              cases hp
              exact ⟨hw, hag⟩
            rcases List.mem_cons.mp hu with rfl | hu1
            · exact hpar_ok (Cslib.ForMathlib.SimpleGraph.IsTree.parent_eq_of_cons hT (.inl v₁) hq)
                (List.mem_cons_self ..) hne (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                (by rw [hfy, hfk]; exact hti)
            · rcases List.mem_cons.mp hu1 with rfl | hu2
              · exact hpar_ok
                  (Cslib.ForMathlib.SimpleGraph.IsTree.parent_eq_of_cons hT (.inl v₁) hq.of_cons)
                  (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hne (lift q2.start_mem_support)
                  (by rw [hfk, hfq2 q2.start_mem_support]; exact htj.trans hf2s.symm)
              · obtain ⟨hp2, hag2⟩ := hf2p u hu2 hne
                exact ⟨lift hp2, by rw [hfq2 hu2, hfq2 hp2]; exact hag2⟩

/-- Extends a parent-consistent `IncidenceData` assignment on a parent-closed set containing `root`
in a 1-consistent tree-incidence CSP `T` to a global solution of `T`. -/
theorem incidenceTree_extend_from_support {d : ℕ} {T : MultiSortedCSP}
    (hwfT : T.WellFormed d) (h1cT : T.Is1Consistent d) (hT : T.incidenceGraph.IsTree)
    (root : Fin T.numVars ⊕ Fin T.constraints.length)
    (S : Set (Fin T.numVars ⊕ Fin T.constraints.length)) (hroot : root ∈ S)
    (f : ∀ u, u ∈ S → IncidenceData d T u)
    (hfPar : ∀ u (hu : u ∈ S) (hne : u ≠ root),
      ∃ hp : hT.parent root u ∈ S,
        IncidenceAgrees (hT.adj_parent root hne) (f u hu) (f (hT.parent root u) hp)) :
    ∃ σ ∈ T.solutionSet d, ∀ x (hx : Sum.inl x ∈ S), σ x = (f (.inl x) hx).val := by
  classical
  have hscope (k : Fin T.constraints.length) (i : Fin T.constraints[k].scope.length) :
      T.constraints[k].scope[i.val] < T.numVars :=
    (hwfT.2.2 T.constraints[k] (List.getElem_mem k.isLt)).1 _ (List.getElem_mem i.isLt)
  let assign : (u : Fin T.numVars ⊕ Fin T.constraints.length) → IncidenceData d T u :=
    (measure fun u => (hT.pathTo root u).length).wf.fix fun u ih =>
      if hu : u ∈ S then f u hu
      else
        have hne : u ≠ root := fun hr => hu (hr.symm ▸ hroot)
        (incidenceStep h1cT u (hT.parent root u) (hT.adj_parent root hne)
          (ih (hT.parent root u) (Nat.lt_of_succ_le (hT.length_pathTo_parent root hne).le))).val
  have hassign_of_mem {u} (hu : u ∈ S) : assign u = f u hu :=
    (WellFounded.fix_eq ..).trans (dite_eq_left hu)
  have hpar_ok {x} (hne : x ≠ root) (hx : T.incidenceGraph.Adj x (hT.parent root x)) :
      IncidenceAgrees hx (assign x) (assign (hT.parent root x)) := by
    by_cases hm : x ∈ S
    · obtain ⟨hp, hag⟩ := hfPar x hm hne
      rw [hassign_of_mem hm, hassign_of_mem hp]
      exact hag
    · rw [show assign x = (incidenceStep h1cT x (hT.parent root x) hx
          (assign (hT.parent root x))).val from (WellFounded.fix_eq ..).trans (dite_eq_right hm)]
      exact (incidenceStep h1cT x (hT.parent root x) hx (assign (hT.parent root x))).property
  have hassign_adj {u w} (h : T.incidenceGraph.Adj u w) :
      IncidenceAgrees h (assign u) (assign w) := by
    rcases (hT.adj_iff_parent root).mp h with ⟨hne, hpar⟩ | ⟨hne, hpar⟩
    · cases hpar
      exact hpar_ok hne h
    · cases hpar
      have hag_symm {a b} (hab : T.incidenceGraph.Adj a b) {da : IncidenceData d T a}
          {db : IncidenceData d T b} :
          IncidenceAgrees hab da db → IncidenceAgrees hab.symm db da := by
        cases a <;> cases b <;> first | exact hab.elim | exact id
      exact hag_symm h.symm (hpar_ok hne h.symm)
  refine ⟨fun x => (assign (.inl x)).val, ⟨fun x => (assign (.inl x)).property, fun c hc => ?_⟩,
    fun x hx => congrArg Subtype.val (hassign_of_mem hx)⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨hscope ⟨k, hk⟩, ?_⟩
  convert (assign (.inr ⟨k, hk⟩)).property using 1
  funext i
  let x : Fin T.numVars := ⟨T.constraints[k].scope[i.val], hscope ⟨k, hk⟩ i⟩
  let j : Fin T.constraints[k].scope.length :=
    ⟨T.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr (List.getElem_mem i.isLt)⟩
  exact (((h1cT.1 _ (List.getElem_mem hk) _ (assign (.inr ⟨k, hk⟩)).property).2 i j
    (List.getElem_idxOf j.isLt).symm).trans
    (hassign_adj (show T.incidenceGraph.Adj (.inl x) (.inr ⟨k, hk⟩) from
      List.getElem_mem i.isLt))).symm

public section

/-- In a 1-consistent, well-formed, connected acyclic CSP `T`, any pair of values `(a₁, a₂)` at
variables `(v₁, v₂)` with `a₂ ∈ T.domSet d v₂.val` that is compatible along every `T`-path from
`v₂` to `v₁` extends to a global solution of `T`. -/
theorem acyclic_pair_extends_of_pathRel {d : ℕ} {T : MultiSortedCSP}
    (hwfT : T.WellFormed d) (h1cT : T.Is1Consistent d)
    (hacyc : T.incidenceGraph.IsAcyclic) (hconn : T.incidenceGraph.Connected)
    (v₁ v₂ : Fin T.numVars) {a₁ a₂ : Fin d}
    (ha₂ : a₂ ∈ T.domSet d v₂.val)
    (hpath : ∀ ps : List PathStep, T.IsPath v₂.val v₁.val ps → (a₂, a₁) ∈ pathRel d ps) :
    ∃ σ ∈ T.solutionSet d, σ v₁ = a₁ ∧ σ v₂ = a₂ := by
  let hT : T.incidenceGraph.IsTree := ⟨hconn, hacyc⟩
  let q := hT.pathTo (.inl v₁) (.inl v₂)
  obtain ⟨ps, hps, hfix⟩ := incidencePath_exists_pathSteps_and_data h1cT hT (a := a₁) q.length q rfl
    (hT.isPath_pathTo (.inl v₁) (.inl v₂))
  obtain ⟨f, hf2, hf1, hfPar⟩ := hfix (hpath ps hps) ha₂
  obtain ⟨σ, hσ, hσf⟩ := incidenceTree_extend_from_support hwfT h1cT hT (.inl v₁)
    {u | u ∈ q.support} q.end_mem_support f hfPar
  exact ⟨σ, hσ, (hσf v₁ q.end_mem_support).trans hf1, (hσf v₂ q.start_mem_support).trans hf2⟩

end

end Cslib.Complexity.FinCSP
