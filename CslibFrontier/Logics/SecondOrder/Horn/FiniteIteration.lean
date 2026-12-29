/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.SecondOrder.Horn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Order.FiniteFixedPoint

/-!
# Finite Kleene iteration for existential second-order Horn sentences

On a finite structure `M`, the family of relation-variable interpretations
`∀ i : Φ.Var, Set (Fin (Φ.arity i) → M)` is order-isomorphic to the powerset of the finite type
`Σ i : Φ.Var, Fin (Φ.arity i) → M`, which has `Φ.groundAtomCount (Fintype.card M) =
∑ i, |M| ^ Φ.arity i` ground atoms. Applying the finite-powerset fixed-point bound
`OrderHom.iterate_card_bot_eq_lfp` shows that iterating `Φ.consequence M` from `⊥` reaches
`Φ.leastModel M` in at most `Φ.groundAtomCount (Fintype.card M)` rounds.

Combining this with `Sentence.realize_iff_leastModel` yields an exact finite-stage goal-firing
characterization of unsatisfiability (`not_realize_iff_goalFires_iterate`): a Horn sentence fails
to hold in `M` if and only if some goal clause fires on the finite Kleene iterate.

## Main definitions

* `Cslib.Logic.ESO.Horn.Sentence.groundAtomCount`: the total number `∑ i, n ^ Φ.arity i` of ground
  relational atoms on a universe of size `n`.
* `Cslib.Logic.ESO.Horn.Sentence.GoalFires`: some goal clause of `Φ` has a satisfying guard and
  body under a relation family `R`.

## Main results

* `Cslib.Logic.ESO.Horn.Sentence.iterate_consequence_bot_eq_leastModel`: iterating `Φ.consequence M`
  from `⊥` for `Φ.groundAtomCount (Fintype.card M)` rounds equals `Φ.leastModel M`.
* `Cslib.Logic.ESO.Horn.Sentence.iterate_consequence_bot_eq_leastModel_of_le`: every further
  iterate also equals `Φ.leastModel M`.
* `Cslib.Logic.ESO.Horn.Sentence.not_realize_iff_goalFires_leastModel`: `¬ Φ.Realize M` iff a
  goal clause fires on `Φ.leastModel M`.
* `Cslib.Logic.ESO.Horn.Sentence.not_realize_iff_goalFires_iterate`: `¬ Φ.Realize M` iff a goal
  clause fires on the finite Kleene iterate.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.3.
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Chapter 4.
-/

public section

universe u v w

namespace Cslib.Logic.ESO.Horn.Sentence

open FirstOrder Language

variable {L : Language.{u, v}}

/-- The total number of ground relational atoms `∑ i, n ^ Φ.arity i` of an SO∃-Horn sentence on a
universe of size `n`. -/
@[expose]
def groundAtomCount (Φ : Sentence L) [Fintype Φ.Var] (n : ℕ) : ℕ :=
  ∑ i : Φ.Var, n ^ Φ.arity i

/-- Some goal clause of `Φ` fires under relations `R` in `M`: some assignment activates it. -/
@[expose]
def GoalFires (Φ : Sentence L) (M : Type w) [L.Structure M]
    (R : ∀ i, Set (Fin (Φ.arity i) → M)) : Prop :=
  ∃ C ∈ Φ.clauses, C.head = none ∧ ∃ v : Fin C.width → M, C.Activates R v

/-- Order isomorphism between families of relations `∀ i, Set (Fin (Φ.arity i) → M)` and subsets of
the sigma type `Σ i, Fin (Φ.arity i) → M`. -/
private def relFamilyOrderIso (Φ : Sentence L) (M : Type w) :
    (∀ i, Set (Fin (Φ.arity i) → M)) ≃o Set (Σ i : Φ.Var, Fin (Φ.arity i) → M) where
  toFun R := {p | p.2 ∈ R p.1}
  invFun S i := {x | ⟨i, x⟩ ∈ S}
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro R₁ R₂
    constructor
    · intro h i x hx
      exact h (show (⟨i, x⟩ : Σ i, Fin (Φ.arity i) → M) ∈ {p | p.2 ∈ R₁ p.1} from hx)
    · rintro h ⟨i, x⟩ hx
      exact h i hx

private theorem card_sigma_groundAtoms (Φ : Sentence L) [Fintype Φ.Var] (M : Type w) [Fintype M] :
    Fintype.card (Σ i : Φ.Var, Fin (Φ.arity i) → M) = Φ.groundAtomCount (Fintype.card M) := by
  simp only [groundAtomCount, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]

variable {M : Type w} [L.Structure M]

/-- **Finite Kleene convergence for SO∃-Horn.** On a finite structure `M`, iterating
`Φ.consequence M` from `⊥` for `Φ.groundAtomCount (Fintype.card M)` rounds reaches
`Φ.leastModel M`. -/
theorem iterate_consequence_bot_eq_leastModel (Φ : Sentence L) [Fintype Φ.Var] [Fintype M] :
    ((Φ.consequence M)^[Φ.groundAtomCount (Fintype.card M)]) ⊥ = Φ.leastModel M := by
  let e := relFamilyOrderIso Φ M
  let g := e.conj (Φ.consequence M)
  have hsemi : Function.Semiconj e (Φ.consequence M) g := fun _ => rfl
  have hconj : e (((Φ.consequence M)^[Φ.groundAtomCount (Fintype.card M)]) ⊥) =
      (g^[Φ.groundAtomCount (Fintype.card M)]) ⊥ :=
    hsemi.iterate_right _ ⊥
  have hlfp : e (Φ.leastModel M) = g.lfp := by
    rw [leastModel]
    have hcomp : ((Φ.consequence M).comp e.symm.toOrderHom).comp e.toOrderHom =
        Φ.consequence M := by
      ext R i x
      change x ∈ Φ.consequence M (e.symm (e R)) i ↔ x ∈ Φ.consequence M R i
      rw [e.symm_apply_apply]
    have hroll := e.toOrderHom.map_lfp_comp ((Φ.consequence M).comp e.symm.toOrderHom)
    rw [hcomp] at hroll
    exact hroll
  apply e.injective
  rw [hconj, ← card_sigma_groundAtoms Φ M, g.iterate_card_bot_eq_lfp, hlfp]

/-- Every iterate at or beyond `Φ.groundAtomCount (Fintype.card M)` equals `Φ.leastModel M`. -/
theorem iterate_consequence_bot_eq_leastModel_of_le (Φ : Sentence L) [Fintype Φ.Var] [Fintype M]
    {t : ℕ} (ht : Φ.groundAtomCount (Fintype.card M) ≤ t) :
    ((Φ.consequence M)^[t]) ⊥ = Φ.leastModel M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_consequence_bot_eq_leastModel]
  exact Function.iterate_fixed (Φ.consequence M).map_lfp d

/-- An SO∃-Horn sentence fails in `M` iff some goal clause fires on `Φ.leastModel M`. -/
theorem not_realize_iff_goalFires_leastModel (Φ : Sentence L) :
    ¬ Φ.Realize M ↔ Φ.GoalFires M (Φ.leastModel M) := by
  rw [realize_iff_leastModel]
  simp only [Consistent, Clause.holds_iff_activates, GoalFires, not_forall]
  constructor
  · rintro ⟨C, hC, hh, v, hact, hbot⟩
    exact ⟨C, hC, hh, v, hact⟩
  · rintro ⟨C, hC, hh, v, hact⟩
    refine ⟨C, hC, hh, v, hact, ?_⟩
    rw [hh]
    exact id

/-- **Finite-stage goal-firing characterization.** On a finite structure `M`, an SO∃-Horn sentence
fails iff some goal clause fires on the Kleene iterate at `Φ.groundAtomCount (Fintype.card M)`. -/
theorem not_realize_iff_goalFires_iterate (Φ : Sentence L) [Fintype Φ.Var] [Fintype M] :
    ¬ Φ.Realize M ↔
      Φ.GoalFires M (((Φ.consequence M)^[Φ.groundAtomCount (Fintype.card M)]) ⊥) := by
  rw [not_realize_iff_goalFires_leastModel, iterate_consequence_bot_eq_leastModel]

end Cslib.Logic.ESO.Horn.Sentence
