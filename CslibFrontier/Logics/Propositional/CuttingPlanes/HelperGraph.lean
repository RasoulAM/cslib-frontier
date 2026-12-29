/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes.LinkedCliqueColoring
public import CslibFrontier.Logics.Propositional.CuttingPlanes.LocalSlack
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Local graph hypotheses in linked clique-coloring

The private families in `cliqueWithHelpers` and `coloringWithHelpers`
can index all Boolean predicates of their respective local inputs.
The goal is a line bound. The size of this catalog and the cost of checking
local consequences are not part of that measure.
-/

namespace Cslib.Logic.PL.CuttingPlanes.Local
open Finset BitString BitString.Graph
noncomputable section

/-- Split an inequality into its `Y` block, with bound `b`, and the rest. -/
private theorem split_coeff {E Y Z : Type} (L : Ineq (E ⊕ (Y ⊕ Z))) (b : ℤ) :
    ∃ (M : Ineq Y) (N : Ineq (E ⊕ Z)),
      M.bound = b ∧ L = (M.relabel Sum.inr).relabel (Sum.map id Sum.inl) +
        N.relabel (Sum.map id Sum.inr) ∧
      ∀ y, M.coeff y = L.coeff (.inr (.inl y)) := by
  -- Move the `Y` block to the front, then restrict to the two blocks.
  let e : E ⊕ (Y ⊕ Z) ≃ Y ⊕ (E ⊕ Z) := (Equiv.sumAssoc E Y Z).symm.trans
    (((Equiv.sumComm E Y).sumCongr (Equiv.refl Z)).trans (Equiv.sumAssoc Y E Z))
  let parts := Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.domCongr e L.coeff)
  have split : L.coeff = (Finsupp.domCongr e).symm (.sumElim parts.1 parts.2) :=
    ((Finsupp.domCongr e).symm_apply_apply _).symm.trans
      (congrArg _ (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply _).symm)
  have left : ⇑e.symm ∘ Sum.inl = Sum.map id Sum.inl ∘ Sum.inr := by
    funext y
    rfl
  have right : ⇑e.symm ∘ Sum.inr = Sum.map id Sum.inr := by
    funext x
    rcases x with x | x <;> rfl
  refine ⟨⟨parts.1, b⟩, ⟨parts.2, L.bound - b⟩, rfl, Ineq.ext ?_ (by simp), fun _ => rfl⟩
  rw [Ineq.coeff_add, Ineq.relabel_relabel, Ineq.coeff_relabel, Ineq.coeff_relabel, split,
    Finsupp.sumElim_eq_add, map_add, Finsupp.domCongr_symm, Finsupp.domCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
    left, right]

private theorem split_valid {E Y Z A B : Type} [Finite Y]
    [Finite A] [Nonempty A] (l : A → Y → Bool) (r : B → E ⊕ Z → Bool)
    (L : Ineq (E ⊕ (Y ⊕ Z)))
    (valid : ∀ a b, L.Holds (Sum.elim (r b ∘ Sum.inl) (Sum.elim (l a) (r b ∘ Sum.inr)))) :
    ∃ (M : Ineq Y) (N : Ineq (E ⊕ Z)),
      (∀ a, M.Holds (l a)) ∧ (∀ b, N.Holds (r b)) ∧
      L = (M.relabel Sum.inr).relabel (Sum.map id Sum.inl) + N.relabel (Sum.map id Sum.inr) := by
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  let val (a) := ∑ y, L.coeff (.inr (.inl y)) * (l a y).toInt
  obtain ⟨a, _, best⟩ := exists_min_image univ val univ_nonempty
  obtain ⟨M, N, mb, eq, coeff⟩ := split_coeff L (val a)
  have he (x) : M.lhs (l x) = val x := by simp [Ineq.lhs_eq_sum, coeff, val]
  refine ⟨M, N, fun x => ?_, fun b => ?_, eq⟩
  · rw [Ineq.Holds, mb, he]
    exact best x (mem_univ _)
  · have h := valid a b
    rw [eq, Ineq.Holds, Ineq.lhs_add, Ineq.bound_add] at h
    have e : Sum.elim (r b ∘ Sum.inl) (r b ∘ Sum.inr) = r b := by
      funext i
      cases i <;> rfl
    simp only [Ineq.lhs_relabel, Ineq.bound_relabel, Sum.elim_comp_map, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Function.comp_id, he, e, mb] at h
    exact le_of_add_le_add_left h

/-- Left assignment before extending the graph. -/
public abbrev Pick (n k : ℕ) := Fin k × Fin n → Bool

/-- Right assignment including the independent copies of the communicated bits. -/
public structure Side (n c g : ℕ) where
  /-- Shared graph bits. -/
  edges : BitString (edgeCount n)
  /-- Private coloring bits. -/
  colors : Fin n × Fin c → Bool
  /-- Received copy of the message. -/
  word : BitString g
  deriving Fintype

variable {n k c g : ℕ}

/-- Private lookup table of the clique witness. -/
@[expose] public def sender (q : Pick n k) (p : Pick n k → Bool) := p q

/-- Private lookup table of the graph, coloring and received message. -/
@[expose] public def receiver (x : BitString (edgeCount n)) (z : Fin n × Fin c → Bool)
    (w : BitString g) (p : Side n c g → Bool) := p ⟨x, z, w⟩

/-- Variables on the left side, including the original clique witness. -/
public abbrev Left (n k : ℕ) := (Fin k × Fin n) ⊕ (Pick n k → Bool)

/-- Variables on the right side apart from the shared graph. -/
public abbrev Right (n c g : ℕ) := (Fin n × Fin c) ⊕ (Fin g ⊕ (Side n c g → Bool))

/-- The combined variable space in the linked system. -/
public abbrev Vars (n k c g : ℕ) := Fin (edgeCount n) ⊕ (Left n k ⊕ Right n c g)

/-- Install one copy equality per communicated bit. -/
@[expose] public def system (c : ℕ) (send : Pick n k → BitString g) : Set (Ineq (Vars n k c g)) :=
  LinkedSystem (cliqueWithHelpers sender) (coloringWithHelpers receiver)
    (fun i => Sum.inr (fun q => send q i)) (Sum.inr ∘ Sum.inl)

/-- Values of all variables before imposing the links. -/
@[expose] public def sample (q : Pick n k) (y : Side n c g) : Vars n k c g → Bool :=
  Sum.elim y.edges (Sum.elim (Sum.elim q (sender q))
    (Sum.elim y.colors (Sum.elim y.word (receiver y.edges y.colors y.word))))

public theorem complete (c : ℕ) (send : Pick n k → BitString g) :
    Complete (system c send) sample := by
  classical
  refine ⟨fun L valid => ?_, fun f => ⟨.inr (.inl (.inr f)), fun _ _ => rfl⟩,
    fun f => ⟨.inr (.inr (.inr (.inr f))), fun _ _ => rfl⟩⟩
  let l := fun q : Pick n k => Sum.elim q (sender q)
  let r := fun y : Side n c g => Sum.elim y.edges
    (Sum.elim y.colors (Sum.elim y.word (receiver y.edges y.colors y.word)))
  obtain ⟨M, N, left, right, eq⟩ := split_valid l r L valid
  rw [eq]
  refine (DerivableInSize.hyp ?_).add (.hyp ?_)
  · exact .inl (.inl ⟨_, .inr ⟨_, left, rfl⟩, rfl⟩)
  · exact .inl (.inr ⟨_, .inr (fun x z w => right ⟨x, z, w⟩), rfl⟩)

/-- Equality of each communicated bit, directly from the two link lines. -/
public theorem link_equal (c : ℕ) (send : Pick n k → BitString g) (i : Fin g) :
    Equal (system c send) sample 1 (fun q => (send q i).toInt)
      (fun y : Side n c g => (y.word i).toInt) := by
  let L : Bool → Ineq (Vars n k c g) := fun d =>
    (⟨Finsupp.single (.inr (.inl (.inr fun q => send q i))) (if d then 1 else -1), 0⟩ :
      Ineq (Vars n k c g)) +
    ⟨Finsupp.single (.inr (.inr (.inr (.inl i)))) (if d then -1 else 1), 0⟩
  have proof (d) : DerivableInSize (system c send) (L d) 1 :=
    .hyp (.inr ⟨i, d, rfl⟩)
  have val (d x) (y : Side n c g) : (L d).slack (sample x y) =
      (if d then (send x i).toInt - (y.word i).toInt else (y.word i).toInt - (send x i).toInt) := by
    unfold L
    rw [Ineq.slack, Ineq.lhs_add, Ineq.lhs_mk_single, Ineq.lhs_mk_single, Ineq.bound_add]
    change (if d then 1 else (-1 : ℤ)) * (send x i).toInt +
      (if d then (-1 : ℤ) else 1) * (y.word i).toInt - (0 + 0) = _
    cases d <;> simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] <;> omega
  exact ⟨⟨_, proof true, val true⟩, ⟨_, proof false, val false⟩⟩

/-- Equality of the natural numbers represented by the linked binary strings. -/
public theorem message_equal (c : ℕ) (send : Pick n k → BitString g) :
    Equal (system c send) sample (3 + g * 5) (fun q => ((equivFin g (send q)).val : ℤ))
      (fun y : Side n c g => ((equivFin g y.word).val : ℤ)) := by
  have eq := Equal.sum (complete c send) univ _ _
    (fun i _ => (link_equal c send i).scale (complete c send) (2 ^ i.val))
  have bit (b : Bool) : (b.toNat : ℤ) = b.toInt := by cases b <;> rfl
  have val (x : BitString g) : ((equivFin g x).val : ℤ) =
      ∑ i, (↑(2 ^ i.val : ℕ) : ℤ) * (x i).toInt := by
    rw [val_equivFin_eq_sum, Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_mul, bit, mul_comm]
  simpa only [val, card_univ, Fintype.card_fin] using eq

end
end Cslib.Logic.PL.CuttingPlanes.Local
