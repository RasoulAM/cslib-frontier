/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Operator.DeterministicTransitiveClosure
public import CslibFrontier.Logics.FirstOrder.Operator.TransitiveClosure.Positive
import CslibFrontier.Logics.FirstOrder.Ordered.BitReachability

/-!
# Testing bits with a single positive closure over successor

A first-order successor formula suffices to read either value of an indexed bit. The test
defines zero by absence of a predecessor and one by being its successor. Its sole closure
has width three and works unchanged under ordinary and deterministic interpretations.

## Main definitions

* `formula`: given a successor formula, two terms and the requested Boolean answer, construct
  a positive FO(TC) test. No numeric symbols other than those in the arguments are used.

## Main results

* `positive_formula`: the closure occurs positively for either requested answer.
* `realize_formula_tc`, `realize_formula_dtc`: the test reads the requested bit on `Fin n`.

## References

* Original implementation of a three-register test. For the classical definability result
  see [N. Immerman, *Languages That Capture Complexity Classes*][Immerman1987], Lemma 3.2.
-/

public section

open FirstOrder Language Relation

namespace Cslib.Logic.FO.Ordered.BitReachability

variable {L : Language} {α : Type*} {Γ : List ℕ}

private noncomputable def twice (S : L.Formula (Fin 2)) : L.Formula (Fin 2) :=
  Formula.iExs (Fin 1) (S.relabel ![.inl 0, .inr 0] ⊓ S.relabel ![.inr 0, .inl 1])

private noncomputable def noPred (R : L.Formula (Fin 2)) (x : α) : L.Formula α :=
  (Formula.iExs (Fin 1) (R.relabel ![.inr 0, .inl x])).not

private noncomputable def edge (S : L.Formula (Fin 2)) : L.Formula (α ⊕ Fin (2 * 3)) :=
  let r : α ⊕ Fin (2 * 3) := .inr 0
  let j : α ⊕ Fin (2 * 3) := .inr 1
  let q : α ⊕ Fin (2 * 3) := .inr 2
  let r' : α ⊕ Fin (2 * 3) := .inr 3
  let j' : α ⊕ Fin (2 * 3) := .inr 4
  let q' : α ⊕ Fin (2 * 3) := .inr 5
  ((twice S).relabel ![r', r] ⊓ (varEq j' j ⊓ S.relabel ![q, q'])) ⊔
    (noPred (twice S) r ⊓ (varEq r' q ⊓ (S.relabel ![j', j] ⊓ noPred S q')))

private noncomputable def answer (S : L.Formula (Fin 2)) (b : Bool) (z a : α) : L.Formula α :=
  noPred S z ⊓ (if b then S.relabel ![z, a] else varEq a z)

/-- Choose zero, the requested bit and the final partial quotient, then ask for a path
from the initialized triple to this terminal triple. -/
noncomputable def formula (S : L.Formula (Fin 2)) (x i : L.Term α) (b : Bool) :
    Operator.Formula L TC.shape Γ α :=
  let z : α ⊕ Fin 3 := .inr 0
  let a : α ⊕ Fin 3 := .inr 1
  let q : α ⊕ Fin 3 := .inr 2
  .exs 3 (.conj (.ofFO (answer S b z a)) (TC.tc (k := 3) (.ofFO (edge S))
    (TC.pair ![x.relabel Sum.inl, i.relabel Sum.inl, .var z] ![.var a, .var z, .var q])))

/-- The formula for a zero bit also uses positive closure. -/
theorem positive_formula (S : L.Formula (Fin 2)) (x i : L.Term α) (b : Bool) :
    TC.Positive (formula (Γ := Γ) S x i b) true := by
  unfold formula
  rw [TC.positive_exs]
  exact ⟨trivial, rfl, trivial⟩

variable {n : ℕ} [L.Structure (Fin n)] {S : L.Formula (Fin 2)}
  (hs : ∀ v : Fin 2 → Fin n, S.Realize v ↔ (v 1).val = (v 0).val + 1)

private theorem realize_noPred {R : L.Formula (Fin 2)} {k : ℕ}
    (hr : ∀ v : Fin 2 → Fin n, R.Realize v ↔ (v 1).val = (v 0).val + k)
    (v : α → Fin n) (x : α) :
    (noPred R x).Realize v ↔ (v x).val < k := by
  simp only [noPred, Formula.realize_not, Formula.realize_iExs, Formula.realize_relabel,
    hr, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Sum.elim_inl,
    Sum.elim_inr]
  constructor
  · intro h
    by_contra! hn
    exact h ⟨fun _ => ⟨(v x).val - k, by omega⟩, (Nat.sub_add_cancel hn).symm⟩
  · rintro h ⟨w, hw⟩
    omega

include hs

private theorem realize_twice (v : Fin 2 → Fin n) :
    (twice S).Realize v ↔ (v 1).val = (v 0).val + 2 := by
  simp only [twice, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    hs, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Sum.elim_inl,
    Sum.elim_inr]
  constructor
  · rintro ⟨w, h, h'⟩
    omega
  · exact fun h => ⟨fun _ => ⟨(v 0).val + 1, by omega⟩, rfl, h⟩

private theorem realize_edge (v : α → Fin n) (s t : Fin 3 → Fin n) :
    (edge S).Realize (Sum.elim v (TC.pair s t)) ↔ Step s t := by
  simp only [edge, Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
    realize_twice hs, realize_varEq, realize_noPred (realize_twice hs), realize_noPred hs, hs,
    Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Sum.elim_inr]
  change ((s 0).val = (t 0).val + 2 ∧ t 1 = s 1 ∧ (t 2).val = (s 2).val + 1) ∨
    ((s 0).val < 2 ∧ t 0 = s 2 ∧ (s 1).val = (t 1).val + 1 ∧ (t 2).val < 1) ↔ _
  simp only [Nat.lt_one_iff, Step]

private theorem realize_answer (v : α → Fin n) (z a : α) (b : Bool) :
    (answer S b z a).Realize v ↔ (v z).val = 0 ∧ (v a).val = b.toNat := by
  cases b <;> simp only [answer, Bool.false_eq_true, ite_false, ite_true, Formula.realize_inf,
    Formula.realize_relabel, hs, realize_varEq, realize_noPred hs, Fin.ext_iff,
    Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Bool.toNat_true,
    Bool.toNat_false] <;> omega

omit hs in
private theorem bit_test (x i : Fin n) (b : Bool) :
    (∃ w : Fin 3 → Fin n, ((w 0).val = 0 ∧ (w 1).val = b.toNat) ∧
      ReflTransGen Step ![x, i, w 0] ![w 1, w 0, w 2]) ↔ x.val.testBit i.val = b := by
  have hn₀ := Nat.zero_lt_of_lt x.isLt
  let : NeZero n := ⟨hn₀.ne'⟩
  constructor
  · rintro ⟨w, ⟨hz, hb⟩, h⟩
    rw [show w 0 = 0 from Fin.ext hz] at h
    have ht := (reaches_iff_testBit x i (w 1) (by rw [hb]; exact b.toNat_lt)).mp ⟨_, h⟩
    have he := ht.trans hb
    cases b
    · exact Bool.toNat_eq_zero.mp he
    · exact Bool.toNat_eq_one.mp he
  · intro h
    have hb : b.toNat < n := by
      by_cases hn : 2 ≤ n
      · exact b.toNat_lt.trans_le hn
      rw [← h, show x.val = 0 by omega, Nat.zero_testBit, Bool.toNat_false]
      omega
    let a : Fin n := ⟨b.toNat, hb⟩
    obtain ⟨q, hq⟩ := (reaches_iff_testBit x i a b.toNat_lt).mpr (congrArg Bool.toNat h)
    exact ⟨![0, a, q], ⟨rfl, rfl⟩, hq⟩

omit hs in
private theorem realize_triple (v : α → Fin n) (x y z : L.Term α) :
    (fun i : Fin 3 => ((![x, y, z] : Fin 3 → L.Term α) i).realize v) =
      ![x.realize v, y.realize v, z.realize v] := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl

/-- With a successor formula over `Fin n`, ordinary closure tests either bit value. -/
theorem realize_formula_tc (x i : L.Term α) (b : Bool) (ρ : Operator.RelEnv Γ (Fin n))
    (v : α → Fin n) :
    (formula S x i b).Realize TC.interpretation ρ v ↔
      (x.realize v).val.testBit (i.realize v).val = b := by
  simp only [formula, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
    Operator.Formula.realize_ofFO, realize_answer hs, TC.realize_tc_pair, realize_edge hs,
    realize_triple, Term.realize_var, Term.realize_relabel, Sum.elim_comp_inl, Sum.elim_inr]
  exact bit_test _ _ _

/-- The same syntax under deterministic closure reads exactly the same bit. -/
theorem realize_formula_dtc (x i : L.Term α) (b : Bool) (ρ : Operator.RelEnv Γ (Fin n))
    (v : α → Fin n) :
    (formula S x i b).Realize DTC.interpretation ρ v ↔
      (x.realize v).val.testBit (i.realize v).val = b := by
  rw [← realize_formula_tc hs x i b ρ v]
  simp only [formula, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
    Operator.Formula.realize_ofFO, DTC.realize_tc_pair, TC.realize_tc_pair, realize_edge hs,
    DTC.deterministicReduct_eq_self rightUnique_step]

end Cslib.Logic.FO.Ordered.BitReachability
