/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card

import CslibFrontier.Logics.Polymorphism.Absorption
import CslibFrontier.Logics.Polymorphism.Cyclic.Affine
import CslibFrontier.Logics.Polymorphism.Cyclic.Smooth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Cyclic Terms and Weak Near-Unanimity Terms in Finite Idempotent Algebras

This module defines cyclic terms (`IdemAlg.IsCyclicTerm`, `IdemAlg.HasCyclicTerm`) and weak
near-unanimity (WNU) terms (`IdemAlg.IsWNUTerm`, `IdemAlg.HasWNUTerm`) for idempotent algebras
`IdemAlg sig α`, and establishes the Barto–Kozik Cyclic Term Theorem and the Taylor–WNU
equivalence for finite idempotent algebras:

* Every finite idempotent algebra admitting a Taylor term has a `p`-ary cyclic term for every
  prime `p > Nat.card α` ([Barto and Kozik][BartoKozik2012], Section 4 Theorem 4.1 and Section 4.1
  Theorem 4.2, p. 19).
* A finite idempotent algebra admits a Taylor term if and only if it admits a WNU term
  (Maróti–McKenzie, via [Barto and Kozik][BartoKozik2012], Section 4.2 Corollary 4.17, p. 25;
  alongside [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Theorem 41,
  p. 18). Siggers-term equivalence is not proved here.

## Arity and boundary conventions

Both `IdemAlg.IsCyclicTerm` and `IdemAlg.IsWNUTerm` explicitly require `2 ≤ k`, excluding the
vacuous unary identity on carriers of size at least `2`. Empty and subsingleton carriers still
satisfy `HasCyclicTerm p` (for every prime `p`, hence `2 ≤ p`) and `HasWNUTerm` (at `k = 2`) via
`.var 0`.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsCyclicTerm`: formal `k`-ary term (`2 ≤ k`) invariant under
  cyclic shift of arguments in `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.HasCyclicTerm`: existence of a `k`-ary cyclic term in `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsWNUTerm`: formal `k`-ary term (`2 ≤ k`) satisfying the weak
  near-unanimity identities `t(x, …, y, …, x) = t(x, …, x, …, y)` in `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.HasWNUTerm`: existence of a WNU term in `A`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isTaylorTerm_of_isWNUTerm`: unconditional implication from
  weak near-unanimity terms to Taylor terms.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_cyclicTerm_of_hasTaylorTerm`: Barto–Kozik Cyclic Term
  Theorem ([Barto and Kozik][BartoKozik2012], Section 4 Theorem 4.1 / Section 4.1 Theorem 4.2,
  proved via Definition 4.3 and Lemma 4.4, pp. 19–24).
* `Cslib.Logic.Polymorphism.IdemAlg.hasTaylorTerm_iff_hasWNUTerm`: equivalence of Taylor and WNU
  terms on finite idempotent algebras (Maróti–McKenzie, via [Barto and Kozik][BartoKozik2012],
  Section 4.2 Corollary 4.17, p. 25; alongside
  [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Theorem 41, p. 18).

## Proof outline

By [Barto and Kozik][BartoKozik2012], Section 4.1 Lemma 4.4 (p. 20), it suffices to show that every
nonempty cyclic subalgebra `R ⊆ A.pow p` contains a constant tuple (strong induction on
`Nat.card α`). Passing to a congruence quotient reduces to simple `A`, and subdirectness plus
minimality reduces to the case where `R` avoids every proper `C^p`. If `A.IsAbsFree`,
`exists_const_of_cyclic_subalg_absFree` finishes; otherwise (`¬ A.IsAbsFree`), we follow the proof
of [Barto and Kozik][BartoKozik2012], Section 4.1 Theorem 4.2 (pp. 21–24) using Section 2.3
Proposition 2.15 (pp. 12–14): by induction on `n` (`1 ≤ n ≤ p`), the `n`-th prefix projection `R_n`
satisfies `(P1)` some `I ◁◁ A` has `I^n ⊆ R_n` and `(P2)` every product box of minimal absorbing
subalgebras meeting `R_n` lies wholly in `R_n`. In the step `n → n + 1`, Claims 4.7 and 4.9–4.11
show the extension relation `R_{n+1} ⊆ R_n × A` is linked (via the interior-`I` stride relation and
minimal-absorbing chains), Proposition 2.15(iii) yields `(P2)` for `n + 1`, and Claims 4.13–4.14
together with `exists_loop_in_minAbs_of_smooth_algLen_one` yield a loop in a minimal absorbing
subalgebra of `R_n` on the shift digraph, giving `(P1)` for `n + 1`. At `n = p`, `I^p ⊆ R` gives a
contradiction.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism

open FirstOrder.Language

universe u

namespace IdemAlg

public section

/-- A formal `k`-ary term `t` is cyclic in `A` if `2 ≤ k` and evaluating `t` is invariant under
one-step cyclic shift of its arguments [Barto and Kozik][BartoKozik2012], Section 4. -/
@[expose] def IsCyclicTerm {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) {k : ℕ}
    (t : sig.toLanguage.Term (Fin k)) : Prop :=
  2 ≤ k ∧ ∀ x : Fin k → α,
    A.eval t (fun i => x ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = A.eval t x

/-- `A` admits a `k`-ary cyclic term. -/
@[expose] def HasCyclicTerm {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (k : ℕ) : Prop :=
  ∃ t : sig.toLanguage.Term (Fin k), A.IsCyclicTerm t

/-- A formal `k`-ary term `t` is a weak near-unanimity (WNU) term in `A` if `2 ≤ k` and all
single-dissenter evaluations `t(x, …, y, …, x)` agree
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4. -/
@[expose] def IsWNUTerm {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) {k : ℕ}
    (t : sig.toLanguage.Term (Fin k)) : Prop :=
  2 ≤ k ∧ ∀ (x y : α) (i j : Fin k),
    A.eval t (Function.update (fun _ => x) i y) = A.eval t (Function.update (fun _ => x) j y)

/-- `A` admits a weak near-unanimity term (of some arity `k ≥ 2`). -/
@[expose] def HasWNUTerm {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∃ (k : ℕ) (t : sig.toLanguage.Term (Fin k)), A.IsWNUTerm t

/-- Every cyclic term of an idempotent algebra is a weak near-unanimity term. -/
private theorem isWNUTerm_of_isCyclicTerm {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {k : ℕ}
    {t : sig.toLanguage.Term (Fin k)} (hc : A.IsCyclicTerm t) :
    A.IsWNUTerm t := by
  refine ⟨hc.1, fun x y i j => ?_⟩
  have hstep : ∀ (a : ℕ) (ha : a + 1 < k),
      A.eval t (Function.update (fun _ => x) ⟨a, Nat.lt_of_succ_lt ha⟩ y) =
      A.eval t (Function.update (fun _ => x) ⟨a + 1, ha⟩ y) := by
    intro a ha
    rw [← hc.2 (Function.update (fun _ => x) ⟨a + 1, ha⟩ y)]
    congr 1
    funext r
    by_cases hr : r = ⟨a, Nat.lt_of_succ_lt ha⟩
    · subst hr
      simp only [Nat.mod_eq_of_lt ha, Function.update_self]
    · have hne : (⟨(r.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩ : Fin k) ≠
          ⟨a + 1, ha⟩ := by
        intro heq
        have hval : (r.val + 1) % k = a + 1 := congrArg Fin.val heq
        have hlt := r.isLt
        apply hr
        apply Fin.ext
        change r.val = a
        by_cases h1 : r.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1] at hval
          omega
        · rw [show r.val + 1 = k by omega, Nat.mod_self] at hval
          omega
      simp only [Function.update_of_ne hr, Function.update_of_ne hne]
  have hzero : ∀ (m : ℕ) (hm : m < k),
      A.eval t (Function.update (fun _ => x) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩ y) =
      A.eval t (Function.update (fun _ => x) ⟨m, hm⟩ y) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (ih (Nat.lt_of_succ_lt hm)).trans (hstep m hm)
  exact (hzero i.val i.isLt).symm.trans (hzero j.val j.isLt)

/-- Every weak near-unanimity term of an idempotent algebra is a Taylor term. -/
theorem isTaylorTerm_of_isWNUTerm {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {k : ℕ}
    {t : sig.toLanguage.Term (Fin k)} (hw : A.IsWNUTerm t) :
    A.IsTaylorTerm t := by
  intro i
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hw.1
  obtain ⟨j, hji⟩ := exists_ne i
  refine ⟨Function.update (fun _ => false) i true, Function.update (fun _ => false) j true,
    ?_, fun x y => ?_⟩
  · rw [Function.update_self, Function.update_of_ne hji.symm]
    exact fun h => Bool.noConfusion h
  · have hupd : ∀ r : Fin k,
        (fun s => if Function.update (fun _ => false) r true s then x else y) =
        Function.update (fun _ => y) r x := fun r =>
      funext fun s => by
        by_cases h : s = r
        · subst h; rw [Function.update_self, Function.update_self]; rfl
        · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl
    rw [hupd i, hupd j]
    exact hw.2 y x i j

end

/-! ### Internal cyclic-relation, congruence, and absorbing-case helpers -/

/-- Projection of a `p`-ary relation `R` onto its first `n` coordinates (`n ≤ p`). -/
def projPrefix {α : Type*} {p n : ℕ} (hnp : n ≤ p) (R : Set (Fin p → α)) : Set (Fin n → α) :=
  {u | ∃ x ∈ R, ∀ i : Fin n, x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnp⟩ = u i}

/-- The prefix projection `projPrefix hm R` of a subalgebra `R` of `A.pow p` is a subalgebra of
`A.pow m`. -/
theorem isSubalg_projPrefix {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {p m : ℕ}
    (hm : m ≤ p) {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) :
    (A.pow m).IsSubalg (projPrefix hm R) := fun _ f _ hu =>
  let ⟨x, h⟩ := Classical.axiomOfChoice hu
  ⟨(A.pow p).op f x, hR.op_mem f x fun r => (h r).1,
    fun i => congrArg (A.op f) (funext fun r => (h r).2 i)⟩

/-- Every product box `Set.univ.pi F` of minimal absorbing subalgebras meeting `projPrefix hnp R`
is wholly contained in `projPrefix hnp R`. -/
def HasMinAbsBox {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) {p n : ℕ} (hnp : n ≤ p)
    (R : Set (Fin p → α)) : Prop :=
  ∀ F : Fin n → Set α, (∀ i, A.IsMinAbs (F i)) →
    (Set.univ.pi F ∩ projPrefix hnp R).Nonempty → Set.univ.pi F ⊆ projPrefix hnp R

/-- Bipartite extension relation viewing `R_{n+1}` as a subalgebra of `R_n × A`
(`S` in [Barto and Kozik][BartoKozik2012], Section 4.1, p. 21). -/
def stepRel {α : Type*} {p n : ℕ} (hnp : n < p) (R : Set (Fin p → α)) :
    SetRel (projPrefix (Nat.le_of_lt hnp) R) α :=
  {q | ∃ u ∈ projPrefix hnp R, (∀ i : Fin n, u i.castSucc = q.1.val i) ∧ u (Fin.last n) = q.2}

private theorem isSubalg_stepRel {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {p n : ℕ}
    (hnp : n < p) {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) :
    ((isSubalg_projPrefix hnp.le hR).subtypeAlg.prod A).IsSubalg (stepRel hnp R) :=
  fun _ f _ hq =>
    let ⟨u, h⟩ := Classical.axiomOfChoice hq
    ⟨(A.pow (n + 1)).op f u, (isSubalg_projPrefix hnp hR).op_mem f u fun r => (h r).1,
      fun i => congrArg (A.op f) (funext fun r => (h r).2.1 i),
      congrArg (A.op f) (funext fun r => (h r).2.2)⟩

private theorem isSubdirect_stepRel {α : Type*} {p n : ℕ} (hnp : n < p) {R : Set (Fin p → α)}
    (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le n) hnp⟩ = a) :
    IsSubdirect (stepRel hnp R) := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le n) hnp
  refine ⟨fun ⟨_, x, hxR, hxu⟩ => ⟨x ⟨n, hnp⟩, _, ⟨x, hxR, fun _ => rfl⟩, hxu, rfl⟩, fun a => ?_⟩
  obtain ⟨x, hxR, hx0⟩ := hsub a
  let y : Fin p → α := fun i => x ⟨(i.val + (p - n)) % p, Nat.mod_lt _ hp0⟩
  have hyR : y ∈ R := hcyc.shift_mem (p - n) hxR
  refine ⟨⟨fun i => y ⟨i.val, by omega⟩, y, hyR, fun _ => rfl⟩,
    fun i => y ⟨i.val, by omega⟩, ⟨y, hyR, fun _ => rfl⟩, fun _ => rfl, ?_⟩
  simpa only [y, Fin.val_last, Nat.add_sub_cancel' hnp.le, Nat.mod_self] using hx0

/-- Stride-`n` endpoint relation of `R_{n+1}` with all strictly interior coordinates in `I`
(`E` in [Barto and Kozik][BartoKozik2012], Section 4.1 Claim 4.10, p. 22). -/
def strideIn {α : Type*} {p n : ℕ} (hnp : n < p) (R : Set (Fin p → α)) (I : Set α) :
    SetRel α α :=
  {q | ∃ u ∈ projPrefix hnp R, u 0 = q.1 ∧ u (Fin.last n) = q.2 ∧
    ∀ i : Fin (n + 1), 0 < i.val → i.val < n → u i ∈ I}

/-- Shift (de Bruijn) digraph on `R_n` induced by `R_{n+1}`
([Barto and Kozik][BartoKozik2012], Section 4.1, pp. 23–24). -/
def deBruijnRel {α : Type*} {p n : ℕ} (hnp : n < p) (R : Set (Fin p → α)) :
    SetRel (projPrefix (Nat.le_of_lt hnp) R) (projPrefix (Nat.le_of_lt hnp) R) :=
  {q | ∃ u ∈ projPrefix hnp R,
    (∀ i : Fin n, u i.castSucc = q.1.val i) ∧ (∀ i : Fin n, u i.succ = q.2.val i)}

/-- Minimal-absorbing bipartite adjacency for `R : SetRel α β`: two minimal absorbing subalgebras
`C₁, C₂ ◁◁ A` share a common minimal absorbing right neighbor `D ◁◁ B` with `C₁ ×ˢ D ⊆ R` and
`C₂ ×ˢ D ⊆ R`. -/
def MinAbsAdj {sig : AlgSig} {α β : Type*}
    (A : IdemAlg sig α) (B : IdemAlg sig β) (R : SetRel α β) :
    SetRel {C : Set α // A.IsMinAbs C} {C : Set α // A.IsMinAbs C} :=
  {p | ∃ D : Set β, B.IsMinAbs D ∧ p.1.val ×ˢ D ⊆ R ∧ p.2.val ×ˢ D ⊆ R}

/-- `Setoid` induced by a congruence `θ` on `A`. -/
def IsCong.setoid {sig : AlgSig} {α : Type u} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) : Setoid α :=
  ⟨fun a b => (a, b) ∈ θ, hθ.1⟩

/-- Quotient idempotent algebra `A / θ` induced by a congruence `θ` on `A`. -/
noncomputable def IsCong.quotAlg {sig : AlgSig} {α : Type u} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) : IdemAlg sig (Quotient hθ.setoid) where
  op f x := Quotient.mk hθ.setoid (A.op f (fun i => @Quotient.out α hθ.setoid (x i)))
  op_idem f q := by
    rw [A.op_idem]
    exact @Quotient.out_eq α hθ.setoid q

/-- A Taylor term descends to every quotient algebra `A / θ`. -/
theorem hasTaylorTerm_quotient {sig : AlgSig} {α : Type u} {A : IdemAlg sig α}
    (ht : A.HasTaylorTerm) {θ : SetRel α α} (hθ : A.IsCong θ) :
    hθ.quotAlg.HasTaylorTerm := by
  obtain ⟨k, t, hT⟩ := ht
  have heval : ∀ (s : sig.toLanguage.Term (Fin k)) (x : Fin k → α),
      hθ.quotAlg.eval s (fun i => Quotient.mk hθ.setoid (x i)) =
        Quotient.mk hθ.setoid (A.eval s x) := by
    intro s
    induction s with
    | var _ => intro _; rfl
    | func f args ih =>
      intro x
      simp only [eval, Term.realize_func, funMap_toStructure, ih]
      refine Quotient.sound <| hθ.2.op_mem f
        (fun i => (@Quotient.out α hθ.setoid (Quotient.mk hθ.setoid (A.eval (args i) x)),
          A.eval (args i) x))
        fun i => @Quotient.exact α hθ.setoid _ _
          (@Quotient.out_eq α hθ.setoid (Quotient.mk hθ.setoid (A.eval (args i) x)))
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  refine ⟨u, v, huv, fun q₁ q₂ => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  have hite : ∀ w : Fin k → Bool,
      (fun j => if w j then Quotient.mk hθ.setoid x else Quotient.mk hθ.setoid y) =
        fun j => Quotient.mk hθ.setoid (if w j then x else y) := fun w =>
    funext fun j => by cases w j <;> rfl
  rw [hite u, hite v, heval t, heval t, heq x y]

/-- Single-tuple cyclic term extraction: if a constant tuple lies in the subalgebra of `A.pow p`
generated by the cyclic orbit of `a`, some `p`-ary term takes that constant value on every
rotation of `a`. -/
theorem exists_cyclicTerm_for_tuple {sig : AlgSig} {α : Type u} (A : IdemAlg sig α)
    {p : ℕ} (a : Fin p → α) (c : α)
    (hc : (fun _ : Fin p => c) ∈
      (A.pow p).Subgen (Set.range fun j : Fin p => rotTuple^[j.val] a)) :
    ∃ s : sig.toLanguage.Term (Fin p), ∀ j : Fin p, A.eval s (rotTuple^[j.val] a) = c := by
  let S : Set (Fin p → α) :=
    {y | ∃ s : sig.toLanguage.Term (Fin p), ∀ j : Fin p, A.eval s (rotTuple^[j.val] a) = y j}
  have hS : (A.pow p).IsSubalg S := by
    intro n f x hx
    choose t ht using hx
    refine ⟨.func f t, fun j => ?_⟩
    simp only [Term.realize_func, funMap_toStructure, pow, pi_op, ht]
  have hgen : (Set.range fun j : Fin p => rotTuple^[j.val] a) ⊆ S := by
    rintro _ ⟨j₀, rfl⟩
    refine ⟨.var j₀, fun j => ?_⟩
    simp only [Term.realize_var, rotTuple_iterate_apply, Nat.add_comm j₀.val j.val]
  exact subgen_subset hS hgen hc

/-- On a finite idempotent algebra, `A` has a `p`-ary cyclic term (`2 ≤ p`) whenever every
nonempty cyclic subalgebra of `A.pow p` contains a constant tuple
[Barto and Kozik][BartoKozik2012], Section 4.1 Lemma 4.4 (p. 20). -/
theorem exists_cyclicTerm_of_forall_isCyclicRel {sig : AlgSig} {α : Type u} [Finite α]
    (A : IdemAlg sig α) {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ R : Set (Fin p → α), (A.pow p).IsSubalg R → R.Nonempty → IsCyclicRel R →
      ∃ a : α, (fun _ : Fin p => a) ∈ R) :
    A.HasCyclicTerm p := by
  classical
  have hp0 : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_two hp
  have hrot_mod : ∀ (m : ℕ) (i : Fin p), (rot^[m] i).val = (i.val + m) % p := fun m => by
    induction m with
    | zero =>
      intro i
      simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply', rot]
      simp only [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hrot_tuple (m : ℕ) (x : Fin p → α) (i : Fin p) :
      (rotTuple^[m] x) i = x (rot^[m] i) :=
    (rotTuple_iterate_apply m x i).trans (congrArg x (Fin.ext (hrot_mod m i).symm))
  have hrot_add_mod (j k : ℕ) (x : Fin p → α) :
      rotTuple^[j] (rotTuple^[k] x) = rotTuple^[(j + k) % p] x :=
    funext fun i => by
      simp only [rotTuple_iterate_apply]
      exact congrArg x (Fin.ext (by
        simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]))
  let good : sig.toLanguage.Term (Fin p) → Set (Fin p → α) :=
    fun t => {x | ∀ j : Fin p, A.eval t (rotTuple^[j.val] x) = A.eval t x}
  have hex : ∃ n, ∃ t : sig.toLanguage.Term (Fin p), (good t)ᶜ.ncard = n :=
    ⟨(good (.var ⟨0, hp0⟩))ᶜ.ncard, .var ⟨0, hp0⟩, rfl⟩
  obtain ⟨t, ht_card⟩ := Nat.find_spec hex
  have hfull : good t = Set.univ := by
    by_contra hne
    obtain ⟨a, ha⟩ : (good t)ᶜ.Nonempty := Set.nonempty_compl.mpr hne
    let b : Fin p → α := fun j => A.eval t (rotTuple^[j.val] a)
    let orb : Set (Fin p → α) := Set.range fun j : Fin p => rotTuple^[j.val] b
    let R : Set (Fin p → α) := (A.pow p).Subgen orb
    have hRsub : (A.pow p).IsSubalg R := isSubalg_subgen (A.pow p) orb
    have hRcyc : IsCyclicRel R :=
      fun y hy => subgen_subset (A := A.pow p) (S := {z | rotTuple z ∈ R})
        (fun n f x hx => hRsub.op_mem f (fun k => rotTuple (x k)) hx)
        (by
          rintro _ ⟨j, rfl⟩
          have hstep := hrot_add_mod 1 j.val b
          rw [Function.iterate_one] at hstep
          dsimp only [Set.mem_ofPred_eq]
          rw [hstep]
          exact mem_subgen ⟨⟨(1 + j.val) % p, Nat.mod_lt _ hp0⟩, rfl⟩)
        hy
    obtain ⟨c, hc⟩ := h R hRsub ⟨b, mem_subgen ⟨⟨0, hp0⟩, rfl⟩⟩ hRcyc
    obtain ⟨s, hs⟩ := exists_cyclicTerm_for_tuple A b c hc
    let t' : sig.toLanguage.Term (Fin p) :=
      s.subst fun j => t.subst fun i => .var (rot^[j.val] i)
    have ht'_eval : ∀ x : Fin p → α,
        A.eval t' x = A.eval s (fun j => A.eval t (rotTuple^[j.val] x)) := fun x => by
      simp only [t', eval, Term.realize_subst, Term.realize_var, ← hrot_tuple]
    have hsub_good : good t ⊆ good t' := fun x hx k => by
      have hval : ∀ m : Fin p, A.eval t' (rotTuple^[m.val] x) = A.eval t x := fun m => by
        rw [ht'_eval, show (fun j : Fin p => A.eval t (rotTuple^[j.val] (rotTuple^[m.val] x))) =
            fun _ => A.eval t x from funext fun j => by
              rw [hrot_add_mod]; exact hx ⟨(j.val + m.val) % p, Nat.mod_lt _ hp0⟩,
          A.eval_const]
      simpa only [Function.iterate_zero, id_eq] using (hval k).trans (hval ⟨0, hp0⟩).symm
    have ha_good : a ∈ good t' := fun k => by
      have hval : ∀ m : Fin p, A.eval t' (rotTuple^[m.val] a) = c := fun m => by
        rw [ht'_eval, show (fun j : Fin p => A.eval t (rotTuple^[j.val] (rotTuple^[m.val] a))) =
            rotTuple^[m.val] b from funext fun j => by
              rw [hrot_add_mod, hrot_tuple]; exact congrArg (fun r => A.eval t (rotTuple^[r] a))
                (hrot_mod m.val j).symm,
          hs m]
      simpa only [Function.iterate_zero, id_eq] using (hval k).trans (hval ⟨0, hp0⟩).symm
    exact Nat.find_min hex
      (ht_card ▸ Set.ncard_lt_ncard
        ⟨Set.compl_subset_compl.mpr hsub_good, fun hle => hle ha ha_good⟩ (Set.toFinite _))
      ⟨t', rfl⟩
  refine ⟨t, hp, fun x => ?_⟩
  have h1 := (hfull.symm ▸ trivial : x ∈ good t) ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hp⟩
  rw [Function.iterate_one] at h1
  exact (congrArg (A.eval t) (funext fun i => by simp only [rotTuple, rot])).trans h1

/-- Every nonempty absorbing subalgebra of a finite idempotent algebra contains a minimal nonempty
absorbing subalgebra. -/
theorem exists_minAbs_subset {sig : AlgSig} {α : Type*} [Finite α] {A : IdemAlg sig α}
    {B : Set α} (hBne : B.Nonempty) (hB : A.IsAbsorbing B) :
    ∃ C : Set α, A.IsMinAbs C ∧ C ⊆ B := by
  classical
  have hex : ∃ n, ∃ C : Set α, C.Nonempty ∧ C ⊆ B ∧ A.IsAbsorbing C ∧ C.ncard = n :=
    ⟨B.ncard, B, hBne, Set.Subset.rfl, hB, rfl⟩
  obtain ⟨C, hCne, hCB, hCabs, hCcard⟩ := Nat.find_spec hex
  refine ⟨C, ⟨hCne, hCabs, fun D hDne hDC hDabs => ?_⟩, hCB⟩
  exact Set.eq_of_subset_of_ncard_le hDC
    (hCcard.symm ▸ Nat.find_min' hex ⟨D, hDne, hDC.trans hCB, hDabs, rfl⟩) (Set.toFinite C)

/-- Every minimal nonempty absorbing subalgebra of `A` is itself absorption-free
([Barto and Kozik][BartoKozik2012], Section 2.3, p. 12). -/
theorem isMinAbs_isAbsFree {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {B : Set α} (hB : A.IsMinAbs B) (hBsub : A.IsSubalg B) :
    hBsub.subtypeAlg.IsAbsFree := by
  rintro C ⟨x₀, hx₀⟩ hCneU hCabs
  have hCB : Subtype.val '' C ⊆ B := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hCeq : Subtype.val '' C = B :=
    hB.2.2 _ ⟨x₀.val, x₀, hx₀, rfl⟩ hCB (isAbsorbingIn_trans (hCabs.image_subtype hBsub) hB.2.1)
  refine hCneU (Set.eq_univ_of_forall fun y => ?_)
  have hy : y.val ∈ Subtype.val '' C := hCeq.symm ▸ y.property
  obtain ⟨z, hzC, hzy⟩ := hy
  rwa [← Subtype.ext hzy]

/-- Two minimal nonempty absorbing subalgebras of `A` are either equal or disjoint
([Barto and Kozik][BartoKozik2012], Section 2.3, p. 12). -/
theorem isMinAbs_eq_or_disjoint {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {B₁ B₂ : Set α} (h₁ : A.IsMinAbs B₁) (h₂ : A.IsMinAbs B₂) :
    B₁ = B₂ ∨ Disjoint B₁ B₂ := by
  refine or_iff_not_imp_right.mpr fun h => ?_
  have hne : (B₁ ∩ B₂).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp h
  have hinter : A.IsAbsorbing (B₁ ∩ B₂) := isAbsorbingIn_inter h₁.2.1 h₂.2.1
  exact (h₁.2.2 _ hne Set.inter_subset_left hinter).symm.trans
    (h₂.2.2 _ hne Set.inter_subset_right hinter)

/-- If an absorbing subalgebra `V ◁ A` meets a minimal absorbing subalgebra `I ◁◁ A`, then
`I ⊆ V` and its preimage is minimal nonempty absorbing in `V`. -/
theorem isMinAbs_preimage_subtype {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {V I : Set α} (hV : A.IsSubalg V) (hVabs : A.IsAbsorbing V)
    (hI : A.IsMinAbs I) (hne : (I ∩ V).Nonempty) :
    I ⊆ V ∧ hV.subtypeAlg.IsMinAbs (Subtype.val ⁻¹' I) := by
  have hIV : I ∩ V = I :=
    hI.2.2 (I ∩ V) hne Set.inter_subset_left (isAbsorbingIn_inter hI.2.1 hVabs)
  have hsub : I ⊆ V := hIV ▸ Set.inter_subset_right
  refine ⟨hsub, ?_, ?_, ?_⟩
  · obtain ⟨x, hxI, hxV⟩ := hne
    exact ⟨⟨x, hxV⟩, hxI⟩
  · obtain ⟨k, t, hIt⟩ := hI.2.1
    exact ⟨k, t, hIt.preimage_subtype hV⟩
  · intro C hCne hCI hCabs
    obtain ⟨⟨x₀, hx₀V⟩, hx₀C⟩ := hCne
    have hCeq : Subtype.val '' C = I :=
      hI.2.2 (Subtype.val '' C) ⟨x₀, ⟨x₀, hx₀V⟩, hx₀C, rfl⟩
        (by rintro _ ⟨y, hyC, rfl⟩; exact hCI hyC)
        (isAbsorbingIn_trans (hCabs.image_subtype hV) hVabs)
    rw [← hCeq, Set.preimage_image_eq _ Subtype.val_injective]

/-- Any finite collection of absorbing subalgebras of `A` is simultaneously absorbed by a single
formal term (via iterated `IdemAlg.star` composition). -/
theorem exists_common_absorbing_term {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    (ι : Type*) [Finite ι] [Nonempty ι] (F : ι → Set α) (hF : ∀ i, A.IsAbsorbing (F i)) :
    ∃ (k : ℕ) (t : sig.toLanguage.Term (Fin k)), ∀ i, A.IsAbsorbingInBy t (F i) Set.univ := by
  have huniv : ∀ {n : ℕ} (t : sig.toLanguage.Term (Fin n)),
      A.IsAbsorbingInBy t Set.univ Set.univ :=
    fun _ => ⟨isSubalg_univ A, isSubalg_univ A, Set.Subset.rfl, fun _ _ _ _ => trivial⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  cases n with
  | zero =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Fin.elim0 (e i₀)
  | succ m =>
    have hfin : ∀ r : ℕ, r ≤ m → ∃ (k : ℕ) (t : sig.toLanguage.Term (Fin k)),
        ∀ i : Fin (m + 1), i.val ≤ r → A.IsAbsorbingInBy t (F (e.symm i)) Set.univ := by
      intro r
      induction r with
      | zero =>
        intro _
        obtain ⟨k, t, ht⟩ := hF (e.symm 0)
        refine ⟨k, t, fun i hi => ?_⟩
        have h : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
        rw [h]
        exact ht
      | succ r ih =>
        intro hr
        obtain ⟨k₁, s, hs⟩ := ih (Nat.le_of_succ_le hr)
        obtain ⟨k₂, t, ht⟩ := hF (e.symm ⟨r + 1, Nat.lt_succ_of_le hr⟩)
        refine ⟨k₁ * k₂, star s t, fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le hi with hlt | heq
        · exact (hs i (Nat.le_of_lt_succ hlt)).star_trans (huniv t)
        · have h : i = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext heq
          rw [h, ← Set.univ_inter (F _)]
          exact (huniv s).star_inter ht
    obtain ⟨k, t, ht⟩ := hfin m le_rfl
    exact ⟨k, t, fun i => by
      have h := ht (e i) (Nat.le_of_lt_succ (e i).isLt)
      rwa [Equiv.symm_apply_apply] at h⟩

/-- Forward image of an absorbing subalgebra along a right-total subalgebra relation absorbs the
codomain ([Barto and Kozik][BartoKozik2012], Section 2.2 Lemma 2.5). -/
theorem isAbsorbing_image_right {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hR2 : ∀ b : β, ∃ a : α, (a, b) ∈ R)
    {C : Set α} (hC : A.IsAbsorbing C) :
    B.IsAbsorbing {b : β | ∃ c ∈ C, (c, b) ∈ R} := by
  obtain ⟨k, t, hCsub, _, _, hCabs⟩ := hC
  refine ⟨k, t, fun _ f y hy => ?_, isSubalg_univ B, Set.subset_univ _, fun y j _ hy => ?_⟩
  · choose c hcC hcR using hy
    exact ⟨A.op f c, hCsub.op_mem f c hcC, hR.op_mem f (fun i => (c i, y i)) hcR⟩
  · let x : Fin k → α := fun i =>
      if h : i = j then (hR2 (y i)).choose else (hy i h).choose
    have hmem : (A.prod B).eval t (fun i => (x i, y i)) ∈ R :=
      hR.eval_mem t fun i => by
        by_cases h : i = j
        · simpa only [x, dite_eq_left h] using (hR2 (y i)).choose_spec
        · simpa only [x, dite_eq_right h] using (hy i h).choose_spec.2
    rw [eval_prod] at hmem
    exact ⟨A.eval t x, hCabs x j (fun _ => trivial) fun i hi => by
      simpa only [x, dite_eq_right hi] using (hy i hi).choose_spec.1, hmem⟩

/-- If every factor `F i` is minimal nonempty absorbing in `A` and the product box `Set.univ.pi F`
lies inside a subalgebra `S ⊆ Fin n → α`, then `Set.univ.pi F` is minimal nonempty absorbing in `S`.
-/
theorem isMinAbs_pi_in_subalg {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {n : ℕ} {F : Fin n → Set α} (hF : ∀ i, A.IsMinAbs (F i))
    {S : Set (Fin n → α)} (hS : (A.pow n).IsSubalg S) (hsub : Set.univ.pi F ⊆ S) :
    hS.subtypeAlg.IsMinAbs (Subtype.val ⁻¹' Set.univ.pi F) := by
  have hFsub : ∀ i, A.IsSubalg (F i) := fun i => let ⟨_, ⟨_, _, h, _, _, _⟩, _⟩ := hF i; h
  have hPsub : hS.subtypeAlg.IsSubalg (Subtype.val ⁻¹' Set.univ.pi F) :=
    fun m f y hy i _ => by
      simpa only [IsSubalg.subtypeAlg_op_val, pow, pi_op, Function.comp_apply] using
        hFsub i m f (fun j => (y j).val i) fun j => hy j i trivial
  have hPne : (Subtype.val ⁻¹' Set.univ.pi F : Set S).Nonempty := by
    choose x hx using fun i => (hF i).1
    exact ⟨⟨x, hsub fun i _ => hx i⟩, fun i _ => hx i⟩
  have hPabs : hS.subtypeAlg.IsAbsorbing (Subtype.val ⁻¹' Set.univ.pi F) := by
    cases n with
    | zero =>
      exact ⟨1, .var 0, hPsub, isSubalg_univ _, Set.subset_univ _, fun _ _ _ _ i _ => Fin.elim0 i⟩
    | succ m =>
      obtain ⟨k, t, ht⟩ := exists_common_absorbing_term (Fin (m + 1)) F fun i => (hF i).2.1
      exact ⟨k, t, hPsub, isSubalg_univ _, Set.subset_univ _, fun y j _ hy i _ => by
        rw [hS.subtypeAlg_eval_val, eval_pi]
        exact (ht i).2.2.2 _ j (fun _ => trivial) fun r hr => hy r hr i trivial⟩
  refine ⟨hPne, hPabs, fun C ⟨c₀, hc₀⟩ hCP ⟨k, s, hCs⟩ => ?_⟩
  let ψ : (∀ i : Fin n, F i) → S := fun x => ⟨fun i => (x i).val, hsub fun i _ => (x i).property⟩
  have hpreU : ψ ⁻¹' C = Set.univ := by
    by_contra hneU
    exact (IsAbsFree.pi fun i => isMinAbs_isAbsFree (hF i) (hFsub i))
      (ψ ⁻¹' C) ⟨fun i => ⟨c₀.val i, hCP hc₀ i trivial⟩, hc₀⟩ hneU
      ⟨k, s, hCs.preimage ψ (fun _ _ => Subtype.ext (funext fun _ => rfl))⟩
  exact Set.Subset.antisymm hCP fun c hc => by
    have hmem : (fun i => ⟨c.val i, hc i trivial⟩) ∈ ψ ⁻¹' C := hpreU.symm ▸ trivial
    exact hmem

/-- If `R : SetRel α β` is a linked subalgebra of `A.prod B` and `E` absorbs `R`,
then `E` is linked as a relation on its left and right projections
([Barto and Kozik][BartoKozik2012], Section 2.3 Proposition 2.15(i), pp. 12–13). -/
theorem isLinked_restrict_of_isAbsorbingIn {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R E : SetRel α β} (hR : IsLinked R) (hER : (A.prod B).IsAbsorbingIn E R) :
    IsLinked (α := {a : α // ∃ b : β, (a, b) ∈ E}) (β := {b : β // ∃ a : α, (a, b) ∈ E})
      {p | (p.1.val, p.2.val) ∈ E} := by
  obtain ⟨k, t, _, _, hERsub, hEabs⟩ := hER
  obtain ⟨d, _, hduniv⟩ := hR
  let E' : SetRel {a : α // ∃ b : β, (a, b) ∈ E} {b : β // ∃ a : α, (a, b) ∈ E} :=
    {p | (p.1.val, p.2.val) ∈ E}
  have hrefl : ∀ x : {a : α // ∃ b : β, (a, b) ∈ E}, (x, x) ∈ E'.comp E'.inv :=
    fun ⟨a, b, hab⟩ => ⟨⟨b, a, hab⟩, hab, hab⟩
  have hlift : ∀ m {u u' : α} (hu : ∃ b, (u, b) ∈ E) (hu' : ∃ b, (u', b) ∈ E),
      (u, u') ∈ relPow (E.comp E.inv) m →
      ((⟨u, hu⟩, ⟨u', hu'⟩) : _ × _) ∈ relPow (E'.comp E'.inv) m := by
    intro m
    induction m with
    | zero => exact fun _ _ h => Subtype.ext h
    | succ m ih =>
      rintro u u' hu hu' ⟨w, hw, b, hwb, hu'b⟩
      exact ⟨⟨w, b, hwb⟩, ih hu ⟨b, hwb⟩ hw, ⟨b, w, hwb⟩, hwb, hu'b⟩
  refine ⟨max 1 (k * d), by omega, Set.eq_univ_of_forall fun ⟨⟨a, ba, hab⟩, ⟨a', ba', ha'b⟩⟩ => ?_⟩
  let x : ℕ → Fin k → α × β := fun r i => if i.val < r then (a', ba') else (a, ba)
  have hxE : ∀ r i, x r i ∈ E := fun r i => by
    dsimp only [x]
    split_ifs <;> assumption
  have hstep : ∀ (r : ℕ) (hr : r < k),
      (((A.prod B).eval t (x r)).1, ((A.prod B).eval t (x (r + 1))).1) ∈
        relPow (E.comp E.inv) d := by
    intro r hr
    let j : Fin k := ⟨r, hr⟩
    let g : α → α := fun u => A.eval t (Function.update (Prod.fst ∘ x r) j u)
    let h : β → β := fun v => B.eval t (Function.update (Prod.snd ∘ x r) j v)
    have hgh : ∀ u v, (u, v) ∈ R → (g u, h v) ∈ E := fun u v huv => by
      have hm := hEabs (Function.update (x r) j (u, v)) j
        (fun i => by
          by_cases hi : i = j
          · subst hi; simpa only [Function.update_self] using huv
          · simpa only [Function.update_of_ne hi] using hERsub (hxE r i))
        (fun i hi => by simpa only [Function.update_of_ne hi] using hxE r i)
      rwa [eval_prod, Function.comp_update, Function.comp_update] at hm
    have hmap : ∀ m {u u'}, (u, u') ∈ relPow (R.comp R.inv) m →
        (g u, g u') ∈ relPow (E.comp E.inv) m := by
      intro m
      induction m with
      | zero => exact fun h => congrArg g h
      | succ m ih =>
        rintro u u' ⟨w, hw, v, hwv, hu'v⟩
        exact ⟨g w, ih hw, h v, hgh w v hwv, hgh u' v hu'v⟩
    have hupd : ∀ s, (s = r ∨ s = r + 1) →
        g (if r < s then a' else a) = ((A.prod B).eval t (x s)).1 := fun s hs => by
      rw [eval_prod]
      refine congrArg (A.eval t) (funext fun i => ?_)
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self, Function.comp_apply, x, j]
        rcases hs with rfl | rfl <;> simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
      · have : i.val ≠ r := fun h => hi (Fin.ext h)
        simp only [Function.update_of_ne hi, Function.comp_apply, x,
          show (i.val < r) ↔ (i.val < s) by omega]
    have ha_eq : g a = ((A.prod B).eval t (x r)).1 := by
      simpa only [lt_irrefl, ↓reduceIte] using hupd r (Or.inl rfl)
    have ha'_eq : g a' = ((A.prod B).eval t (x (r + 1))).1 := by
      simpa only [Nat.lt_succ_self, ↓reduceIte] using hupd (r + 1) (Or.inr rfl)
    simpa only [ha_eq, ha'_eq] using hmap d (hduniv.symm ▸ trivial : (a, a') ∈ _)
  have hchain : ∀ r ≤ k, (a, ((A.prod B).eval t (x r)).1) ∈ relPow (E.comp E.inv) (r * d) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hx0 : x 0 = fun _ => (a, ba) := funext fun i => by
        simp only [x, Nat.not_lt_zero, ↓reduceIte]
      rw [hx0, eval_const, Nat.zero_mul]
      rfl
    | succ r ih =>
      intro hr
      rw [Nat.succ_mul, ← relPow_add]
      exact ⟨((A.prod B).eval t (x r)).1,
        ih (Nat.le_of_succ_le hr), hstep r (Nat.lt_of_succ_le hr)⟩
  have hxk : x k = fun _ => (a', ba') := funext fun i => by
    simp only [x, i.isLt, ↓reduceIte]
  exact relPow_mono_of_refl hrefl (le_max_right 1 (k * d))
    (hlift (k * d) ⟨ba, hab⟩ ⟨ba', ha'b⟩ (by simpa only [hxk, eval_const] using hchain k le_rfl))

/-- If `R : SetRel α β` is a subdirect subalgebra of `A.prod B` and `C ◁◁ A`, `D ◁◁ B` satisfy
`((C ×ˢ D) ∩ R).Nonempty`, then `(C ×ˢ D) ∩ R` is subdirect in `C × D`
([Barto and Kozik][BartoKozik2012], Section 2.3 Proposition 2.15(ii), p. 13). -/
theorem isSubdirect_inter_minAbs {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsub : IsSubdirect R)
    {C : Set α} {D : Set β} (hC : A.IsMinAbs C) (hD : B.IsMinAbs D)
    (hne : ((C ×ˢ D) ∩ R).Nonempty) :
    (∀ c ∈ C, ∃ d ∈ D, (c, d) ∈ R) ∧ (∀ d ∈ D, ∃ c ∈ C, (c, d) ∈ R) := by
  obtain ⟨⟨c₀, d₀⟩, ⟨hc₀, hd₀⟩, hcd₀⟩ := hne
  have hCeq : {c : α | ∃ d ∈ D, (d, c) ∈ R.inv} ∩ C = C :=
    hC.2.2 _ ⟨c₀, ⟨d₀, hd₀, hcd₀⟩, hc₀⟩ Set.inter_subset_right
      (isAbsorbingIn_inter (isAbsorbing_image_right (isSubalg_inv hR) hsub.1 hD.2.1) hC.2.1)
  have hDeq : {d : β | ∃ c ∈ C, (c, d) ∈ R} ∩ D = D :=
    hD.2.2 _ ⟨d₀, ⟨c₀, hc₀, hcd₀⟩, hd₀⟩ Set.inter_subset_right
      (isAbsorbingIn_inter (isAbsorbing_image_right hR hsub.2 hC.2.1) hD.2.1)
  exact ⟨fun c hc => (hCeq.symm ▸ hc).1, fun d hd => (hDeq.symm ▸ hd).1⟩

/-- If `R : SetRel α β` is a linked subdirect subalgebra of `A.prod B` (finite Taylor),
`C ◁◁ A`, `D ◁◁ B`, and `((C ×ˢ D) ∩ R).Nonempty`, then `C ×ˢ D ⊆ R`
([Barto and Kozik][BartoKozik2012], Section 2.3 Proposition 2.15(iii), p. 13). -/
theorem prod_subset_of_isLinked_minAbs {sig : AlgSig} {α β : Type*}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsub : IsSubdirect R) (hlink : IsLinked R)
    {C : Set α} {D : Set β} (hC : A.IsMinAbs C) (hD : B.IsMinAbs D)
    (hne : ((C ×ˢ D) ∩ R).Nonempty) :
    C ×ˢ D ⊆ R := by
  obtain ⟨m, s, hCsub, _, _, hCabs⟩ := hC.2.1
  obtain ⟨n, t, hDsub, _, _, hDabs⟩ := hD.2.1
  have hC1 : (A.prod B).IsAbsorbingInBy s (C ×ˢ Set.univ) Set.univ :=
    ⟨hCsub.prod (isSubalg_univ B), isSubalg_univ _, Set.subset_univ _, fun x j _ hx => by
      rw [eval_prod]
      exact ⟨hCabs (Prod.fst ∘ x) j (fun _ => trivial) fun i hi => (hx i hi).1, trivial⟩⟩
  have hD1 : (A.prod B).IsAbsorbingInBy t (Set.univ ×ˢ D) Set.univ :=
    ⟨(isSubalg_univ A).prod hDsub, isSubalg_univ _, Set.subset_univ _, fun x j _ hx => by
      rw [eval_prod]
      exact ⟨trivial, hDabs (Prod.snd ∘ x) j (fun _ => trivial) fun i hi => (hx i hi).2⟩⟩
  have hCD := hC1.star_inter hD1
  let E : SetRel α β := (C ×ˢ D) ∩ R
  have hER : (A.prod B).IsAbsorbingIn E R :=
    ⟨m * n, star s t, (hCsub.prod hDsub).inter hR, hR, Set.inter_subset_right,
      fun x j hxR hxE =>
        ⟨let h := hCD.2.2.2 x j (fun _ => trivial) fun i hi =>
           ⟨⟨(hxE i hi).1.1, trivial⟩, ⟨trivial, (hxE i hi).1.2⟩⟩
         ⟨h.1.1, h.2.2⟩,
         hR.eval_mem (star s t) hxR⟩⟩
  obtain ⟨d, hd0, hduniv⟩ := isLinked_restrict_of_isAbsorbingIn hlink hER
  obtain ⟨hsubL, hsubR⟩ := isSubdirect_inter_minAbs hR hsub hC hD hne
  let E' : SetRel C D := {p | (p.1.val, p.2.val) ∈ R}
  have hE'sub : (hCsub.subtypeAlg.prod hDsub.subtypeAlg).IsSubalg E' := fun _ f x hx => by
    simpa only [E', Set.mem_ofPred_eq, prod_op, IsSubalg.subtypeAlg_op_val,
      Function.comp_def] using hR.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx
  have hE's : IsSubdirect E' :=
    ⟨fun ⟨c, hc⟩ => let ⟨d₀, hd₀, hcd₀⟩ := hsubL c hc; ⟨⟨d₀, hd₀⟩, hcd₀⟩,
     fun ⟨d₀, hd₀⟩ => let ⟨c, hc, hcd₀⟩ := hsubR d₀ hd₀; ⟨⟨c, hc⟩, hcd₀⟩⟩
  let Eres : SetRel {a : α // ∃ b, (a, b) ∈ E} {b : β // ∃ a, (a, b) ∈ E} :=
    {q | (q.1.val, q.2.val) ∈ E}
  have hpow : ∀ r {u₁ u₂ : {a : α // ∃ b, (a, b) ∈ E}},
      (u₁, u₂) ∈ relPow (Eres.comp Eres.inv) r →
      ∀ (hu₁ : u₁.val ∈ C) (hu₂ : u₂.val ∈ C),
      ((⟨u₁.val, hu₁⟩, ⟨u₂.val, hu₂⟩) : C × C) ∈ relPow (E'.comp E'.inv) r := fun r => by
    induction r with
    | zero =>
      rintro u₁ u₂ h _ _
      exact Subtype.ext (congrArg (Subtype.val : {a : α // ∃ b, (a, b) ∈ E} → α) h)
    | succ r ih =>
      rintro u₁ u₂ ⟨w, hw, b, hwb, hu₂b⟩ hu₁ _
      exact ⟨⟨w.val, hwb.1.1⟩, ih hw hu₁ hwb.1.1, ⟨b.val, hwb.1.2⟩, hwb.2, hu₂b.2⟩
  have hE'link : IsLinked E' :=
    ⟨d, hd0, Set.eq_univ_of_forall fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ =>
      let ⟨d₁, hd₁, hcd₁⟩ := hsubL c₁ hc₁
      let ⟨d₂, hd₂, hcd₂⟩ := hsubL c₂ hc₂
      hpow d (hduniv.symm ▸ trivial :
        ((⟨c₁, d₁, ⟨hc₁, hd₁⟩, hcd₁⟩, ⟨c₂, d₂, ⟨hc₂, hd₂⟩, hcd₂⟩) : _ × _) ∈ _) hc₁ hc₂⟩
  have huniv : E' = Set.univ :=
    subdirect_linked_eq_univ (htA.subtype hCsub) (htB.subtype hDsub)
      (isMinAbs_isAbsFree hC hCsub) (isMinAbs_isAbsFree hD hDsub) hE'sub hE's hE'link
  exact fun ⟨c, d₀⟩ ⟨hc, hd₀⟩ => Set.eq_univ_iff_forall.mp huniv (⟨c, hc⟩, ⟨d₀, hd₀⟩)

/-- If `R : SetRel α β` is a linked subdirect subalgebra of `A.prod B` (finite Taylor), any two
minimal absorbing subalgebras `C₁, C₂ ◁◁ A` are joined by a finite `MinAbsAdj` chain
([Barto and Kozik][BartoKozik2012], Section 2.3 Proposition 2.15(v), pp. 13–14). -/
theorem exists_minAbsAdj_relPow_of_isLinked {sig : AlgSig} {α β : Type*}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsub : IsSubdirect R) (hlink : IsLinked R)
    (C₁ C₂ : {C : Set α // A.IsMinAbs C}) :
    ∃ m : ℕ, (C₁, C₂) ∈ relPow (MinAbsAdj A B R) m := by
  let U : ℕ → Set α :=
    Nat.rec C₁.val fun _ S => {a : α | ∃ b ∈ {y : β | ∃ x ∈ S, (x, y) ∈ R}, (b, a) ∈ R.inv}
  have hUabs : ∀ m : ℕ, A.IsAbsorbing (U m) := fun m => by
    induction m with
    | zero => exact C₁.property.2.1
    | succ _ ih =>
      exact isAbsorbing_image_right (isSubalg_inv hR) hsub.1
        (isAbsorbing_image_right hR hsub.2 ih)
  have hUreach : ∀ (m : ℕ) {a a' : α},
      a ∈ C₁.val → (a, a') ∈ relPow (R.comp R.inv) m → a' ∈ U m := fun m => by
    induction m with
    | zero => rintro a _ ha rfl; exact ha
    | succ _ ih =>
      rintro a a' ha ⟨w, hw, b, hwb, ha'b⟩
      exact ⟨b, ⟨w, ih ha hw, hwb⟩, ha'b⟩
  have hUadj : ∀ (m : ℕ) (C : {C : Set α // A.IsMinAbs C}),
      (C.val ∩ U m).Nonempty → (C₁, C) ∈ relPow (MinAbsAdj A B R) m := fun m => by
    induction m with
    | zero =>
      rintro C ⟨a, haC, haC1⟩
      rcases isMinAbs_eq_or_disjoint C₁.property C.property with heq | hdisj
      · exact Subtype.ext heq
      · exact (Set.disjoint_left.mp hdisj haC1 haC).elim
    | succ m ih =>
      rintro C ⟨a, haC, b, ⟨a', ha'U, ha'b⟩, hab⟩
      let W : Set β := {y | ∃ c ∈ C.val, (c, y) ∈ R} ∩ {y | ∃ x ∈ U m, (x, y) ∈ R}
      have hWabs : B.IsAbsorbing W :=
        isAbsorbingIn_inter (isAbsorbing_image_right hR hsub.2 C.property.2.1)
          (isAbsorbing_image_right hR hsub.2 (hUabs m))
      obtain ⟨D, hDmin, hDW⟩ :=
        exists_minAbs_subset (B := W) ⟨b, ⟨a, haC, hab⟩, ⟨a', ha'U, ha'b⟩⟩ hWabs
      obtain ⟨d₀, hd₀D⟩ := hDmin.1
      obtain ⟨⟨c₀, hc₀C, hc₀d₀⟩, ⟨x₀, hx₀U, hx₀d₀⟩⟩ := hDW hd₀D
      have hCD : C.val ×ˢ D ⊆ R :=
        prod_subset_of_isLinked_minAbs htA htB hR hsub hlink C.property hDmin
          ⟨(c₀, d₀), ⟨hc₀C, hd₀D⟩, hc₀d₀⟩
      let V : Set α := U m ∩ {x | ∃ y ∈ D, (y, x) ∈ R.inv}
      have hVabs : A.IsAbsorbing V :=
        isAbsorbingIn_inter (hUabs m) (isAbsorbing_image_right (isSubalg_inv hR) hsub.1 hDmin.2.1)
      obtain ⟨C', hC'min, hC'V⟩ :=
        exists_minAbs_subset (B := V) ⟨x₀, hx₀U, d₀, hd₀D, hx₀d₀⟩ hVabs
      obtain ⟨c'₀, hc'₀⟩ := hC'min.1
      obtain ⟨hc'₀U, d'₀, hd'₀D, hc'₀d'₀⟩ := hC'V hc'₀
      have hC'D : C' ×ˢ D ⊆ R :=
        prod_subset_of_isLinked_minAbs htA htB hR hsub hlink hC'min hDmin
          ⟨(c'₀, d'₀), ⟨hc'₀, hd'₀D⟩, hc'₀d'₀⟩
      exact ⟨⟨C', hC'min⟩, ih ⟨C', hC'min⟩ ⟨c'₀, hc'₀, hc'₀U⟩, D, hDmin, hC'D, hCD⟩
  obtain ⟨d, _, hd⟩ := hlink
  obtain ⟨a₁, ha₁⟩ := C₁.property.1
  obtain ⟨a₂, ha₂⟩ := C₂.property.1
  exact ⟨d, hUadj d C₂ ⟨a₂, ha₂, hUreach d ha₁ (hd.symm ▸ trivial)⟩⟩

/-- Fork lemma: if `S : SetRel β α` is a subdirect subalgebra of `B.prod A` with `A` simple and
`B` finite, and some `b : β` has two distinct `S`-neighbors `a₁ ≠ a₂`, then `S` is linked
([Barto and Kozik][BartoKozik2012], Section 4.1 Claim 4.7, pp. 21–22). -/
theorem isLinked_of_fork_simple {sig : AlgSig} {α : Type u} {β : Type*} [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hsimp : A.IsSimple)
    {S : SetRel β α} (hS : (B.prod A).IsSubalg S) (hsub : IsSubdirect S)
    {b : β} {a₁ a₂ : α} (h1 : (b, a₁) ∈ S) (h2 : (b, a₂) ∈ S) (hne : a₁ ≠ a₂) :
    IsLinked S := by
  have hu : linkedRel S.inv = Set.univ :=
    (hsimp (linkedRel S.inv)
      ⟨⟨linkedRel_refl S.inv, linkedRel_symm, linkedRel_trans⟩,
        isSubalg_linkedRel (isSubalg_inv hS) hsub.2⟩).resolve_left fun hid =>
      hne (by
        have hmem : (a₁, a₂) ∈ linkedRel S.inv := ⟨1, a₁, rfl, b, h1, h2⟩
        rwa [hid] at hmem)
  have hpow : ∀ (m : ℕ) {x₁ x₂ : α} {b₁ b₂ : β},
      (x₁, x₂) ∈ relPow (S.inv.comp S.inv.inv) m → (b₁, x₁) ∈ S → (b₂, x₂) ∈ S →
      (b₁, b₂) ∈ relPow (S.comp S.inv) (m + 1) := fun m => by
    induction m with
    | zero =>
      rintro x₁ _ b₁ b₂ rfl hb1 hb2
      exact ⟨b₁, rfl, x₁, hb1, hb2⟩
    | succ m ih =>
      rintro x₁ x₂ b₁ b₂ ⟨y, hxy, b', hby, hb'2⟩ hb1 hb2
      exact ⟨b', ih hxy hb1 hby, x₂, hb'2, hb2⟩
  refine isLinked_of_linkedRel_eq_univ hsub.1 (Set.eq_univ_of_forall fun ⟨b₁, b₂⟩ => ?_)
  obtain ⟨x₁, hx1⟩ := hsub.1 b₁
  obtain ⟨x₂, hx2⟩ := hsub.1 b₂
  obtain ⟨m, hm⟩ : (x₁, x₂) ∈ linkedRel S.inv := hu.symm ▸ trivial
  exact ⟨m + 1, hpow m hm hx1 hx2⟩

/-- Given a minimal absorbing `I ◁◁ A` with `I^n` meeting `R_n` (`n < p`) and `I^p` disjoint from
`R`, there exist minimal absorbing `J, J' ◁◁ A` both distinct from `I` such that `I^n × J` and
`J' × I^n` both meet `R_{n+1}` ([Barto and Kozik][BartoKozik2012], Section 4.1 Claim 4.9, p. 22).
-/
theorem exists_distinct_minAbs_ext {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {p n : ℕ} (hnp : n < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le n) hnp⟩ = a)
    {I : Set α} (hI : A.IsMinAbs I)
    (hIp : ∀ x ∈ R, ¬ ∀ i : Fin p, x i ∈ I)
    (hIn : ∃ u ∈ projPrefix (Nat.le_of_lt hnp) R, ∀ i : Fin n, u i ∈ I) :
    (∃ J : Set α, A.IsMinAbs J ∧ J ≠ I ∧
      ∃ u ∈ projPrefix hnp R, (∀ i : Fin n, u i.castSucc ∈ I) ∧ u (Fin.last n) ∈ J) ∧
    (∃ J' : Set α, A.IsMinAbs J' ∧ J' ≠ I ∧
      ∃ u ∈ projPrefix hnp R, u 0 ∈ J' ∧ ∀ i : Fin n, u i.succ ∈ I) := by
  classical
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le n) hnp
  let shift (s : ℕ) (x : Fin p → α) : Fin p → α :=
    fun i => x ⟨(i.val + s) % p, Nat.mod_lt _ hp0⟩
  let good (k : ℕ) : Prop := ∃ x ∈ R, ∀ i : Fin p, i.val < k → x i ∈ I
  have hgn : good n :=
    let ⟨u, ⟨x, hxR, hxu⟩, huI⟩ := hIn
    ⟨x, hxR, fun i hi => hxu ⟨i.val, hi⟩ ▸ huI ⟨i.val, hi⟩⟩
  let m := Nat.findGreatest good p
  have hnm : n ≤ m := Nat.le_findGreatest hnp.le hgn
  obtain ⟨x₀, hx₀R, hx₀I⟩ : good m :=
    Nat.findGreatest_spec (P := good) (Nat.zero_le p)
      (let ⟨x, hxR, _⟩ := hgn; ⟨x, hxR, fun _ h => (Nat.not_lt_zero _ h).elim⟩)
  have hmp : m < p :=
    lt_of_le_of_ne (Nat.findGreatest_le p) fun h =>
      hIp x₀ hx₀R fun i => hx₀I i (Nat.lt_of_lt_of_eq i.isLt h.symm)
  have hnot : ¬ good (m + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (Nat.succ_le_of_lt hmp)
  let W : Set R := {x | ∀ i : Fin p, i.val < m → x.val i ∈ I}
  have hWabs : hR.subtypeAlg.IsAbsorbing W := by
    obtain ⟨r, t, hIsub, _, _, hIt⟩ := hI.2.1
    refine ⟨r, t,
      fun _ f x hx i hi => by
        simpa only [IsSubalg.subtypeAlg_op_val, pow, pi_op, Function.comp_def] using
          hIsub.op_mem f (fun j => (x j).val i) (fun j => hx j i hi),
      isSubalg_univ _, Set.subset_univ _, fun x j _ hx i hi => ?_⟩
    rw [hR.subtypeAlg_eval_val, pow, eval_pi]
    exact hIt _ j (fun _ => trivial) fun q hq => hx q hq i hi
  have hpick : ∀ target : Fin p, (∀ x ∈ W, x.val target ∉ I) →
      ∃ J : Set α, A.IsMinAbs J ∧ J ≠ I ∧ ∃ x ∈ W, x.val target ∈ J := by
    intro target hdisj
    let T : SetRel R α := {q | q.1.val target = q.2}
    have hTsub : (hR.subtypeAlg.prod A).IsSubalg T := fun _ f x hx => by
      simpa only [T, Set.mem_ofPred_eq, prod_op, IsSubalg.subtypeAlg_op_val, pow, pi_op,
        Function.comp_def] using congrArg (A.op f) (funext hx)
    have hT2 : ∀ a : α, ∃ x : R, (x, a) ∈ T := fun a => by
      obtain ⟨x, hxR, hx0⟩ := hsub a
      refine ⟨⟨shift (p - target.val) x, hcyc.shift_mem _ hxR⟩, ?_⟩
      simpa only [T, Set.mem_ofPred_eq, shift, Nat.add_sub_of_le target.isLt.le, Nat.mod_self]
        using hx0
    obtain ⟨J, hJ, hJB⟩ := exists_minAbs_subset (⟨x₀ target, ⟨x₀, hx₀R⟩, hx₀I, rfl⟩ :
      {a : α | ∃ x ∈ W, (x, a) ∈ T}.Nonempty) (isAbsorbing_image_right hTsub hT2 hWabs)
    obtain ⟨a, haJ⟩ := hJ.1
    obtain ⟨x, hxW, hxt⟩ := hJB haJ
    exact ⟨J, hJ, fun hJI => hdisj x hxW (hJI ▸ hxt.symm ▸ haJ), x, hxW, hxt.symm ▸ haJ⟩
  have hprev : ∀ j : ℕ, j < p → (j + 1 + (p - 1)) % p = j := fun j hj => by
    rw [show j + 1 + (p - 1) = j + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hlast : p - 1 < p := Nat.sub_lt hp0 Nat.one_pos
  constructor
  · obtain ⟨J, hJ, hJI, x, hxW, hxJ⟩ := hpick ⟨m, hmp⟩ fun x hxW hmI =>
      hnot ⟨x.val, x.property, fun i hi =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (hxW i)
          fun h => (Fin.ext h : i = ⟨m, hmp⟩) ▸ hmI⟩
    refine ⟨J, hJ, hJI, fun i => shift (m - n) x.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnp⟩,
      ⟨shift (m - n) x.val, hcyc.shift_mem _ x.property, fun _ => rfl⟩,
      fun i => hxW _ (by dsimp only; rw [Fin.val_castSucc, Nat.mod_eq_of_lt (by omega)]; omega), ?_⟩
    simpa only [shift, Fin.val_last, show n + (m - n) = m by omega, Nat.mod_eq_of_lt hmp] using hxJ
  · obtain ⟨J', hJ', hJ'I, x, hxW, hxJ'⟩ := hpick ⟨p - 1, hlast⟩ fun x hxW hlI =>
      hnot ⟨shift (p - 1) x.val, hcyc.shift_mem _ x.property, fun i hi => by
        cases h : i.val with
        | zero => simpa only [shift, h, Nat.zero_add, Nat.mod_eq_of_lt hlast] using hlI
        | succ j =>
          simpa only [shift, h, hprev j (by omega)] using hxW ⟨j, by omega⟩ (by dsimp only; omega)⟩
    refine ⟨J', hJ', hJ'I, fun i => shift (p - 1) x.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnp⟩,
      ⟨shift (p - 1) x.val, hcyc.shift_mem _ x.property, fun _ => rfl⟩, ?_, fun i => ?_⟩
    · simpa only [shift, Fin.val_zero, Nat.zero_add, Nat.mod_eq_of_lt hlast] using hxJ'
    · simpa only [shift, Fin.val_succ, hprev i.val (by omega)] using
        hxW ⟨i.val, by omega⟩ (by dsimp only; omega)

/-- For `1 ≤ n < p` (`p` prime, `Nat.card α < p`), `A` finite simple, `R` nonempty cyclic subdirect
without constant tuples, and `I ◁ A`, the interior-`I` stride relation `E = strideIn hnp R I` is a
subalgebra of `A.prod A` whose left and right projections absorb `A`, and `E` is linked on its
projections ([Barto and Kozik][BartoKozik2012], Section 4.1 Claim 4.10, pp. 22–23). -/
theorem strideIn_props {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (hsimp : A.IsSimple)
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card α < p) (hn1 : 1 ≤ n) (hnp : n < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hne : R.Nonempty)
    (hcyc : IsCyclicRel R) (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, hp.pos⟩ = a)
    (hconst : ∀ a : α, (fun _ : Fin p => a) ∉ R)
    {I : Set α} (hI : A.IsAbsorbing I) :
    let E := strideIn hnp R I
    (A.prod A).IsSubalg E ∧
    A.IsAbsorbing {a : α | ∃ b : α, (a, b) ∈ E} ∧
    A.IsAbsorbing {b : α | ∃ a : α, (a, b) ∈ E} ∧
    IsLinked (α := {a : α // ∃ b : α, (a, b) ∈ E}) (β := {b : α // ∃ a : α, (a, b) ∈ E})
      {q | (q.1.val, q.2.val) ∈ E} := by
  intro E
  let S := strideIn hnp R Set.univ
  have hmem : ∀ {J : Set α} {a b : α}, (a, b) ∈ strideIn hnp R J ↔
      ∃ x ∈ R, x ⟨0, hp.pos⟩ = a ∧ x ⟨n, hnp⟩ = b ∧
        ∀ i : Fin p, 0 < i.val → i.val < n → x i ∈ J := fun {_ _ _} =>
    ⟨fun ⟨_, ⟨x, hR', hu⟩, h0, hn, hJ⟩ => ⟨x, hR', (hu 0).trans h0, (hu _).trans hn,
        fun i a b => (hu ⟨i.val, by omega⟩).symm ▸ hJ ⟨i.val, by omega⟩ a b⟩,
     fun ⟨x, hR', h0, hn, hJ⟩ => ⟨fun i => x ⟨i.val, by omega⟩, ⟨x, hR', fun _ => rfl⟩,
        h0, hn, fun i => hJ ⟨i.val, by omega⟩⟩⟩
  let sh (m : ℕ) (x : Fin p → α) : Fin p → α := fun i => x ⟨(i.val + m) % p, Nat.mod_lt _ hp.pos⟩
  have hsub_of : ∀ {J : Set α}, A.IsSubalg J → (A.prod A).IsSubalg (strideIn hnp R J) := by
    intro J hJ _ f q hq
    choose x hR' h0 hn hJ' using fun i => hmem.mp (hq i)
    exact hmem.mpr ⟨(A.pow p).op f x, hR.op_mem f x hR', congrArg (A.op f) (funext h0),
      congrArg (A.op f) (funext hn), fun i h1 h2 => hJ.op_mem f _ fun r => hJ' r i h1 h2⟩
  obtain ⟨k, t, hIsub, _, _, hIabs⟩ := hI
  have hES : (A.prod A).IsAbsorbingInBy t E S := by
    refine ⟨hsub_of hIsub, hsub_of (isSubalg_univ A),
      fun _ ⟨u, hu, h0, hn, _⟩ => ⟨u, hu, h0, hn, fun _ _ _ => trivial⟩, fun q j hqS hqE => ?_⟩
    choose x hR' h0 hn hI' using fun i => show ∃ x ∈ R, x ⟨0, hp.pos⟩ = (q i).1 ∧
        x ⟨n, hnp⟩ = (q i).2 ∧ (i ≠ j → ∀ r : Fin p, 0 < r.val → r.val < n → x r ∈ I) from
      if h : i = j then let ⟨x, a, b, c, _⟩ := hmem.mp (hqS i); ⟨x, a, b, c, (absurd h ·)⟩
      else let ⟨x, a, b, c, d⟩ := hmem.mp (hqE i h); ⟨x, a, b, c, fun _ => d⟩
    exact hmem.mpr ⟨(A.pow p).eval t x, hR.eval_mem t hR',
      by simp only [pow, eval_pi, eval_prod, Function.comp_def, h0],
      by simp only [pow, eval_pi, eval_prod, Function.comp_def, hn],
      fun r h1 h2 => (show (A.pow p).eval t x r = A.eval t (fun i => x i r) by
        rw [pow, eval_pi]) ▸ hIabs _ j (fun _ => trivial) fun i hi => hI' i hi r h1 h2⟩
  have hSsub : IsSubdirect S :=
    ⟨fun a => let ⟨x, hR', h0⟩ := hsub a
        ⟨x ⟨n, hnp⟩, hmem.mpr ⟨x, hR', h0, rfl, fun _ _ _ => trivial⟩⟩,
     fun b => let ⟨x, hR', h0⟩ := hsub b
        ⟨sh (p - n) x ⟨0, hp.pos⟩, hmem.mpr ⟨sh (p - n) x, hcyc.shift_mem (p - n) hR', rfl,
          (congrArg x (Fin.ext (by simp only [Nat.add_sub_cancel' hnp.le, Nat.mod_self]))).trans h0,
          fun _ _ _ => trivial⟩⟩⟩
  have hproj : ∀ {Q R' : SetRel α α}, (A.prod A).IsAbsorbingInBy t Q R' →
      (∀ a, ∃ b, (a, b) ∈ R') → A.IsAbsorbing {a | ∃ b, (a, b) ∈ Q} := fun hQR htot =>
    ⟨k, t, fun _ f x hx => by
        choose b hb using hx
        exact ⟨A.op f b, hQR.1.op_mem f (fun i => (x i, b i)) hb⟩,
      isSubalg_univ A, Set.subset_univ _, fun x j _ hx => by
        choose b hbR hbQ using fun i => show ∃ b, (x i, b) ∈ _ ∧ (i ≠ j → (x i, b) ∈ _) from
          if h : i = j then let ⟨b, hb⟩ := htot (x i); ⟨b, hb, (absurd h ·)⟩
          else let ⟨b, hb⟩ := hx i h; ⟨b, hQR.2.2.1 hb, fun _ => hb⟩
        have hm := hQR.2.2.2 (fun i => (x i, b i)) j hbR fun i hi => hbQ i hi
        exact ⟨A.eval t b, by rwa [eval_prod] at hm⟩⟩
  have hinv : (A.prod A).IsAbsorbingInBy t E.inv S.inv :=
    ⟨isSubalg_inv hES.1, isSubalg_inv hES.2.1, fun _ h => hES.2.2.1 h, fun q j hqS hqE => by
      simpa only [SetRel.mem_inv, eval_prod, Function.comp_def] using
        hES.2.2.2 (fun i => ((q i).2, (q i).1)) j hqS hqE⟩
  have hlinkS : IsLinked S := by
    by_contra hnlink
    let f : α → α := fun a => (hSsub.1 a).choose
    have hf : ∀ x ∈ R, ∀ i : Fin p, x ⟨(i.val + n) % p, Nat.mod_lt _ hp.pos⟩ = f (x i) :=
      fun x hx i => by_contra fun hne' => hnlink <| isLinked_of_fork_simple hsimp hES.2.1 hSsub
        (hmem.mpr ⟨sh i.val x, hcyc.shift_mem i.val hx,
          congrArg x (Fin.ext (by simp only [Nat.zero_add, Nat.mod_eq_of_lt i.isLt])),
          congrArg x (Fin.ext (by rw [Nat.add_comm])), fun _ _ _ => trivial⟩)
        (hSsub.1 (x i)).choose_spec hne'
    have hfm : ∀ x ∈ R, ∀ m : ℕ, x ⟨(m * n) % p, Nat.mod_lt _ hp.pos⟩ = f^[m] (x ⟨0, hp.pos⟩) :=
      fun x hx m => Nat.rec (congrArg x (Fin.ext (by simp only [Nat.zero_mul, Nat.zero_mod])))
        (fun m ih => by
          rw [Function.iterate_succ_apply', ← ih, ← hf x hx]
          exact congrArg x (Fin.ext (by simp only [Nat.mod_add_mod, Nat.succ_mul]))) m
    have hfid : ∀ a : α, f a = a := fun a => by_contra fun hfix => by
      obtain ⟨x, hx, rfl⟩ := hsub a
      have : Fact p.Prime := ⟨hp⟩
      have : Fintype α := Fintype.ofFinite α
      have hle := Function.minimalPeriod_le_card (f := f) (x := x ⟨0, hp.pos⟩)
      rw [Function.minimalPeriod_eq_prime (by simpa only [Function.IsPeriodicPt,
        Function.IsFixedPt, Nat.mul_mod_right] using (hfm x hx p).symm) hfix] at hle
      exact absurd (hle.trans_eq Nat.card_eq_fintype_card.symm) hcard.not_ge
    obtain ⟨x, hx⟩ := hne
    have hsurj : Function.Surjective
        fun m : Fin p => (⟨(m.val * n) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) :=
      Finite.injective_iff_surjective.mp fun m₁ m₂ hm => Fin.ext <| by
        have hmod := Nat.ModEq.cancel_right_of_coprime
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn1 hnp)) (congrArg Fin.val hm)
        rwa [Nat.ModEq, Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at hmod
    suffices x = fun _ => x ⟨0, hp.pos⟩ from hconst _ (this ▸ hx)
    funext i
    obtain ⟨m, rfl⟩ := hsurj i
    simpa only [Function.iterate_fixed (hfid (x ⟨0, hp.pos⟩)) m.val] using hfm x hx m.val
  exact ⟨hES.1, hproj hES hSsub.1, hproj hinv hSsub.2,
    isLinked_restrict_of_isAbsorbingIn hlinkS ⟨k, t, hES⟩⟩

/-- Under the inductive hypotheses `(P1)` and `(P2)` at `n` (`1 ≤ n < p`) with `I^p` disjoint from
`R`, the extension relation `stepRel hnp R` is linked
([Barto and Kozik][BartoKozik2012], Section 4.1 Claim 4.11, p. 23). -/
theorem isLinked_stepRel_of_ind {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hsimp : A.IsSimple)
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card α < p) (hn1 : 1 ≤ n) (hnp : n < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, hp.pos⟩ = a)
    (hconst : ∀ a : α, (fun _ : Fin p => a) ∉ R)
    {I : Set α} (hI : A.IsMinAbs I) (hIp : ∀ x ∈ R, ¬ ∀ i : Fin p, x i ∈ I)
    (hIn : Set.univ.pi (fun _ : Fin n => I) ⊆ projPrefix (Nat.le_of_lt hnp) R)
    (hP2 : A.HasMinAbsBox (Nat.le_of_lt hnp) R) :
    IsLinked (stepRel hnp R) := by
  by_contra hnlink
  let Rn := projPrefix hnp.le R
  let E := strideIn hnp R I
  have hRn := isSubalg_projPrefix hnp.le hR
  have hSsub := isSubalg_stepRel hnp hR
  have hSdir := isSubdirect_stepRel hnp hcyc hsub
  obtain ⟨a₀, ha₀⟩ := hI.1
  obtain ⟨⟨J, hJ, hJI, u, huR, huI, huJ⟩, ⟨J', hJ', _, u', hu'R, hu'J', hu'I⟩⟩ :=
    exists_distinct_minAbs_ext hnp hR hcyc hsub hI hIp
      ⟨fun _ => a₀, hIn fun _ _ => ha₀, fun _ => ha₀⟩
  obtain ⟨hEsub, hV₁abs, hV₂abs, hElink⟩ := strideIn_props hsimp hp hcard hn1 hnp hR
    ⟨_, (hsub a₀).choose_spec.1⟩ hcyc hsub hconst hI.2.1
  have ⟨_, _, hV₁sub, _, _, _⟩ := hV₁abs
  have ⟨_, _, hV₂sub, _, _, _⟩ := hV₂abs
  let V₁ : Set α := {a | ∃ b, (a, b) ∈ E}
  let V₂ : Set α := {b | ∃ a, (a, b) ∈ E}
  let Eres : SetRel V₁ V₂ := {q | (q.1.val, q.2.val) ∈ E}
  have hEres_sub : (hV₁sub.subtypeAlg.prod hV₂sub.subtypeAlg).IsSubalg Eres :=
    fun _ f q hq => hEsub.op_mem f (fun i => ((q i).1.val, (q i).2.val)) hq
  have hEres_dir : IsSubdirect Eres :=
    ⟨fun ⟨_, b, hb⟩ => ⟨⟨b, _, hb⟩, hb⟩, fun ⟨_, a, ha⟩ => ⟨⟨a, _, ha⟩, ha⟩⟩
  have huniq : ∀ {C : Set V₁} {D₁ D₂ : Set V₂}, hV₁sub.subtypeAlg.IsMinAbs C →
      hV₂sub.subtypeAlg.IsMinAbs D₁ → hV₂sub.subtypeAlg.IsMinAbs D₂ →
      C ×ˢ D₁ ⊆ Eres → C ×ˢ D₂ ⊆ Eres → D₁ = D₂ := fun {C _ _} hC hD₁ hD₂ h1 h2 => by
    obtain ⟨c₀, hc₀⟩ := hC.1
    let F : Fin n → Set α := fun i => if i.val = 0 then Subtype.val '' C else I
    have hF : ∀ i, A.IsMinAbs (F i) := fun i => by
      by_cases hi : i.val = 0 <;> simp only [F, hi, ↓reduceIte, hI]
      exact hC.image_subtype hV₁sub hV₁abs
    have hmk : ∀ {D : Set V₂}, hV₂sub.subtypeAlg.IsMinAbs D → C ×ˢ D ⊆ Eres →
        ∃ v : Rn, ∃ d ∈ Subtype.val '' D, v.val ∈ Set.univ.pi F ∧ (v, d) ∈ stepRel hnp R :=
      fun hD hCD => by
        obtain ⟨d, hd⟩ := hD.1
        obtain ⟨w, ⟨x, hxR, hxw⟩, h0, hn, hI'⟩ := hCD (a := (c₀, d)) ⟨hc₀, hd⟩
        refine ⟨⟨_, x, hxR, fun i => hxw i.castSucc⟩, d.val, ⟨d, hd, rfl⟩, fun i _ => ?_,
          w, ⟨x, hxR, hxw⟩, fun _ => rfl, hn⟩
        by_cases hi : i.val = 0
        · simpa only [F, hi, ↓reduceIte] using
            ⟨c₀, hc₀, h0.symm.trans (congrArg w (Fin.ext hi.symm))⟩
        · simpa only [F, hi, ↓reduceIte] using hI' i.castSucc (Nat.pos_of_ne_zero hi) i.isLt
    obtain ⟨v₁, d₁, hd₁, hv₁F, hS₁⟩ := hmk hD₁ h1
    obtain ⟨v₂, d₂, hd₂, hv₂F, hS₂⟩ := hmk hD₂ h2
    have hPm := isMinAbs_pi_in_subalg hF hRn (hP2 F hF ⟨v₁.val, hv₁F, v₁.property⟩)
    have hD₁' := hD₁.image_subtype hV₂sub hV₂abs
    have hD₂' := hD₂.image_subtype hV₂sub hV₂abs
    obtain ⟨a₁, ha₁, h₁⟩ :=
      (isSubdirect_inter_minAbs hSsub hSdir hPm hD₁' ⟨(v₁, d₁), ⟨hv₁F, hd₁⟩, hS₁⟩).1 v₁ hv₁F
    obtain ⟨a₂, ha₂, h₂⟩ :=
      (isSubdirect_inter_minAbs hSsub hSdir hPm hD₂' ⟨(v₂, d₂), ⟨hv₂F, hd₂⟩, hS₂⟩).1 v₁ hv₁F
    exact Set.image_injective.mpr Subtype.val_injective <|
      (isMinAbs_eq_or_disjoint hD₁' hD₂').resolve_right fun hdisj =>
        hnlink (isLinked_of_fork_simple hsimp hSsub hSdir h₁ h₂
          fun h => Set.disjoint_left.mp hdisj ha₁ (h ▸ ha₂))
  have huE : (u 0, u (Fin.last n)) ∈ E := ⟨u, huR, rfl, rfl, fun i _ hin => huI ⟨i.val, hin⟩⟩
  have hu'E : (u' 0, u' (Fin.last n)) ∈ E := ⟨u', hu'R, rfl, rfl, fun i hi0 _ => by
    simpa only [Fin.succ, Nat.sub_add_cancel hi0] using hu'I ⟨i.val - 1, by omega⟩⟩
  have hu'n : u' (Fin.last n) ∈ I := by
    simpa only [Fin.succ, Fin.last, Nat.sub_add_cancel hn1] using hu'I ⟨n - 1, by omega⟩
  obtain ⟨hIV₁, hI₁⟩ := isMinAbs_preimage_subtype hV₁sub hV₁abs hI ⟨u 0, huI ⟨0, hn1⟩, _, huE⟩
  obtain ⟨hJV₂, hJ₂⟩ := isMinAbs_preimage_subtype hV₂sub hV₂abs hJ ⟨_, huJ, _, huE⟩
  obtain ⟨hJ'V₁, hJ'₁⟩ := isMinAbs_preimage_subtype hV₁sub hV₁abs hJ' ⟨u' 0, hu'J', _, hu'E⟩
  obtain ⟨hIV₂, hI₂⟩ := isMinAbs_preimage_subtype hV₂sub hV₂abs hI ⟨_, hu'n, _, hu'E⟩
  have hIJ := prod_subset_of_isLinked_minAbs (ht.subtype hV₁sub) (ht.subtype hV₂sub) hEres_sub
    hEres_dir hElink hI₁ hJ₂ ⟨(⟨_, hIV₁ (huI ⟨0, hn1⟩)⟩, ⟨_, hJV₂ huJ⟩), ⟨huI ⟨0, hn1⟩, huJ⟩, huE⟩
  have hJ'I := prod_subset_of_isLinked_minAbs (ht.subtype hV₁sub) (ht.subtype hV₂sub) hEres_sub
    hEres_dir hElink hJ'₁ hI₂ ⟨(⟨_, hJ'V₁ hu'J'⟩, ⟨_, hIV₂ hu'n⟩), ⟨hu'J', hu'n⟩, hu'E⟩
  obtain ⟨m, hm⟩ := exists_minAbsAdj_relPow_of_isLinked (ht.subtype hV₁sub) (ht.subtype hV₂sub)
    hEres_sub hEres_dir hElink ⟨_, hI₁⟩ ⟨_, hJ'₁⟩
  have hchain : ∀ k (C : {C : Set V₁ // hV₁sub.subtypeAlg.IsMinAbs C}),
      (⟨_, hI₁⟩, C) ∈ relPow (MinAbsAdj hV₁sub.subtypeAlg hV₂sub.subtypeAlg Eres) k →
      C.val ×ˢ (Subtype.val ⁻¹' J) ⊆ Eres :=
    Nat.rec (fun _ h => (SetRel.mem_id.mp h) ▸ hIJ) fun _ ih _ ⟨Cm, hm, D, hD, hmD, hCD⟩ =>
      huniq Cm.property hD hJ₂ hmD (ih Cm hm) ▸ hCD
  exact hJI <| (isMinAbs_eq_or_disjoint hJ hI).resolve_right fun hdisj =>
    let ⟨j, hj⟩ := hJ.1
    Set.disjoint_left.mp hdisj hj <|
      (Set.ext_iff.mp (huniq hJ'₁ hJ₂ hI₂ (hchain m ⟨_, hJ'₁⟩ hm) hJ'I) ⟨j, hJV₂ hj⟩).mp hj

/-- Every vertex of `I^n` reaches a common vertex `w` of `R_n` via a length-`n` directed walk in
`deBruijnRel hnp R` ([Barto and Kozik][BartoKozik2012], Section 4.1 Claim 4.13, p. 24). -/
theorem exists_walk_common_of_box {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {p n : ℕ} (hn1 : 1 ≤ n) (hnp : n < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, Nat.lt_of_lt_of_le hn1 (Nat.le_of_lt hnp)⟩ = a)
    {I : Set α} (hI : A.IsMinAbs I)
    (hIn : Set.univ.pi (fun _ : Fin n => I) ⊆ projPrefix (Nat.le_of_lt hnp) R)
    (hP2 : A.HasMinAbsBox hnp R) :
    ∃ w : projPrefix (Nat.le_of_lt hnp) R,
      ∀ u : projPrefix (Nat.le_of_lt hnp) R, (∀ i : Fin n, u.val i ∈ I) →
        AlgWalk (deBruijnRel hnp R) u w n := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hn1 (Nat.le_of_lt hnp)
  have htail : ∀ {u : Fin (n + 1) → α}, u ∈ projPrefix hnp R →
      Fin.tail u ∈ projPrefix (Nat.le_of_lt hnp) R := by
    rintro u ⟨x, hxR, hxu⟩
    exact ⟨rotTuple x, hcyc x hxR, fun i => by
      simpa only [Fin.tail, rotTuple, rot, Fin.val_succ,
        Nat.mod_eq_of_lt (by omega : i.val + 1 < p)] using hxu i.succ⟩
  have hsnoc_mem : ∀ {G : Fin n → Set α} {B : Set α} {v : Fin n → α} {b : α},
      (∀ i, v i ∈ G i) → b ∈ B → ∀ i,
        Fin.snoc (α := fun _ => α) v b i ∈ Fin.snoc (α := fun _ => Set α) G B i :=
    fun hv hb i => by
      simp only [Fin.snoc, cast_eq]
      split_ifs <;> [exact hv _; exact hb]
  obtain ⟨a₀, ha₀⟩ := hI.1
  have hmain : ∀ m ≤ n, ∃ (F : Fin n → Set α) (w : projPrefix (Nat.le_of_lt hnp) R),
      (∀ i, A.IsMinAbs (F i)) ∧ (∀ i, w.val i ∈ F i) ∧ (∀ i : Fin n, i.val < n - m → F i = I) ∧
      ∀ u : projPrefix (Nat.le_of_lt hnp) R, (∀ i, u.val i ∈ I) →
        ∃ v : projPrefix (Nat.le_of_lt hnp) R,
          (∀ i : Fin n, v.val i =
            if h : i.val < n - m then u.val ⟨i.val + m, by omega⟩ else w.val i) ∧
          AlgWalk (deBruijnRel hnp R) u v m := fun m hm => by
    induction m with
    | zero => exact ⟨fun _ => I, ⟨fun _ => a₀, hIn fun _ _ => ha₀⟩, fun _ => hI, fun _ => ha₀,
        fun _ _ => rfl, fun u _ => ⟨u, fun i => by simp [i.isLt], AlgWalk.refl u⟩⟩
    | succ m ih =>
      obtain ⟨F, w, hF, hwF, hFI, hwalk⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨x₀, hx₀R, hx₀w⟩ := w.property
      have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
      obtain ⟨k, t, ht⟩ := exists_common_absorbing_term (Fin n) F fun i => (hF i).2.1
      obtain ⟨B, hB, hBD⟩ := exists_minAbs_subset
        (B := {b | ∃ u ∈ projPrefix hnp R, (∀ i : Fin n, u i.castSucc ∈ F i) ∧ u (Fin.last n) = b})
        ⟨x₀ ⟨n, hnp⟩, fun i => x₀ ⟨i.val, by omega⟩, ⟨x₀, hx₀R, fun _ => rfl⟩,
          fun i => by simpa only [Fin.val_castSucc, hx₀w i] using hwF i, rfl⟩
        ⟨k, t, fun _ f y hy => by
            choose u huR huF huy using hy
            choose x hxR hxu using huR
            exact ⟨(A.pow (n + 1)).op f u, ⟨(A.pow p).op f x, hR.op_mem f x hxR,
                fun i => congrArg (A.op f) (funext fun s => hxu s i)⟩,
              fun i => (ht i).1.op_mem f (fun s => u s i.castSucc) fun s => huF s i,
              congrArg (A.op f) (funext huy)⟩,
          isSubalg_univ A, Set.subset_univ _, fun y j _ hy => by
            have hxex : ∀ r : Fin k, ∃ x ∈ R, x ⟨n, hnp⟩ = y r ∧
                (r ≠ j → ∀ i : Fin n, x ⟨i.val, by omega⟩ ∈ F i) := fun r => by
              by_cases hr : r = j
              · obtain ⟨z, hzR, hz0⟩ := hsub (y r)
                exact ⟨fun i => z ⟨(i.val + (p - n)) % p, Nat.mod_lt _ hp0⟩,
                  hcyc.shift_mem (p - n) hzR, by
                  simpa only [Nat.add_sub_cancel' (Nat.le_of_lt hnp), Nat.mod_self] using hz0,
                  fun h => (h hr).elim⟩
              · obtain ⟨u, ⟨x, hxR, hxu⟩, huF, huy⟩ := hy r hr
                exact ⟨x, hxR, (hxu (Fin.last n)).trans huy,
                  fun _ i => (hxu i.castSucc).symm ▸ huF i⟩
            choose x hxR hxn hxi using hxex
            exact ⟨fun i => (A.pow p).eval t x ⟨i.val, by omega⟩,
              ⟨(A.pow p).eval t x, hR.eval_mem t hxR, fun _ => rfl⟩,
              fun i => (eval_pi (fun _ : Fin p => A) t x ⟨i.val, by omega⟩).symm ▸
                (ht i).2.2.2 _ j (fun _ => trivial) fun r hr => hxi r hr i,
              (eval_pi (fun _ : Fin p => A) t x ⟨n, hnp⟩).trans (congrArg (A.eval t) (funext hxn))⟩⟩
      obtain ⟨b, hbB⟩ := hB.1
      obtain ⟨u₀, hu₀R, hu₀F, hu₀b⟩ := hBD hbB
      have hFB : ∀ i, A.IsMinAbs (Fin.snoc (α := fun _ => Set α) F B i) := fun i => by
        simp only [Fin.snoc, cast_eq]
        split_ifs <;> [exact hF _; exact hB]
      have hsnoc : Set.univ.pi (Fin.snoc F B) ⊆ projPrefix hnp R := hP2 (Fin.snoc F B) hFB
        ⟨u₀, fun i _ => (congrArg (fun x => x i ∈ Fin.snoc (α := fun _ => Set α) F B i)
          (Fin.snoc_init_self u₀)).mp (hsnoc_mem hu₀F (hu₀b.symm ▸ hbB) i), hu₀R⟩
      refine ⟨Fin.tail (Fin.snoc (α := fun _ => Set α) F B),
        ⟨Fin.tail (Fin.snoc (α := fun _ => α) w.val b),
          htail <| hsnoc fun i _ => hsnoc_mem hwF hbB i⟩,
        fun i => hFB i.succ, fun i => hsnoc_mem hwF hbB i.succ, fun i hi => ?_, fun u huI => ?_⟩
      · have h1 : i.val + 1 < n := by omega
        simp only [Fin.tail, Fin.snoc, cast_eq, Fin.val_succ, h1, ↓reduceDIte]
        exact hFI ⟨i.val + 1, h1⟩ (show i.val + 1 < n - m by omega)
      obtain ⟨v, hv, huv⟩ := hwalk u huI
      have hzR : Fin.snoc v.val b ∈ projPrefix hnp R := hsnoc fun i _ =>
        hsnoc_mem (fun l => (hv l).symm ▸ by
          split_ifs with h <;> [exact hFI l h ▸ huI _; exact hwF l]) hbB i
      refine ⟨⟨Fin.tail (Fin.snoc (α := fun _ => α) v.val b), htail hzR⟩, fun i => ?_,
        AlgWalk.fwd huv ⟨Fin.snoc v.val b, hzR, fun l => Fin.snoc_castSucc _ _ l, fun _ => rfl⟩⟩
      simp only [Fin.tail, Fin.snoc, cast_eq, Fin.val_succ, Fin.castLT]
      split_ifs with h1 h2
      · simp only [hv ⟨i.val + 1, h1⟩, show i.val + 1 < n - m by omega, ↓reduceDIte]
        exact congrArg u.val (Fin.ext (show i.val + 1 + m = i.val + (m + 1) by omega))
      · simp only [hv ⟨i.val + 1, h1⟩, show ¬ i.val + 1 < n - m by omega, ↓reduceDIte]
      · omega
      · rfl
  obtain ⟨_, w, _, _, _, hwalk⟩ := hmain n le_rfl
  exact ⟨w, fun u huI => let ⟨_, hv, huv⟩ := hwalk u huI
    (Subtype.ext (funext fun i => by
      simpa only [Nat.sub_self, Nat.not_lt_zero, ↓reduceDIte] using hv i)) ▸ huv⟩

/-- For any `b ∈ I`, the constant vertex `(b, …, b)` in `R_n` admits a closed walk of algebraic
length `1` in `deBruijnRel hnp R` ([Barto and Kozik][BartoKozik2012], Section 4.1 Claim 4.14,
p. 24). -/
theorem exists_deBruijn_algLen_one {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hsimp : A.IsSimple)
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card α < p) (hn1 : 1 ≤ n) (hnp : n < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, hp.pos⟩ = a)
    (hconst : ∀ a : α, (fun _ : Fin p => a) ∉ R)
    {I : Set α} (hI : A.IsMinAbs I) (hIp : ∀ x ∈ R, ¬ ∀ i : Fin p, x i ∈ I)
    (hIn : Set.univ.pi (fun _ : Fin n => I) ⊆ projPrefix (Nat.le_of_lt hnp) R)
    (hP2 : A.HasMinAbsBox hnp R) {b : α} (hb : b ∈ I) :
    AlgWalk (deBruijnRel hnp R)
      ⟨fun _ => b, hIn fun _ _ => hb⟩ ⟨fun _ => b, hIn fun _ _ => hb⟩ 1 := by
  let E := strideIn hnp R I
  let EL : Set α := {a | ∃ c, (a, c) ∈ E}
  let ER : Set α := {c | ∃ a, (a, c) ∈ E}
  have hRne : R.Nonempty := let ⟨x, hx, _⟩ := hsub b; ⟨x, hx⟩
  obtain ⟨hEsub, hELabs, hERabs, hElink⟩ :=
    strideIn_props hsimp hp hcard hn1 hnp hR hRne hcyc hsub hconst hI.2.1
  have hELsub : A.IsSubalg EL := let ⟨_, _, h, _, _, _⟩ := hELabs; h
  have hERsub : A.IsSubalg ER := let ⟨_, _, h, _, _, _⟩ := hERabs; h
  let E' : SetRel EL ER := {q | (q.1.val, q.2.val) ∈ E}
  have hE'sub : (hELsub.subtypeAlg.prod hERsub.subtypeAlg).IsSubalg E' :=
    fun _ f x hx => hEsub.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx
  have hE'sd : IsSubdirect E' :=
    ⟨fun ⟨a, c, hac⟩ => ⟨⟨c, a, hac⟩, hac⟩, fun ⟨c, a, hac⟩ => ⟨⟨a, c, hac⟩, hac⟩⟩
  let head (a : α) : Fin n → α := fun i => if i.val = 0 then a else b
  let tail (d : α) : Fin n → α := fun i => if i.val + 1 = n then d else b
  have hEdge : ∀ {C D : Set α}, A.IsMinAbs C → A.IsMinAbs D → ((C ×ˢ D) ∩ E).Nonempty →
      ∀ a ∈ C, ∀ d ∈ D, ∃ (ha : head a ∈ projPrefix (Nat.le_of_lt hnp) R)
        (hd : tail d ∈ projPrefix (Nat.le_of_lt hnp) R),
        (⟨head a, ha⟩, ⟨tail d, hd⟩) ∈ deBruijnRel hnp R := by
    intro C D hC hD ⟨⟨a₀, d₀⟩, ⟨ha₀C, hd₀D⟩, u, huR, hu0, hun, huI⟩ a haC d hdD
    let F : Fin (n + 1) → Set α := fun i => if i.val = 0 then C else if i.val = n then D else I
    have hbox := hP2 F (fun i => by
      dsimp only [F]
      split_ifs <;> assumption) ⟨u, fun i _ => by
      dsimp only [F]
      split_ifs with h0 hn
      · exact (congrArg u (Fin.ext h0)).trans hu0 ▸ ha₀C
      · exact (congrArg u (Fin.ext hn)).trans hun ▸ hd₀D
      · exact huI i (Nat.pos_of_ne_zero h0) (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hn),
      huR⟩
    let v : Fin (n + 1) → α := fun i => if i.val = 0 then a else if i.val = n then d else b
    obtain ⟨x, hxR, hxv⟩ : v ∈ projPrefix hnp R := hbox fun i _ => by
      dsimp only [F, v]
      split_ifs <;> assumption
    have hvL (i : Fin n) : v i.castSucc = head a i := by
      simp only [v, head, Fin.val_castSucc, Nat.ne_of_lt i.isLt, ↓reduceIte]
    have hvS (i : Fin n) : v i.succ = tail d i := by
      simp only [v, tail, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    refine ⟨⟨x, hxR, fun i => (hxv i.castSucc).trans (hvL i)⟩,
      ⟨rotTuple x, hcyc x hxR, fun i => ?_⟩, v, ⟨x, hxR, hxv⟩, hvL, hvS⟩
    simpa only [rotTuple, rot, Nat.mod_eq_of_lt (by omega : i.val + 1 < p), Fin.val_succ] using
      (hxv i.succ).trans (hvS i)
  have hStep : ∀ {C : Set EL} {D : Set ER},
      hELsub.subtypeAlg.IsMinAbs C → hERsub.subtypeAlg.IsMinAbs D → ((C ×ˢ D) ∩ E').Nonempty →
      ∀ a ∈ C, ∀ d ∈ D, ∃ (ha : head a.val ∈ projPrefix (Nat.le_of_lt hnp) R)
        (hd : tail d.val ∈ projPrefix (Nat.le_of_lt hnp) R),
        (⟨head a.val, ha⟩, ⟨tail d.val, hd⟩) ∈ deBruijnRel hnp R :=
    fun hC hD ⟨⟨a₀, d₀⟩, hmem, hE₀⟩ a ha d hd =>
      hEdge (hC.image_subtype hELsub hELabs) (hD.image_subtype hERsub hERabs)
        ⟨(a₀.val, d₀.val), ⟨⟨a₀, hmem.1, rfl⟩, ⟨d₀, hmem.2, rfl⟩⟩, hE₀⟩
        a.val ⟨a, ha, rfl⟩ d.val ⟨d, hd, rfl⟩
  have hwalk : ∀ (m : ℕ) (C₁ C₂ : {C : Set EL // hELsub.subtypeAlg.IsMinAbs C}),
      (C₁, C₂) ∈ relPow (MinAbsAdj hELsub.subtypeAlg hERsub.subtypeAlg E') m →
      ∀ a₁ ∈ C₁.val, ∀ a₂ ∈ C₂.val,
        ∃ ha₁ ha₂, AlgWalk (deBruijnRel hnp R) ⟨head a₁.val, ha₁⟩ ⟨head a₂.val, ha₂⟩ 0 := by
    intro m
    induction m with
    | zero =>
      rintro C₁ C₂ rfl a₁ ha₁ a₂ ha₂
      obtain ⟨c₀, hc₀⟩ := C₁.property.1
      obtain ⟨d₀, hd₀⟩ := hE'sd.1 c₀
      obtain ⟨D, hD, hDW⟩ := exists_minAbs_subset (B := {y : ER | ∃ x ∈ C₁.val, (x, y) ∈ E'})
        ⟨d₀, c₀, hc₀, hd₀⟩ (isAbsorbing_image_right hE'sub hE'sd.2 C₁.property.2.1)
      obtain ⟨d, hdD⟩ := hD.1
      obtain ⟨c, hcC, hcd⟩ := hDW hdD
      obtain ⟨ha₁, _, h1⟩ := hStep C₁.property hD ⟨(c, d), ⟨hcC, hdD⟩, hcd⟩ a₁ ha₁ d hdD
      obtain ⟨ha₂, _, h2⟩ := hStep C₁.property hD ⟨(c, d), ⟨hcC, hdD⟩, hcd⟩ a₂ ha₂ d hdD
      exact ⟨ha₁, ha₂, ((AlgWalk.refl ⟨head a₁.val, ha₁⟩).fwd h1).bwd h2⟩
    | succ m ih =>
      rintro C₁ C₂ ⟨C', hC', D, hD, hC'D, hC₂D⟩ a₁ ha₁ a₂ ha₂
      obtain ⟨c', hc'⟩ := C'.property.1
      obtain ⟨d, hdD⟩ := hD.1
      obtain ⟨ha₁, _, hw⟩ := ih C₁ C' hC' a₁ ha₁ c' hc'
      obtain ⟨_, _, h1⟩ := hStep C'.property hD ⟨(c', d), ⟨hc', hdD⟩, hC'D ⟨hc', hdD⟩⟩ c' hc' d hdD
      obtain ⟨ha₂, _, h2⟩ :=
        hStep C₂.property hD ⟨(a₂, d), ⟨ha₂, hdD⟩, hC₂D ⟨ha₂, hdD⟩⟩ a₂ ha₂ d hdD
      exact ⟨ha₁, ha₂, (hw.fwd h1).bwd h2⟩
  obtain ⟨⟨_, _, _, u₁, hu₁R, hu₁I, _⟩, ⟨J', hJ', _, u₂, hu₂R, hu₂J', hu₂I⟩⟩ :=
    exists_distinct_minAbs_ext hnp hR hcyc hsub hI hIp
      ⟨fun _ => b, hIn fun _ _ => hb, fun _ => hb⟩
  have hu₁E : (u₁ 0, u₁ (Fin.last n)) ∈ E :=
    ⟨u₁, hu₁R, rfl, rfl, fun i _ hi => hu₁I ⟨i.val, hi⟩⟩
  have hu₂E : (u₂ 0, u₂ (Fin.last n)) ∈ E :=
    ⟨u₂, hu₂R, rfl, rfl, fun i hi _ => by
      simpa only [Fin.succ, Nat.sub_add_cancel hi] using hu₂I ⟨i.val - 1, by omega⟩⟩
  obtain ⟨hIsub, hI'⟩ := isMinAbs_preimage_subtype hELsub hELabs hI
    ⟨u₁ 0, hu₁I ⟨0, hn1⟩, u₁ (Fin.last n), hu₁E⟩
  obtain ⟨hJ'sub, hJ''⟩ := isMinAbs_preimage_subtype hELsub hELabs hJ'
    ⟨u₂ 0, hu₂J', u₂ (Fin.last n), hu₂E⟩
  obtain ⟨m, hm⟩ := exists_minAbsAdj_relPow_of_isLinked
    (ht.subtype hELsub) (ht.subtype hERsub) hE'sub hE'sd hElink ⟨_, hI'⟩ ⟨_, hJ''⟩
  obtain ⟨j', hj'⟩ := hJ'.1
  obtain ⟨_, _, hw⟩ := hwalk m ⟨_, hI'⟩ ⟨_, hJ''⟩ hm ⟨b, hIsub hb⟩ hb ⟨j', hJ'sub hj'⟩ hj'
  have hu₂n : u₂ (Fin.last n) ∈ I := by
    simpa only [Fin.last, Fin.succ, Nat.sub_add_cancel hn1] using hu₂I ⟨n - 1, by omega⟩
  obtain ⟨_, _, hclose⟩ := hEdge hJ' hI ⟨(u₂ 0, u₂ (Fin.last n)), ⟨hu₂J', hu₂n⟩, hu₂E⟩ j' hj' b hb
  simpa only [head, tail, ite_self, zero_add] using hw.fwd hclose

/-- Inductive step for `(P2)` ([Barto and Kozik][BartoKozik2012], Section 4.1, p. 23): when
`stepRel hnp R` is linked and `(P2)` holds at `n`, Proposition 2.15(iii) propagates `(P2)` to
`n + 1`. -/
theorem hasMinAbsBox_succ_of_isLinked_stepRel {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {p n : ℕ} (hnp : n < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le n) hnp⟩ = a)
    (hP2 : A.HasMinAbsBox (Nat.le_of_lt hnp) R) (hlink : IsLinked (stepRel hnp R)) :
    A.HasMinAbsBox hnp R := by
  have hRn := isSubalg_projPrefix hnp.le hR
  have hSsub := isSubalg_stepRel hnp hR
  have hSdir := isSubdirect_stepRel hnp hcyc hsub
  intro F hF ⟨u₀, hu₀F, x₀, hx₀R, hx₀u⟩
  let F' : Fin n → Set α := fun i => F i.castSucc
  have hF' : ∀ i, A.IsMinAbs (F' i) := fun i => hF i.castSucc
  have hbox' : Set.univ.pi F' ⊆ projPrefix hnp.le R := hP2 F' hF'
    ⟨fun i => u₀ i.castSucc, fun i _ => hu₀F i.castSucc trivial, x₀, hx₀R, fun i => hx₀u i.castSucc⟩
  have hC := isMinAbs_pi_in_subalg hF' hRn hbox'
  have hCD : (Subtype.val ⁻¹' Set.univ.pi F') ×ˢ F (Fin.last n) ⊆ stepRel hnp R :=
    prod_subset_of_isLinked_minAbs ((ht.pow n).subtype hRn) ht hSsub hSdir hlink hC (hF _)
      ⟨(⟨fun i => u₀ i.castSucc, x₀, hx₀R, fun i => hx₀u i.castSucc⟩, u₀ (Fin.last n)),
        ⟨fun i _ => hu₀F i.castSucc trivial, hu₀F (Fin.last n) trivial⟩,
        u₀, ⟨x₀, hx₀R, hx₀u⟩, fun _ => rfl, rfl⟩
  intro v hvF
  have hv' : (fun i : Fin n => v i.castSucc) ∈ projPrefix hnp.le R :=
    hbox' fun i _ => hvF i.castSucc trivial
  obtain ⟨w, hwR, hwc, hwl⟩ := hCD (a := (⟨fun i => v i.castSucc, hv'⟩, v (Fin.last n)))
    ⟨fun i _ => hvF i.castSucc trivial, hvF (Fin.last n) trivial⟩
  have hweq : w = v := funext (Fin.lastCases hwl hwc)
  exact hweq ▸ hwR

/-- Inductive step for `(P1)` ([Barto and Kozik][BartoKozik2012], Section 4.1, pp. 23–24): given
`(P1)` at `n` (`1 ≤ n < p`) and `(P2)` at `n + 1`, the algebraic-length-1 loop theorem on the shift
digraph `deBruijnRel hnp R` yields a minimal absorbing `J ◁◁ A` with `J^(n+1) ⊆ R_{n+1}`. -/
theorem exists_minAbs_prefix_succ_of_box {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hsimp : A.IsSimple)
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card α < p) (hn1 : 1 ≤ n) (hnp : n < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, hp.pos⟩ = a)
    (hconst : ∀ a : α, (fun _ : Fin p => a) ∉ R)
    {I : Set α} (hI : A.IsMinAbs I) (hIp : ∀ x ∈ R, ¬ ∀ i : Fin p, x i ∈ I)
    (hIn : Set.univ.pi (fun _ : Fin n => I) ⊆ projPrefix (Nat.le_of_lt hnp) R)
    (hP2 : A.HasMinAbsBox hnp R) :
    ∃ J : Set α, A.IsMinAbs J ∧ Set.univ.pi (fun _ : Fin (n + 1) => J) ⊆ projPrefix hnp R := by
  have hRn := isSubalg_projPrefix hnp.le hR
  have hEsub : (hRn.subtypeAlg.prod hRn.subtypeAlg).IsSubalg (deBruijnRel hnp R) := fun _ f q hq =>
    let ⟨u, h⟩ := Classical.axiomOfChoice hq
    ⟨(A.pow (n + 1)).op f u, (isSubalg_projPrefix hnp hR).op_mem f u fun r => (h r).1,
      fun i => congrArg (A.op f) (funext fun r => (h r).2.1 i),
      fun i => congrArg (A.op f) (funext fun r => (h r).2.2 i)⟩
  have hEdir : IsSubdirect (deBruijnRel hnp R) := by
    refine ⟨fun ⟨_, x, hxR, hxu⟩ => ?_, fun ⟨_, x, hxR, hxu⟩ => ?_⟩
    · refine ⟨⟨fun i => x ⟨i.val + 1, by omega⟩, _, hcyc.shift_mem 1 hxR,
        fun i => congrArg x (Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt i.isLt hnp)))⟩,
        fun i => x ⟨i.val, by omega⟩, ⟨x, hxR, fun _ => rfl⟩, hxu, fun _ => rfl⟩
    · let y : Fin p → α := fun i => x ⟨(i.val + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩
      have hy : ∀ i : Fin n, y ⟨i.val + 1, by omega⟩ = x ⟨i.val, by omega⟩ := fun i =>
        congrArg x (Fin.ext (by
          simp only [show i.val + 1 + (p - 1) = i.val + p by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)))
      exact ⟨⟨fun i => y ⟨i.val, by omega⟩, y, hcyc.shift_mem (p - 1) hxR, fun _ => rfl⟩,
        fun i => y ⟨i.val, by omega⟩, ⟨y, hcyc.shift_mem (p - 1) hxR, fun _ => rfl⟩,
        fun _ => rfl, fun i => (hy i).trans (hxu i)⟩
  obtain ⟨b, hb⟩ := hI.1
  let a₀ : projPrefix hnp.le R := ⟨fun _ => b, hIn fun _ _ => hb⟩
  have hlen := exists_deBruijn_algLen_one ht hsimp hp hcard hn1 hnp hR hcyc hsub hconst hI hIp hIn
    hP2 hb
  obtain ⟨w, hw⟩ := exists_walk_common_of_box hn1 hnp hR hcyc hsub hI hIn hP2
  have hIm := isMinAbs_pi_in_subalg (fun _ : Fin n => hI) hRn hIn
  obtain ⟨K, hK, c, hcK, u, huR, huc, hus⟩ := exists_loop_in_minAbs_of_smooth_algLen_one
    hRn.subtypeAlg ((ht.pow n).subtype hRn) hEsub hEdir hlen hIm.1 hIm.2.1
    fun v hv => ⟨(n : ℤ) + -(n : ℤ), (hw a₀ fun _ => hb).trans (hw v fun i => hv i trivial).symm⟩
  have hcc : ∀ i : Fin n, c.val i = c.val ⟨0, hn1⟩ := fun ⟨k, hk⟩ => by
    induction k with
    | zero => rfl
    | succ k ih => exact (huc ⟨k + 1, hk⟩).symm.trans ((hus ⟨k, by omega⟩).trans (ih (by omega)))
  have hu_const : ∀ i : Fin (n + 1), u i = c.val ⟨0, hn1⟩ := Fin.lastCases
    ((congrArg u (Fin.ext (Nat.sub_add_cancel hn1).symm) :
        u (Fin.last n) = u (⟨n - 1, by omega⟩ : Fin n).succ).trans
      ((hus ⟨n - 1, by omega⟩).trans (hcc ⟨n - 1, by omega⟩)))
    fun i => (huc i).trans (hcc i)
  let J : Set α := {a | ∃ v ∈ K, v.val ⟨0, hn1⟩ = a}
  have hP0sub : (hRn.subtypeAlg.prod A).IsSubalg {q : projPrefix hnp.le R × α |
      q.1.val ⟨0, hn1⟩ = q.2} := fun _ f x hx => congrArg (A.op f) (funext hx)
  have hP0tot : ∀ a : α, ∃ v : projPrefix hnp.le R, v.val ⟨0, hn1⟩ = a := fun a =>
    let ⟨x, hxR, hx0⟩ := hsub a
    ⟨⟨fun i => x ⟨i.val, by omega⟩, x, hxR, fun _ => rfl⟩, hx0⟩
  have hJ : A.IsMinAbs J := by
    refine ⟨⟨c.val ⟨0, hn1⟩, c, hcK, rfl⟩, isAbsorbing_image_right hP0sub hP0tot hK.2.1,
      fun B ⟨b₀, hb₀B⟩ hBJ ⟨k, t, hBsub, _, _, hBabs⟩ => ?_⟩
    obtain ⟨v₀, hv₀K, hv₀b⟩ := hBJ hb₀B
    have hpre : hRn.subtypeAlg.IsAbsorbing {v : projPrefix hnp.le R | v.val ⟨0, hn1⟩ ∈ B} :=
      ⟨k, t, fun _ f x hx => hBsub.op_mem f _ hx, isSubalg_univ _, Set.subset_univ _,
        fun x j _ hx => by
          rw [Set.mem_ofPred_eq, hRn.subtypeAlg_eval_val, pow, eval_pi]
          exact hBabs _ j (fun _ => trivial) hx⟩
    have hKeq := hK.2.2 (K ∩ {v | v.val ⟨0, hn1⟩ ∈ B})
      ⟨v₀, hv₀K, Set.mem_ofPred_eq.mpr (hv₀b.symm ▸ hb₀B)⟩
      Set.inter_subset_left (isAbsorbingIn_inter hK.2.1 hpre)
    exact Set.Subset.antisymm hBJ fun a ⟨v, hvK, hva⟩ => hva ▸ (hKeq.symm ▸ hvK).2
  exact ⟨J, hJ, hP2 (fun _ => J) (fun _ => hJ) ⟨u, fun i _ => hu_const i ▸ ⟨c, hcK, rfl⟩, huR⟩⟩

/-- Inductive invariants `(P1)` and `(P2)` in the proof of [Barto and Kozik][BartoKozik2012],
Section 4.1 Theorem 4.2 (pp. 21–24), for all `1 ≤ n ≤ p`. -/
theorem exists_minAbs_prefix_and_box {sig : AlgSig} {α : Type u} [Finite α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm) (hsimp : A.IsSimple) (hna : ¬ A.IsAbsFree)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card α < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R)
    (hcyc : IsCyclicRel R) (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, hp.pos⟩ = a)
    (hmin : ∀ C : Set α, A.IsSubalg C → C ≠ Set.univ → ∀ x ∈ R, ¬ ∀ i : Fin p, x i ∈ C)
    {n : ℕ} (hn1 : 1 ≤ n) (hnp : n ≤ p) :
    (∃ I : Set α, A.IsMinAbs I ∧ Set.univ.pi (fun _ : Fin n => I) ⊆ projPrefix hnp R) ∧
      A.HasMinAbsBox hnp R := by
  have hconst : ∀ a : α, (fun _ : Fin p => a) ∉ R := fun a ha =>
    hmin {a} (isSubalg_singleton A a)
      (fun hU => hna fun C ⟨c, hc⟩ hCneU _ => hCneU <| Set.eq_univ_of_forall fun y =>
        (Set.mem_singleton_iff.mp (hU.symm ▸ Set.mem_univ y) ▸
          Set.mem_singleton_iff.mp (hU.symm ▸ Set.mem_univ c) ▸ hc))
      _ ha fun _ => rfl
  induction n with
  | zero => exact (Nat.not_succ_le_zero 0 hn1).elim
  | succ m ih =>
    cases m with
    | zero =>
      have hproj1 : projPrefix hnp R = Set.univ := Set.eq_univ_of_forall fun u =>
        let ⟨x, hxR, hx0⟩ := hsub (u 0)
        ⟨x, hxR, fun i => (Fin.eq_zero i).symm ▸ hx0⟩
      have hB : ∃ B : Set α, B.Nonempty ∧ B ≠ Set.univ ∧ A.IsAbsorbing B := by
        by_contra h
        exact hna fun B hBne hBneU hBabs => h ⟨B, hBne, hBneU, hBabs⟩
      obtain ⟨B, hBne, _, hBabs⟩ := hB
      obtain ⟨I, hI, _⟩ := exists_minAbs_subset hBne hBabs
      exact ⟨⟨I, hI, hproj1.symm ▸ Set.subset_univ _⟩,
        fun _ _ _ => hproj1.symm ▸ Set.subset_univ _⟩
    | succ k =>
      have hm1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      obtain ⟨⟨I, hI, hIm⟩, hP2⟩ := ih hm1 (Nat.le_of_succ_le hnp)
      obtain ⟨_, _, hIsub, _, _, _⟩ := hI.2.1
      have hIneU : I ≠ Set.univ := fun hU => hna fun C hCne hCneU hCabs =>
        hCneU (hU ▸ hI.2.2 C hCne (hU.symm ▸ Set.subset_univ C) hCabs)
      have hIp : ∀ x ∈ R, ¬ ∀ i : Fin p, x i ∈ I := hmin I hIsub hIneU
      have hlink := isLinked_stepRel_of_ind ht hsimp hp hcard hm1 hnp hR hcyc hsub hconst hI hIp
        hIm hP2
      have hP2' := hasMinAbsBox_succ_of_isLinked_stepRel ht hnp hR hcyc hsub hP2 hlink
      exact ⟨exists_minAbs_prefix_succ_of_box ht hsimp hp hcard hm1 hnp hR hcyc hsub hconst hI hIp
        hIm hP2', hP2'⟩

/-- Simple non-absorption-free branch in the proof of [Barto and Kozik][BartoKozik2012],
Section 4.1 Theorem 4.2 (via Lemma 4.4, pp. 19–24): a finite simple Taylor algebra `A` with
`Nat.card α < p` (`p` prime) carrying a cyclic subdirect `R ⊆ Fin p → α` avoiding every proper
`C^p` cannot fail to be absorption-free. -/
theorem false_of_isCyclicRel_not_absFree {sig : AlgSig} {α : Type u} [Finite α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm) (hsimp : A.IsSimple) (hna : ¬ A.IsAbsFree)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card α < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R)
    (hcyc : IsCyclicRel R) (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, hp.pos⟩ = a)
    (hmin : ∀ C : Set α, A.IsSubalg C → C ≠ Set.univ → ∀ x ∈ R, ¬ ∀ i : Fin p, x i ∈ C) :
    False := by
  obtain ⟨⟨I, hI, hIp⟩, _⟩ :=
    exists_minAbs_prefix_and_box A ht hsimp hna hp hcard hR hcyc hsub hmin hp.one_le le_rfl
  obtain ⟨a, ha⟩ := hI.1
  obtain ⟨_, _, hIsub, _, _, _⟩ := hI.2.1
  have hIneU : I ≠ Set.univ := fun hU => hna fun C hCne hCneU hCabs =>
    hCneU (hU ▸ hI.2.2 C hCne (hU.symm ▸ Set.subset_univ C) hCabs)
  obtain ⟨x, hxR, hxa⟩ := hIp (a := fun _ => a) fun _ _ => ha
  exact hmin I hIsub hIneU x hxR fun i => (hxa i).symm ▸ ha

/-- Every nonempty cyclic subalgebra of `A.pow p` (for finite idempotent Taylor `A`, `p` prime,
`Nat.card α < p`) contains a constant tuple (proof of [Barto and Kozik][BartoKozik2012],
Section 4.1 Theorem 4.2, via Lemma 4.4, pp. 19–24). -/
theorem exists_const_of_isCyclicRel {sig : AlgSig} {α : Type u} [Finite α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm) {p : ℕ} (hp : p.Prime) (hcard : Nat.card α < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hne : R.Nonempty)
    (hcyc : IsCyclicRel R) :
    ∃ a : α, (fun _ : Fin p => a) ∈ R := by
  classical
  have hmain : ∀ (n : ℕ) {β : Type u} [Finite β] (B : IdemAlg sig β),
      B.HasTaylorTerm → Nat.card β = n → Nat.card β < p →
      ∀ {S : Set (Fin p → β)}, (B.pow p).IsSubalg S → S.Nonempty → IsCyclicRel S →
      ∃ b : β, (fun _ : Fin p => b) ∈ S := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro β _ B htB hn hcardB S hS hSne hScyc
      have hsub_reduce : ∀ (D : Set β) (hD : B.IsSubalg D), D ≠ Set.univ →
          (∃ x ∈ S, ∀ i : Fin p, x i ∈ D) → ∃ b : β, (fun _ : Fin p => b) ∈ S := by
        intro D hD hDneU ⟨x, hxS, hxD⟩
        have hDlt : Nat.card D < Nat.card β := by
          rw [Nat.card_coe_set_eq, ← Set.ncard_univ β]
          exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hDneU) (Set.toFinite _)
        let S' : Set (Fin p → D) := {y | (fun i => (y i).val) ∈ S}
        have hS' : (hD.subtypeAlg.pow p).IsSubalg S' := fun _ f y hy =>
          hS.op_mem f (fun r i => (y r i).val) hy
        obtain ⟨⟨b, _⟩, hb⟩ := ih (Nat.card D) (hn ▸ hDlt) hD.subtypeAlg (htB.subtype hD) rfl
          (lt_trans hDlt hcardB) hS' ⟨fun i => ⟨x i, hxD i⟩, hxS⟩ (fun y hy => hScyc _ hy)
        exact ⟨b, hb⟩
      by_cases hprop : ∃ D : Set β, B.IsSubalg D ∧ D ≠ Set.univ ∧ ∃ x ∈ S, ∀ i : Fin p, x i ∈ D
      · obtain ⟨D, hD, hDneU, hx⟩ := hprop
        exact hsub_reduce D hD hDneU hx
      have hmin : ∀ D : Set β, B.IsSubalg D → D ≠ Set.univ → ∀ x ∈ S, ¬ ∀ i : Fin p, x i ∈ D :=
        fun D hD hDneU x hxS hxD => hprop ⟨D, hD, hDneU, x, hxS, hxD⟩
      have hsub : ∀ b : β, ∃ x ∈ S, x ⟨0, hp.pos⟩ = b := by
        let C : Set β := {b | ∃ x ∈ S, x ⟨0, hp.pos⟩ = b}
        have hCsub : B.IsSubalg C := fun _ f _ hb =>
          let ⟨x, h⟩ := Classical.axiomOfChoice hb
          ⟨(B.pow p).op f x, hS.op_mem f x fun r => (h r).1,
            congrArg (B.op f) (funext fun r => (h r).2)⟩
        have hCU : C = Set.univ := by
          by_contra hCneU
          obtain ⟨x, hxS⟩ := hSne
          refine hmin C hCsub hCneU x hxS fun i =>
            ⟨_, hScyc.shift_mem i.val hxS, ?_⟩
          exact congrArg x (Fin.ext (by simp only [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]))
        intro b
        exact Set.eq_univ_iff_forall.mp hCU b
      by_cases hsimp : B.IsSimple
      · by_cases hAF : B.IsAbsFree
        · exact exists_const_of_cyclic_subalg_absFree B htB hAF hsimp hp hcardB hS hSne hScyc hsub
        · exact (false_of_isCyclicRel_not_absFree B htB hsimp hAF hp hcardB hS hScyc hsub
            hmin).elim
      · simp only [IsSimple, not_forall, not_or] at hsimp
        obtain ⟨θ, hθ, hθne_id, hθne_univ⟩ := hsimp
        let Q := Quotient hθ.setoid
        have hQlt : Nat.card Q < Nat.card β := by
          obtain ⟨⟨a, b⟩, habθ, hab⟩ : ∃ q ∈ θ, q ∉ SetRel.id :=
            by_contra fun h => hθne_id (Set.Subset.antisymm
              (fun q hq => by_contra fun hq' => h ⟨q, hq, hq'⟩)
              fun ⟨x, _⟩ hx => by subst hx; exact hθ.1.refl x)
          have hninj : ¬ Function.Injective (Quotient.mk hθ.setoid) := fun hinj =>
            hab (SetRel.mem_id.mpr (hinj (Quotient.sound habθ)))
          have : Fintype β := Fintype.ofFinite β
          have : Fintype Q := Fintype.ofFinite Q
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_surjective_not_injective
            (Quotient.mk hθ.setoid) Quotient.exists_rep hninj
        have hmk_op : ∀ {ar : ℕ} (f : sig.toLanguage.Functions ar) (z : Fin ar → β),
            Quotient.mk hθ.setoid (B.op f z) =
              hθ.quotAlg.op f (fun i => Quotient.mk hθ.setoid (z i)) :=
          fun f z => Quotient.sound <| hθ.2.op_mem f
            (fun i => (z i, @Quotient.out β hθ.setoid (Quotient.mk hθ.setoid (z i))))
            fun i => @Quotient.exact β hθ.setoid _ _
              (@Quotient.out_eq β hθ.setoid (Quotient.mk hθ.setoid (z i))).symm
        let Sq : Set (Fin p → Q) := {q | ∃ x ∈ S, ∀ i, Quotient.mk hθ.setoid (x i) = q i}
        have hSq : (hθ.quotAlg.pow p).IsSubalg Sq := fun _ f _ hq =>
          let ⟨x, h⟩ := Classical.axiomOfChoice hq
          ⟨(B.pow p).op f x, hS.op_mem f x fun r => (h r).1, fun i =>
            (hmk_op f (fun r => x r i)).trans
              (congrArg (hθ.quotAlg.op f) (funext fun r => (h r).2 i))⟩
        have hSqne : Sq.Nonempty :=
          let ⟨x, hxS⟩ := hSne; ⟨fun i => Quotient.mk hθ.setoid (x i), x, hxS, fun _ => rfl⟩
        have hSqcyc : IsCyclicRel Sq := fun _ ⟨x, hxS, hxq⟩ =>
          ⟨rotTuple x, hScyc x hxS, fun i => hxq (rot i)⟩
        obtain ⟨q, x, hxS, hxq⟩ := ih (Nat.card Q) (hn ▸ hQlt) hθ.quotAlg
          (hasTaylorTerm_quotient htB hθ) rfl (lt_trans hQlt hcardB) hSq hSqne hSqcyc
        let b₀ : β := x ⟨0, hp.pos⟩
        let D : Set β := {b | (b, b₀) ∈ θ}
        have hDsub : B.IsSubalg D := fun _ f y hy => by
          simpa only [D, Set.mem_ofPred_eq, prod_op, Function.comp_def, B.op_idem f b₀] using
            hθ.2.op_mem f (fun r => (y r, b₀)) hy
        have hDneU : D ≠ Set.univ := fun hDU => hθne_univ <| Set.eq_univ_of_forall fun ⟨a, b⟩ =>
          hθ.1.trans (Set.eq_univ_iff_forall.mp hDU a)
            (hθ.1.symm (Set.eq_univ_iff_forall.mp hDU b))
        exact (hmin D hDsub hDneU x hxS fun i =>
          @Quotient.exact β hθ.setoid _ _ ((hxq i).trans (hxq ⟨0, hp.pos⟩).symm)).elim
  exact hmain (Nat.card α) A ht rfl hcard hR hne hcyc

public section

/-- **Barto–Kozik Cyclic Term Theorem** ([Barto and Kozik][BartoKozik2012], Section 4 Theorem 4.1
and Section 4.1 Theorem 4.2, p. 19): every finite idempotent algebra admitting a Taylor term has a
cyclic term of every prime arity `p > Nat.card α`. -/
theorem exists_cyclicTerm_of_hasTaylorTerm {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card α < p) :
    A.HasCyclicTerm p := by
  exact exists_cyclicTerm_of_forall_isCyclicRel A hp.two_le fun _ hR hne hcyc =>
    exists_const_of_isCyclicRel A ht hp hcard hR hne hcyc

/-- **Taylor–WNU equivalence** (Maróti–McKenzie, via [Barto and Kozik][BartoKozik2012], Section 4.2
Corollary 4.17, p. 25; alongside [Barto, Krokhin, and Willard][BartoKrokhinWillard2017],
Section 4.4 Theorem 41, p. 18): a finite idempotent algebra admits a Taylor term if and only if it
admits a weak near-unanimity term. Siggers-term equivalence is not proved here. -/
theorem hasTaylorTerm_iff_hasWNUTerm {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) :
    A.HasTaylorTerm ↔ A.HasWNUTerm := by
  constructor
  · intro ht
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (Nat.card α + 1)
    obtain ⟨t, hc⟩ := exists_cyclicTerm_of_hasTaylorTerm A ht hp hge
    exact ⟨p, t, isWNUTerm_of_isCyclicTerm hc⟩
  · rintro ⟨_, _, hw⟩
    exact ⟨_, _, isTaylorTerm_of_isWNUTerm hw⟩

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Boundary witness: empty carrier satisfies `HasCyclicTerm 2` and `HasWNUTerm` via `.var 0`. -/
private example {sig : AlgSig} (A : IdemAlg sig Empty) :
    A.HasCyclicTerm 2 ∧ A.HasWNUTerm :=
  let t : sig.toLanguage.Term (Fin 2) := .var ⟨0, Nat.zero_lt_two⟩
  ⟨⟨t, le_rfl, fun x => (x ⟨0, Nat.zero_lt_two⟩).elim⟩,
    ⟨2, t, le_rfl, fun x => x.elim⟩⟩

/-- Boundary witness: subsingleton carrier `Unit` satisfies `HasCyclicTerm 2` and `HasWNUTerm`. -/
private example {sig : AlgSig} (A : IdemAlg sig Unit) :
    A.HasCyclicTerm 2 ∧ A.HasWNUTerm :=
  let t : sig.toLanguage.Term (Fin 2) := .var ⟨0, Nat.zero_lt_two⟩
  ⟨⟨t, le_rfl, fun _ => rfl⟩, ⟨2, t, le_rfl, fun _ _ _ _ => rfl⟩⟩

/-- Separation witness: the `Bool` semilattice `(Bool, &&)` admits `2`-ary cyclic and WNU terms,
whereas the `Bool` projection algebra over the empty signature admits neither. -/
private example :
    let binSig : AlgSig.{0} :=
      ⟨⟨fun n => match n with | 2 => Unit | _ => PEmpty, fun _ => Empty⟩,
        fun _ => ⟨fun r => r.elim⟩, ⟨fun f => f.elim⟩⟩
    let semilat : IdemAlg binSig Bool :=
      ⟨fun {n} f x => match n, f with
          | 2, () => x ⟨0, Nat.zero_lt_two⟩ && x ⟨1, Nat.one_lt_two⟩,
        fun {n} f a => match n, f with | 2, () => Bool.and_self a⟩
    let emptySig : AlgSig.{0} :=
      ⟨⟨fun _ => PEmpty, fun _ => Empty⟩, fun _ => ⟨fun r => r.elim⟩, ⟨fun f => f.elim⟩⟩
    let proj : IdemAlg emptySig Bool :=
      ⟨fun f => f.elim, fun f => f.elim⟩
    semilat.HasCyclicTerm 2 ∧ semilat.HasWNUTerm ∧ ¬ proj.HasWNUTerm := by
  intro binSig semilat emptySig proj
  let f₂ : binSig.toLanguage.Functions 2 := ()
  have hcyc : semilat.IsCyclicTerm f₂.term :=
    ⟨le_rfl, fun x => Bool.and_comm (x ⟨1, Nat.one_lt_two⟩) (x ⟨0, Nat.zero_lt_two⟩)⟩
  have hwnu : semilat.IsWNUTerm f₂.term := by
    refine ⟨le_rfl, fun x y i j => ?_⟩
    fin_cases i <;> fin_cases j <;> cases x <;> cases y <;> rfl
  refine ⟨⟨f₂.term, hcyc⟩, ⟨2, f₂.term, hwnu⟩, fun ⟨k, t, hk, hw⟩ => ?_⟩
  cases t with
  | func f _ => exact f.elim
  | var i =>
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    obtain ⟨j, hji⟩ := exists_ne i
    have heq := hw false true i j
    simp only [eval, Term.realize_var, Function.update_self, Function.update_of_ne hji.symm] at heq
    exact Bool.noConfusion heq

/-- Arity-separation witness: the `ZMod 2` affine Maltsev algebra `(ZMod 2, x + y + z)` has a
`3`-ary cyclic term but no `2`-ary cyclic term (showing `p > Nat.card α` is sharp). -/
private example :
    let terSig : AlgSig.{0} :=
      ⟨⟨fun n => match n with | 3 => Unit | _ => PEmpty, fun _ => Empty⟩,
        fun _ => ⟨fun r => r.elim⟩, ⟨fun f => f.elim⟩⟩
    let aff : IdemAlg terSig (ZMod 2) :=
      ⟨fun {n} f x => match n, f with
          | 3, () => x ⟨0, by decide⟩ + x ⟨1, by decide⟩ + x ⟨2, by decide⟩,
        fun {n} f a => match n, f with
          | 3, () => by fin_cases a <;> rfl⟩
    aff.HasCyclicTerm 3 ∧ ¬ aff.HasCyclicTerm 2 := by
  intro terSig aff
  let f₃ : terSig.toLanguage.Functions 3 := ()
  refine ⟨⟨f₃.term, by decide, fun x => ?_⟩, fun ⟨t, _, ht⟩ => ?_⟩
  · change x ⟨1, by decide⟩ + x ⟨2, by decide⟩ + x ⟨0, by decide⟩ =
      x ⟨0, by decide⟩ + x ⟨1, by decide⟩ + x ⟨2, by decide⟩
    exact (by decide : ∀ a b c : ZMod 2, b + c + a = a + b + c) _ _ _
  · have hproj : ∀ s : terSig.toLanguage.Term (Fin 2),
        ∃ j : Fin 2, ∀ x : Fin 2 → ZMod 2, aff.eval s x = x j := by
      intro s
      induction s with
      | var i => exact ⟨i, fun _ => rfl⟩
      | @func n f args ih =>
        match n, f with
        | 3, () =>
          obtain ⟨j₀, h0⟩ := ih ⟨0, by decide⟩
          obtain ⟨j₁, h1⟩ := ih ⟨1, by decide⟩
          obtain ⟨j₂, h2⟩ := ih ⟨2, by decide⟩
          refine ⟨if j₀ = j₁ then j₂ else if j₀ = j₂ then j₁ else j₀, fun x => ?_⟩
          change aff.eval _ x + aff.eval _ x + aff.eval _ x = _
          rw [h0, h1, h2]
          have h3 : ∀ (i₀ i₁ i₂ : Fin 2) (a b : ZMod 2),
              ![a, b] i₀ + ![a, b] i₁ + ![a, b] i₂ =
                ![a, b] (if i₀ = i₁ then i₂ else if i₀ = i₂ then i₁ else i₀) := by decide
          have hx : x = ![x 0, x 1] := funext (Fin.cases rfl (Fin.cases rfl (·.elim0)))
          conv_lhs => rw [hx]
          conv_rhs => rw [hx]
          exact h3 j₀ j₁ j₂ (x 0) (x 1)
    obtain ⟨j, hj⟩ := hproj t
    have hbad := ht ![0, 1]
    rw [hj, hj] at hbad
    fin_cases j
    · exact Fin.zero_ne_one hbad.symm
    · exact Fin.zero_ne_one hbad

end IdemAlg

end Cslib.Logic.Polymorphism
