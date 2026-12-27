/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness

import CslibFrontier.Computability.Complexity.Problems.CSP.SelfDualThreeSAT
import CslibFrontier.Logics.Polymorphism.BooleanClone
import CslibFrontier.Logics.Polymorphism.Cyclic
import CslibFrontier.Logics.Polymorphism.Cyclic.Smooth
import Mathlib.Tactic.FinCases

/-!
# Algebraic NP-Hardness for Finite-Domain CSPs without Taylor or WNU Polymorphisms

This module establishes the native polynomial-time many-one consequence
(`Cslib.Complexity.NPComplete` / `Cslib.Complexity.PolyTimeHard`) of the Bulatov–Zhuk NP-hardness
arm for finite-domain exact-arity CSPs (`Cslib.Complexity.ExactCSPSAT`), retaining the full
log-space reduction endpoint of [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4
Corollary 42 (p. 18; log-space reduction convention in Section 3, p. 7) as open:

* If no core endomorphic image of `(arity, sem)` has a Taylor term on its constant-expansion
  polymorphism algebra `constPolyIdemAlg`, then `ExactCSPSAT D arity sem` is `NPComplete`
  (native polynomial-time many-one consequence of
  [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Corollary 42, p. 18,
  log-space reduction convention in Section 3, p. 7; full log-space endpoint remains open;
  cf. [Bodirsky][Bodirsky2026], Section 49.5).
* If `(arity, sem)` admits no idempotent weak near-unanimity polymorphism on any core endomorphic
  image (`¬ HasWNUOnCore arity sem`), then `ExactCSPSAT D arity sem` is `NPComplete`
  (native polynomial-time many-one consequence of
  [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Theorem 41 & Corollary 42,
  p. 18, log-space reduction convention in Section 3, p. 7, and
  [Barto and Kozik][BartoKozik2012], Section 4 Theorem 4.1 & Section 4.2 Corollary 4.17, p. 25;
  full log-space endpoint remains open).

## Scope distinction

This module proves the native polynomial-time many-one NP-hardness consequence only
(`¬ HasWNUOnCore → NPComplete`, using `PolyTimeHard` rather than log-space reductions). The full
log-space reduction endpoint of [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4
Corollary 42 (Section 3, p. 7; Section 4.4, p. 18) remains open. It also does not prove
Siggers-term equivalence, Zhuk's special WNU / four-type structure theorem, cycle-consistency, or
the tractable `P` arm (`HasWNUOnCore → ∈ P`). Note `HasWNUOnCore` holds automatically for empty `D`,
subsingleton `D`, empty `Rel`, and all-empty relation templates.

## Main definitions

* `Cslib.Complexity.FinCSP.HasWNUOnCore`: existence of a core endomorphic image of `(arity, sem)`
  admitting an idempotent weak near-unanimity polymorphism of arity `k ≥ 2`.

## Main results

* `Cslib.Complexity.FinCSP.npComplete_of_not_hasTaylorOnCore`: native polynomial-time
  `NPComplete` / `PolyTimeHard` consequence when no core endomorphic image admits a Taylor term on
  its constant-expansion polymorphism algebra (background:
  [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Corollary 42, p. 18; full
  log-space reduction endpoint from Section 3, p. 7 remains open).
* `Cslib.Complexity.FinCSP.npComplete_of_not_hasWNUOnCore`: native polynomial-time
  `NPComplete` / `PolyTimeHard` consequence when `¬ HasWNUOnCore arity sem` (background:
  [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Theorem 41 & Corollary 42,
  p. 18; full log-space reduction endpoint from Section 3, p. 7 remains open).

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Cslib.Logic.Polymorphism

public section

/-- A finite-domain constraint template `(arity, sem)` admits a WNU polymorphism on a core if
there exists a unary polymorphism `r : D → D` whose image is a core and carries an idempotent
weak near-unanimity polymorphism `w` of arity `k ≥ 2`
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4. -/
@[expose] def HasWNUOnCore {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) : Prop :=
  ∃ r : D → D,
    CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)) ∧
    IsCore arity (restrictSem sem (Set.range r)) ∧
    ∃ (k : ℕ) (w : (Fin k → Set.range r) → Set.range r),
      2 ≤ k ∧
      CSP.HasPolymorphism arity (restrictSem sem (Set.range r)) w ∧
      (∀ x : Set.range r, w (fun _ ↦ x) = x) ∧
      (∀ (x y : Set.range r) (i j : Fin k),
        w (Function.update (fun _ ↦ x) i y) = w (Function.update (fun _ ↦ x) j y))

end

/-! ### Internal bridge from `constPolyIdemAlg` terms to polymorphisms -/

/-- Evaluating any formal `k`-ary term of `constPolyIdemAlg arity sem` yields a `k`-ary
polymorphism of `(arity, sem)`. -/
theorem hasPolymorphism_constPolyIdemAlg_eval {D Rel : Type*} [DecidableEq D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) {k : ℕ}
    (t : (constPolySig arity sem).toLanguage.Term (Fin k)) :
    CSP.HasPolymorphism arity sem (fun x => (constPolyIdemAlg arity sem).eval t x) := by
  induction t with
  | var i => exact fun _ => isPolymorphism_projection i _
  | func f ts ih =>
    exact fun rel => (f.property.2 (Sum.inl rel)).comp (fun j => ih j rel)

public section

/-- **Native polynomial-time no-Taylor NP-completeness for finite-domain CSPs**: if no core
endomorphic image of `(arity, sem)` has a Taylor term on `constPolyIdemAlg`, then
`ExactCSPSAT D arity sem` is native `NPComplete` (`PolyTimeHard`, polynomial-time many-one
reductions). This proves the native polynomial-time many-one consequence of
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Corollary 42 (p. 18; log-space
reduction convention in Section 3, p. 7; cf. [Bodirsky][Bodirsky2026], Section 49.5); the full
log-space reduction endpoint of Corollary 42 remains open. -/
theorem npComplete_of_not_hasTaylorOnCore {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hno : ∀ r : D → D,
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)) →
      IsCore arity (restrictSem sem (Set.range r)) →
      ¬ (@constPolyIdemAlg (Set.range r) Rel (Classical.decEq _) arity
          (restrictSem sem (Set.range r))).HasTaylorTerm) :
    NPComplete (encCSP encRel encNat) (ExactCSPSAT D arity sem) := by
  obtain ⟨r, hr, _, hcore, _⟩ := exists_core_retraction arity sem
  exact npComplete_of_proj_quotient_on_core encRel arity sem
    ⟨r, hr, hcore,
      (IdemAlg.not_hasTaylorTerm_iff_exists_projQuotient _).mp (hno r hr hcore)⟩

/-- **Native polynomial-time no-WNU NP-completeness for finite-domain CSPs**: if `(arity, sem)`
admits no idempotent WNU polymorphism on any core endomorphic image, then `ExactCSPSAT D arity sem`
is native `NPComplete` (`PolyTimeHard`, polynomial-time many-one reductions). This proves the
native polynomial-time many-one consequence of
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Theorem 41 & Corollary 42
(p. 18; log-space reduction convention in Section 3, p. 7; with [Barto and Kozik][BartoKozik2012],
Section 4 Theorem 4.1 & Section 4.2 Corollary 4.17, p. 25); the full log-space reduction endpoint
of Corollary 42 remains open. -/
theorem npComplete_of_not_hasWNUOnCore {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hno : ¬ HasWNUOnCore arity sem) :
    NPComplete (encCSP encRel encNat) (ExactCSPSAT D arity sem) := by
  refine npComplete_of_not_hasTaylorOnCore encRel arity sem fun r hr hcore ht => hno ?_
  let : DecidableEq (Set.range r) := Classical.decEq _
  let A := constPolyIdemAlg arity (restrictSem sem (Set.range r))
  obtain ⟨k, t, hk, hwnu⟩ := (IdemAlg.hasTaylorTerm_iff_hasWNUTerm A).mp ht
  exact ⟨r, hr, hcore, k, fun x => A.eval t x, hk,
    hasPolymorphism_constPolyIdemAlg_eval arity (restrictSem sem (Set.range r)) t,
    fun x => A.eval_const t x, hwnu⟩

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Boundary witness: `HasWNUOnCore` holds on the empty domain. -/
private example {Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List Empty → Bool) :
    HasWNUOnCore arity sem := by
  refine ⟨id, fun _ => isPolymorphism_projection (0 : Fin 1) _, ?_,
    2, fun x => x ⟨0, Nat.zero_lt_two⟩, le_rfl,
    fun _ => isPolymorphism_projection (0 : Fin 2) _, fun _ => rfl,
    fun x => x.val.elim⟩
  intro e _
  exact ⟨fun x => x.val.elim, fun y => y.val.elim⟩

/-- Boundary witness: `HasWNUOnCore` holds on the singleton domain `Unit`. -/
private example {Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List Unit → Bool) :
    HasWNUOnCore arity sem := by
  refine ⟨id, fun _ => isPolymorphism_projection (0 : Fin 1) _, ?_,
    2, fun x => x ⟨0, Nat.zero_lt_two⟩, le_rfl,
    fun _ => isPolymorphism_projection (0 : Fin 2) _, fun _ => rfl,
    fun _ _ _ _ => Subtype.ext rfl⟩
  intro e _
  exact ⟨fun _ _ _ => Subtype.ext rfl, fun y => ⟨y, Subtype.ext rfl⟩⟩

/-- Boundary witness: `HasWNUOnCore` holds for the empty relation alphabet on any domain `D`. -/
private example {D : Type*} (arity : Empty → ℕ) (sem : Empty → List D → Bool) :
    HasWNUOnCore arity sem := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    have hsub : Subsingleton (Set.range fun _ : D => d₀) :=
      ⟨fun ⟨_, _, ha⟩ ⟨_, _, hb⟩ => Subtype.ext (ha.symm.trans hb)⟩
    refine ⟨fun _ => d₀, fun s => Empty.elim s,
      fun e _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩,
      2, fun x => x ⟨0, Nat.zero_lt_two⟩, le_rfl, fun s => Empty.elim s, fun _ => rfl,
      fun _ _ _ _ => Subsingleton.elim _ _⟩
  · refine ⟨id, fun s => Empty.elim s,
      fun _ _ => ⟨fun x => (hD ⟨x.val⟩).elim, fun y => (hD ⟨y.val⟩).elim⟩,
      2, fun x => x ⟨0, Nat.zero_lt_two⟩, le_rfl, fun s => Empty.elim s, fun _ => rfl,
      fun x => (hD ⟨x.val⟩).elim⟩

/-- Non-vacuity witness: `K₃` 3-coloring is `NPComplete` via `npComplete_of_not_hasWNUOnCore`
(ruling out any idempotent WNU polymorphism on `K₃` via `exists_loop_of_smooth_algLen_one`). -/
private example :
    let encU : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
    let k3Arity : Unit → ℕ := fun _ => 2
    let k3Sem : Unit → List (Fin 3) → Bool := fun _ l =>
      match l with | [a, b] => decide (a ≠ b) | _ => false
    NPComplete (encCSP encU encNat) (ExactCSPSAT (Fin 3) k3Arity k3Sem) := by
  intro encU k3Arity k3Sem
  refine npComplete_of_not_hasWNUOnCore encU k3Arity k3Sem ?_
  rintro ⟨r, hr, _, k, w, hk, hw, hidem, hwnu⟩
  have hrInj : Function.Injective r := by
    intro a b hab
    by_contra hne
    have hres := CSP.mem_relation_iff.mp <| hr () (fun _ i => if i = 0 then a else b) (fun _ => by
      rw [CSP.mem_relation_iff]; simp [k3Arity, k3Sem, List.ofFn_succ, hne])
    simp [k3Arity, k3Sem, List.ofFn_succ, hab] at hres
  have hrSurj : Function.Surjective r := Finite.surjective_of_injective hrInj
  let w' : (Fin k → Fin 3) → Fin 3 := fun x => (w (fun i => ⟨x i, hrSurj (x i)⟩)).val
  have hwPres : ∀ x y : Fin k → Fin 3, (∀ i, x i ≠ y i) → w' x ≠ w' y := by
    intro x y hxy
    have hres := CSP.mem_relation_iff.mp <| hw ()
      (fun j i => ⟨if i = 0 then x j else y j, hrSurj _⟩) fun j => by
        rw [CSP.mem_relation_iff]
        simp [k3Arity, k3Sem, restrictSem, List.ofFn_succ, hxy j]
    simpa [k3Arity, k3Sem, restrictSem, List.ofFn_succ, w'] using hres
  let wSig : AlgSig.{0} :=
    ⟨⟨fun n => PLift (n = k), fun _ => Empty⟩,
      fun _ => ⟨fun s => s.elim⟩,
      ⟨fun f => by have := f.down; omega⟩⟩
  let A : IdemAlg wSig (Fin 3) :=
    ⟨fun {n} f x => match n, f with | _, ⟨rfl⟩ => w' x,
      fun {n} f a => match n, f with | _, ⟨rfl⟩ => congrArg Subtype.val (hidem ⟨a, hrSurj a⟩)⟩
  let fk : wSig.toLanguage.Functions k := ⟨rfl⟩
  have hfk : A.IsWNUTerm fk.term := by
    refine ⟨hk, fun x y i j => ?_⟩
    have hsub : ∀ m : Fin k, (fun l => ⟨Function.update (fun _ => x) m y l, hrSurj _⟩) =
        Function.update (fun _ => (⟨x, hrSurj x⟩ : Set.range r)) m ⟨y, hrSurj y⟩ := fun m => by
      funext l; by_cases h : l = m <;> simp [h]
    change w' _ = w' _
    simp only [FirstOrder.Language.Term.realize_var, w', hsub]
    exact congrArg Subtype.val (hwnu ⟨x, hrSurj x⟩ ⟨y, hrSurj y⟩ i j)
  have ht : A.HasTaylorTerm := ⟨k, fk.term, IdemAlg.isTaylorTerm_of_isWNUTerm hfk⟩
  let E : SetRel (Fin 3) (Fin 3) := {p | p.1 ≠ p.2}
  have hE : (A.prod A).IsSubalg E := by
    intro n f x hx
    match n, f with
    | _, ⟨rfl⟩ => exact hwPres _ _ hx
  have hsm : IsSubdirect E :=
    ⟨fun a => ⟨a + 1, by fin_cases a <;> decide⟩,
     fun b => ⟨b + 2, by fin_cases b <;> decide⟩⟩
  have hwalk : AlgWalk E (0 : Fin 3) 0 1 := by
    have w3 : AlgWalk E (0 : Fin 3) 0 (((0 + 1) + 1) + 1) :=
      ((AlgWalk.refl 0).fwd (by decide : ((0 : Fin 3), 1) ∈ E)).fwd
        (by decide : ((1 : Fin 3), 2) ∈ E) |>.fwd (by decide : ((2 : Fin 3), 0) ∈ E)
    have w1 := (w3.bwd (by decide : ((1 : Fin 3), 0) ∈ E)).bwd (by decide : ((0 : Fin 3), 1) ∈ E)
    simpa only [zero_add, Int.reduceAdd, Int.reduceSub] using w1
  obtain ⟨c, hc⟩ := A.exists_loop_of_smooth_algLen_one ht hE hsm hwalk
  exact hc rfl

/-- Non-vacuity witness: `SelfDualThreeSAT` is `NPComplete` via `npComplete_of_not_hasWNUOnCore`.
-/
private example : NPComplete SelfDualThreeSAT.enc
    (ExactCSPSAT Bool SelfDualThreeSAT.arity SelfDualThreeSAT.sem) := by
  refine npComplete_of_not_hasWNUOnCore SelfDualThreeSAT.encSign
    SelfDualThreeSAT.arity SelfDualThreeSAT.sem ?_
  rintro ⟨r, hr, _, k, w, hk, hw, hidem, hwnu⟩
  have hns : ¬ CSP.HasSchaeferPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem := by
    have hfail {n : ℕ} {f : (Fin n → Bool) → Bool} (s : SelfDualThreeSAT.SignPattern)
        (h : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem f)
        (a : Fin n → Fin 4 → Bool)
        (ha : ∀ j, SelfDualThreeSAT.sem s (List.ofFn (a j)) = true := by decide)
        (hf : SelfDualThreeSAT.sem s (List.ofFn fun i => f (fun j => a j i)) = false := by decide) :
        False :=
      Bool.false_ne_true <|
        hf ▸ CSP.mem_relation_iff.mp (h s a fun j => CSP.mem_relation_iff.mpr (ha j))
    let pT : SelfDualThreeSAT.SignPattern := ⟨true, true, true⟩
    let pF : SelfDualThreeSAT.SignPattern := ⟨false, false, false⟩
    rintro (h | h | h | h | h | h)
    · exact hfail pT h (fun _ => ![false, true, false, false])
    · exact hfail pT h (fun _ => ![false, true, false, false])
    · exact hfail pT h ![![false, true, false, false], ![false, false, true, false]]
    · exact hfail pF h ![![false, false, true, true], ![false, true, false, true]]
    · exact hfail pT h
        ![![false, true, false, false], ![false, false, true, false], ![false, false, false, true]]
    · exact hfail pT h
        ![![false, true, true, false], ![false, true, false, true], ![false, false, true, true]]
  have hrSurj : Function.Surjective r := by
    intro b
    cases hrp : r false <;> cases hrq : r true
    · exact (hns (Or.inl <| (funext fun x => by cases x 0 <;> simp [hrp, hrq] :
        (fun _ : Fin 1 → Bool => false) = fun x => r (x 0)) ▸ hr)).elim
    · cases b with | false => exact ⟨false, hrp⟩ | true => exact ⟨true, hrq⟩
    · cases b with | false => exact ⟨true, hrq⟩ | true => exact ⟨false, hrp⟩
    · exact (hns (Or.inr <| Or.inl <| (funext fun x => by cases x 0 <;> simp [hrp, hrq] :
        (fun _ : Fin 1 → Bool => true) = fun x => r (x 0)) ▸ hr)).elim
  let wB : (Fin k → Bool) → Bool := fun x => (w (fun i => ⟨x i, hrSurj (x i)⟩)).val
  have hwB : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem wB := fun s a ha => by
    have hres := hw s (fun j i => ⟨a j i, hrSurj (a j i)⟩) fun j => by
      rw [CSP.mem_relation_iff]
      simpa only [restrictSem, List.map_ofFn, Function.comp_def] using
        CSP.mem_relation_iff.mp (ha j)
    rw [CSP.mem_relation_iff] at hres ⊢
    simpa only [restrictSem, List.map_ofFn, Function.comp_def, wB] using hres
  obtain ⟨i, hproj | hneg⟩ :=
    CSP.projection_or_negation_of_not_hasSchaeferPolymorphism _ _ hns
      (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) hwB
  · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    obtain ⟨j, hji⟩ := exists_ne i
    have hsub (m : Fin k) :
        (fun l => ⟨Function.update (fun _ => false) m true l, hrSurj _⟩) =
        Function.update (fun _ => (⟨false, hrSurj false⟩ : Set.range r)) m
          ⟨true, hrSurj true⟩ := funext fun l => by by_cases h : l = m <;> simp [h]
    have heq : wB (Function.update (fun _ => false) i true) =
        wB (Function.update (fun _ => false) j true) := by
      simp only [wB, hsub]
      exact congrArg Subtype.val (hwnu ⟨false, hrSurj false⟩ ⟨true, hrSurj true⟩ i j)
    rw [congrFun hproj, congrFun hproj, Function.update_self, Function.update_of_ne hji.symm] at heq
    exact Bool.noConfusion heq
  · exact Bool.noConfusion <|
      (congrFun hneg (fun _ => false)).symm.trans
        (congrArg Subtype.val (hidem ⟨false, hrSurj false⟩))

end Cslib.Complexity.FinCSP
