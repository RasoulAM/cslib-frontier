/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.PCLinear
public import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.ZMod.PrimeProduct
import CslibFrontier.Logics.Polymorphism.CriticalDichotomy
import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.PCLinear.HomCollapse
import CslibFrontier.Logics.Polymorphism.Rectangularity.PrimeProduct
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Coordinate Rectangularity, Hereditary Absorption-Freeness, and Minimal Prime-Linear Quotients

This module establishes rectangularity criteria and minimal prime-linear congruence structure for
idempotent algebras over a positive-arity signature `AlgSig` and over the single-arity weak
near-unanimity signature `wnuSig m`:

1. **Linked-component rectangularity criterion** (`isRectangularAt_iff_linkedComp_full`,
   `not_isRectangularAt_exists_linkedComp_abs_or_center`): an indexed relation `R ⊆ ∀ i, α i` is
   rectangular at coordinate `i` if and only if each left-linkedness class of the binary relation
   `R_i` has full right neighborhood; for a subalgebra `R` of a finite product of finite Taylor
   algebras (without assuming `IsSubdirectPi R`), failure of rectangularity at `i` extracts an
   incident element `a₀` whose linked component `C` and `R_i`-image `D` are subalgebras with
   `¬ C.IsBinAbsFree ∨ ¬ C.IsCentralFree ∨ ¬ D.IsCentralFree`.
2. **Hereditary absorption-freeness** (`IsHereditarilyAbsFree`, `isHereditarilyAbsFree_closure`,
   `isRectangularAt_of_hereditarilyAbsFree`): closed under subalgebras, congruence quotients, and
   finite indexed direct products; consequently every subalgebra of a finite product of finite
   hereditarily absorption-free Taylor algebras is rectangular at every coordinate, and when
   subdirect has congruence coordinate relations `conAt R i`.
3. **Simple binary-absorption-free and central-free special-WNU families**
   (`isRectangularAt_of_simple_binAbs_centralFree`): every subdirect subalgebra is rectangular at
   every coordinate, and when critical has `conAt R i = SetRel.id` and is either a binary
   `IsGoodPC` isomorphism graph on two coordinates covering `ι` or a single-prime affine hyperplane
   with all coefficients nonzero.
4. **Prime-field products and minimal prime-linear congruences** (`zmodSumWNUAlg`,
   `primeProduct_subalg_equiv_and_hyperplane`, `minLinearCong`, `minLinearCong_spec`,
   `isCriticalRel_minLinearQuot_hyperplane`): delegates additive-subgroup basis parametrization to
   `CslibFrontier.Foundations.Data.ZMod.PrimeProduct` and the meet-irreducible hyperplane
   characterization (generalized to arbitrary `[Fintype κ]`) to
   `CslibFrontier.Logics.Polymorphism.Rectangularity.PrimeProduct`, then proves that the minimal
   prime-linear congruence `minLinearCong A` on a finite nonempty `IdemAlg (wnuSig m) α` yields a
   quotient isomorphic to a finite product of prime-field coordinatewise-sum algebras (and is proper
   with strictly smaller equivalence classes when `A` is nontrivial, special-WNU,
   binary-absorption-free, central-free, and admits no proper polynomially complete quotient), and
   that every critical relation on a finite product of such minimal prime-linear quotients (for
   arbitrary, not necessarily finite, carriers `α : ι → Type v`) is cut out by a single-prime
   affine equation `∑ i, f i (t i) = b` with surjective `wnuOp m`-homomorphisms `f i`.

## Boundary behavior

* **Empty index (`IsEmpty ι`):** the unique critical relation is `R = ∅`, satisfying the hyperplane
  conclusions with `p = 2`, `f = isEmptyElim`, and `b = 1` (since `0 ≠ 1` in `ZMod 2`), including at
  `m = 1`.
* **Arity `m = 1`:** `IsPrimeLinearWNU` is uninhabited, so `minLinearCong A = Set.univ` and the
  quotient equivalence holds with `k = 0`.
* **Zero prime factors (`k = 0`):** `primeProduct_subalg_equiv_and_hyperplane` guards both
  conjuncts by `S.Nonempty`; at `S = ∅`, `∅` is meet-irreducible with no hyperplane and no
  parametrization from a nonempty prime product, while at `S = Set.univ` both conjuncts hold with
  `k' = 0` and neither side of meet-irreducibility holds.

## Provenance

This is an independent formulation motivated by rectangularity, hereditary absorption-freeness, and
minimal linear quotients in D. Zhuk's finite-domain CSP dichotomy proof. Only
[Barto and Kozik][BartoKozik2012] and [Barto, Krokhin, and Willard][BartoKrokhinWillard2017] are
cited as background algebraic CSP context; no uninspected Zhuk theorem or page locator is claimed.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsHereditarilyAbsFree`: absence of proper nonempty absorbing
  subalgebras in every subalgebra of `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.minLinearCong`: intersection of all congruences of `A` with
  prime linear WNU quotient.
* `Cslib.Logic.Polymorphism.IdemAlg.zmodSumWNUAlg`: coordinatewise-sum `wnuSig m` idempotent
  algebra on `ZMod q` when `q ∣ m - 1`, reusing `addCommGroupWNUAlg`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isRectangularAt_iff_linkedComp_full`: characterization of
  single-coordinate rectangularity by linked-component saturation.
* `Cslib.Logic.Polymorphism.IdemAlg.not_isRectangularAt_exists_linkedComp_abs_or_center`: failure
  of rectangularity yields a linked-component subalgebra with binary absorption or a center.
* `Cslib.Logic.Polymorphism.IdemAlg.isHereditarilyAbsFree_closure`: subalgebra and congruence
  quotient closure of `IsHereditarilyAbsFree`.
* `Cslib.Logic.Polymorphism.IdemAlg.isRectangularAt_of_hereditarilyAbsFree`: finite-product closure
  of `IsHereditarilyAbsFree` and universal rectangularity (plus `conAt` congruences when subdirect).
* `Cslib.Logic.Polymorphism.IdemAlg.isRectangularAt_of_simple_binAbs_centralFree`: rectangularity
  and critical-relation classification for simple binary-absorption-free, central-free, special-WNU
  families.
* `Cslib.Logic.Polymorphism.IdemAlg.primeProduct_subalg_equiv_and_hyperplane`: injective affine
  parametrization and meet-irreducible hyperplane characterization of nonempty subalgebras of
  finite prime-field products.
* `Cslib.Logic.Polymorphism.IdemAlg.isCong_minLinearCong`: congruence status of `minLinearCong A`
  for arbitrary carriers.
* `Cslib.Logic.Polymorphism.IdemAlg.minLinearCong_spec`: prime-field product structure and
  properness of `minLinearCong A`.
* `Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_minLinearQuot_hyperplane`: single-prime surjective
  affine-hyperplane characterization of critical relations on minimal prime-linear quotients.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.ForMathlib.AddSubgroup Cslib.ForMathlib.ZMod

universe u v w

public section

/-- An idempotent algebra `A` is hereditarily absorption-free if every subalgebra of `A` has no
proper nonempty absorbing subalgebra. -/
@[expose] def IsHereditarilyAbsFree {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) : Prop :=
  ∀ S : Set α, (hS : A.IsSubalg S) → hS.subtypeAlg.IsAbsFree

/-- Minimal prime-linear congruence on `A`: intersection of all congruences `θ` whose quotient
`hθ.quotAlg` is a prime linear WNU algebra. -/
@[expose] def minLinearCong {m : ℕ} [NeZero m] {α : Type u} (A : IdemAlg (wnuSig m) α) :
    SetRel α α :=
  ⋂ (θ : SetRel α α) (_ : ∃ hθ : A.IsCong θ, hθ.quotAlg.IsPrimeLinearWNU), θ

/-- `minLinearCong A` is a congruence of `A` (including when no prime-linear congruence exists, in
which case it equals `Set.univ`). -/
theorem isCong_minLinearCong {m : ℕ} [NeZero m] {α : Type u} (A : IdemAlg (wnuSig m) α) :
    A.IsCong (minLinearCong A) :=
  ⟨⟨fun a => Set.mem_iInter₂.mpr fun _ ⟨hθ, _⟩ => hθ.1.refl a,
    fun hab => Set.mem_iInter₂.mpr fun θ ⟨hθ, hm⟩ =>
      hθ.1.symm (Set.mem_iInter₂.mp hab θ ⟨hθ, hm⟩),
    fun hab hbc => Set.mem_iInter₂.mpr fun θ ⟨hθ, hm⟩ =>
      hθ.1.trans (Set.mem_iInter₂.mp hab θ ⟨hθ, hm⟩) (Set.mem_iInter₂.mp hbc θ ⟨hθ, hm⟩)⟩,
    isSubalg_iInter fun _ => isSubalg_iInter fun ⟨hθ, _⟩ => hθ.2⟩

/-- Coordinatewise-sum `wnuSig m` idempotent algebra on `ZMod q` when `q ∣ m - 1`. -/
@[expose] def zmodSumWNUAlg (m q : ℕ) [NeZero m] (hdvd : q ∣ m - 1) :
    IdemAlg (wnuSig m) (ZMod q) :=
  addCommGroupWNUAlg m (ZMod q) fun a => by
    have hge : 1 ≤ m := NeZero.one_le
    have h1 : (m : ZMod q) = 1 := by
      have h0 : ((m - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (m - 1) q).mpr hdvd
      rw [Nat.cast_sub hge, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    rw [nsmul_eq_mul, h1, one_mul]

end

/-! ### Internal linked-component and Taylor-product helpers -/

/-- Every finite indexed direct product of idempotent algebras admitting Taylor terms admits a
Taylor term (transporting `HasTaylorTerm.pi` along `Finite.equivFin`). -/
theorem hasTaylorTerm_pi_of_finite {sig : AlgSig} {ι : Type u} [Finite ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm) :
    (IdemAlg.pi A).HasTaylorTerm := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨k, t, hT⟩ := HasTaylorTerm.pi (fun j => ht (e.symm j))
  refine ⟨k, t, fun c => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT c
  refine ⟨u, v, huv, fun x y => funext fun i => ?_⟩
  obtain ⟨s, rfl⟩ := e.symm.surjective i
  have h := congrFun (heq (fun j => x (e.symm j)) (fun j => y (e.symm j))) s
  simpa only [IdemAlg.eval_pi, apply_ite (fun f : ∀ j, α j => f (e.symm s)),
    apply_ite (fun f : ∀ j, α (e.symm j) => f s)] using h

/-- For any rectangular binary relation `Q`, membership propagates across `linkedRel Q`. -/
theorem relPow_mem_of_rect_and_rel {γ δ : Type*} {Q : SetRel γ δ}
    (hrect : ∀ (a₁ a₂ : γ) (b₁ b₂ : δ),
      (a₁, b₁) ∈ Q → (a₂, b₁) ∈ Q → (a₁, b₂) ∈ Q → (a₂, b₂) ∈ Q)
    {a a' : γ} {b : δ} (hlink : (a, a') ∈ linkedRel Q) (hb : (a', b) ∈ Q) :
    (a, b) ∈ Q := by
  obtain ⟨n, hn⟩ := hlink
  induction n generalizing a' with
  | zero =>
    obtain rfl : a = a' := hn
    exact hb
  | succ n ih =>
    obtain ⟨x, hax, b₁, hxb₁, ha'b₁⟩ := hn
    exact ih (hrect a' x b₁ b ha'b₁ hxb₁ hb) hax

/-- For any subalgebra relation `Q ⊆ γ × δ` and incident `a₀ : γ`, the left-linkedness class
`C = {x | (a₀, x) ∈ linkedRel Q}` and its right image `D = {u | ∃ x ∈ C, (x, u) ∈ Q}` are
subalgebras of `A` and `B` respectively (left-padding shorter `relPow` paths with `(a₀, a₀)`). -/
theorem isSubalg_linkedComp_of_incident {sig : AlgSig} {γ δ : Type*}
    {A : IdemAlg sig γ} {B : IdemAlg sig δ} {Q : SetRel γ δ}
    (hQ : (A.prod B).IsSubalg Q) {a₀ : γ} (hinc : ∃ u₀ : δ, (a₀, u₀) ∈ Q) :
    let C : Set γ := {x | (a₀, x) ∈ linkedRel Q}
    let D : Set δ := {u | ∃ x ∈ C, (x, u) ∈ Q}
    A.IsSubalg C ∧ B.IsSubalg D := by
  classical
  obtain ⟨u₀, hu₀⟩ := hinc
  have hrefl : (a₀, a₀) ∈ Q.comp Q.inv := ⟨u₀, hu₀, hu₀⟩
  have ha₀_pow (d : ℕ) : (a₀, a₀) ∈ relPow (Q.comp Q.inv) d := by
    induction d with
    | zero => rfl
    | succ _ ih => exact ⟨a₀, ih, hrefl⟩
  have hC : A.IsSubalg {x | (a₀, x) ∈ linkedRel Q} := fun n f x hx => by
    choose m hm using hx
    let N : ℕ := Finset.univ.sup m
    have hmem := (isSubalg_relPow (isSubalg_comp hQ (isSubalg_inv hQ)) N).op_mem f
      (fun i => (a₀, x i)) fun i => by
        have hle : m i ≤ N := Finset.le_sup (Finset.mem_univ i)
        rw [← Nat.sub_add_cancel hle, ← relPow_add]
        exact ⟨a₀, ha₀_pow _, hm i⟩
    refine ⟨N, ?_⟩
    simpa only [IdemAlg.prod_op, Function.comp_def, A.op_idem] using hmem
  refine ⟨hC, fun n f u hu => ?_⟩
  choose x hxC hxQ using hu
  exact ⟨A.op f x, hC.op_mem f x hxC, hQ.op_mem f (fun i => (x i, u i)) hxQ⟩

/-- Restricting a binary relation `Q` to the linked component `C` of an incident `a₀` and its right
image `D` yields a subdirect relation, which is uniformly linked when `γ` is finite. -/
theorem isSubdirect_isLinked_restrict_linkedComp {γ δ : Type*} [Finite γ]
    {Q : SetRel γ δ} {a₀ : γ} (hinc : ∃ u₀ : δ, (a₀, u₀) ∈ Q) :
    let C : Set γ := {x | (a₀, x) ∈ linkedRel Q}
    let D : Set δ := {u | ∃ x ∈ C, (x, u) ∈ Q}
    let Q' : SetRel C D := {p | (p.1.val, p.2.val) ∈ Q}
    IsSubdirect Q' ∧ IsLinked Q' := by
  intro C D Q'
  have hleft : ∀ c : C, ∃ d : D, (c, d) ∈ Q' := by
    rintro ⟨c, m, hm⟩
    have hex : ∃ u : δ, (c, u) ∈ Q := by
      cases m with
      | zero =>
        obtain ⟨u₀, hu₀⟩ := hinc
        cases hm
        exact ⟨u₀, hu₀⟩
      | succ k =>
        obtain ⟨z, _, u, _, hcu⟩ := hm
        exact ⟨u, hcu⟩
    obtain ⟨u, hcu⟩ := hex
    exact ⟨⟨u, c, ⟨m, hm⟩, hcu⟩, hcu⟩
  have hsub : IsSubdirect Q' := by
    refine ⟨hleft, ?_⟩
    rintro ⟨u, x, hx, hxu⟩
    exact ⟨⟨x, hx⟩, hxu⟩
  refine ⟨hsub, isLinked_of_linkedRel_eq_univ hleft ?_⟩
  let a₀' : C := ⟨a₀, linkedRel_refl Q a₀⟩
  have hreach : ∀ (m : ℕ) (y : γ) (hy : (a₀, y) ∈ relPow (Q.comp Q.inv) m),
      (a₀', ⟨y, m, hy⟩) ∈ linkedRel Q' := by
    intro m
    induction m with
    | zero =>
      intro y hy
      cases hy
      exact linkedRel_refl Q' a₀'
    | succ m ih =>
      intro y hy
      obtain ⟨z, hzm, u, hzu, hyu⟩ := hy
      have hz' : (a₀', ⟨z, m, hzm⟩) ∈ linkedRel Q' := ih z hzm
      let u' : D := ⟨u, z, ⟨m, hzm⟩, hzu⟩
      have hstep : (⟨z, m, hzm⟩, ⟨y, m + 1, z, hzm, u, hzu, hyu⟩) ∈ linkedRel Q' :=
        ⟨1, ⟨z, m, hzm⟩, rfl, u', hzu, hyu⟩
      exact linkedRel_trans hz' hstep
  refine Set.eq_univ_of_forall ?_
  rintro ⟨⟨x, mx, hmx⟩, ⟨y, my, hmy⟩⟩
  exact linkedRel_trans (linkedRel_symm (hreach mx x hmx)) (hreach my y hmy)

/-- Any non-rectangular binary subalgebra `Q ⊆ γ × δ` between finite Taylor algebras yields an
incident `a₀ : γ` whose linked component `C` and right image `D` are subalgebras with some
`u ∈ D` omitting `(a₀, u)` and failing binary-absorption-freeness or central-freeness. -/
theorem exists_linkedComp_abs_or_center {sig : AlgSig} {γ δ : Type*} [Finite γ] [Finite δ]
    {A : IdemAlg sig γ} {B : IdemAlg sig δ} (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {Q : SetRel γ δ} (hQ : (A.prod B).IsSubalg Q)
    (hnot : ¬ ∀ (a₁ a₂ : γ) (b₁ b₂ : δ),
      (a₁, b₁) ∈ Q → (a₂, b₁) ∈ Q → (a₁, b₂) ∈ Q → (a₂, b₂) ∈ Q) :
    ∃ (a₀ : γ), (∃ u₀, (a₀, u₀) ∈ Q) ∧
      let C : Set γ := {x | (a₀, x) ∈ linkedRel Q}
      let D : Set δ := {u | ∃ x ∈ C, (x, u) ∈ Q}
      ∃ (hC : A.IsSubalg C) (hD : B.IsSubalg D),
        (∃ u ∈ D, (a₀, u) ∉ Q) ∧
        (¬ hC.subtypeAlg.IsBinAbsFree ∨ ¬ hC.subtypeAlg.IsCentralFree ∨
          ¬ hD.subtypeAlg.IsCentralFree) := by
  push Not at hnot
  obtain ⟨a₁, a₂, b₁, b₂, ha₁b₁, ha₂b₁, ha₁b₂, ha₂b₂⟩ := hnot
  have hinc : ∃ u₀ : δ, (a₂, u₀) ∈ Q := ⟨b₁, ha₂b₁⟩
  obtain ⟨hC, hD⟩ := isSubalg_linkedComp_of_incident hQ hinc
  obtain ⟨hsub, hlink⟩ := isSubdirect_isLinked_restrict_linkedComp hinc
  have ha₁C : a₁ ∈ {x | (a₂, x) ∈ linkedRel Q} := ⟨1, a₂, rfl, b₁, ha₂b₁, ha₁b₁⟩
  have hb₂D : b₂ ∈ {u | ∃ x ∈ {x | (a₂, x) ∈ linkedRel Q}, (x, u) ∈ Q} := ⟨a₁, ha₁C, ha₁b₂⟩
  refine ⟨a₂, hinc, hC, hD, ⟨b₂, hb₂D, ha₂b₂⟩, ?_⟩
  by_contra hfree
  push Not at hfree
  obtain ⟨hBAF, hCFC, hCFD⟩ := hfree
  have hQ' : (hC.subtypeAlg.prod hD.subtypeAlg).IsSubalg
      ({p | (p.1.val, p.2.val) ∈ Q} : SetRel _ _) :=
    fun _ f x hx => hQ.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx
  have hU := subdirect_linked_eq_univ_of_binAbs_centralFree
    (htA.subtype hC) (htB.subtype hD) hBAF hCFC hCFD hQ' hsub hlink
  exact ha₂b₂ (Set.eq_univ_iff_forall.mp hU (⟨a₂, linkedRel_refl Q a₂⟩, ⟨b₂, hb₂D⟩))

/-! ### Internal hereditary absorption-freeness helpers -/

/-- Absorption-freeness descends along every surjective `IdemAlg` homomorphism. -/
theorem isAbsFree_of_surjHom {sig : AlgSig.{w}} {γ δ : Type*}
    {A : IdemAlg sig γ} {B : IdemAlg sig δ} (f : γ → δ)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → γ),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) (hA : A.IsAbsFree) :
    B.IsAbsFree := by
  rintro S ⟨b, hb⟩ hSneU ⟨k, t, hT⟩
  obtain ⟨a, rfl⟩ := hsurj b
  refine hA (f ⁻¹' S) ⟨a, hb⟩ (fun hU => hSneU (Set.eq_univ_of_forall fun y => ?_))
    ⟨k, t, hT.preimage f hf⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact Set.eq_univ_iff_forall.mp hU x

/-- Hereditary absorption-freeness descends along every surjective `IdemAlg` homomorphism. -/
theorem isHereditarilyAbsFree_of_surjHom {sig : AlgSig.{w}} {γ : Type u} {δ : Type v}
    {A : IdemAlg sig γ} {B : IdemAlg sig δ} (f : γ → δ)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → γ),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) (hA : A.IsHereditarilyAbsFree) :
    B.IsHereditarilyAbsFree := by
  intro S hS
  have hpre : A.IsSubalg (f ⁻¹' S) := hS.preimage f hf
  refine isAbsFree_of_surjHom (A := hpre.subtypeAlg) (B := hS.subtypeAlg)
    (fun x => ⟨f x.val, x.property⟩) ?_ ?_ (hA (f ⁻¹' S) hpre)
  · intro _ g x
    exact Subtype.ext (hf g (Subtype.val ∘ x))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨⟨a, hb⟩, rfl⟩

/-- Binary direct products preserve `IsHereditarilyAbsFree` (projecting to the first coordinate and
then restricting to idempotent fibers over the second coordinate). -/
theorem isHereditarilyAbsFree_prod {sig : AlgSig.{w}} {γ : Type u} {δ : Type v}
    {A : IdemAlg sig γ} {B : IdemAlg sig δ}
    (hA : A.IsHereditarilyAbsFree) (hB : B.IsHereditarilyAbsFree) :
    (A.prod B).IsHereditarilyAbsFree := by
  intro S hS J ⟨p₀, hp₀⟩ hJneU ⟨k, t, ht⟩
  have hex : ∃ p : S, p ∉ J := by
    by_contra h
    exact hJneU (Set.eq_univ_of_forall fun p => by_contra fun hp => h ⟨p, hp⟩)
  obtain ⟨⟨⟨a, b⟩, hab⟩, hnotJ⟩ := hex
  let S₁ : Set γ := Prod.fst '' S
  have hS₁ : A.IsSubalg S₁ := hS.image Prod.fst fun _ _ => rfl
  let π₁ : S → S₁ := fun q => ⟨q.val.1, q.val, q.property, rfl⟩
  have hJ₁ : hS₁.subtypeAlg.IsAbsorbing (π₁ '' J) :=
    isAbsorbing_image_right (A := hS.subtypeAlg) (B := hS₁.subtypeAlg)
      (R := {p : S × S₁ | π₁ p.1 = p.2})
      (fun _ g x hx => congrArg (hS₁.subtypeAlg.op g) (funext hx))
      (fun ⟨_, q, hq, rfl⟩ => ⟨⟨q, hq⟩, rfl⟩) ⟨k, t, ht⟩
  have hJ₁_univ : π₁ '' J = Set.univ := by
    by_contra hneU
    exact hA S₁ hS₁ (π₁ '' J) ⟨π₁ p₀, p₀, hp₀, rfl⟩ hneU hJ₁
  have ha₁ : (⟨a, (a, b), hab, rfl⟩ : S₁) ∈ π₁ '' J := hJ₁_univ ▸ trivial
  obtain ⟨⟨⟨a', b'⟩, hab'⟩, hJ', ha'⟩ := ha₁
  obtain rfl : a = a' := (congrArg Subtype.val ha').symm
  let F : Set δ := (fun y => (a, y)) ⁻¹' S
  have hF : B.IsSubalg F :=
    hS.preimage (fun y => (a, y)) fun g _ => Prod.ext (A.op_idem g a).symm rfl
  let ι : F → S := fun y => ⟨(a, y.val), y.property⟩
  have hι : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → F),
      ι (hF.subtypeAlg.op g x) = hS.subtypeAlg.op g (ι ∘ x) :=
    fun g _ => Subtype.ext (Prod.ext (A.op_idem g a).symm rfl)
  exact hB F hF (ι ⁻¹' J) ⟨⟨b', hab'⟩, hJ'⟩
    (fun hU => hnotJ (Set.eq_univ_iff_forall.mp hU ⟨b, hab⟩))
    ⟨k, t, ht.preimage ι hι⟩

/-- Finite indexed direct products preserve `IsHereditarilyAbsFree`. -/
theorem isHereditarilyAbsFree_pi {sig : AlgSig} {ι : Type u} [Finite ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg sig (α i))
    (hfree : ∀ i, (A i).IsHereditarilyAbsFree) :
    (IdemAlg.pi A).IsHereditarilyAbsFree := by
  have hfin : ∀ (r : ℕ) (β : Fin r → Type v) (B : ∀ j, IdemAlg sig (β j)),
      (∀ j, (B j).IsHereditarilyAbsFree) → (IdemAlg.pi B).IsHereditarilyAbsFree := by
    intro r
    induction r with
    | zero =>
      intro β B _ S _ J ⟨x₀, hx₀⟩ hJneU _
      exact hJneU (Set.eq_univ_of_forall fun y =>
        (Subtype.ext (funext fun j => Fin.elim0 j) : y = x₀) ▸ hx₀)
    | succ r ih =>
      intro β B hB
      let φ : β 0 × (∀ j : Fin r, β j.succ) → (∀ j : Fin (r + 1), β j) :=
        fun p => Fin.cons p.1 p.2
      refine isHereditarilyAbsFree_of_surjHom φ
        (fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j)
        (fun y => ⟨(y 0, Fin.tail y), Fin.cons_self_tail y⟩)
        (isHereditarilyAbsFree_prod (hB 0) (ih _ _ fun j => hB j.succ))
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let ψ : (∀ j : Fin r, α (e.symm j)) → (∀ i, α i) :=
    fun y i => (e.symm_apply_apply i) ▸ y (e i)
  refine isHereditarilyAbsFree_of_surjHom ψ (fun {n} g x => funext fun i => ?_)
    (fun z => ⟨fun j => z (e.symm j), funext fun i => ?_⟩)
    (hfin r _ _ fun j => hfree (e.symm j))
  · have hhom : ∀ {i' : ι} (h : i' = i) (z : Fin n → α i'),
        h ▸ (A i').op g z = (A i).op g (fun k => h ▸ z k) := by
      rintro _ rfl _
      rfl
    exact hhom (e.symm_apply_apply i) _
  · have heq : ∀ {i' : ι} (h : i' = i), h ▸ z i' = z i := by
      rintro _ rfl
      rfl
    exact heq (e.symm_apply_apply i)

/-! ### Internal simple BAF/CF and PC/prime-linear helpers -/

/-- Every finite nontrivial simple, binary-absorption-free, central-free, special-WNU algebra over
`wnuSig m` satisfies either `IsGoodPC` or `IsPrimeLinearWNU` (via `zhuk_four_types_of_specialWNU`
and collapsing the resulting proper congruence to `SetRel.id`). -/
theorem classify_simple_binAbs_centralFree {m : ℕ} [NeZero m]
    {α : Type*} [Finite α] (A : IdemAlg (wnuSig m) α)
    (hw : A.IsSpecialWNUTerm (wnuTerm m)) (hcard : 2 ≤ Nat.card α)
    (hsimp : A.IsSimple) (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree) :
    IsGoodPC A ∨ A.IsPrimeLinearWNU := by
  rcases zhuk_four_types_of_specialWNU A hw hcard with
    ⟨B, hBne, hBneU, hB⟩ | ⟨C, hCne, hCneU, hC⟩ | ⟨σ, hσ, hσne, hPC⟩ | ⟨σ, hσ, hσne, hlin⟩
  · exact absurd hB (hBAF B hBne hBneU)
  · exact absurd hC (hCF C hCne hCneU)
  · have hσid : σ = SetRel.id := (hsimp σ hσ).resolve_right hσne
    have hnt : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hPC' : A.IsPolynomiallyComplete :=
      hPC.of_equiv (hσ.equivOfEqId hσid).symm (hσ.equivOfEqId_symm_op hσid)
    exact Or.inl
      ⟨inferInstance, hnt, hPC', hBAF, hCF, ⟨m, wnuTerm m, isTaylorTerm_of_isWNUTerm hw.1⟩⟩
  · have hσid : σ = SetRel.id := (hsimp σ hσ).resolve_right hσne
    obtain ⟨hm2, p, hp, e, he⟩ := hlin
    refine Or.inr ⟨hm2, p, hp, (hσ.equivOfEqId hσid).trans e, fun x => ?_⟩
    rw [Equiv.trans_apply, hσ.equivOfEqId_op hσid, he]
    rfl

/-- Every subdirect subalgebra of a finite product of finite algebras that are either polynomially
complete (with binary-absorption-freeness, central-freeness, and a Taylor term) or
`IsPrimeLinearWNU` is rectangular at every coordinate (via `subdirect_pc_primeLinear_decomp` and
Mal'cev closure). -/
theorem isRectangularAt_of_pc_primeLinear {m : ℕ} [NeZero m]
    {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hclass : ∀ i,
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨
      (A i).IsPrimeLinearWNU)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsub : IsSubdirectPi R) (i : ι) :
    IsRectangularAt R i := by
  obtain ⟨hR_iff, hpair⟩ := subdirect_pc_primeLinear_decomp A hclass hR hsub
  intro t u a b hta htb hua
  have hcross {j : ι} (hj : (A j).IsPolynomiallyComplete) (hji : j ≠ i)
      (hiPC : (A i).IsPolynomiallyComplete) : ∃ w ∈ R, w i = b ∧ w j = u j := by
    rcases hpair i j hiPC hj with hfull | ⟨e, _, he⟩
    · exact hfull b (u j)
    · have ha : t j = e a := by
        simpa only [Function.update_of_ne hji, Function.update_self] using he _ hta
      have hb : t j = e b := by
        simpa only [Function.update_of_ne hji, Function.update_self] using he _ htb
      obtain rfl : a = b := e.injective (ha.symm.trans hb)
      exact ⟨Function.update u i a, hua, Function.update_self i a u,
        Function.update_of_ne hji a u⟩
  refine (hR_iff (Function.update u i b)).mpr ⟨fun j₁ j₂ hj₁ hj₂ => ?_, ?_⟩
  · rcases eq_or_ne i j₁ with rfl | h1 <;> rcases eq_or_ne i j₂ with rfl | h2
    · exact ⟨Function.update t i b, htb,
        (Function.update_self i b t).trans (Function.update_self i b u).symm,
        (Function.update_self i b t).trans (Function.update_self i b u).symm⟩
    · obtain ⟨w, hw, hwi, hw2⟩ := hcross hj₂ h2.symm hj₁
      exact ⟨w, hw, hwi.trans (Function.update_self i b u).symm,
        hw2.trans (Function.update_of_ne h2.symm b u).symm⟩
    · obtain ⟨w, hw, hwi, hw1⟩ := hcross hj₁ h1.symm hj₂
      exact ⟨w, hw, hw1.trans (Function.update_of_ne h1.symm b u).symm,
        hwi.trans (Function.update_self i b u).symm⟩
    · exact ⟨Function.update u i a, hua,
        by simp only [Function.update_of_ne h1.symm],
        by simp only [Function.update_of_ne h2.symm]⟩
  · rcases hclass i with hiPC | hiPL
    · refine ⟨Function.update u i a, hua, fun j hj => ?_⟩
      have hji : j ≠ i := fun h => hj.not_isPolynomiallyComplete (h ▸ hiPC.1)
      simp only [Function.update_of_ne hji]
    · let ιL := {j : ι // (A j).IsPrimeLinearWNU}
      choose p hp e he using fun j : ιL => j.property.2
      let f (x : ∀ k, α k) (j : ιL) : ZMod (p j) := e j (x j.val)
      have hf (x : Fin m → ∀ k, α k) :
          f ((IdemAlg.pi A).op (wnuOp m) x) = ∑ k : Fin m, f (x k) := funext fun j =>
        (he j _).trans (Finset.sum_apply j Finset.univ fun k => f (x k)).symm
      obtain ⟨v, hvR, hv⟩ := maltsev_mem_of_map_sum hiPL.1 hf hR hua hta htb
      refine ⟨v, hvR, fun j hj => (e ⟨j, hj⟩).injective ?_⟩
      have hvj := congrFun hv ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | hji
      · simpa only [f, Pi.add_apply, Pi.sub_apply, Function.update_self,
          sub_self, zero_add] using hvj
      · simpa only [f, Pi.add_apply, Pi.sub_apply, Function.update_of_ne hji,
          sub_add_cancel] using hvj

/-- Transport `isCriticalRel_pc_or_primeLinear_hyperplane` to carriers directly when every
coordinate congruence `conAt R i` equals `SetRel.id`. -/
theorem isCriticalRel_of_pc_primeLinear_conAt_id {m : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hclass : ∀ i, IsGoodPC (A i) ∨ (A i).IsPrimeLinearWNU)
    {R : Set (∀ i, α i)} (hR : IsCriticalRel A R) (hid : ∀ i, conAt R i = SetRel.id) :
    (∃ (i₀ j₀ : ι) (e : α i₀ ≃ α j₀),
      i₀ ≠ j₀ ∧ (∀ k : ι, k = i₀ ∨ k = j₀) ∧
      IsGoodPC (A i₀) ∧ IsGoodPC (A j₀) ∧
      (∀ x : Fin m → α i₀, e ((A i₀).op (wnuOp m) x) = (A j₀).op (wnuOp m) (e ∘ x)) ∧
      ∀ t : ∀ i, α i, t ∈ R ↔ t j₀ = e (t i₀)) ∨
    (∃ (q : ℕ) (_ : q.Prime) (e : ∀ i, α i ≃ ZMod q) (c : ι → ZMod q) (b : ZMod q),
      (∀ (i : ι) (x : Fin m → α i),
        e i ((A i).op (wnuOp m) x) = ∑ k : Fin m, e i (x k)) ∧
      (∀ i, c i ≠ 0) ∧
      ∀ t : ∀ i, α i, t ∈ R ↔ ∑ i : ι, c i * e i (t i) = b) := by
  have hσ (i : ι) : (A i).IsCong (conAt R i) := (hid i) ▸ isCong_id (A i)
  let q (i : ι) : α i ≃ Quotient (hσ i).setoid := (hσ i).equivOfEqId (hid i)
  have hq_op (i : ι) (x : Fin m → α i) :
      q i ((A i).op (wnuOp m) x) = (hσ i).quotAlg.op (wnuOp m) (q i ∘ x) :=
    (hσ i).equivOfEqId_op (hid i) (wnuOp m) x
  have hq_symm_op (i : ι) (x : Fin m → Quotient (hσ i).setoid) :
      (q i).symm ((hσ i).quotAlg.op (wnuOp m) x) = (A i).op (wnuOp m) ((q i).symm ∘ x) :=
    (hσ i).equivOfEqId_symm_op (hid i) (wnuOp m) x
  have hclassQ (i : ι) : IsGoodPC (hσ i).quotAlg ∨ (hσ i).quotAlg.IsPrimeLinearWNU :=
    (hclass i).elim
      (fun hPC => .inl (hPC.of_equiv (q i) (hq_op i)))
      fun ⟨hm, p, hp, e, he⟩ => .inr ⟨hm, p, hp, (q i).symm.trans e, fun x => by
        rw [Equiv.trans_apply, hq_symm_op i x, he]
        rfl⟩
  rcases isCriticalRel_pc_or_primeLinear_hyperplane A hR hσ hclassQ with
    ⟨i₀, j₀, e, hne, hk, hq₀, hq₁, he, hiff⟩ | ⟨p, hp, e, c, b, he, hc, hiff⟩
  · refine .inl ⟨i₀, j₀, ((q i₀).trans e).trans (q j₀).symm, hne, hk,
      hq₀.of_equiv (q i₀).symm (hq_symm_op i₀), hq₁.of_equiv (q j₀).symm (hq_symm_op j₀),
      fun x => ?_, fun t => ?_⟩
    · rw [Equiv.trans_apply, Equiv.trans_apply, hq_op i₀ x, he, hq_symm_op j₀]
      rfl
    · exact (hiff t).trans <| by
        rw [← (hσ j₀).equivOfEqId_apply (hid j₀), ← (hσ i₀).equivOfEqId_apply (hid i₀)]
        exact (q j₀).eq_symm_apply.symm
  · refine .inr ⟨p, hp, fun i => (q i).trans (e i), c, b, fun i x => ?_, hc, fun t => ?_⟩
    · rw [Equiv.trans_apply, hq_op i x, he i]
      rfl
    · exact (hiff t).trans <| by
        simp only [Equiv.trans_apply, ← (hσ _).equivOfEqId_apply (hid _)]
        rfl

/-! ### Internal minimal prime-linear congruence helpers -/

/-- On an arbitrary `IdemAlg (wnuSig m) α`, the quotient by `minLinearCong A` embeds via an
injective `wnuOp m`-preserving map into the product of prime fields `ZMod (p s)` (`p s ∣ m - 1`)
indexed by all congruences of `A` with prime linear WNU quotient. -/
private theorem minLinearCong_embed {m : ℕ} [NeZero m] {α : Type u}
    (A : IdemAlg (wnuSig m) α) (hlin : A.IsCong (minLinearCong A)) :
    let S := {θ : SetRel α α // ∃ hθ : A.IsCong θ, hθ.quotAlg.IsPrimeLinearWNU}
    ∃ (p : S → ℕ) (_ : ∀ s, (p s).Prime) (_ : ∀ s, p s ∣ m - 1)
      (emb : Quotient hlin.setoid → ∀ s : S, ZMod (p s)),
      Function.Injective emb ∧
      ∀ x : Fin m → Quotient hlin.setoid,
        emb (hlin.quotAlg.op (wnuOp m) x) = fun s => ∑ k : Fin m, emb (x k) s := by
  classical
  let S := {θ : SetRel α α // ∃ hθ : A.IsCong θ, hθ.quotAlg.IsPrimeLinearWNU}
  choose hθ hlinS using fun s : S => s.property
  choose p hp e he using fun s : S => (hlinS s).2
  let emb : Quotient hlin.setoid → ∀ s : S, ZMod (p s) :=
    Quotient.lift (fun a s => e s (Quotient.mk (hθ s).setoid a)) fun a b hab => funext fun s =>
      congrArg (e s) (Quotient.sound (Set.mem_iInter₂.mp hab s.val s.property))
  refine ⟨p, hp, fun s => primeLinear_dvd_sub_one (e s) (he s), emb, ?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => Quotient.sound ?_) hq
    exact Set.mem_iInter₂.mpr fun θ hθ_mem =>
      Quotient.exact ((e ⟨θ, hθ_mem⟩).injective (congrFun hab ⟨θ, hθ_mem⟩))
  · intro x
    choose a ha using fun k => Quotient.exists_rep (x k)
    have hx : x = fun k => Quotient.mk hlin.setoid (a k) := funext fun k => (ha k).symm
    rw [hx, hlin.quotAlg_op_mk]
    funext s
    change e s (Quotient.mk (hθ s).setoid (A.op (wnuOp m) a)) = _
    rw [← (hθ s).quotAlg_op_mk (wnuOp m) a, he s]
    rfl

/-- On a finite `IdemAlg (wnuSig m) α` admitting at least one prime-linear congruence, `2 ≤ m` and
the quotient by `minLinearCong A` embeds via a `wnuOp m`-preserving map into a finite product of
prime fields `ZMod (p s)` with `p s ∣ m - 1`. -/
theorem minLinearCong_embed_primeProduct {m : ℕ} [NeZero m] {α : Type u} [Finite α]
    (A : IdemAlg (wnuSig m) α) (hlin : A.IsCong (minLinearCong A))
    (hex : ∃ (θ : SetRel α α) (hθ : A.IsCong θ), hθ.quotAlg.IsPrimeLinearWNU) :
    2 ≤ m ∧
      ∃ (r : ℕ) (p : Fin r → ℕ) (_ : ∀ s, (p s).Prime) (_ : ∀ s, p s ∣ m - 1)
        (emb : Quotient hlin.setoid → ∀ s : Fin r, ZMod (p s)),
        Function.Injective emb ∧
        ∀ x : Fin m → Quotient hlin.setoid,
          emb (hlin.quotAlg.op (wnuOp m) x) = fun s => ∑ k : Fin m, emb (x k) s := by
  classical
  obtain ⟨_, _, hm, _⟩ := hex
  obtain ⟨p, hp, hdvd, emb, hemb_inj, hemb_op⟩ := minLinearCong_embed A hlin
  let idx := (Finite.equivFin {θ : SetRel α α //
    ∃ hθ : A.IsCong θ, hθ.quotAlg.IsPrimeLinearWNU}).symm
  refine ⟨hm, _, fun s => p (idx s), fun s => hp (idx s), fun s => hdvd (idx s),
    fun q s => emb q (idx s), fun q₁ q₂ h => hemb_inj (funext fun s =>
      let ⟨r, hr⟩ := idx.surjective s; hr ▸ congrFun h r),
    fun x => funext fun s => congrFun (hemb_op x) (idx s)⟩

public section

/-! ### Headline theorems -/

/-- Rectangularity of `R` at coordinate `i` holds iff every left-linkedness class of the binary
relation `R_i : SetRel (α i) B` (where `B` is the projection of `R` off `i`) is closed under
right neighborhoods. -/
theorem isRectangularAt_iff_linkedComp_full
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    {R : Set (∀ i, α i)} (i : ι) :
    let B : Set (∀ j : {j : ι // j ≠ i}, α j.val) :=
      {u | ∃ t ∈ R, ∀ j : {j : ι // j ≠ i}, t j.val = u j}
    let R_i : SetRel (α i) B :=
      {p | ∃ t ∈ R, t i = p.1 ∧ ∀ j : {j : ι // j ≠ i}, t j.val = p.2.val j}
    IsRectangularAt R i ↔
      ∀ (a : α i) (u : B),
        (∃ a' : α i, (a, a') ∈ linkedRel R_i ∧ (a', u) ∈ R_i) → (a, u) ∈ R_i := by
  intro B R_i
  have hmem_update {t : ∀ k, α k} {a : α i} {u : B}
      (ht : Function.update t i a ∈ R) (hu : ∀ j : {j : ι // j ≠ i}, t j.val = u.val j) :
      (a, u) ∈ R_i :=
    ⟨Function.update t i a, ht, Function.update_self i a t, fun j =>
      (Function.update_of_ne j.property a t).trans (hu j)⟩
  have hupdate_eq {t₁ t₂ : ∀ k, α k} {a : α i} (hi : t₂ i = a)
      (hj : ∀ j : {j : ι // j ≠ i}, t₁ j.val = t₂ j.val) :
      Function.update t₁ i a = t₂ :=
    Function.update_eq_iff.mpr ⟨hi.symm, fun k hk => hj ⟨k, hk⟩⟩
  constructor
  · intro hrect a u ⟨a', hlink, ha'u⟩
    refine relPow_mem_of_rect_and_rel (Q := R_i) ?_ hlink ha'u
    rintro a₁ a₂ b₁ b₂ ⟨t₁, ht₁R, ht₁i, ht₁j⟩ ⟨t₂, ht₂R, ht₂i, ht₂j⟩ ⟨t₃, ht₃R, ht₃i, ht₃j⟩
    have h₁ : Function.update t₁ i a₁ ∈ R := (hupdate_eq ht₁i fun _ => rfl).symm ▸ ht₁R
    have h₂ : Function.update t₁ i a₂ ∈ R :=
      (hupdate_eq ht₂i fun j => (ht₁j j).trans (ht₂j j).symm).symm ▸ ht₂R
    have h₃ : Function.update t₃ i a₁ ∈ R := (hupdate_eq ht₃i fun _ => rfl).symm ▸ ht₃R
    exact hmem_update (hrect t₁ t₃ a₁ a₂ h₁ h₂ h₃) ht₃j
  · intro hfull t u a b hta htb hua
    let u_t : B := ⟨fun j => t j.val, Function.update t i a, hta, fun j =>
      Function.update_of_ne j.property a t⟩
    let u_u : B := ⟨fun j => u j.val, Function.update u i a, hua, fun j =>
      Function.update_of_ne j.property a u⟩
    have hlink : (b, a) ∈ linkedRel R_i :=
      ⟨1, b, rfl, u_t, hmem_update htb fun _ => rfl, hmem_update hta fun _ => rfl⟩
    obtain ⟨w, hwR, hwi, hwj⟩ := hfull b u_u ⟨a, hlink, hmem_update hua fun _ => rfl⟩
    exact (hupdate_eq hwi fun j => (hwj j).symm).symm ▸ hwR

/-- If a subalgebra `R` of a finite product of finite Taylor algebras is not rectangular at `i`,
some incident `a₀ : α i` has linked-component subalgebra `C` and `R_i`-image subalgebra `D` such
that `R_i` omits `(a₀, u)` for some `u ∈ D` and either `C` has a proper nonempty binary absorbing
or central subuniverse or `D` has a proper nonempty central subuniverse. -/
theorem not_isRectangularAt_exists_linkedComp_abs_or_center {sig : AlgSig}
    {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R)
    {i : ι} (hnot : ¬ IsRectangularAt R i) :
    let R_i : SetRel (α i) (∀ j : {j : ι // j ≠ i}, α j.val) :=
      {p | ∃ t ∈ R, t i = p.1 ∧ ∀ j : {j : ι // j ≠ i}, t j.val = p.2 j}
    ∃ (a₀ : α i), (∃ u₀, (a₀, u₀) ∈ R_i) ∧
      let C : Set (α i) := {x | (a₀, x) ∈ linkedRel R_i}
      let D : Set (∀ j : {j : ι // j ≠ i}, α j.val) := {u | ∃ x ∈ C, (x, u) ∈ R_i}
      ∃ (hC : (A i).IsSubalg C)
        (hD : (IdemAlg.pi (fun j : {j : ι // j ≠ i} => A j.val)).IsSubalg D),
        (∃ u ∈ D, (a₀, u) ∉ R_i) ∧
        (¬ hC.subtypeAlg.IsBinAbsFree ∨ ¬ hC.subtypeAlg.IsCentralFree ∨
          ¬ hD.subtypeAlg.IsCentralFree) := by
  intro R_i
  have hQ : ((A i).prod (IdemAlg.pi fun j : {j : ι // j ≠ i} => A j.val)).IsSubalg R_i := by
    intro n f x hx
    choose t htR hti htj using hx
    refine ⟨(IdemAlg.pi A).op f t, hR.op_mem f t htR, ?_, ?_⟩
    · simp only [IdemAlg.prod_op, IdemAlg.pi_op, Function.comp_def, hti]
    · intro j
      simp only [IdemAlg.prod_op, IdemAlg.pi_op, Function.comp_def, htj]
  refine exists_linkedComp_abs_or_center (ht i)
    (hasTaylorTerm_pi_of_finite _ fun j => ht j.val) hQ fun hrect => hnot ?_
  intro t u a b hta htb hua
  have hmem := hrect a b (fun j => t j.val) (fun j => u j.val)
    ⟨Function.update t i a, hta, Function.update_self i a t, fun j =>
      Function.update_of_ne j.property a t⟩
    ⟨Function.update t i b, htb, Function.update_self i b t, fun j =>
      Function.update_of_ne j.property b t⟩
    ⟨Function.update u i a, hua, Function.update_self i a u, fun j =>
      Function.update_of_ne j.property a u⟩
  obtain ⟨w, hwR, hwi, hwj⟩ := hmem
  exact (Function.update_eq_iff (f := u) (g := w).mpr
    ⟨hwi.symm, fun k hk => (hwj ⟨k, hk⟩).symm⟩).symm ▸ hwR

/-- Hereditary absorption-freeness is closed under passing to subalgebras and congruence
quotients. -/
theorem isHereditarilyAbsFree_closure {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (hA : A.IsHereditarilyAbsFree) :
    (∀ S : Set α, (hS : A.IsSubalg S) → hS.subtypeAlg.IsHereditarilyAbsFree) ∧
    (∀ (σ : SetRel α α) (hσ : A.IsCong σ), hσ.quotAlg.IsHereditarilyAbsFree) := by
  refine ⟨fun S _ T hT => ?_, fun σ hσ =>
    isHereditarilyAbsFree_of_surjHom (Quotient.mk hσ.setoid)
      (fun _ _ => (hσ.quotAlg_op_mk _ _).symm) Quotient.mk_surjective hA⟩
  have hT' : A.IsSubalg (Subtype.val '' T) := hT.image Subtype.val fun _ _ => rfl
  let f : (Subtype.val '' T : Set α) → T :=
    fun x => ⟨x.property.choose, x.property.choose_spec.1⟩
  have hf_val (x : (Subtype.val '' T : Set α)) : (f x).val.val = x.val :=
    x.property.choose_spec.2
  refine isAbsFree_of_surjHom f (fun g z => Subtype.ext <| Subtype.ext ?_)
    (fun y => ⟨⟨y.val.val, y.val, y.property, rfl⟩,
      Subtype.ext <| Subtype.ext <| hf_val ⟨y.val.val, y.val, y.property, rfl⟩⟩)
    (hA (Subtype.val '' T) hT')
  rw [hf_val, hT'.subtypeAlg_op_val, hT.subtypeAlg_op_val, IsSubalg.subtypeAlg_op_val]
  exact congrArg (A.op g) (funext fun i => (hf_val (z i)).symm)

/-- A finite product of finite hereditarily absorption-free Taylor algebras is hereditarily
absorption-free, every subalgebra `R` is rectangular at every coordinate, and when `R` is subdirect
every `conAt R i` is a congruence of `A i`. -/
theorem isRectangularAt_of_hereditarilyAbsFree {sig : AlgSig}
    {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    (hfree : ∀ i, (A i).IsHereditarilyAbsFree) :
    (IdemAlg.pi A).IsHereditarilyAbsFree ∧
    ∀ {R : Set (∀ i, α i)}, (IdemAlg.pi A).IsSubalg R →
      (∀ i, IsRectangularAt R i) ∧ (IsSubdirectPi R → ∀ i, (A i).IsCong (conAt R i)) := by
  refine ⟨isHereditarilyAbsFree_pi A hfree, fun {R} hR => ?_⟩
  have hrect (i : ι) : IsRectangularAt R i := by
    by_contra hnot
    obtain ⟨_, _, hC, hD, _, hfail⟩ :=
      not_isRectangularAt_exists_linkedComp_abs_or_center A ht hR hnot
    have hC_abs := hfree i _ hC
    have hD_abs := isHereditarilyAbsFree_pi
      (fun j : {j : ι // j ≠ i} => A j.val) (fun j => hfree j.val) _ hD
    rcases hfail with hBAF | hCF | hDF
    · exact hBAF fun B h1 h2 ⟨t, ht⟩ => hC_abs B h1 h2 ⟨2, t, ht⟩
    · exact hCF fun C' h1 h2 hC' => hC_abs C' h1 h2 hC'.1
    · exact hDF fun D' h1 h2 hD' => hD_abs D' h1 h2 hD'.1
  exact ⟨hrect, fun hsub i => (isCong_conAt_of_isRectangularAt A hR (hsub i) (hrect i)).1⟩

/-- Every subdirect subalgebra `R` of a finite product of finite simple,
binary-absorption-free, central-free, special-WNU algebras is rectangular at every coordinate; when
`R` is critical, every `conAt R i` equals `SetRel.id` and `R` is either a binary `IsGoodPC`
isomorphism graph on two coordinates covering `ι` or a single-prime affine hyperplane with all
coefficients nonzero. -/
theorem isRectangularAt_of_simple_binAbs_centralFree {m : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hw : ∀ i, (A i).IsSpecialWNUTerm (wnuTerm m))
    (hsimp : ∀ i, (A i).IsSimple)
    (hBAF : ∀ i, (A i).IsBinAbsFree)
    (hCF : ∀ i, (A i).IsCentralFree)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsub : IsSubdirectPi R) :
    (∀ i, IsRectangularAt R i) ∧
    (IsCriticalRel A R →
      (∀ i, conAt R i = SetRel.id) ∧
      ((∃ (i₀ j₀ : ι) (e : α i₀ ≃ α j₀),
          i₀ ≠ j₀ ∧ (∀ k : ι, k = i₀ ∨ k = j₀) ∧
          IsGoodPC (A i₀) ∧ IsGoodPC (A j₀) ∧
          (∀ x : Fin m → α i₀, e ((A i₀).op (wnuOp m) x) = (A j₀).op (wnuOp m) (e ∘ x)) ∧
          ∀ t : ∀ i, α i, t ∈ R ↔ t j₀ = e (t i₀)) ∨
       (∃ (q : ℕ) (_ : q.Prime) (e : ∀ i, α i ≃ ZMod q) (c : ι → ZMod q) (b : ZMod q),
          (∀ (i : ι) (x : Fin m → α i),
            e i ((A i).op (wnuOp m) x) = ∑ k : Fin m, e i (x k)) ∧
          (∀ i, c i ≠ 0) ∧
          ∀ t : ∀ i, α i, t ∈ R ↔ ∑ i : ι, c i * e i (t i) = b))) := by
  have hparts (i : ι) :
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨
      (A i).IsPrimeLinearWNU := by
    by_cases hc : 2 ≤ Nat.card (α i)
    · exact (classify_simple_binAbs_centralFree (A i) (hw i) hc
        (hsimp i) (hBAF i) (hCF i)).imp (fun h => h.2.2) id
    · have : Subsingleton (α i) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact .inl (subsingleton_isGoodPC_parts (A i))
  have hrect (i : ι) : IsRectangularAt R i :=
    isRectangularAt_of_pc_primeLinear A hparts hR hsub i
  refine ⟨hrect, fun hcrit => ?_⟩
  have hid (i : ι) : conAt R i = SetRel.id :=
    (hsimp i (conAt R i)
      (isCong_conAt_of_isRectangularAt A hR (hsub i) (hrect i)).1).resolve_right (hcrit.2.2 i)
  have hclass (i : ι) : IsGoodPC (A i) ∨ (A i).IsPrimeLinearWNU := by
    have hc : 2 ≤ Nat.card (α i) := by
      by_contra hc
      have : Subsingleton (α i) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact hcrit.2.2 i <| Set.eq_univ_of_forall fun ⟨a, b⟩ _ => by rw [Subsingleton.elim a b]
    exact classify_simple_binAbs_centralFree (A i) (hw i) hc (hsimp i) (hBAF i) (hCF i)
  exact ⟨hid, isCriticalRel_of_pc_primeLinear_conAt_id A hclass hcrit hid⟩

/-- For `2 ≤ m` and primes `q j ∣ m - 1`, every nonempty subalgebra `S` of
`∀ j : Fin k, zmodSumWNUAlg m (q j) (hq_dvd j)` admits an injective `wnuOp m`-preserving
parametrization from a product of `k' ≤ k` prime fields (`k' < k` when `S ≠ Set.univ`) with moduli
dividing `m - 1`, and is meet-irreducible iff it is a single-prime affine hyperplane with at least
one nonzero coefficient. -/
theorem primeProduct_subalg_equiv_and_hyperplane
    {m k : ℕ} [NeZero m] (hm : 2 ≤ m) {q : Fin k → ℕ}
    (hq : ∀ j, (q j).Prime) (hq_dvd : ∀ j, q j ∣ m - 1)
    {S : Set (∀ j : Fin k, ZMod (q j))}
    (hS : (IdemAlg.pi fun j : Fin k => zmodSumWNUAlg m (q j) (hq_dvd j)).IsSubalg S) :
    (S.Nonempty →
      ∃ (k' : ℕ) (p : Fin k' → ℕ) (_ : ∀ r, (p r).Prime) (_ : ∀ r, p r ∣ m - 1)
        (φ : (∀ r : Fin k', ZMod (p r)) → (∀ j : Fin k, ZMod (q j))),
        k' ≤ k ∧ (S ≠ Set.univ → k' < k) ∧
        Function.Injective φ ∧ Set.range φ = S ∧
        (∀ x : Fin m → (∀ r : Fin k', ZMod (p r)),
          φ (fun r => ∑ i : Fin m, x i r) = fun j => ∑ i : Fin m, φ (x i) j)) ∧
    (S.Nonempty →
      ((IdemAlg.pi fun j : Fin k => zmodSumWNUAlg m (q j) (hq_dvd j)).IsMeetIrredSubalg S ↔
        ∃ (p : ℕ) (_ : p.Prime)
          (c : ∀ j : Fin k, q j = p → ZMod p) (b : ZMod p),
          (∃ (j : Fin k) (hj : q j = p), c j hj ≠ 0) ∧
          ∀ a : ∀ j : Fin k, ZMod (q j),
            a ∈ S ↔ (∑ j : Fin k, if hj : q j = p then c j hj * (hj ▸ a j) else 0) = b)) := by
  refine ⟨fun ⟨a₀, ha₀⟩ => ?_, fun hS_ne =>
    primeProduct_isMeetIrred_iff_hyperplane hm hq _ hS_ne⟩
  let H := shiftAddSubgroup (maltsev_mem_of_pi_sum hm hS) ha₀
  obtain ⟨k', p, ψ, hp_range, hk'_le, hk'_lt, hψ_inj, hψ_range⟩ :=
    primeProduct_addSubgroup_equiv hq H
  refine ⟨k', p, fun r => let ⟨j, hj⟩ := hp_range r; hj ▸ hq j,
    fun r => let ⟨j, hj⟩ := hp_range r; hj ▸ hq_dvd j, fun y => a₀ + ψ y, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hk'_le
  · intro hS_neU
    refine (Fintype.card_fin k) ▸ hk'_lt fun hH => hS_neU <| Set.eq_univ_of_forall fun a => by
      simpa only [H, mem_shiftAddSubgroup, add_sub_cancel] using
        (hH ▸ AddSubgroup.mem_top (a - a₀) : a - a₀ ∈ H)
  · exact fun _ _ hy => hψ_inj (add_left_cancel hy)
  · ext a
    have hmem : a - a₀ ∈ (H : Set (∀ j : Fin k, ZMod (q j))) ↔ a ∈ S := by
      simp only [SetLike.mem_coe, H, mem_shiftAddSubgroup, add_sub_cancel]
    simpa only [Set.mem_range, eq_sub_iff_add_eq', ← hψ_range] using hmem
  · intro x
    dsimp only
    rw [show (fun r : Fin k' => ∑ i : Fin m, x i r) = ∑ i : Fin m, x i from
      funext fun r => (Finset.sum_apply r Finset.univ x).symm, map_sum]
    funext j
    have ha₀j : ∑ _ : Fin m, a₀ j = a₀ j :=
      (zmodSumWNUAlg m (q j) (hq_dvd j)).op_idem (wnuOp m) (a₀ j)
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib, ha₀j]

/-- On a finite nonempty `IdemAlg (wnuSig m) α`, `minLinearCong A` is a congruence whose quotient is
isomorphic to a finite product of prime-field coordinatewise-sum algebras; moreover, if `A` is
nontrivial, special-WNU, binary-absorption-free, central-free, and admits no proper polynomially
complete quotient, then `minLinearCong A` is proper and every equivalence class has cardinality
strictly smaller than `Nat.card α`. -/
theorem minLinearCong_spec {m : ℕ} [NeZero m] {α : Type u} [Finite α] [Nonempty α]
    (A : IdemAlg (wnuSig m) α) :
    ∃ hlin : A.IsCong (minLinearCong A),
      (∃ (k : ℕ) (q : Fin k → ℕ) (_ : ∀ j, (q j).Prime)
        (e : Quotient hlin.setoid ≃ ∀ j : Fin k, ZMod (q j)),
        ∀ x : Fin m → Quotient hlin.setoid,
          e (hlin.quotAlg.op (wnuOp m) x) = fun j => ∑ r : Fin m, e (x r) j) ∧
      (A.IsSpecialWNUTerm (wnuTerm m) → 2 ≤ Nat.card α →
        A.IsBinAbsFree → A.IsCentralFree →
        (∀ (σ : SetRel α α) (hσ : A.IsCong σ), σ ≠ Set.univ → ¬ hσ.quotAlg.IsPolynomiallyComplete) →
        minLinearCong A ≠ Set.univ ∧
        ∀ a : α, Nat.card {b : α // (a, b) ∈ minLinearCong A} < Nat.card α) := by
  let hlin : A.IsCong (minLinearCong A) := isCong_minLinearCong A
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨hlin, ?_, fun hw hcard hBAF hCF hnoPC => ?_⟩
  · by_cases hex : ∃ (θ : SetRel α α) (hθ : A.IsCong θ), hθ.quotAlg.IsPrimeLinearWNU
    · obtain ⟨hm, r, p, hp, hdvd, emb, hemb_inj, hemb_op⟩ :=
        minLinearCong_embed_primeProduct A hlin hex
      have hS : (IdemAlg.pi fun s : Fin r => zmodSumWNUAlg m (p s) (hdvd s)).IsSubalg
          (Set.range emb) :=
        Set.image_univ ▸ (isSubalg_univ _).image emb fun {n} f x => by
          rcases f with ⟨rfl⟩
          exact hemb_op x
      obtain ⟨k, q, hq, _, φ, _, _, hφ_inj, hφ_range, hφ_op⟩ :=
        (primeProduct_subalg_equiv_and_hyperplane hm hp hdvd hS).1
          ⟨emb (Quotient.mk hlin.setoid a₀), Set.mem_range_self _⟩
      let e : Quotient hlin.setoid ≃ ∀ j : Fin k, ZMod (q j) :=
        (Equiv.ofInjective emb hemb_inj).trans
          ((Equiv.subtypeEquivRight fun _ => Set.ext_iff.mp hφ_range.symm _).trans
            (Equiv.ofInjective φ hφ_inj).symm)
      have he_eq (u : Quotient hlin.setoid) : φ (e u) = emb u :=
        Equiv.apply_ofInjective_symm hφ_inj ⟨emb u, hφ_range.symm.subset ⟨u, rfl⟩⟩
      refine ⟨k, q, hq, e, fun x => hφ_inj ?_⟩
      simp only [he_eq, hemb_op, hφ_op]
    · have huniv : minLinearCong A = Set.univ :=
        Set.eq_univ_of_forall fun _ => Set.mem_iInter₂.mpr fun θ hθ => (hex ⟨θ, hθ.1, hθ.2⟩).elim
      exact ⟨0, Fin.elim0, fun j => j.elim0,
        ⟨fun _ j => j.elim0, fun _ => Quotient.mk hlin.setoid a₀,
          fun q => Quotient.inductionOn q fun a =>
            Quotient.sound (Set.eq_univ_iff_forall.mp huniv (a₀, a)),
          fun _ => funext fun j => j.elim0⟩,
        fun _ => funext fun j => j.elim0⟩
  · have hne : minLinearCong A ≠ Set.univ := by
      rcases zhuk_four_types_of_specialWNU A hw hcard with
        ⟨B, h1, h2, hB⟩ | ⟨C, h1, h2, hC⟩ | ⟨σ, hσ, hσne, hPC⟩ | ⟨σ, hσ, hσne, hlinσ⟩
      · exact (hBAF B h1 h2 hB).elim
      · exact (hCF C h1 h2 hC).elim
      · exact (hnoPC σ hσ hσne hPC).elim
      · exact fun hU => hσne (Set.eq_univ_of_univ_subset (hU ▸ Set.iInter₂_subset σ ⟨hσ, hlinσ⟩))
    refine ⟨hne, fun a => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : α, (a, b) ∉ minLinearCong A := by
      by_contra! hall
      exact hne <| Set.eq_univ_of_forall fun p => hlin.1.trans (hlin.1.symm (hall p.1)) (hall p.2)
    exact Finite.card_subtype_lt hb

/-- Every critical relation `R` on a finite product of minimal prime-linear quotients of
`IdemAlg (wnuSig m)` algebras (with arbitrary, not necessarily finite, carriers `α : ι → Type v`)
is cut out by a single-prime affine equation `∑ i, f i (t i) = b` over `ZMod p` where each `f i`
is a surjective `wnuOp m`-homomorphism. -/
theorem isCriticalRel_minLinearQuot_hyperplane {m : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hlin : ∀ i, (A i).IsCong (minLinearCong (A i)))
    {R : Set (∀ i, Quotient (hlin i).setoid)}
    (hR : IsCriticalRel (fun i => (hlin i).quotAlg) R) :
    ∃ (p : ℕ) (_ : p.Prime)
      (f : ∀ i, Quotient (hlin i).setoid → ZMod p) (b : ZMod p),
      (∀ i, (∀ x : Fin m → Quotient (hlin i).setoid,
          f i ((hlin i).quotAlg.op (wnuOp m) x) = ∑ r : Fin m, f i (x r)) ∧
        Function.Surjective (f i)) ∧
      ∀ t : ∀ i, Quotient (hlin i).setoid, t ∈ R ↔ ∑ i : ι, f i (t i) = b := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨2, Nat.prime_two, isEmptyElim, 1, isEmptyElim, fun t => iff_of_false
      (fun ht => hR.2.1.2.1 (Set.eq_univ_of_forall fun u => Subsingleton.elim u t ▸ ht))
      (by
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        decide)⟩
  have : ∀ i, Nonempty (α i) := fun i => by_contra fun h =>
    hR.2.1.2.1 (Set.eq_univ_of_forall fun t => Quotient.inductionOn (t i) fun a => (h ⟨a⟩).elim)
  have hm : 2 ≤ m := by_contra fun hm1 => hR.2.2 i₀ <| Set.eq_univ_of_forall fun ⟨q₁, q₂⟩ _ =>
    Quotient.inductionOn₂ q₁ q₂ fun a b =>
      (Quotient.sound (Set.mem_iInter₂.mpr fun _ ⟨_, hm', _⟩ => (hm1 hm').elim) :
        Quotient.mk (hlin i₀).setoid a = Quotient.mk (hlin i₀).setoid b) ▸ Iff.rfl
  let S (i : ι) := {θ : SetRel (α i) (α i) // ∃ hθ : (A i).IsCong θ, hθ.quotAlg.IsPrimeLinearWNU}
  choose p hp _ emb hemb_inj hemb_op using fun i : ι => minLinearCong_embed (A i) (hlin i)
  let p' (s : Σ i, S i) : ℕ := p s.1 s.2
  let Φ (t : ∀ i, Quotient (hlin i).setoid) (s : Σ i, S i) : ZMod (p' s) := emb s.1 (t s.1) s.2
  have hΦ_op x : Φ ((IdemAlg.pi fun i => (hlin i).quotAlg).op (wnuOp m) x) = ∑ r, Φ (x r) :=
    funext fun s => (congrFun (hemb_op s.1 fun r => x r s.1) s.2).trans
      (Finset.sum_apply s Finset.univ fun r => Φ (x r)).symm
  obtain ⟨t₀, ht₀, _⟩ := hR.1 i₀ (Quotient.mk _ (Classical.arbitrary _))
  obtain ⟨q, hq, g, hR_iff⟩ := exists_primeFunctional_of_meetIrred hm p' (fun s => hp s.1 s.2)
    Φ (fun _ _ h => funext fun i => hemb_inj i (funext fun s => congrFun h ⟨i, s⟩)) hΦ_op hR.2.1 ht₀
  let G : (∀ s : Σ i, S i, ZMod (p' s)) →+ ZMod q := g.toAddMonoidHom.comp (primeBlockProj p' q)
  let f (i : ι) (y : Quotient (hlin i).setoid) : ZMod q := G (Φ (Function.update t₀ i y) - Φ t₀)
  have hiff t : t ∈ R ↔ ∑ i : ι, f i (t i) = 0 := by
    rw [hR_iff t, ← LinearMap.toAddMonoidHom_coe g,
      ← AddMonoidHom.comp_apply g.toAddMonoidHom (primeBlockProj p' q), ← map_sum]
    refine (congrArg (G · = 0) (funext fun ⟨i, s⟩ => Eq.symm <| by
      rw [Finset.sum_apply ⟨i, s⟩ Finset.univ (fun j => Φ (Function.update t₀ j (t j)) - Φ t₀),
        Fintype.sum_eq_single i fun j hji => by simp [Φ, Function.update_of_ne hji.symm]]
      simp only [Φ, Pi.sub_apply, Function.update_self])).to_iff
  have hf_op i x : f i ((hlin i).quotAlg.op (wnuOp m) x) = ∑ r : Fin m, f i (x r) := by
    rw [← map_sum]
    refine congrArg G (funext fun ⟨j, s⟩ => ?_)
    rcases eq_or_ne j i with rfl | hji
    · have ht₀s := (congrFun (hemb_op j _) s).symm.trans
        (congrArg (emb j · s) ((hlin j).quotAlg.op_idem (wnuOp m) (t₀ j)))
      simp only [Φ, Pi.sub_apply, Function.update_self, Finset.sum_apply, Finset.sum_sub_distrib,
        hemb_op, ht₀s]
    · simp only [Φ, Pi.sub_apply, Function.update_of_ne hji, sub_self, Finset.sum_apply,
        Finset.sum_const_zero]
  refine ⟨q, hq, f, 0, fun i => ⟨hf_op i, fun z => ?_⟩, hiff⟩
  obtain ⟨y, hy⟩ : ∃ y, f i y ≠ 0 := by
    by_contra! hf0
    refine hR.2.2 i <| Set.eq_univ_of_forall fun _ t => (hiff _).trans <|
      (congrArg (· = 0) (Finset.sum_congr rfl fun j _ => by
        rcases eq_or_ne j i with rfl | h
        · simp only [Function.update_self, hf0]
        · simp only [Function.update_of_ne h])).to_iff.trans (hiff _).symm
  have : Fact q.Prime := ⟨hq⟩
  let K := shiftAddSubgroup (r₀ := (0 : ZMod q))
    (maltsev_image_of_map_sum hm (hf_op i) (isSubalg_univ _))
    ⟨t₀ i, trivial, by simp only [f, Function.update_eq_self, sub_self, map_zero]⟩
  obtain ⟨w, _, hw⟩ := mem_shiftAddSubgroup.mp (K.nsmul_mem
    (mem_shiftAddSubgroup.mpr ⟨y, trivial, (zero_add _).symm⟩) (z * (f i y)⁻¹).val)
  exact ⟨w, by simpa only [zero_add, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc,
    inv_mul_cancel₀ hy, mul_one] using hw⟩

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Witness algebra `A₂ = ZMod 2 × Bool` over `wnuSig 3` combining ternary sum and ternary `and`. -/
private def prodZ2BoolAlg : IdemAlg (wnuSig 3) (ZMod 2 × Bool) :=
  (zmodSumWNUAlg 3 2 (by decide)).prod
    (wnuAlg 3 (fun x => x 0 && x 1 && x 2) fun b => by cases b <;> rfl)

/-- Non-rectangular binary critical relation on `prodZ2BoolAlg`: tuples with both `Bool` entries
`true` must agree in `ZMod 2`. -/
private def nonRectCritRel : Set (Fin 2 → ZMod 2 × Bool) :=
  {t | (t 0).2 = true ∧ (t 1).2 = true → (t 0).1 = (t 1).1}

private theorem isCong_fst_prodZ2BoolAlg :
    prodZ2BoolAlg.IsCong {p : (ZMod 2 × Bool) × (ZMod 2 × Bool) | p.1.1 = p.2.1} :=
  ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, by
    rintro _ ⟨rfl⟩ x hx
    change ∑ k : Fin 3, (x k).1.1 = ∑ k : Fin 3, (x k).2.1
    exact Finset.sum_congr rfl fun k _ => hx k⟩

private theorem minLinearCong_prodZ2BoolAlg :
    minLinearCong prodZ2BoolAlg = {p | p.1.1 = p.2.1} := by
  let θ₀ : SetRel (ZMod 2 × Bool) (ZMod 2 × Bool) := {p | p.1.1 = p.2.1}
  have hθ₀ : prodZ2BoolAlg.IsCong θ₀ := isCong_fst_prodZ2BoolAlg
  let e₀ : Quotient hθ₀.setoid ≃ ZMod 2 :=
    Equiv.ofBijective (Quotient.lift Prod.fst fun _ _ h => h)
      ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' => Quotient.sound h') h,
        fun z => ⟨Quotient.mk hθ₀.setoid (z, false), rfl⟩⟩
  refine Set.Subset.antisymm (Set.iInter₂_subset θ₀ ⟨hθ₀, by decide, 2, Nat.prime_two, e₀, fun x =>
    by
      choose a ha using fun k => Quotient.exists_rep (x k)
      have hx : x = fun k => Quotient.mk hθ₀.setoid (a k) := funext fun k => (ha k).symm
      rw [hx, hθ₀.quotAlg_op_mk]
      rfl⟩) ?_
  rintro ⟨⟨z₁, b₁⟩, ⟨z₂, b₂⟩⟩ hz
  dsimp only [Set.mem_ofPred_eq] at hz
  subst hz
  refine Set.mem_iInter₂.mpr fun θ ⟨hθ, _, p, _, e, he⟩ => ?_
  have hfb (b : Bool) : ((z₁, false), (z₁, b)) ∈ θ := by
    have hop := congrArg (Quotient.mk hθ.setoid)
      (show prodZ2BoolAlg.op (wnuOp 3) ![(z₁, false), (z₁, false), (z₁, b)] = (z₁, false) from
        Prod.ext (by
          change ∑ k : Fin 3, (![(z₁, false), (z₁, false), (z₁, b)] k).1 = z₁
          rw [show (fun k : Fin 3 => (![(z₁, false), (z₁, false), (z₁, b)] k).1) = fun _ => z₁ from
            funext fun | 0 | 1 | 2 => rfl]
          exact (zmodSumWNUAlg 3 2 (by decide)).op_idem (wnuOp 3) z₁)
          (by cases b <;> rfl))
    have hev := (congrArg e ((hθ.quotAlg_op_mk (wnuOp 3) _).trans hop)).symm.trans (he _)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hev
    have h2 : p ∣ 2 := primeLinear_dvd_sub_one e he
    have hadd : ∀ u : ZMod p, u + u = 0 := fun u => by
      rw [← two_nsmul, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff 2 p).mpr h2, zero_mul]
    rw [hadd, zero_add] at hev
    exact Quotient.exact (e.injective hev)
  exact hθ.1.trans (hθ.1.symm (hfb b₁)) (hfb b₂)

private theorem isCriticalRel_nonRectCritRel :
    IsCriticalRel (fun _ : Fin 2 => prodZ2BoolAlg) nonRectCritRel := by
  have hsub : (IdemAlg.pi fun _ : Fin 2 => prodZ2BoolAlg).IsSubalg nonRectCritRel := by
    rintro _ ⟨rfl⟩ x hx ⟨h0, h1⟩
    change ((x 0 0).2 && (x 1 0).2 && (x 2 0).2) = true at h0
    change ((x 0 1).2 && (x 1 1).2 && (x 2 1).2) = true at h1
    change ∑ k : Fin 3, (x k 0).1 = ∑ k : Fin 3, (x k 1).1
    simp only [Bool.and_eq_true] at h0 h1
    exact Finset.sum_congr rfl fun k _ => by
      fin_cases k
      · exact hx 0 ⟨h0.1.1, h1.1.1⟩
      · exact hx 1 ⟨h0.1.2, h1.1.2⟩
      · exact hx 2 ⟨h0.2, h1.2⟩
  let u01 : Fin 2 → ZMod 2 × Bool := ![(0, true), (1, true)]
  have hnot01 : u01 ∉ nonRectCritRel := fun h => absurd (h ⟨rfl, rfl⟩) (by decide)
  have hcover : ∀ T : Set (Fin 2 → ZMod 2 × Bool),
      (IdemAlg.pi fun _ : Fin 2 => prodZ2BoolAlg).IsSubalg T → nonRectCritRel ⊂ T → T = Set.univ :=
    fun T hT hRT => by
      obtain ⟨w, hwT, hwR⟩ := Set.nonempty_of_ssubset hRT
      have hflipMem : (IdemAlg.pi fun _ : Fin 2 => prodZ2BoolAlg).op (wnuOp 3)
          ![w, fun _ => (0, true), fun _ => (1, true)] ∈ T :=
        hT.op_mem (wnuOp 3) _ fun | 0 => hwT | 1 => hRT.1 fun _ => rfl | 2 => hRT.1 fun _ => rfl
      have hnot : (w 0).2 = true ∧ (w 1).2 = true ∧ (w 0).1 ≠ (w 1).1 := by
        simp only [nonRectCritRel, Set.mem_ofPred_eq, not_imp] at hwR
        exact ⟨hwR.1.1, hwR.1.2, hwR.2⟩
      refine Set.eq_univ_of_forall fun t => ?_
      by_cases ht : t ∈ nonRectCritRel
      · exact hRT.1 ht
      simp only [nonRectCritRel, Set.mem_ofPred_eq, not_imp] at ht
      by_cases htw : t = w
      · exact htw ▸ hwT
      refine (show t = _ from funext fun i => ?_) ▸ hflipMem
      have hpair : ∀ a b c d : ZMod 2, a ≠ b → c ≠ d → ¬ (c = a ∧ d = b) →
          c = a + 0 + 1 ∧ d = b + 0 + 1 := by decide
      have hp := hpair (w 0).1 (w 1).1 (t 0).1 (t 1).1 hnot.2.2 ht.2 fun ⟨h0, h1⟩ =>
        htw (funext fun | 0 => Prod.ext h0 (ht.1.1.trans hnot.1.symm)
                        | 1 => Prod.ext h1 (ht.1.2.trans hnot.2.1.symm))
      fin_cases i
      · exact Prod.ext
          (by simpa [prodZ2BoolAlg, zmodSumWNUAlg, addCommGroupWNUAlg, Fin.sum_univ_three]
            using hp.1)
          (by simpa [prodZ2BoolAlg, hnot.1] using ht.1.1)
      · exact Prod.ext
          (by simpa [prodZ2BoolAlg, zmodSumWNUAlg, addCommGroupWNUAlg, Fin.sum_univ_three]
            using hp.2)
          (by simpa [prodZ2BoolAlg, hnot.2.1] using ht.1.2)
  refine ⟨fun i a => by
      fin_cases i
      · exact ⟨![a, (0, false)], fun ⟨_, h⟩ => Bool.noConfusion h, rfl⟩
      · exact ⟨![(0, false), a], fun ⟨h, _⟩ => Bool.noConfusion h, rfl⟩,
    ⟨hsub, fun hU => hnot01 (hU ▸ trivial), fun S T hS hT hST => by_contra fun h => by
      have hSU := hcover S hS ⟨hST ▸ Set.inter_subset_left,
        fun hs => h (.inl (Set.Subset.antisymm (hST ▸ Set.inter_subset_left) hs))⟩
      have hTU := hcover T hT ⟨hST ▸ Set.inter_subset_right,
        fun ht => h (.inr (Set.Subset.antisymm (hST ▸ Set.inter_subset_right) ht))⟩
      rw [hSU, hTU, Set.univ_inter] at hST
      exact hnot01 (hST ▸ trivial)⟩, fun i hU => hnot01 <| ?_⟩
  fin_cases i
  · exact ((Set.eq_univ_iff_forall.mp hU ((0, true), (1, true))) u01).mpr fun _ => rfl
  · exact ((Set.eq_univ_iff_forall.mp hU ((1, true), (0, true))) u01).mpr fun _ => rfl

/-- Non-vacuity witness: `A₂ = ZMod 2 × Bool` admits a non-rectangular critical relation
`nonRectCritRel`, its linked component `C` at `(0, true)` fails `IsBinAbsFree` (witnessed by
`ZMod 2 × {false}`), and `minLinearCong A₂` has quotient `≃ ZMod 2`. -/
private example :
    let R₀ : SetRel (ZMod 2 × Bool) (∀ _ : {j : Fin 2 // j ≠ 0}, ZMod 2 × Bool) :=
      {p | ∃ t ∈ nonRectCritRel, t 0 = p.1 ∧ ∀ j, t j.val = p.2 j}
    let C : Set (ZMod 2 × Bool) := {x | ((0, true), x) ∈ linkedRel R₀}
    IsCriticalRel (fun _ : Fin 2 => prodZ2BoolAlg) nonRectCritRel ∧
      ¬ IsRectangularAt nonRectCritRel 0 ∧
      (∃ hC : prodZ2BoolAlg.IsSubalg C, ¬ hC.subtypeAlg.IsBinAbsFree) ∧
      ∃ (hlin : prodZ2BoolAlg.IsCong (minLinearCong prodZ2BoolAlg))
        (e : Quotient hlin.setoid ≃ ZMod 2),
        ∀ x : Fin 3 → Quotient hlin.setoid,
          e (hlin.quotAlg.op (wnuOp 3) x) = ∑ k : Fin 3, e (x k) := by
  intro R₀ C
  have hCuniv : C = Set.univ := Set.eq_univ_of_forall fun x =>
    ⟨1, (0, true), rfl, fun _ => (0, false),
      ⟨![(0, true), (0, false)], fun ⟨_, h⟩ => Bool.noConfusion h, rfl,
        fun ⟨j, hj⟩ => match j with | 0 => (hj rfl).elim | 1 => rfl⟩,
      ⟨![x, (0, false)], fun ⟨_, h⟩ => Bool.noConfusion h, rfl,
        fun ⟨j, hj⟩ => match j with | 0 => (hj rfl).elim | 1 => rfl⟩⟩
  have hC : prodZ2BoolAlg.IsSubalg C := hCuniv ▸ isSubalg_univ _
  have hnotBAF : ¬ hC.subtypeAlg.IsBinAbsFree := fun hBAF => by
    let B : Set C := {p | p.val.2 = false}
    refine hBAF B ⟨⟨(0, false), hCuniv ▸ trivial⟩, rfl⟩
      (fun hU => Bool.noConfusion (Set.eq_univ_iff_forall.mp hU ⟨(0, true), hCuniv ▸ trivial⟩))
      ⟨.func (wnuOp 3) ![.var 0, .var 0, .var 1], ?_, isSubalg_univ _, Set.subset_univ _, ?_⟩
    · rintro _ ⟨rfl⟩ x hx
      change ((x 0).val.2 && (x 1).val.2 && (x 2).val.2) = false
      rw [show (x 0).val.2 = false from hx 0]; rfl
    · intro x j _ hx
      change ((x 0).val.2 && (x 0).val.2 && (x 1).val.2) = false
      fin_cases j
      · rw [show (x 1).val.2 = false from hx 1 (by decide), Bool.and_false]
      · rw [show (x 0).val.2 = false from hx 0 (by decide)]; rfl
  have hlin : prodZ2BoolAlg.IsCong (minLinearCong prodZ2BoolAlg) :=
    minLinearCong_prodZ2BoolAlg ▸ isCong_fst_prodZ2BoolAlg
  let e : Quotient hlin.setoid ≃ ZMod 2 :=
    Equiv.ofBijective (Quotient.lift Prod.fst fun a b (h : (a, b) ∈ minLinearCong prodZ2BoolAlg) =>
        (Set.ext_iff.mp minLinearCong_prodZ2BoolAlg (a, b)).mp h)
      ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun a b h' =>
          Quotient.sound ((Set.ext_iff.mp minLinearCong_prodZ2BoolAlg (a, b)).mpr h')) h,
        fun z => ⟨Quotient.mk hlin.setoid (z, false), rfl⟩⟩
  refine ⟨isCriticalRel_nonRectCritRel, fun hrect => absurd (hrect
      ![(0, false), (0, true)] ![(0, false), (1, true)] (0, false) (0, true)
      (fun ⟨h, _⟩ => Bool.noConfusion h) (fun _ => rfl) (fun ⟨h, _⟩ => Bool.noConfusion h)
      ⟨rfl, rfl⟩) (by decide), ⟨hC, hnotBAF⟩, hlin, e, fun x => ?_⟩
  choose a ha using fun k => Quotient.exists_rep (x k)
  rw [show x = fun k => Quotient.mk hlin.setoid (a k) from funext fun k => (ha k).symm,
    hlin.quotAlg_op_mk]
  rfl

/-- Three-element rock-paper-scissors tournament operation on `Fin 3`. -/
private def rps (a b : Fin 3) : Fin 3 :=
  if a = b then a else if b = a + 1 then a else b

/-- Simple, `IsGoodPC` (hence BAF and CF), special-WNU algebra on `Fin 3` over `wnuSig 2` that is
not hereditarily absorption-free (its 2-element subalgebra `{0, 1}` is absorbed by `{0}`). -/
private def rpsAlg : IdemAlg (wnuSig 2) (Fin 3) :=
  wnuAlg 2 (fun x => rps (x 0) (x 1)) fun _ => ite_eq_left rfl

private theorem isAbsFree_rpsAlg : rpsAlg.IsAbsFree := by
  rintro B ⟨b₀, hb₀⟩ hBneU ⟨k, t, _, _, _, htabs⟩
  have hmem (t' : (wnuSig 2).toLanguage.Term (Fin k)) (a : Fin 3) :
      ∃ j : Fin k, rpsAlg.eval t' (Function.update (fun _ => a) j (a + 2)) = a + 2 := by
    have hsub (s : (wnuSig 2).toLanguage.Term (Fin k)) (v : Fin k → Fin 3)
        (hv : ∀ i, v i = a ∨ v i = a + 2) : rpsAlg.eval s v = a ∨ rpsAlg.eval s v = a + 2 := by
      induction s with
      | var i => exact hv i
      | @func _ f ts ih =>
        rcases f with ⟨rfl⟩
        change rps (rpsAlg.eval (ts 0) v) (rpsAlg.eval (ts 1) v) = a ∨
          rps (rpsAlg.eval (ts 0) v) (rpsAlg.eval (ts 1) v) = a + 2
        rcases ih 0 with h0 | h0 <;> rcases ih 1 with h1 | h1
        · exact .inl (by rw [h0, h1]; exact ite_eq_left rfl)
        · exact .inr (by rw [h0, h1]; fin_cases a <;> decide)
        · exact .inr (by rw [h0, h1]; fin_cases a <;> decide)
        · exact .inr (by rw [h0, h1]; exact ite_eq_left rfl)
    induction t' with
    | var i => exact ⟨i, by simp only [eval, FirstOrder.Language.Term.realize_var,
        Function.update_self]⟩
    | @func _ f ts ih =>
      rcases f with ⟨rfl⟩
      obtain ⟨j, hj⟩ := ih 0
      refine ⟨j, ?_⟩
      change rps (rpsAlg.eval (ts 0) _) (rpsAlg.eval (ts 1) _) = a + 2
      rw [hj]
      rcases hsub (ts 1) (Function.update (fun _ => a) j (a + 2)) (fun i => by
        by_cases h : i = j
        · exact .inr (by simp [h])
        · exact .inl (by simp [h])) with h1 | h1
      · rw [h1]; fin_cases a <;> decide
      · rw [h1]; exact ite_eq_left rfl
  have hstep {a : Fin 3} (ha : a ∈ B) : a + 2 ∈ B := by
    obtain ⟨j, hj⟩ := hmem t a
    exact hj ▸ htabs _ j (fun _ => trivial) fun i hi => by
      simpa only [Function.update_of_ne hi] using ha
  have h1 := hstep hb₀
  have h2 := hstep h1
  refine hBneU (Set.eq_univ_of_forall fun c => ?_)
  fin_cases b₀ <;> fin_cases c <;> first | exact hb₀ | exact h1 | exact h2

/-- Non-vacuity witness: `rpsAlg` on `Fin 3` is a nontrivial simple, binary-absorption-free,
central-free, special-WNU (hence `IsGoodPC`) algebra that is not hereditarily absorption-free. -/
private example :
    rpsAlg.IsSpecialWNUTerm (wnuTerm 2) ∧ rpsAlg.IsSimple ∧ rpsAlg.IsBinAbsFree ∧
      rpsAlg.IsCentralFree ∧ IsGoodPC rpsAlg ∧ ¬ rpsAlg.IsHereditarilyAbsFree := by
  have hspec : rpsAlg.IsSpecialWNUTerm (wnuTerm 2) :=
    ⟨⟨le_rfl, fun x y i j => by
        fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;> decide⟩,
      fun x y i => by fin_cases i <;> fin_cases x <;> fin_cases y <;> decide⟩
  have hsimp : rpsAlg.IsSimple := fun θ hθ => or_iff_not_imp_left.mpr fun hid => by
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.nonempty_of_ssubset <|
      Set.ssubset_iff_subset_ne.mpr ⟨fun ⟨_, _⟩ h => SetRel.mem_id.mp h ▸ hθ.1.refl _, Ne.symm hid⟩
    have hne' : a ≠ b := fun h => hne (SetRel.mem_id.mpr h)
    have hall : ∀ c : Fin 3, (c, a) ∈ θ := fun c =>
      if hca : c = a then hca ▸ hθ.1.refl a
      else if hcb : c = b then hcb ▸ hθ.1.symm hab
      else by
        have h1 : (rps a c, rps b c) ∈ θ :=
          hθ.2.op_mem (wnuOp 2) ![(a, b), (c, c)] fun | 0 => hab | 1 => hθ.1.refl c
        have htri : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y →
            (rps x z = z ∧ rps y z = y) ∨ (rps x z = x ∧ rps y z = z) := by decide
        rcases htri a b c hne' hca hcb with ⟨h1l, h1r⟩ | ⟨h1l, h1r⟩
        · rw [h1l, h1r] at h1; exact hθ.1.trans h1 (hθ.1.symm hab)
        · rw [h1l, h1r] at h1; exact hθ.1.symm h1
    exact Set.eq_univ_of_forall fun ⟨u, v⟩ => hθ.1.trans (hall u) (hθ.1.symm (hall v))
  have hBAF : rpsAlg.IsBinAbsFree := fun B h1 h2 ⟨t, ht⟩ => isAbsFree_rpsAlg B h1 h2 ⟨2, t, ht⟩
  have hCF : rpsAlg.IsCentralFree := fun C h1 h2 hC => isAbsFree_rpsAlg C h1 h2 hC.1
  have hgood : IsGoodPC rpsAlg :=
    (classify_simple_binAbs_centralFree rpsAlg hspec (by simp) hsimp hBAF hCF).resolve_right
      fun ⟨_, p, hp, e, he⟩ =>
        hp.ne_one (Nat.eq_one_of_dvd_one (primeLinear_dvd_sub_one e he))
  have hnotH : ¬ rpsAlg.IsHereditarilyAbsFree := fun hH => by
    let S : Set (Fin 3) := {0, 1}
    have hS : rpsAlg.IsSubalg S := by
      rintro _ ⟨rfl⟩ x hx
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
        change rps _ _ = 0 ∨ rps _ _ = 1 <;> rw [h0, h1] <;> decide
    refine hH S hS {⟨0, .inl rfl⟩} ⟨_, rfl⟩
      (fun hU => absurd (congrArg Subtype.val (Set.eq_univ_iff_forall.mp hU ⟨1, .inr rfl⟩))
        (by decide))
      ⟨2, wnuTerm 2, isSubalg_singleton _ _, isSubalg_univ _, Set.subset_univ _, fun x j _ hx => ?_⟩
    apply Subtype.ext
    change rps (x 0).val (x 1).val = 0
    fin_cases j
    · have hx1 : (x 1).val = 0 := congrArg Subtype.val (hx 1 (by decide))
      rcases (x 0).property with h0 | h0 <;> rw [h0, hx1] <;> decide
    · have hx0 : (x 0).val = 0 := congrArg Subtype.val (hx 0 (by decide))
      rcases (x 1).property with h1 | h1 <;> rw [hx0, h1] <;> decide
  exact ⟨hspec, hsimp, hBAF, hCF, hgood, hnotH⟩

/-- Non-vacuity witness: `ZMod 2` under ternary sum is hereditarily absorption-free (every proper
nonempty subset is a singleton, and `Set.univ` is absorption-free by
`isAbsFree_of_addCommGroup_sum`). -/
private example : (zmodSumWNUAlg 3 2 (by decide)).IsHereditarilyAbsFree := by
  intro S hS J ⟨⟨x₀, hx₀S⟩, hx₀J⟩ hJneU hJabs
  by_cases hSU : S = Set.univ
  · subst hSU
    refine isAbsFree_of_addCommGroup_sum (fun _ => rfl) (Subtype.val '' J)
      ⟨x₀, ⟨x₀, hx₀S⟩, hx₀J, rfl⟩ (fun hU => hJneU (Set.eq_univ_of_forall fun y => ?_))
      (hJabs.image_subtype hS)
    obtain ⟨z, hzJ, hzy⟩ := Set.eq_univ_iff_forall.mp hU y.val
    exact Subtype.ext hzy ▸ hzJ
  · refine hJneU (Set.eq_univ_of_forall fun ⟨y, hyS⟩ => ?_)
    have hxy : y = x₀ := by
      by_contra hne
      have h2 : ∀ a b c : ZMod 2, b ≠ a → c = a ∨ c = b := by decide
      exact hSU (Set.eq_univ_of_forall fun z => by
        rcases h2 x₀ y z hne with rfl | rfl <;> assumption)
    subst hxy
    exact hx₀J

/-- Multi-prime non-vacuity witness: on `ZMod 6` at `m = 7`, `minLinearCong` equals `SetRel.id`
(splitting into `ZMod 2 × ZMod 3`), while in `∀ j : Fin 2, ZMod (![2, 3] j)` the singleton
`{![0, 0]}` is a non-meet-irreducible subalgebra (`{a | a 0 = 0} ∩ {a | a 1 = 0}`). -/
private example :
    let A6 := zmodSumWNUAlg 7 6 (by decide)
    minLinearCong A6 = SetRel.id ∧
      let q : Fin 2 → ℕ := ![2, 3]
      let hdvd : ∀ j, q j ∣ 7 - 1 := fun j => by fin_cases j <;> decide
      let P := IdemAlg.pi fun j : Fin 2 => zmodSumWNUAlg 7 (q j) (hdvd j)
      let S₀ : Set (∀ j : Fin 2, ZMod (q j)) := {a | a 0 = 0 ∧ a 1 = 0}
      S₀.Nonempty ∧ P.IsSubalg S₀ ∧ ¬ P.IsMeetIrredSubalg S₀ := by
  intro A6
  have hker (p : ℕ) (hp : p.Prime) (hd : p ∣ 6) :
      minLinearCong A6 ⊆ {u | u.1.val % p = u.2.val % p} := by
    let θ : SetRel (ZMod 6) (ZMod 6) := {u | u.1.val % p = u.2.val % p}
    let f : ZMod 6 →+* ZMod p := ZMod.castHom hd (ZMod p)
    have hf_eq (a b : ZMod 6) : f a = f b ↔ (a, b) ∈ θ := by
      have : NeZero p := ⟨hp.ne_zero⟩
      simp only [f, θ, Set.mem_ofPred_eq]
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
      rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff']
    have hθ : A6.IsCong θ :=
      ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, by
        rintro _ ⟨rfl⟩ x hx
        exact (hf_eq _ _).mp <| (map_sum f _ _).trans <|
          (Finset.sum_congr rfl fun k _ => (hf_eq _ _).mpr (hx k)).trans (map_sum f _ _).symm⟩
    let e : Quotient hθ.setoid ≃ ZMod p :=
      Equiv.ofBijective (Quotient.lift f fun _ _ h => (hf_eq _ _).mpr h)
        ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' =>
            Quotient.sound ((hf_eq _ _).mp h')) h,
          fun z => ⟨Quotient.mk hθ.setoid (z.val : ZMod 6), by
            have : NeZero p := ⟨hp.ne_zero⟩
            change ZMod.castHom hd (ZMod p) (z.val : ZMod 6) = z
            rw [map_natCast, ZMod.natCast_zmod_val]⟩⟩
    exact Set.iInter₂_subset θ ⟨hθ, by decide, p, hp, e, fun x => by
      choose a ha using fun k => Quotient.exists_rep (x k)
      rw [show x = fun k => Quotient.mk hθ.setoid (a k) from funext fun k => (ha k).symm,
        hθ.quotAlg_op_mk]
      exact map_sum f a Finset.univ⟩
  refine ⟨Set.Subset.antisymm (fun ⟨a, b⟩ hab =>
      (by decide : ∀ x y : ZMod 6, x.val % 2 = y.val % 2 → x.val % 3 = y.val % 3 → x = y) a b
        (hker 2 Nat.prime_two (by decide) hab) (hker 3 Nat.prime_three (by decide) hab))
      (fun ⟨a, b⟩ h => SetRel.mem_id.mp h ▸ Set.mem_iInter₂.mpr fun _ ⟨hθ, _⟩ => hθ.1.refl a), ?_⟩
  let q : Fin 2 → ℕ := ![2, 3]
  let hdvd : ∀ j, q j ∣ 7 - 1 := fun j => by fin_cases j <;> decide
  let P := IdemAlg.pi fun j : Fin 2 => zmodSumWNUAlg 7 (q j) (hdvd j)
  let H0 : Set (∀ j : Fin 2, ZMod (q j)) := {a | a 0 = 0}
  let H1 : Set (∀ j : Fin 2, ZMod (q j)) := {a | a 1 = 0}
  have hH (i : Fin 2) : P.IsSubalg {a | a i = 0} := by
    rintro _ ⟨rfl⟩ x hx
    change ∑ k : Fin 7, x k i = 0
    exact Finset.sum_eq_zero fun k _ => hx k
  refine ⟨⟨fun _ => 0, rfl, rfl⟩, (hH 0).inter (hH 1), fun hmir => ?_⟩
  rcases hmir.2.2 H0 H1 (hH 0) (hH 1) rfl with h0 | h1
  · have hmem : (fun | 0 => (0 : ZMod 2) | 1 => (1 : ZMod 3) : ∀ j : Fin 2, ZMod (q j)) ∈
        {a : ∀ j : Fin 2, ZMod (q j) | a 0 = 0 ∧ a 1 = 0} := h0.symm ▸ (rfl : (0 : ZMod 2) = 0)
    exact absurd hmem.2 (by decide)
  · have hmem : (fun | 0 => (1 : ZMod 2) | 1 => (0 : ZMod 3) : ∀ j : Fin 2, ZMod (q j)) ∈
        {a : ∀ j : Fin 2, ZMod (q j) | a 0 = 0 ∧ a 1 = 0} := h1.symm ▸ (rfl : (0 : ZMod 3) = 0)
    exact absurd hmem.1 (by decide)

/-- Boundary witnesses: (1) at `m = 1`, `minLinearCong` equals `Set.univ` with a `k = 0` quotient;
(2) on `Empty`, `R = ∅` is critical and cut out by `∑ i : Empty, _ = 1` over `ZMod 2`;
(3) at `k = 0`, `∅` is a meet-irreducible subalgebra admitting no hyperplane (necessitating
`S.Nonempty`), while `Set.univ` is a nonempty subalgebra that is not meet-irreducible. -/
private example :
    (let A1 : IdemAlg (wnuSig 1) Bool := wnuAlg 1 (fun x => x 0) fun _ => rfl
     minLinearCong A1 = Set.univ ∧ ¬ A1.IsSpecialWNUTerm (wnuTerm 1)) ∧
    (let A : ∀ _ : Empty, IdemAlg (wnuSig 1) Empty := Empty.elim
     IsCriticalRel A (∅ : Set (∀ _ : Empty, Empty)) ∧
       ∀ t : ∀ _ : Empty, Empty, t ∈ (∅ : Set _) ↔ ∑ i : Empty, (i.elim : ZMod 2) = 1) ∧
    (let P := IdemAlg.pi fun j : Fin 0 => zmodSumWNUAlg 3 (Fin.elim0 j) j.elim0
     P.IsMeetIrredSubalg (∅ : Set _) ∧
       ¬ (∃ (p : ℕ) (_ : p.Prime) (c : ∀ j : Fin 0, Fin.elim0 j = p → ZMod p) (b : ZMod p),
           (∃ (j : Fin 0) (hj : Fin.elim0 j = p), c j hj ≠ 0) ∧
           ∀ a : ∀ j : Fin 0, ZMod (Fin.elim0 j),
             a ∈ (∅ : Set _) ↔
               ∑ j : Fin 0, (if hj : Fin.elim0 j = p then c j hj * (hj ▸ a j) else 0) = b) ∧
       (Set.univ : Set (∀ j : Fin 0, ZMod (Fin.elim0 j))).Nonempty ∧
       P.IsSubalg Set.univ ∧ ¬ P.IsMeetIrredSubalg Set.univ) := by
  have hsubE (A : IdemAlg (wnuSig 3) (∀ j : Fin 0, ZMod (Fin.elim0 j))) : A.IsSubalg ∅ := by
    rintro _ ⟨rfl⟩ _ hx; exact (hx 0).elim
  have hmir_empty {α : Type} [Subsingleton α] (a₀ : α) {sig : AlgSig} (A : IdemAlg sig α)
      (hE : A.IsSubalg ∅) : A.IsMeetIrredSubalg ∅ :=
    ⟨hE, fun hU => Set.notMem_empty a₀ (hU ▸ trivial), fun S T _ _ hST => by
      by_cases hS : a₀ ∈ S
      · exact .inr (Set.ext fun x => ⟨False.elim, fun hx =>
          Set.notMem_empty a₀ ((Set.ext_iff.mp hST a₀).mpr ⟨hS, Subsingleton.elim x a₀ ▸ hx⟩)⟩)
      · exact .inl (Set.ext fun x => ⟨False.elim, fun hx => hS (Subsingleton.elim x a₀ ▸ hx)⟩)⟩
  refine ⟨⟨Set.eq_univ_of_forall fun _ => Set.mem_iInter₂.mpr fun _ ⟨_, hm, _⟩ => absurd hm
      (by decide), fun h => absurd h.1.1 (by decide)⟩,
    ⟨⟨isEmptyElim, hmir_empty Empty.elim _ (by rintro _ ⟨rfl⟩ _ hx; exact (hx 0).elim),
        isEmptyElim⟩,
      fun _ => by simp only [Set.mem_empty_iff_false, Finset.univ_eq_empty, Finset.sum_empty,
        show (0 : ZMod 2) ≠ 1 by decide]⟩,
    hmir_empty (fun j => j.elim0) _ (hsubE _), fun ⟨_, _, _, _, ⟨j, _, _⟩, _⟩ => j.elim0,
    ⟨fun j => j.elim0, trivial⟩, isSubalg_univ _, fun h => h.2.1 rfl⟩

end Cslib.Logic.Polymorphism.IdemAlg
