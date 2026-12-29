/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.PCLinear
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
import CslibFrontier.Logics.Polymorphism.PCLinear.HomCollapse
import Mathlib.Tactic.FinCases

/-!
# Congruence Bridges and Critical-Relation Dichotomy for PC / Prime-Linear Quotients

This module establishes two structural classification theorems for `IdemAlg (wnuSig m)` relations
whose congruence quotients are admissible polynomially complete (`IsGoodPC`) or prime-linear WNU
(`IsPrimeLinearWNU`), building on `CslibFrontier.Logics.Polymorphism.Critical`,
`CslibFrontier.Logics.Polymorphism.Bridge`, and `CslibFrontier.Logics.Polymorphism.PCLinear`:

1. **Polynomially complete congruence bridges** (`isCongBridge_isGoodPC_iff`): a relation
   `δ : SetRel (α × α) (β × β)` is a congruence bridge between `(A, σ₁)` and `(B, σ₂)` whose
   quotients both satisfy `IsGoodPC` if and only if there is a `wnuSig m` algebra isomorphism
   `e : Quotient hσ₁.setoid ≃ Quotient hσ₂.setoid` such that `δ` is either the exact direct
   graph pairing `((a₁, a₂), (b₁, b₂)) ∈ δ ↔ e [a₁] = [b₁] ∧ e [a₂] = [b₂]` or the exact swapped
   graph pairing `e [a₁] = [b₂] ∧ e [a₂] = [b₁]`.
2. **Critical-relation dichotomy** (`isCriticalRel_pc_or_primeLinear_hyperplane`): every critical
   relation `R ⊆ ∀ i, α i` over a finite index type `ι` whose coordinate relations `conAt R i` are
   congruences with every quotient satisfying `IsGoodPC` or `IsPrimeLinearWNU` is either:
   - a binary isomorphism graph on exactly two distinct `IsGoodPC` coordinates `i₀ ≠ j₀` covering
     all of `ι` (`∀ k, k = i₀ ∨ k = j₀`), or
   - the exact solution set of a single affine hyperplane
     `∑ i, c i * e i [t i] = b` over `ZMod q` for a single prime `q`, with all `c i ≠ 0` and
     every quotient transported to coordinatewise sum on `ZMod q` via `e i`.

Neither theorem requires `IsRectangularAt` (congruence status `hσ` is passed directly) or
`Finite (α i)` (quotient finiteness is derived from `IsGoodPC` or from the bijection to `ZMod p`
for prime `p`). External callers working with finite nontrivial simple, binary-absorption-free,
central-free, special-WNU quotients supply the dichotomy hypothesis `hclass` via the exported
`zhuk_four_types_of_specialWNU` in `CslibFrontier.Logics.Polymorphism.FourTypes` (eliminating the
binary-absorbing and central branches, collapsing the proper congruence to `SetRel.id` via
`IsSimple`, and transporting `IsPolynomiallyComplete` via `IsPolynomiallyComplete.of_equiv` or
`IsPrimeLinearWNU` back along `Quotient.mk`).

## Boundary behavior

* **Empty index (`IsEmpty ι`):** the unique critical relation is `R = ∅` (since `∀ i, α i` is a
  subsingleton and `R ≠ Set.univ`, while `wnuSig m` has no nullary symbols), which satisfies the
  prime-linear hyperplane branch with `q = 2`, `e = isEmptyElim`, `c = isEmptyElim`, and `b = 1`
  (because `0 ≠ 1` in `ZMod 2`). This also holds when `m = 1`.
* **Arity `m = 1`:** `IsGoodPC` is uninhabited (nontrivial algebras over `wnuSig 1` are not
  polynomially complete) and `IsPrimeLinearWNU` is uninhabited (it requires `2 ≤ m`). Hence
  `isCongBridge_isGoodPC_iff` holds vacuously at `m = 1`, and
  `isCriticalRel_pc_or_primeLinear_hyperplane` admits only `IsEmpty ι` with `R = ∅`, `q = 2`,
  `b = 1`.
* **Singleton index (`Fintype.card ι = 1`):** `IsSubdirectPi R` forces `R = Set.univ`,
  contradicting `R ≠ Set.univ`, so no critical relation exists on a one-element index type.
* **Empty carrier with `Nonempty ι`:** if `α i` is empty, then `conAt R i = Set.univ` vacuously,
  contradicting `IsCriticalRel`.

## Provenance

This is an independent formulation motivated by congruence-bridge classification and the
critical-relation dichotomy in Zhuk's finite-domain CSP dichotomy proof. Only
[Barto and Kozik][BartoKozik2012], [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981] are cited here as background universal-algebraic
and polymorphism context; no unverified Zhuk bibliography key or uninspected section/theorem/page
locator is claimed.

## Main definitions

No new public definitions; all algebraic predicates (`IsGoodPC`, `IsPrimeLinearWNU`, `IsCong`,
`IsCongBridge`, `IsCriticalRel`, `conAt`, `wnuSig`, `wnuOp`) are reused from the imported modules.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isCongBridge_isGoodPC_iff`: exact direct-or-swapped
  isomorphism-graph characterization of congruence bridges between `IsGoodPC` quotients.
* `Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_pc_or_primeLinear_hyperplane`: every critical
  relation with `IsGoodPC` or `IsPrimeLinearWNU` coordinate congruence quotients is either a
  binary `IsGoodPC` isomorphism graph on two coordinates or a single-prime affine hyperplane with
  all coefficients nonzero.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

universe u v

/-! ### Internal transport and bridge-classification helpers -/

/-- Transport an idempotent algebra `A` along a carrier equivalence `e : α ≃ β` (used to lift
heterogeneous quotient carriers into `Type (max u v)` via `Equiv.ulift`). -/
private def equivAlg {sig : AlgSig} {α β : Type*} (A : IdemAlg sig α) (e : α ≃ β) :
    IdemAlg sig β where
  op f x := e (A.op f (e.symm ∘ x))
  op_idem f b := (congrArg e (A.op_idem f (e.symm b))).trans (e.apply_symm_apply b)

/-- For an equality-congruence bridge `δ` between two `IsGoodPC` algebras in a common universe,
the left `(0, 1)` projection is surjective onto `γ₁ × γ₁` and at least one of the cross
projections `(0, 2)` or `(0, 3)` is contained in the graph of a `wnuSig m` algebra isomorphism
`e : γ₁ ≃ γ₂`. -/
private theorem isCongBridge_id_isGoodPC_exists_cross_iso {m : ℕ} [NeZero m]
    {γ₁ γ₂ : Type u} {C₁ : IdemAlg (wnuSig m) γ₁} {C₂ : IdemAlg (wnuSig m) γ₂}
    (h₁ : IsGoodPC C₁) (h₂ : IsGoodPC C₂)
    {δ : SetRel (γ₁ × γ₁) (γ₂ × γ₂)} (hδ : IsCongBridge C₁ C₂ SetRel.id SetRel.id δ) :
    (∀ x₁ x₂ : γ₁, ∃ y₁ y₂ : γ₂, ((x₁, x₂), (y₁, y₂)) ∈ δ) ∧
    ∃ e : γ₁ ≃ γ₂,
      (∀ x : Fin m → γ₁, e (C₁.op (wnuOp m) x) = C₂.op (wnuOp m) (e ∘ x)) ∧
      ((∀ x₁ x₂ y₁ y₂, ((x₁, x₂), (y₁, y₂)) ∈ δ → y₁ = e x₁) ∨
       (∀ x₁ x₂ y₁ y₂, ((x₁, x₂), (y₁, y₂)) ∈ δ → y₂ = e x₁)) := by
  let α : Fin 4 → Type u := fun | 0 | 1 => γ₁ | 2 | 3 => γ₂
  let A : ∀ i : Fin 4, IdemAlg (wnuSig m) (α i) := fun | 0 | 1 => C₁ | 2 | 3 => C₂
  have : ∀ i : Fin 4, Finite (α i) := fun | 0 | 1 => h₁.1 | 2 | 3 => h₂.1
  let mkT (a₁ a₂ : γ₁) (b₁ b₂ : γ₂) : ∀ i, α i := fun | 0 => a₁ | 1 => a₂ | 2 => b₁ | 3 => b₂
  let R : Set (∀ i : Fin 4, α i) := {t | ((t 0, t 1), (t 2, t 3)) ∈ δ}
  have hpc : ∀ i, (A i).IsPolynomiallyComplete := fun | 0 | 1 => h₁.2.2.1 | 2 | 3 => h₂.2.2.1
  have hsub (i : Fin 4) (a : α i) : ∃ t ∈ R, t i = a := match i with
    | 0 | 1 => let ⟨b, hb⟩ := hδ.diag_left a; ⟨mkT a a b b, hb, rfl⟩
    | 2 | 3 => let ⟨c, hc⟩ := hδ.diag_right a; ⟨mkT c c a a, hc, rfl⟩
  obtain ⟨hR_iff, hpair⟩ := subdirect_pc_primeLinear_decomp A
    (fun | 0 | 1 => .inl h₁.2.2 | 2 | 3 => .inl h₂.2.2)
    (fun _ f x hx => hδ.isSubalg _ f (fun k => ((x k 0, x k 1), (x k 2, x k 3))) hx) hsub
  have h01 (x₁ x₂ : γ₁) : ∃ y₁ y₂ : γ₂, ((x₁, x₂), (y₁, y₂)) ∈ δ :=
    (hpair 0 1 h₁.2.2.1 h₁.2.2.1).elim
      (fun h => let ⟨u, hu, h0, h1⟩ := h x₁ x₂; ⟨u 2, u 3, h0 ▸ h1 ▸ hu⟩)
      fun ⟨e, _, he⟩ =>
        let ⟨a₁, a₂, b₁, b₂, hmem, hne⟩ := hδ.nontrivial
        let ⟨b, hb⟩ := hδ.diag_left a₁
        absurd ((he (mkT a₁ a₂ b₁ b₂) hmem).trans (he (mkT a₁ a₁ b b) hb).symm).symm hne
  refine ⟨h01, (hpair 0 2 h₁.2.2.1 h₂.2.2.1).elim (fun h02 => (hpair 0 3 h₁.2.2.1 h₂.2.2.1).elim
    (fun h03 => False.elim ?_)
    fun ⟨e, he, h⟩ => ⟨e, he, .inr fun x₁ x₂ y₁ y₂ hm => h (mkT x₁ x₂ y₁ y₂) hm⟩)
    fun ⟨e, he, h⟩ => ⟨e, he, .inl fun x₁ x₂ y₁ y₂ hm => h (mkT x₁ x₂ y₁ y₂) hm⟩⟩
  obtain ⟨⟨a₁, a₂, ha⟩, ⟨b₀⟩⟩ := And.intro h₁.2.1 h₂.2.1.to_nonempty
  obtain ⟨⟨y₁, y₂, hy01⟩, ⟨c, hc⟩⟩ := And.intro (h01 a₁ a₂) (hδ.diag_right b₀)
  let hsw (u : ∀ i, α i) := mkT (u 1) (u 0) (u 3) (u 2)
  obtain ⟨u02, hu02, _, _⟩ := h02 a₁ b₀
  obtain ⟨u03, hu03, _, _⟩ := h03 a₁ b₀
  obtain ⟨u12, hu12, _, _⟩ := h03 a₂ b₀
  obtain ⟨u13, hu13, _, _⟩ := h02 a₂ b₀
  exact ha <| (hδ.mem_iff a₁ a₂ b₀ b₀ <| (hR_iff (mkT a₁ a₂ b₀ b₀)).mpr ⟨fun i j _ _ => by
      fin_cases i <;> fin_cases j <;> first
        | exact ⟨mkT a₁ a₂ y₁ y₂, hy01, rfl, rfl⟩
        | exact ⟨mkT c c b₀ b₀, hc, rfl, rfl⟩
        | exact ⟨u02, hu02, by assumption, by assumption⟩
        | exact ⟨u03, hu03, by assumption, by assumption⟩
        | exact ⟨hsw u12, hδ.swap _ _ _ _ hu12, by assumption, by assumption⟩
        | exact ⟨hsw u13, hδ.swap _ _ _ _ hu13, by assumption, by assumption⟩,
    let ⟨v, hv, _⟩ := hsub 0 a₁
    ⟨v, hv, fun i hi => absurd (hpc i) hi.not_isPolynomiallyComplete⟩⟩).mpr rfl

/-- Forward direction of `isCongBridge_isGoodPC_iff`: lift both `IsGoodPC` quotients into
`Type (max u v)`, apply `isCongBridge_id_isGoodPC_exists_cross_iso`, and upgrade the single
cross-pair graph containment to the exact direct or swapped characterization. -/
private theorem isCongBridge_isGoodPC_fwd
    {m : ℕ} [NeZero m] {α : Type u} {β : Type v}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    (h₁ : IsGoodPC hσ₁.quotAlg) (h₂ : IsGoodPC hσ₂.quotAlg)
    {δ : SetRel (α × α) (β × β)} (hδ : IsCongBridge A B σ₁ σ₂ δ) :
    ∃ e : Quotient hσ₁.setoid ≃ Quotient hσ₂.setoid,
      (∀ x : Fin m → Quotient hσ₁.setoid,
        e (hσ₁.quotAlg.op (wnuOp m) x) = hσ₂.quotAlg.op (wnuOp m) (e ∘ x)) ∧
      ((∀ (a₁ a₂ : α) (b₁ b₂ : β), ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
          e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid b₁ ∧
          e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid b₂) ∨
       (∀ (a₁ a₂ : α) (b₁ b₂ : β), ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
          e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid b₂ ∧
          e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid b₁)) := by
  let u₁ : Quotient hσ₁.setoid ≃ ULift.{v} (Quotient hσ₁.setoid) := Equiv.ulift.symm
  let u₂ : Quotient hσ₂.setoid ≃ ULift.{u} (Quotient hσ₂.setoid) := Equiv.ulift.symm
  let f₁ (a : α) := u₁ (Quotient.mk hσ₁.setoid a)
  let f₂ (b : β) := u₂ (Quotient.mk hσ₂.setoid b)
  let δ' : SetRel (ULift.{v} _ × ULift.{v} _) (ULift.{u} _ × ULift.{u} _) := {p | ∃ a₁ a₂ b₁ b₂,
    f₁ a₁ = p.1.1 ∧ f₁ a₂ = p.1.2 ∧ f₂ b₁ = p.2.1 ∧ f₂ b₂ = p.2.2 ∧ ((a₁, a₂), (b₁, b₂)) ∈ δ}
  have hiff a₁ a₂ b₁ b₂ : ((a₁, a₂), (b₁, b₂)) ∈ δ ↔ ((f₁ a₁, f₁ a₂), (f₂ b₁, f₂ b₂)) ∈ δ' :=
    ⟨fun h => ⟨a₁, a₂, b₁, b₂, rfl, rfl, rfl, rfl, h⟩, fun ⟨_, _, _, _, h1, h2, h3, h4, h⟩ =>
      hδ.saturated _ _ _ _ _ _ _ _ h (Quotient.exact (u₁.injective h1))
        (Quotient.exact (u₁.injective h2)) (Quotient.exact (u₂.injective h3))
        (Quotient.exact (u₂.injective h4))⟩
  have hδ' := (IsCongBridge.iff_of_ker (C₁ := equivAlg hσ₁.quotAlg u₁)
    (C₂ := equivAlg hσ₂.quotAlg u₂) f₁ f₂ (fun g x => congrArg u₁ (hσ₁.quotAlg_op_mk g x).symm)
    (fun g x => congrArg u₂ (hσ₂.quotAlg_op_mk g x).symm)
    (u₁.surjective.comp Quotient.mk_surjective) (u₂.surjective.comp Quotient.mk_surjective)
    (fun _ _ => u₁.apply_eq_iff_eq.trans Quotient.eq)
    (fun _ _ => u₂.apply_eq_iff_eq.trans Quotient.eq) hiff).mp hδ
  obtain ⟨h01, e', he', hcross⟩ := isCongBridge_id_isGoodPC_exists_cross_iso
    (h₁.of_equiv u₁ fun _ => rfl) (h₂.of_equiv u₂ fun _ => rfl) hδ'
  let e : Quotient hσ₁.setoid ≃ Quotient hσ₂.setoid := (u₁.trans e').trans u₂.symm
  refine ⟨e, fun x => (congrArg u₂.symm (he' (u₁ ∘ x))).trans (u₂.symm_apply_apply _), ?_⟩
  have of_dir (s : Bool) (hs : ∀ x₁ x₂ y₁ y₂, ((x₁, x₂), (y₁, y₂)) ∈ δ' → cond s y₂ y₁ = e' x₁)
      a₁ a₂ b₁ b₂ : ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
        e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid (cond s b₂ b₁) ∧
        e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid (cond s b₁ b₂) :=
    (hiff a₁ a₂ b₁ b₂).trans ⟨fun h => by
        cases s <;> exact ⟨u₂.symm_apply_eq.mpr (hs _ _ _ _ h).symm,
          u₂.symm_apply_eq.mpr (hs _ _ _ _ (hδ'.swap _ _ _ _ h)).symm⟩,
      fun ⟨h1, h2⟩ => by
        obtain ⟨z₁, z₂, hz⟩ := h01 (f₁ a₁) (f₁ a₂)
        cases s <;> refine hδ'.saturated _ _ _ _ _ _ _ _ hz rfl rfl ?_ ?_ <;> first
          | exact (hs _ _ _ _ hz).trans (u₂.symm_apply_eq.mp h1)
          | exact (hs _ _ _ _ (hδ'.swap _ _ _ _ hz)).trans (u₂.symm_apply_eq.mp h2)⟩
  exact hcross.imp (of_dir false) (of_dir true)

/-- Reverse direction of `isCongBridge_isGoodPC_iff`: any direct or swapped graph pairing induced
by a `wnuSig m` isomorphism between nontrivial congruence quotients is a congruence bridge. -/
private theorem isCongBridge_isGoodPC_bwd
    {m : ℕ} [NeZero m] {α : Type u} {β : Type v}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    (hnt₁ : Nontrivial (Quotient hσ₁.setoid))
    {δ : SetRel (α × α) (β × β)}
    (e : Quotient hσ₁.setoid ≃ Quotient hσ₂.setoid)
    (he : ∀ x : Fin m → Quotient hσ₁.setoid,
      e (hσ₁.quotAlg.op (wnuOp m) x) = hσ₂.quotAlg.op (wnuOp m) (e ∘ x))
    (hiff :
      (∀ (a₁ a₂ : α) (b₁ b₂ : β), ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
          e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid b₁ ∧
          e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid b₂) ∨
       (∀ (a₁ a₂ : α) (b₁ b₂ : β), ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
          e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid b₂ ∧
          e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid b₁)) :
    IsCongBridge A B σ₁ σ₂ δ :=
  let of_dir (s : Bool)
      (hmem : ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
        e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid (cond s b₂ b₁) ∧
        e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid (cond s b₁ b₂)) :=
    (IsCongBridge.iff_quot hσ₁ hσ₂
      (δ' := {p | e p.1.1 = cond s p.2.2 p.2.1 ∧ e p.1.2 = cond s p.2.1 p.2.2})
      fun a₁ a₂ b₁ b₂ => by cases s <;> exact hmem a₁ a₂ b₁ b₂).mpr
      { isSubalg := by
          rintro _ ⟨rfl⟩ _ hx
          cases s <;> exact ⟨(he _).trans (congrArg _ (funext fun i => (hx i).1)),
            (he _).trans (congrArg _ (funext fun i => (hx i).2))⟩
        saturated := fun _ _ _ _ _ _ _ _ h h1 h2 h3 h4 => SetRel.mem_id.mp h1 ▸
          SetRel.mem_id.mp h2 ▸ SetRel.mem_id.mp h3 ▸ SetRel.mem_id.mp h4 ▸ h
        mem_iff := fun _ _ _ _ ⟨h1, h2⟩ => by
          simp only [SetRel.mem_id, ← e.apply_eq_iff_eq, h1, h2]
          cases s <;> [exact Iff.rfl; exact eq_comm]
        diag_left := fun a => ⟨e a, by cases s <;> exact ⟨rfl, rfl⟩⟩
        diag_right := fun b =>
          ⟨e.symm b, by cases s <;> exact ⟨e.apply_symm_apply b, e.apply_symm_apply b⟩⟩
        swap := fun _ _ _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩
        nontrivial := let ⟨q₁, q₂, hne⟩ := hnt₁
          ⟨q₁, q₂, cond s (e q₂) (e q₁), cond s (e q₁) (e q₂),
            by cases s <;> exact ⟨rfl, rfl⟩, hne⟩ }
  hiff.elim (of_dir false) (of_dir true)

/-! ### Internal meet-irreducibility and critical-relation helpers -/

/-- Masked congruence closure of `R ⊆ ∀ i, α i`, obtained by specializing `relClose` to
`conAt R i` on coordinates satisfying `P i` and `Set.univ` elsewhere. -/
private noncomputable def maskClose {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (R : Set (∀ i, α i)) (P : ι → Prop) : Set (∀ i, α i) :=
  open Classical in relClose R fun i => if P i then conAt R i else Set.univ

private theorem mem_maskClose {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    {R : Set (∀ i, α i)} {P : ι → Prop} {t : ∀ i, α i} :
    t ∈ maskClose R P ↔ ∃ v ∈ R, ∀ i : ι, P i → (v i, t i) ∈ conAt R i :=
  ⟨fun ⟨v, hvR, hv⟩ => ⟨v, hvR, fun i hi => by simpa only [hi, ↓reduceIte] using hv i⟩,
    fun ⟨v, hvR, hv⟩ => ⟨v, hvR, fun i => by
      dsimp only
      split_ifs with hi
      · exact hv i hi
      · exact trivial⟩⟩

/-- If a critical relation `R` contains the intersection of finitely many masked congruence
closures `maskClose R (P k)` (`k ∈ s`), then some mask `P k` covers every coordinate `i : ι`
(since any omitted coordinate would be inessential). -/
private theorem isCriticalRel_exists_forall_mask {sig : AlgSig} {ι : Type u} [DecidableEq ι]
    {α : ι → Type v} {κ : Type*} {A : ∀ i, IdemAlg sig (α i)} {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) (hσ : ∀ i, (A i).IsCong (conAt R i))
    (s : Finset κ) (P : κ → ι → Prop)
    (hsub : ∀ t, (∀ k ∈ s, t ∈ maskClose R (P k)) → t ∈ R) :
    ∃ k ∈ s, ∀ i, P k i := by
  obtain ⟨k, hks, heq⟩ := hR.2.1.exists_mem_finset_eq s (fun k => maskClose R (P k))
    (fun k _ => isSubalg_relClose hR.2.1.1 fun i => by
      split_ifs
      · exact (hσ i).2
      · exact isSubalg_univ _)
    fun t => ⟨fun ht k _ => subset_relClose
      (fun i a => by
        split_ifs
        · exact (hσ i).1.refl a
        · exact trivial) ht, hsub t⟩
  refine ⟨k, hks, fun i => by_contra fun hi => hR.2.2 i <|
    Set.eq_univ_iff_forall.mpr fun ⟨a, b⟩ t => ?_⟩
  have hupd (x y : α i) : Function.update t i x ∈ R → Function.update t i y ∈ R := by
    rw [heq, mem_maskClose]
    rintro ⟨v, hvR, hv⟩
    refine mem_maskClose.mpr ⟨v, hvR, fun j hj => ?_⟩
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simpa only [Function.update_of_ne hji] using hv j hj
  exact ⟨hupd a b, hupd b a⟩

/-- A critical relation `R` with all coordinate congruence quotients `IsGoodPC` or
`IsPrimeLinearWNU` either sits on at most two `IsGoodPC` coordinates `i₀, j₀` (whose quotient
projection is full or the graph of a `wnuSig m` isomorphism) or has every coordinate quotient
`IsPrimeLinearWNU`. -/
private theorem isCriticalRel_pcPair_or_all_primeLinear
    {m : ℕ} [NeZero m] {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i)) {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) (hσ : ∀ i, (A i).IsCong (conAt R i))
    (hclass : ∀ i, IsGoodPC (hσ i).quotAlg ∨ (hσ i).quotAlg.IsPrimeLinearWNU) :
    (∃ i₀ j₀ : ι,
      IsGoodPC (hσ i₀).quotAlg ∧ IsGoodPC (hσ j₀).quotAlg ∧ (∀ k : ι, k = i₀ ∨ k = j₀) ∧
      ((∀ (a : Quotient (hσ i₀).setoid) (b : Quotient (hσ j₀).setoid),
          ∃ u ∈ R, Quotient.mk (hσ i₀).setoid (u i₀) = a ∧
            Quotient.mk (hσ j₀).setoid (u j₀) = b) ∨
        ∃ e : Quotient (hσ i₀).setoid ≃ Quotient (hσ j₀).setoid,
          (∀ x : Fin m → Quotient (hσ i₀).setoid,
            e ((hσ i₀).quotAlg.op (wnuOp m) x) = (hσ j₀).quotAlg.op (wnuOp m) (e ∘ x)) ∧
          ∀ u ∈ R, Quotient.mk (hσ j₀).setoid (u j₀) =
            e (Quotient.mk (hσ i₀).setoid (u i₀)))) ∨
    ∀ i : ι, (hσ i).quotAlg.IsPrimeLinearWNU := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have (i : ι) : Finite (Quotient (hσ i).setoid) := match hclass i with
    | .inl h => h.1
    | .inr ⟨_, p, hp, e, _⟩ => let _ : NeZero p := ⟨hp.ne_zero⟩; Finite.of_equiv (ZMod p) e.symm
  let mk (t : ∀ i, α i) (i : ι) : Quotient (hσ i).setoid := Quotient.mk (hσ i).setoid (t i)
  have hR'subd (i : ι) (q : Quotient (hσ i).setoid) : ∃ u ∈ mk '' R, u i = q := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨t, htR, rfl⟩ := hR.1 i a
    exact ⟨mk t, ⟨t, htR, rfl⟩, rfl⟩
  obtain ⟨hmem_iff, hpair_or_iso⟩ := subdirect_pc_primeLinear_decomp (fun i => (hσ i).quotAlg)
    (fun i => (hclass i).imp (fun h => h.2.2) id) (isSubalg_image_quotMk hσ hR.2.1.1) hR'subd
  let s : Finset (Option (ι × ι)) := insert none
    ((Finset.univ.filter fun p : ι × ι =>
      (hσ p.1).quotAlg.IsPolynomiallyComplete ∧ (hσ p.2).quotAlg.IsPolynomiallyComplete).image
      some)
  let P : Option (ι × ι) → ι → Prop
    | none => fun i => (hσ i).quotAlg.IsPrimeLinearWNU
    | some p => fun i => i = p.1 ∨ i = p.2
  obtain ⟨k, hk, hcov⟩ := isCriticalRel_exists_forall_mask hR hσ s P fun t ht =>
    (mem_image_quotMk_conAt_iff hσ t).mp <| (hmem_iff (mk t)).mpr ⟨fun i j hi hj => by
        obtain ⟨v, hvR, hv⟩ := mem_maskClose.mp <| ht (some (i, j)) <| Finset.mem_insert_of_mem <|
          Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, rfl⟩
        exact ⟨mk v, ⟨v, hvR, rfl⟩, Quotient.sound (hv i (.inl rfl)),
          Quotient.sound (hv j (.inr rfl))⟩,
      let ⟨v, hvR, hv⟩ := mem_maskClose.mp (ht none (Finset.mem_insert_self _ _))
      ⟨mk v, ⟨v, hvR, rfl⟩, fun i hi => Quotient.sound (hv i hi)⟩⟩
  rcases k with _ | ⟨i₀, j₀⟩
  · exact .inr hcov
  · simp only [s, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Option.some.injEq, false_or, exists_eq_right] at hk
    have hgood (i : ι) (hi : (hσ i).quotAlg.IsPolynomiallyComplete) : IsGoodPC (hσ i).quotAlg :=
      (hclass i).resolve_right fun hl => hl.not_isPolynomiallyComplete hi
    exact .inl ⟨i₀, j₀, hgood i₀ hk.1, hgood j₀ hk.2, hcov,
      (hpair_or_iso i₀ j₀ hk.1 hk.2).imp
        (fun hfull a b => let ⟨_, ⟨v, hvR, rfl⟩, h1, h2⟩ := hfull a b; ⟨v, hvR, h1, h2⟩)
        (fun ⟨e, he_hom, he_graph⟩ => ⟨e, he_hom, fun u huR => he_graph (mk u) ⟨u, huR, rfl⟩⟩)⟩

/-- If a critical relation `R` is supported on two coordinates `i₀, j₀` whose quotient projection
is either full or the graph of a `wnuSig m` isomorphism, then `i₀ ≠ j₀` and `R` is the exact
isomorphism graph. -/
private theorem isCriticalRel_of_pcPair
    {m : ℕ} [NeZero m] {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v}
    {A : ∀ i, IdemAlg (wnuSig m) (α i)} {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) (hσ : ∀ i, (A i).IsCong (conAt R i))
    {i₀ j₀ : ι} (hk_cov : ∀ k : ι, k = i₀ ∨ k = j₀)
    (hpair :
      (∀ (a : Quotient (hσ i₀).setoid) (b : Quotient (hσ j₀).setoid),
        ∃ u ∈ R, Quotient.mk (hσ i₀).setoid (u i₀) = a ∧
          Quotient.mk (hσ j₀).setoid (u j₀) = b) ∨
      ∃ e : Quotient (hσ i₀).setoid ≃ Quotient (hσ j₀).setoid,
        (∀ x : Fin m → Quotient (hσ i₀).setoid,
          e ((hσ i₀).quotAlg.op (wnuOp m) x) = (hσ j₀).quotAlg.op (wnuOp m) (e ∘ x)) ∧
        ∀ u ∈ R, Quotient.mk (hσ j₀).setoid (u j₀) =
          e (Quotient.mk (hσ i₀).setoid (u i₀))) :
    ∃ e : Quotient (hσ i₀).setoid ≃ Quotient (hσ j₀).setoid,
      i₀ ≠ j₀ ∧
      (∀ x : Fin m → Quotient (hσ i₀).setoid,
        e ((hσ i₀).quotAlg.op (wnuOp m) x) = (hσ j₀).quotAlg.op (wnuOp m) (e ∘ x)) ∧
      ∀ t : ∀ i, α i, t ∈ R ↔
        Quotient.mk (hσ j₀).setoid (t j₀) = e (Quotient.mk (hσ i₀).setoid (t i₀)) := by
  have hne : i₀ ≠ j₀ := by
    rintro rfl
    refine hR.2.1.2.1 (Set.eq_univ_of_forall fun t => ?_)
    obtain ⟨u, huR, hui⟩ := hR.1 i₀ (t i₀)
    exact (funext fun k => (hk_cov k).elim (· ▸ hui) (· ▸ hui) : u = t) ▸ huR
  rcases hpair with hfull | ⟨e, he, hmem⟩
  · refine absurd (Set.eq_univ_of_forall fun t => ?_) hR.2.1.2.1
    obtain ⟨u, huR, hui, huj⟩ :=
      hfull (Quotient.mk (hσ i₀).setoid (t i₀)) (Quotient.mk (hσ j₀).setoid (t j₀))
    exact (mem_iff_of_forall_conAt R fun k => by
      rcases hk_cov k with rfl | rfl <;> exact Quotient.exact ‹_›).mp huR
  · refine ⟨e, hne, he, fun t => ⟨hmem t, fun ht => ?_⟩⟩
    obtain ⟨u, huR, hui⟩ := hR.1 i₀ (t i₀)
    exact (mem_iff_of_forall_conAt R fun k => by
      rcases hk_cov k with rfl | rfl
      · exact Quotient.exact (congrArg (Quotient.mk (hσ k).setoid) hui)
      · exact Quotient.exact <| (hmem u huR).trans <|
          (congrArg (fun a => e (Quotient.mk (hσ i₀).setoid a)) hui).trans ht.symm).mp huR

/-- If every coordinate quotient of a critical relation `R` is `IsPrimeLinearWNU`, then all
coordinates share a single prime `q` (using `q = 2` and `b = 1` when `ι` is empty, including
`m = 1`) and `R` is the exact solution set of a nonzero-coefficient affine hyperplane. -/
private theorem isCriticalRel_of_all_primeLinear
    {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i)) {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) (hσ : ∀ i, (A i).IsCong (conAt R i))
    (hlin : ∀ i : ι, (hσ i).quotAlg.IsPrimeLinearWNU) :
    ∃ (q : ℕ) (_ : q.Prime)
      (e : ∀ i, Quotient (hσ i).setoid ≃ ZMod q)
      (c : ι → ZMod q) (b : ZMod q),
      (∀ (i : ι) (x : Fin m → Quotient (hσ i).setoid),
        e i ((hσ i).quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e i (x k)) ∧
      (∀ i, c i ≠ 0) ∧
      ∀ t : ∀ i, α i, t ∈ R ↔
        ∑ i : ι, c i * e i (Quotient.mk (hσ i).setoid (t i)) = b := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · refine ⟨2, Nat.prime_two, isEmptyElim, isEmptyElim, 1, isEmptyElim, isEmptyElim, fun t => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one, iff_false]
    exact fun htR => hR.2.1.2.1 (Set.eq_univ_of_forall fun u => (funext isEmptyElim : u = t) ▸ htR)
  have hm : 2 ≤ m := (hlin i₀).1
  choose p hp e' he' using fun i => (hlin i).2
  have hsplit := (isPrimeLinearWNU_subalg_affine_and_prime_split hm (fun i => (hσ i).quotAlg)
    p hp e' he' (isSubalg_image_quotMk hσ hR.2.1.1)).2.2
  have : NeZero (p i₀) := ⟨(hp i₀).ne_zero⟩
  obtain ⟨t₀, ht₀R, _⟩ := hR.1 i₀ (@Quotient.out _ (hσ i₀).setoid ((e' i₀).symm 0))
  let s : Finset ℕ := Finset.univ.image p
  obtain ⟨q, hqs, hpq⟩ := isCriticalRel_exists_forall_mask hR hσ s (fun q i => p i = q) fun t ht =>
    (mem_image_quotMk_conAt_iff hσ t).mp <| (hsplit _).mpr fun q =>
      if hqs : q ∈ s then
        let ⟨v, hvR, hv⟩ := mem_maskClose.mp (ht q hqs)
        ⟨_, ⟨v, hvR, rfl⟩, fun i hi => Quotient.sound (hv i hi)⟩
      else
        ⟨_, ⟨t₀, ht₀R, rfl⟩, fun i hi =>
          absurd (Finset.mem_image_of_mem p (Finset.mem_univ i)) (hi ▸ hqs)⟩
  obtain ⟨iq, _, rfl⟩ := Finset.mem_image.mp hqs
  let e (i : ι) : Quotient (hσ i).setoid ≃ ZMod (p iq) :=
    (e' i).trans (ZMod.ringEquivCongr (hpq i)).toEquiv
  have he (i : ι) (x : Fin m → Quotient (hσ i).setoid) :
      e i ((hσ i).quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e i (x k) := by
    simp only [e, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, he' i, map_sum]
  obtain ⟨c, b, hc, hiff⟩ := isCriticalRel_primeLinear_quot_hyperplane hm A hR hσ (hp iq) e he
  exact ⟨p iq, hp iq, e, c, b, he, hc, hiff⟩

public section

/-! ### Headline classification theorems -/

/-- A relation `δ : SetRel (α × α) (β × β)` is a congruence bridge between congruences `σ₁` and
`σ₂` whose quotients satisfy `IsGoodPC` iff there is a `wnuSig m` algebra isomorphism
`e : Quotient hσ₁.setoid ≃ Quotient hσ₂.setoid` giving either the exact direct or exact swapped
graph pairing on quotient classes. -/
theorem isCongBridge_isGoodPC_iff
    {m : ℕ} [NeZero m] {α : Type u} {β : Type v}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    (h₁ : IsGoodPC hσ₁.quotAlg) (h₂ : IsGoodPC hσ₂.quotAlg)
    {δ : SetRel (α × α) (β × β)} :
    IsCongBridge A B σ₁ σ₂ δ ↔
      ∃ e : Quotient hσ₁.setoid ≃ Quotient hσ₂.setoid,
        (∀ x : Fin m → Quotient hσ₁.setoid,
          e (hσ₁.quotAlg.op (wnuOp m) x) = hσ₂.quotAlg.op (wnuOp m) (e ∘ x)) ∧
        ((∀ (a₁ a₂ : α) (b₁ b₂ : β), ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
            e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid b₁ ∧
            e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid b₂) ∨
         (∀ (a₁ a₂ : α) (b₁ b₂ : β), ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
            e (Quotient.mk hσ₁.setoid a₁) = Quotient.mk hσ₂.setoid b₂ ∧
            e (Quotient.mk hσ₁.setoid a₂) = Quotient.mk hσ₂.setoid b₁)) :=
  ⟨isCongBridge_isGoodPC_fwd hσ₁ hσ₂ h₁ h₂, fun ⟨e, he, hiff⟩ =>
    isCongBridge_isGoodPC_bwd hσ₁ hσ₂ h₁.2.1 e he hiff⟩

/-- Every critical relation `R` on a finite index set `ι` whose coordinate relations `conAt R i`
are congruences with every quotient satisfying `IsGoodPC` or `IsPrimeLinearWNU` is either a binary
isomorphism graph between two distinct `IsGoodPC` coordinates covering all of `ι`, or a single-prime
affine hyperplane `∑ i, c i * e i [t i] = b` over `ZMod q` with every coefficient `c i ≠ 0`. -/
theorem isCriticalRel_pc_or_primeLinear_hyperplane
    {m : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) (hσ : ∀ i, (A i).IsCong (conAt R i))
    (hclass : ∀ i, IsGoodPC (hσ i).quotAlg ∨ (hσ i).quotAlg.IsPrimeLinearWNU) :
    (∃ (i₀ j₀ : ι) (e : Quotient (hσ i₀).setoid ≃ Quotient (hσ j₀).setoid),
      i₀ ≠ j₀ ∧ (∀ k : ι, k = i₀ ∨ k = j₀) ∧
      IsGoodPC (hσ i₀).quotAlg ∧ IsGoodPC (hσ j₀).quotAlg ∧
      (∀ x : Fin m → Quotient (hσ i₀).setoid,
        e ((hσ i₀).quotAlg.op (wnuOp m) x) = (hσ j₀).quotAlg.op (wnuOp m) (e ∘ x)) ∧
      ∀ t : ∀ i, α i, t ∈ R ↔
        Quotient.mk (hσ j₀).setoid (t j₀) = e (Quotient.mk (hσ i₀).setoid (t i₀))) ∨
    (∃ (q : ℕ) (_ : q.Prime)
      (e : ∀ i, Quotient (hσ i).setoid ≃ ZMod q)
      (c : ι → ZMod q) (b : ZMod q),
      (∀ (i : ι) (x : Fin m → Quotient (hσ i).setoid),
        e i ((hσ i).quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e i (x k)) ∧
      (∀ i, c i ≠ 0) ∧
      ∀ t : ∀ i, α i, t ∈ R ↔
        ∑ i : ι, c i * e i (Quotient.mk (hσ i).setoid (t i)) = b) := by
  rcases isCriticalRel_pcPair_or_all_primeLinear A hR hσ hclass with
    ⟨i₀, j₀, hi₀, hj₀, hk_cov, hpair⟩ | hlin
  · obtain ⟨e, hne, he, hiff⟩ := isCriticalRel_of_pcPair hR hσ hk_cov hpair
    exact .inl ⟨i₀, j₀, e, hne, hk_cov, hi₀, hj₀, he, hiff⟩
  · exact .inr (isCriticalRel_of_all_primeLinear A hR hσ hlin)

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Binary equality on `Fin 2 → α` is critical with `conAt _ i = SetRel.id` whenever `α` is
nontrivial and every reflexive subalgebra containing a non-diagonal pair is `Set.univ`. -/
private theorem isCriticalRel_eq_fin2 {sig : AlgSig} {α : Type*} [Nontrivial α]
    (A : IdemAlg sig α)
    (hmax : ∀ S : Set (Fin 2 → α), (IdemAlg.pi fun _ => A).IsSubalg S →
      (∀ u, u 0 = u 1 → u ∈ S) → ∀ t₀ ∈ S, t₀ 0 ≠ t₀ 1 → ∀ t, t 0 ≠ t 1 → t ∈ S) :
    let R : Set (Fin 2 → α) := {t | t 0 = t 1}
    IsCriticalRel (fun _ : Fin 2 => A) R ∧ ∀ i : Fin 2, conAt R i = SetRel.id := by
  classical
  intro R
  have hcon (i : Fin 2) : conAt R i = SetRel.id := Set.ext fun ⟨a, b⟩ =>
    ⟨fun h => by
      have h0 := (h (fun _ => a)).mp (by fin_cases i <;> rfl)
      fin_cases i <;> [exact h0.symm; exact h0],
      fun h _ => SetRel.mem_id.mp h ▸ Iff.rfl⟩
  obtain ⟨a₀, b₀, hab⟩ := exists_pair_ne α
  have hnot : (![a₀, b₀] : Fin 2 → α) ∉ R := hab
  have hext {S : Set (Fin 2 → α)} (hS : (IdemAlg.pi fun _ => A).IsSubalg S)
      (hRS : R ⊆ S) (hne : R ≠ S) : S = Set.univ := by
    obtain ⟨t₀, ht₀S, ht₀R⟩ := Set.nonempty_of_ssubset ⟨hRS, fun h => hne (hRS.antisymm h)⟩
    exact Set.eq_univ_of_forall fun t =>
      if ht : t ∈ R then hRS ht else hmax S hS (fun _ h => hRS h) t₀ ht₀S ht₀R t ht
  have hmir : (IdemAlg.pi fun _ : Fin 2 => A).IsMeetIrredSubalg R :=
    ⟨fun _ f _ hx => congrArg (A.op f) (funext hx), fun h => hnot (h ▸ trivial),
      fun S T hS hT hST => by_contra fun h => by
        rw [hext hS (hST ▸ Set.inter_subset_left) (h ∘ .inl),
          hext hT (hST ▸ Set.inter_subset_right) (h ∘ .inr), Set.univ_inter] at hST
        exact hnot (hST ▸ trivial)⟩
  exact ⟨⟨fun _ a => ⟨fun _ => a, rfl, rfl⟩, hmir, fun i hU =>
    hab (SetRel.mem_id.mp (hcon i ▸ hU.symm ▸ Set.mem_univ (a₀, b₀)))⟩, hcon⟩

/-- Boundary witness: on `Empty` with `m = 1`, `R = ∅` is critical and satisfies the prime-linear
hyperplane conclusion with `q = 2`, `e = isEmptyElim`, `c = isEmptyElim`, and `b = 1`. -/
private example :
    let α : Empty → Type := Empty.elim
    let A : ∀ i, IdemAlg (wnuSig 1) (α i) := fun i => i.elim
    let R : Set (∀ i, α i) := ∅
    IsCriticalRel A R ∧ (∀ i, (A i).IsCong (conAt R i)) ∧
      ∃ (q : ℕ) (_ : q.Prime) (c : Empty → ZMod q) (b : ZMod q),
        (∀ i, c i ≠ 0) ∧
        ∀ t : ∀ i, α i, t ∈ R ↔ ∑ i : Empty, c i * (isEmptyElim i : ZMod q) = b := by
  intro α A R
  let t₀ : ∀ i, α i := isEmptyElim
  have hR : IsCriticalRel A R :=
    ⟨isEmptyElim,
      ⟨fun _ f _ hx => by
          rcases f with ⟨rfl⟩
          exact (hx 0).elim,
        fun hU => Set.notMem_empty t₀ (Set.eq_univ_iff_forall.mp hU t₀),
        fun S T _ _ hST => by
          by_cases hS : t₀ ∈ S
          · exact .inr (Set.ext fun t => ⟨False.elim, fun ht =>
              Set.notMem_empty t₀ ((Set.ext_iff.mp hST t₀).mpr
                ⟨hS, (funext isEmptyElim : t = t₀) ▸ ht⟩)⟩)
          · exact .inl (Set.ext fun t => ⟨False.elim, fun ht =>
              hS ((funext isEmptyElim : t = t₀) ▸ ht)⟩)⟩,
      isEmptyElim⟩
  exact ⟨hR, isEmptyElim, 2, Nat.prime_two, isEmptyElim, 1, isEmptyElim, fun _ => by
    simp only [R, Set.mem_empty_iff_false, Finset.univ_eq_empty, Finset.sum_empty,
      show (0 : ZMod 2) ≠ 1 by decide]⟩

/-- Boundary witness: no relation on a singleton index type `Fin 1` is critical, because
subdirectness forces `R = Set.univ`. -/
private example (R : Set (Fin 1 → ZMod 2))
    (A : IdemAlg (wnuSig 3) (ZMod 2)) : ¬ IsCriticalRel (fun _ : Fin 1 => A) R :=
  fun hR => hR.2.1.2.1 <| Set.eq_univ_of_forall fun t =>
    let ⟨u, huR, hu0⟩ := hR.1 0 (t 0)
    (funext fun i => (Fin.eq_zero i).symm ▸ hu0 : u = t) ▸ huR

/-- Non-vacuity witness for the prime-linear branch: binary equality `t 0 = t 1` on the
ternary-sum `ZMod 2` algebra (`m = 3`) is critical with prime-linear coordinate quotients and is
cut out by `∑ i : Fin 2, 1 * e i [t i] = 0`. -/
private example :
    let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
      addCommGroupWNUAlg 3 (ZMod 2) fun a => by fin_cases a <;> rfl
    let R : Set (Fin 2 → ZMod 2) := {t | t 0 = t 1}
    IsCriticalRel (fun _ : Fin 2 => Z2) R ∧
      ∃ (hσ : ∀ i, Z2.IsCong (conAt R i)),
      (∀ i, (hσ i).quotAlg.IsPrimeLinearWNU) ∧
      ∃ (e : ∀ i, Quotient (hσ i).setoid ≃ ZMod 2) (c : Fin 2 → ZMod 2) (b : ZMod 2),
        (∀ i x, e i ((hσ i).quotAlg.op (wnuOp 3) x) = ∑ k : Fin 3, e i (x k)) ∧
        (∀ i, c i ≠ 0) ∧
        ∀ t, t ∈ R ↔ ∑ i : Fin 2, c i * e i (Quotient.mk (hσ i).setoid (t i)) = b := by
  intro Z2 R
  obtain ⟨hR, hcon⟩ := isCriticalRel_eq_fin2 Z2 fun S hS hrefl t₀ ht₀ ht₀ne t htne => by
    have hadd := hS.op_mem (wnuOp 3) ![t₀, ![1, 1], ![0, 0]] fun
      | 0 => ht₀
      | 1 | 2 => hrefl _ rfl
    have hv : ∀ a b c d : ZMod 2, a ≠ b → c ≠ d →
        (c = a ∧ d = b) ∨ (c = a + 1 + 0 ∧ d = b + 1 + 0) := by decide
    have hflip : ∀ i : Fin 2, (![t₀ 0 + 1 + 0, t₀ 1 + 1 + 0] : Fin 2 → ZMod 2) i =
        (IdemAlg.pi fun _ => Z2).op (wnuOp 3) ![t₀, ![1, 1], ![0, 0]] i := fun i => by
      fin_cases i <;> simp [Z2, addCommGroupWNUAlg, Fin.sum_univ_three]
    exact (hv _ _ _ _ ht₀ne htne).elim
      (fun ⟨h0, h1⟩ => (funext fun | 0 => h0 | 1 => h1 : t = t₀) ▸ ht₀)
      (fun ⟨h0, h1⟩ => ((funext fun | 0 => h0 | 1 => h1).trans (funext hflip)) ▸ hadd)
  have hσ (i : Fin 2) : Z2.IsCong (conAt R i) := hcon i ▸ isCong_id Z2
  let e (i : Fin 2) := ((hσ i).equivOfEqId (hcon i)).symm
  have he (i : Fin 2) (x : Fin 3 → Quotient (hσ i).setoid) :
      e i ((hσ i).quotAlg.op (wnuOp 3) x) = ∑ k : Fin 3, e i (x k) :=
    (hσ i).equivOfEqId_symm_op (hcon i) (wnuOp 3) x
  exact ⟨hR, hσ, fun i => ⟨by decide, 2, Nat.prime_two, e i, he i⟩, e, fun _ => 1, 0, he,
    fun _ => one_ne_zero, fun t => by
      have hmk (i : Fin 2) : e i (Quotient.mk (hσ i).setoid (t i)) = t i := by
        rw [← (hσ i).equivOfEqId_apply (hcon i)]
        exact ((hσ i).equivOfEqId (hcon i)).symm_apply_apply (t i)
      simp only [R, Set.mem_ofPred_eq, Fin.sum_univ_two, hmk, one_mul]
      exact (by decide : ∀ a b : ZMod 2, a = b ↔ a + b = 0) (t 0) (t 1)⟩

/-- `IsGoodPC` is inhabited, witnessed by the 3-element minority-first special-WNU algebra on
`Fin 3` over `wnuSig 3` (unlike a majority-based algebra, whose singletons are central). Kept
`private` alongside the two non-vacuity examples below since it has no library callers. -/
private theorem exists_isGoodPC : ∃ A : IdemAlg (wnuSig 3) (Fin 3), IsGoodPC A := by
  let minFirst (x : Fin 3 → Fin 3) : Fin 3 :=
    if x 0 = x 1 then x 2 else if x 0 = x 2 then x 1 else x 0
  let M : IdemAlg (wnuSig 3) (Fin 3) := wnuAlg 3 minFirst fun _ => ite_eq_left rfl
  have hupd : ∀ x y i : Fin 3, minFirst (Function.update (fun _ => x) i y) = y := by decide
  have hMspec : M.IsSpecialWNUTerm (wnuTerm 3) :=
    ⟨⟨by decide, fun x y i j => (hupd x y i).trans (hupd x y j).symm⟩, fun x y i => hupd x _ i⟩
  let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
    addCommGroupWNUAlg 3 (ZMod 2) fun a => by fin_cases a <;> rfl
  have h3 : ∀ a b : Fin 3, a ≠ b → ∀ u v w : ZMod 2, let ψ z := if z = 0 then a else b
      ψ (u + v + w) = minFirst ![ψ u, ψ v, ψ w] := by decide
  have hMabs : M.IsAbsFree := by
    rintro B ⟨b₀, hb₀⟩ hBneU ⟨k, t, ht⟩
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hBneU
    let φ : ZMod 2 → Fin 3 := fun z => if z = 0 then b₀ else y
    have hφ : ∀ {n : ℕ} (f : (wnuSig 3).toLanguage.Functions n) (x : Fin n → ZMod 2),
        φ (Z2.op f x) = M.op f (φ ∘ x) := by
      rintro _ ⟨rfl⟩ x
      exact (congrArg φ (Fin.sum_univ_three x)).trans <|
        (h3 b₀ y (fun h => hy (h ▸ hb₀)) (x 0) (x 1) (x 2)).trans
          (congrArg minFirst (funext fun | 0 | 1 | 2 => rfl))
    exact isAbsFree_of_addCommGroup_sum (A := Z2) (fun _ => rfl) (φ ⁻¹' B)
      ⟨0, by simpa only [Set.mem_preimage, φ, ↓reduceIte] using hb₀⟩
      (fun hU => hy <| by
        simpa only [Set.mem_preimage, φ, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] using
          Set.eq_univ_iff_forall.mp hU 1)
      ⟨k, t, ht.preimage φ hφ⟩
  have hMsimp : M.IsSimple := fun θ hθ => or_iff_not_imp_left.mpr fun hid => by
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.nonempty_of_ssubset <|
      Set.ssubset_iff_subset_ne.mpr
        ⟨fun ⟨_, _⟩ h => SetRel.mem_id.mp h ▸ hθ.1.refl _, Ne.symm hid⟩
    have hne' : a ≠ b := fun h => hne (SetRel.mem_id.mpr h)
    have hall (c : Fin 3) : (c, a) ∈ θ :=
      if hca : c = a then hca ▸ hθ.1.refl a
      else if hcb : c = b then hcb ▸ hθ.1.symm hab
      else by
        simpa only [prod_op, Function.comp_def, M, wnuAlg_op, minFirst, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, hne', Ne.symm hca] using
          hθ.2.op_mem (wnuOp 3) ![(a, a), (a, b), (c, c)]
            fun | 0 => hθ.1.refl a | 1 => hab | 2 => hθ.1.refl c
    exact Set.eq_univ_of_forall fun ⟨x, y⟩ => hθ.1.trans (hall x) (hθ.1.symm (hall y))
  have hMpc : M.IsPolynomiallyComplete := by
    rcases zhuk_four_types_of_specialWNU M hMspec (by simp) with
      ⟨B, h1, h2, t, ht⟩ | ⟨C, h1, h2, hC⟩ | ⟨σ, hσ, hσne, hqPC⟩ | ⟨σ, hσ, hσne, _, p, hp, e, he⟩
    · exact (hMabs B h1 h2 ⟨2, t, ht⟩).elim
    · exact (hMabs C h1 h2 hC.1).elim
    · have hid := (hMsimp σ hσ).resolve_right hσne
      exact hqPC.of_equiv (hσ.equivOfEqId hid).symm fun f x => hσ.equivOfEqId_symm_op hid f x
    · have : NeZero p := ⟨hp.ne_zero⟩
      have hcard :=
        (Nat.card_congr ((hσ.equivOfEqId ((hMsimp σ hσ).resolve_right hσne)).trans e)).symm
      rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      exact absurd (hcard ▸ primeLinear_dvd_sub_one e he) (by decide)
  exact ⟨M, inferInstance, inferInstance, hMpc, fun B h1 h2 ⟨t, ht⟩ => hMabs B h1 h2 ⟨2, t, ht⟩,
    fun C h1 h2 hC => hMabs C h1 h2 hC.1, ⟨3, wnuTerm 3, isTaylorTerm_of_isWNUTerm hMspec.1⟩⟩

/-- Non-vacuity witness for `subdirect_pc_primeLinear_decomp`: a 3-coordinate mixed product of
two copies of a 3-element `IsGoodPC` algebra on `Fin 3` (from `exists_isGoodPC`) and `ZMod 2` with
ternary sum, with `R` equating coordinates `0` and `1` while leaving coordinate `2` decoupled. -/
private example :
    ∃ M : IdemAlg (wnuSig 3) (Fin 3),
      let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
        addCommGroupWNUAlg 3 (ZMod 2) fun a => by fin_cases a <;> rfl
      let α : Fin 3 → Type := fun | 0 | 1 => Fin 3 | 2 => ZMod 2
      let A : ∀ i, IdemAlg (wnuSig 3) (α i) := fun | 0 | 1 => M | 2 => Z2
      let R : Set (∀ i, α i) := {t | t 0 = t 1}
      (∀ i,
        ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
          (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨
        (A i).IsPrimeLinearWNU) ∧
      (IdemAlg.pi A).IsSubalg R ∧
      (∀ (i : Fin 3) (a : α i), ∃ t ∈ R, t i = a) ∧
      (∀ t : ∀ i, α i,
        t ∈ R ↔
          (∀ i j : Fin 3, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
            ∃ u ∈ R, u i = t i ∧ u j = t j) ∧
          (∃ v ∈ R, ∀ i : Fin 3, (A i).IsPrimeLinearWNU → v i = t i)) := by
  obtain ⟨M, hM⟩ := exists_isGoodPC
  refine ⟨M, ?_⟩
  let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
    addCommGroupWNUAlg 3 (ZMod 2) fun a => by fin_cases a <;> rfl
  let α : Fin 3 → Type := fun | 0 | 1 => Fin 3 | 2 => ZMod 2
  let A : ∀ i, IdemAlg (wnuSig 3) (α i) := fun | 0 | 1 => M | 2 => Z2
  let R : Set (∀ i, α i) := {t | t 0 = t 1}
  have hclass : ∀ i,
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨ (A i).IsPrimeLinearWNU := fun
    | 0 | 1 => .inl hM.2.2
    | 2 => .inr ⟨by decide, 2, Nat.prime_two, Equiv.refl (ZMod 2), fun _ => rfl⟩
  have hRsub : (IdemAlg.pi A).IsSubalg R := fun _ f _ hx => congrArg (M.op f) (funext hx)
  have hsub (i : Fin 3) (a : α i) : ∃ t ∈ R, t i = a := match i with
    | 0 | 1 => ⟨fun | 0 | 1 => a | 2 => 0, rfl, rfl⟩
    | 2 => ⟨fun | 0 | 1 => 0 | 2 => a, rfl, rfl⟩
  have : ∀ i, Finite (α i) := fun
    | 0 | 1 => inferInstanceAs (Finite (Fin 3))
    | 2 => inferInstanceAs (Finite (ZMod 2))
  exact ⟨hclass, hRsub, hsub, (subdirect_pc_primeLinear_decomp A hclass hRsub hsub).1⟩

/-- Non-vacuity witness for `isCongBridge_isGoodPC_iff` and the `IsGoodPC` branch of
`isCriticalRel_pc_or_primeLinear_hyperplane`, using `exists_isGoodPC` on `Fin 3`. -/
private example :
    ∃ M : IdemAlg (wnuSig 3) (Fin 3),
      let δDir : SetRel (Fin 3 × Fin 3) (Fin 3 × Fin 3) := {p | p.1.1 = p.2.1 ∧ p.1.2 = p.2.2}
      let δSwap : SetRel (Fin 3 × Fin 3) (Fin 3 × Fin 3) := {p | p.1.1 = p.2.2 ∧ p.1.2 = p.2.1}
      let R : Set (Fin 2 → Fin 3) := {t | t 0 = t 1}
      IsCongBridge M M SetRel.id SetRel.id δDir ∧
        IsCongBridge M M SetRel.id SetRel.id δSwap ∧
        IsCriticalRel (fun _ : Fin 2 => M) R ∧
        ∃ hσ : ∀ i, M.IsCong (conAt R i), ∀ i, IsGoodPC (hσ i).quotAlg := by
  classical
  obtain ⟨M, hM⟩ := exists_isGoodPC
  have hσ₀ := isCong_id M
  have hQ : IsGoodPC hσ₀.quotAlg :=
    hM.of_equiv (hσ₀.equivOfEqId rfl) (hσ₀.equivOfEqId_op rfl (wnuOp 3))
  have hmk_iff (a b : Fin 3) : Quotient.mk hσ₀.setoid a = Quotient.mk hσ₀.setoid b ↔ a = b :=
    Quotient.eq.trans SetRel.mem_id
  obtain ⟨hR, hcon⟩ := isCriticalRel_eq_fin2 M fun S hS hrefl t₀ ht₀ ht₀ne t _ =>
    let h := polyOp_mem_of_refl_isSubalg (A := M) (r := 2) hS (fun _ => hrefl _ rfl)
      (hM.2.2.1 1 fun x => if x 0 = t₀ 0 then t 0 else t 1) (xs := fun _ => t₀) (fun _ => ht₀)
    (funext fun | 0 => ite_eq_left rfl | 1 => ite_eq_right ht₀ne.symm :
      (fun j => if t₀ j = t₀ 0 then t 0 else t 1) = t) ▸ h
  exact ⟨M,
    (isCongBridge_isGoodPC_iff hσ₀ hσ₀ hQ hQ).mpr ⟨Equiv.refl _, fun _ => rfl, .inl
      fun _ _ _ _ => ⟨fun ⟨h1, h2⟩ => ⟨(hmk_iff _ _).mpr h1, (hmk_iff _ _).mpr h2⟩,
        fun ⟨h1, h2⟩ => ⟨(hmk_iff _ _).mp h1, (hmk_iff _ _).mp h2⟩⟩⟩,
    (isCongBridge_isGoodPC_iff hσ₀ hσ₀ hQ hQ).mpr ⟨Equiv.refl _, fun _ => rfl, .inr
      fun _ _ _ _ => ⟨fun ⟨h1, h2⟩ => ⟨(hmk_iff _ _).mpr h1, (hmk_iff _ _).mpr h2⟩,
        fun ⟨h1, h2⟩ => ⟨(hmk_iff _ _).mp h1, (hmk_iff _ _).mp h2⟩⟩⟩,
    hR, fun i => hcon i ▸ hσ₀, fun i =>
      hM.of_equiv ((hcon i ▸ hσ₀).equivOfEqId (hcon i))
        ((hcon i ▸ hσ₀).equivOfEqId_op (hcon i) (wnuOp 3))⟩

end Cslib.Logic.Polymorphism.IdemAlg
