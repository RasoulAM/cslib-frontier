/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic

import CslibFrontier.Foundations.Order.Irreducible

/-!
# Coordinate Rectangularity Congruences and Critical-Relation Decomposition

This module develops two foundational constructions for indexed subalgebras
`R ⊆ ∀ i, α i` of products `IdemAlg.pi A` of idempotent algebras over a common positive-arity
signature `AlgSig`, building on `IdemAlg` and `IdemAlg.IsCong` with background algebraic
definitions from [Barto and Kozik][BartoKozik2012] and
[Burris and Sankappanavar][BurrisSankappanavar1981]:

1. **Coordinate rectangularity congruence** (`isCong_conAt_of_isRectangularAt`): for any indexed
   subalgebra `R` of `IdemAlg.pi A` that projects surjectively onto `α i` and is rectangular at
   coordinate `i`, the coordinate substitutability relation `conAt R i` is a congruence of `A i`
   and relates `a` and `b` if and only if they extend a common tuple `t` into `R` at coordinate `i`.
2. **Critical-relation decomposition** (`exists_inter_isCriticalRel_of_isSubdirectPi`): every
   finitely indexed subdirect subalgebra `R` of a product of finite idempotent algebras is the
   intersection of pullbacks of finitely many critical relations `Q k` on essential coordinate
   subsets `S k ⊆ ι` (subdirect, meet-irreducible as subalgebras, and having no universal
   coordinate relation `conAt (Q k) i`).

At the empty-index boundary (`ι` empty) with `R = ∅`, `IsSubdirectPi R` holds vacuously and `R`
decomposes with `n = 1`, `S 0 = ∅`, and `Q 0 = ∅` (critical); at `R = Set.univ`, `R` decomposes
with `n = 0`. Parallelogram-property classification, polynomially-complete and prime-linear
splitting, congruence bridges, and CSP tractability algorithms are outside the scope of this
module.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsSubdirectPi`: indexed subdirectness of a relation
  `R ⊆ ∀ i, α i`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsRectangularAt`: rectangularity of `R ⊆ ∀ i, α i` at a
  single coordinate `i`.
* `Cslib.Logic.Polymorphism.IdemAlg.conAt`: coordinate substitutability relation on `α i`
  induced by `R ⊆ ∀ i, α i`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsMeetIrredSubalg`: meet-irreducibility of a proper
  subalgebra `R` of `A` in the subalgebra lattice.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCriticalRel`: subdirect, meet-irreducible relation with
  no universal coordinate relation `conAt R i`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isCong_conAt_of_isRectangularAt`: `conAt R i` is a congruence
  of `A i` with common-extension characterization whenever `R` projects surjectively onto `α i`
  and is rectangular at `i`.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_inter_isCriticalRel_of_isSubdirectPi`: every finitely
  indexed subdirect subalgebra of finite idempotent algebras is a finite intersection of
  pullbacks of critical relations on coordinate subsets.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

universe u v w

public section

/-! ### Indexed subdirectness, coordinate relations, and criticality -/

/-- An indexed relation `R ⊆ ∀ i, α i` is subdirect if every coordinate projection
`t ↦ t i` is surjective onto `α i` [Barto and Kozik][BartoKozik2012], Section 1.2 (pp. 4–5). -/
@[expose] def IsSubdirectPi {ι : Type u} {α : ι → Type v} (R : Set (∀ i, α i)) : Prop :=
  ∀ (i : ι) (a : α i), ∃ t ∈ R, t i = a

/-- A proper subdirect relation `R ⊆ ∀ i, α i` on a finite index type `ι` has index-type
cardinality at least two whenever the empty-index case is nonempty (on a singleton index type,
`IsSubdirectPi` alone forces `R = Set.univ`, even on an empty carrier). -/
theorem IsSubdirectPi.two_le_card {ι : Type u} [Fintype ι] {α : ι → Type v} {R : Set (∀ i, α i)}
    (hsub : IsSubdirectPi R) (hproper : R ≠ Set.univ) (hne : IsEmpty ι → R.Nonempty) :
    2 ≤ Fintype.card ι := by
  by_contra! h
  refine hproper (Set.eq_univ_of_forall fun u => ?_)
  by_cases hemp : IsEmpty ι
  · obtain ⟨t, ht⟩ := hne hemp
    exact (funext isEmptyElim : u = t) ▸ ht
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hemp
    obtain ⟨t, ht, ht0⟩ := hsub i₀ (u i₀)
    have hut : u = t := funext fun i =>
      (Fintype.card_le_one_iff.mp (Nat.lt_succ_iff.mp h) i i₀) ▸ ht0.symm
    exact hut ▸ ht

/-- An indexed relation `R ⊆ ∀ i, α i` is rectangular at coordinate `i` if whenever `a` and `b`
both extend some tuple `t` into `R` at coordinate `i`, every tuple `u` extended by `a` at `i` is
also extended by `b` at `i`. -/
@[expose] def IsRectangularAt {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (R : Set (∀ i, α i)) (i : ι) : Prop :=
  ∀ (t u : ∀ j, α j) (a b : α i),
    Function.update t i a ∈ R → Function.update t i b ∈ R →
    Function.update u i a ∈ R → Function.update u i b ∈ R

/-- Coordinate substitutability relation on `α i` induced by `R ⊆ ∀ j, α j`: `a` and `b` are
related iff replacing coordinate `i` by `a` or `b` preserves membership in `R` for every tuple
`t`. -/
@[expose] def conAt {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (R : Set (∀ i, α i)) (i : ι) : SetRel (α i) (α i) :=
  {p | ∀ t : ∀ j, α j, Function.update t i p.1 ∈ R ↔ Function.update t i p.2 ∈ R}

/-- A subalgebra `R` of `A` is meet-irreducible if `R ≠ Set.univ` and every decomposition
`R = S ∩ T` into subalgebras `S` and `T` of `A` satisfies `R = S` or `R = T`. -/
@[expose] def IsMeetIrredSubalg {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (R : Set α) : Prop :=
  A.IsSubalg R ∧ R ≠ Set.univ ∧ ∀ S T : Set α, A.IsSubalg S → A.IsSubalg T → R = S ∩ T →
    R = S ∨ R = T

/-- A meet-irreducible subalgebra `R` of `A` is inf-irreducible in the substructure lattice. -/
private theorem IsMeetIrredSubalg.infIrred {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {R : Set α} (hR : A.IsMeetIrredSubalg R) :
    let _ := A.toStructure
    InfIrred (⟨R, fun {n} => hR.1 n⟩ : sig.toLanguage.Substructure α) :=
  let _ := A.toStructure
  ⟨fun hmax => hR.2.1 (Set.Subset.antisymm (Set.subset_univ _) (hmax le_top)),
    fun S T hST => (hR.2.2 S T (fun _ => S.fun_mem) (fun _ => T.fun_mem)
      (congrArg SetLike.coe hST).symm).imp (SetLike.ext'_iff.mpr ·.symm)
      (SetLike.ext'_iff.mpr ·.symm)⟩

/-- If a meet-irreducible subalgebra `R` of `A` equals the intersection of finitely many
subalgebras `F k` (`k ∈ s`), then `R = F k` for some `k ∈ s`. -/
theorem IsMeetIrredSubalg.exists_mem_finset_eq {sig : AlgSig.{w}} {α : Type u} {κ : Type*}
    {A : IdemAlg sig α} {R : Set α} (hR : A.IsMeetIrredSubalg R)
    (s : Finset κ) (F : κ → Set α) (hF : ∀ k ∈ s, A.IsSubalg (F k))
    (heq : ∀ x : α, x ∈ R ↔ ∀ k ∈ s, x ∈ F k) :
    ∃ k ∈ s, R = F k := by
  let _ := A.toStructure
  let FSub (k : {k // k ∈ s}) : sig.toLanguage.Substructure α :=
    ⟨F k.val, fun {n} => hF k.val k.property n⟩
  obtain ⟨⟨k, hks⟩, _, hRk⟩ := hR.infIrred.finset_inf_eq (s := s.attach) (f := FSub) <|
    SetLike.ext fun x => by
      simp only [Finset.inf_eq_iInf, FirstOrder.Language.Substructure.mem_iInf, Finset.mem_attach,
        true_implies, Subtype.forall]
      exact (heq x).symm
  exact ⟨k, hks, (congrArg SetLike.coe hRk).symm⟩

/-- In a finite idempotent algebra `A`, the intersection of all subalgebras strictly containing a
meet-irreducible subalgebra `R` is itself a subalgebra strictly containing `R`, hence the unique
least strict subalgebra cover of `R`. -/
theorem IsMeetIrredSubalg.uniqueCover_spec {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {R : Set α} (hmir : A.IsMeetIrredSubalg R) :
    let Rstar := ⋂₀ {R' : Set α | A.IsSubalg R' ∧ R ⊂ R'}
    A.IsSubalg Rstar ∧ R ⊂ Rstar ∧ ∀ R' : Set α, A.IsSubalg R' → R ⊂ R' → Rstar ⊆ R' := by
  let _ := A.toStructure
  have : Finite (sig.toLanguage.Substructure α) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨C, ⟨hRC, hmin⟩, _⟩ := Cslib.ForMathlib.InfIrred.exists_unique_cover hmir.infIrred
  exact ⟨fun n f x hx R' hR' => hR'.1 n f x fun i => hx i R' hR',
    (SetLike.coe_ssubset_coe.mpr hRC).trans_le
      (Set.subset_sInter fun R' hR' =>
        hmin ⟨R', fun {n} => hR'.1 n⟩ (SetLike.coe_ssubset_coe.mp hR'.2)),
    fun R' hR' hRR' => Set.sInter_subset_of_mem ⟨hR', hRR'⟩⟩

/-- Pulling back a meet-irreducible subalgebra along an `IdemAlg` isomorphism preserves
meet-irreducibility. -/
theorem IsMeetIrredSubalg.preimage_equiv {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (e : α ≃ β)
    (he : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
      e (A.op f x) = B.op f (e ∘ x))
    {R : Set β} (hR : B.IsMeetIrredSubalg R) :
    A.IsMeetIrredSubalg (e ⁻¹' R) := by
  have he_symm {n : ℕ} (f : sig.toLanguage.Functions n) (y : Fin n → β) :
      e.symm (B.op f y) = A.op f (e.symm ∘ y) :=
    e.injective <| by
      rw [e.apply_symm_apply, he,
        show e ∘ e.symm ∘ y = y from funext fun _ => e.apply_symm_apply _]
  have hpre {X : Set α} (h : R = e.symm ⁻¹' X) : e ⁻¹' R = X :=
    Set.ext fun x => by
      simpa only [Set.mem_preimage, Equiv.symm_apply_apply] using Set.ext_iff.mp h (e x)
  exact ⟨hR.1.preimage e he,
    fun hU => hR.2.1 (e.surjective.preimage_injective (hU.trans Set.preimage_univ.symm)),
    fun S T hS hT hST => (hR.2.2 (e.symm ⁻¹' S) (e.symm ⁻¹' T)
      (hS.preimage e.symm he_symm) (hT.preimage e.symm he_symm) <| Set.ext fun y => by
        simpa only [Set.mem_preimage, Equiv.apply_symm_apply, Set.mem_inter_iff] using
          Set.ext_iff.mp hST (e.symm y)).imp hpre hpre⟩

/-- An indexed relation `R ⊆ ∀ i, α i` is critical for a family `A` of idempotent algebras if it
is subdirect, meet-irreducible as a subalgebra of `IdemAlg.pi A`, and has no universal coordinate
relation `conAt R i` (every coordinate is essential). -/
@[expose] def IsCriticalRel {sig : AlgSig.{w}} {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) (R : Set (∀ i, α i)) : Prop :=
  IsSubdirectPi R ∧ (IdemAlg.pi A).IsMeetIrredSubalg R ∧ ∀ i : ι, conAt R i ≠ Set.univ

/-- Transport `IsCriticalRel` backward along `Equiv.piCongr e g` induced by an index bijection
`e : ι₁ ≃ ι₂` and coordinatewise algebra isomorphisms `g : ∀ j, β₁ j ≃ β₂ (e j)`. -/
theorem IsCriticalRel.preimage_piCongr {sig : AlgSig.{w}}
    {ι₁ : Type u} {ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {β₁ : ι₁ → Type v} {β₂ : ι₂ → Type*}
    {A₁ : ∀ j, IdemAlg sig (β₁ j)} {A₂ : ∀ i, IdemAlg sig (β₂ i)}
    (e : ι₁ ≃ ι₂) (g : ∀ j, β₁ j ≃ β₂ (e j))
    (hg : ∀ (j : ι₁) {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → β₁ j),
      g j ((A₁ j).op f x) = (A₂ (e j)).op f (g j ∘ x))
    {Q : Set (∀ i, β₂ i)} (hQ : IsCriticalRel A₂ Q) :
    IsCriticalRel A₁ (e.piCongr g ⁻¹' Q) := by
  let Φ := e.piCongr g
  have hΦ_op {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → ∀ j, β₁ j) :
      Φ ((IdemAlg.pi A₁).op f x) = (IdemAlg.pi A₂).op f (Φ ∘ x) :=
    funext fun i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa only [Φ, Equiv.piCongr_apply_apply, pi_op, Function.comp_def] using
        hg j f fun k => x k j
  obtain ⟨hsub, hQ_mir, hcon⟩ := hQ
  refine ⟨fun j a => ?_, hQ_mir.preimage_equiv Φ hΦ_op, fun j hU => ?_⟩
  · obtain ⟨u, huQ, huj⟩ := hsub (e j) (g j a)
    exact ⟨Φ.symm u, by rwa [Set.mem_preimage, Equiv.apply_symm_apply],
      (g j).injective <| by
        simpa only [Φ, Equiv.piCongr_symm_apply, Equiv.apply_symm_apply] using huj⟩
  · have hupd (t : ∀ j', β₁ j') (a : β₁ j) :
        e.piCongr g (Function.update t j a) = Function.update (e.piCongr g t) (e j) (g j a) :=
      funext fun i => by
        obtain ⟨j', rfl⟩ := e.surjective i
        rcases eq_or_ne j' j with rfl | hj'
        · simp only [Equiv.piCongr_apply_apply, Function.update_self]
        · simp only [Equiv.piCongr_apply_apply, Function.update_of_ne hj',
            Function.update_of_ne (e.injective.ne hj')]
    exact hcon (e j) <| Set.eq_univ_of_forall fun p u => by
      simpa only [Set.mem_preimage, hupd, Equiv.apply_symm_apply] using
        Set.eq_univ_iff_forall.mp hU ((g j).symm p.1, (g j).symm p.2) ((e.piCongr g).symm u)

/-! ### Coordinate congruence from rectangularity -/

/-- If `R` is a subalgebra of `IdemAlg.pi A` that projects surjectively onto `α i` and is
rectangular at coordinate `i`, then `conAt R i` is a congruence of `A i`, and `(a, b) ∈ conAt R i`
iff `a` and `b` extend a common tuple `t` into `R` at coordinate `i`. -/
theorem isCong_conAt_of_isRectangularAt {sig : AlgSig.{w}}
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R) {i : ι}
    (hsurj : ∀ a : α i, ∃ t ∈ R, t i = a) (hrect : IsRectangularAt R i) :
    (A i).IsCong (conAt R i) ∧
    ∀ a b : α i, (a, b) ∈ conAt R i ↔
      ∃ t : ∀ j, α j, Function.update t i a ∈ R ∧ Function.update t i b ∈ R := by
  have hiff (a b : α i) : (a, b) ∈ conAt R i ↔
      ∃ t : ∀ j, α j, Function.update t i a ∈ R ∧ Function.update t i b ∈ R := by
    refine ⟨fun h => ?_, fun ⟨t, hta, htb⟩ u =>
      ⟨hrect t u a b hta htb, hrect t u b a htb hta⟩⟩
    obtain ⟨t, htR, rfl⟩ := hsurj a
    have hta : Function.update t i (t i) ∈ R := by rwa [Function.update_eq_self]
    exact ⟨t, hta, (h t).mp hta⟩
  refine ⟨⟨⟨fun _ _ => Iff.rfl, fun h t => (h t).symm, fun hab hbc t => (hab t).trans (hbc t)⟩,
    fun _ f x hx => ?_⟩, hiff⟩
  choose t ht using fun k => (hiff (x k).1 (x k).2).mp (hx k)
  have hupd (p : α i × α i → α i) (hp : ∀ k, Function.update (t k) i (p (x k)) ∈ R) :
      Function.update ((IdemAlg.pi A).op f t) i ((A i).op f (p ∘ x)) ∈ R :=
    update_pi_op A f t i (p ∘ x) ▸ hR.op_mem f _ hp
  exact (hiff _ _).mpr ⟨(IdemAlg.pi A).op f t,
    hupd Prod.fst fun k => (ht k).1, hupd Prod.snd fun k => (ht k).2⟩

/-- On a finite index type, tuples agreeing modulo `conAt R i` in every coordinate share membership
in `R`. -/
theorem mem_iff_of_forall_conAt {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v}
    (R : Set (∀ i, α i)) {t₁ t₂ : ∀ i, α i} (h : ∀ i : ι, (t₁ i, t₂ i) ∈ conAt R i) :
    t₁ ∈ R ↔ t₂ ∈ R := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) (u : ∀ i, α i),
      (∀ i ∈ s, (u i, t₂ i) ∈ conAt R i) → (∀ i ∉ s, u i = t₂ i) → (u ∈ R ↔ t₂ ∈ R) from
    this Finset.univ t₁ (fun i _ => h i) fun _ hi => (hi (Finset.mem_univ _)).elim
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u _ h => (funext fun i => h i (Finset.notMem_empty i)) ▸ Iff.rfl
  | @insert a s has ih =>
    intro u hcon hagree
    have h1 := hcon a (Finset.mem_insert_self a s) u
    rw [Function.update_eq_self] at h1
    refine h1.trans <| ih _ (fun i hi => ?_) fun i hi => ?_
    · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hi has)] using
        hcon i (Finset.mem_insert_of_mem hi)
    · rcases eq_or_ne i a with rfl | hia
      · simp only [Function.update_self]
      · simpa only [Function.update_of_ne hia] using
          hagree i fun h => hi ((Finset.mem_insert.mp h).resolve_left hia)

/-- The image of a subalgebra `R` of `IdemAlg.pi A` under coordinatewise quotient projections
`Quotient.mk (hσ i).setoid` is a subalgebra of `IdemAlg.pi (fun i => (hσ i).quotAlg)`. -/
theorem isSubalg_image_quotMk {sig : AlgSig.{w}} {ι : Type u} {α : ι → Type v}
    {A : ∀ i, IdemAlg sig (α i)} {σ : ∀ i, SetRel (α i) (α i)}
    (hσ : ∀ i, (A i).IsCong (σ i)) {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) :
    (IdemAlg.pi fun i => (hσ i).quotAlg).IsSubalg
      ((fun (t : ∀ i, α i) (i : ι) => Quotient.mk (hσ i).setoid (t i)) '' R) :=
  hR.image (B := IdemAlg.pi fun i => (hσ i).quotAlg)
    (fun (t : ∀ i, α i) (i : ι) => Quotient.mk (hσ i).setoid (t i))
    fun g x => funext fun i => ((hσ i).quotAlg_op_mk g fun k => x k i).symm

/-- On a finite index type, coordinatewise quotienting modulo `conAt R i` preserves and reflects
membership in `R`. -/
theorem mem_image_quotMk_conAt_iff {sig : AlgSig.{w}} {ι : Type u} [Finite ι] [DecidableEq ι]
    {α : ι → Type v} {A : ∀ i, IdemAlg sig (α i)} {R : Set (∀ i, α i)}
    (hσ : ∀ i, (A i).IsCong (conAt R i)) (t : ∀ i, α i) :
    (fun i => Quotient.mk (hσ i).setoid (t i)) ∈
        (fun (u : ∀ i, α i) (i : ι) => Quotient.mk (hσ i).setoid (u i)) '' R ↔
      t ∈ R :=
  ⟨fun ⟨_, huR, hu⟩ =>
      (mem_iff_of_forall_conAt R fun i => Quotient.exact (congrFun hu i)).mp huR,
    fun ht => ⟨t, ht, rfl⟩⟩

/-- Coordinatewise relational closure of `R ⊆ ∀ i, α i` along a family of binary relations `θ i`
on `α i`: tuples `t` obtainable from some `v ∈ R` with `(v i, t i) ∈ θ i` for every `i`. -/
@[expose] def relClose {ι : Type u} {α : ι → Type v}
    (R : Set (∀ i, α i)) (θ : ∀ i, SetRel (α i) (α i)) : Set (∀ i, α i) :=
  {t | ∃ v ∈ R, ∀ i : ι, (v i, t i) ∈ θ i}

/-- Coordinatewise relational closure of a subalgebra `R` by a family of compatible binary
relations `θ i` is a subalgebra of `IdemAlg.pi A`. -/
theorem isSubalg_relClose {sig : AlgSig.{w}} {ι : Type u} {α : ι → Type v}
    {A : ∀ i, IdemAlg sig (α i)} {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R) {θ : ∀ i, SetRel (α i) (α i)}
    (hθ : ∀ i, ((A i).prod (A i)).IsSubalg (θ i)) :
    (IdemAlg.pi A).IsSubalg (relClose R θ) := by
  intro n f x hx
  choose v hvR hvθ using hx
  exact ⟨(IdemAlg.pi A).op f v, hR n f v hvR,
    fun i => hθ i n f (fun k => (v k i, x k i)) fun k => hvθ k i⟩

/-- Every family of reflexive coordinate relations makes `relClose R θ` contain `R`. -/
theorem subset_relClose {ι : Type u} {α : ι → Type v}
    {R : Set (∀ i, α i)} {θ : ∀ i, SetRel (α i) (α i)}
    (hrefl : ∀ (i : ι) (a : α i), (a, a) ∈ θ i) :
    R ⊆ relClose R θ :=
  fun t ht => ⟨t, ht, fun i => hrefl i (t i)⟩

end

/-! ### Meet-irreducible decomposition and essential-coordinate projection -/

/-- Every subalgebra `R` of a finite idempotent algebra `A` is the intersection of a finite list
of meet-irreducible subalgebras of `A` (with the empty list representing `Set.univ`). -/
private theorem exists_list_isMeetIrredSubalg {sig : AlgSig.{w}} {α : Type u} [Finite α]
    (A : IdemAlg sig α) {R : Set α} (hR : A.IsSubalg R) :
    ∃ L : List (Set α), (∀ K ∈ L, A.IsMeetIrredSubalg K) ∧ R = {x | ∀ K ∈ L, x ∈ K} := by
  classical
  let _ : sig.toLanguage.Structure α := A.toStructure
  have : Finite (sig.toLanguage.Substructure α) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨s, hs_inf, hs_irr⟩ :=
    exists_infIrred_decomposition (⟨R, fun {n} => hR n⟩ : sig.toLanguage.Substructure α)
  refine ⟨s.toList.map SetLike.coe, ?_, Set.ext fun x => ?_⟩
  · rintro _ hK
    obtain ⟨M, hMs, rfl⟩ := List.mem_map.mp hK
    have hM := hs_irr (Finset.mem_toList.mp hMs)
    refine ⟨fun _ => M.fun_mem, fun hU => hM.ne_top (SetLike.ext'_iff.mpr hU),
      fun S T hS hT hST => ?_⟩
    have hST' : (⟨S, fun {n} => hS n⟩ ⊓ ⟨T, fun {n} => hT n⟩ : sig.toLanguage.Substructure α) = M :=
      SetLike.ext'_iff.mpr hST.symm
    exact (hM.2 hST').imp (fun h => (congrArg SetLike.coe h).symm)
      (fun h => (congrArg SetLike.coe h).symm)
  · have hxR : x ∈ R ↔ x ∈ (s.inf id : sig.toLanguage.Substructure α) := by
      rw [hs_inf]
      rfl
    rw [hxR, Finset.inf_eq_iInf]
    simp only [id_eq, FirstOrder.Language.Substructure.mem_iInf, Set.mem_ofPred_eq,
      List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, SetLike.mem_coe]

/-- For a finitely indexed relation `R`, tuples agreeing on every essential coordinate
`{i | conAt R i ≠ Set.univ}` share membership in `R`. -/
private theorem mem_iff_of_eq_on_essential {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v}
    (R : Set (∀ i, α i)) {t₁ t₂ : ∀ i, α i}
    (heq : ∀ i : ι, conAt R i ≠ Set.univ → t₁ i = t₂ i) :
    t₁ ∈ R ↔ t₂ ∈ R := by
  classical
  exact mem_iff_of_forall_conAt R fun i =>
    if hi : conAt R i = Set.univ then hi ▸ trivial
    else heq i hi ▸ fun _ => Iff.rfl

/-- Projecting a finitely indexed subdirect meet-irreducible relation `R` onto its essential
coordinates `S = {i | conAt R i ≠ Set.univ}` yields a critical relation whose preimage under
restriction equals `R`. -/
private theorem isCriticalRel_image_restrict_essential {sig : AlgSig.{w}}
    {ι : Type u} [Finite ι] [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hsub : IsSubdirectPi R) (hmir : (IdemAlg.pi A).IsMeetIrredSubalg R) :
    let S : Set ι := {i | conAt R i ≠ Set.univ}
    let Q : Set (∀ i : S, α i.val) := (fun t (i : S) => t i.val) '' R
    IsCriticalRel (fun i : S => A i.val) Q ∧
    R = {t | (fun i : S => t i.val) ∈ Q} := by
  classical
  intro S Q
  let f : (∀ i, α i) → (∀ i : S, α i.val) := fun t i => t i.val
  have hReq : R = f ⁻¹' Q := Set.ext fun t =>
    ⟨fun ht => ⟨t, ht, rfl⟩, fun ⟨t', ht', heq⟩ =>
      (mem_iff_of_eq_on_essential R fun i hi => congrFun heq ⟨i, hi⟩).mp ht'⟩
  obtain ⟨t₀, _⟩ := Set.nonempty_compl.mpr hmir.2.1
  have hsurj : Function.Surjective f := fun q =>
    ⟨fun i => if hi : i ∈ S then q ⟨i, hi⟩ else t₀ i, funext fun ⟨_, hi⟩ => dite_eq_left hi⟩
  have hmirP : (IdemAlg.pi A).IsMeetIrredSubalg (f ⁻¹' Q) := hReq ▸ hmir
  refine ⟨⟨fun i a => let ⟨t, htR, hti⟩ := hsub i.val a; ⟨f t, ⟨t, htR, rfl⟩, hti⟩,
    ⟨fun n g y hy => ?_, fun hU => hmirP.2.1 (hU ▸ rfl),
      fun U V hU hV hUV => (hmirP.2.2 (f ⁻¹' U) (f ⁻¹' V)
        (hU.preimage f fun _ _ => rfl) (hV.preimage f fun _ _ => rfl)
        (hUV ▸ rfl)).imp (fun h => hsurj.preimage_injective h)
          (fun h => hsurj.preimage_injective h)⟩,
    fun i hU => i.property <| Set.eq_univ_of_forall fun p t => ?_⟩, hReq⟩
  · choose x hx using fun k => hsurj (y k)
    rw [← (funext hx : f ∘ x = y)]
    exact hmirP.1 n g x fun k => by simpa only [Set.mem_preimage, hx k] using hy k
  · rw [hReq]
    simpa only [Set.mem_preimage, f,
      Function.update_comp_eq_of_injective' t Subtype.val_injective i] using
      (Set.eq_univ_iff_forall.mp hU p) (f t)

public section

/-- Every finitely indexed subdirect subalgebra `R` of a product `IdemAlg.pi A` of finite
idempotent algebras is the intersection of pullbacks of finitely many critical relations on
coordinate subsets `S k ⊆ ι`. -/
theorem exists_inter_isCriticalRel_of_isSubdirectPi {sig : AlgSig.{w}}
    {ι : Type u} [Finite ι] [DecidableEq ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i))
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsub : IsSubdirectPi R) :
    ∃ (n : ℕ) (S : Fin n → Set ι) (Q : ∀ k, Set (∀ i : S k, α i.val)),
      (∀ k, IsCriticalRel (fun i : S k => A i.val) (Q k)) ∧
      R = {t | ∀ k, (fun i : S k => t i.val) ∈ Q k} := by
  obtain ⟨L, hL_mir, hL_eq⟩ := exists_list_isMeetIrredSubalg (IdemAlg.pi A) hR
  let S : Fin L.length → Set ι := fun k => {i | conAt L[k] i ≠ Set.univ}
  let Q : ∀ k, Set (∀ i : S k, α i.val) := fun k => (fun t (i : S k) => t i.val) '' L[k]
  have hcrit (k : Fin L.length) :
      IsCriticalRel (fun i : S k => A i.val) (Q k) ∧
      L[k] = {t | (fun i : S k => t i.val) ∈ Q k} :=
    isCriticalRel_image_restrict_essential A
      (fun i a => let ⟨t, htR, hti⟩ := hsub i a; ⟨t, (hL_eq ▸ htR) L[k] (List.getElem_mem _), hti⟩)
      (hL_mir L[k] (List.getElem_mem _))
  refine ⟨L.length, S, Q, fun k => (hcrit k).1, Set.ext fun t => ?_⟩
  rw [hL_eq]
  refine ⟨fun h k => (Set.ext_iff.mp (hcrit k).2 t).mp (h L[k] (List.getElem_mem _)),
    fun h K hK => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hK
  exact (Set.ext_iff.mp (hcrit ⟨k, hk⟩).2 t).mpr (h ⟨k, hk⟩)

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: the graph of `a ↦ decide (a ≠ 0) : Fin 3 → Bool` between `(Fin 3, min)`
and `(Bool, &&)` is a subdirect subalgebra rectangular at coordinate `false`, whose coordinate
congruence `conAt R false` identifies `1` and `2` while separating `0` from `1`. -/
private example :
    let binSig : AlgSig.{0} :=
      ⟨⟨fun n => match n with | 2 => Unit | _ => PEmpty, fun _ => Empty⟩,
        fun _ => ⟨fun r => r.elim⟩, ⟨fun f => f.elim⟩⟩
    let α : Bool → Type := fun i => match i with | false => Fin 3 | true => Bool
    let A : ∀ i, IdemAlg binSig (α i) := fun i => match i with
      | false =>
        ⟨fun {n} f x => match n, f with | 2, () => min (x 0) (x 1),
          fun {n} f a => match n, f with | 2, () => min_self a⟩
      | true =>
        ⟨fun {n} f x => match n, f with | 2, () => x 0 && x 1,
          fun {n} f a => match n, f with | 2, () => Bool.and_self a⟩
    let R : Set (∀ i, α i) := {t | t true = decide (t false ≠ (0 : Fin 3))}
    (IdemAlg.pi A).IsSubalg R ∧ IsSubdirectPi R ∧ IsRectangularAt R false ∧
      (A false).IsCong (conAt R false) ∧
      ((1 : Fin 3), (2 : Fin 3)) ∈ conAt R false ∧
      ((0 : Fin 3), (1 : Fin 3)) ∉ conAt R false := by
  intro binSig α A R
  have hchar : ∀ a b : Fin 3,
      (a, b) ∈ conAt R false ↔ decide (a ≠ 0) = decide (b ≠ 0) := fun a b => by
    constructor
    · intro h
      have h0 := h (fun i => match i with | false => 0 | true => decide (a ≠ 0))
      simp only [R, Set.mem_ofPred_eq, Function.update_of_ne (by decide : true ≠ false),
        Function.update_self] at h0
      exact h0.mp trivial
    · intro hab t
      simp only [R, Set.mem_ofPred_eq, Function.update_of_ne (by decide : true ≠ false),
        Function.update_self, hab]
  have hmin : ∀ a b : Fin 3,
      (decide (a ≠ 0) && decide (b ≠ 0)) = decide (min a b ≠ 0) := by decide
  have hR : (IdemAlg.pi A).IsSubalg R := fun n f x hx => by
    match n, f with
    | 2, () =>
      simp only [R, A, Set.mem_ofPred_eq, pi_op]
      exact (congrArg₂ and (hx 0) (hx 1)).trans (hmin _ _)
  have hsub : IsSubdirectPi R := fun i a => by
    cases i with
    | false =>
      exact ⟨fun j => match j with | false => a | true => decide (a ≠ 0), rfl, rfl⟩
    | true =>
      exact ⟨fun j => match j with | false => if a then 1 else 0 | true => a,
        by cases a <;> rfl, rfl⟩
  have hrect : IsRectangularAt R false := fun t u a b hta htb hua => by
    simp only [R, Set.mem_ofPred_eq, Function.update_of_ne (by decide : true ≠ false),
      Function.update_self] at hta htb hua ⊢
    exact hua.trans (hta.symm.trans htb)
  exact ⟨hR, hsub, hrect, (isCong_conAt_of_isRectangularAt A hR (hsub false) hrect).1,
    (hchar 1 2).mpr (by decide), fun h => Bool.noConfusion ((hchar 0 1).mp h)⟩

/-- Every subalgebra missing a single element `x₀` is meet-irreducible. -/
private theorem isMeetIrredSubalg_compl_singleton {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {R : Set α} (hR : A.IsSubalg R) (x₀ : α)
    (hmem : ∀ x, x ∈ R ↔ x ≠ x₀) : A.IsMeetIrredSubalg R := by
  refine ⟨hR, fun hU => (hmem x₀).mp (hU.symm ▸ trivial) rfl, fun S T _ _ hST => ?_⟩
  have hsub : ∀ {U : Set α}, R ⊆ U → x₀ ∉ U → R = U := fun hRU hxU =>
    Set.Subset.antisymm hRU fun x hx => (hmem x).mpr fun heq => hxU (heq ▸ hx)
  by_cases hS : x₀ ∈ S
  · exact Or.inr (hsub (hST ▸ Set.inter_subset_right) fun hT => (hmem x₀).mp (hST ▸ ⟨hS, hT⟩) rfl)
  · exact Or.inl (hsub (hST ▸ Set.inter_subset_left) hS)

/-- In a Boolean-valued relation missing a single tuple `q₀`, every coordinate relation `conAt R i`
is non-universal. -/
private theorem conAt_compl_singleton_ne_univ {ι : Type u} [DecidableEq ι]
    {R : Set (ι → Bool)} (q₀ : ι → Bool) (hq₀ : ∀ q, q ∈ R ↔ q ≠ q₀) (i : ι) :
    conAt R i ≠ Set.univ := fun hU =>
  (hq₀ _).mp (((Set.eq_univ_iff_forall.mp hU (q₀ i, !q₀ i)) q₀).mpr
    ((hq₀ _).mpr fun heq => Bool.not_ne_self (q₀ i)
      ((Function.update_self i (!q₀ i) q₀).symm.trans (congrFun heq i))))
    (Function.update_eq_self i q₀)

/-- Non-vacuity witness: the complement of `id` in `Bool → Bool` is a nontrivial critical relation
for the 2-element Boolean meet-semilattice `(Bool, &&)`. -/
private example :
    let binSig : AlgSig.{0} :=
      ⟨⟨fun n => match n with | 2 => Unit | _ => PEmpty, fun _ => Empty⟩,
        fun _ => ⟨fun r => r.elim⟩, ⟨fun f => f.elim⟩⟩
    let B : IdemAlg binSig Bool :=
      ⟨fun {n} f x => match n, f with | 2, () => x 0 && x 1,
        fun {n} f a => match n, f with | 2, () => Bool.and_self a⟩
    let R : Set (Bool → Bool) := {t | t ≠ id}
    IsCriticalRel (fun _ : Bool => B) R := by
  intro binSig B R
  refine ⟨fun _ b => ⟨fun _ => b, fun h => by
      have hf := congrFun h false
      have ht := congrFun h true
      cases b <;> contradiction, rfl⟩,
    isMeetIrredSubalg_compl_singleton ?_ id fun _ => Iff.rfl,
    conAt_compl_singleton_ne_univ id fun _ => Iff.rfl⟩
  intro n f x hx heq
  match n, f with
  | 2, () =>
    have hf : (x 0 false && x 1 false) = false := congrFun heq false
    have ht : (x 0 true && x 1 true) = true := congrFun heq true
    have ht0 : x 0 true = true := (Bool.and_eq_true_iff.mp ht).1
    have ht1 : x 1 true = true := (Bool.and_eq_true_iff.mp ht).2
    rcases Bool.and_eq_false_iff.mp hf with hf0 | hf1
    · exact hx 0 (funext fun b => by cases b <;> assumption)
    · exact hx 1 (funext fun b => by cases b <;> assumption)

/-- Non-vacuity witness: projecting `R = {t : Fin 3 → Bool | ¬ (t 0 = false ∧ t 1 = true)}` drops
the dummy coordinate `2` (`conAt R 2 = Set.univ`), retains essential coordinates `0` and `1`, and
produces a critical relation `Q` on `S = {i | conAt R i ≠ Set.univ}` whose pullback equals `R`. -/
private example :
    let emptySig : AlgSig.{0} := ⟨FirstOrder.Language.empty, inferInstance, inferInstance⟩
    let A : Fin 3 → IdemAlg emptySig Bool := fun _ => ⟨fun f => f.elim, fun f => f.elim⟩
    let R : Set (Fin 3 → Bool) := {t | ¬ (t 0 = false ∧ t 1 = true)}
    let S : Set (Fin 3) := {i | conAt R i ≠ Set.univ}
    let Q : Set (∀ _ : S, Bool) := (fun t (i : S) => t i.val) '' R
    IsSubdirectPi R ∧ conAt R 2 = Set.univ ∧ (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧
      IsCriticalRel (fun i : S => A i.val) Q ∧ R = {t | (fun i : S => t i.val) ∈ Q} := by
  classical
  intro emptySig A R S Q
  have h0 : (0 : Fin 3) ∈ S := fun hU =>
    ((Set.eq_univ_iff_forall.mp hU (false, true)) ![false, true, false]).mpr (by decide) (by decide)
  have h1 : (1 : Fin 3) ∈ S := fun hU =>
    ((Set.eq_univ_iff_forall.mp hU (true, false)) ![false, true, false]).mpr (by decide) (by decide)
  have h2 : conAt R 2 = Set.univ := Set.eq_univ_of_forall fun ⟨_, _⟩ _ => by
    simp only [R, Set.mem_ofPred_eq, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  have hQchar : ∀ q : ∀ _ : S, Bool, q ∈ Q ↔ ¬ (q ⟨0, h0⟩ = false ∧ q ⟨1, h1⟩ = true) :=
    fun q => ⟨fun ⟨_, ht, hq⟩ => hq ▸ ht, fun hq =>
      ⟨fun i => if hi : i ∈ S then q ⟨i, hi⟩ else false,
        by simpa only [R, Set.mem_ofPred_eq, h0, h1, ↓reduceDIte] using hq,
        funext fun ⟨_, hi⟩ => by simp only [hi, ↓reduceDIte]⟩⟩
  have hconst : ∀ b : Bool, (fun _ : Fin 3 => b) ∈ R := fun b ⟨hf, ht⟩ => by
    cases b <;> contradiction
  let q₀ : ∀ _ : S, Bool := fun i => if i.val = 1 then true else false
  have hq₀ : ∀ q : ∀ _ : S, Bool, q ∈ Q ↔ q ≠ q₀ := fun q => by
    rw [hQchar]
    refine ⟨fun hq heq => hq (heq ▸ ⟨rfl, rfl⟩), fun hne ⟨ha, hb⟩ => hne (funext ?_)⟩
    rintro ⟨i, hi⟩
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | 2 => exact absurd h2 hi
  exact ⟨fun _ b => ⟨fun _ => b, hconst b, rfl⟩, h2, h0, h1,
    ⟨fun _ b => ⟨_, ⟨fun _ => b, hconst b, rfl⟩, rfl⟩,
      isMeetIrredSubalg_compl_singleton (fun _ f => f.elim) q₀ hq₀,
      conAt_compl_singleton_ne_univ q₀ hq₀⟩,
    Set.ext fun t => (hQchar fun i : S => t i.val).symm⟩

/-- Boundary witness: `R = Set.univ` is a subdirect subalgebra decomposing with `n = 0` critical
factors. -/
private example :
    let emptySig : AlgSig.{0} := ⟨FirstOrder.Language.empty, inferInstance, inferInstance⟩
    let A : Unit → IdemAlg emptySig Bool := fun _ => ⟨fun f => f.elim, fun f => f.elim⟩
    IsSubdirectPi (Set.univ : Set (Unit → Bool)) ∧
      ∃ (S : Fin 0 → Set Unit) (Q : ∀ k, Set (∀ _ : S k, Bool)),
        (∀ k, IsCriticalRel (fun i : S k => A i.val) (Q k)) ∧
        (Set.univ : Set (Unit → Bool)) = {t | ∀ k, (fun i : S k => t i.val) ∈ Q k} := by
  exact ⟨fun _ b => ⟨fun _ => b, trivial, rfl⟩, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
    Set.ext fun _ => ⟨fun _ k => k.elim0, fun _ => trivial⟩⟩

/-- Boundary witness: on the empty index type `Empty`, `R = ∅` is a subdirect subalgebra strictly
contained in `Set.univ` that is critical on `∅` and decomposes with `n = 1`, `S 0 = ∅`, and
`Q 0 = ∅`. -/
private example :
    let emptySig : AlgSig.{0} := ⟨FirstOrder.Language.empty, inferInstance, inferInstance⟩
    let α : Empty → Type := Empty.elim
    let A : ∀ i, IdemAlg emptySig (α i) := fun i => i.elim
    let R : Set (∀ i, α i) := ∅
    let S : Fin 1 → Set Empty := fun _ => ∅
    let Q : ∀ k, Set (∀ i : S k, α i.val) := fun _ => ∅
    IsSubdirectPi R ∧ (IdemAlg.pi A).IsSubalg R ∧ R ≠ Set.univ ∧
      (∀ k, IsCriticalRel (fun i : S k => A i.val) (Q k)) ∧
      R = {t | ∀ k, (fun i : S k => t i.val) ∈ Q k} := by
  intro emptySig α A R S Q
  refine ⟨fun i => i.elim, fun _ f => f.elim,
    fun hU => Set.notMem_empty (fun i : Empty => i.elim)
      (Set.eq_univ_iff_forall.mp hU (fun i : Empty => i.elim)), fun _ => ?_,
    Set.ext fun _ => ⟨fun h => h.elim, fun h => h 0⟩⟩
  refine ⟨fun i => i.property.elim,
    isMeetIrredSubalg_compl_singleton (fun _ f => f.elim) (fun i => i.property.elim)
      fun _ => ⟨False.elim, fun hne => hne (funext fun i => i.property.elim)⟩,
    fun i => i.property.elim⟩

end Cslib.Logic.Polymorphism.IdemAlg
