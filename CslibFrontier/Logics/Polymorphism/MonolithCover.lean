/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.MonolithBridge
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Monolith Cover Homomorphisms, Centralizer Transfer, and PC Congruence Meets

This module establishes five pure universal-algebra results for idempotent algebras `IdemAlg`:

1. **Global prime-cyclic monolith cover homomorphism**
   (`exists_coverHom_zmod_of_centralAbelianMonolith`): for a critical relation `R` rectangular at
   a finite special-WNU coordinate `i₀` (over finitely many finite algebras) and a strict
   congruence `conAt R i₀ ⊂ σstar` satisfying `TermCondition (A i₀) Set.univ σstar (conAt R i₀)`,
   the least strict subalgebra cover `Rstar` admits a `wnuOp m`-to-sum map into `ZMod p`
   (`p.Prime`) vanishing precisely on `R`.
2. **Local centralizer-class monolith cover homomorphism**
   (`exists_centralizer_coverHom_of_abelianMonolith`): for any subalgebra `R` surjective and
   rectangular at a finite special-WNU coordinate `i₀` and any strict abelian congruence
   `conAt R i₀ ⊂ σstar`, restricting `Rstar` to a single `centralizerCong` class of `a₀` gives a
   subalgebra admitting a `wnuOp m`-to-sum map into a finite `AddCommGroup` vanishing precisely
   on `R`. Both (1) and (2) share a saturated-block cover helper built on
   `exists_map_sum_of_termCondition_univ` and repaired via `sInter_strictCovers_subset_coordClose`.
3. **Centralizer congruence transfer** (`mem_centralizerCong_iff_of_isCriticalRel`): agreement
   modulo the centralizer of a unique congruence cover transfers between rectangular coordinates
   of a critical relation on tuples in `R`, without requiring distinct coordinates or abelian
   monoliths (delegating to `IsMonolithBridge.mem_centralizerCong_iff`).
4. **Additive term condition** (`termCondition_univ_id_of_injective_map_sum`): any injective
   representation carrying every basic operation to a finite sum in an `AddCancelCommMonoid`
   satisfies `TermCondition A Set.univ Set.univ SetRel.id`.
5. **Polynomially complete congruence meets** (`not_iInter_subset_of_isPolynomiallyComplete`): on
   a finite algebra `A` with a proper polynomially complete quotient `A / θ`, an intersection of
   congruences (over an arbitrary, possibly infinite index type) none of which lies in `θ` cannot
   lie in `θ`.

## Boundary behavior

* **Empty carrier:** `termCondition_univ_id_of_injective_map_sum` applies directly to empty
  carriers `α` without a nonemptiness assumption; `exists_centralizer_coverHom_of_abelianMonolith`
  takes a basepoint `a₀ : α i₀` (which together with surjectivity at `i₀` makes every `α i`
  nonempty, without requiring finiteness of `ι` or of coordinates `j ≠ i₀`).
* **Empty index family in congruence meets:** when `ι` is empty, `⋂ i, σ i = Set.univ`, so the
  properness hypothesis `θ ≠ Set.univ` is essential in
  `not_iInter_subset_of_isPolynomiallyComplete`.
* **Arity `m = 1`:** `IsSpecialWNUTerm (wnuTerm 1)` is uninhabited (since `2 ≤ m`), while
  `termCondition_univ_id_of_injective_map_sum` and `not_iInter_subset_of_isPolynomiallyComplete`
  apply to arbitrary positive-arity signatures `AlgSig`.

## Provenance

Independent universal-algebraic formulation motivated by abelian monolith covers, centralizer
congruences, and polynomially complete congruence meets in finite-domain CSP dichotomy proofs.
Background universal-algebraic and polymorphism notions follow [Barto and Kozik][BartoKozik2012],
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981].

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.exists_coverHom_zmod_of_centralAbelianMonolith`
* `Cslib.Logic.Polymorphism.IdemAlg.exists_centralizer_coverHom_of_abelianMonolith`
* `Cslib.Logic.Polymorphism.IdemAlg.mem_centralizerCong_iff_of_isCriticalRel`
* `Cslib.Logic.Polymorphism.IdemAlg.termCondition_univ_id_of_injective_map_sum`
* `Cslib.Logic.Polymorphism.IdemAlg.not_iInter_subset_of_isPolynomiallyComplete`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.Logic Cslib.Logic.Polymorphism FirstOrder.Language

universe u v w

/-! ### Saturated-block cover homomorphism and simple-subgroup reduction -/

/-- Shared cover-homomorphism constructor on any subalgebra `E` of the ambient strict-cover
intersection whose `i₀`-coordinates lie in a `δ`-saturated subalgebra `B` satisfying
`TermCondition (A i₀) (B ×ˢ B) δ (conAt R i₀)`. -/
private theorem cover_on_block {m : ℕ} [NeZero m] {ι : Type u} [DecidableEq ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg (wnuSig m) (α i)) {R : Set (∀ i, α i)}
    (hR : (pi A).IsSubalg R) (i₀ : ι) [Finite (α i₀)]
    (hsur : ∀ a : α i₀, ∃ t ∈ R, t i₀ = a) (hrect : IsRectangularAt R i₀)
    (hw : (A i₀).IsSpecialWNUTerm (wnuTerm m)) {δ : SetRel (α i₀) (α i₀)}
    (hd : (A i₀).IsCong δ) (hss : conAt R i₀ ⊂ δ)
    {B : Set (α i₀)} (hB : (A i₀).IsSubalg B)
    (hsat : ∀ a b, b ∈ B → (a, b) ∈ δ → a ∈ B)
    (htc : (A i₀).TermCondition (B ×ˢ B) δ (conAt R i₀))
    {E : Set (∀ i, α i)} (hE : (pi A).IsSubalg E)
    (hcov : E ⊆ ⋂₀ {R' | (pi A).IsSubalg R' ∧ R ⊂ R'}) (hmem : ∀ t ∈ E, t i₀ ∈ B) :
    ∃ (G : Type v) (_ : Finite G) (_ : AddCommGroup G) (g : E → G),
      (∀ u : Fin m → E, g (hE.subtypeAlg.op (wnuOp m) u) = ∑ k, g (u k)) ∧
      ∀ t : E, g t = 0 ↔ t.val ∈ R := by
  classical
  obtain ⟨hc, hrepair⟩ := isCong_conAt_of_isRectangularAt A hR hsur hrect
  have htcB : hB.subtypeAlg.TermCondition Set.univ
      {p : B × B | (p.1.val, p.2.val) ∈ δ} {p : B × B | (p.1.val, p.2.val) ∈ conAt R i₀} := by
    intro n t a b x y _ hxy h
    have hev (c : B) (z : Fin n → B) := (hB.subtypeAlg_eval_val t (Fin.cons c z)).trans
      (congrArg ((A i₀).eval t) (Fin.comp_cons Subtype.val c z))
    simp only [Set.mem_ofPred_eq, hev] at h ⊢
    exact htc n t a.val b.val _ _ ⟨a.property, b.property⟩ hxy h
  obtain ⟨G, _, _, f, hop, hz, he⟩ := exists_map_sum_of_termCondition_univ hB.subtypeAlg
    (hw.subtype hB) (hc.restrict hB) (hd.restrict hB) htcB
  have repair (t : E) : ∃ p : {p : B × B // (p.1.val, p.2.val) ∈ δ},
      Function.update t.val i₀ p.val.1.val ∈ R ∧ p.val.2.val = t.val i₀ :=
    let ⟨a, ha, haδ⟩ := sInter_strictCovers_subset_coordClose A hR i₀ hd hss.2 (hcov t.property)
    ⟨⟨(⟨a, hsat _ _ (hmem _ t.property) haδ⟩, ⟨_, hmem _ t.property⟩), haδ⟩, ha, rfl⟩
  choose p hp ep using repair
  refine ⟨G, inferInstance, inferInstance, f ∘ p, fun u => ?_, fun t => ?_⟩
  · refine (he (p _) ((hd.restrict hB).2.subtypeAlg.op (wnuOp m) (p ∘ u))
      ((hrepair _ _).mpr ⟨_, hp _, update_pi_op A (wnuOp m) (fun k => (u k).val) i₀ _ ▸
        hR.op_mem (wnuOp m) _ fun k => hp (u k)⟩)
      (by
        have heq : (p (hE.subtypeAlg.op (wnuOp m) u)).val.2 =
            ((hd.restrict hB).2.subtypeAlg.op (wnuOp m) (p ∘ u)).val.2 :=
          Subtype.ext <| (ep _).trans (congrArg ((A i₀).op (wnuOp m)) <|
            funext fun k => (ep (u k)).symm)
        rw [heq]
        exact (hc.restrict hB).1.refl _)).trans
      (hop (p ∘ u))
  · simp only [Function.comp_apply, hz, Set.mem_ofPred_eq, ep t]
    exact ⟨fun h => by simpa only [Function.update_eq_self] using (h t.val).mp (hp t),
      fun ht => (hrepair _ _).mpr ⟨t.val, hp t, by rwa [Function.update_eq_self]⟩⟩

/-- When `R` is nonempty and strictly contained in `Rstar = ⋂₀ {R' | IsSubalg R' ∧ R ⊂ R'}`, the
image of a `wnuOp m`-to-sum map `g : Rstar → G` into an `AddCommGroup` vanishing precisely on `R`
is a simple additive subgroup, hence isomorphic to `ZMod p` for a prime `p`. -/
private theorem exists_zmod_of_minCover_map_sum {m : ℕ} [NeZero m] {ι : Type u} {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i)) {R : Set (∀ i, α i)}
    {Rstar : Set (∀ i, α i)} (hRdef : Rstar = ⋂₀ {R' | (pi A).IsSubalg R' ∧ R ⊂ R'})
    (hRsub : (pi A).IsSubalg Rstar) (hRss : R ⊂ Rstar) (hne_R : R.Nonempty) (hm2 : 2 ≤ m)
    {G : Type v} [AddCommGroup G] {g : Rstar → G}
    (hg_op : ∀ t : Fin m → Rstar, g (hRsub.subtypeAlg.op (wnuOp m) t) = ∑ k : Fin m, g (t k))
    (hg0 : ∀ t : Rstar, g t = 0 ↔ t.val ∈ R) :
    ∃ (p : ℕ) (_ : p.Prime) (f : Rstar → ZMod p),
      (∀ t : Fin m → Rstar, f (hRsub.subtypeAlg.op (wnuOp m) t) = ∑ k : Fin m, f (t k)) ∧
      ∀ x : Rstar, f x = 0 ↔ x.val ∈ R := by
  have h0_mem : (0 : G) ∈ Set.range g :=
    let ⟨t, ht⟩ := hne_R
    ⟨⟨t, hRss.subset ht⟩, (hg0 ⟨t, hRss.subset ht⟩).mpr ht⟩
  let H : AddSubgroup G := Cslib.ForMathlib.AddSubgroup.shiftAddSubgroup (R := Set.range g)
    (fun _ _ _ ⟨ta, ha⟩ ⟨tu, hu⟩ ⟨tb, hb⟩ =>
      (maltsev_mem_of_map_sum hm2 hg_op (isSubalg_univ _) (Set.mem_univ ta) (Set.mem_univ tu)
        (Set.mem_univ tb)).imp fun _ ⟨_, hw⟩ => by simpa only [ha, hu, hb] using hw) h0_mem
  have hmemH {x : G} : x ∈ H ↔ x ∈ Set.range g :=
    Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup.trans (by rw [zero_add])
  let mkH (t : Rstar) : H := ⟨g t, hmemH.mpr ⟨t, rfl⟩⟩
  have hnt : Nontrivial H := by
    obtain ⟨t₁, ht₁s, ht₁r⟩ := Set.exists_of_ssubset hRss
    exact ⟨0, mkH ⟨t₁, ht₁s⟩,
      fun h => ht₁r ((hg0 ⟨t₁, ht₁s⟩).mp (congrArg Subtype.val h).symm)⟩
  have : IsSimpleAddGroup H :=
    { toNontrivial := hnt
      eq_bot_or_eq_top_of_normal := fun K _ => by
        by_cases hK : K = ⊥
        · exact Or.inl hK
        · right
          let R' : Set (∀ i, α i) := {t | ∃ ht : t ∈ Rstar, mkH ⟨t, ht⟩ ∈ K}
          have hR'sub : (pi A).IsSubalg R' := by
            rintro n ⟨hn⟩ ts hts
            subst n
            choose ht hk using hts
            refine ⟨hRsub.op_mem (wnuOp m) ts ht, ?_⟩
            have heq : (∑ i : Fin m, mkH ⟨ts i, ht i⟩) =
                mkH ⟨(pi A).op (wnuOp m) ts, hRsub.op_mem (wnuOp m) ts ht⟩ :=
              Subtype.ext <| (map_sum H.subtype _ Finset.univ).trans
                (hg_op fun i => ⟨ts i, ht i⟩).symm
            exact heq ▸ K.sum_mem fun i _ => hk i
          have hR'le : R ⊆ R' := fun t ht => ⟨hRss.subset ht,
            (Subtype.ext ((hg0 ⟨t, hRss.subset ht⟩).mpr ht) :
              mkH ⟨t, hRss.subset ht⟩ = 0) ▸ K.zero_mem⟩
          have hR'ne : R ≠ R' := fun heq => hK <| eq_bot_iff.mpr fun ⟨x, hx⟩ hxK => by
            obtain ⟨t, rfl⟩ := hmemH.mp hx
            exact AddSubgroup.mem_bot.mpr <| Subtype.ext <|
              (hg0 t).mpr <| (Set.ext_iff.mp heq t.val).mpr ⟨t.property, hxK⟩
          have hRstar_le : Rstar ⊆ R' := fun t ht =>
            (hRdef ▸ ht) R' ⟨hR'sub, Set.ssubset_iff_subset_ne.mpr ⟨hR'le, hR'ne⟩⟩
          exact eq_top_iff.mpr fun ⟨x, hx⟩ _ => by
            obtain ⟨t, rfl⟩ := hmemH.mp hx
            exact (hRstar_le t.property).choose_spec }
  have hp : (Nat.card H).Prime := IsSimpleAddGroup.prime_card
  let eH : H ≃+ ZMod (Nat.card H) := (zmodAddCyclicAddEquiv (G := H) inferInstance).symm
  refine ⟨Nat.card H, hp, fun t => eH (mkH t), fun ts => ?_, fun t => ?_⟩
  · rw [← map_sum eH]
    exact congrArg eH (Subtype.ext <| (hg_op ts).trans
      (map_sum H.subtype (mkH ∘ ts) Finset.univ).symm)
  · exact ⟨fun h => (hg0 t).mp (congrArg Subtype.val (eH.injective (h.trans eH.map_zero.symm))),
      fun h => (congrArg eH (Subtype.ext ((hg0 t).mpr h))).trans eH.map_zero⟩

/-! ### Lookup-diagonalization separation for polynomially complete quotients -/

/-- A lifted lookup operation cannot preserve two equivalences whose intersection forces
agreement in the quotient while each individually allows distinct quotient values. -/
private theorem lookup_separation {α β : Type*} (q : α → β)
    {R S : α → α → Prop} (hr : Equivalence R) (hs : Equivalence S)
    {a b c d : α} (hab : R a b) (hab' : q a ≠ q b) (hcd : S c d) (hcd' : q c ≠ q d)
    (lift : ∀ f : ((α ⊕ α) → β) → β, ∃ g : ((α ⊕ α) → α) → α,
      (∀ x, q (g x) = f (q ∘ x)) ∧
      (∀ x y, (∀ i, R (x i) (y i)) → R (g x) (g y)) ∧
      (∀ x y, (∀ i, S (x i) (y i)) → S (g x) (g y)))
    (le : ∀ x y, R x y → S x y → q x = q y) : False := by
  classical
  let f (z : α ⊕ α → β) :=
    if ∃ i : α, z (.inl i) = q b ∧ z (.inr i) = q d then q b else q a
  obtain ⟨g, hg, gr, gs⟩ := lift f
  let v (U : α → Prop) (j : α) : α ⊕ α → α :=
    Sum.elim (fun i => if U i then b else a) (fun i => if i = j then d else c)
  let M (U : α → Prop) (j : α) := g (v U j)
  have read (U : α → Prop) (j : α) : q (M U j) = q b ↔ U j := by
    dsimp only [M]
    rw [hg]
    have key : (∃ i : α, (q ∘ v U j) (.inl i) = q b ∧ (q ∘ v U j) (.inr i) = q d) ↔ U j := by
      constructor
      · rintro ⟨i, h, h'⟩
        have e : i = j := Classical.byContradiction fun hn =>
          hcd' (by simpa only [v, Function.comp_apply, Sum.elim_inr, hn, ↓reduceIte] using h')
        subst i
        exact Classical.byContradiction fun hn =>
          hab' (by simpa only [v, Function.comp_apply, Sum.elim_inl, hn, ↓reduceIte] using h)
      · exact fun h => ⟨j, by simp only [v, Function.comp_apply, Sum.elim_inl, h, ↓reduceIte],
          by simp only [v, Function.comp_apply, Sum.elim_inr, ↓reduceIte]⟩
    simp only [f, key]
    by_cases h : U j
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, hab']
  have row (U V : α → Prop) (j : α) : R (M U j) (M V j) := by
    apply gr
    rintro (i | i)
    · dsimp only [v, Sum.elim_inl]
      split <;> split <;> first | exact hr.refl _ | exact hab | exact hr.symm hab
    · exact hr.refl _
  have col (U : α → Prop) (i j : α) : S (M U i) (M U j) := by
    apply gs
    rintro (k | k)
    · exact hs.refl _
    · dsimp only [v, Sum.elim_inr]
      split <;> split <;> first | exact hs.refl _ | exact hcd | exact hs.symm hcd
  have recover (U V : α → Prop) (e : M U a = M V a) (j : α) : U j ↔ V j := by
    have h : S (M U j) (M V j) := hs.trans (col U j a) (e.symm ▸ col V a j)
    rw [← read U j, ← read V j, le _ _ (row U V j) h]
  exact Function.cantor_injective (fun U : Set α => M (· ∈ U) a) fun U V e =>
    Set.ext (recover (· ∈ U) (· ∈ V) e)

/-! ### Headline theorems -/

public section

/-- For a critical relation `R` rectangular at `i₀` over finite special-WNU algebras and any strict
congruence `conAt R i₀ ⊂ σstar` satisfying `TermCondition (A i₀) Set.univ σstar (conAt R i₀)`, the
least strict subalgebra cover `Rstar` admits a `wnuOp m`-to-sum map into `ZMod p` (`p.Prime`)
vanishing precisely on `R`. -/
theorem exists_coverHom_zmod_of_centralAbelianMonolith {m : ℕ} [NeZero m]
    {ι : Type u} [DecidableEq ι] [Finite ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg (wnuSig m) (α i)) {R : Set (∀ i, α i)}
    (hcrit : IsCriticalRel A R) (i₀ : ι) (hrect : IsRectangularAt R i₀)
    (hw : (A i₀).IsSpecialWNUTerm (wnuTerm m))
    {σstar : SetRel (α i₀) (α i₀)} (hσs : (A i₀).IsCong σstar)
    (hss : conAt R i₀ ⊂ σstar)
    (htc : TermCondition (A i₀) Set.univ σstar (conAt R i₀)) :
    let Rstar := ⋂₀ {R' | (IdemAlg.pi A).IsSubalg R' ∧ R ⊂ R'}
    ∃ (hRstar : (IdemAlg.pi A).IsSubalg Rstar) (p : ℕ) (_ : p.Prime)
      (f : Rstar → ZMod p),
      R ⊂ Rstar ∧
      (∀ t : Fin m → Rstar, f (hRstar.subtypeAlg.op (wnuOp m) t) = ∑ k : Fin m, f (t k)) ∧
      ∀ x : Rstar, f x = 0 ↔ x.val ∈ R := by
  intro Rstar
  obtain ⟨hRsub, hRss, _⟩ := hcrit.2.1.uniqueCover_spec
  obtain ⟨G, _, _, g, hg_op, hg0⟩ := cover_on_block A hcrit.2.1.1 i₀ (hcrit.1 i₀) hrect hw hσs hss
    (isSubalg_univ _) (fun _ _ _ _ => trivial)
    (fun n t a b x y _ => htc n t a b x y trivial) hRsub (fun _ h => h) (fun _ _ => trivial)
  have hne_R : R.Nonempty := by
    cases isEmpty_or_nonempty (α i₀) with
    | inl h => exact (hcrit.2.1.2.1 (Set.eq_univ_of_forall fun t => (h.false (t i₀)).elim)).elim
    | inr h =>
      obtain ⟨a⟩ := h
      obtain ⟨t, ht, _⟩ := hcrit.1 i₀ a
      exact ⟨t, ht⟩
  obtain ⟨p, hp, f, hf_op, hf0⟩ :=
    exists_zmod_of_minCover_map_sum A (Rstar := Rstar) rfl hRsub hRss hne_R hw.1.1 hg_op hg0
  exact ⟨hRsub, p, hp, f, hRss, hf_op, hf0⟩

/-- For a subalgebra `R` surjective and rectangular at a finite special-WNU coordinate `i₀` and any
strict abelian congruence `conAt R i₀ ⊂ σstar`, restricting the intersection `Rstar` of strict
subalgebra covers to a single centralizer class of `a₀` yields a subalgebra admitting a
`wnuOp m`-to-sum map into a finite additive abelian group vanishing precisely on `R`. -/
theorem exists_centralizer_coverHom_of_abelianMonolith {m : ℕ} [NeZero m]
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i)) {R : Set (∀ i, α i)}
    (hR : (pi A).IsSubalg R) (i₀ : ι) [Finite (α i₀)]
    (hsur : ∀ a : α i₀, ∃ t ∈ R, t i₀ = a) (hrect : IsRectangularAt R i₀)
    (hw : (A i₀).IsSpecialWNUTerm (wnuTerm m))
    {σstar : SetRel (α i₀) (α i₀)} (hσs : (A i₀).IsCong σstar)
    (hss : conAt R i₀ ⊂ σstar)
    (hab : IsAbelianOver (A i₀) σstar (conAt R i₀)) (a₀ : α i₀) :
    let Rstar := ⋂₀ {R' | (pi A).IsSubalg R' ∧ R ⊂ R'}
    let E := {t ∈ Rstar | (a₀, t i₀) ∈ centralizerCong (A i₀) (conAt R i₀) σstar}
    ∃ (hE : (pi A).IsSubalg E) (G : Type v) (_ : AddCommGroup G) (_ : Finite G)
      (f : E → G),
      (∀ t : Fin m → E, f (hE.subtypeAlg.op (wnuOp m) t) = ∑ k : Fin m, f (t k)) ∧
      ∀ x : E, f x = 0 ↔ x.val ∈ R := by
  intro Rstar E
  have hc := (isCong_conAt_of_isRectangularAt A hR hsur hrect).1
  let ζ := centralizerCong (A i₀) (conAt R i₀) σstar
  obtain ⟨hζ, _, hspec⟩ := isCong_centralizerCong_spec (A i₀) hc hσs.1.refl
  have hle : σstar ⊆ ζ := (hspec σstar hσs).mp hab
  let B := {b | (a₀, b) ∈ ζ}
  have hB : (A i₀).IsSubalg B := hζ.isSubalg_class a₀
  have hE : (pi A).IsSubalg E := fun _ o x hx =>
    ⟨fun S hS => hS.1.op_mem o x (fun i => (hx i).1 S hS),
      hB.op_mem o (fun i => x i i₀) (fun i => (hx i).2)⟩
  have htc : (A i₀).TermCondition (B ×ˢ B) σstar (conAt R i₀) := by
    intro n t a b x y h hxy e
    have h' : (a, b) ∈ ζ := hζ.1.trans (hζ.1.symm h.1) h.2
    exact (h' n t x y hxy).mp e
  obtain ⟨G, _, _, f, hop, hz⟩ := cover_on_block A hR i₀ hsur hrect hw hσs hss hB
    (fun _ _ hb e => hζ.1.trans hb (hζ.1.symm (hle e))) htc hE
    (fun _ h => h.1) (fun _ h => h.2)
  exact ⟨hE, G, inferInstance, inferInstance, f, hop, hz⟩

/-- Agreement modulo the centralizer of a unique cover transfers between rectangular coordinates
of a critical relation. -/
theorem mem_centralizerCong_iff_of_isCriticalRel {m : ℕ} [NeZero m]
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    {R : Set (∀ i, α i)} (hcrit : IsCriticalRel A R) {i j : ι}
    (hri : IsRectangularAt R i) (hrj : IsRectangularAt R j)
    (hwi : (A i).IsSpecialWNUTerm (wnuTerm m))
    (hwj : (A j).IsSpecialWNUTerm (wnuTerm m))
    {σi σj : SetRel _ _}
    (hci : (A i).IsCong σi ∧ conAt R i ⊂ σi ∧
      ∀ θ, (A i).IsCong θ → conAt R i ⊂ θ → σi ⊆ θ)
    (hcj : (A j).IsCong σj ∧ conAt R j ⊂ σj ∧
      ∀ θ, (A j).IsCong θ → conAt R j ⊂ θ → σj ⊆ θ)
    {t₁ t₂ : ∀ k, α k} (ht₁ : t₁ ∈ R) (ht₂ : t₂ ∈ R) :
    (t₁ i, t₂ i) ∈ centralizerCong (A i) (conAt R i) σi ↔
    (t₁ j, t₂ j) ∈ centralizerCong (A j) (conAt R j) σj := by
  by_cases hij : i = j
  · subst j
    rw [Set.Subset.antisymm (hci.2.2 _ hcj.1 hcj.2.1) (hcj.2.2 _ hci.1 hci.2.1)]
  have hconi := (isCong_conAt_of_isRectangularAt A hcrit.2.1.1 (hcrit.1 i) hri).1
  have hconj := (isCong_conAt_of_isRectangularAt A hcrit.2.1.1 (hcrit.1 j) hrj).1
  have hbr := isMonolithBridge_criticalBridge A hcrit hij hri hrj hci.1 hci.2.1 hcj.1 hcj.2.1
  have hd (t : ∀ k, α k) (ht : t ∈ R) : ((t i, t i), (t j, t j)) ∈ criticalBridge R i j :=
    ⟨t, by simp only [Function.update_eq_self, ht], by simp only [Function.update_eq_self, ht]⟩
  exact hbr.mem_centralizerCong_iff hwi hwj hconi hconj hci hcj (hd t₁ ht₁) (hd t₂ ht₂)

/-- An injective representation by finite sums in an additive cancellative commutative monoid
implies the abelian term condition. -/
theorem termCondition_univ_id_of_injective_map_sum {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {G : Type v} [AddCancelCommMonoid G] {e : α → G}
    (hinj : Function.Injective e)
    (he : ∀ {r : ℕ} (o : sig.toLanguage.Functions r) (z : Fin r → α),
      e (A.op o z) = ∑ i, e (z i)) :
    TermCondition A Set.univ Set.univ SetRel.id := by
  intro n t a b x y _ _ h
  have rect (s : sig.toLanguage.Term (Fin (n + 1))) :
      e (A.eval s (Fin.cons a x)) + e (A.eval s (Fin.cons b y)) =
      e (A.eval s (Fin.cons a y)) + e (A.eval s (Fin.cons b x)) := by
    induction s with
    | var i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact add_comm (e (x j)) (e (y j))
    | func o ts ih =>
      simp only [eval, FirstOrder.Language.Term.realize_func, funMap_toStructure, he,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => ih i
  rw [SetRel.mem_id] at h ⊢
  have hr := rect t
  rw [h] at hr
  exact hinj (add_left_cancel hr).symm

/-- For a finite algebra with a proper polynomially complete quotient, if an intersection of
congruences is contained in the kernel, some member is already contained in the kernel. -/
theorem not_iInter_subset_of_isPolynomiallyComplete {sig : AlgSig.{w}} {α : Type u} {ι : Type v}
    [Finite α] {A : IdemAlg sig α} {θ : SetRel α α} (hθ : A.IsCong θ) (hne : θ ≠ Set.univ)
    (hPC : hθ.quotAlg.IsPolynomiallyComplete) (σ : ι → SetRel α α)
    (hσ : ∀ i, A.IsCong (σ i)) (hnot : ∀ i, ¬ σ i ⊆ θ) : ¬ (⋂ i, σ i) ⊆ θ := by
  classical
  let K : Set (SetRel α α) := {R | A.IsCong R ∧ ¬ R ⊆ θ}
  have hu : Set.univ ∈ K := ⟨isCong_univ A, fun h => hne (Set.eq_univ_of_forall fun p =>
    h (Set.mem_univ p))⟩
  obtain ⟨R, hR, hmin⟩ := (Set.toFinite K).exists_minimal ⟨_, hu⟩
  have hsub (i : ι) : R ⊆ σ i := by
    have hr : A.IsCong R := hR.1
    have hs := hσ i
    suffices h : ¬ R ∩ σ i ⊆ θ from
      (show R ⊆ R ∩ σ i from hmin (show R ∩ σ i ∈ K from ⟨hr.inter hs, h⟩)
        Set.inter_subset_left).trans Set.inter_subset_right
    intro le
    obtain ⟨⟨a, b⟩, hab, hab'⟩ := Set.not_subset.mp hR.2
    obtain ⟨⟨c, d⟩, hcd, hcd'⟩ := Set.not_subset.mp (hnot i)
    let q := Quotient.mk hθ.setoid
    refine lookup_separation q hr.1 hs.1 (a := a) (b := b) (c := c) (d := d)
      hab (fun e => hab' (Quotient.exact e)) hcd (fun e => hcd' (Quotient.exact e)) ?_
      (fun x y hx hy => Quotient.sound (le (show (x, y) ∈ R ∩ σ i from ⟨hx, hy⟩)))
    intro f
    let : Fintype α := Fintype.ofFinite α
    let e := Fintype.equivFin (α ⊕ α)
    obtain ⟨t, ht⟩ := hPC (Fintype.card (α ⊕ α)) fun z => f (z ∘ e)
    let v (x : α ⊕ α → α) : Fin (Fintype.card (α ⊕ α)) ⊕ Quotient hθ.setoid → α :=
      Sum.elim (x ∘ e.symm) (@Quotient.out α hθ.setoid)
    have preserve {P : SetRel α α} (hP : A.IsCong P) (x y : α ⊕ α → α)
        (h : ∀ j, (x j, y j) ∈ P) : (A.eval t (v x), A.eval t (v y)) ∈ P :=
      hP.eval_mem t (Sum.rec (fun k => h (e.symm k)) fun z => hP.1.refl _)
    refine ⟨fun x => A.eval t (v x), ?_, preserve hr, preserve hs⟩
    intro x
    have eq : (fun j => q (v x j)) = Sum.elim (q ∘ x ∘ e.symm) id :=
      funext (Sum.rec (fun _ => rfl) (@Quotient.out_eq α hθ.setoid))
    exact (hθ.quotAlg_eval_mk t (v x)).symm.trans ((congrArg (hθ.quotAlg.eval t) eq).trans
      ((ht (q ∘ x ∘ e.symm)).trans (congrArg f (funext fun j =>
        congrArg (q ∘ x) (e.symm_apply_apply j)))))
  exact fun h => hR.2 (fun _ hp => h (Set.mem_iInter.mpr fun i => hsub i hp))

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness for `termCondition_univ_id_of_injective_map_sum`: the ternary-sum `ZMod 2`
algebra satisfies the global abelian term condition. -/
private example :
    TermCondition
      (wnuAlg 3 (fun x : Fin 3 → ZMod 2 => ∑ k : Fin 3, x k) fun a => by fin_cases a <;> rfl)
      Set.univ Set.univ SetRel.id := by
  refine termCondition_univ_id_of_injective_map_sum (e := id) Function.injective_id ?_
  rintro r ⟨hr⟩ z
  subst r
  rfl

/-- Boundary witness for `not_iInter_subset_of_isPolynomiallyComplete`: without `θ ≠ Set.univ`,
the empty family `σ : Empty → SetRel Unit Unit` satisfies all remaining hypotheses while
`(⋂ i, σ i) ⊆ Set.univ`. -/
private example {sig : AlgSig} (A : IdemAlg sig Unit) :
    (isCong_univ A).quotAlg.IsPolynomiallyComplete ∧
      (∀ i : Empty, A.IsCong i.elim) ∧ (∀ i : Empty, ¬ (i.elim : SetRel Unit Unit) ⊆ Set.univ) ∧
      (⋂ i : Empty, (i.elim : SetRel Unit Unit)) ⊆ Set.univ :=
  ⟨fun _ f => ⟨.var (Sum.inr (Quotient.mk (isCong_univ A).setoid ())), fun x =>
      Quotient.inductionOn (f x) fun _ => Quotient.sound trivial⟩,
    isEmptyElim, isEmptyElim, Set.subset_univ _⟩

end Cslib.Logic.Polymorphism.IdemAlg
