/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Galois.Basic

import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.KummerAndArtinSchreier
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Explicit Radical Towers and Galois's Solvability Criterion

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of finite radical extension towers, the unconditional forward Abel–Ruffini direction
(all characteristics), Galois's two-way characteristic-`0` solvability criterion via Kummer theory,
and Cardano–Ferrari–Lagrange solvability for polynomials of degree at most `4`.

## Main definitions

* `Cslib.FieldTheory.AbelRuffiniAndGalois.IsRadicalIntermediate`: inductive predicate for finite
  radical towers `F ≤ E` obtained by repeatedly adjoining `n`-th roots (`n ≥ 1`).
* `Cslib.FieldTheory.AbelRuffiniAndGalois.IsSolvableByRadicals`: a polynomial `f ∈ K[X]` splits
  inside some finite radical tower over `K`.

## Main results

* `Cslib.FieldTheory.AbelRuffiniAndGalois.isSolvable_gal_of_radical`: if `f` splits in a finite
  radical tower over `K` (in arbitrary characteristic), then `Gal(f / K)` is solvable.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.galois_solvableByRadicals_iff`: over a
  characteristic-`0` field `K`, `f ∈ K[X]` is solvable by radicals iff `Gal(f / K)` is solvable.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.isSolvableByRadicals_of_natDegree_le_four`: every
  polynomial of degree `≤ 4` over a characteristic-`0` field is solvable by radicals.

## Implementation notes

* The forward direction embeds every finite radical tower into Mathlib's `solvableByRad K E` and
  factors `f` into prime factors over the UFD `K[X]`.
* The converse adjoins a primitive `[f.SplittingField : K]`-th root of unity first, then descends
  along normal subgroups of prime index in a finite solvable group via
  `kummer_prime_irred_and_cyclic_iff`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.AbelRuffiniAndGalois

universe u v

/-- Explicit finite radical extension tower `F` over `K` inside an ambient field `E`. -/
inductive IsRadicalIntermediate {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] : IntermediateField K E → Prop where
  | base : IsRadicalIntermediate ⊥
  | step (F : IntermediateField K E) (α : E) (n : ℕ) :
      IsRadicalIntermediate F → 1 ≤ n → α ^ n ∈ F →
      IsRadicalIntermediate (IntermediateField.adjoin K ((F : Set E) ∪ {α}))

/-- A polynomial `f ∈ K[X]` is solvable by radicals over `K` if it splits in some finite radical
tower `F ≤ E` over `K`. -/
@[expose] def IsSolvableByRadicals (K : Type u) [Field K] (f : Polynomial K) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (F : IntermediateField K E),
    IsRadicalIntermediate F ∧ (f.map (algebraMap K F)).Splits

section SolvableTowerHelpers

private theorem le_solvableByRad_of_isRadicalIntermediate {K : Type u} {E : Type v}
    [Field K] [Field E] [Algebra K E] {F : IntermediateField K E}
    (hrad : IsRadicalIntermediate F) : F ≤ solvableByRad K E := by
  induction hrad with
  | base => exact bot_le
  | step F α n _ hn hpow ih =>
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with hxF | hxα
    · exact ih hxF
    · rw [Set.mem_singleton_iff.mp hxα]
      exact solvableByRad.rad_mem (by omega) (ih hpow)

private theorem exists_subgroup_prime_index_of_comm {Q : Type u} [CommGroup Q] [Finite Q]
    [Nontrivial Q] : ∃ (p : ℕ) (M : Subgroup Q), p.Prime ∧ M.index = p := by
  have hstrong : ∀ m : ℕ, ∀ (G : Type u) [CommGroup G] [Finite G] [Nontrivial G],
      Nat.card G = m → ∃ (p : ℕ) (M : Subgroup G), p.Prime ∧ M.index = p := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro G _ _ _ hcard
      -- Pick an element `y` of prime order `q` and quotient by `S = ⟨y⟩`.
      obtain ⟨x, hx1⟩ := exists_ne (1 : G)
      have hord_pos : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_of_finite x)
      have hord_ne1 : orderOf x ≠ 1 := fun h1 => hx1 (orderOf_eq_one_iff.mp h1)
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
      let y : G := x ^ (orderOf x / q)
      have hy_ord : orderOf y = q := by
        rw [orderOf_pow' x (Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd hord_pos hqdvd⟩)]
        have hmul : q * (orderOf x / q) = orderOf x := Nat.mul_div_cancel' hqdvd
        have hgcd : Nat.gcd (orderOf x) (orderOf x / q) = orderOf x / q :=
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd hqdvd)
        rw [hgcd, Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hord_pos hqdvd) hq.pos)
          hmul.symm]
      let S : Subgroup G := Subgroup.zpowers y
      have hS_card : Nat.card S = q := by rw [Nat.card_zpowers, hy_ord]
      by_cases hStop : S = ⊤
      · refine ⟨q, ⊥, hq, ?_⟩
        have hG : Nat.card G = q := by
          rw [← hS_card, hStop]
          exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
        rw [Subgroup.index_bot, hG]
      · obtain ⟨g, hg⟩ : ∃ g : G, g ∉ S := by
          by_contra h
          push Not at h
          exact hStop (eq_top_iff.mpr fun z _ => h z)
        have : Nontrivial (G ⧸ S) :=
          ⟨⟨QuotientGroup.mk' S g, 1, fun h1 => hg (QuotientGroup.ker_mk' S ▸ h1)⟩⟩
        have hcard_mul : Nat.card S * Nat.card (G ⧸ S) = Nat.card G := by
          rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
        have hcard_lt : Nat.card (G ⧸ S) < m := by
          have hposQ : 0 < Nat.card (G ⧸ S) := Nat.card_pos
          have hq2 := hq.two_le
          rw [hS_card, hcard] at hcard_mul
          nlinarith
        obtain ⟨p, M, hp, hMidx⟩ := ih (Nat.card (G ⧸ S)) hcard_lt (G ⧸ S) rfl
        refine ⟨p, M.comap (QuotientGroup.mk' S), hp, ?_⟩
        rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective S), hMidx]
  exact hstrong (Nat.card Q) Q rfl

private theorem exists_normal_subgroup_prime_index_of_isSolvable {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (p : ℕ) (N : Subgroup G), N.Normal ∧ p.Prime ∧ N.index = p := by
  let H : Subgroup G := _root_.commutator G
  have hH_lt : H < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := G)
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
    by_contra h
    push Not at h
    exact ne_of_lt hH_lt (eq_top_iff.mpr fun z _ => h z)
  have : Nontrivial (G ⧸ H) :=
    ⟨⟨QuotientGroup.mk' H g, 1, fun h1 => hg (QuotientGroup.ker_mk' H ▸ h1)⟩⟩
  have hcomm : ∀ a b : G ⧸ H, a * b = b * a :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl).is_comm.comm
  let instCG : CommGroup (G ⧸ H) := { (inferInstance : Group (G ⧸ H)) with mul_comm := hcomm }
  obtain ⟨p, M, hp, hMidx⟩ := @exists_subgroup_prime_index_of_comm (G ⧸ H) instCG _ _
  have : M.Normal := ⟨fun n hn g => by
    rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  refine ⟨p, M.comap (QuotientGroup.mk' H), inferInstance, hp, ?_⟩
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H), hMidx]

private theorem exists_primitiveRoot_splittingField_X_pow_sub_one {L : Type u} [Field L]
    [CharZero L] {n : ℕ} (hn : 1 ≤ n) :
    ∃ ζ : (Polynomial.X ^ n - 1 : Polynomial L).SplittingField, IsPrimitiveRoot ζ n := by
  let E := (Polynomial.X ^ n - 1 : Polynomial L).SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : NeZero n := ⟨by omega⟩
  have : DecidableEq E := Classical.decEq E
  have hsep : (Polynomial.X ^ n - Polynomial.C (1 : E)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  have hsplit : (Polynomial.X ^ n - Polynomial.C (1 : E)).Splits := by
    have hs := Polynomial.SplittingField.splits (Polynomial.X ^ n - 1 : Polynomial L)
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.C_1] using hs
  rw [← card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot,
    Nat.card_congr (rootsOfUnityEquivNthRoots E n), Polynomial.nthRoots,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => Multiset.mem_toFinset.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    Polynomial.splits_iff_card_roots.mp hsplit, Polynomial.natDegree_X_pow_sub_C]

private theorem isGalois_splittingField_mul_X_pow_sub_one {K : Type u} [Field K] [CharZero K]
    {f : Polynomial K} (hf0 : f ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    IsGalois K (Polynomial.X ^ n - 1 : Polynomial f.SplittingField).SplittingField := by
  let L := f.SplittingField
  let E := (Polynomial.X ^ n - 1 : Polynomial L).SplittingField
  have : FiniteDimensional K E := Module.Finite.trans L E
  have hsplit_E : (Polynomial.X ^ n - 1 : Polynomial E).Splits := by
    have hsplit_xn := Polynomial.SplittingField.splits (Polynomial.X ^ n - 1 : Polynomial L)
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using hsplit_xn
  have hsplit_prod : ((f * (Polynomial.X ^ n - 1)).map (algebraMap K E)).Splits := by
    rw [Polynomial.map_mul]
    refine Polynomial.Splits.mul ?_ ?_
    · rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map]
      exact (Polynomial.SplittingField.splits f).map _
    · simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one] using hsplit_E
  have hxnK_ne : (Polynomial.X ^ n - 1 : Polynomial K) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < n) (1 : K)
  have hxnL_ne : (Polynomial.X ^ n - 1 : Polynomial L) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < n) (1 : L)
  have : (f * (Polynomial.X ^ n - 1)).IsSplittingField K E := by
    refine ⟨hsplit_prod, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx_L : x ∈ Algebra.adjoin L ((Polynomial.X ^ n - 1 : Polynomial L).rootSet E) := by
      rw [Polynomial.SplittingField.adjoin_rootSet]
      exact Algebra.mem_top
    refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ?_)
      (fun _ _ _ _ ih1 ih2 => add_mem ih1 ih2)
      (fun _ _ _ _ ih1 ih2 => mul_mem ih1 ih2) hx_L
    · apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne (mul_ne_zero hf0 hxnK_ne), Polynomial.aeval_mul]
      have hy' := (Polynomial.mem_rootSet_of_ne hxnL_ne).mp hy
      have hyK : Polynomial.aeval y (Polynomial.X ^ n - 1 : Polynomial K) = 0 := by
        simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one] using hy'
      rw [hyK, mul_zero]
    · have hr_L : r ∈ Algebra.adjoin K (f.rootSet L) := by
        rw [Polynomial.SplittingField.adjoin_rootSet]
        exact Algebra.mem_top
      have hmap_mem : ∀ z : L, z ∈ Algebra.adjoin K (f.rootSet L) →
          algebraMap L E z ∈ Algebra.adjoin K ((f * (Polynomial.X ^ n - 1)).rootSet E) := by
        intro z hz
        refine Algebra.adjoin_induction (fun w hw => ?_) (fun c => ?_)
          (fun _ _ _ _ ih1 ih2 => by
            rw [map_add]
            exact add_mem ih1 ih2)
          (fun _ _ _ _ ih1 ih2 => by
            rw [map_mul]
            exact mul_mem ih1 ih2) hz
        · apply Algebra.subset_adjoin
          rw [Polynomial.mem_rootSet_of_ne (mul_ne_zero hf0 hxnK_ne), Polynomial.aeval_mul]
          have hw' := (Polynomial.mem_rootSet_of_ne hf0).mp hw
          rw [Polynomial.aeval_algebraMap_apply, hw', map_zero, zero_mul]
        · rw [← IsScalarTower.algebraMap_apply K L E]
          exact algebraMap_mem _ c
      exact hmap_mem r hr_L
  have : Normal K E := Normal.of_isSplittingField (f * (Polynomial.X ^ n - 1))
  exact ⟨⟩

private theorem isRadicalIntermediate_top_of_solvable_gal {K : Type u} [Field K] [CharZero K]
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    {n : ℕ} (hn : 1 ≤ n) {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    ∀ (m : ℕ) (F : IntermediateField K E),
      IsGalois F E → Group.IsSolvable (E ≃ₐ[F] E) →
      Module.finrank F E = m → m ∣ n → ζ ∈ F → IsRadicalIntermediate F →
      IsRadicalIntermediate (⊤ : IntermediateField K E) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F hGal hSolv hfin hdiv hζF hrad
    by_cases hm1 : m = 1
    · -- Base case `[E : F] = 1`: `F = ⊤`.
      have hFtop : F = ⊤ := by
        have hmul := Module.finrank_mul_finrank K F E
        rw [hfin, hm1, mul_one] at hmul
        have hsub : F.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hmul
        ext x
        exact ⟨fun _ => IntermediateField.mem_top, fun _ => Submodule.eq_top_iff'.mp hsub x⟩
      exact hFtop ▸ hrad
    · -- Inductive step: pick a normal subgroup `N ◁ Gal(E / F)` of prime index `p`.
      have hm_pos : 1 ≤ m := hfin ▸ Module.finrank_pos
      have : Nontrivial (E ≃ₐ[F] E) := by
        have hcard : 1 < Nat.card (E ≃ₐ[F] E) := by
          rw [IsGalois.card_aut_eq_finrank, hfin]
          omega
        exact Finite.one_lt_card_iff_nontrivial.mp hcard
      obtain ⟨p, N, hNnorm, hp, hNidx⟩ :=
        exists_normal_subgroup_prime_index_of_isSolvable (G := E ≃ₐ[F] E)
      let F₁' : IntermediateField F E := IntermediateField.fixedField N
      let F₁ : IntermediateField K E := F₁'.restrictScalars K
      have : IsGalois F F₁' := inferInstance
      have hcardN : Nat.card N * p = m := by
        have h := Subgroup.card_mul_index N
        rw [hNidx, IsGalois.card_aut_eq_finrank, hfin] at h
        exact h
      have hfin_F1E : Module.finrank F₁' E = Nat.card N :=
        IntermediateField.finrank_fixedField_eq_card N
      have hfin_FF1 : Module.finrank F F₁' = p := by
        have hmul := Module.finrank_mul_finrank F F₁' E
        rw [hfin_F1E, hfin] at hmul
        have hN_pos : 0 < Nat.card N := Nat.card_pos
        nlinarith
      -- Apply prime-degree Kummer theory to `F₁' / F` using the `p`-th root `ζ ^ (n / p)`.
      have hp_dvd_m : p ∣ m := ⟨Nat.card N, by rw [← hcardN, mul_comm]⟩
      have hp_dvd_n : p ∣ n := hp_dvd_m.trans hdiv
      set ζF : F := ⟨ζ, hζF⟩
      have hζF_prim : IsPrimitiveRoot ζF n :=
        (IsPrimitiveRoot.map_iff_of_injective (algebraMap F E).injective).mp hζ
      set ξF : F := ζF ^ (n / p)
      have hξF_prim : IsPrimitiveRoot ξF p := by
        have hndiv_ne : n / p ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd hn hp_dvd_n⟩
        have hp_eq : p = n / (n / p) := by
          rw [Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hndiv_ne)
            (Nat.mul_div_cancel' hp_dvd_n).symm]
        rw [hp_eq]
        exact hζF_prim.pow_of_dvd hndiv_ne (Nat.div_dvd_of_dvd hp_dvd_n)
      have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
      have hpF_ne : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      obtain ⟨a, α, _, hαp, hadj_F⟩ :=
        ((kummer_prime_irred_and_cyclic_iff hp hpF_ne hξF_prim).cyclic_iff (L := F₁')).mp
          ⟨inferInstance, hfin_FF1⟩
      have hαp_mem : α.val ^ p ∈ F := by
        have h1 := congrArg (algebraMap F₁' E) hαp
        rw [map_pow] at h1
        change α.val ^ p = a.val at h1
        rw [h1]
        exact a.property
      have hF1_eq : IntermediateField.adjoin K ((F : Set E) ∪ {α.val}) = F₁ := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro x hx
          rcases hx with hxF | hxα
          · exact F₁'.algebraMap_mem ⟨x, hxF⟩
          · rw [Set.mem_singleton_iff.mp hxα]
            exact α.property
        · intro x hx
          have hx_top : (⟨x, hx⟩ : F₁') ∈
              (IntermediateField.adjoin F ({α} : Set F₁')).toSubalgebra :=
            hadj_F ▸ IntermediateField.mem_top
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (IsAlgebraic.of_finite F α)] at hx_top
          refine Algebra.adjoin_induction
            (motive := fun y _ => y.val ∈ IntermediateField.adjoin K ((F : Set E) ∪ {α.val}))
            (fun z hz => ?_) (fun r => ?_)
            (fun _ _ _ _ ih1 ih2 => add_mem ih1 ih2)
            (fun _ _ _ _ ih1 ih2 => mul_mem ih1 ih2) hx_top
          · rw [Set.mem_singleton_iff.mp hz]
            exact IntermediateField.subset_adjoin K _ (Or.inr rfl)
          · exact IntermediateField.subset_adjoin K _ (Or.inl r.property)
      have hrad1 : IsRadicalIntermediate F₁ :=
        hF1_eq ▸ IsRadicalIntermediate.step F α.val p hrad hp.one_le hαp_mem
      -- Transport solvability and degree to `Gal(E / F₁) ≃* N` and recurse.
      have hF1_gal : IsGalois F₁ E := IsGalois.tower_top_of_isGalois K F₁ E
      have heq_gal : (E ≃ₐ[F₁] E) ≃* (E ≃ₐ[F₁'] E) :=
        { toFun := fun σ =>
            AlgEquiv.ofCommutes σ.toRingEquiv fun x => σ.commutes ⟨x.val, x.property⟩
          invFun := fun σ =>
            AlgEquiv.ofCommutes σ.toRingEquiv fun x => σ.commutes ⟨x.val, x.property⟩
          left_inv := fun _ => AlgEquiv.ext fun _ => rfl
          right_inv := fun _ => AlgEquiv.ext fun _ => rfl
          map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
      have hSolv1 : Group.IsSolvable (E ≃ₐ[F₁] E) :=
        Group.isSolvable_of_isSolvable_injective
          (f := (heq_gal.trans (IntermediateField.subgroupEquivAlgEquiv N).symm).toMonoidHom)
          (heq_gal.trans (IntermediateField.subgroupEquivAlgEquiv N).symm).injective
      have hfin1 : Module.finrank F₁ E = Nat.card N := by
        rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr heq_gal.toEquiv,
          IsGalois.card_aut_eq_finrank, hfin_F1E]
      have hN_lt : Nat.card N < m := by
        have hN_pos : 0 < Nat.card N := Nat.card_pos
        have hp2 := hp.two_le
        nlinarith
      have hN_dvd_m : Nat.card N ∣ m := ⟨p, hcardN.symm⟩
      exact ih (Nat.card N) hN_lt F₁ hF1_gal hSolv1 hfin1
        (hN_dvd_m.trans hdiv) (F₁'.algebraMap_mem ζF) hrad1

end SolvableTowerHelpers

/-- **Abel–Ruffini Forward Direction (all characteristics, arbitrary polynomials):** if `f ∈ K[X]`
splits in an explicit finite radical tower `F ≤ E` over `K`, then `Gal(f / K)` is solvable. -/
theorem isSolvable_gal_of_radical {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {f : Polynomial K} {F : IntermediateField K E} (hrad : IsRadicalIntermediate F)
    (hsplit : (f.map (algebraMap K F)).Splits) :
    Group.IsSolvable (f.SplittingField ≃ₐ[K] f.SplittingField) := by
  by_cases hf0 : f = 0
  · subst hf0
    exact gal_zero_isSolvable
  · obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf0
    have hs_solv : ∀ q ∈ s, Group.IsSolvable q.Gal := by
      intro q hq
      have hq_irr : Irreducible q := (hs_prime q hq).irreducible
      have hq_dvd : q ∣ f := (Multiset.dvd_prod hq).trans hs_assoc.dvd
      have hmap_ne : f.map (algebraMap K F) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap K F).injective).mpr hf0
      have hq_split : (q.map (algebraMap K F)).Splits :=
        hsplit.of_dvd hmap_ne (Polynomial.map_dvd (algebraMap K F) hq_dvd)
      have hq_deg : (q.map (algebraMap K F)).degree ≠ 0 := by
        rw [Polynomial.degree_map]
        intro hd0
        exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
      let x : F := Polynomial.rootOfSplits hq_split hq_deg
      have hx_rad : x.val ∈ solvableByRad K E :=
        le_solvableByRad_of_isRadicalIntermediate hrad x.property
      have hx_aeval : Polynomial.aeval x.val q = 0 := by
        change Polynomial.aeval (algebraMap F E x) q = 0
        rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, ← Polynomial.eval_map,
          Polynomial.eval_rootOfSplits hq_split hq_deg, map_zero]
      exact isSolvable_gal_of_irreducible hx_rad hq_irr hx_aeval
    have hprod_solv : Group.IsSolvable s.prod.Gal := gal_prod_isSolvable hs_solv
    obtain ⟨u, hu⟩ := hs_assoc
    have hf_splits_prod : (f.map (algebraMap K s.prod.SplittingField)).Splits := by
      rw [← hu, Polynomial.map_mul]
      refine (Polynomial.SplittingField.splits s.prod).mul ?_
      have hdeg0 : (u : Polynomial K).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.map_C]
      exact Polynomial.Splits.C _
    exact gal_isSolvable_of_splits ⟨hf_splits_prod⟩ hprod_solv

/-- **Galois's Radical-Solvability Criterion (`iff`, characteristic `0`):** a polynomial `f ∈ K[X]`
over a characteristic-`0` field `K` is solvable by radicals iff its Galois group is solvable. -/
theorem galois_solvableByRadicals_iff {K : Type u} [Field K] [CharZero K] (f : Polynomial K) :
    IsSolvableByRadicals K f ↔ Group.IsSolvable (f.SplittingField ≃ₐ[K] f.SplittingField) := by
  constructor
  · rintro ⟨_, _, _, _, hrad, hsplit⟩
    exact isSolvable_gal_of_radical hrad hsplit
  · intro hSolv
    by_cases hf0 : f = 0
    · subst hf0
      refine ⟨K, inferInstance, inferInstance, ⊥, IsRadicalIntermediate.base, ?_⟩
      rw [Polynomial.map_zero]
      exact Polynomial.Splits.zero
    · -- Adjoin a primitive `n`-th root of unity `ζ` to `L = f.SplittingField`, where `n = [L : K]`.
      let L := f.SplittingField
      have : IsGalois K L := ⟨⟩
      set n := Module.finrank K L
      have hn : 1 ≤ n := Module.finrank_pos
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
      let E := (Polynomial.X ^ n - 1 : Polynomial L).SplittingField
      obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_splittingField_X_pow_sub_one (L := L) hn
      let F₀ : IntermediateField K E :=
        IntermediateField.adjoin K (((⊥ : IntermediateField K E) : Set E) ∪ {ζ})
      have hrad0 : IsRadicalIntermediate F₀ :=
        IsRadicalIntermediate.step (⊥ : IntermediateField K E) ζ n
          IsRadicalIntermediate.base hn <| by
            rw [hζ.pow_eq_one]
            exact one_mem ⊥
      have hζF0 : ζ ∈ F₀ := IntermediateField.subset_adjoin K _ (Or.inr rfl)
      have : FiniteDimensional K E := Module.Finite.trans L E
      have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
      have : FiniteDimensional F₀ E := Module.Finite.of_restrictScalars_finite K F₀ E
      have : IsGalois K E := isGalois_splittingField_mul_X_pow_sub_one hf0 hn
      have : IsGalois F₀ E := IsGalois.tower_top_of_isGalois K F₀ E
      -- Restricting `Gal(E / F₀)` to `L` is injective, so `Gal(E / F₀)` is solvable of order `∣ n`.
      let res : (E ≃ₐ[F₀] E) →* (L ≃ₐ[K] L) :=
        (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
      have hres_inj : Function.Injective res := by
        intro σ τ hst
        have hL_eq : ∀ r : L, σ (algebraMap L E r) = τ (algebraMap L E r) := fun r => by
          have h1 := congrArg (fun g : L ≃ₐ[K] L => algebraMap L E (g r)) hst
          have hσr := AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L r
          have hτr := AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L r
          change algebraMap L E ((σ.restrictScalars K).restrictNormal L r) =
            algebraMap L E ((τ.restrictScalars K).restrictNormal L r) at h1
          rwa [hσr, hτr] at h1
        have hζ_eq : σ ζ = τ ζ := (σ.commutes ⟨ζ, hζF0⟩).trans (τ.commutes ⟨ζ, hζF0⟩).symm
        have hxnL_ne : (Polynomial.X ^ n - 1 : Polynomial L) ≠ 0 := by
          simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < n) (1 : L)
        have hroots_eq : ∀ y ∈ (Polynomial.X ^ n - 1 : Polynomial L).rootSet E, σ y = τ y := by
          intro y hy
          have hy' : y ^ n = 1 := by
            have h1 := (Polynomial.mem_rootSet_of_ne hxnL_ne).mp hy
            simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] using h1
          have : NeZero n := ⟨by omega⟩
          obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hy'
          rw [← hk, map_pow, map_pow, hζ_eq]
        exact AlgEquiv.ext fun x => Algebra.adjoin_induction (motive := fun y _ => σ y = τ y)
          hroots_eq hL_eq
          (fun _ _ _ _ ih1 ih2 => by rw [map_add, map_add, ih1, ih2])
          (fun _ _ _ _ ih1 ih2 => by rw [map_mul, map_mul, ih1, ih2])
          ((Polynomial.SplittingField.adjoin_rootSet (K := L)
            (f := Polynomial.X ^ n - 1)) ▸ Algebra.mem_top)
      have : Group.IsSolvable (E ≃ₐ[F₀] E) :=
        Group.isSolvable_of_isSolvable_injective hres_inj
      have hdiv : Module.finrank F₀ E ∣ n := by
        have hdvd' : Nat.card (E ≃ₐ[F₀] E) ∣ Nat.card (L ≃ₐ[K] L) := by
          have heq : (E ≃ₐ[F₀] E) ≃* res.range :=
            MulEquiv.ofBijective res.rangeRestrict
              ⟨fun _ _ h => hres_inj (congrArg Subtype.val h), res.rangeRestrict_surjective⟩
          rw [Nat.card_congr heq.toEquiv]
          exact Subgroup.card_subgroup_dvd_card res.range
        rwa [IsGalois.card_aut_eq_finrank F₀ E, IsGalois.card_aut_eq_finrank K L] at hdvd'
      -- Climb from `F₀` to `⊤ = E` by repeated prime-degree Kummer extensions.
      have htop_rad : IsRadicalIntermediate (⊤ : IntermediateField K E) :=
        isRadicalIntermediate_top_of_solvable_gal hn hζ (Module.finrank F₀ E) F₀
          inferInstance inferInstance rfl hdiv hζF0 hrad0
      refine ⟨E, inferInstance, inferInstance, ⊤, htop_rad, ?_⟩
      have hf_E : (f.map (algebraMap K E)).Splits := by
        rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map]
        exact (Polynomial.SplittingField.splits f).map _
      have heq_map : f.map (algebraMap K (⊤ : IntermediateField K E)) =
          (f.map (algebraMap K E)).map IntermediateField.topEquiv.symm.toRingHom := by
        rw [Polynomial.map_map]
        rfl
      rw [heq_map]
      exact hf_E.map _

/-- **Cardano–Ferrari–Lagrange Solvability (`natDegree ≤ 4`, characteristic `0`):** every
polynomial of degree at most `4` over a characteristic-`0` field is solvable by radicals. -/
theorem isSolvableByRadicals_of_natDegree_le_four {K : Type u} [Field K] [CharZero K]
    (f : Polynomial K) (hdeg : f.natDegree ≤ 4) : IsSolvableByRadicals K f := by
  rw [galois_solvableByRadicals_iff]
  by_cases hf0 : f = 0
  · subst hf0
    exact gal_zero_isSolvable
  · have : DecidableEq f.SplittingField := Classical.decEq f.SplittingField
    have : Fact (f.map (algebraMap K f.SplittingField)).Splits :=
      ⟨Polynomial.SplittingField.splits f⟩
    have hcard_roots : Nat.card (f.rootSet f.SplittingField) ≤ 4 := by
      have hsub : f.rootSet f.SplittingField =
          ((f.map (algebraMap K f.SplittingField)).roots.toFinset : Set f.SplittingField) := by
        ext x
        rw [Polynomial.mem_rootSet_of_ne hf0, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (algebraMap K _).injective).mpr hf0),
          Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map]
      rw [Nat.card_coe_set_eq, hsub, Set.ncard_coe_finset]
      calc
        (f.map (algebraMap K f.SplittingField)).roots.toFinset.card
            ≤ (f.map (algebraMap K f.SplittingField)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (f.map (algebraMap K f.SplittingField)).natDegree := Polynomial.card_roots' _
        _ = f.natDegree := Polynomial.natDegree_map _
        _ ≤ 4 := hdeg
    have : Group.IsSolvable (Equiv.Perm (f.rootSet f.SplittingField)) :=
      Equiv.Perm.isSolvable hcard_roots
    exact Group.isSolvable_of_isSolvable_injective
      (Polynomial.Gal.galActionHom_injective f f.SplittingField)

end Cslib.FieldTheory.AbelRuffiniAndGalois
