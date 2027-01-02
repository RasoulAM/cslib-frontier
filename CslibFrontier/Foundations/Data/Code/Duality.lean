/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Linear-Code Puncturing, Shortening, and Orthogonal Duality

This module develops general duality and dimension identities connecting
`Cslib.Code.punctureLinear`, `Cslib.Code.shortenLinear`, `Cslib.Code.minDist`, and
`Cslib.BitString.orthogonal`:

* `Cslib.BitString.orthogonal_antitone`: orthogonal complement reverses submodule inclusion over
  any commutative ring.
* `Cslib.Code.shortenLinear_mono`: shortening preserves submodule inclusion over any semiring.
* `Cslib.Code.orthogonal_punctureLinear`: `(π_emb C)⊥ = C⊥|_emb` over any commutative ring.
* `Cslib.Code.orthogonal_shortenLinear`: `(C|_emb)⊥ = π_emb (C⊥)` over any field.
* `Cslib.Code.kerRestrictEquivShortenCompl`: linear equivalence identifying the kernel of
  coordinate restriction to `T` on `C` with the complementary shortened code `C|_{Tᶜ}` over any
  semiring.
* `Cslib.Code.finrank_punctureLinear_add_finrank_shortenLinear_compl`: rank-nullity identity
  `dim (π_T C) + dim (C|_{Tᶜ}) = dim C` over any field.
* `Cslib.Code.finrank_shortenLinear_compl_eq_dual`: dual shortening identity
  `dim (C|_{Tᶜ}) + |T| = dim C + dim (C⊥|_T)` over any field.
* `Cslib.Code.shortenLinear_eq_bot_of_card_lt_minDist`: shortening to fewer than `minDist C`
  coordinates collapses to `⊥` over any ring.

## Main definitions

* `Cslib.Code.kerRestrictEquivShortenCompl`

## Main results

* `Cslib.BitString.orthogonal_antitone`, `Cslib.BitString.orthogonal_sup_eq`,
  `Cslib.BitString.orthogonal_inf_eq`
* `Cslib.Code.shortenLinear_mono`
* `Cslib.Code.orthogonal_punctureLinear`
* `Cslib.Code.orthogonal_shortenLinear`
* `Cslib.Code.finrank_punctureLinear_add_finrank_shortenLinear_compl`
* `Cslib.Code.finrank_shortenLinear_compl_eq_dual`
* `Cslib.Code.shortenLinear_eq_bot_of_card_lt_minDist`
-/

public section

open scoped Matrix

namespace Cslib.BitString

/-- Taking orthogonal complements reverses inclusion of linear codes over any commutative ring. -/
theorem orthogonal_antitone {R ι : Type*} [CommRing R] [Fintype ι]
    {C₂ C₁ : Submodule R (ι → R)} (h : C₂ ≤ C₁) :
    orthogonal C₁ ≤ orthogonal C₂ :=
  fun _ hy => mem_orthogonal.mpr fun x hx => mem_orthogonal.mp hy x (h hx)

/-- The orthogonal complement of a join of submodules is the meet of their orthogonal
complements. -/
theorem orthogonal_sup_eq {R ι : Type*} [CommRing R] [Fintype ι]
    (V W : Submodule R (ι → R)) :
    orthogonal (V ⊔ W) = orthogonal V ⊓ orthogonal W := by
  ext y
  simp only [mem_orthogonal, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),
      fun x hx => h x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨hV, hW⟩ x hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_dotProduct, hV v hv, hW w hw, add_zero]

/-- Over a field, the orthogonal complement of a meet of submodules is the join of their orthogonal
complements. -/
theorem orthogonal_inf_eq {F ι : Type*} [Field F] [Fintype ι]
    (V W : Submodule F (ι → F)) :
    orthogonal (V ⊓ W) = orthogonal V ⊔ orthogonal W := by
  have h := congrArg orthogonal (orthogonal_sup_eq (orthogonal V) (orthogonal W))
  rw [orthogonal_orthogonal, orthogonal_orthogonal, orthogonal_orthogonal] at h
  exact h.symm

end Cslib.BitString

namespace Cslib.Code

/-- Shortening preserves inclusion of submodules over any semiring. -/
theorem shortenLinear_mono {κ ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {C₂ C₁ : Submodule R (ι → M)} (h : C₂ ≤ C₁) (emb : κ ↪ ι) :
    shortenLinear C₂ emb ≤ shortenLinear C₁ emb :=
  fun z hz => (mem_shortenLinear C₁ emb z).mpr (h ((mem_shortenLinear C₂ emb z).mp hz))

/-- Puncturing does not increase the dimension. -/
theorem finrank_punctureLinear_le {R M ι κ : Type*} [Semiring R] [StrongRankCondition R]
    [AddCommMonoid M] [Module R M] (C : Submodule R (ι → M)) [Module.Finite R C] (emb : κ → ι) :
    Module.finrank R (punctureLinear C emb) ≤ Module.finrank R C := by
  have h : punctureLinear C emb = C.map (LinearMap.funLeft R M emb) := by
    ext y
    rw [mem_punctureLinear]
    rfl
  exact h ▸ Submodule.finrank_map_le _ _

/-- **Puncturing–shortening duality**: over any commutative ring `R`, the dual of puncturing `C`
along an embedding `emb` is shortening `C⊥` along `emb`. -/
theorem orthogonal_punctureLinear {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (C : Submodule R (ι → R)) (emb : κ ↪ ι) :
    Cslib.BitString.orthogonal (punctureLinear C emb) =
      shortenLinear (Cslib.BitString.orthogonal C) emb := by
  have hdot (x : ι → R) (y : κ → R) :
      x ⬝ᵥ extend emb y = (x ∘ emb) ⬝ᵥ y := by
    classical
    simp only [dotProduct, Function.comp_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
      (fun i _ hi => by
        rw [extend_of_notMem emb y
          (fun j hj => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)), mul_zero]),
      Finset.sum_image fun _ _ _ _ h => emb.injective h]
    exact Finset.sum_congr rfl fun j _ => by rw [extend_emb]
  ext y
  simp only [Cslib.BitString.mem_orthogonal, mem_punctureLinear, mem_shortenLinear,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hy x hx => ?_, fun hy x hx => ?_⟩
  · rw [hdot]
    exact hy x hx
  · rw [← hdot]
    exact hy x hx

/-- **Shortening–puncturing duality**: over any field `F`, the dual of shortening `C` along an
embedding `emb` is puncturing `C⊥` along `emb`. -/
theorem orthogonal_shortenLinear {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    (C : Submodule F (ι → F)) (emb : κ ↪ ι) :
    Cslib.BitString.orthogonal (shortenLinear C emb) =
      punctureLinear (Cslib.BitString.orthogonal C) emb := by
  have h := congrArg Cslib.BitString.orthogonal
    (orthogonal_punctureLinear (Cslib.BitString.orthogonal C) emb)
  simpa only [Cslib.BitString.orthogonal_orthogonal] using h.symm

private theorem extend_restrict_compl_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [Zero M]
    {T : Finset ι} {x : ι → M} (hzero : ∀ i : T, x i.val = 0) :
    extend (Function.Embedding.subtype (· ∈ Tᶜ)) (fun i : ↥(Tᶜ) => x i.val) = x := by
  ext i
  by_cases hi : i ∈ Tᶜ
  · exact extend_emb (Function.Embedding.subtype (· ∈ Tᶜ)) _ ⟨i, hi⟩
  · have hiT : i ∈ T := by simpa [Finset.mem_compl] using hi
    rw [hzero ⟨i, hiT⟩]
    exact extend_of_notMem _ _ fun j hj => hi (hj ▸ j.property)

/-- For a linear code `C` and subset `T : Finset ι`, the kernel of restricting `C` to `T` is
linearly isomorphic to the complementary shortened code `shortenLinear C (subtype (· ∈ Tᶜ))`. -/
noncomputable def kerRestrictEquivShortenCompl {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) (T : Finset ι) :
    LinearMap.ker ((LinearMap.funLeft R M (Function.Embedding.subtype (· ∈ T))).domRestrict C)
      ≃ₗ[R] shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ)) where
  toFun v := ⟨fun i : ↥(Tᶜ) => (v.val : ι → M) i.val, by
    rw [mem_shortenLinear,
      extend_restrict_compl_eq fun i => congrFun (LinearMap.mem_ker.mp v.property) i]
    exact v.val.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨⟨extend (Function.Embedding.subtype (· ∈ Tᶜ)) z.val,
      (mem_shortenLinear C _ z.val).mp z.property⟩, by
    rw [LinearMap.mem_ker]
    ext ⟨i, hi⟩
    exact extend_of_notMem _ _ fun j hj =>
      (Finset.mem_compl.mp j.property) ((show (j : ι) = i from hj) ▸ hi)⟩
  left_inv v := Subtype.ext <| Subtype.ext <|
    extend_restrict_compl_eq fun i => congrFun (LinearMap.mem_ker.mp v.property) i
  right_inv z := by
    apply Subtype.ext
    ext ⟨i, hi⟩
    exact extend_emb (Function.Embedding.subtype (· ∈ Tᶜ)) z.val ⟨i, hi⟩

/-- **Rank-nullity for puncturing and complementary shortening**:
`dim (π_T C) + dim (C|_{Tᶜ}) = dim C`. -/
theorem finrank_punctureLinear_add_finrank_shortenLinear_compl {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (C : Submodule F (ι → F)) (T : Finset ι) :
    Module.finrank F (punctureLinear C (Function.Embedding.subtype (· ∈ T))) +
      Module.finrank F (shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ))) =
        Module.finrank F C := by
  let f : C →ₗ[F] (T → F) :=
    (LinearMap.funLeft F F (Function.Embedding.subtype (· ∈ T))).domRestrict C
  have hrange : LinearMap.range f = punctureLinear C (Function.Embedding.subtype (· ∈ T)) := by
    have hfl (x : ι → F) :
        LinearMap.funLeft F F (Function.Embedding.subtype (· ∈ T)) x =
          x ∘ Function.Embedding.subtype (· ∈ T) :=
      funext fun _ => rfl
    ext y
    simp only [LinearMap.mem_range, mem_punctureLinear, Subtype.exists, f,
      LinearMap.domRestrict_apply, hfl, exists_prop]
  have hker : Module.finrank F (LinearMap.ker f) =
      Module.finrank F (shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ))) :=
    (kerRestrictEquivShortenCompl C T).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker] at hrk

/-- **Dual shortening identity**:
`dim (C|_{Tᶜ}) + |T| = dim C + dim (C⊥|_T)`. -/
theorem finrank_shortenLinear_compl_eq_dual {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (C : Submodule F (ι → F)) (T : Finset ι) :
    Module.finrank F (shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ))) + T.card =
      Module.finrank F C +
        Module.finrank F (shortenLinear (Cslib.BitString.orthogonal C)
          (Function.Embedding.subtype (· ∈ T))) := by
  have h1 := finrank_punctureLinear_add_finrank_shortenLinear_compl C T
  have h2 := Cslib.BitString.finrank_orthogonal_add_finrank
    (punctureLinear C (Function.Embedding.subtype (· ∈ T)))
  rw [orthogonal_punctureLinear, Fintype.card_coe] at h2
  omega

/-- **Shortening below minimum distance vanishes**: over any ring `R` and `R`-module `M`, if
`|κ| < minDist C`, then `shortenLinear C emb = ⊥`. -/
theorem shortenLinear_eq_bot_of_card_lt_minDist {κ ι R M : Type*} [Fintype κ] [Fintype ι]
    [Ring R] [AddCommGroup M] [Module R M] [DecidableEq M]
    (C : Submodule R (ι → M)) (emb : κ ↪ ι)
    (hcard : (Fintype.card κ : ℕ∞) < minDist (C : Set (ι → M))) :
    shortenLinear C emb = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  by_contra hne
  have hext_ne : extend emb z ≠ 0 := by
    intro h0
    have hz0 : extend emb (0 : κ → M) = 0 := by
      rw [← extendLinearMap_apply R M emb, map_zero]
    exact hne (extend_injective emb (h0.trans hz0.symm))
  have hmin := (le_minDist_iff_hammingNorm C).mp le_rfl
    (extend emb z) ((mem_shortenLinear C emb z).mp hz) hext_ne
  have hwt : hammingNorm (extend emb z) ≤ Fintype.card κ := by
    rw [hammingNorm_extend]
    exact Finset.card_le_univ _
  exact not_lt_of_ge (hmin.trans (by exact_mod_cast hwt)) hcard

end Cslib.Code
