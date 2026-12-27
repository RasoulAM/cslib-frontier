/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurFirst
public import Mathlib.RepresentationTheory.Coinduced

import Mathlib.Tactic.Group

/-!
# Characteristic-Free Frobenius Reciprocity and Mackey Theory

Develops finite-group induction via Mathlib's `Representation.coindV` / `Representation.coind`:
dimension and induced character formulas, characteristic-free left and right Frobenius reciprocity
adjunctions (with character inner-product adjunction when `(|G| : K) ≠ 0`), Mackey's double-coset
decomposition in arbitrary characteristic (including modular `char K ∣ |G|`), and Mackey's
irreducibility criterion in both intertwiner-vanishing and disjoint-subrepresentation forms.

## Main definitions

* `Cslib.RepresentationTheory.CharactersAndMackey.coindUnitMap`: canonical `H`-equivariant unit map
  `W →ₗ[K] Representation.coindV H.subtype ρW` supported on `H`.
* `Cslib.RepresentationTheory.CharactersAndMackey.frobeniusReciprocityLeft`,
  `Cslib.RepresentationTheory.CharactersAndMackey.frobeniusReciprocityRight`: left and right
  Frobenius reciprocity linear equivalences valid over any field `K`.
* `Cslib.RepresentationTheory.CharactersAndMackey.conjSubgroupOf`,
  `Cslib.RepresentationTheory.CharactersAndMackey.conjTwistRep`: conjugate intersection subgroup
  `L ∩ s H s⁻¹` (as a subgroup of `L`) and twisted representation `W^s`.
* `Cslib.RepresentationTheory.CharactersAndMackey.IsDoubleCosetTransversal`: predicate recording
  that a family `s : ι → G` indexes a double-coset partition `L \ G / H`.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.coind_finrank_and_character`: dimension
  `H.index * finrank K W` (in arbitrary characteristic) and induced character formula (when
  `(Fintype.card H : K) ≠ 0`) for `Representation.coind H.subtype ρW`.
* `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_reciprocity_spec_and_charInner`:
  explicit evaluation laws for left/right Frobenius reciprocity (in arbitrary characteristic) and
  character inner-product adjunction `⟨Ind_H^G χ_W, χ_V⟩_G = ⟨χ_W, Res_H^G χ_V⟩_H` (when
  `(Fintype.card G : K) ≠ 0`).
* `Cslib.RepresentationTheory.CharactersAndMackey.mackey_double_coset_decomposition`: Mackey's
  (1951) double-coset decomposition in arbitrary characteristic.
* `Cslib.RepresentationTheory.CharactersAndMackey.mackey_irreducibility_iff`: Mackey's (1951)
  irreducibility criterion over every algebraically closed field with `(|G| : K) ≠ 0`.

## Implementation notes

* Right-coset representatives `rightCosetRep H q := (Quotient.out q)⁻¹` identify
  `Representation.coindV H.subtype ρW ≃ₗ[K] ((G ⧸ H) → W)` without requiring `(|G| : K) ≠ 0`,
  keeping the dimension conjunct of `coind_finrank_and_character`, both Frobenius reciprocity
  equivalences (and their evaluation laws in `frobenius_reciprocity_spec_and_charInner`), and
  `mackey_double_coset_decomposition` fully characteristic-free; the induced-character conjunct of
  `coind_finrank_and_character` requires `(Fintype.card H : K) ≠ 0`, and the `charInner`
  adjunction conjunct of `frobenius_reciprocity_spec_and_charInner` requires
  `(Fintype.card G : K) ≠ 0`.
* `conjSubgroupOf` is a reducible `abbrev` so `mackey_double_coset_decomposition` and
  `mackey_irreducibility_iff` avoid inline `let` bindings in their statements while remaining
  definitionally identical to `(H.map (MulAut.conj s)).subgroupOf L`.

## References

* G. Frobenius, *Über Relationen zwischen den Charakteren einer Gruppe und denen ihrer
  Untergruppen*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1898)
* G. W. Mackey, *On induced representations of groups*, Amer. J. Math. 73 (1951)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey

open scoped BigOperators

universe u v w

/-! ### Coinduced unit map, right-coset representatives, and induced character -/

/-- Canonical `H`-equivariant unit map `W →ₗ[K] Representation.coindV H.subtype ρW` supported on
`H`. -/
@[expose] def coindUnitMap {K : Type u} {G : Type v} {W : Type w} [Field K] [Group G]
    [AddCommGroup W] [Module K W] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (ρW : Representation K H W) : W →ₗ[K] Representation.coindV H.subtype ρW where
  toFun w :=
    ⟨fun g => if hg : g ∈ H then ρW ⟨g, hg⟩ w else 0, fun h g => by
      change (if hhg : h.val * g ∈ H then ρW ⟨h.val * g, hhg⟩ w else 0) =
        ρW h (if hg : g ∈ H then ρW ⟨g, hg⟩ w else 0)
      by_cases hg : g ∈ H
      · have hhg : h.val * g ∈ H := H.mul_mem h.property hg
        simp only [hg, hhg, ↓reduceDIte]
        change ρW (h * ⟨g, hg⟩) w = ρW h (ρW ⟨g, hg⟩ w)
        rw [map_mul]
        rfl
      · have hhg : h.val * g ∉ H := fun hm => hg ((H.mul_mem_cancel_left h.property).mp hm)
        simp only [hg, hhg, ↓reduceDIte, map_zero]⟩
  map_add' w₁ w₂ := Subtype.ext (funext fun g => by
    change (if hg : g ∈ H then ρW ⟨g, hg⟩ (w₁ + w₂) else 0) =
      (if hg : g ∈ H then ρW ⟨g, hg⟩ w₁ else 0) + (if hg : g ∈ H then ρW ⟨g, hg⟩ w₂ else 0)
    by_cases hg : g ∈ H
    · simp only [hg, ↓reduceDIte, map_add]
    · simp only [hg, ↓reduceDIte]
      exact (add_zero 0).symm)
  map_smul' c w := Subtype.ext (funext fun g => by
    change (if hg : g ∈ H then ρW ⟨g, hg⟩ (c • w) else 0) =
      c • (if hg : g ∈ H then ρW ⟨g, hg⟩ w else 0)
    by_cases hg : g ∈ H
    · simp only [hg, ↓reduceDIte, map_smul]
    · simp only [hg, ↓reduceDIte]
      exact (smul_zero c).symm)

private theorem mem_conjSub_iff {G : Type v} [Group G] (H : Subgroup G) (s g : G) :
    g ∈ H.map (MulAut.conj s) ↔ s⁻¹ * g * s ∈ H := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    change s⁻¹ * (s * h * s⁻¹) * s ∈ H
    simpa [mul_assoc] using hh
  · intro h
    refine ⟨s⁻¹ * g * s, h, ?_⟩
    change s * (s⁻¹ * g * s) * s⁻¹ = g
    group

private noncomputable def rightCosetRep {G : Type v} [Group G] (H : Subgroup G) (q : G ⧸ H) : G :=
  (Quotient.out q)⁻¹

private theorem rightCoset_mk_inv {G : Type v} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    (QuotientGroup.mk (rightCosetRep H q)⁻¹ : G ⧸ H) = q := by
  dsimp only [rightCosetRep]
  rw [inv_inv]
  exact Quotient.out_eq q

private theorem mul_rightCosetRep_inv_mem {G : Type v} [Group G] (H : Subgroup G) (g : G) :
    g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹ ∈ H := by
  have hmk : (QuotientGroup.mk g⁻¹ : G ⧸ H) =
      QuotientGroup.mk (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹ :=
    (rightCoset_mk_inv H (QuotientGroup.mk g⁻¹)).symm
  rw [QuotientGroup.eq] at hmk
  simpa [mul_assoc] using hmk

private theorem rightCoset_mk_mul_left {G : Type v} [Group G] (H : Subgroup G) (h : H) (g : G) :
    (QuotientGroup.mk (h.val * g)⁻¹ : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
  rw [QuotientGroup.eq]
  have heq : ((h.val * g)⁻¹)⁻¹ * g⁻¹ = h.val := by group
  rw [heq]
  exact h.property

private theorem rightCosetRep_sum_indep {G : Type v} [Group G] {M : Type*} [AddCommMonoid M]
    (H : Subgroup G) [Fintype (G ⧸ H)]
    (F : G → M) (hF : ∀ (h : H) (g : G), F (h.val * g) = F g)
    (t : (G ⧸ H) → G) (ht : ∀ q : G ⧸ H, (QuotientGroup.mk (t q)⁻¹ : G ⧸ H) = q) :
    (∑ q : G ⧸ H, F (t q)) = ∑ q : G ⧸ H, F (rightCosetRep H q) := by
  refine Finset.sum_congr rfl fun q _ => ?_
  have hmk : (QuotientGroup.mk (t q)⁻¹ : G ⧸ H) = QuotientGroup.mk (rightCosetRep H q)⁻¹ :=
    (ht q).trans (rightCoset_mk_inv H q).symm
  rw [QuotientGroup.eq] at hmk
  have hmem : t q * (rightCosetRep H q)⁻¹ ∈ H := by simpa using hmk
  have heq : t q = (⟨t q * (rightCosetRep H q)⁻¹, hmem⟩ : H).val * rightCosetRep H q := by group
  conv_lhs => rw [heq]
  exact hF ⟨t q * (rightCosetRep H q)⁻¹, hmem⟩ (rightCosetRep H q)

private theorem indRepSpaceEquivFun_inv_equiv {K : Type u} {G : Type v} {W : Type w}
    [Field K] [Group G] [AddCommGroup W] [Module K W]
    (H : Subgroup G) (ρW : Representation K H W) (u : (G ⧸ H) → W) (h : H) (g : G) :
    ρW ⟨h.val * g * (rightCosetRep H (QuotientGroup.mk (h.val * g)⁻¹))⁻¹,
        mul_rightCosetRep_inv_mem H (h.val * g)⟩ (u (QuotientGroup.mk (h.val * g)⁻¹)) =
      ρW h (ρW ⟨g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹,
        mul_rightCosetRep_inv_mem H g⟩ (u (QuotientGroup.mk g⁻¹))) := by
  have h1 : ∀ (q₁ q₂ : G ⧸ H) (hq' : q₁ = q₂)
      (hm₁ : h.val * g * (rightCosetRep H q₁)⁻¹ ∈ H)
      (hm₂ : g * (rightCosetRep H q₂)⁻¹ ∈ H),
      ρW ⟨h.val * g * (rightCosetRep H q₁)⁻¹, hm₁⟩ (u q₁) =
        ρW h (ρW ⟨g * (rightCosetRep H q₂)⁻¹, hm₂⟩ (u q₂)) := by
    rintro q₁ _ rfl hm₁ hm₂
    rw [← mul_apply_eq_comp, ← map_mul]
    exact congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext (mul_assoc _ _ _)))) (u q₁)
  exact h1 _ _ (rightCoset_mk_mul_left H h g) _ _

private theorem indRepSpaceEquivFun_right_inv {K : Type u} {G : Type v} {W : Type w}
    [Field K] [Group G] [AddCommGroup W] [Module K W]
    (H : Subgroup G) (ρW : Representation K H W) (u : (G ⧸ H) → W) (q : G ⧸ H) :
    ρW ⟨rightCosetRep H q * (rightCosetRep H (QuotientGroup.mk (rightCosetRep H q)⁻¹))⁻¹,
        mul_rightCosetRep_inv_mem H (rightCosetRep H q)⟩
      (u (QuotientGroup.mk (rightCosetRep H q)⁻¹)) = u q := by
  have h1 : ∀ (q' : G ⧸ H) (hq : q' = q)
      (hm : rightCosetRep H q * (rightCosetRep H q')⁻¹ ∈ H),
      ρW ⟨rightCosetRep H q * (rightCosetRep H q')⁻¹, hm⟩ (u q') = u q := by
    rintro q' rfl hm
    have hsub : (⟨rightCosetRep H q' * (rightCosetRep H q')⁻¹, hm⟩ : H) = 1 :=
      Subtype.ext (mul_inv_cancel _)
    rw [hsub, map_one]
    rfl
  exact h1 _ (rightCoset_mk_inv H q) _

private noncomputable def indRepSpaceEquivFun {K : Type u} {G : Type v} {W : Type w}
    [Field K] [Group G] [AddCommGroup W] [Module K W]
    (H : Subgroup G) (ρW : Representation K H W) :
    Representation.coindV H.subtype ρW ≃ₗ[K] ((G ⧸ H) → W) where
  toFun f q := f.val (rightCosetRep H q)
  invFun u :=
    ⟨fun g => ρW ⟨g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹,
        mul_rightCosetRep_inv_mem H g⟩ (u (QuotientGroup.mk g⁻¹)),
      indRepSpaceEquivFun_inv_equiv H ρW u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| funext fun g => by
    let h0 : H := ⟨g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹, mul_rightCosetRep_inv_mem H g⟩
    have hg : g = h0.val * rightCosetRep H (QuotientGroup.mk g⁻¹) := by
      dsimp only [h0]
      group
    conv_rhs => rw [hg]
    exact (f.property h0 (rightCosetRep H (QuotientGroup.mk g⁻¹))).symm
  right_inv u := funext (indRepSpaceEquivFun_right_inv H ρW u)

private theorem trace_block_pi_fun {K : Type u} {ι : Type*} {W : Type w} [Field K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : (ι → W) →ₗ[K] (ι → W)) :
    LinearMap.trace K (ι → W) T =
      ∑ q : ι, LinearMap.trace K W
        ((LinearMap.proj q).comp (T.comp (LinearMap.single K (fun _ => W) q))) := by
  let bW := Module.finBasis K W
  let bPi := Pi.basis (fun _ : ι => bW)
  rw [LinearMap.trace_eq_matrix_trace K bPi, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.trace_eq_matrix_trace K bW, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp only [bPi, Pi.basis_apply, Pi.basis_repr, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply]

private theorem subgroup_card_ne_zero {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) (H : Subgroup G) [Fintype H] :
    (Fintype.card H : K) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
  have hc : (Fintype.card G : K) = (Fintype.card H : K) * (m : K) := by
    have := congrArg (Nat.cast (R := K)) hm
    simpa only [Nat.cast_mul] using this
  rw [h0, zero_mul] at hc
  exact hcard hc

section InducedAndFrobenius

variable {K : Type u} {G : Type v} {V W : Type*}
  [Field K] [Group G]
  [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Dimension (`H.index * finrank K W`) and character formula of the induced representation
`Representation.coind H.subtype ρW`. -/
theorem coind_finrank_and_character [Fintype G] [FiniteDimensional K W]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ρW : Representation K H W) :
    Module.finrank K (Representation.coindV H.subtype ρW) = H.index * Module.finrank K W ∧
    ((Fintype.card H : K) ≠ 0 → ∀ x : G,
      (Representation.coind H.subtype ρW).character x =
        (Fintype.card H : K)⁻¹ * ∑ g : G,
          if hmem : g * x * g⁻¹ ∈ H then Representation.character ρW ⟨g * x * g⁻¹,
            hmem⟩ else 0) := by
  let instDecQ := Classical.decEq (G ⧸ H)
  let instFinQ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  refine ⟨?_, fun hH x => ?_⟩
  · rw [(indRepSpaceEquivFun H ρW).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  -- Evaluate `character` by conjugating to `(G ⧸ H) → W` and summing diagonal block traces.
  dsimp only [Representation.character]
  rw [← LinearMap.trace_conj' ((Representation.coind H.subtype ρW) x) (indRepSpaceEquivFun H ρW),
    trace_block_pi_fun]
  have hdiag : ∀ q : G ⧸ H,
      LinearMap.trace K W
        ((LinearMap.proj q).comp
          (((indRepSpaceEquivFun H ρW).conj ((Representation.coind H.subtype ρW) x)).comp
            (LinearMap.single K (fun _ => W) q))) =
      if hmem : rightCosetRep H q * x * (rightCosetRep H q)⁻¹ ∈ H
      then ρW.character ⟨rightCosetRep H q * x * (rightCosetRep H q)⁻¹, hmem⟩ else 0 := by
    intro q
    let tq := rightCosetRep H q
    let q' : G ⧸ H := QuotientGroup.mk (tq * x)⁻¹
    have hiff : q' = q ↔ tq * x * tq⁻¹ ∈ H := by
      dsimp only [q']
      rw [← rightCoset_mk_inv H q, QuotientGroup.eq]
      have heq : ((tq * x)⁻¹)⁻¹ * tq⁻¹ = tq * x * tq⁻¹ := by group
      rw [heq]
    by_cases hmem : tq * x * tq⁻¹ ∈ H
    · rw [dite_eq_left hmem]
      have hlin : (LinearMap.proj q).comp
          (((indRepSpaceEquivFun H ρW).conj ((Representation.coind H.subtype ρW) x)).comp
            (LinearMap.single K (fun _ => W) q)) = ρW ⟨tq * x * tq⁻¹, hmem⟩ :=
        LinearMap.ext fun w => by
          change ρW ⟨tq * x * (rightCosetRep H q')⁻¹, _⟩
            (Pi.single (M := fun _ => W) q w q') = _
          have hstep : ∀ (r : G ⧸ H) (hr : r = q)
              (hm : tq * x * (rightCosetRep H r)⁻¹ ∈ H),
              ρW ⟨tq * x * (rightCosetRep H r)⁻¹, hm⟩ (Pi.single (M := fun _ => W) q w r) =
                ρW ⟨tq * x * tq⁻¹, hmem⟩ w := by
            rintro r rfl hm
            simp [tq]
          exact hstep q' (hiff.mpr hmem) _
      rw [hlin]
      rfl
    · rw [dite_eq_right hmem]
      have hlin : (LinearMap.proj q).comp
          (((indRepSpaceEquivFun H ρW).conj ((Representation.coind H.subtype ρW) x)).comp
            (LinearMap.single K (fun _ => W) q)) = 0 :=
        LinearMap.ext fun w => by
          change ρW ⟨tq * x * (rightCosetRep H q')⁻¹, _⟩
            (Pi.single (M := fun _ => W) q w q') = 0
          rw [Pi.single_eq_of_ne (mt hiff.mp hmem), map_zero]
      rw [hlin, map_zero]
  simp_rw [hdiag]
  -- Expand `∑ g : G` over `H × (G ⧸ H)` via `g = h.val * rightCosetRep H q`.
  let eGH : (H × (G ⧸ H)) ≃ G :=
    { toFun := fun p => p.fst.val * rightCosetRep H p.snd
      invFun := fun g =>
        (⟨g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹, mul_rightCosetRep_inv_mem H g⟩,
          QuotientGroup.mk g⁻¹)
      left_inv := fun ⟨h, q⟩ => by
        have hmk : (QuotientGroup.mk (h.val * rightCosetRep H q)⁻¹ : G ⧸ H) = q := by
          rw [rightCoset_mk_mul_left, rightCoset_mk_inv]
        refine Prod.ext (Subtype.ext ?_) hmk
        dsimp only
        rw [hmk]
        group
      right_inv := fun _ => by
        dsimp only
        group }
  rw [← Fintype.sum_equiv eGH (fun p =>
      if hmem : eGH p * x * (eGH p)⁻¹ ∈ H then ρW.character ⟨eGH p * x * (eGH p)⁻¹, hmem⟩ else 0)
    _ (fun _ => rfl), Fintype.sum_prod_type_right]
  have hper_q : ∀ q : G ⧸ H,
      (∑ h : H, if hmem : eGH (h, q) * x * (eGH (h, q))⁻¹ ∈ H
          then ρW.character ⟨eGH (h, q) * x * (eGH (h, q))⁻¹, hmem⟩ else 0) =
        (Fintype.card H : K) *
          (if hmem : rightCosetRep H q * x * (rightCosetRep H q)⁻¹ ∈ H
           then ρW.character ⟨rightCosetRep H q * x * (rightCosetRep H q)⁻¹, hmem⟩ else 0) := by
    intro q
    let tq := rightCosetRep H q
    have hterm : ∀ h : H,
        (if hmem : eGH (h, q) * x * (eGH (h, q))⁻¹ ∈ H
         then ρW.character ⟨eGH (h, q) * x * (eGH (h, q))⁻¹, hmem⟩ else 0) =
        (if hmem : tq * x * tq⁻¹ ∈ H then ρW.character ⟨tq * x * tq⁻¹, hmem⟩ else 0) := by
      intro h
      have hconj : eGH (h, q) * x * (eGH (h, q))⁻¹ = h.val * (tq * x * tq⁻¹) * h.val⁻¹ := by
        change (h.val * tq) * x * (h.val * tq)⁻¹ = h.val * (tq * x * tq⁻¹) * h.val⁻¹
        group
      have hiff : eGH (h, q) * x * (eGH (h, q))⁻¹ ∈ H ↔ tq * x * tq⁻¹ ∈ H := by
        rw [hconj]
        exact ⟨fun hm =>
          (show h.val⁻¹ * (h.val * (tq * x * tq⁻¹) * h.val⁻¹) * h.val = tq * x * tq⁻¹ by group) ▸
            H.mul_mem (H.mul_mem (H.inv_mem h.property) hm) h.property,
          fun hm => H.mul_mem (H.mul_mem h.property hm) (H.inv_mem h.property)⟩
      by_cases hm : tq * x * tq⁻¹ ∈ H
      · rw [dite_eq_left (hiff.mpr hm), dite_eq_left hm]
        have hsub : (⟨eGH (h, q) * x * (eGH (h, q))⁻¹, hiff.mpr hm⟩ : H) =
            h * ⟨tq * x * tq⁻¹, hm⟩ * h⁻¹ := Subtype.ext hconj
        rw [hsub]
        dsimp only [Representation.character]
        rw [ρW.map_mul, ρW.map_mul, LinearMap.trace_mul_comm, ← mul_assoc,
          ← ρW.map_mul, inv_mul_cancel, ρW.map_one, one_mul]
      · rw [dite_eq_right (mt hiff.mp hm), dite_eq_right hm]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hper_q]
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ hH]

private theorem coindUnitMap_equivariant
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ρW : Representation K H W) (h : H) (w : W) :
    coindUnitMap H ρW (ρW h w) =
      (Representation.coind H.subtype ρW) h.val (coindUnitMap H ρW w) := by
  apply Subtype.ext
  funext g
  change (if hg : g ∈ H then ρW ⟨g, hg⟩ (ρW h w) else 0) =
    (if hgh : g * h.val ∈ H then ρW ⟨g * h.val, hgh⟩ w else 0)
  by_cases hg : g ∈ H
  · have hgh : g * h.val ∈ H := H.mul_mem hg h.property
    simp only [hg, hgh, ↓reduceDIte]
    change ρW ⟨g, hg⟩ (ρW h w) = ρW (⟨g, hg⟩ * h) w
    rw [map_mul, mul_apply_eq_comp]
  · have hgh : g * h.val ∉ H := fun hm => hg ((H.mul_mem_cancel_right h.property).mp hm)
    simp only [hg, hgh, ↓reduceDIte]

private theorem frobeniusReciprocityLeft_inv_equivariant
    (H : Subgroup G) [Fintype (G ⧸ H)] (ρW : Representation K H W) (ρV : Representation K G V)
    (φ : ρW.IntertwiningMap (ρV.comp H.subtype)) (x : G)
    (f : Representation.coindV H.subtype ρW) :
    (∑ q : G ⧸ H,
        ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q * x)))) =
      ρV x (∑ q : G ⧸ H,
        ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q)))) := by
  have hF_inv : ∀ (h : H) (g : G),
      ρV (h.val * g)⁻¹ (φ.toLinearMap (f.val (h.val * g))) =
        ρV g⁻¹ (φ.toLinearMap (f.val g)) := by
    intro h g
    have hfg : f.val (h.val * g) = ρW h (f.val g) := f.property h g
    rw [hfg, intertwiner_map_act φ, mul_inv_rev]
    change ρV (g⁻¹ * h.val⁻¹) (ρV h.val (φ.toLinearMap (f.val g))) = _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]
  let eR : (G ⧸ H) ≃ (G ⧸ H) :=
    { toFun := Quotient.map' (fun g => x⁻¹ * g) fun g₁ g₂ hrel => by
        rw [QuotientGroup.leftRel_apply] at hrel ⊢
        have heq : (x⁻¹ * g₁)⁻¹ * (x⁻¹ * g₂) = g₁⁻¹ * g₂ := by group
        rwa [heq]
      invFun := Quotient.map' (fun g => x * g) fun g₁ g₂ hrel => by
        rw [QuotientGroup.leftRel_apply] at hrel ⊢
        have heq : (x * g₁)⁻¹ * (x * g₂) = g₁⁻¹ * g₂ := by group
        rwa [heq]
      left_inv := fun q => Quotient.inductionOn q fun g => by
        change QuotientGroup.mk (x * (x⁻¹ * g)) = QuotientGroup.mk g
        rw [mul_inv_cancel_left]
      right_inv := fun q => Quotient.inductionOn q fun g => by
        change QuotientGroup.mk (x⁻¹ * (x * g)) = QuotientGroup.mk g
        rw [inv_mul_cancel_left] }
  have hstep1 : (∑ q : G ⧸ H,
      ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q * x)))) =
    ∑ q : G ⧸ H, ρV x
      (ρV (rightCosetRep H q * x)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q * x)))) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [hstep1, ← map_sum]
  congr 1
  rw [(Fintype.sum_equiv eR.symm (fun q => ρV (rightCosetRep H (eR.symm q) * x)⁻¹
      (φ.toLinearMap (f.val (rightCosetRep H (eR.symm q) * x)))) _ fun _ => rfl).symm]
  refine rightCosetRep_sum_indep H (fun g => ρV g⁻¹ (φ.toLinearMap (f.val g))) hF_inv
    (fun q => rightCosetRep H (eR.symm q) * x) fun q => ?_
  have hmk_inv : (QuotientGroup.mk (rightCosetRep H (eR.symm q) * x)⁻¹ : G ⧸ H) =
      eR (QuotientGroup.mk (rightCosetRep H (eR.symm q))⁻¹) := by
    rw [mul_inv_rev]
    rfl
  rw [hmk_inv, rightCoset_mk_inv, Equiv.apply_symm_apply]

private theorem coind_eq_sum_coset_unit
    (H : Subgroup G) [Fintype (G ⧸ H)] [DecidablePred (· ∈ H)] (ρW : Representation K H W)
    (f : Representation.coindV H.subtype ρW) :
    f = ∑ q : G ⧸ H,
      (Representation.coind H.subtype ρW) (rightCosetRep H q)⁻¹
        (coindUnitMap H ρW (f.val (rightCosetRep H q))) := by
  let instDecQ := Classical.decEq (G ⧸ H)
  apply Subtype.ext
  funext g
  rw [Submodule.coe_sum, Finset.sum_apply]
  change f.val g = ∑ q : G ⧸ H,
    if hmem : g * (rightCosetRep H q)⁻¹ ∈ H then
      ρW ⟨g * (rightCosetRep H q)⁻¹, hmem⟩ (f.val (rightCosetRep H q))
    else 0
  let qg : G ⧸ H := QuotientGroup.mk g⁻¹
  rw [Finset.sum_eq_single qg]
  · have hmem : g * (rightCosetRep H qg)⁻¹ ∈ H := mul_rightCosetRep_inv_mem H g
    simp only [hmem, ↓reduceDIte]
    have hg : g = (⟨g * (rightCosetRep H qg)⁻¹, hmem⟩ : H).val * rightCosetRep H qg := by group
    conv_lhs => rw [hg]
    exact f.property ⟨g * (rightCosetRep H qg)⁻¹, hmem⟩ (rightCosetRep H qg)
  · intro q _ hq_ne
    have hnot : g * (rightCosetRep H q)⁻¹ ∉ H := fun hm => hq_ne <|
      (rightCoset_mk_inv H q).symm.trans (QuotientGroup.eq.mpr (by simpa using hm)).symm
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ qg) hnot

private theorem frobeniusReciprocityLeft_right_inv
    (H : Subgroup G) [Fintype (G ⧸ H)] [DecidablePred (· ∈ H)]
    (ρW : Representation K H W) (ρV : Representation K G V)
    (φ : ρW.IntertwiningMap (ρV.comp H.subtype)) (w : W) :
    (∑ q : G ⧸ H,
        ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap
          (if h : rightCosetRep H q ∈ H then ρW ⟨rightCosetRep H q, h⟩ w else 0))) =
      φ.toLinearMap w := by
  let instDecQ := Classical.decEq (G ⧸ H)
  let q1 : G ⧸ H := QuotientGroup.mk 1
  rw [Finset.sum_eq_single q1]
  · have hmem : rightCosetRep H q1 ∈ H := by
      have hmk := QuotientGroup.eq.mp (rightCoset_mk_inv H q1)
      simpa using hmk
    simp only [hmem, ↓reduceDIte]
    rw [intertwiner_map_act φ]
    change ρV (rightCosetRep H q1)⁻¹ (ρV (rightCosetRep H q1) (φ.toLinearMap w)) = _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · intro q _ hq_ne
    have hnot : rightCosetRep H q ∉ H := fun hm => hq_ne <|
      (rightCoset_mk_inv H q).symm.trans (QuotientGroup.eq.mpr (by simpa using hm))
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ q1) hnot

/-- Characteristic-free left Frobenius reciprocity
`Hom_G(Ind_H^G W, V) ≃ₗ[K] Hom_H(W, Res_H^G V)`. -/
noncomputable def frobeniusReciprocityLeft [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)]
    (ρW : Representation K H W) (ρV : Representation K G V) :
    (Representation.coind H.subtype ρW).IntertwiningMap ρV ≃ₗ[K]
      ρW.IntertwiningMap (ρV.comp H.subtype) :=
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  { toFun := fun T =>
      { toLinearMap := T.toLinearMap.comp (coindUnitMap H ρW)
        isIntertwining' := fun h => LinearMap.ext fun w => by
          change T.toLinearMap (coindUnitMap H ρW (ρW h w)) =
            ρV h.val (T.toLinearMap (coindUnitMap H ρW w))
          rw [coindUnitMap_equivariant, intertwiner_map_act T] }
    invFun := fun φ =>
      { toLinearMap :=
          { toFun := fun f =>
              ∑ q : G ⧸ H,
                ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q)))
            map_add' := fun _ _ => by
              simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
            map_smul' := fun _ _ => by
              simp only [SetLike.val_smul, Pi.smul_apply, map_smul, ← Finset.smul_sum,
                RingHom.id_apply] }
        isIntertwining' := fun x => LinearMap.ext fun f =>
          frobeniusReciprocityLeft_inv_equivariant H ρW ρV φ x f }
    map_add' := fun _ _ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
    map_smul' := fun _ _ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
    left_inv := fun T => Representation.IntertwiningMap.ext <| LinearMap.ext fun f => by
      conv_rhs => rw [coind_eq_sum_coset_unit H ρW f]
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ => (intertwiner_map_act T _ _).symm
    right_inv := fun φ => Representation.IntertwiningMap.ext <| LinearMap.ext fun w =>
      frobeniusReciprocityLeft_right_inv H ρW ρV φ w }

/-- Characteristic-free right Frobenius reciprocity
`Hom_G(V, Ind_H^G W) ≃ₗ[K] Hom_H(Res_H^G V, W)`. -/
def frobeniusReciprocityRight
    (H : Subgroup G) (ρV : Representation K G V) (ρW : Representation K H W) :
    ρV.IntertwiningMap (Representation.coind H.subtype ρW) ≃ₗ[K]
      Representation.IntertwiningMap (ρV.comp H.subtype) ρW where
  toFun T :=
    { toLinearMap :=
        { toFun := fun v => (T.toLinearMap v).val 1
          map_add' := fun _ _ => by
            rw [map_add]
            rfl
          map_smul' := fun _ _ => by
            rw [map_smul]
            rfl }
      isIntertwining' := fun h => LinearMap.ext fun v => by
        change (T.toLinearMap (ρV h.val v)).val 1 = ρW h ((T.toLinearMap v).val 1)
        rw [intertwiner_map_act T]
        change (T.toLinearMap v).val (1 * h.val) = ρW h ((T.toLinearMap v).val 1)
        rw [one_mul, ← mul_one h.val]
        exact (T.toLinearMap v).property h 1 }
  invFun φ :=
    { toLinearMap :=
        { toFun := fun v =>
            ⟨fun g => φ.toLinearMap (ρV g v), fun h g => by
              change φ.toLinearMap (ρV (h.val * g) v) = ρW h (φ.toLinearMap (ρV g v))
              rw [map_mul, mul_apply_eq_comp]
              exact intertwiner_map_act φ h (ρV g v)⟩
          map_add' := fun v₁ v₂ => Subtype.ext (funext fun g => by
            change φ.toLinearMap (ρV g (v₁ + v₂)) = _
            rw [map_add, map_add]
            rfl)
          map_smul' := fun c v => Subtype.ext (funext fun g => by
            change φ.toLinearMap (ρV g (c • v)) = _
            rw [map_smul, map_smul]
            rfl) }
      isIntertwining' := fun x => LinearMap.ext fun v => Subtype.ext (funext fun g => by
        change φ.toLinearMap (ρV g (ρV x v)) = φ.toLinearMap (ρV (g * x) v)
        rw [map_mul, mul_apply_eq_comp]) }
  map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
  left_inv T := Representation.IntertwiningMap.ext (LinearMap.ext fun v =>
    Subtype.ext (funext fun g => by
      change (T.toLinearMap (ρV g v)).val 1 = (T.toLinearMap v).val g
      rw [intertwiner_map_act T]
      change (T.toLinearMap v).val (1 * g) = (T.toLinearMap v).val g
      rw [one_mul]))
  right_inv φ := Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    change φ.toLinearMap (ρV 1 v) = φ.toLinearMap v
    rw [map_one]
    rfl)

/-- Explicit formulas for left and right Frobenius reciprocity and character inner-product
adjunction `⟨Ind_H^G χ_W, χ_V⟩_G = ⟨χ_W, Res_H^G χ_V⟩_H`. -/
theorem frobenius_reciprocity_spec_and_charInner [Fintype G]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (H : Subgroup G) [DecidablePred (· ∈ H)]
    (ρW : Representation K H W) (ρV : Representation K G V) :
    (∀ (T : (Representation.coind H.subtype ρW).IntertwiningMap ρV) (w : W),
      (frobeniusReciprocityLeft H ρW ρV T).toLinearMap w =
        T.toLinearMap (coindUnitMap H ρW w)) ∧
    (∀ (T : ρV.IntertwiningMap (Representation.coind H.subtype ρW)) (v : V),
      (frobeniusReciprocityRight H ρV ρW T).toLinearMap v = (T.toLinearMap v).val 1) ∧
    ((Fintype.card G : K) ≠ 0 →
      charInner (Representation.coind H.subtype ρW).character ρV.character =
        charInner ρW.character (Representation.character (ρV.comp H.subtype))) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun hcard => ?_⟩
  have hH_card : (Fintype.card H : K) ≠ 0 := subgroup_card_ne_zero hcard H
  have : FiniteDimensional K (Representation.coindV H.subtype ρW) :=
    (indRepSpaceEquivFun H ρW).symm.finiteDimensional
  rw [← finrank_intertwiningMap_eq_charInner hcard (Representation.coind H.subtype ρW) ρV,
    ← finrank_intertwiningMap_eq_charInner hH_card ρW (ρV.comp H.subtype),
    (frobeniusReciprocityLeft H ρW ρV).finrank_eq]

end InducedAndFrobenius

/-! ### Mackey's double-coset decomposition and irreducibility criterion -/

/-- The Mackey conjugate intersection subgroup `L ∩ s H s⁻¹`, viewed as a subgroup of `L`. -/
abbrev conjSubgroupOf {G : Type v} [Group G] (H L : Subgroup G) (s : G) : Subgroup L :=
  (H.map (MulAut.conj s)).subgroupOf L

/-- Conjugate twisted representation `W^s` of `conjSubgroupOf H L s`, acting by
`k ↦ ρW(s⁻¹ * k * s)`. -/
@[expose] def conjTwistRep {K : Type u} {G : Type v} {W : Type w} [Field K] [Group G]
    [AddCommGroup W] [Module K W] (H L : Subgroup G) (s : G) (ρW : Representation K H W) :
    Representation K (conjSubgroupOf H L s) W where
  toFun k := ρW ⟨s⁻¹ * k.val.val * s, by
    obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp k.property
    have heq' : s * h * s⁻¹ = k.val.val := heq
    have h1 : s⁻¹ * k.val.val * s = h := by
      rw [← heq', mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
    exact h1.symm ▸ hh⟩
  map_one' := by
    refine (congrArg ρW (Subtype.ext ?_)).trans (map_one ρW)
    change s⁻¹ * (1 : G) * s = 1
    rw [mul_one, inv_mul_cancel]
  map_mul' k₁ k₂ := by
    rw [← map_mul]
    refine congrArg ρW (Subtype.ext ?_)
    change s⁻¹ * (k₁.val.val * k₂.val.val) * s =
      (s⁻¹ * k₁.val.val * s) * (s⁻¹ * k₂.val.val * s)
    simp only [mul_assoc, mul_inv_cancel_left]

/-- A family `s : ι → G` is a double-coset transversal for `L \ G / H` if the double cosets
`L (s i) H` partition `G`. -/
structure IsDoubleCosetTransversal {G : Type v} [Group G] (L H : Subgroup G)
    {ι : Type*} (s : ι → G) : Prop where
  /-- Every element of `G` belongs to some double coset `L (s i) H`. -/
  exists_mem : ∀ g : G, ∃ (i : ι) (l : L) (h : H), g = l.val * s i * h.val
  /-- Distinct indices represent disjoint double cosets. -/
  unique_index : ∀ (i j : ι) (l₁ l₂ : L) (h₁ h₂ : H),
    l₁.val * s i * h₁.val = l₂.val * s j * h₂.val → i = j

/-- Every finite group admits a finite double-coset transversal for `L \ G / H`. -/
private theorem exists_doubleCosetTransversal {G : Type v} [Group G] [Finite G]
    (L H : Subgroup G) :
    ∃ (k : ℕ) (s : Fin k → G), IsDoubleCosetTransversal L H s := by
  let instFinG : Fintype G := Fintype.ofFinite G
  let instDecEqG := Classical.decEq G
  let instDecL : DecidablePred (· ∈ L) := Classical.decPred _
  let instDecH : DecidablePred (· ∈ H) := Classical.decPred _
  let dcoset (g : G) : Finset G :=
    (Finset.univ : Finset (L × H)).image fun lh => lh.fst.val * g * lh.snd.val
  let allDC : Finset (Finset G) := Finset.univ.image dcoset
  let k := allDC.card
  let eDC : Fin k ≃ allDC := (Fintype.equivFinOfCardEq (Fintype.card_coe allDC)).symm
  let s : Fin k → G := fun i => (Finset.mem_image.mp (eDC i).property).choose
  have hs_dc : ∀ i : Fin k, dcoset (s i) = (eDC i).val :=
    fun i => (Finset.mem_image.mp (eDC i).property).choose_spec.right
  have hdcoset_eq : ∀ g₁ g₂ : G, dcoset g₁ = dcoset g₂ ↔
      ∃ (l : L) (h : H), g₁ = l.val * g₂ * h.val := by
    intro g₁ g₂
    constructor
    · intro heq
      have hg₁ : g₁ ∈ dcoset g₁ :=
        Finset.mem_image.mpr ⟨(1, 1), Finset.mem_univ _, by simp⟩
      rw [heq] at hg₁
      obtain ⟨⟨l, h⟩, _, hEq⟩ := Finset.mem_image.mp hg₁
      exact ⟨l, h, hEq.symm⟩
    · rintro ⟨l, h, rfl⟩
      ext x
      simp only [dcoset, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨l', h', rfl⟩
        refine ⟨l' * l, h * h', ?_⟩
        change (l'.val * l.val) * g₂ * (h.val * h'.val) = _
        group
      · rintro ⟨l', h', rfl⟩
        refine ⟨l' * l⁻¹, h⁻¹ * h', ?_⟩
        change (l'.val * l.val⁻¹) * (l.val * g₂ * h.val) * (h.val⁻¹ * h'.val) = _
        group
  refine ⟨k, s, ⟨fun g => ?_, fun i j l₁ l₂ h₁ h₂ heq => ?_⟩⟩
  · let Cg : allDC := ⟨dcoset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
    let i := eDC.symm Cg
    have hsame : dcoset g = dcoset (s i) := by
      rw [hs_dc i, Equiv.apply_symm_apply]
    obtain ⟨l, h, hEq⟩ := (hdcoset_eq g (s i)).mp hsame
    exact ⟨i, l, h, hEq⟩
  · apply eDC.injective
    apply Subtype.ext
    rw [← hs_dc i, ← hs_dc j, hdcoset_eq]
    refine ⟨l₁⁻¹ * l₂, h₂ * h₁⁻¹, ?_⟩
    change s i = (l₁.val⁻¹ * l₂.val) * s j * (h₂.val * h₁.val⁻¹)
    have h1 : l₁.val⁻¹ * (l₁.val * s i * h₁.val) * h₁.val⁻¹ =
        l₁.val⁻¹ * (l₂.val * s j * h₂.val) * h₁.val⁻¹ := by rw [heq]
    calc s i = l₁.val⁻¹ * (l₁.val * s i * h₁.val) * h₁.val⁻¹ := by group
      _ = l₁.val⁻¹ * (l₂.val * s j * h₂.val) * h₁.val⁻¹ := h1
      _ = (l₁.val⁻¹ * l₂.val) * s j * (h₂.val * h₁.val⁻¹) := by group

section MackeyTheory

variable {K : Type u} {G : Type v} {W : Type w}
  [Field K] [Group G] [AddCommGroup W] [Module K W]

/-- **Mackey's (1951) Double-Coset Decomposition Theorem** in arbitrary characteristic (including
modular characteristic `char K ∣ |G|`): `Res_L Ind_H^G W ≃ ∏_i Ind_{L ∩ s_i H s_i⁻¹}^L W^{s_i}`. -/
theorem mackey_double_coset_decomposition [Finite G]
    (L H : Subgroup G) (ρW : Representation K H W) :
    (∃ (k : ℕ) (s : Fin k → G), IsDoubleCosetTransversal L H s) ∧
    ∀ {ι : Type*} [Fintype ι] (s : ι → G), IsDoubleCosetTransversal L H s →
      Nonempty (Representation.Equiv
        ((Representation.coind H.subtype ρW).comp L.subtype)
        (piGroupRep
          (V := fun i : ι =>
            Representation.coindV (conjSubgroupOf H L (s i)).subtype (conjTwistRep H L (s i) ρW))
          fun i : ι =>
            Representation.coind (conjSubgroupOf H L (s i)).subtype
              (conjTwistRep H L (s i) ρW))) := by
  refine ⟨exists_doubleCosetTransversal L H, fun {ι} _ s hs => ?_⟩
  -- Cover `G` by inverted double cosets `H * (s i)⁻¹ * L`.
  have hcov_inv : ∀ g : G, ∃ (i : ι) (l : L) (h : H), g = h.val * (s i)⁻¹ * l.val := by
    intro g
    obtain ⟨i, l, h, hg⟩ := hs.exists_mem g⁻¹
    refine ⟨i, l⁻¹, h⁻¹, ?_⟩
    have := congrArg Inv.inv hg
    rw [inv_inv] at this
    simpa [mul_inv_rev, mul_assoc] using this
  -- Well-definedness on overlapping double-coset factorizations `h₁ (s i₁)⁻¹ l₁ = h₂ (s i₂)⁻¹ l₂`.
  have hwd : ∀ (u : ∀ i : ι,
      Representation.coindV (conjSubgroupOf H L (s i)).subtype (conjTwistRep H L (s i) ρW))
      (i₁ i₂ : ι) (l₁ l₂ : L) (h₁ h₂ : H),
      h₁.val * (s i₁)⁻¹ * l₁.val = h₂.val * (s i₂)⁻¹ * l₂.val →
      ρW h₁ ((u i₁).val l₁) = ρW h₂ ((u i₂).val l₂) := by
    intro u i₁ i₂ l₁ l₂ h₁ h₂ heq
    have hinv := congrArg Inv.inv heq
    simp only [mul_inv_rev, inv_inv, mul_assoc] at hinv
    have hi : i₁ = i₂ := hs.unique_index i₁ i₂ l₁⁻¹ l₂⁻¹ h₁⁻¹ h₂⁻¹ (by
      change l₁.val⁻¹ * s i₁ * h₁.val⁻¹ = l₂.val⁻¹ * s i₂ * h₂.val⁻¹
      simpa [mul_assoc] using hinv)
    subst hi
    have hk_mem : (l₁ * l₂⁻¹).val ∈ H.map (MulAut.conj (s i₁)) := by
      rw [mem_conjSub_iff]
      have hcalc : (s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁ = h₁.val⁻¹ * h₂.val := by
        have h1 : h₁.val⁻¹ * (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ =
            h₁.val⁻¹ * (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := by rw [heq]
        calc (s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁
            = h₁.val⁻¹ * (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ := by group
          _ = h₁.val⁻¹ * (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := h1
          _ = h₁.val⁻¹ * h₂.val := by group
      change (s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁ ∈ H
      rw [hcalc]
      exact H.mul_mem (H.inv_mem h₁.property) h₂.property
    let k : conjSubgroupOf H L (s i₁) := ⟨l₁ * l₂⁻¹, hk_mem⟩
    have hl1 : l₁ = k.val * l₂ := by
      apply Subtype.ext
      change l₁.val = l₁.val * l₂.val⁻¹ * l₂.val
      group
    have hu : (u i₁).val (k.val * l₂) = (conjTwistRep H L (s i₁) ρW) k ((u i₁).val l₂) :=
      (u i₁).property k l₂
    rw [← hl1] at hu
    rw [hu]
    change ρW h₁ (ρW ⟨(s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁,
      (mem_conjSub_iff H (s i₁) _).mp hk_mem⟩ ((u i₁).val l₂)) = _
    rw [← mul_apply_eq_comp, ← map_mul]
    refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) ((u i₁).val l₂)
    change h₁.val * ((s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁) = h₂.val
    have h1 : (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ =
        (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := by rw [heq]
    calc h₁.val * ((s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁)
        = (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ := by group
      _ = (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := h1
      _ = h₂.val := by group
  -- Construct the Mackey linear equivalence and verify `L`-equivariance.
  let eMackey : Representation.coindV H.subtype ρW ≃ₗ[K]
      (∀ i : ι,
        Representation.coindV (conjSubgroupOf H L (s i)).subtype (conjTwistRep H L (s i) ρW)) :=
    { toFun := fun f i =>
        ⟨fun l => f.val ((s i)⁻¹ * l.val), fun k l => by
          have hk : (s i)⁻¹ * k.val.val * s i ∈ H :=
            (mem_conjSub_iff H (s i) k.val.val).mp k.property
          change f.val ((s i)⁻¹ * (k.val.val * l.val)) =
            ρW ⟨(s i)⁻¹ * k.val.val * s i, hk⟩ (f.val ((s i)⁻¹ * l.val))
          have heq : (s i)⁻¹ * (k.val.val * l.val) =
              ((s i)⁻¹ * k.val.val * s i) * ((s i)⁻¹ * l.val) := by group
          rw [heq]
          exact f.property ⟨(s i)⁻¹ * k.val.val * s i, hk⟩ ((s i)⁻¹ * l.val)⟩
      invFun := fun u =>
        ⟨fun g =>
          let i := (hcov_inv g).choose
          let l := (hcov_inv g).choose_spec.choose
          let h := (hcov_inv g).choose_spec.choose_spec.choose
          ρW h ((u i).val l),
        fun h' g => by
          dsimp only
          let i₁ := (hcov_inv (h'.val * g)).choose
          let l₁ := (hcov_inv (h'.val * g)).choose_spec.choose
          let h₁ := (hcov_inv (h'.val * g)).choose_spec.choose_spec.choose
          have hg₁ : h'.val * g = h₁.val * (s i₁)⁻¹ * l₁.val :=
            (hcov_inv (h'.val * g)).choose_spec.choose_spec.choose_spec
          let i₂ := (hcov_inv g).choose
          let l₂ := (hcov_inv g).choose_spec.choose
          let h₂ := (hcov_inv g).choose_spec.choose_spec.choose
          have hg₂ : g = h₂.val * (s i₂)⁻¹ * l₂.val :=
            (hcov_inv g).choose_spec.choose_spec.choose_spec
          have hsame : h₁.val * (s i₁)⁻¹ * l₁.val = (h' * h₂).val * (s i₂)⁻¹ * l₂.val := by
            rw [← hg₁, hg₂]
            change h'.val * (h₂.val * (s i₂)⁻¹ * l₂.val) =
              (h'.val * h₂.val) * (s i₂)⁻¹ * l₂.val
            group
          have heq := hwd u i₁ i₂ l₁ l₂ h₁ (h' * h₂) hsame
          change ρW h₁ ((u i₁).val l₁) = ρW h' (ρW h₂ ((u i₂).val l₂))
          rw [heq, map_mul, mul_apply_eq_comp]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun g => by
        dsimp only
        let i := (hcov_inv g).choose
        let l := (hcov_inv g).choose_spec.choose
        let h := (hcov_inv g).choose_spec.choose_spec.choose
        have hg : g = h.val * (s i)⁻¹ * l.val := (hcov_inv g).choose_spec.choose_spec.choose_spec
        have hg' : g = h.val * ((s i)⁻¹ * l.val) := by rw [hg, mul_assoc]
        conv_rhs => rw [hg']
        exact (f.property h ((s i)⁻¹ * l.val)).symm)
      right_inv := fun u => funext fun i => Subtype.ext (funext fun l => by
        dsimp only
        let g := (s i)⁻¹ * l.val
        let i₁ := (hcov_inv g).choose
        let l₁ := (hcov_inv g).choose_spec.choose
        let h₁ := (hcov_inv g).choose_spec.choose_spec.choose
        have hg₁ : g = h₁.val * (s i₁)⁻¹ * l₁.val :=
          (hcov_inv g).choose_spec.choose_spec.choose_spec
        have hsame : h₁.val * (s i₁)⁻¹ * l₁.val = (1 : H).val * (s i)⁻¹ * l.val := by
          rw [← hg₁]
          simp [g]
        have heq := hwd u i₁ i l₁ l h₁ 1 hsame
        rw [heq, map_one]
        rfl) }
  refine nonempty_equiv_iff.mpr ⟨eMackey, fun x f => funext fun i =>
    Subtype.ext (funext fun l => ?_)⟩
  change f.val ((s i)⁻¹ * l.val * x.val) = f.val ((s i)⁻¹ * (l.val * x.val))
  rw [mul_assoc]

private theorem isIrredGroupRep_iff_finrank_end_eq_one {V : Type*}
    [IsAlgClosed K] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) :
    Representation.IsIrreducible ρ ↔ Module.finrank K (Representation.IntertwiningMap ρ ρ) = 1 := by
  constructor
  · exact finrank_intertwiner_irred_self
  · intro h1
    obtain ⟨m, d, σ, hσ_irred, hiso⟩ :=
      exists_fin_irred_decomposition hcard (Module.finrank K V) ρ rfl
    have : ∀ i : Fin m,
        FiniteDimensional K (Representation.IntertwiningMap (σ i) (piGroupRep σ)) :=
      fun i => finiteDimensional_intertwiningMap (σ i) (piGroupRep σ)
    have : ∀ i j : Fin m, FiniteDimensional K (Representation.IntertwiningMap (σ i) (σ j)) :=
      fun i j => finiteDimensional_intertwiningMap (σ i) (σ j)
    have hfin_eq : Module.finrank K
        (Representation.IntertwiningMap (piGroupRep σ) (piGroupRep σ)) = 1 := by
      rw [← (intertwinerCongrEquiv (Classical.choice hiso) (Classical.choice hiso)).finrank_eq, h1]
    have hsum_eq : ∑ i : Fin m, ∑ j : Fin m,
        Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)) = 1 := by
      rw [(intertwinerPiLeftEquiv σ (piGroupRep σ)).finrank_eq,
        Module.finrank_pi_fintype] at hfin_eq
      rw [← hfin_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(intertwinerPiEquiv σ (σ i)).finrank_eq, Module.finrank_pi_fintype]
    have hdiag_ge : m ≤ ∑ i : Fin m, ∑ j : Fin m,
        Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)) := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hself : Module.finrank K (Representation.IntertwiningMap (σ i) (σ i)) = 1 :=
            finrank_intertwiner_irred_self (hσ_irred i)
          rw [← hself]
          exact Finset.single_le_sum
            (f := fun j => Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)))
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      subst hm0
      simp at hsum_eq
    have hm1 : m = 1 := by omega
    subst hm1
    let e1 : (∀ j : Fin 1, Fin (d j) → K) ≃ₗ[K] (Fin (d 0) → K) :=
      { toFun := fun f => f 0
        invFun := fun v j => finCastLinearEquiv K (congrArg d (Subsingleton.elim 0 j)) v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => funext fun j => by
          fin_cases j
          funext k
          rfl
        right_inv := fun _ => funext fun _ => rfl }
    have hiso0 : Nonempty ((piGroupRep σ).Equiv (σ 0)) :=
      nonempty_equiv_iff.mpr ⟨e1, fun _ _ => rfl⟩
    have hiso_symm : Nonempty ((σ 0).Equiv ρ) :=
      hiso.elim fun φ₁ => hiso0.elim fun φ₂ => ⟨(φ₁.trans φ₂).symm⟩
    exact hiso_symm.elim (isIrreducible_of_equiv · (hσ_irred 0))

private theorem conjTwistDoubleCosetMap_isIntertwining
    (H : Subgroup G) (ρW : Representation K H W) {s s' : G} {h₁ h₂ : H}
    (hs : s' = h₁.val * s * h₂.val)
    (T : Representation.IntertwiningMap (ρW.comp (conjSubgroupOf H H s).subtype)
      (conjTwistRep H H s ρW))
    (k : conjSubgroupOf H H s') (w : W) :
    ρW h₂⁻¹ (T.toLinearMap (ρW h₁⁻¹ ((ρW.comp (conjSubgroupOf H H s').subtype) k w))) =
      (conjTwistRep H H s' ρW) k (ρW h₂⁻¹ (T.toLinearMap (ρW h₁⁻¹ w))) := by
  have hmem : h₁.val⁻¹ * k.val.val * h₁.val ∈ H.map (MulAut.conj s) := by
    rw [mem_conjSub_iff]
    set kv : G := k.val.val
    have heq : s⁻¹ * (h₁.val⁻¹ * kv * h₁.val) * s =
        h₂.val * (s'⁻¹ * kv * s') * h₂.val⁻¹ := by
      rw [hs]
      group
    rw [heq]
    exact H.mul_mem (H.mul_mem h₂.property ((mem_conjSub_iff H s' kv).mp k.property))
      (H.inv_mem h₂.property)
  let k0 : conjSubgroupOf H H s := ⟨h₁⁻¹ * k.val * h₁, hmem⟩
  have hact1 : (ρW h₁⁻¹) ((ρW.comp (conjSubgroupOf H H s').subtype) k w) =
      (ρW.comp (conjSubgroupOf H H s).subtype) k0 (ρW h₁⁻¹ w) := by
    change ρW h₁⁻¹ (ρW k.val w) = ρW (h₁⁻¹ * k.val * h₁) (ρW h₁⁻¹ w)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) w
    change h₁.val⁻¹ * k.val.val = h₁.val⁻¹ * k.val.val * h₁.val * h₁.val⁻¹
    group
  rw [hact1, intertwiner_map_act T]
  change ρW h₂⁻¹ (ρW ⟨s⁻¹ * (h₁.val⁻¹ * k.val.val * h₁.val) * s,
    (mem_conjSub_iff H s _).mp hmem⟩ _) =
    ρW ⟨s'⁻¹ * k.val.val * s', (mem_conjSub_iff H s' _).mp k.property⟩ (ρW h₂⁻¹ _)
  rw [← mul_apply_eq_comp (ρW h₂⁻¹),
    ← mul_apply_eq_comp (ρW ⟨s'⁻¹ * k.val.val * s', (mem_conjSub_iff H s' _).mp k.property⟩),
    ← map_mul, ← map_mul]
  refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) _
  set kv : G := k.val.val
  change h₂.val⁻¹ * (s⁻¹ * (h₁.val⁻¹ * kv * h₁.val) * s) = (s'⁻¹ * kv * s') * h₂.val⁻¹
  rw [hs]
  group

private def conjTwistDoubleCosetMap
    (H : Subgroup G) (ρW : Representation K H W) {s s' : G} {h₁ h₂ : H}
    (hs : s' = h₁.val * s * h₂.val)
    (T : Representation.IntertwiningMap (ρW.comp (conjSubgroupOf H H s).subtype)
      (conjTwistRep H H s ρW)) :
    Representation.IntertwiningMap (ρW.comp (conjSubgroupOf H H s').subtype)
      (conjTwistRep H H s' ρW) where
  toLinearMap := (ρW h₂⁻¹).comp (T.toLinearMap.comp (ρW h₁⁻¹))
  isIntertwining' k := LinearMap.ext (conjTwistDoubleCosetMap_isIntertwining H ρW hs T k)

private def intertwiner_conjTwist_doubleCoset_equiv
    (H : Subgroup G) (ρW : Representation K H W) {s s' : G} {h₁ h₂ : H}
    (hs : s' = h₁.val * s * h₂.val) :
    Representation.IntertwiningMap (ρW.comp (conjSubgroupOf H H s).subtype)
        (conjTwistRep H H s ρW) ≃ₗ[K]
      Representation.IntertwiningMap (ρW.comp (conjSubgroupOf H H s').subtype)
        (conjTwistRep H H s' ρW) :=
  have hs' : s = (h₁⁻¹).val * s' * (h₂⁻¹).val := by
    change s = h₁.val⁻¹ * s' * h₂.val⁻¹
    rw [hs]
    group
  { toFun := conjTwistDoubleCosetMap H ρW hs
    invFun := conjTwistDoubleCosetMap H ρW hs'
    map_add' := fun T₁ T₂ => Representation.IntertwiningMap.ext <| LinearMap.ext fun w =>
      map_add (ρW h₂⁻¹) (T₁.toLinearMap (ρW h₁⁻¹ w)) (T₂.toLinearMap (ρW h₁⁻¹ w))
    map_smul' := fun c T => Representation.IntertwiningMap.ext <| LinearMap.ext fun w =>
      map_smul (ρW h₂⁻¹) c (T.toLinearMap (ρW h₁⁻¹ w))
    left_inv := fun T => Representation.IntertwiningMap.ext <| LinearMap.ext fun w => by
      change ρW h₂⁻¹⁻¹ (ρW h₂⁻¹ (T.toLinearMap (ρW h₁⁻¹ (ρW h₁⁻¹⁻¹ w)))) = T.toLinearMap w
      rw [inv_inv, inv_inv, ← mul_apply_eq_comp (ρW h₂), ← map_mul, mul_inv_cancel, map_one,
        ← mul_apply_eq_comp (ρW h₁⁻¹), ← map_mul, inv_mul_cancel, map_one]
      rfl
    right_inv := fun T => Representation.IntertwiningMap.ext <| LinearMap.ext fun w => by
      change ρW h₂⁻¹ (ρW h₂⁻¹⁻¹ (T.toLinearMap (ρW h₁⁻¹⁻¹ (ρW h₁⁻¹ w)))) = T.toLinearMap w
      rw [inv_inv, inv_inv, ← mul_apply_eq_comp (ρW h₂⁻¹), ← map_mul, inv_mul_cancel, map_one,
        ← mul_apply_eq_comp (ρW h₁), ← map_mul, mul_inv_cancel, map_one]
      rfl }

private theorem subsingleton_intertwiner_iff_no_subiso {G' : Type v} [Group G'] [Fintype G']
    (hcard : (Fintype.card G' : K) ≠ 0) (ρ₁ ρ₂ : Representation K G' W) :
    Subsingleton (Representation.IntertwiningMap ρ₁ ρ₂) ↔
      ∀ (U₁ U₂ : Submodule K W)
        (hU₁ : ∀ g : G', ∀ u ∈ U₁, ρ₁ g u ∈ U₁),
        (∀ g : G', ∀ u ∈ U₂, ρ₂ g u ∈ U₂) →
        U₁ ≠ ⊥ →
        ¬ ∃ e : U₁ ≃ₗ[K] U₂, ∀ (g : G') (u : U₁),
          (e ⟨ρ₁ g u.val, hU₁ g u.val u.property⟩).val = ρ₂ g (e u).val := by
  constructor
  · intro hsub U₁ U₂ hU₁ _ hne ⟨e, he⟩
    obtain ⟨U₁', hU₁', hcompl⟩ := maschke_exists_invariant_compl hcard ρ₁ U₁ hU₁
    let eC := Submodule.prodEquivOfIsCompl U₁ U₁' hcompl
    let π : W →ₗ[K] U₁ := (LinearMap.fst K U₁ U₁').comp eC.symm.toLinearMap
    let π' : W →ₗ[K] U₁' := (LinearMap.snd K U₁ U₁').comp eC.symm.toLinearMap
    have hsplit : ∀ v : W, (π v).val + (π' v).val = v := fun v => eC.apply_symm_apply v
    have hπ_left : ∀ u : U₁, π u.val = u := fun u => by
      have heq : eC (u, 0) = u.val := by
        change u.val + 0 = u.val
        rw [add_zero]
      have hsym : eC.symm u.val = (u, 0) := by
        rw [← heq, eC.symm_apply_apply]
      change (eC.symm u.val).fst = u
      rw [hsym]
    have hπ_right : ∀ u' : U₁', π u'.val = 0 := fun u' => by
      have heq : eC (0, u') = u'.val := by
        change 0 + u'.val = u'.val
        rw [zero_add]
      have hsym : eC.symm u'.val = (0, u') := by
        rw [← heq, eC.symm_apply_apply]
      change (eC.symm u'.val).fst = 0
      rw [hsym]
    let T : Representation.IntertwiningMap ρ₁ ρ₂ :=
      { toLinearMap := U₂.subtype.comp (e.toLinearMap.comp π)
        isIntertwining' := fun g => LinearMap.ext fun v => by
          have hπ_act : π (ρ₁ g v) = ⟨ρ₁ g (π v).val, hU₁ g _ (π v).property⟩ := by
            conv_lhs => rw [← hsplit v, map_add, map_add]
            rw [hπ_left ⟨ρ₁ g (π v).val, hU₁ g _ (π v).property⟩,
              hπ_right ⟨ρ₁ g (π' v).val, hU₁' g _ (π' v).property⟩, add_zero]
          change (e (π (ρ₁ g v))).val = ρ₂ g (e (π v)).val
          rw [hπ_act, he g (π v)] }
    have hT0 : T = 0 := Subsingleton.elim T 0
    apply hne
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hval := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hT0) u
    change (e (π u)).val = 0 at hval
    rw [hπ_left ⟨u, hu⟩] at hval
    have heu : e ⟨u, hu⟩ = 0 := Subtype.ext hval
    exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp heu)
  · intro hno
    refine ⟨fun T₁ T₂ => ?_⟩
    by_contra hne
    let T := T₁ - T₂
    have hTne : T ≠ 0 := sub_ne_zero.mpr hne
    have hker_inv : ∀ g : G', ∀ v ∈ LinearMap.ker T.toLinearMap,
        ρ₁ g v ∈ LinearMap.ker T.toLinearMap := by
      intro g v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [intertwiner_map_act T, hv, map_zero]
    obtain ⟨U₁, hU₁, hcompl⟩ :=
      maschke_exists_invariant_compl hcard ρ₁ (LinearMap.ker T.toLinearMap) hker_inv
    let U₂ := LinearMap.range T.toLinearMap
    have hU₂ : ∀ g : G', ∀ w ∈ U₂, ρ₂ g w ∈ U₂ := by
      rintro g _ ⟨v, rfl⟩
      exact ⟨ρ₁ g v, intertwiner_map_act T g v⟩
    have hU₁_ne : U₁ ≠ ⊥ := by
      intro hbot
      apply hTne
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      have hv_top : v ∈ LinearMap.ker T.toLinearMap := by
        have htop : LinearMap.ker T.toLinearMap = ⊤ := by
          rw [← sup_bot_eq (LinearMap.ker T.toLinearMap), ← hbot, hcompl.sup_eq_top]
        exact htop ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hv_top
    let f : U₁ →ₗ[K] U₂ :=
      { toFun := fun u => ⟨T.toLinearMap u.val, ⟨u.val, rfl⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add T.toLinearMap _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul T.toLinearMap _ _) }
    have hfbij : Function.Bijective f := by
      constructor
      · intro u₁ u₂ heq
        have hsub : u₁.val - u₂.val ∈ LinearMap.ker T.toLinearMap := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact congrArg Subtype.val heq
        have hmem1 : u₁.val - u₂.val ∈ U₁ := U₁.sub_mem u₁.property u₂.property
        have h0 : u₁.val - u₂.val = 0 := by
          have : u₁.val - u₂.val ∈ LinearMap.ker T.toLinearMap ⊓ U₁ := ⟨hsub, hmem1⟩
          rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
        exact Subtype.ext (sub_eq_zero.mp h0)
      · rintro ⟨_, v, rfl⟩
        let eC := Submodule.prodEquivOfIsCompl (LinearMap.ker T.toLinearMap) U₁ hcompl
        let p := eC.symm v
        have hv : p.fst.val + p.snd.val = v := eC.apply_symm_apply v
        refine ⟨p.snd, Subtype.ext ?_⟩
        change T.toLinearMap p.snd.val = T.toLinearMap v
        conv_rhs => rw [← hv, map_add]
        have hk0 : T.toLinearMap p.fst.val = 0 := LinearMap.mem_ker.mp p.fst.property
        rw [hk0, zero_add]
    exact hno U₁ U₂ hU₁ hU₂ hU₁_ne ⟨LinearEquiv.ofBijective f hfbij,
      fun g u => intertwiner_map_act T g u.val⟩

/-- **Mackey's (1951) Irreducibility Criterion (`iff`)** across every algebraically closed field
`K` with `(|G| : K) ≠ 0`, in both intertwiner-vanishing and disjoint-subrepresentation forms. -/
theorem mackey_irreducibility_iff [IsAlgClosed K] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [FiniteDimensional K W] (H : Subgroup G) (ρW : Representation K H W) :
    ((Representation.coind H.subtype ρW).IsIrreducible ↔
      ρW.IsIrreducible ∧
        ∀ s : G, s ∉ H →
          Subsingleton (Representation.IntertwiningMap
            (ρW.comp (conjSubgroupOf H H s).subtype) (conjTwistRep H H s ρW))) ∧
    ((Representation.coind H.subtype ρW).IsIrreducible ↔
      ρW.IsIrreducible ∧
        ∀ s : G, s ∉ H →
          ∀ (U₁ U₂ : Submodule K W)
            (hU₁ : ∀ k : conjSubgroupOf H H s, ∀ u ∈ U₁,
              (ρW.comp (conjSubgroupOf H H s).subtype) k u ∈ U₁),
            (∀ k : conjSubgroupOf H H s, ∀ u ∈ U₂, (conjTwistRep H H s ρW) k u ∈ U₂) →
            U₁ ≠ ⊥ →
            ¬ ∃ e : U₁ ≃ₗ[K] U₂, ∀ (k : conjSubgroupOf H H s) (u : U₁),
              (e ⟨(ρW.comp (conjSubgroupOf H H s).subtype) k u.val, hU₁ k u.val u.property⟩).val =
                (conjTwistRep H H s ρW) k (e u).val) := by
  let instDecH : DecidablePred (· ∈ H) := Classical.decPred _
  have : FiniteDimensional K (Representation.coindV H.subtype ρW) :=
    (indRepSpaceEquivFun H ρW).symm.finiteDimensional
  have hH_card : (Fintype.card H : K) ≠ 0 := subgroup_card_ne_zero hcard H
  have hsub_iff : ∀ s : G,
      Subsingleton (Representation.IntertwiningMap
        (ρW.comp (conjSubgroupOf H H s).subtype) (conjTwistRep H H s ρW)) ↔
      ∀ (U₁ U₂ : Submodule K W)
        (hU₁ : ∀ k : conjSubgroupOf H H s, ∀ u ∈ U₁,
          (ρW.comp (conjSubgroupOf H H s).subtype) k u ∈ U₁),
        (∀ k : conjSubgroupOf H H s, ∀ u ∈ U₂, (conjTwistRep H H s ρW) k u ∈ U₂) →
        U₁ ≠ ⊥ →
        ¬ ∃ e : U₁ ≃ₗ[K] U₂, ∀ (k : conjSubgroupOf H H s) (u : U₁),
          (e ⟨(ρW.comp (conjSubgroupOf H H s).subtype) k u.val, hU₁ k u.val u.property⟩).val =
            (conjTwistRep H H s ρW) k (e u).val := by
    intro s
    let I := conjSubgroupOf H H s
    let instDecI : DecidablePred (· ∈ I) := Classical.decPred _
    have hI_card : (Fintype.card I : K) ≠ 0 := subgroup_card_ne_zero hH_card I
    exact subsingleton_intertwiner_iff_no_subiso hI_card (ρW.comp I.subtype)
      (conjTwistRep H H s ρW)
  -- Decompose `End_G(Ind_H^G W)` over double-coset representatives via Mackey + Frobenius.
  have hmain : (Representation.coind H.subtype ρW).IsIrreducible ↔
      ρW.IsIrreducible ∧
        ∀ s : G, s ∉ H →
          Subsingleton (Representation.IntertwiningMap
            (ρW.comp (conjSubgroupOf H H s).subtype) (conjTwistRep H H s ρW)) := by
    obtain ⟨⟨k, s, hs⟩, hmackey⟩ := mackey_double_coset_decomposition H H ρW
    have hM := hmackey s hs
    have hend_equiv : Representation.IntertwiningMap
        (Representation.coind H.subtype ρW) (Representation.coind H.subtype ρW) ≃ₗ[K]
        (∀ i : Fin k, Representation.IntertwiningMap
          (ρW.comp (conjSubgroupOf H H (s i)).subtype) (conjTwistRep H H (s i) ρW)) :=
      (frobeniusReciprocityLeft H ρW (Representation.coind H.subtype ρW)).trans <|
        (intertwinerCongrEquiv (.refl ρW) (Classical.choice hM)).trans <|
          (intertwinerPiEquiv _ ρW).trans <|
            LinearEquiv.piCongrRight fun i =>
              frobeniusReciprocityRight (conjSubgroupOf H H (s i)) ρW
                (conjTwistRep H H (s i) ρW)
    -- Isolate the identity double coset `i₀` (where `s i₀ ∈ H`) whose summand is `End_H(W)`.
    obtain ⟨i₀, l₀, h₀, h1_eq⟩ := hs.exists_mem 1
    have hs_i0_mem : s i₀ ∈ H := by
      have heq : s i₀ = l₀.val⁻¹ * h₀.val⁻¹ := by
        have := congrArg (fun z => l₀.val⁻¹ * z * h₀.val⁻¹) h1_eq
        simpa [mul_assoc] using this.symm
      rw [heq]
      exact H.mul_mem (H.inv_mem l₀.property) (H.inv_mem h₀.property)
    have hsi_not_mem : ∀ i : Fin k, i ≠ i₀ → s i ∉ H := by
      intro i hne hmem
      apply hne
      exact hs.unique_index i i₀ 1 1 (⟨s i, hmem⟩⁻¹) (⟨s i₀, hs_i0_mem⟩⁻¹) (by simp)
    have hi0_equiv : Representation.IntertwiningMap
        (ρW.comp (conjSubgroupOf H H (s i₀)).subtype) (conjTwistRep H H (s i₀) ρW) ≃ₗ[K]
        Representation.IntertwiningMap ρW ρW := by
      have h1 : (1 : G) = (1 : H).val * s i₀ * (⟨s i₀, hs_i0_mem⟩⁻¹ : H).val := by simp
      let eStep1 := intertwiner_conjTwist_doubleCoset_equiv H ρW h1
      let eStep2 : Representation.IntertwiningMap
          (ρW.comp (conjSubgroupOf H H 1).subtype) (conjTwistRep H H 1 ρW) ≃ₗ[K]
          Representation.IntertwiningMap ρW ρW :=
        { toFun := fun T =>
            { toLinearMap := T.toLinearMap
              isIntertwining' := fun h => LinearMap.ext fun w => by
                have hmem1 : h.val ∈ H.map (MulAut.conj (1 : G)) := by
                  rw [mem_conjSub_iff]
                  simp [h.property]
                have hact := intertwiner_map_act T ⟨h, hmem1⟩ w
                simpa [conjTwistRep] using hact }
          invFun := fun T =>
            { toLinearMap := T.toLinearMap
              isIntertwining' := fun k => LinearMap.ext fun w => by
                have hact := intertwiner_map_act T k.val w
                simpa [conjTwistRep] using hact }
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => Representation.IntertwiningMap.ext rfl
          right_inv := fun _ => Representation.IntertwiningMap.ext rfl }
      exact eStep1.trans eStep2
    have : ∀ i : Fin k, FiniteDimensional K (Representation.IntertwiningMap
        (ρW.comp (conjSubgroupOf H H (s i)).subtype) (conjTwistRep H H (s i) ρW)) :=
      fun i => finiteDimensional_intertwiningMap _ _
    have hfin_sum : Module.finrank K (Representation.IntertwiningMap
          (Representation.coind H.subtype ρW) (Representation.coind H.subtype ρW)) =
        Module.finrank K (Representation.IntertwiningMap ρW ρW) +
          ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (Representation.IntertwiningMap
            (ρW.comp (conjSubgroupOf H H (s i)).subtype) (conjTwistRep H H (s i) ρW)) := by
      rw [hend_equiv.finrank_eq, Module.finrank_pi_fintype,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi0_equiv.finrank_eq]
    -- Compare `finrank End_G(Ind W) = 1` with `finrank End_H(W) = 1` and off-diagonal vanishing.
    rw [isIrredGroupRep_iff_finrank_end_eq_one hcard (Representation.coind H.subtype ρW),
      isIrredGroupRep_iff_finrank_end_eq_one hH_card ρW, hfin_sum]
    constructor
    · intro hsum1
      have : FiniteDimensional K (Representation.IntertwiningMap ρW ρW) :=
        finiteDimensional_intertwiningMap ρW ρW
      have hW_ne0 : Module.finrank K (Representation.IntertwiningMap ρW ρW) ≠ 0 := by
        intro h0
        have hsub : Subsingleton (Representation.IntertwiningMap ρW ρW) :=
          Module.finrank_zero_iff.mp h0
        have hid0 : Representation.IntertwiningMap.id ρW = 0 := Subsingleton.elim _ _
        have hWsub : Subsingleton W := ⟨fun w₁ w₂ => by
          have h1 : w₁ = 0 :=
            LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hid0) w₁
          have h2 : w₂ = 0 :=
            LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hid0) w₂
          exact h1.trans h2.symm⟩
        have hInd_sub : Subsingleton (Representation.coindV H.subtype ρW) := ⟨fun _ _ =>
          Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
        have hEnd_sub : Subsingleton (Representation.IntertwiningMap
            (Representation.coind H.subtype ρW) (Representation.coind H.subtype ρW)) :=
          ⟨fun _ _ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ =>
            Subsingleton.elim _ _)⟩
        have hend0 : Module.finrank K (Representation.IntertwiningMap
            (Representation.coind H.subtype ρW) (Representation.coind H.subtype ρW)) = 0 :=
          Module.finrank_zero_of_subsingleton
        rw [hfin_sum] at hend0
        omega
      have hW1 : Module.finrank K (Representation.IntertwiningMap ρW ρW) = 1 := by omega
      have hrest0 : ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (Representation.IntertwiningMap
          (ρW.comp (conjSubgroupOf H H (s i)).subtype) (conjTwistRep H H (s i) ρW)) = 0 := by omega
      refine ⟨hW1, fun g hg => ?_⟩
      obtain ⟨i, l, h, heq⟩ := hs.exists_mem g
      have hne : i ≠ i₀ := by
        intro hi
        subst hi
        apply hg
        rw [heq]
        exact H.mul_mem (H.mul_mem l.property hs_i0_mem) h.property
      have hfi0 : Module.finrank K (Representation.IntertwiningMap
          (ρW.comp (conjSubgroupOf H H (s i)).subtype) (conjTwistRep H H (s i) ρW)) = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest0) i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      have hfg0 : Module.finrank K (Representation.IntertwiningMap
          (ρW.comp (conjSubgroupOf H H g).subtype) (conjTwistRep H H g ρW)) = 0 := by
        rw [← (intertwiner_conjTwist_doubleCoset_equiv H ρW heq).finrank_eq, hfi0]
      have : FiniteDimensional K (Representation.IntertwiningMap
          (ρW.comp (conjSubgroupOf H H g).subtype) (conjTwistRep H H g ρW)) :=
        finiteDimensional_intertwiningMap _ _
      exact Module.finrank_zero_iff.mp hfg0
    · rintro ⟨hW1, hall⟩
      rw [hW1]
      have hrest0 : ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (Representation.IntertwiningMap
          (ρW.comp (conjSubgroupOf H H (s i)).subtype) (conjTwistRep H H (s i) ρW)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hsub := hall (s i) (hsi_not_mem i (Finset.mem_erase.mp hi).left)
        exact Module.finrank_zero_of_subsingleton
      rw [hrest0, add_zero]
  refine ⟨hmain, hmain.trans ?_⟩
  exact and_congr Iff.rfl (forall_congr' fun s => imp_congr_right fun _ => hsub_iff s)

end MackeyTheory

end Cslib.RepresentationTheory.CharactersAndMackey
