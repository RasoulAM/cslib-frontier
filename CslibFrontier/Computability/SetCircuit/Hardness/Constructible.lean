/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Builder
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructible families of sets

Closure properties of `(k, ℓ)`-constructible and purely `(k, ℓ)`-constructible families
(Section 4 of [Anonymous][Anonymous2026SetCircuits]).

* Free operations (Lemma 4.2): a constructible family stays constructible when we add an
  ultimately periodic set (a), a Boolean combination of members (b), a set
  `{w | a w + b ∈ X}` for a member `X`, an admissible `a` and an integer `b` (c), or an affine
  image `a X + b` of a member (d). Purely constructible families are closed under (a), (b), (d).
* One multiplication (Lemma 4.4): divisor sets `X i * V` of members `X i ⊆ V` of a purely
  `(k, ℓ)`-constructible family cost one complex multiplication together.
* One addition (Lemma 4.5): sums `U j + W j` of members cost one complex addition together.

The proofs append gates to a circuit with the API of
`CslibFrontier.Computability.SetCircuit.Builder`.
Lemma 4.5 tags the summands with offsets `q j` and `L + j` below a power of two `B`, where
`q` is the number of sums and `L = 2 q² + 1`, instead of the offsets `(q + 1) j` and
`Θ + j - (q + 1) j` of the source; either choice separates the sums.

## Main results

* `Cslib.SetCircuit.Hardness.Constructible.insert_of_ultimatelyPeriodic`,
  `.insert_union`, `.insert_inter`, `.insert_compl`, `.insert_preimage`, `.insert_affine`:
  Lemma 4.2, and the analogues for `PurelyConstructible`.
* `Cslib.SetCircuit.Hardness.Constructible.union_range`, `.insert_biUnion`, `.insert_biInter`,
  `.insert_setOf`: iterated free operations and Boolean combinations.
* `Cslib.SetCircuit.Hardness.PurelyConstructible.union_range_mul_V`: Lemma 4.4.
* `Cslib.SetCircuit.Hardness.Constructible.union_range_add`: Lemma 4.5.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

open scoped Pointwise
open Circuit

variable {k ℓ k' ℓ' : ℕ} {F G : Set (Set ℕ)} {X Y : Set ℕ}

/-! ### Admissible scales and affine images -/

theorem Admissible.one : Admissible 1 := ⟨0, 0, rfl⟩

theorem Admissible.mul {D D' : ℕ} (h : Admissible D) (h' : Admissible D') :
    Admissible (D * D') := by
  obtain ⟨a, b, rfl⟩ := h
  obtain ⟨c, d, rfl⟩ := h'
  exact ⟨a + c, b + d, by ring⟩

theorem Admissible.pos {D : ℕ} (h : Admissible D) : 0 < D := by
  obtain ⟨a, b, rfl⟩ := h
  positivity

theorem admissible_two_pow (n : ℕ) : Admissible (2 ^ n) := ⟨n, 0, by simp⟩

theorem admissible_seven_pow (n : ℕ) : Admissible (7 ^ n) := ⟨0, n, by simp⟩

theorem affine_affine (m c D θ : ℕ) (X : Set ℕ) :
    affine m c (affine D θ X) = affine (m * D) (m * θ + c) X := by
  simp only [affine, Set.image_image]
  congr 1
  funext x
  ring

@[simp] theorem affine_one_zero (X : Set ℕ) : affine 1 0 X = X := by simp [affine]

theorem affine_eq_image_image (m c : ℕ) (X : Set ℕ) :
    affine m c X = (· + c) '' ((m * ·) '' X) := by
  simp only [affine, Set.image_image]

theorem affine_injective {D : ℕ} (hD : 0 < D) (θ : ℕ) :
    Function.Injective fun x : ℕ => D * x + θ :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hD (Nat.add_right_cancel h)

/-! ### Ultimately periodic sets -/

theorem UltimatelyPeriodic.of_forall {p : ℕ} (hp : 0 < p) (h : ∀ n, n ∈ X ↔ n + p ∈ X) :
    UltimatelyPeriodic X :=
  ⟨0, p, hp, fun n _ => h n⟩

theorem ultimatelyPeriodic_univ : UltimatelyPeriodic (Set.univ : Set ℕ) :=
  .of_forall one_pos fun _ => by simp

theorem ultimatelyPeriodic_V : UltimatelyPeriodic V :=
  .of_forall (p := 7) (by norm_num) fun n => by simp only [V, Set.mem_ofPred_eq]; omega

theorem ultimatelyPeriodic_lt (c : ℕ) : UltimatelyPeriodic {n | c < n} :=
  ⟨c + 1, 1, one_pos, fun n hn => by simp only [Set.mem_ofPred_eq]; omega⟩

theorem ultimatelyPeriodic_le (c : ℕ) : UltimatelyPeriodic {n | c ≤ n} :=
  ⟨c, 1, one_pos, fun n hn => by simp only [Set.mem_ofPred_eq]; omega⟩

/-- The numbers whose `7`-adic valuation is exactly `c`. -/
theorem ultimatelyPeriodic_seven_pow (c : ℕ) :
    UltimatelyPeriodic {n | 7 ^ c ∣ n ∧ ¬7 ^ (c + 1) ∣ n} := by
  refine .of_forall (p := 7 ^ (c + 1)) (by positivity) fun n => ?_
  simp only [Set.mem_ofPred_eq, Nat.dvd_add_left (dvd_refl _),
    Nat.dvd_add_left (pow_dvd_pow 7 (Nat.le_succ c))]

private theorem mem_iff_add_mul {t p : ℕ} (h : ∀ n ≥ t, n ∈ X ↔ n + p ∈ X) :
    ∀ m r, t ≤ r → (r ∈ X ↔ r + p * m ∈ X) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro r hr
    rw [ih r hr, h _ (by omega), mul_add, mul_one, add_assoc]

/-- An ultimately periodic set is a finite union of singletons and arithmetic progressions. -/
private theorem eq_union_of_ultimatelyPeriodic [DecidablePred (· ∈ X)] {t p : ℕ} (hp : 0 < p)
    (h : ∀ n ≥ t, n ∈ X ↔ n + p ∈ X) :
    X = (⋃ n ∈ (Finset.range t).filter (· ∈ X), {n}) ∪
      ⋃ r ∈ (Finset.Ico t (t + p)).filter (· ∈ X), affine p r Set.univ := by
  have key := mem_iff_add_mul h
  ext n
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Ico, Set.mem_singleton_iff, affine, Set.mem_image, Set.mem_univ, true_and,
    exists_prop]
  constructor
  · intro hn
    by_cases hnt : n < t
    · exact Or.inl ⟨n, ⟨hnt, hn⟩, rfl⟩
    · have hd := Nat.mod_add_div (n - t) p
      have hlt := Nat.mod_lt (n - t) hp
      refine Or.inr ⟨t + (n - t) % p, ⟨⟨by omega, by omega⟩, ?_⟩, (n - t) / p, by omega⟩
      rw [key ((n - t) / p) _ (by omega)]
      convert hn using 1
      omega
  · rintro (⟨m, ⟨-, hm⟩, rfl⟩ | ⟨r, ⟨⟨hr, -⟩, hrX⟩, x, rfl⟩)
    · exact hm
    · rw [add_comm]
      exact (key x r hr).1 hrX

theorem buildable_affine_univ (C : Circuit) (m c : ℕ) : C.Buildable (affine m c Set.univ) := by
  rw [affine_eq_image_image]
  exact ((buildable_univ C).dilate m).translate c

/-- Lemma 4.2 (a), at the level of circuits: ultimately periodic sets are buildable. -/
theorem UltimatelyPeriodic.buildable (hX : UltimatelyPeriodic X) (C : Circuit) :
    C.Buildable X := by
  classical
  obtain ⟨t, p, hp, h⟩ := hX
  rw [eq_union_of_ultimatelyPeriodic hp h]
  exact (buildable_biUnion _ fun n _ => buildable_singleton C n).union
    (buildable_biUnion _ fun r _ => buildable_affine_univ C p r)

/-- A dilation followed by a translation of a buildable affine image. -/
theorem _root_.Cslib.SetCircuit.Circuit.Buildable.affine {C : Circuit} {D θ : ℕ}
    (h : C.Buildable (affine D θ X)) (m c : ℕ) : C.Buildable (affine (m * D) (m * θ + c) X) := by
  rw [← affine_affine, affine_eq_image_image]
  exact (h.dilate m).translate c

/-- Finitely many affine images, made available with one common scale and offset. The offset is
`0` if all given offsets are. -/
theorem exists_common_scale {ι : Type*} (C : Circuit) (s : Finset ι) (X : ι → Set ℕ)
    (θ D : ι → ℕ) (hD : ∀ i ∈ s, Admissible (D i))
    (hX : ∀ i ∈ s, C.Buildable (affine (D i) (θ i) (X i))) :
    ∃ D' θ', Admissible D' ∧ ((∀ i ∈ s, θ i = 0) → θ' = 0) ∧
      ∀ i ∈ s, C.Buildable (affine D' θ' (X i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, .one, fun _ => rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨D', θ', hD', hθ', hb⟩ :=
      ih (fun i hi => hD i (by simp [hi])) fun i hi => hX i (by simp [hi])
    refine ⟨D a * D', D a * θ' + D' * θ a, (hD a (by simp)).mul hD', fun h0 => ?_, ?_⟩
    · rw [hθ' fun i hi => h0 i (by simp [hi]), h0 a (by simp)]
      simp
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have := Buildable.affine (hX i (by simp)) D' (D i * θ')
        rwa [mul_comm D', add_comm (D' * θ i)] at this
      · exact Buildable.affine (hb i hi) (D a) (D' * θ a)

/-! ### A common generalisation of the two notions -/

/-- Constructibility with offsets forced to `0` when `pure` holds. -/
private def ConstrB (pure : Bool) (k ℓ : ℕ) (F : Set (Set ℕ)) : Prop :=
  ∃ C : Circuit, C.WellFormed ∧ C.complexMulCount ≤ k ∧ C.complexAddCount ≤ ℓ ∧
    ∀ X ∈ F, ∃ θ, (pure = true → θ = 0) ∧ Computes C X θ

private theorem constrB_false : ConstrB false k ℓ F ↔ Constructible k ℓ F := by
  simp [ConstrB, Constructible]

private theorem constrB_true : ConstrB true k ℓ F ↔ PurelyConstructible k ℓ F := by
  simp [ConstrB, PurelyConstructible]

theorem Computes.mono {C C' : Circuit} {θ : ℕ} (h : Computes C X θ)
    (hC : C.gates <+: C'.gates) : Computes C' X θ := by
  obtain ⟨D, hD, h⟩ := h
  exact ⟨D, hD, HasValue.mono hC h⟩

theorem Computes.buildable {C : Circuit} {θ : ℕ} (h : Computes C X θ) :
    ∃ D, Admissible D ∧ C.Buildable (affine D θ X) := by
  obtain ⟨D, hD, h⟩ := h
  exact ⟨D, hD, HasValue.buildable h⟩

variable {p : Bool}

private theorem ConstrB.mono (h : ConstrB p k ℓ F) (hG : G ⊆ F) (hk : k ≤ k') (hl : ℓ ≤ ℓ') :
    ConstrB p k' ℓ' G := by
  obtain ⟨C, hC, h1, h2, hF⟩ := h
  exact ⟨C, hC, h1.trans hk, h2.trans hl, fun X hX => hF X (hG hX)⟩

/-- Adding a set that is buildable as an admissible affine image from every circuit carrying
the family. -/
private theorem ConstrB.insert_of (h : ConstrB p k ℓ F) {X' : Set ℕ}
    (hX : ∀ C : Circuit, C.WellFormed → (∀ X ∈ F, ∃ θ, (p = true → θ = 0) ∧ Computes C X θ) →
      ∃ D θ, Admissible D ∧ (p = true → θ = 0) ∧ C.Buildable (affine D θ X')) :
    ConstrB p k ℓ (insert X' F) := by
  obtain ⟨C, hC, hk, hl, hF⟩ := h
  obtain ⟨D, θ, hD, hθ, hb⟩ := hX C hC hF
  obtain ⟨C', hC', hv⟩ := hb C (Extends.refl hC)
  refine ⟨C', hC'.wellFormed, by have := hC'.2.2.1; omega, by have := hC'.2.2.2; omega, ?_⟩
  rintro Y (rfl | hY)
  · exact ⟨θ, hθ, D, hD, hv⟩
  · obtain ⟨θ', h1, h2⟩ := hF Y hY
    exact ⟨θ', h1, h2.mono hC'.prefix⟩

private theorem ConstrB.insert_up (h : ConstrB p k ℓ F) (hX : UltimatelyPeriodic X) :
    ConstrB p k ℓ (insert X F) :=
  h.insert_of fun C _ _ => ⟨1, 0, .one, fun _ => rfl, by simpa using hX.buildable C⟩

/-- Two members, with a common scale and offset. -/
private theorem exists_common_scale₂ {C : Circuit}
    (hX : ∃ θ, (p = true → θ = 0) ∧ Computes C X θ)
    (hY : ∃ θ, (p = true → θ = 0) ∧ Computes C Y θ) :
    ∃ D θ, Admissible D ∧ (p = true → θ = 0) ∧ C.Buildable (affine D θ X) ∧
      C.Buildable (affine D θ Y) := by
  obtain ⟨θX, hθX, DX, hDX, hvX⟩ := hX
  obtain ⟨θY, hθY, DY, hDY, hvY⟩ := hY
  refine ⟨DY * DX, DY * θX + DX * θY, hDY.mul hDX, fun hp => by simp [hθX hp, hθY hp],
    Buildable.affine (HasValue.buildable hvX) DY (DX * θY), ?_⟩
  have := Buildable.affine (HasValue.buildable hvY) DX (DY * θX)
  rwa [mul_comm DX, add_comm (DX * θY)] at this

private theorem ConstrB.insert_union (h : ConstrB p k ℓ F) (hX : X ∈ F) (hY : Y ∈ F) :
    ConstrB p k ℓ (insert (X ∪ Y) F) :=
  h.insert_of fun _ _ hF => by
    obtain ⟨D, θ, hD, hθ, h1, h2⟩ := exists_common_scale₂ (hF X hX) (hF Y hY)
    exact ⟨D, θ, hD, hθ, by rw [affine, Set.image_union]; exact h1.union h2⟩

private theorem ConstrB.insert_inter (h : ConstrB p k ℓ F) (hX : X ∈ F) (hY : Y ∈ F) :
    ConstrB p k ℓ (insert (X ∩ Y) F) :=
  h.insert_of fun _ _ hF => by
    obtain ⟨D, θ, hD, hθ, h1, h2⟩ := exists_common_scale₂ (hF X hX) (hF Y hY)
    exact ⟨D, θ, hD, hθ, by
      rw [affine, Set.image_inter (affine_injective hD.pos θ)]; exact h1.inter h2⟩

private theorem ConstrB.insert_compl (h : ConstrB p k ℓ F) (hX : X ∈ F) :
    ConstrB p k ℓ (insert Xᶜ F) :=
  h.insert_of fun C _ hF => by
    obtain ⟨θ, hθ, D, hD, hv⟩ := hF X hX
    refine ⟨D, θ, hD, hθ, ?_⟩
    rw [Set.compl_eq_univ_sdiff, affine, Set.image_sdiff (affine_injective hD.pos θ)]
    exact (buildable_affine_univ C D θ).diff (HasValue.buildable hv)

private theorem ConstrB.insert_affine (h : ConstrB p k ℓ F) (hX : X ∈ F) (a b : ℕ) :
    ConstrB p k ℓ (insert (affine a b X) F) :=
  h.insert_of fun _ _ hF => by
    obtain ⟨θ, hθ, D, hD, hv⟩ := hF X hX
    refine ⟨D, a * θ, hD, fun hp => by simp [hθ hp], ?_⟩
    have := Buildable.affine (HasValue.buildable hv) a (D * b)
    rwa [affine_affine, mul_comm D a, add_comm (D * b)]

/-- Adding finitely many sets, each obtained from any family containing `F`. -/
private theorem ConstrB.union_range {ι : Type*} [Finite ι] {f : ι → Set ℕ}
    (h : ConstrB p k ℓ F)
    (hf : ∀ i G, F ⊆ G → ConstrB p k ℓ G → ConstrB p k ℓ (insert (f i) G)) :
    ConstrB p k ℓ (F ∪ Set.range f) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ConstrB p k ℓ (F ∪ f '' s) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have := hf a _ Set.subset_union_left ih
    refine this.mono ?_ le_rfl le_rfl
    rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert]

private theorem ConstrB.insert_biUnion {ι : Type*} (h : ConstrB p k ℓ F) (s : Finset ι)
    {X : ι → Set ℕ} (hX : ∀ i ∈ s, X i ∈ F) : ConstrB p k ℓ (insert (⋃ i ∈ s, X i) F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.insert_up ⟨0, 1, one_pos, by simp⟩
  | insert a s ha ih =>
    have ih := ih fun i hi => hX i (by simp [hi])
    have := ih.insert_union (X := X a) (Set.mem_insert_of_mem _ (hX a (by simp)))
      (Set.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert]
    exact this.mono (Set.insert_subset_insert (Set.subset_insert _ _)) le_rfl le_rfl

private theorem ConstrB.insert_biInter {ι : Type*} (h : ConstrB p k ℓ F) (s : Finset ι)
    {X : ι → Set ℕ} (hX : ∀ i ∈ s, X i ∈ F) : ConstrB p k ℓ (insert (⋂ i ∈ s, X i) F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.insert_up ultimatelyPeriodic_univ
  | insert a s ha ih =>
    have ih := ih fun i hi => hX i (by simp [hi])
    have := ih.insert_inter (X := X a) (Set.mem_insert_of_mem _ (hX a (by simp)))
      (Set.mem_insert_self _ _)
    rw [Finset.set_biInter_insert]
    exact this.mono (Set.insert_subset_insert (Set.subset_insert _ _)) le_rfl le_rfl

private theorem setOf_eq_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : ι → Set ℕ) (b : (ι → Prop) → Prop) [DecidablePred fun ε : ι → Bool =>
      b fun i => ε i = true] :
    {y | b fun i => y ∈ Y i} =
      ⋃ ε ∈ Finset.univ.filter (fun ε : ι → Bool => b fun i => ε i = true),
        ⋂ i ∈ (Finset.univ : Finset ι), (bif ε i then Y i else (Y i)ᶜ) := by
  classical
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_prop, forall_const]
  constructor
  · intro hy
    refine ⟨fun i => decide (y ∈ Y i), by simpa using hy, fun i => ?_⟩
    by_cases h : y ∈ Y i <;> simp [h]
  · rintro ⟨ε, hε, hy⟩
    convert hε using 2 with i
    have := hy i
    cases h : ε i <;> simp_all

private theorem ConstrB.insert_setOf {ι : Type*} [Finite ι] (h : ConstrB p k ℓ F)
    {Y : ι → Set ℕ} (hY : ∀ i, Y i ∈ F) (b : (ι → Prop) → Prop) :
    ConstrB p k ℓ (insert {y | b fun i => y ∈ Y i} F) := by
  classical
  have := Fintype.ofFinite ι
  have h₁ := h.union_range (f := fun i => (Y i)ᶜ) fun i G hG hG' => hG'.insert_compl (hG (hY i))
  have hmem : ∀ (ε : ι → Bool) i, (bif ε i then Y i else (Y i)ᶜ) ∈ F ∪ Set.range
      (fun i => (Y i)ᶜ) := fun ε i => by
    cases ε i
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (hY i)
  have h₂ := h₁.union_range (f := fun ε : ι → Bool =>
      ⋂ i ∈ (Finset.univ : Finset ι), (bif ε i then Y i else (Y i)ᶜ))
    fun ε G hG hG' => hG'.insert_biInter _ fun i _ => hG (hmem ε i)
  have h₃ := h₂.insert_biUnion (Finset.univ.filter fun ε : ι → Bool => b fun i => ε i = true)
    (X := fun ε => ⋂ i ∈ (Finset.univ : Finset ι), (bif ε i then Y i else (Y i)ᶜ))
    fun ε _ => Or.inr ⟨ε, rfl⟩
  rw [setOf_eq_biUnion]
  exact h₃.mono (Set.insert_subset_insert (Set.subset_union_left.trans Set.subset_union_left))
    le_rfl le_rfl

/-! ### Free operations (Lemma 4.2) -/

theorem constructible_empty (k ℓ : ℕ) : Constructible k ℓ ∅ :=
  ⟨⟨[.const 0]⟩, ⟨by simp, fun k hk i hi => by simp_all [Gate.preds]⟩,
    by simp [complexMulCount, isComplexMul], by simp [complexAddCount, isComplexAdd], by simp⟩

theorem purelyConstructible_empty (k ℓ : ℕ) : PurelyConstructible k ℓ ∅ :=
  ⟨⟨[.const 0]⟩, ⟨by simp, fun k hk i hi => by simp_all [Gate.preds]⟩,
    by simp [complexMulCount, isComplexMul], by simp [complexAddCount, isComplexAdd], by simp⟩

theorem PurelyConstructible.constructible (h : PurelyConstructible k ℓ F) :
    Constructible k ℓ F := by
  obtain ⟨C, hC, h1, h2, hF⟩ := h
  exact ⟨C, hC, h1, h2, fun X hX => ⟨0, hF X hX⟩⟩

/-- A subfamily with larger budgets. -/
theorem Constructible.mono (h : Constructible k ℓ F) (hG : G ⊆ F) (hk : k ≤ k')
    (hl : ℓ ≤ ℓ') : Constructible k' ℓ' G :=
  constrB_false.1 ((constrB_false.2 h).mono hG hk hl)

theorem PurelyConstructible.mono (h : PurelyConstructible k ℓ F) (hG : G ⊆ F) (hk : k ≤ k')
    (hl : ℓ ≤ ℓ') : PurelyConstructible k' ℓ' G :=
  constrB_true.1 ((constrB_true.2 h).mono hG hk hl)

theorem Constructible.subset (h : Constructible k ℓ F) (hG : G ⊆ F) : Constructible k ℓ G :=
  h.mono hG le_rfl le_rfl

theorem PurelyConstructible.subset (h : PurelyConstructible k ℓ F) (hG : G ⊆ F) :
    PurelyConstructible k ℓ G :=
  h.mono hG le_rfl le_rfl

/-- Lemma 4.2 (a). -/
theorem Constructible.insert_of_ultimatelyPeriodic (h : Constructible k ℓ F)
    (hX : UltimatelyPeriodic X) : Constructible k ℓ (insert X F) :=
  constrB_false.1 ((constrB_false.2 h).insert_up hX)

/-- Lemma 4.2 (a), pure version. -/
theorem PurelyConstructible.insert_of_ultimatelyPeriodic (h : PurelyConstructible k ℓ F)
    (hX : UltimatelyPeriodic X) : PurelyConstructible k ℓ (insert X F) :=
  constrB_true.1 ((constrB_true.2 h).insert_up hX)

/-- Lemma 4.2 (b), union. -/
theorem Constructible.insert_union (h : Constructible k ℓ F) (hX : X ∈ F) (hY : Y ∈ F) :
    Constructible k ℓ (insert (X ∪ Y) F) :=
  constrB_false.1 ((constrB_false.2 h).insert_union hX hY)

/-- Lemma 4.2 (b), intersection. -/
theorem Constructible.insert_inter (h : Constructible k ℓ F) (hX : X ∈ F) (hY : Y ∈ F) :
    Constructible k ℓ (insert (X ∩ Y) F) :=
  constrB_false.1 ((constrB_false.2 h).insert_inter hX hY)

/-- Lemma 4.2 (b), complement. -/
theorem Constructible.insert_compl (h : Constructible k ℓ F) (hX : X ∈ F) :
    Constructible k ℓ (insert Xᶜ F) :=
  constrB_false.1 ((constrB_false.2 h).insert_compl hX)

/-- Lemma 4.2 (b), union, pure version. -/
theorem PurelyConstructible.insert_union (h : PurelyConstructible k ℓ F) (hX : X ∈ F)
    (hY : Y ∈ F) : PurelyConstructible k ℓ (insert (X ∪ Y) F) :=
  constrB_true.1 ((constrB_true.2 h).insert_union hX hY)

/-- Lemma 4.2 (b), intersection, pure version. -/
theorem PurelyConstructible.insert_inter (h : PurelyConstructible k ℓ F) (hX : X ∈ F)
    (hY : Y ∈ F) : PurelyConstructible k ℓ (insert (X ∩ Y) F) :=
  constrB_true.1 ((constrB_true.2 h).insert_inter hX hY)

/-- Lemma 4.2 (b), complement, pure version. -/
theorem PurelyConstructible.insert_compl (h : PurelyConstructible k ℓ F) (hX : X ∈ F) :
    PurelyConstructible k ℓ (insert Xᶜ F) :=
  constrB_true.1 ((constrB_true.2 h).insert_compl hX)

/-- Lemma 4.2 (d): the affine image `a X + b` of a member. The source assumes `a ≥ 1`; the
construction works for every `a`. -/
theorem Constructible.insert_affine (h : Constructible k ℓ F) (hX : X ∈ F) (a b : ℕ) :
    Constructible k ℓ (insert (affine a b X) F) :=
  constrB_false.1 ((constrB_false.2 h).insert_affine hX a b)

/-- Lemma 4.2 (d), pure version. -/
theorem PurelyConstructible.insert_affine (h : PurelyConstructible k ℓ F) (hX : X ∈ F)
    (a b : ℕ) : PurelyConstructible k ℓ (insert (affine a b X) F) :=
  constrB_true.1 ((constrB_true.2 h).insert_affine hX a b)

/-- Lemma 4.2 (c): the set `{w | a w + b ∈ X}` for a member `X`, an admissible `a` and an
integer `b`. -/
theorem Constructible.insert_preimage (h : Constructible k ℓ F) (hX : X ∈ F) {a : ℕ}
    (ha : Admissible a) (b : ℤ) :
    Constructible k ℓ (insert {w : ℕ | (a * w + b : ℤ) ∈ ((↑) '' X : Set ℤ)} F) := by
  refine constrB_false.1 ((constrB_false.2 h).insert_of fun C _ hF => ?_)
  obtain ⟨θ, -, D, hD, hv⟩ := hF X hX
  -- translate by `|b| D` so that the offset `θ + |b| D + D b` is nonnegative
  set θ₁ := θ + b.natAbs * D
  set e : ℕ := (θ₁ + D * b : ℤ).toNat
  have he : (e : ℤ) = θ₁ + D * b := Int.toNat_of_nonneg (by
    have h1 := neg_abs_le b
    have h2 : (0 : ℤ) ≤ D := by positivity
    have h3 : (0 : ℤ) ≤ θ := by positivity
    push_cast [θ₁]
    nlinarith [mul_nonneg h2 (show 0 ≤ |b| + b by linarith)])
  refine ⟨a * D, e, ha.mul hD, fun h => absurd h (by simp), ?_⟩
  have hb := (Buildable.affine (HasValue.buildable hv) 1 (b.natAbs * D)).inter
    (buildable_affine_univ C (a * D) e)
  convert hb using 1
  ext n
  simp only [affine, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ,
    true_and, one_mul]
  have hDpos := hD.pos
  constructor
  · rintro ⟨w, ⟨x, hx, hxw⟩, rfl⟩
    refine ⟨⟨x, hx, ?_⟩, w, rfl⟩
    zify
    rw [he]
    push_cast [θ₁]
    linear_combination (D : ℤ) * hxw
  · rintro ⟨⟨x, hx, rfl⟩, w, hw⟩
    refine ⟨w, ⟨x, hx, ?_⟩, hw⟩
    have hw' : ((a * D * w + e : ℕ) : ℤ) = ((D * x + (θ + b.natAbs * D) : ℕ) : ℤ) := by
      rw [hw]
    push_cast at hw'
    rw [he] at hw'
    push_cast [θ₁] at hw'
    have : (D : ℤ) * (x - (a * w + b)) = 0 := by linear_combination -hw'
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith

/-- Adding finitely many sets at once, each obtainable by free operations from any family
containing `F`. -/
theorem Constructible.union_range {ι : Type*} [Finite ι] {f : ι → Set ℕ}
    (h : Constructible k ℓ F)
    (hf : ∀ i G, F ⊆ G → Constructible k ℓ G → Constructible k ℓ (insert (f i) G)) :
    Constructible k ℓ (F ∪ Set.range f) :=
  constrB_false.1 ((constrB_false.2 h).union_range fun i G hG hG' =>
    constrB_false.2 (hf i G hG (constrB_false.1 hG')))

theorem PurelyConstructible.union_range {ι : Type*} [Finite ι] {f : ι → Set ℕ}
    (h : PurelyConstructible k ℓ F)
    (hf : ∀ i G, F ⊆ G → PurelyConstructible k ℓ G →
      PurelyConstructible k ℓ (insert (f i) G)) :
    PurelyConstructible k ℓ (F ∪ Set.range f) :=
  constrB_true.1 ((constrB_true.2 h).union_range fun i G hG hG' =>
    constrB_true.2 (hf i G hG (constrB_true.1 hG')))

theorem Constructible.insert_biUnion {ι : Type*} (h : Constructible k ℓ F) (s : Finset ι)
    {X : ι → Set ℕ} (hX : ∀ i ∈ s, X i ∈ F) : Constructible k ℓ (insert (⋃ i ∈ s, X i) F) :=
  constrB_false.1 ((constrB_false.2 h).insert_biUnion s hX)

theorem Constructible.insert_biInter {ι : Type*} (h : Constructible k ℓ F) (s : Finset ι)
    {X : ι → Set ℕ} (hX : ∀ i ∈ s, X i ∈ F) : Constructible k ℓ (insert (⋂ i ∈ s, X i) F) :=
  constrB_false.1 ((constrB_false.2 h).insert_biInter s hX)

/-- A Boolean combination `{y | b ([y ∈ Y i])ᵢ}` of finitely many members. -/
theorem Constructible.insert_setOf {ι : Type*} [Finite ι] (h : Constructible k ℓ F)
    {Y : ι → Set ℕ} (hY : ∀ i, Y i ∈ F) (b : (ι → Prop) → Prop) :
    Constructible k ℓ (insert {y | b fun i => y ∈ Y i} F) :=
  constrB_false.1 ((constrB_false.2 h).insert_setOf hY b)

theorem PurelyConstructible.insert_setOf {ι : Type*} [Finite ι] (h : PurelyConstructible k ℓ F)
    {Y : ι → Set ℕ} (hY : ∀ i, Y i ∈ F) (b : (ι → Prop) → Prop) :
    PurelyConstructible k ℓ (insert {y | b fun i => y ∈ Y i} F) :=
  constrB_true.1 ((constrB_true.2 h).insert_setOf hY b)

/-! ### One multiplication (Lemma 4.4) -/

private theorem seven_pow_dvd_iff {w : ℕ} (hw : ¬7 ∣ w) (m c : ℕ) :
    7 ^ m ∣ 7 ^ c * w ↔ m ≤ c := by
  constructor
  · intro h
    by_contra hmc
    have : 7 ^ c * 7 ∣ 7 ^ c * w := by
      rw [← pow_succ]; exact (pow_dvd_pow 7 (by omega)).trans h
    exact hw (Nat.dvd_of_mul_dvd_mul_left (by positivity) this)
  · intro h
    exact (pow_dvd_pow 7 h).mul_right w

private theorem not_seven_dvd {a x v : ℕ} (hx : x ∈ V) (hv : v ∈ V) : ¬7 ∣ 2 ^ a * x * v := by
  have p7 : Nat.Prime 7 := Nat.prime_seven
  intro h
  rcases (Nat.Prime.dvd_mul p7).1 h with h | h
  · rcases (Nat.Prime.dvd_mul p7).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) (p7.dvd_of_dvd_pow h)
      omega
    · exact hx.2 h
  · exact hv.2 h

/-- The part of `(⋃ j, 7 ^ e j D X j) V` with `7`-adic valuation `ν₇ D + e i`. -/
private theorem iUnion_mul_V_inter {ι : Type*} {e : ι → ℕ} (he : Function.Injective e)
    {X : ι → Set ℕ} (hXV : ∀ i, X i ⊆ V) (a b : ℕ) (i : ι) :
    (⋃ j, affine (7 ^ e j * (2 ^ a * 7 ^ b)) 0 (X j)) * V ∩
        {n | 7 ^ (b + e i) ∣ n ∧ ¬7 ^ (b + e i + 1) ∣ n} =
      affine (7 ^ e i * (2 ^ a * 7 ^ b)) 0 (X i * V) := by
  have key : ∀ j x v, x ∈ X j → v ∈ V →
      (7 ^ e j * (2 ^ a * 7 ^ b) * x + 0) * v = 7 ^ (b + e j) * (2 ^ a * x * v) :=
    fun _ _ _ _ _ => by ring
  ext n
  simp only [Set.mem_inter_iff, Set.mem_mul, Set.mem_iUnion, affine, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z, ⟨j, x, hx, rfl⟩, v, hv, rfl⟩, h1, h2⟩
    rw [key j x v hx hv, seven_pow_dvd_iff (not_seven_dvd (hXV j hx) hv)] at h1 h2
    obtain rfl : j = i := he (by omega)
    exact ⟨x * v, ⟨x, hx, v, hv, rfl⟩, by ring⟩
  · rintro ⟨w, ⟨x, hx, v, hv, rfl⟩, rfl⟩
    have hw := key i x v hx hv
    refine ⟨⟨_, ⟨i, x, hx, rfl⟩, v, hv, by rw [hw]; ring⟩, ?_⟩
    rw [show 7 ^ e i * (2 ^ a * 7 ^ b) * (x * v) + 0 = 7 ^ (b + e i) * (2 ^ a * x * v) by ring,
      seven_pow_dvd_iff (not_seven_dvd (hXV i hx) hv),
      seven_pow_dvd_iff (not_seven_dvd (hXV i hx) hv)]
    omega

/-- **Lemma 4.4** (one multiplication): adding the divisor sets `X i * V` of finitely many members
`X i ⊆ V` of a purely `(k, ℓ)`-constructible family costs one complex multiplication. -/
theorem PurelyConstructible.union_range_mul_V {ι : Type*} [Finite ι] {X : ι → Set ℕ}
    (h : PurelyConstructible k ℓ F) (hXF : ∀ i, X i ∈ F) (hXV : ∀ i, X i ⊆ V) :
    PurelyConstructible (k + 1) ℓ (F ∪ Set.range fun i => X i * V) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨C, hC, hk, hl, hF⟩ := h
  choose D hD hv using fun i => hF (X i) (hXF i)
  obtain ⟨D', θ', hD', hθ', hb⟩ := exists_common_scale C Finset.univ X (fun _ => 0) D
    (fun i _ => hD i) fun i _ => HasValue.buildable (hv i)
  obtain rfl : θ' = 0 := hθ' fun _ _ => rfl
  obtain ⟨a, b, rfl⟩ := hD'
  set e : ι → ℕ := fun i => Fintype.equivFin ι i
  have he : Function.Injective e := fun i j hij =>
    (Fintype.equivFin ι).injective (Fin.ext hij)
  set Z := ⋃ j, affine (7 ^ e j * (2 ^ a * 7 ^ b)) 0 (X j)
  have hZ : C.Buildable Z := buildable_iUnion fun i => by
    simpa using (hb i (Finset.mem_univ i)).affine (7 ^ e i) 0
  obtain ⟨C₁, h₁, hZ₁⟩ := hZ C (Extends.refl hC)
  obtain ⟨C₂, h₂, hV₂⟩ := ultimatelyPeriodic_V.buildable C C₁ h₁
  obtain ⟨C₃, h₃, hZV⟩ := exists_extends_mul h₂.wellFormed (hZ₁.mono h₂.prefix) hV₂
  have hnew : ∀ i ∈ (Finset.univ : Finset ι),
      C₃.Buildable (affine (7 ^ e i * (2 ^ a * 7 ^ b)) 0 (X i * V)) := fun i _ => by
    rw [← iUnion_mul_V_inter he hXV a b i]
    exact hZV.buildable.inter ((ultimatelyPeriodic_seven_pow _).buildable C₃)
  obtain ⟨C₄, h₄, hall⟩ := Buildable.exists_extends_forall _ hnew (Extends.refl h₃.wellFormed)
  obtain ⟨hpre, hwf, hmul, hadd⟩ := h₁.trans (h₂.trans (h₃.trans h₄))
  refine ⟨C₄, hwf, by omega, by omega, ?_⟩
  rintro Y (hY | ⟨i, rfl⟩)
  · exact (hF Y hY).mono hpre
  · exact ⟨_, (admissible_seven_pow _).mul ⟨a, b, rfl⟩, hall i (Finset.mem_univ i)⟩

/-! ### One addition (Lemma 4.5) -/

private theorem eq_of_mul_add_eq {B y m t c : ℕ} (h : B * y + t = B * m + c) (ht : t < B)
    (hc : c < B) : t = c := by
  have := congrArg (· % B) h
  simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hc] using this

/-- The sums `U i + W i`, tagged by `q e i` and `L + e i` below `B`, are separated by the residue
`L + (q + 1) e i` modulo `B`. -/
private theorem iUnion_add_inter {ι : Type*} {e : ι → ℕ} (he : Function.Injective e) {q : ℕ}
    (heq : ∀ i, e i < q) (U W : ι → Set ℕ) {D θ B L : ℕ} (hL : 2 * (q * q) < L)
    (hB : 2 * L + 2 * q < B) (i : ι) :
    ((⋃ j, (affine (B * D) (B * θ + q * e j) (U j) ∪
        affine (B * D) (B * θ + (L + e j)) (W j))) +
      (⋃ j, (affine (B * D) (B * θ + q * e j) (U j) ∪
        affine (B * D) (B * θ + (L + e j)) (W j)))) ∩
        affine B (L + (q * e i + e i)) Set.univ =
      affine (B * D) (2 * (B * θ) + (L + (q * e i + e i))) (U i + W i) := by
  have hq : ∀ j, q * e j ≤ q * q := fun j => Nat.mul_le_mul_left q (heq j).le
  have hqq := Nat.le_mul_self q
  have hei := heq i
  have hqi := hq i
  ext n
  simp only [Set.mem_inter_iff, Set.mem_add, Set.mem_iUnion, Set.mem_union, affine,
    Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, ⟨j, hx⟩, y, ⟨j', hy⟩, rfl⟩, m, hm⟩
    have hj := heq j
    have hj' := heq j'
    have hqj := hq j
    have hqj' := hq j'
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have := eq_of_mul_add_eq (y := D * u + θ + (D * w + θ)) (t := q * e j + q * e j')
        (by rw [hm]; ring) (by omega) (by omega)
      omega
    · have := eq_of_mul_add_eq (y := D * u + θ + (D * w + θ)) (t := q * e j + (L + e j'))
        (by rw [hm]; ring) (by omega) (by omega)
      have h1 : e j' = e i := by
        have := congrArg (· % q) (show q * e j + e j' = q * e i + e i by omega)
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hei] using this
      have h2 : e j = e i := Nat.eq_of_mul_eq_mul_left (show 0 < q by omega) (by omega)
      obtain rfl := he h1
      obtain rfl := he h2
      exact ⟨u + w, ⟨u, hu, w, hw, rfl⟩, by ring⟩
    · have := eq_of_mul_add_eq (y := D * u + θ + (D * w + θ)) (t := L + e j + q * e j')
        (by rw [hm]; ring) (by omega) (by omega)
      have h1 : e j = e i := by
        have := congrArg (· % q) (show q * e j' + e j = q * e i + e i by omega)
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hei] using this
      have h2 : e j' = e i := Nat.eq_of_mul_eq_mul_left (show 0 < q by omega) (by omega)
      obtain rfl := he h1
      obtain rfl := he h2
      exact ⟨w + u, ⟨w, hw, u, hu, rfl⟩, by ring⟩
    · have := eq_of_mul_add_eq (y := D * u + θ + (D * w + θ)) (t := L + e j + (L + e j'))
        (by rw [hm]; ring) (by omega) (by omega)
      omega
  · rintro ⟨z, ⟨u, hu, w, hw, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨i, Or.inl ⟨u, hu, rfl⟩⟩, _, ⟨i, Or.inr ⟨w, hw, rfl⟩⟩, by ring⟩,
      D * (u + w) + 2 * θ, by ring⟩

/-- **Lemma 4.5** (one addition): adding the sums `U j + W j` of finitely many pairs of members of
a `(k, ℓ)`-constructible family costs one complex addition. -/
theorem Constructible.union_range_add {ι : Type*} [Finite ι] {U W : ι → Set ℕ}
    (h : Constructible k ℓ F) (hU : ∀ i, U i ∈ F) (hW : ∀ i, W i ∈ F) :
    Constructible k (ℓ + 1) (F ∪ Set.range fun i => U i + W i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨C, hC, hk, hl, hF⟩ := h
  let X : Bool × ι → Set ℕ := fun x => bif x.1 then U x.2 else W x.2
  have hX : ∀ x, ∃ θ, Computes C (X x) θ := fun
    | (true, i) => hF _ (hU i)
    | (false, i) => hF _ (hW i)
  choose θ D hD hv using hX
  obtain ⟨D', θ', hD', -, hb⟩ := exists_common_scale C Finset.univ X θ D
    (fun i _ => hD i) fun i _ => HasValue.buildable (hv i)
  set q := Fintype.card ι
  set e : ι → ℕ := fun i => Fintype.equivFin ι i
  have he : Function.Injective e := fun i j hij =>
    (Fintype.equivFin ι).injective (Fin.ext hij)
  have heq : ∀ i, e i < q := fun i => (Fintype.equivFin ι i).isLt
  set L := 2 * (q * q) + 1
  set B := 2 ^ (2 * L + 2 * q)
  have hB : 2 * L + 2 * q < B := Nat.lt_two_pow_self
  set Z := ⋃ j, (affine (B * D') (B * θ' + q * e j) (U j) ∪
    affine (B * D') (B * θ' + (L + e j)) (W j))
  have hZ : C.Buildable Z := buildable_iUnion fun j =>
    ((hb (true, j) (Finset.mem_univ _)).affine B _).union
      ((hb (false, j) (Finset.mem_univ _)).affine B _)
  obtain ⟨C₁, h₁, hZ₁⟩ := hZ C (Extends.refl hC)
  obtain ⟨C₂, h₂, hZZ⟩ := exists_extends_add h₁.wellFormed hZ₁ hZ₁
  have hnew : ∀ i ∈ (Finset.univ : Finset ι), C₂.Buildable
      (affine (B * D') (2 * (B * θ') + (L + (q * e i + e i))) (U i + W i)) := fun i _ => by
    rw [← iUnion_add_inter he heq U W (by omega) hB i]
    exact hZZ.buildable.inter (buildable_affine_univ C₂ _ _)
  obtain ⟨C₃, h₃, hall⟩ := Buildable.exists_extends_forall _ hnew (Extends.refl h₂.wellFormed)
  have hpre : C.gates <+: C₃.gates := h₁.prefix.trans (h₂.prefix.trans h₃.prefix)
  refine ⟨C₃, h₃.wellFormed, ?_, ?_, ?_⟩
  · have := h₁.2.2.1; have := h₂.2.2.1; have := h₃.2.2.1; omega
  · have := h₁.2.2.2; have := h₂.2.2.2; have := h₃.2.2.2; omega
  · rintro Y (hY | ⟨i, rfl⟩)
    · obtain ⟨θ, hθ⟩ := hF Y hY
      exact ⟨θ, hθ.mono hpre⟩
    · exact ⟨_, _, (admissible_two_pow _).mul hD', hall i (Finset.mem_univ i)⟩

end Cslib.SetCircuit.Hardness
