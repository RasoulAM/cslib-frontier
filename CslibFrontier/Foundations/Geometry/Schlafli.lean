/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schläfli's theorem on realizable sign patterns

Counts the strictly realizable sign patterns `s : Fin n → Bool` (read as `±1` via
`Cslib.BitString.signVal`) of `n ≥ 1` linear functionals in general position on a
finite-dimensional real vector space `V` of dimension `d = Module.finrank ℝ V`:

$$
|\{s \in \{\pm 1\}^n : \exists w \in V,\; \forall i,\; s_i \ell_i(w) > 0\}|
  = 2 \sum_{k = 0}^{d - 1} \binom{n - 1}{k}.
$$

This is the combinatorial core of Wendel's theorem on random hemispheres on `S^{d - 1}` and
Cover's function-counting theorem.

## Main definitions

* `Cslib.ForMathlib.InGeneralPosition`: every subfamily of size at most `d` is linearly
  independent.
* `Cslib.ForMathlib.realizedSignPatterns`: the `Finset` of sign patterns strictly realized by a
  family of linear functionals `ℓ : Fin n → (V →ₗ[ℝ] ℝ)`.

## Main results

* `Cslib.ForMathlib.mem_realizedSignPatterns`: membership characterization for
  `realizedSignPatterns`.
* `Cslib.ForMathlib.inGeneralPosition_ne_zero`, `Cslib.ForMathlib.inGeneralPosition_castSucc`,
  `Cslib.ForMathlib.inGeneralPosition_restrict_ker`: deletion and hyperplane-kernel restriction
  laws for `InGeneralPosition`.
* `Cslib.ForMathlib.realizedSignPatterns_snoc_step`: deletion–restriction cardinality recurrence
  for `realizedSignPatterns`.
* `Cslib.ForMathlib.schlafli_card_signPatterns`: Schläfli's exact count
  `(realizedSignPatterns ℓ).card = 2 * ∑ k ∈ Finset.range (Module.finrank ℝ V), (n - 1).choose k`.

## References

* L. Schläfli, *Theorie der vielfachen Kontinuität* (1901).
* J. G. Wendel, *A problem in geometric probability*, Math. Scand. 11 (1962), 109–111.
-/

public noncomputable section

namespace Cslib.ForMathlib

open Cslib.BitString
open scoped BigOperators

section GeneralPosition

/-- A family of `n` vectors `v : Fin n → W` in a real vector space is in `d`-general position if
every subset `S : Finset (Fin n)` of cardinality at most `d` yields a linearly independent
subfamily. -/
@[expose] def InGeneralPosition {W : Type*} [AddCommGroup W] [Module ℝ W]
    (d : ℕ) {n : ℕ} (v : Fin n → W) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ d → LinearIndependent ℝ (fun i : S => v i.val)

/-- The finite set of sign patterns `s : Fin n → Bool` (read as `±1` via `Cslib.BitString.signVal`)
strictly realized by a family of linear functionals `ℓ : Fin n → (V →ₗ[ℝ] ℝ)`, i.e.
`∃ w : V, ∀ i, 0 < signVal (s i) * ℓ i w`. -/
def realizedSignPatterns {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (ℓ : Fin n → (V →ₗ[ℝ] ℝ)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool)
    (fun s => ∃ w : V, ∀ i : Fin n, 0 < signVal (s i) * ℓ i w)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `realizedSignPatterns`. -/
theorem mem_realizedSignPatterns {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {ℓ : Fin n → (V →ₗ[ℝ] ℝ)} {s : Fin n → Bool} :
    s ∈ realizedSignPatterns ℓ ↔ ∃ w : V, ∀ i : Fin n, 0 < signVal (s i) * ℓ i w := by
  simp [realizedSignPatterns]

private theorem exists_pos_perturb {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin n, 0 < a i + ε * b i ∧ 0 < a i - ε * b i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun i => i.elim0⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let r : Fin n → ℝ := fun i => a i / (2 * (|b i| + 1))
  let ε : ℝ := Finset.univ.inf' hne r
  have hε : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun i _ =>
    div_pos (ha i) (by linarith [abs_nonneg (b i)])
  refine ⟨ε, hε, fun i => ?_⟩
  have hle : ε ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
  have hden : 0 < 2 * (|b i| + 1) := by linarith [abs_nonneg (b i)]
  have hmul : ε * (|b i| + 1) ≤ a i / 2 := by
    have hdiv := (le_div_iff₀ hden).mp hle
    linarith
  have habs : |ε * b i| ≤ a i / 2 := by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_nonneg (b i)]
  have h1 := abs_le.mp habs
  exact ⟨by linarith [ha i], by linarith [ha i]⟩

/-- In general position with `d ≥ 1`, every vector in the family is nonzero. -/
theorem inGeneralPosition_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    {d n : ℕ} (hd : 1 ≤ d) {v : Fin n → W} (hv : InGeneralPosition d v) (i : Fin n) :
    v i ≠ 0 := by
  have hli := hv {i} (by simpa using hd)
  intro h0
  exact hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩ h0

/-- Dropping the last element preserves `d`-general position. -/
theorem inGeneralPosition_castSucc {W : Type*} [AddCommGroup W] [Module ℝ W]
    {d n : ℕ} {v : Fin (n + 1) → W} (hv : InGeneralPosition d v) :
    InGeneralPosition d (fun i : Fin n => v i.castSucc) := by
  intro S hS
  let T : Finset (Fin (n + 1)) := S.image Fin.castSucc
  have hTcard : T.card ≤ d := by
    rwa [Finset.card_image_of_injective S (Fin.castSucc_injective n)]
  have hli := hv T hTcard
  let e : S → T := fun i => ⟨i.val.castSucc, Finset.mem_image_of_mem _ i.property⟩
  have he : Function.Injective e := fun i j hij =>
    Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val hij))
  exact hli.comp e he

private theorem exists_eval_eq_one_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ∃ v₀ : V, f v₀ = 1 := by
  have hex : ∃ v : V, f v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  exact ⟨(f v)⁻¹ • v, by simp [map_smul, inv_mul_cancel₀ hv]⟩

/-- Restricting the first `n` linear functionals of a `d`-general-position family (`d ≥ 1`) to
the hyperplane `ker (ℓ (Fin.last n))` yields a `(d - 1)`-general-position family. -/
theorem inGeneralPosition_restrict_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d n : ℕ} (hd : 1 ≤ d) {ℓ : Fin (n + 1) → (V →ₗ[ℝ] ℝ)}
    (hℓ : InGeneralPosition d ℓ) :
    InGeneralPosition (d - 1)
      (fun i : Fin n => (ℓ i.castSucc).comp (LinearMap.ker (ℓ (Fin.last n))).subtype) := by
  obtain ⟨v₀, hv₀⟩ := exists_eval_eq_one_of_ne_zero (inGeneralPosition_ne_zero hd hℓ (Fin.last n))
  intro S hS
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let α : ℝ := ∑ j : S, c j * ℓ j.val.castSucc v₀
  have hvan (v : V) :
      (∑ j : S, c j * ℓ j.val.castSucc v) + (-α) * ℓ (Fin.last n) v = 0 := by
    let u : V := v - (ℓ (Fin.last n) v) • v₀
    have hu : u ∈ LinearMap.ker (ℓ (Fin.last n)) := by simp [u, map_sub, map_smul, hv₀]
    have hcu := congrArg (fun f : LinearMap.ker (ℓ (Fin.last n)) →ₗ[ℝ] ℝ => f ⟨u, hu⟩) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, smul_eq_mul, LinearMap.zero_apply, u, map_sub, map_smul,
      mul_sub, Finset.sum_sub_distrib] at hcu
    have hα : ∑ j : S, c j * (ℓ (Fin.last n) v * ℓ j.val.castSucc v₀) =
        α * ℓ (Fin.last n) v := by
      dsimp only [α]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  let T : Finset (Fin (n + 1)) := insert (Fin.last n) (S.image Fin.castSucc)
  have hnotmem : Fin.last n ∉ S.image Fin.castSucc := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j _ h
    exact (Fin.castSucc_lt_last j).ne h
  have hTcard : T.card ≤ d := by
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective S (Fin.castSucc_injective n)]
    omega
  have hli := Fintype.linearIndependent_iff.mp (hℓ T hTcard)
  let g : T → ℝ := fun t =>
    if ht : t.val = Fin.last n then -α
    else if hj : t.val.castPred ht ∈ S then c ⟨t.val.castPred ht, hj⟩ else 0
  have hg_cast (j : S) :
      g ⟨j.val.castSucc,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.property)⟩ = c j := by
    have hne : j.val.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j.val).ne
    simp [g, hne, j.property]
  have hsumT : ∑ t : T, g t • ℓ t.val = 0 := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    let f : Fin (n + 1) → ℝ := fun k => if hk : k ∈ T then g ⟨k, hk⟩ * ℓ k v else 0
    have h1 : ∑ t : T, g t * ℓ t.val v = ∑ k ∈ T, f k := by
      rw [← Finset.sum_coe_sort T f]
      exact Finset.sum_congr rfl fun t _ => by simp [f, t.property]
    rw [h1, show T = insert (Fin.last n) (S.image Fin.castSucc) from rfl,
      Finset.sum_insert hnotmem,
      Finset.sum_image (fun a _ b _ hab => Fin.castSucc_injective _ hab)]
    have hfl : f (Fin.last n) = (-α) * ℓ (Fin.last n) v := by simp [f, T, g]
    have hfs : ∑ j ∈ S, f j.castSucc = ∑ j : S, c j * ℓ j.val.castSucc v := by
      rw [← Finset.sum_coe_sort S (fun j => f j.castSucc)]
      exact Finset.sum_congr rfl fun j _ => by
        have hm : j.val.castSucc ∈ T :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.property)
        simp only [f, dite_eq_left hm, hg_cast j]
    rw [hfl, hfs, add_comm]
    exact hvan v
  have hgi := hli g hsumT ⟨i.val.castSucc,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.property)⟩
  rwa [hg_cast i] at hgi

private theorem schlafli_sum_rec (m d : ℕ) (hd : 1 ≤ d) :
    (∑ k ∈ Finset.range d, Nat.choose m k) + (∑ k ∈ Finset.range (d - 1), Nat.choose m k) =
      ∑ k ∈ Finset.range d, Nat.choose (m + 1) k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (fun k => Nat.choose m k) r,
    Finset.sum_range_succ' (fun k => Nat.choose (m + 1) k) r,
    Nat.choose_zero_right, Nat.choose_zero_right]
  have h : (∑ k ∈ Finset.range r, Nat.choose m (k + 1)) +
      (∑ k ∈ Finset.range r, Nat.choose m k) =
      ∑ k ∈ Finset.range r, Nat.choose (m + 1) (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm, Nat.choose_succ_succ]
  omega

private theorem card_snoc_filter {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    (Finset.univ.filter fun s' : Fin n → Bool => Fin.snoc s' b ∈ S).card =
      (S.filter fun s => s (Fin.last n) = b).card := by
  refine Finset.card_bij (fun s' _ => Fin.snoc s' b)
    (fun s' hs' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
      simp [hs'])
    (fun s₁ _ s₂ _ h => by
      funext i
      simpa using congrFun h i.castSucc)
    (fun s hs => by
      simp only [Finset.mem_filter] at hs
      refine ⟨Fin.init s, ?_, by rw [← hs.2, Fin.snoc_init_self]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hs.2, Fin.snoc_init_self]
      exact hs.1)

/-- Deletion–restriction recurrence for strictly realizable sign patterns: if the last
functional `ℓ (Fin.last n)` is nonzero (witnessed by `ℓ (Fin.last n) v₀ = 1`), then the number
of sign patterns realized by `ℓ` equals the number realized by the first `n` functionals plus
the number realized by their restrictions to the hyperplane `ker (ℓ (Fin.last n))`. -/
theorem realizedSignPatterns_snoc_step {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (ℓ : Fin (n + 1) → (V →ₗ[ℝ] ℝ)) {v₀ : V} (hv₀ : ℓ (Fin.last n) v₀ = 1) :
    let ℓ' : Fin n → (V →ₗ[ℝ] ℝ) := fun i => ℓ i.castSucc
    let H : Submodule ℝ V := LinearMap.ker (ℓ (Fin.last n))
    let ℓH : Fin n → (H →ₗ[ℝ] ℝ) := fun i => (ℓ' i).comp H.subtype
    (realizedSignPatterns ℓ).card =
      (realizedSignPatterns ℓ').card + (realizedSignPatterns ℓH).card := by
  intro ℓ' H ℓH
  let A : Finset (Fin n → Bool) :=
    Finset.univ.filter fun s' => Fin.snoc s' false ∈ realizedSignPatterns ℓ
  let B : Finset (Fin n → Bool) :=
    Finset.univ.filter fun s' => Fin.snoc s' true ∈ realizedSignPatterns ℓ
  have hsplit : (realizedSignPatterns ℓ).card = A.card + B.card := by
    let Af := (realizedSignPatterns ℓ).filter fun s => s (Fin.last n) = false
    let Bt := (realizedSignPatterns ℓ).filter fun s => s (Fin.last n) = true
    have hdisj : Disjoint Af Bt := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h2
      simp [h1] at h2
    have hun : Af ∪ Bt = realizedSignPatterns ℓ := by
      ext s
      simp only [Af, Bt, Finset.mem_union, Finset.mem_filter]
      cases s (Fin.last n) <;> simp
    rw [← hun, Finset.card_union_of_disjoint hdisj, card_snoc_filter, card_snoc_filter]
  have hAB_union : A ∪ B = realizedSignPatterns ℓ' := by
    ext s'
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_realizedSignPatterns]
    constructor
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩) <;> exact ⟨w, fun i => by simpa [ℓ'] using hw i.castSucc⟩
    · rintro ⟨w, hw⟩
      rcases lt_trichotomy (ℓ (Fin.last n) w) 0 with hlt | heq | hgt
      · right
        refine ⟨w, Fin.lastCases ?_ (fun i => by simpa [ℓ'] using hw i)⟩
        simp only [Fin.snoc_last, signVal_true]
        linarith
      · obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb
          (fun i => signVal (s' i) * ℓ' i w) (fun i => signVal (s' i) * ℓ' i v₀) hw
        left
        refine ⟨w + ε • v₀, Fin.lastCases ?_ (fun i => ?_)⟩
        · simp only [Fin.snoc_last, signVal_false, one_mul, map_add, map_smul, smul_eq_mul, heq,
            hv₀]
          linarith
        · simp only [Fin.snoc_castSucc, map_add, map_smul, smul_eq_mul]
          have h1 := (hpert i).1
          dsimp only [ℓ'] at h1
          linarith
      · left
        refine ⟨w, Fin.lastCases ?_ (fun i => by simpa [ℓ'] using hw i)⟩
        simpa only [Fin.snoc_last, signVal_false, one_mul] using hgt
  have hAB_inter : A ∩ B = realizedSignPatterns ℓH := by
    ext s'
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_realizedSignPatterns]
    constructor
    · rintro ⟨⟨wp, hwp⟩, ⟨wm, hwm⟩⟩
      have ha : 0 < ℓ (Fin.last n) wp := by simpa using hwp (Fin.last n)
      have hb : 0 < -ℓ (Fin.last n) wm := by
        have h := hwm (Fin.last n)
        simp only [Fin.snoc_last, signVal_true] at h
        linarith
      let w : V := (-ℓ (Fin.last n) wm) • wp + (ℓ (Fin.last n) wp) • wm
      have hwH : w ∈ H := by
        simp only [H, LinearMap.mem_ker, w, map_add, map_smul, smul_eq_mul]
        ring
      refine ⟨⟨w, hwH⟩, fun i => ?_⟩
      have hp : 0 < signVal (s' i) * ℓ' i wp := by simpa [ℓ'] using hwp i.castSucc
      have hm : 0 < signVal (s' i) * ℓ' i wm := by simpa [ℓ'] using hwm i.castSucc
      simp only [ℓH, LinearMap.comp_apply, Submodule.coe_subtype, w, map_add, map_smul, smul_eq_mul]
      nlinarith
    · rintro ⟨⟨w, hwH⟩, hw⟩
      have hw0 : ℓ (Fin.last n) w = 0 := hwH
      have hw' : ∀ i, 0 < signVal (s' i) * ℓ' i w := fun i => by simpa [ℓH] using hw i
      obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb
        (fun i => signVal (s' i) * ℓ' i w) (fun i => signVal (s' i) * ℓ' i v₀) hw'
      refine ⟨⟨w + ε • v₀, Fin.lastCases ?_ fun i => ?_⟩,
        ⟨w - ε • v₀, Fin.lastCases ?_ fun i => ?_⟩⟩
      · simp only [Fin.snoc_last, signVal_false, one_mul, map_add, map_smul, smul_eq_mul, hw0, hv₀]
        linarith
      · simp only [Fin.snoc_castSucc, map_add, map_smul, smul_eq_mul]
        have h1 := (hpert i).1
        dsimp only [ℓ'] at h1
        linarith
      · simp only [Fin.snoc_last, signVal_true, map_sub, map_smul, smul_eq_mul, hw0, hv₀]
        linarith
      · simp only [Fin.snoc_castSucc, map_sub, map_smul, smul_eq_mul]
        have h2 := (hpert i).2
        dsimp only [ℓ'] at h2
        linarith
  rw [hsplit, ← Finset.card_union_add_card_inter, hAB_union, hAB_inter]

/-- **Schläfli's theorem:** for `n ≥ 1` and any family `ℓ : Fin n → (V →ₗ[ℝ] ℝ)` of linear
functionals in general position on a finite-dimensional real vector space `V` of dimension `d`,
the number of strictly realizable sign patterns equals
`2 * ∑ k ∈ Finset.range d, Nat.choose (n - 1) k`. -/
theorem schlafli_card_signPatterns :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
        (ℓ : Fin n → (V →ₗ[ℝ] ℝ)),
        InGeneralPosition (Module.finrank ℝ V) ℓ →
        (realizedSignPatterns ℓ).card =
          2 * ∑ k ∈ Finset.range (Module.finrank ℝ V), Nat.choose (n - 1) k := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ m ih =>
    intro _ V _ _ _ ℓ hℓ
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hd0 | hd
    · rw [hd0, Finset.range_zero, Finset.sum_empty, mul_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨w, hw⟩ := mem_realizedSignPatterns.mp hs
      have : Subsingleton V := Module.finrank_zero_iff.mp hd0
      have h0 := hw 0
      rw [Subsingleton.elim w 0, map_zero, mul_zero] at h0
      exact lt_irrefl 0 h0
    cases m with
    | zero =>
      obtain ⟨v₀, hv₀⟩ := exists_eval_eq_one_of_ne_zero (inGeneralPosition_ne_zero hd hℓ 0)
      have hall : realizedSignPatterns ℓ = Finset.univ := by
        ext s
        simp only [Finset.mem_univ, iff_true, mem_realizedSignPatterns]
        refine ⟨(signVal (s 0)) • v₀, fun i => ?_⟩
        fin_cases i
        simp [map_smul, hv₀, signVal_mul_self]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_one]
      have hsum : ∑ k ∈ Finset.range (Module.finrank ℝ V), Nat.choose 0 k = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk
          exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)
        · intro h
          exact absurd (Finset.mem_range.mpr hd) h
      simp [hsum]
    | succ n =>
      obtain ⟨v₀, hv₀⟩ :=
        exists_eval_eq_one_of_ne_zero (inGeneralPosition_ne_zero hd hℓ (Fin.last (n + 1)))
      let H : Submodule ℝ V := LinearMap.ker (ℓ (Fin.last (n + 1)))
      have hrange : LinearMap.range (ℓ (Fin.last (n + 1))) = ⊤ :=
        eq_top_iff.mpr fun r _ => ⟨r • v₀, by simp [map_smul, hv₀]⟩
      have hfinH : Module.finrank ℝ H = Module.finrank ℝ V - 1 := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (ℓ (Fin.last (n + 1)))
        rw [hrange, finrank_top, Module.finrank_self] at hrk
        change Module.finrank ℝ (LinearMap.ker (ℓ (Fin.last (n + 1)))) = Module.finrank ℝ V - 1
        omega
      have hstep := realizedSignPatterns_snoc_step ℓ hv₀
      have hih1 := ih (by omega) (fun i => ℓ i.castSucc) (inGeneralPosition_castSucc hℓ)
      have hih2 := ih (by omega) (fun i => (ℓ i.castSucc).comp H.subtype)
        (by
          rw [hfinH]
          exact inGeneralPosition_restrict_ker hd hℓ)
      rw [hstep, hih1, hih2, hfinH, show n + 1 - 1 = n from rfl,
        show n + 2 - 1 = n + 1 from rfl, ← mul_add, schlafli_sum_rec n _ hd]

end GeneralPosition

/-! ### Concrete witness (`d = 2`, `n = 3`) -/

/-- Witness: 3 lines through the origin in `ℝ²` (`(1, 0)`, `(0, 1)`, `(1, 1)`) are in 2-general
position and realize `2 * (C(2, 0) + C(2, 1)) = 6 < 2^3` sign patterns. -/
private example :
    let e0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let e1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let ℓ : Fin 3 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) := ![e0, e1, e0 + e1]
    InGeneralPosition (Module.finrank ℝ (Fin 2 → ℝ)) ℓ ∧
      (realizedSignPatterns ℓ).card = 6 := by
  intro e0 e1 ℓ
  have hgp : InGeneralPosition (Module.finrank ℝ (Fin 2 → ℝ)) ℓ := by
    intro S hS
    rw [Module.finrank_fin_fun] at hS
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let c' : Fin 3 → ℝ := fun k => if hk : k ∈ S then c ⟨k, hk⟩ else 0
    have hsum (v : Fin 2 → ℝ) : ∑ k : Fin 3, c' k * ℓ k v = 0 := by
      have hv := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => f v) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at hv
      rw [← Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [c', hk]]
      rw [← Finset.sum_coe_sort S (fun k => c' k * ℓ k v), ← hv]
      exact Finset.sum_congr rfl fun j _ => by simp [c', j.property]
    have h0 : c' 0 + c' 2 = 0 := by
      simpa [Fin.sum_univ_three, ℓ, e0, e1] using hsum ![1, 0]
    have h1 : c' 1 + c' 2 = 0 := by
      simpa [Fin.sum_univ_three, ℓ, e0, e1] using hsum ![0, 1]
    have hnotall : ¬ ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
      rintro ⟨h0S, h1S, h2S⟩
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ S := fun x _ => by
        fin_cases x <;> assumption
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    have hall0 : c' 0 = 0 ∧ c' 1 = 0 ∧ c' 2 = 0 := by
      by_cases h0S : (0 : Fin 3) ∈ S
      · by_cases h1S : (1 : Fin 3) ∈ S
        · have h2S : (2 : Fin 3) ∉ S := fun h => hnotall ⟨h0S, h1S, h⟩
          have hc2 : c' 2 = 0 := by simp [c', h2S]
          exact ⟨by linarith, by linarith, hc2⟩
        · have hc1 : c' 1 = 0 := by simp [c', h1S]
          exact ⟨by linarith, hc1, by linarith⟩
      · have hc0 : c' 0 = 0 := by simp [c', h0S]
        exact ⟨hc0, by linarith, by linarith⟩
    have hci : c i = c' i.val := by simp [c', i.property]
    rw [hci]
    rcases i with ⟨iv, _⟩
    fin_cases iv <;> simp [hall0]
  refine ⟨hgp, ?_⟩
  rw [schlafli_card_signPatterns 3 (by norm_num) ℓ hgp, Module.finrank_fin_fun]
  decide

end Cslib.ForMathlib
