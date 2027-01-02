/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.RingTheory.NoetherNormalizationCohenSeidenbergAndLaskerNoether
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Multi-characteristic client tests and axiom guards for Noether–Cohen–Seidenberg–Lasker–Krull

Strict `module` client checks verifying:
* strictly zero `Real` and zero `Complex` dependency (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* concrete, nontrivial, binder-free witnesses across `ZMod 2`, `ZMod 6`, `ℤ`, and `ℚ` exercising
  every conjunct of all 12 public declarations:
  - `noether_normalization_mvPolynomial` on the nontrivial non-maximal prime `(X_0)` in
    `MvPolynomial (Fin 2) (ZMod 2)` (`r = 1`), the maximal ideal `(X_0, X_1)` in
    `MvPolynomial (Fin 2) ℚ` (`r = 0`), and `⊥` in `MvPolynomial (Fin 2) (ZMod 2)` (`r = 2`);
  - `lying_over_zmod6_zmod2_counterexample`;
  - `mvPolynomial_strictPrimeChain_exact` (both explicit coordinate chain and upper bound) over
    `ZMod 2` and `ℚ`;
  - `mvPolynomial_normalization_rank_unique_and_chain_through` (both normalization-rank uniqueness
    on the nontrivial quotient `MvPolynomial (Fin 2) (ZMod 2) ⧸ (X_0)` and length-`3` strict prime
    chains through the nontrivial prime `(X_0)` and the maximal ideal `(X_0, X_1)`);
  - `embedded_primary_component_nonunique`, `noether_first_uniqueness`, `noether_second_uniqueness`,
    `isolatedPrimaryComp`, and `mem_isolatedPrimaryComp_iff` over `ZMod 2` with discharged
    primality and concrete membership/non-membership witnesses;
  - `krull_intersection_mem_iInf_pow_iff` (both uniform and pointwise conjuncts) on `(2) ⊆ ℤ` and
    `(2) ⊆ ZMod 6`, plus all conjuncts of `krull_intersection_zmod6_counterexample`;
* choice-free `#print axioms` guard on `mem_isolatedPrimaryComp_iff`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.NoetherLaskerKrull.Tests

open Cslib.RingTheory.NoetherLaskerKrull

/-! ### 1. Concrete nontrivial binder-free witnesses across `ZMod 2`, `ZMod 6`, `ℤ`, and `ℚ` -/

-- 1. `noether_normalization_mvPolynomial` on nontrivial prime non-maximal `(X_0)` over `ZMod 2`
-- (`r = 1`), maximal `(X_0, X_1)` over `ℚ` (`r = 0`), and `⊥` over `ZMod 2` (`r = 2`),
-- exercising EVERY conjunct including `AlgebraicIndependent` and both biconditionals.
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {MvPolynomial.X 0}
    let M : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
    (∃ (r : ℕ) (φ : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] (MvPolynomial (Fin 2) (ZMod 2) ⧸ I)),
      r = 1 ∧ Function.Injective φ ∧
        Algebra.IsIntegral φ.range (MvPolynomial (Fin 2) (ZMod 2) ⧸ I) ∧
        Module.Finite φ.range (MvPolynomial (Fin 2) (ZMod 2) ⧸ I) ∧
        AlgebraicIndependent (ZMod 2) (fun i : Fin r => φ (MvPolynomial.X i))) ∧
      (∃ (r : ℕ) (φ : MvPolynomial (Fin r) ℚ →ₐ[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ M)),
        r = 0 ∧ Function.Injective φ ∧
          Algebra.IsIntegral φ.range (MvPolynomial (Fin 2) ℚ ⧸ M) ∧
          Module.Finite φ.range (MvPolynomial (Fin 2) ℚ ⧸ M) ∧
          AlgebraicIndependent ℚ (fun i : Fin r => φ (MvPolynomial.X i))) ∧
      (∃ (r : ℕ)
        (φ : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2]
          (MvPolynomial (Fin 2) (ZMod 2) ⧸ (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))))),
        r = 2 ∧ Function.Injective φ ∧
          AlgebraicIndependent (ZMod 2) (fun i : Fin r => φ (MvPolynomial.X i))) := by
  intro _ I M
  have hemb := embedded_primary_component_nonunique (ZMod 2)
  have hI_prime : I.IsPrime := by
    have hprim : I.IsPrimary := hemb.right.right.right.left.primary (by simp [I])
    have hrad : I.radical = I := hemb.right.right.right.right.right.left
    rw [← hrad]
    exact Ideal.isPrime_radical hprim
  have hI_not_max : ¬ I.IsMaximal := by
    have hlt := hemb.right.right.right.right.right.right.right.right
    have hM2_ne_top :
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1} ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin 2) (ZMod 2)) ∈
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1} :=
        htop ▸ Submodule.mem_top
      have hle : Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1} ≤
          RingHom.ker (MvPolynomial.aeval (![0, 0] : Fin 2 → ZMod 2)).toRingHom := by
        rw [Ideal.span_le]
        rintro p (rfl | rfl) <;> simp
      have h0 : MvPolynomial.aeval (![0, 0] : Fin 2 → ZMod 2) 1 = 0 := hle h1
      simp at h0
    intro hmax
    exact hlt.ne (hmax.eq_of_le hM2_ne_top hlt.le)
  have hI_ne_bot : I ≠ ⊥ := fun hbot => by
    have hX : (MvPolynomial.X (R := ZMod 2) (0 : Fin 2)) ∈ (⊥ : Ideal _) :=
      hbot ▸ Ideal.subset_span rfl
    exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp hX)
  obtain ⟨r₁, φ₁, hr₁_le, hφ₁_inj, hφ₁_int, hφ₁_fin, hφ₁_ind, hreq₁, hprim₁⟩ :=
    noether_normalization_mvPolynomial (K := ZMod 2) 2 I hI_prime.ne_top
  have hr₁_ne2 : r₁ ≠ 2 := fun h2 => hI_ne_bot (hreq₁.mp h2)
  have hr₁_ne0 : r₁ ≠ 0 := fun h0 => hI_not_max ((hprim₁ hI_prime).mp h0)
  have hM_max : M.IsMaximal := by
    let ev0 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval ![0, 0]
    have hsurj : Function.Surjective ev0.toRingHom := fun c => ⟨MvPolynomial.C c, by simp [ev0]⟩
    have hker : RingHom.ker ev0.toRingHom = M := by
      apply le_antisymm
      · intro f hf
        have hf0 : ev0 f = 0 := hf
        have hsub : f - MvPolynomial.C (ev0 f) ∈ M := by
          clear hf hf0
          induction f using MvPolynomial.induction_on with
          | C a => simp [ev0]
          | add p q hp hq =>
            rw [map_add, map_add, add_sub_add_comm]
            exact Ideal.add_mem _ hp hq
          | mul_X p i _ =>
            have hXi : MvPolynomial.X i ∈ M := by
              fin_cases i
              · exact Ideal.subset_span (Set.mem_insert_self _ _)
              · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
            have hevX : ev0 (MvPolynomial.X i) = 0 := by fin_cases i <;> simp [ev0]
            rw [map_mul, hevX, mul_zero, map_zero, sub_zero]
            exact Ideal.mul_mem_left _ p hXi
        simpa [hf0] using hsub
      · rw [Ideal.span_le]
        rintro p (rfl | rfl) <;> simp [ev0]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective ev0.toRingHom hsurj
  obtain ⟨r₂, φ₂, _, hφ₂_inj, hφ₂_int, hφ₂_fin, hφ₂_ind, _, hprim₂⟩ :=
    noether_normalization_mvPolynomial (K := ℚ) 2 M hM_max.ne_top
  obtain ⟨r₃, φ₃, _, hφ₃_inj, _, _, hφ₃_ind, hreq₃, _⟩ :=
    noether_normalization_mvPolynomial (K := ZMod 2) 2 ⊥ bot_ne_top
  exact ⟨⟨r₁, φ₁, by omega, hφ₁_inj, hφ₁_int, hφ₁_fin, hφ₁_ind⟩,
    ⟨r₂, φ₂, (hprim₂ hM_max.isPrime).mpr hM_max, hφ₂_inj, hφ₂_int, hφ₂_fin, hφ₂_ind⟩,
    ⟨r₃, φ₃, hreq₃.mpr rfl, hφ₃_inj, hφ₃_ind⟩⟩

-- 2. `lying_over_zmod6_zmod2_counterexample` direct witness.
example :
    ∃ P₃ : Ideal (ZMod 6), P₃.IsPrime ∧
      ¬ ∃ Q : Ideal (ZMod 2), Q.IsPrime ∧
        Q.comap (ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2)) = P₃ :=
  lying_over_zmod6_zmod2_counterexample

-- 3. `mvPolynomial_strictPrimeChain_exact` (both conjuncts over BOTH `ZMod 2` and `ℚ`).
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (IsStrictPrimeChain (MvPolynomial (Fin 3) (ZMod 2))
        (List.ofFn fun k : Fin 4 =>
          Ideal.span {MvPolynomial.X i | (i : Fin 3) (_ : i.val < k.val)}) ∧
      ∀ ps : List (Ideal (MvPolynomial (Fin 3) (ZMod 2))),
        IsStrictPrimeChain (MvPolynomial (Fin 3) (ZMod 2)) ps → ps.length ≤ 4) ∧
      (IsStrictPrimeChain (MvPolynomial (Fin 3) ℚ)
          (List.ofFn fun k : Fin 4 =>
            Ideal.span {MvPolynomial.X i | (i : Fin 3) (_ : i.val < k.val)}) ∧
        ∀ ps : List (Ideal (MvPolynomial (Fin 3) ℚ)),
          IsStrictPrimeChain (MvPolynomial (Fin 3) ℚ) ps → ps.length ≤ 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨mvPolynomial_strictPrimeChain_exact (K := ZMod 2) 3,
    mvPolynomial_strictPrimeChain_exact (K := ℚ) 3⟩

-- 4. `mvPolynomial_normalization_rank_unique_and_chain_through`: BOTH conjuncts on nontrivial
-- ideals — `.left` on `MvPolynomial (Fin 2) (ZMod 2) ⧸ (X_0)` (`r = 1`, exact max chain length 2),
-- and `.right` on the nontrivial prime `(X_0)` over `ZMod 2` and maximal `(X_0, X_1)` over `ℚ`.
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {MvPolynomial.X 0}
    let M : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
    ((∃ qs : List (Ideal (MvPolynomial (Fin 2) (ZMod 2) ⧸ I)),
        IsStrictPrimeChain (MvPolynomial (Fin 2) (ZMod 2) ⧸ I) qs ∧ qs.length = 2) ∧
      ∀ qs : List (Ideal (MvPolynomial (Fin 2) (ZMod 2) ⧸ I)),
        IsStrictPrimeChain (MvPolynomial (Fin 2) (ZMod 2) ⧸ I) qs → qs.length ≤ 2) ∧
      (∃ ps : List (Ideal (MvPolynomial (Fin 2) (ZMod 2))),
        IsStrictPrimeChain (MvPolynomial (Fin 2) (ZMod 2)) ps ∧ ps.length = 3 ∧ I ∈ ps) ∧
      (∃ ps : List (Ideal (MvPolynomial (Fin 2) ℚ)),
        IsStrictPrimeChain (MvPolynomial (Fin 2) ℚ) ps ∧ ps.length = 3 ∧ M ∈ ps) := by
  intro _ I M
  have hemb := embedded_primary_component_nonunique (ZMod 2)
  have hI_prime : I.IsPrime := by
    have hprim : I.IsPrimary := hemb.right.right.right.left.primary (by simp [I])
    have hrad : I.radical = I := hemb.right.right.right.right.right.left
    rw [← hrad]
    exact Ideal.isPrime_radical hprim
  have hI_not_max : ¬ I.IsMaximal := by
    have hlt := hemb.right.right.right.right.right.right.right.right
    have hM2_ne_top :
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1} ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin 2) (ZMod 2)) ∈
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1} :=
        htop ▸ Submodule.mem_top
      have hle : Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1} ≤
          RingHom.ker (MvPolynomial.aeval (![0, 0] : Fin 2 → ZMod 2)).toRingHom := by
        rw [Ideal.span_le]
        rintro p (rfl | rfl) <;> simp
      have h0 : MvPolynomial.aeval (![0, 0] : Fin 2 → ZMod 2) 1 = 0 := hle h1
      simp at h0
    intro hmax
    exact hlt.ne (hmax.eq_of_le hM2_ne_top hlt.le)
  have hI_ne_bot : I ≠ ⊥ := fun hbot => by
    have hX : (MvPolynomial.X (R := ZMod 2) (0 : Fin 2)) ∈ (⊥ : Ideal _) :=
      hbot ▸ Ideal.subset_span rfl
    exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp hX)
  obtain ⟨r, φ, hr_le, hφ_inj, hφ_int, _, _, hreq, hprim⟩ :=
    noether_normalization_mvPolynomial (K := ZMod 2) 2 I hI_prime.ne_top
  have hr_eq : r = 1 := by
    have hne2 : r ≠ 2 := fun h2 => hI_ne_bot (hreq.mp h2)
    have hne0 : r ≠ 0 := fun h0 => hI_not_max ((hprim hI_prime).mp h0)
    omega
  subst hr_eq
  have hM_prime : M.IsPrime := by
    have hembQ := embedded_primary_component_nonunique ℚ
    have hQ1_prim :
        (Ideal.span
          {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, MvPolynomial.X 1}).IsPrimary :=
      hembQ.right.right.right.left.primary (by simp)
    simpa only [hembQ.right.right.right.right.right.right.left] using
      Ideal.isPrime_radical hQ1_prim
  have hrank := (mvPolynomial_normalization_rank_unique_and_chain_through (K := ZMod 2) 2).left
    I 1 φ hI_prime.ne_top hφ_inj hφ_int
  have hchainI := (mvPolynomial_normalization_rank_unique_and_chain_through (K := ZMod 2) 2).right
    I hI_prime
  have hchainM := (mvPolynomial_normalization_rank_unique_and_chain_through (K := ℚ) 2).right
    M hM_prime
  exact ⟨hrank, hchainI, hchainM⟩

-- 5. `embedded_primary_component_nonunique`, `noether_first_uniqueness`,
-- `noether_second_uniqueness`, `isolatedPrimaryComp`, and `mem_isolatedPrimaryComp_iff`:
-- ALL conjuncts over `ZMod 2`, completely binder-free (primality discharged explicitly).
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let X₀ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {X₀ ^ 2, X₀ * X₁}
    let Q₀ : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {X₀}
    let Q₁ : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {X₀ ^ 2, X₁}
    let Q₂ : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {X₀ ^ 2, X₀ + X₁}
    let M : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {X₀, X₁}
    let t₁ : Finset (Ideal (MvPolynomial (Fin 2) (ZMod 2))) := {Q₀, Q₁}
    let t₂ : Finset (Ideal (MvPolynomial (Fin 2) (ZMod 2))) := {Q₀, Q₂}
    have : Q₀.IsPrime := by
      have h := embedded_primary_component_nonunique (ZMod 2)
      have hprim : Q₀.IsPrimary := h.right.right.right.left.primary (by simp [Q₀, X₀])
      have hrad : Q₀.radical = Q₀ := h.right.right.right.right.right.left
      rw [← hrad]
      exact Ideal.isPrime_radical hprim
    I = Q₀ ⊓ Q₁ ∧
      I = Q₀ ⊓ Q₂ ∧
      Q₁ ≠ Q₂ ∧
      I.IsMinimalPrimaryDecomposition t₁ ∧
      I.IsMinimalPrimaryDecomposition t₂ ∧
      Q₀.radical = Q₀ ∧
      Q₁.radical = M ∧
      Q₂.radical = M ∧
      Q₀ < M ∧
      Ideal.radical '' (t₁ : Set (Ideal (MvPolynomial (Fin 2) (ZMod 2)))) =
        {P | P.IsPrime ∧ ∃ x, (I.colon {x}).radical = P} ∧
      Ideal.radical '' (t₁ : Set (Ideal (MvPolynomial (Fin 2) (ZMod 2)))) =
        {P | P.IsPrime ∧ ∃ x, I.colon {x} = P} ∧
      Ideal.radical '' (t₁ : Set (Ideal (MvPolynomial (Fin 2) (ZMod 2)))) =
        Ideal.radical '' (t₂ : Set (Ideal (MvPolynomial (Fin 2) (ZMod 2)))) ∧
      t₁.card = t₂.card ∧
      (∃ Q ∈ t₁, Q.radical = Q₀ ∧ Q = isolatedPrimaryComp I Q₀) ∧
      Q₀ = isolatedPrimaryComp I Q₀ ∧
      X₀ ∈ isolatedPrimaryComp I Q₀ ∧
      X₁ ∉ isolatedPrimaryComp I Q₀ := by
  intro _ X₀ X₁ I Q₀ Q₁ Q₂ M t₁ t₂ _
  have h := embedded_primary_component_nonunique (ZMod 2)
  rcases h with ⟨hI1, hI2, hne, hdec1, hdec2, hrad0, hrad1, hrad2, hlt⟩
  have hfirst := noether_first_uniqueness hdec1
  have hfirst_noeth := hfirst.right.left inferInstance
  have hfirst_cmp := hfirst.right.right t₂ hdec2
  have hIQ0 : I ≤ Q₀ := by
    dsimp only [I, Q₀, X₀, X₁]
    rw [hI1]
    exact inf_le_left
  have hmin : ∀ P' : Ideal (MvPolynomial (Fin 2) (ZMod 2)),
      P'.IsPrime → I ≤ P' → P' ≤ Q₀ → P' = Q₀ := fun P' hP' hIP' hle => by
    refine le_antisymm hle ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hP'.mem_of_pow_mem 2 (hIP' (Ideal.subset_span (Set.mem_insert_self _ _)))
  have hsecond := noether_second_uniqueness hIQ0 hmin hdec1
  have hX1_not_Q0 : X₁ ∉ Q₀ := fun hX1 => by
    have hle : Q₀ ≤ RingHom.ker (MvPolynomial.aeval (![0, Polynomial.X] :
        Fin 2 → Polynomial (ZMod 2))).toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [X₀]
    have h0 : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial (ZMod 2)) X₁ = 0 :=
      hle hX1
    simp only [X₁, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    exact Polynomial.X_ne_zero h0
  have hX0_mem : X₀ ∈ isolatedPrimaryComp I Q₀ := by
    rw [mem_isolatedPrimaryComp_iff]
    refine ⟨X₁, hX1_not_Q0, ?_⟩
    rw [mul_comm]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hX1_not_mem : X₁ ∉ isolatedPrimaryComp I Q₀ := by
    rw [← hsecond.right Q₀ (by simp [Q₀, X₀]) hrad0]
    exact hX1_not_Q0
  exact ⟨hI1, hI2, hne, hdec1, hdec2, hrad0, hrad1, hrad2, hlt,
    hfirst.left, hfirst_noeth, hfirst_cmp.left, hfirst_cmp.right,
    hsecond.left, hsecond.right Q₀ (by simp [Q₀, X₀]) hrad0, hX0_mem, hX1_not_mem⟩

-- 6. `krull_intersection_mem_iInf_pow_iff` (both uniform and pointwise conjuncts) on `(2) ⊆ ℤ`
-- and `(2) ⊆ ZMod 6`, plus ALL 6 conjuncts of `krull_intersection_zmod6_counterexample`.
example :
    let Iℤ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let I₆ : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
    (∃ a ∈ Iℤ, ∀ x : ℤ, x ∈ (⨅ m : ℕ, Iℤ ^ m) ↔ (1 - a) * x = 0) ∧
      ((1 : ℤ) ∉ (⨅ m : ℕ, Iℤ ^ m)) ∧
      (∃ a ∈ I₆, ∀ x : ZMod 6, x ∈ (⨅ m : ℕ, I₆ ^ m) ↔ (1 - a) * x = 0) ∧
      ((2 : ZMod 6) ∈ (⨅ m : ℕ, I₆ ^ m)) ∧
      I₆ ≠ ⊤ ∧
      I₆ ≠ ⊥ ∧
      (∀ m : ℕ, 1 ≤ m → I₆ ^ m = I₆) ∧
      (⨅ m : ℕ, I₆ ^ m) = I₆ ∧
      (4 : ZMod 6) ∈ I₆ ∧
      ∀ x : ZMod 6, x ∈ I₆ ↔ (1 - (4 : ZMod 6)) * x = 0 := by
  intro Iℤ I₆
  have hkℤ := krull_intersection_mem_iInf_pow_iff Iℤ
  have h1_not : (1 : ℤ) ∉ (⨅ m : ℕ, Iℤ ^ m) := by
    rw [hkℤ.right 1]
    rintro ⟨a, haI, ha1⟩
    rw [Ideal.mem_span_singleton] at haI
    obtain ⟨k, rfl⟩ := haI
    omega
  have hk₆ := krull_intersection_mem_iInf_pow_iff I₆
  have hz6 := krull_intersection_zmod6_counterexample
  rcases hz6 with ⟨hne_top, hne_bot, hpow, hinf, h4, hiff⟩
  have h2_mem : (2 : ZMod 6) ∈ (⨅ m : ℕ, I₆ ^ m) :=
    (hk₆.right 2).mpr ⟨4, h4, by decide⟩
  exact ⟨hkℤ.left, h1_not, hk₆.left, h2_mem, hne_top, hne_bot, hpow, hinf, h4, hiff⟩

/-! ### Constructive (choice-free) `#print axioms` guards -/

/--
info: 'Cslib.RingTheory.NoetherLaskerKrull.mem_isolatedPrimaryComp_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_isolatedPrimaryComp_iff

end Cslib.RingTheory.NoetherLaskerKrull.Tests
