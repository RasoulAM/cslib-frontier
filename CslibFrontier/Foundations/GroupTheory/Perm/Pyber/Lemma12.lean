/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.OrderOfElement

import CslibFrontier.Foundations.GroupTheory.Perm.Pyber.OddOrder
import CslibFrontier.Foundations.GroupTheory.Perm.Pyber.Theorem7
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pyber's Lemma 12: CFSG-Free Alternating-Quotient Injectivity

This module is an **unregistered intermediate prerequisite step** toward Babai's quasipolynomial
graph isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]); it formalizes a pure finite permutation-group alternating-quotient
injectivity bound without making any standalone graph-isomorphism algorithmic or complexity claim
(and without adding a registered result entry under `CslibFrontierResults/`).

It proves an explicit-constant variant of Pyber's Lemma 12 without the Classification of Finite
Simple Groups (CFSG) or the Feit-Thompson odd-order theorem, discharging the frozen
`Cslib.GroupTheory.Perm.AltQuotient.AltQuotientIso` interface at the uniform polylogarithmic
threshold

`Kpy n = 192 * (Nat.log 2 n + 1) ^ 5`.

The proof proceeds in three elementary steps (keeping the public import closure free of
`PrimeCounting` and `Real`):

1. **Chebyshev odd-prime supply**: reusing `Nat.le_card_primesLE_mul_log` from
   `CslibFrontier.Foundations.NumberTheory.PrimeCounting` behind a private import produces
   `R ≤ 2 * L ^ 2` distinct odd primes at most `64 * L ^ 3`.
2. **High-order even permutations** (`exists_mem_alternatingGroup`): any finite set `s` of odd
   integers with `∑ p ∈ s, p ≤ Fintype.card Λ` is realized by an element `σ ∈ alternatingGroup Λ`
   whose order is divisible by every `p ∈ s`.
3. **Explicit-constant Pyber's Lemma 12 and interface discharge**
   (`injective_of_alternatingGroup_le_range`, `injective_of_surjective_alt`,
   `altQuotientIso_pyber`): if a homomorphism `φ : G →* Equiv.Perm Λ` from a finite faithful
   quasi-preprimitive group `G` on `Ω` satisfies `alternatingGroup Λ ≤ φ.range` and
   `Kpy (Nat.card Ω) ≤ Fintype.card Λ`, then a nontrivial kernel `φ.ker` would act transitively on
   `Ω`, making `H = (zpowers σ).comap φ` transitive with `2 * l ^ 2 + l + 2` abelian composition
   factor primes, contradicting Pyber's Theorem 7 (`ncard_compA_le_of_transitive`).

## Relation to Pyber (`arXiv:1605.08266v2`, Lemma 12)

Pyber (2017, `arXiv:1605.08266v2`, Lemma 12) states the asymptotic threshold `k > (log₂ n)^5` for
sufficiently large `k`. Here `injective_of_alternatingGroup_le_range`,
`injective_of_surjective_alt`, and `altQuotientIso_pyber` prove an explicit-constant variant with
threshold `Kpy n = 192 * (Nat.log 2 n + 1) ^ 5`: this is asymptotically looser by a factor of `192`
and misses the intermediate range `(log₂ n)^5 < k < 192 * (⌊log₂ n⌋ + 1)^5`, while replacing
Pyber's unspecified largeness condition with a uniform constant (sufficient for discharging
`AltQuotientIso` downstream) and generalizing from primitive actions with alternating quotients to
faithful `IsQuasiPreprimitive` actions with giant images (`alternatingGroup Λ ≤ φ.range`).

## Main definitions

* `Cslib.GroupTheory.Perm.Pyber.Kpy`: explicit polylogarithmic threshold
  `Kpy n = 192 * (Nat.log 2 n + 1) ^ 5`.

## Main results

* `Cslib.GroupTheory.Perm.Pyber.monotone_Kpy`, `le_Kpy`: monotonicity and lower-bound API for `Kpy`.
* `Cslib.GroupTheory.Perm.Pyber.exists_mem_alternatingGroup`: existence of an even permutation on
  `Λ` whose order is divisible by every odd integer in a set `s` with
  `∑ p ∈ s, p ≤ Fintype.card Λ`.
* `Cslib.GroupTheory.Perm.Pyber.injective_of_alternatingGroup_le_range`,
  `injective_of_surjective_alt`: explicit-constant variant of Pyber's Lemma 12
  (`Kpy (Nat.card Ω) = 192 * (Nat.log 2 (Nat.card Ω) + 1) ^ 5 ≤ Fintype.card Λ`) for faithful
  quasi-preprimitive finite group actions mapping onto a giant subgroup of `Equiv.Perm Λ` or onto
  `alternatingGroup Λ`.
* `Cslib.GroupTheory.Perm.Pyber.altQuotientIso_pyber`: unconditional CFSG-free proof of
  `Cslib.GroupTheory.Perm.AltQuotient.AltQuotientIso Kpy`.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  specifically
  [lean/GraphIso/Pyber/Primes.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Primes.lean)
  and
  [lean/GraphIso/Pyber/Lemma12.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Lemma12.lean).
  Modified per Apache-2.0 Section 4(b): reused `Nat.le_card_primesLE_mul_log` from
  `CslibFrontier.Foundations.NumberTheory.PrimeCounting` behind a private import, generalized
  `exists_mem_alternatingGroup` from odd primes to arbitrary odd integers, weakened Lemma 12 to
  quasi-preprimitive actions (`IsQuasiPreprimitive`) and generalized it to arbitrary universes and
  homomorphisms `φ : G →* Equiv.Perm Λ` with `alternatingGroup Λ ≤ φ.range` using Mathlib's
  `FaithfulSMul` while dropping `[Finite Ω]`, discharged
  `Cslib.GroupTheory.Perm.AltQuotient.AltQuotientIso Kpy`, and added scoped `simp`/`grind` APIs
  and inline non-vacuity and boundary witnesses.
* László Pyber (2017), *A CFSG-free analysis of Babai's quasipolynomial GI-algorithm*,
  `arXiv:1605.08266v2`, Lemma 12 (proved here in the explicit-constant form
  `Kpy n = 192 * (Nat.log 2 n + 1) ^ 5` rather than the asymptotic `k > (log₂ n)^5` for
  sufficiently large `k`).
* [Babai2017GraphIsomorphism]; [DixonMortimer1996].
-/

public section

namespace Cslib.GroupTheory.Perm.Pyber

open Equiv Finset MulAction Subgroup

universe u v w

/-! ### 1. Pyber's threshold function `Kpy` -/

section Threshold

/-- **Explicit alternating-quotient threshold:** `Kpy n = 192 * (Nat.log 2 n + 1) ^ 5`. -/
@[expose] def Kpy (n : ℕ) : ℕ :=
  192 * (Nat.log 2 n + 1) ^ 5

/-- Value of `Kpy` at `0`. -/
@[simp, scoped grind =]
theorem Kpy_zero : Kpy 0 = 192 := by
  simp only [Kpy, Nat.log_zero_right, zero_add, one_pow, mul_one]

/-- Value of `Kpy` at `1`. -/
@[simp, scoped grind =]
theorem Kpy_one : Kpy 1 = 192 := by
  simp only [Kpy, Nat.log_one_right, zero_add, one_pow, mul_one]

/-- `Kpy` is monotone. -/
theorem monotone_Kpy : Monotone Kpy := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) 5)

/-- Every value of `Kpy` is at least `192`. -/
theorem le_Kpy (n : ℕ) : 192 ≤ Kpy n :=
  Kpy_zero ▸ monotone_Kpy (Nat.zero_le n)

scoped grind_pattern le_Kpy => Kpy n

end Threshold

/-! ### 2. Odd-prime supply and high-order even permutations -/

section Primes

private theorem exists_odd_primes {L R : ℕ} (hR : R ≤ 2 * L ^ 2) :
    ∃ s : Finset ℕ, #s = R ∧ ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ p ≤ 64 * L ^ 3 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨∅, Finset.card_empty.trans (by omega), by simp⟩
  have hlog : Nat.log 2 (2 * L ^ 2 + 2) < 2 * L + 2 := Nat.log_lt_of_lt_pow (by omega) <|
    calc 2 * L ^ 2 + 2 ≤ 4 * L ^ 2 := by nlinarith
      _ < 2 ^ 2 * (2 ^ L) ^ 2 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)) (by decide)
      _ = 2 ^ (2 * L + 2) := by rw [← pow_mul, ← pow_add, Nat.add_comm, mul_comm]
  have hbound : (2 * L ^ 2 + 2) * (2 * Nat.log 2 (2 * L ^ 2 + 2) + 4) ≤ 64 * L ^ 3 :=
    (Nat.mul_le_mul (by nlinarith : 2 * L ^ 2 + 2 ≤ 4 * L ^ 2)
      (by omega : 2 * Nat.log 2 (2 * L ^ 2 + 2) + 4 ≤ 10 * L)).trans (by nlinarith)
  have hcard := (Nat.le_card_primesLE_mul_log (2 * L ^ 2 + 1)).trans
    (Finset.card_le_card (Nat.primesLE_mono hbound))
  have he := Finset.card_sub_one_le_card_erase (s := Nat.primesLE (64 * L ^ 3)) (a := 2)
  obtain ⟨s, hs, hcard'⟩ := Finset.exists_subset_card_eq
    (by omega : R ≤ #((Nat.primesLE (64 * L ^ 3)).erase 2))
  exact ⟨s, hcard', fun p hp =>
    let ⟨hne2, hmem⟩ := Finset.mem_erase.mp (hs hp)
    let ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hmem
    ⟨hprime, hne2, hle⟩⟩

/-- For any finite set `s` of odd integers with `∑ p ∈ s, p ≤ Fintype.card Λ`, there exists an even
permutation `σ ∈ alternatingGroup Λ` whose order is divisible by every `p ∈ s`. -/
theorem exists_mem_alternatingGroup {Λ : Type u} [Fintype Λ] [DecidableEq Λ] (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p) (hsum : ∑ p ∈ s, p ≤ Fintype.card Λ) :
    ∃ σ ∈ alternatingGroup Λ, ∀ p ∈ s, p ∣ orderOf σ := by
  set s' := s.erase 1
  have hsum' : s'.val.sum ≤ Fintype.card Λ := by
    rw [Finset.sum_val]
    exact (Finset.sum_le_sum_of_subset (Finset.erase_subset 1 s)).trans hsum
  have hge2 : ∀ a ∈ s'.val, 2 ≤ a := fun a ha => by
    obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp ha
    obtain ⟨k, rfl⟩ := hs a hmem
    omega
  obtain ⟨σ, hσ⟩ := (Perm.exists_with_cycleType_iff Λ).mpr ⟨hsum', hge2⟩
  refine ⟨σ, ?_, fun p hp => ?_⟩
  · rw [Perm.mem_alternatingGroup, Perm.sign_of_cycleType, hσ]
    apply Even.neg_one_pow
    have he : s'.val.sum + Multiset.card s'.val = ∑ p ∈ s', (p + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_val]
      rfl
    rw [he]
    exact Finset.even_sum _ fun p hp => (hs p (Finset.mem_of_mem_erase hp)).add_one
  · by_cases hp1 : p = 1
    · subst hp1
      exact one_dvd _
    · exact Perm.dvd_of_mem_cycleType (hσ ▸ Finset.mem_erase.mpr ⟨hp1, hp⟩)

end Primes

/-! ### 3. Pyber's Lemma 12 and discharge of `AltQuotientIso Kpy` -/

section Lemma12

private theorem lemma12_arith (l : ℕ) :
    (2 * l ^ 2 + l + 2) * (64 * (l + 1) ^ 3) ≤ 192 * (l + 1) ^ 5 := by
  have h : 2 * l ^ 2 + l + 2 ≤ 3 * (l + 1) ^ 2 := by nlinarith
  calc (2 * l ^ 2 + l + 2) * (64 * (l + 1) ^ 3) ≤ 3 * (l + 1) ^ 2 * (64 * (l + 1) ^ 3) :=
        Nat.mul_le_mul_right _ h
    _ = 192 * (l + 1) ^ 5 := by ring

/-- **Explicit-constant Pyber's Lemma 12 (giant-image form):** any homomorphism
`φ : G →* Equiv.Perm Λ` from a finite group `G` acting faithfully and quasi-preprimitively on `Ω`
whose image contains `alternatingGroup Λ`, with
`Kpy (Nat.card Ω) = 192 * (Nat.log 2 (Nat.card Ω) + 1) ^ 5 ≤ Fintype.card Λ` (an explicit-constant
variant of Pyber's asymptotic `k > (log₂ n)^5` threshold for sufficiently large `k`), is
injective. -/
theorem injective_of_alternatingGroup_le_range {G : Type u} {Ω : Type v} {Λ : Type w}
    [Group G] [Finite G] [MulAction G Ω] [IsQuasiPreprimitive G Ω] [FaithfulSMul G Ω]
    [Fintype Λ] [DecidableEq Λ] (φ : G →* Perm Λ)
    (hφ : alternatingGroup Λ ≤ φ.range)
    (hk : Kpy (Nat.card Ω) ≤ Fintype.card Λ) : Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra hN
  set l := Nat.log 2 (Nat.card Ω)
  obtain ⟨s, hs, hp⟩ := exists_odd_primes (L := l + 1) (R := 2 * l ^ 2 + l + 2) (by nlinarith)
  have hsum : ∑ p ∈ s, p ≤ Fintype.card Λ :=
    ((Finset.sum_le_card_nsmul s id (64 * (l + 1) ^ 3) fun p h =>
        let ⟨_, _, hle⟩ := hp p h
        hle).trans_eq (by rw [smul_eq_mul, hs])).trans ((lemma12_arith l).trans hk)
  obtain ⟨σ, hσ, hdvd⟩ := exists_mem_alternatingGroup s
    (fun p h =>
      let ⟨hprime, hne2, _⟩ := hp p h
      hprime.odd_of_ne_two hne2)
    hsum
  set H := (zpowers σ).comap φ
  have hNH : φ.ker ≤ H := fun _ hg => mem_comap.mpr ((MonoidHom.mem_ker.mp hg).symm ▸ one_mem _)
  have : IsPretransitive φ.ker Ω := isPretransitive_of_normal (G := G) (Ω := Ω) hN
  have : IsPretransitive H Ω := ⟨fun a b => by
    obtain ⟨⟨k, hk'⟩, hksmul⟩ := exists_smul_eq φ.ker a b
    exact ⟨⟨k, hNH hk'⟩, hksmul⟩⟩
  have h1 : (compA H).ncard ≤ 2 * l ^ 2 + l + 1 := ncard_compA_le_of_transitive (G := H) (Ω := Ω)
  set f : H →* zpowers σ := (φ.comp H.subtype).codRestrict _ fun h => h.property
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := (zpowers_le.mpr (hφ hσ)) hq
    exact ⟨⟨g, hq⟩, rfl⟩
  have hsub : (s : Set ℕ) ⊆ compA H := by
    intro p hps
    obtain ⟨hprime, _, _⟩ := hp p hps
    have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := zpowers σ) p
      (Nat.card_zpowers σ ▸ hdvd p hps)
    have : (zpowers g).Normal := ⟨fun n hn k => by
      rwa [show k * n = n * k from Subtype.ext (setLike_mul_comm k.property n.property),
        mul_inv_cancel_right]⟩
    exact compA_subset_of_surjective f hsurj <|
      compA_subset_of_normal (zpowers g)
        (mem_compA_of_prime_card hprime (by rw [Nat.card_zpowers, hg]))
  have h2 : #s ≤ (compA H).ncard :=
    (Set.ncard_coe_finset s).symm ▸ Set.ncard_le_ncard hsub compA_finite
  omega

/-- **Explicit-constant Pyber's Lemma 12 (alternating-quotient form):** any surjective homomorphism
`φ : G →* alternatingGroup Λ` from a finite group `G` acting faithfully and quasi-preprimitively on
`Ω`, with `Kpy (Nat.card Ω) = 192 * (Nat.log 2 (Nat.card Ω) + 1) ^ 5 ≤ Fintype.card Λ` (an
explicit-constant variant of Pyber's asymptotic `k > (log₂ n)^5` threshold for sufficiently large
`k`), is injective. -/
theorem injective_of_surjective_alt {G : Type u} {Ω : Type v} {Λ : Type w}
    [Group G] [Finite G] [MulAction G Ω] [IsQuasiPreprimitive G Ω] [FaithfulSMul G Ω]
    [Fintype Λ] [DecidableEq Λ] (φ : G →* alternatingGroup Λ) (hφ : Function.Surjective φ)
    (hk : Kpy (Nat.card Ω) ≤ Fintype.card Λ) : Function.Injective φ := by
  have hrange : alternatingGroup Λ ≤ ((alternatingGroup Λ).subtype.comp φ).range := fun σ hσ =>
    let ⟨g, hg⟩ := hφ ⟨σ, hσ⟩
    ⟨g, congrArg Subtype.val hg⟩
  exact fun a b hab =>
    injective_of_alternatingGroup_le_range ((alternatingGroup Λ).subtype.comp φ) hrange hk
      (congrArg Subtype.val hab)

/-- **CFSG-free alternating-quotient injectivity (explicit-constant Pyber's Lemma 12):**
unconditional discharge of `Cslib.GroupTheory.Perm.AltQuotient.AltQuotientIso Kpy` at the explicit
threshold `Kpy n = 192 * (Nat.log 2 n + 1) ^ 5` (asymptotically looser by a factor of `192` than
Pyber's `k > (log₂ n)^5` threshold for sufficiently large `k`). -/
theorem altQuotientIso_pyber : AltQuotient.AltQuotientIso Kpy :=
  ⟨fun Ω _ _ hG _ _ _ φ hφ hk =>
    letI := hG
    injective_of_surjective_alt φ hφ (by rwa [Nat.card_eq_fintype_card (α := Ω)])⟩

end Lemma12

/-! ### 4. Non-vacuity and boundary witnesses (`Kpy`, `2 ^ 34`, `mulEquivOfSurjective`) -/

section Witnesses

/-- Boundary witness: `Kpy 0 = 192`, `Kpy 1 = 192`, and `0 < Kpy n` via `simp`/`grind`. -/
private example (n : ℕ) : Kpy 0 = 192 ∧ Kpy 1 = 192 ∧ 0 < Kpy n := by
  refine ⟨by simp, by simp, by grind⟩

/-- Boundary witness: `exists_mem_alternatingGroup` handles `1 ∈ s` directly. -/
private example :
    ∃ σ ∈ alternatingGroup (Fin 1), ∀ p ∈ ({1} : Finset ℕ), p ∣ orderOf σ :=
  exists_mem_alternatingGroup {1} (by simp) (by simp)

/-- Non-vacuity witness: `Kpy (2 ^ 34) = 192 * 35 ^ 5 ≤ 2 ^ 34`, showing the threshold `Kpy n ≤ n`
is attained. -/
private example : Kpy (2 ^ 34) ≤ 2 ^ 34 := by
  rw [Kpy, Nat.log_pow (by decide : 1 < 2)]
  decide

/-- Non-vacuity witness: `altQuotientIso_pyber`, `injective_of_surjective_alt`, and
`AltQuotientIso.mulEquivOfSurjective` have simultaneously satisfiable hypotheses on
`G = alternatingGroup (Fin (2 ^ 34))` acting naturally on `Fin (2 ^ 34)` with
`φ = MonoidHom.id _`. -/
private example (g : alternatingGroup (Fin (2 ^ 34))) :
    ∃ (hG : IsPreprimitive (alternatingGroup (Fin (2 ^ 34))) (Fin (2 ^ 34)))
      (hk : Kpy (Fintype.card (Fin (2 ^ 34))) ≤ Fintype.card (Fin (2 ^ 34))),
      Function.Injective (MonoidHom.id (alternatingGroup (Fin (2 ^ 34)))) ∧
        altQuotientIso_pyber.mulEquivOfSurjective hG
          (φ := MonoidHom.id (alternatingGroup (Fin (2 ^ 34)))) Function.surjective_id hk g =
          g := by
  have : IsPreprimitive (alternatingGroup (Fin (2 ^ 34))) (Fin (2 ^ 34)) :=
    alternatingGroup.isPreprimitive_of_three_le_card (Fin (2 ^ 34))
      ((Nat.card_fin (2 ^ 34)).symm ▸ (by decide : 3 ≤ 2 ^ 34))
  have hk : Kpy (Fintype.card (Fin (2 ^ 34))) ≤ Fintype.card (Fin (2 ^ 34)) := by
    rw [Fintype.card_fin, Kpy, Nat.log_pow (by decide : 1 < 2)]
    decide
  have hinj : Function.Injective (MonoidHom.id (alternatingGroup (Fin (2 ^ 34)))) :=
    injective_of_surjective_alt (G := alternatingGroup (Fin (2 ^ 34))) (Ω := Fin (2 ^ 34))
      (MonoidHom.id _) Function.surjective_id
      (by rwa [Nat.card_eq_fintype_card (α := Fin (2 ^ 34))])
  exact ⟨this, hk, hinj, by simp⟩

/-- Boundary witness (general `n`): instantiating `AltQuotientIso.mulEquivOfSurjective` on `Fin n`
and `Fin k` for `Kpy n ≤ k`. -/
private example {n k : ℕ} (G : Subgroup (Perm (Fin n))) (hG : IsPreprimitive G (Fin n))
    (φ : G →* alternatingGroup (Fin k)) (hφ : Function.Surjective φ) (hk : Kpy n ≤ k) :
    Nonempty (G ≃* alternatingGroup (Fin k)) :=
  ⟨altQuotientIso_pyber.mulEquivOfSurjective hG hφ (by simpa only [Fintype.card_fin] using hk)⟩

end Witnesses

end Cslib.GroupTheory.Perm.Pyber
