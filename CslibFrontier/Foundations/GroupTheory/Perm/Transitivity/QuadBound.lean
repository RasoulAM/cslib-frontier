/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.GroupTheory.Perm.Transitivity.Support
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Elementary Quadratic-in-Logarithm Transitivity Bound

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It discharges the frozen `TransitivityBound` contract from
`CslibFrontier/Foundations/GroupTheory/Perm/AltQuotient/Interfaces.lean` without using the
classification of finite simple groups (CFSG): every `t`-transitive subgroup `G ≤ Equiv.Perm Λ`
with `t ≤ Fintype.card Λ` not containing `alternatingGroup Λ` satisfies
`t ≤ Tq (Fintype.card Λ) = 256 * (Nat.log 2 (Fintype.card Λ) + 1) ^ 2`
(`transitivityBound_quad`).

The proof combines three elementary ingredients:

* **Large-order permutation (`exists_perm_lcm_dvd`):** on `t ≥ x ^ 2` points, a permutation with
  prime-power cycle lengths `p ^ Nat.log p x` (`p ≤ x` prime) has order divisible by
  `(Finset.Icc 1 x).lcm id = Nat.lcmUpto x`.
* **Transitivity lifting (`exists_mem_orderOf_dvd`):** a `t`-transitive subgroup `G ≤ Equiv.Perm Λ`
  (`t ≤ Nat.card Λ`) contains an element `g ∈ G` whose order is divisible by `orderOf τ` for any
  `τ : Equiv.Perm (Fin t)`.
* **Chebyshev lower bound and small-support reduction:** for `x = 6 * Nat.log 2 n + 7`, Mathlib's
  `Chebyshev.two_pow_le_lcmUpto` gives `n ^ 6 ≤ 2 ^ x ≤ Nat.lcmUpto x ≤ orderOf g`. Applying
  `exists_pow_support_lt` with `s = n / 6 + 1` produces a nontrivial power of `g` moving at most
  `n / 6` points, whence `alternatingGroup Λ ≤ G` by `alternatingGroup_le_of_support_le`.

## Main definitions

* `Cslib.GroupTheory.Perm.Transitivity.Tq`: the quadratic-in-`log₂` transitivity threshold
  `256 * (Nat.log 2 m + 1) ^ 2`.

## Main results

* `Cslib.GroupTheory.Perm.Transitivity.le_Tq`, `monotone_Tq`: lower bound and monotonicity of `Tq`.
* `Cslib.GroupTheory.Perm.Transitivity.exists_perm_lcm_dvd`: existence of a permutation on `Fin t`
  (`x * x ≤ t`) whose order is divisible by `(Finset.Icc 1 x).lcm id`.
* `Cslib.GroupTheory.Perm.Transitivity.exists_mem_orderOf_dvd`: lifting element orders from
  `Equiv.Perm (Fin t)` into any `t`-transitive subgroup on `≥ t` points.
* `Cslib.GroupTheory.Perm.Transitivity.transitivityBound_quad`: unconditional CFSG-free proof of
  `Cslib.GroupTheory.Perm.AltQuotient.TransitivityBound Tq`.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source files
  lean/GraphIso/Wielandt/Bound.lean and lean/GraphIso/Wielandt/Final.lean (monotonicity of `Tq`).
  Modifications (Apache-2.0 Section 4(b)): placed in `Cslib.GroupTheory.Perm.Transitivity` on
  Lean 4.38, dropped the redundant `1 ≤ x` hypothesis from `exists_perm_lcm_dvd`, weakened
  `exists_mem_orderOf_dvd` to `[Finite Λ]` without `[DecidableEq Λ]`, replaced the manual
  `7 * a + 15 ≤ 2 ^ (a + 8)` step with Mathlib's sharper `Chebyshev.two_pow_le_lcmUpto` (and kept
  `Mathlib.NumberTheory.Chebyshev` as a private proof-only import), minimized `@[expose]`, and
  added scoped `simp`/`grind` lemmas and boundary witnesses.
* László Babai (1982), *On the order of doubly transitive permutation groups*, Invent. Math. 65,
  473–484; László Babai and Ákos Seress (1987), *On the degree of transitivity of permutation
  groups: a short proof*, J. Combin. Theory Ser. A 45, 310–315.
* [Babai2017GraphIsomorphism]: Section 13.1 CFSG-free transitivity bound (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [Chebyshev1852]: lower bound on `lcm(1, ..., x)`.
* [DixonMortimer1996]: multiply transitive permutation groups.
-/

public section

namespace Cslib.GroupTheory.Perm.Transitivity

open Equiv Equiv.Perm Finset MulAction

/-! ### 1. The quadratic-in-logarithm threshold `Tq` -/

/-- The quadratic-in-`log₂` transitivity threshold `Tq m = 256 * (Nat.log 2 m + 1) ^ 2`. -/
@[expose] def Tq (m : ℕ) : ℕ :=
  256 * (Nat.log 2 m + 1) ^ 2

/-- Boundary value of `Tq` at `0` (`Nat.log 2 0 = 0`). -/
@[simp, scoped grind =] theorem Tq_zero : Tq 0 = 256 :=
  rfl

/-- Boundary value of `Tq` at `1` (`Nat.log 2 1 = 0`). -/
@[simp, scoped grind =] theorem Tq_one : Tq 1 = 256 :=
  rfl

/-- `Tq m` is always at least `256`. -/
theorem le_Tq (m : ℕ) : 256 ≤ Tq m := by
  have h1 : 1 ≤ (Nat.log 2 m + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  calc 256 = 256 * 1 := (Nat.mul_one 256).symm
    _ ≤ 256 * (Nat.log 2 m + 1) ^ 2 := Nat.mul_le_mul_left 256 h1

scoped grind_pattern le_Tq => Tq m

/-- `Tq` is monotone in the domain size. -/
theorem monotone_Tq : Monotone Tq := fun _ _ h =>
  Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) 2)

/-! ### 2. Large-order permutations and lifting into `t`-transitive groups -/

private def lcmCycles (x : ℕ) : Multiset ℕ :=
  (Nat.primesLE x).val.map fun p => p ^ Nat.log p x

private theorem sum_lcmCycles_le (x : ℕ) : (lcmCycles x).sum ≤ x * x := by
  have hcard : #(Nat.primesLE x) ≤ x := by
    have hsub : Nat.primesLE x ⊆ (range (x + 1)).erase 0 := fun p hp =>
      mem_erase.2 ⟨(Nat.mem_primesLE.1 hp).2.ne_zero,
        mem_range.2 (Nat.lt_succ_of_le (Nat.mem_primesLE.1 hp).1)⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_range.2 (Nat.succ_pos x)), card_range] at hc
    omega
  change ∑ p ∈ Nat.primesLE x, p ^ Nat.log p x ≤ x * x
  calc ∑ p ∈ Nat.primesLE x, p ^ Nat.log p x
      ≤ ∑ _p ∈ Nat.primesLE x, x := sum_le_sum fun p hp =>
        Nat.pow_log_le_self p (Nat.ne_of_gt (lt_of_lt_of_le (Nat.mem_primesLE.1 hp).2.pos
          (Nat.mem_primesLE.1 hp).1))
    _ = #(Nat.primesLE x) * x := by rw [sum_const, smul_eq_mul]
    _ ≤ x * x := Nat.mul_le_mul_right x hcard

private theorem two_le_of_mem_lcmCycles {x a : ℕ} (ha : a ∈ lcmCycles x) : 2 ≤ a := by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
  have hp' := Nat.mem_primesLE.1 hp
  calc 2 ≤ p := hp'.2.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ Nat.log p x := Nat.pow_le_pow_right hp'.2.pos (Nat.log_pos hp'.2.one_lt hp'.1)

/-- **Large-order permutation:** on `t ≥ x * x` points there exists `τ : Equiv.Perm (Fin t)` whose
order is divisible by `(Finset.Icc 1 x).lcm id`. -/
theorem exists_perm_lcm_dvd {t x : ℕ} (ht : x * x ≤ t) :
    ∃ τ : Perm (Fin t), (Finset.Icc 1 x).lcm id ∣ orderOf τ := by
  obtain ⟨τ, hτ⟩ := (exists_with_cycleType_iff (Fin t)).2
    ⟨by rw [Fintype.card_fin]; exact (sum_lcmCycles_le x).trans ht,
      fun _ ha => two_le_of_mem_lcmCycles ha⟩
  refine ⟨τ, ?_⟩
  change Nat.lcmUpto x ∣ orderOf τ
  rw [Nat.lcmUpto_eq_prod_pow_log]
  refine Finset.prod_dvd_of_isRelPrime (fun p hp r hr hpr => ?_) fun p hp =>
    dvd_of_mem_cycleType (hτ ▸ Multiset.mem_map_of_mem _ hp)
  exact Nat.coprime_iff_isRelPrime.1
    (Nat.coprime_pow_primes _ _ (Nat.mem_primesLE.1 hp).2 (Nat.mem_primesLE.1 hr).2 hpr)

/-- **Order lifting:** a `t`-transitive subgroup `G ≤ Equiv.Perm Λ` on a finite domain with
`t ≤ Nat.card Λ` contains, for every `τ : Equiv.Perm (Fin t)`, an element `g ∈ G` with
`orderOf τ ∣ orderOf g`. -/
theorem exists_mem_orderOf_dvd {Λ : Type*} [Finite Λ] (G : Subgroup (Perm Λ))
    {t : ℕ} [IsMultiplyPretransitive G Λ t] (ht : t ≤ Nat.card Λ) (τ : Perm (Fin t)) :
    ∃ g ∈ G, orderOf τ ∣ orderOf g := by
  let e : Fin t ↪ Λ := (Fin.castLEEmb ht).trans (Finite.equivFin Λ).symm.toEmbedding
  obtain ⟨g, hg⟩ := exists_smul_eq G e (τ.toEmbedding.trans e)
  have hstep : ∀ i, (g : Perm Λ) (e i) = e (τ i) := fun i => by
    have hi := congrArg (fun f : Fin t ↪ Λ => f i) hg
    simpa only [smul_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Subgroup.smul_def, Perm.smul_def] using hi
  have hpow : ∀ k i, ((g : Perm Λ) ^ k) (e i) = e ((τ ^ k) i) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro i
      rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, hstep, ih]
  refine ⟨g, g.property, orderOf_dvd_of_pow_eq_one (Equiv.ext fun i => ?_)⟩
  have h := hpow (orderOf (g : Perm Λ)) i
  rw [pow_orderOf_eq_one, Perm.one_apply] at h
  exact (e.injective h).symm

/-! ### 3. Unconditional CFSG-free quadratic-in-log transitivity bound -/

/-- **Quadratic-in-log transitivity bound (CFSG-free):** any `t`-transitive subgroup
`G ≤ Equiv.Perm Λ` with `t ≤ Fintype.card Λ` not containing `alternatingGroup Λ` satisfies
`t ≤ Tq (Fintype.card Λ) = 256 * (Nat.log 2 (Fintype.card Λ) + 1) ^ 2`. -/
theorem transitivityBound_quad : Cslib.GroupTheory.Perm.AltQuotient.TransitivityBound Tq := by
  refine ⟨fun Λ _ _ G t ht hG hA => ?_⟩
  have : IsMultiplyPretransitive G Λ t := hG
  by_contra hlt
  push Not at hlt
  set n := Fintype.card Λ
  set l := Nat.log 2 n
  set x := 6 * l + 7 with hx
  have hT : Tq n = 256 * (l + 1) ^ 2 := rfl
  have hxx : x * x ≤ t := by
    have : x * x ≤ 256 * (l + 1) ^ 2 := by nlinarith
    omega
  have h3t : 3 ≤ t := by nlinarith
  have hn2 : 2 ≤ n := by omega
  obtain ⟨τ, hτ⟩ := exists_perm_lcm_dvd hxx
  obtain ⟨g, hgG, hgτ⟩ := exists_mem_orderOf_dvd G (by rwa [Nat.card_eq_fintype_card]) τ
  have hord : Nat.lcmUpto x ≤ orderOf g := Nat.le_of_dvd (orderOf_pos g) (hτ.trans hgτ)
  have hn6 : n ^ 6 ≤ orderOf g := by
    have h1 : n ≤ 2 ^ (l + 1) := (Nat.lt_pow_succ_log_self one_lt_two n).le
    calc n ^ 6 ≤ (2 ^ (l + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
      _ = 2 ^ (6 * l + 6) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ Nat.lcmUpto x := Chebyshev.two_pow_le_lcmUpto (by omega)
      _ ≤ orderOf g := hord
  set s := n / 6 + 1
  have hpow : n ^ n < orderOf g ^ s := calc
    n ^ n < n ^ (6 * s) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ = (n ^ 6) ^ s := by rw [pow_mul]
    _ ≤ orderOf g ^ s := Nat.pow_le_pow_left hn6 s
  obtain ⟨m, hm1, hms⟩ := exists_pow_support_lt g hpow
  have : IsMultiplyPretransitive G Λ 3 :=
    isMultiplyPretransitive_of_le (n := t) h3t (by rwa [Nat.card_eq_fintype_card])
  exact hA (alternatingGroup_le_of_support_le G (G.pow_mem hgG m) hm1 (by omega))

/-! ### 4. Inline boundary witnesses -/

-- Concrete values of `Tq` at `m = 0, 1, 2, 3`, including Lean junk `Nat.log 2 0 = 0`.
private example : Tq 0 = 256 ∧ Tq 1 = 256 ∧ Tq 2 = 1024 ∧ Tq 3 = 1024 := by
  decide

-- `scoped grind` derives positivity and lower bounds of `Tq` automatically.
private example (m : ℕ) : 0 < Tq m ∧ 256 ≤ Tq m ∧ Tq 0 = 256 ∧ Tq 1 = 256 := by
  grind

-- Degenerate degrees `m = 0, 1, 2`: `alternatingGroup (Fin m)` is trivial (`≤ ⊥`).
private example : alternatingGroup (Fin 0) ≤ (⊥ : Subgroup (Perm (Fin 0))) ∧
    alternatingGroup (Fin 1) ≤ (⊥ : Subgroup (Perm (Fin 1))) ∧
    alternatingGroup (Fin 2) ≤ (⊥ : Subgroup (Perm (Fin 2))) := by
  refine ⟨fun σ _ => Subsingleton.elim σ 1, fun σ _ => Subsingleton.elim σ 1, fun σ hσ => ?_⟩
  rw [Perm.mem_alternatingGroup] at hσ
  by_contra h1
  have h2 : #σ.supportFinset = 2 := by
    have hlo := two_le_card_supportFinset_of_ne_one h1
    have hhi := card_le_univ σ.supportFinset
    rw [Fintype.card_fin] at hhi
    omega
  have hs := (card_supportFinset_eq_two.1 h2).sign_eq
  rw [hσ] at hs
  exact absurd hs (by decide)

-- Degree `m = 3`: `⊥` misses `alternatingGroup (Fin 3)` and `transitivityBound_quad` bounds `0`.
private example : ¬ alternatingGroup (Fin 3) ≤ (⊥ : Subgroup (Perm (Fin 3))) ∧
    0 ≤ Tq (Fintype.card (Fin 3)) := by
  have hnotA : ¬ alternatingGroup (Fin 3) ≤ (⊥ : Subgroup (Perm (Fin 3))) := by
    intro hle
    have hc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 3) := by
      rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap (by decide),
        Perm.sign_swap (by decide)]
      decide
    have h1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = 1 := hle hc
    exact absurd (congrArg (fun σ : Perm (Fin 3) => σ 0) h1) (by decide)
  have h0 : IsMultiplyPretransitive (⊥ : Subgroup (Perm (Fin 3))) (Fin 3) 0 :=
    ⟨fun x y => ⟨1, Subsingleton.elim _ _⟩⟩
  exact ⟨hnotA, transitivityBound_quad.le_bound (Fin 3) ⊥ 0 (by decide) h0 hnotA⟩

-- Degree `m = 4`: `A_4 < S_4`, and the translation subgroup `{i ↦ i + d}` is `1`-transitive and
-- misses `A_4`.
private example : alternatingGroup (Fin 4) < (⊤ : Subgroup (Perm (Fin 4))) ∧
    ∃ G : Subgroup (Perm (Fin 4)),
      IsMultiplyPretransitive G (Fin 4) 1 ∧ ¬ alternatingGroup (Fin 4) ≤ G ∧
      1 ≤ Tq (Fintype.card (Fin 4)) := by
  have hlt : alternatingGroup (Fin 4) < (⊤ : Subgroup (Perm (Fin 4))) := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have hmem : Equiv.swap (0 : Fin 4) 1 ∈ alternatingGroup (Fin 4) := htop.symm ▸ trivial
    rw [Perm.mem_alternatingGroup, Perm.sign_swap (by decide)] at hmem
    exact absurd hmem (by decide)
  let G : Subgroup (Perm (Fin 4)) :=
    { carrier := {σ | ∃ d : Fin 4, σ = Equiv.addRight d}
      one_mem' := ⟨0, Equiv.ext fun i => (add_zero i).symm⟩
      mul_mem' := fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ => ⟨d₂ + d₁, Equiv.ext fun i => by
        rw [h₁, h₂, Perm.mul_apply]
        exact add_assoc i d₂ d₁⟩
      inv_mem' := fun ⟨d, hd⟩ => ⟨-d, Equiv.ext fun i => by
        rw [hd]
        exact (Equiv.addRight d).symm_apply_eq.2 (neg_add_cancel_right i d).symm⟩ }
  have h1 : IsMultiplyPretransitive G (Fin 4) 1 := ⟨fun x y => by
    refine ⟨⟨Equiv.addRight (y 0 - x 0), ⟨y 0 - x 0, rfl⟩⟩, ?_⟩
    refine Function.Embedding.ext fun i => ?_
    fin_cases i
    exact add_sub_cancel (x 0) (y 0)⟩
  have hnotA : ¬ alternatingGroup (Fin 4) ≤ G := by
    intro hle
    have hc : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 4) := by
      rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap (by decide),
        Perm.sign_swap (by decide)]
      decide
    obtain ⟨d, hd⟩ := hle hc
    have h3 : (3 : Fin 4) + d = 3 :=
      (congrArg (fun σ : Perm (Fin 4) => σ 3) hd.symm).trans (by decide)
    have h0 : (0 : Fin 4) + d = 1 :=
      (congrArg (fun σ : Perm (Fin 4) => σ 0) hd.symm).trans (by decide)
    have hd0 : d = 0 := by simpa only [add_eq_left] using h3
    rw [hd0, zero_add] at h0
    exact absurd h0 (by decide)
  exact ⟨hlt, G, h1, hnotA, transitivityBound_quad.le_bound (Fin 4) G 1 (by decide) h1 hnotA⟩

end Cslib.GroupTheory.Perm.Transitivity
