/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.CL.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Structure lemma for conditionally linear functions

This module establishes the forward ("only if") direction of the conditionally linear structure
lemma ([Ji, Natarajan, Vidick, Wright and Yuen, §4.1, Lemma 4.6][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)) for a fixed presentation
`P : Cslib.PCP.CL.CLFun F ι ℓ`:

* `Cslib.PCP.CL.CLFun.truncate k P` extracts the `k`-th marginal `L_{≤ k}` (padding with empty
  zero stages when `k` exceeds the level of `P`).
* `Cslib.PCP.CL.CLFun.factorAt P k x` and `Cslib.PCP.CL.CLFun.mapAt P k x` give the register
  subspace `V_{k+1, u}` and linear map `L_{k+1, u}` applied at stage `k` (0-indexed) on input `x`.
* `Cslib.PCP.CL.CLFun.factorOfPrefix P k u` and `Cslib.PCP.CL.CLFun.mapOfPrefix P k u` compute the
  same stage subspace and linear map solely from the prefix `u = L_{≤ k}(x)` (or from any longer
  marginal `L_{≤ m}(x)` with `k ≤ m`, including the full output `P.eval x`).
* `Cslib.PCP.CL.CLFun.prefixSupport P k x` is the union of the first `k` factor subspaces along the
  run on `x`.

The main structural theorems prove:
1. Stage factor subspaces along any run are pairwise disjoint subsets of `T`
   (`SupportedOn.disjoint_factorAt`, `SupportedOn.factorAt_subset`), and partition `T` whenever
   `P.ExactlyOn T` (`ExactlyOn.biUnion_factorAt`, `ExactlyOn.sum_card_factorAt`).
2. `factorOfPrefix` and `mapOfPrefix` agree with `factorAt` and `mapAt` on every prefix
   `(P.truncate m).eval x` for `k ≤ m` and on `P.eval x`
   (`SupportedOn.factorOfPrefix_eval_truncate_of_le`,
   `SupportedOn.mapOfPrefix_eval_truncate_of_le`).
3. Every marginal decomposes as the disjoint coordinate sum of stage evaluations
   (`SupportedOn.eval_truncate_eq_sum`, `SupportedOn.eval_eq_sum`), and projecting onto any factor
   subspace or prefix union recovers the exact stage output or marginal
   (`SupportedOn.regProj_factorAt_eval`, `SupportedOn.regProj_prefixSupport_eval`).
4. **Conditional linearity:** modifying `x` only outside `prefixSupport P k x` leaves the first `k`
   stages invariant and shifts the `(k + 1)`-th marginal linearly by `mapOfPrefix k u`
   (`SupportedOn.eval_truncate_succ_add_of_regProj_prefixSupport_eq_zero`).

Note on scope: Lemma 4.6 in [JNVWY2020] is an `iff` characterization of extensional `ℓ`-level CL
functions. This module formalizes only the forward direction for a fixed presentation
`P : Cslib.PCP.CL.CLFun F ι ℓ` (constructing the marginals, factor spaces, and stage linear maps
and verifying Conditions 1 through 4 of Lemma 4.6); the converse in the paper is immediate from
Conditions 1 and 4 (`L_{≤ ℓ}` is `ℓ`-level CL and `L = L_{≤ ℓ}`).

## Main definitions

* `Cslib.PCP.CL.CLFun.truncate`: `k`-level truncation (marginal `L_{≤ k}`).
* `Cslib.PCP.CL.CLFun.factorAt`, `Cslib.PCP.CL.CLFun.mapAt`: stage factor subspace and linear map
  along an input `x`.
* `Cslib.PCP.CL.CLFun.factorOfPrefix`, `Cslib.PCP.CL.CLFun.mapOfPrefix`: stage factor subspace and
  linear map recovered from a prefix vector `u`.
* `Cslib.PCP.CL.CLFun.prefixSupport`, `Cslib.PCP.CL.CLFun.prefixSupportOfPrefix`: union of the
  first `k` stage factor subspaces.

## Main results

* `Cslib.PCP.CL.CLFun.SupportedOn.truncate`, `Cslib.PCP.CL.CLFun.truncate_self`: `k`-level CL
  marginals and full-level recovery (JNVWY2020, §4.1, Lemma 4.6, conditions 1 and 4).
* `Cslib.PCP.CL.CLFun.SupportedOn.disjoint_factorAt`,
  `Cslib.PCP.CL.CLFun.ExactlyOn.biUnion_factorAt`: disjointness and exact partition of register
  factor subspaces (JNVWY2020, §4.1, Lemma 4.6, condition 2).
* `Cslib.PCP.CL.CLFun.SupportedOn.factorOfPrefix_eval_truncate_of_le`,
  `Cslib.PCP.CL.CLFun.SupportedOn.mapOfPrefix_eval_truncate_of_le`: prefix factorization of stage
  subspaces and linear maps (JNVWY2020, §4.1, Lemma 4.6, data items 2 and 3).
* `Cslib.PCP.CL.CLFun.SupportedOn.eval_truncate_eq_sum`,
  `Cslib.PCP.CL.CLFun.SupportedOn.eval_eq_sum`,
  `Cslib.PCP.CL.CLFun.SupportedOn.regProj_factorAt_eval`: sum decomposition (JNVWY2020, §4.1,
  Lemma 4.6, condition 3) and stage projection recovery.
* `Cslib.PCP.CL.CLFun.SupportedOn.eval_truncate_succ_add_of_regProj_prefixSupport_eq_zero`:
  conditional linearity of stage `k` given the prefix `L_{≤ k}(x)`.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §4.1 (Lemma 4.6, forward direction).
* Architectural design of `truncate`, `factorAt`/`mapAt`, and `factorOfPrefix`/`mapOfPrefix`
  informed by Thomas Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; reference only, no code copied).
-/

public section

namespace Cslib.PCP.CL.CLFun

universe u v

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}

/-! ## Truncation (marginals `L_{≤ k}`) -/

/-- The `k`-th marginal `L_{≤ k}` of `P`: keeps the first `k` stages and pads with empty zero
stages if `k` exceeds the level of `P`. -/
@[expose] def truncate : (k : ℕ) → {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι k
  | 0, _, _ => zero
  | k + 1, _, zero => (truncate k zero).lift ∅
  | k + 1, _, cons S L₁ next => cons S L₁ fun v => truncate k (next v)

/-- Truncating to `0` levels yields `zero`. -/
@[simp, scoped grind =]
theorem truncate_zero (P : CLFun F ι ℓ) : P.truncate 0 = zero := by
  cases P <;> rfl

/-- Truncating `cons` to `k + 1` levels truncates every continuation to `k` levels. -/
@[simp, scoped grind =]
theorem truncate_succ_cons {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (k : ℕ) :
    (cons S L₁ next).truncate (k + 1) = cons S L₁ fun v => (next v).truncate k :=
  rfl

/-- Truncating `zero` to `k + 1` levels pads with an empty zero stage. -/
@[simp, scoped grind =]
theorem truncate_succ_zero (k : ℕ) :
    (zero : CLFun F ι 0).truncate (k + 1) = ((zero : CLFun F ι 0).truncate k).lift ∅ :=
  rfl

/-- Truncating `zero` to any level evaluates to `0`. -/
@[simp, scoped grind =]
theorem eval_truncate_zero_fun (k : ℕ) (x : ι → F) :
    ((zero : CLFun F ι 0).truncate k).eval x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Truncating `P` to its own level returns `P` (JNVWY2020, §4.1, Lemma 4.6, condition 4). -/
@[simp, scoped grind =]
theorem truncate_self (P : CLFun F ι ℓ) : P.truncate ℓ = P := by
  induction P with
  | zero => rfl
  | cons S L₁ next ih =>
    simp only [truncate_succ_cons]
    congr 1
    funext v
    exact ih v

/-- Truncation preserves `SupportedOn T` (JNVWY2020, §4.1, Lemma 4.6, condition 1). -/
theorem SupportedOn.truncate {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T) (k : ℕ) :
    (P.truncate k).SupportedOn T := by
  induction k generalizing ℓ T with
  | zero =>
    rw [truncate_zero]
    trivial
  | succ k ih =>
    cases P with
    | zero =>
      exact (ih (P := zero) trivial).lift (Finset.empty_subset T)
    | cons S L₁ next =>
      obtain ⟨hS, hnext⟩ := hP
      exact ⟨hS, fun v => ih (hnext v)⟩

/-- Truncating to `k ≥ ℓ` does not change evaluation. -/
theorem eval_truncate_of_ge {P : CLFun F ι ℓ} {k : ℕ} (hk : ℓ ≤ k) (x : ι → F) :
    (P.truncate k).eval x = P.eval x := by
  induction P generalizing k x with
  | zero => simp
  | cons S L₁ next ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [truncate_succ_cons, eval_cons]
      rw [ih (L₁ x) (Nat.le_of_succ_le_succ hk)]

/-- Truncating `zero` to `k + 1` levels adds a front empty zero stage. -/
theorem truncate_succ_zero_eq_cons (k : ℕ) :
    (zero : CLFun F ι 0).truncate (k + 1) =
      cons ∅ 0 fun _ => (zero : CLFun F ι 0).truncate k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [truncate_succ_zero, ih, lift_cons]
    simp only [Finset.empty_sdiff]
    congr 1
    funext _
    rw [← truncate_succ_zero, ih]

/-- Truncating to `k` after truncating to `m` with `k ≤ m` equals truncating directly to `k`. -/
theorem truncate_truncate_of_le (P : CLFun F ι ℓ) {k m : ℕ} (hkm : k ≤ m) :
    (P.truncate m).truncate k = P.truncate k := by
  induction k generalizing ℓ m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hkm' : k ≤ m := Nat.le_of_succ_le_succ hkm
      cases P with
      | zero =>
        rw [truncate_succ_zero_eq_cons m, truncate_succ_cons, truncate_succ_zero_eq_cons k]
        congr 1
        funext _
        exact ih (P := zero) hkm'
      | cons S L₁ next =>
        simp only [truncate_succ_cons]
        congr 1
        funext v
        exact ih (next v) hkm'

/-- Evaluating `(P.truncate m).truncate k` agrees with `P.truncate (min k m)`. -/
theorem eval_truncate_truncate (P : CLFun F ι ℓ) (k m : ℕ) (x : ι → F) :
    ((P.truncate m).truncate k).eval x = (P.truncate (min k m)).eval x := by
  rcases le_total k m with hkm | hmk
  · rw [truncate_truncate_of_le P hkm, Nat.min_eq_left hkm]
  · rw [eval_truncate_of_ge hmk, Nat.min_eq_right hmk]

/-! ## Stage factor subspaces and linear maps (`factorAt`, `mapAt`) -/

/-- The register subspace `V_{k+1, u}` at 0-indexed stage `k` on input `x`. Returns `∅` for
`k ≥ ℓ`. -/
@[expose] def factorAt : {ℓ : ℕ} → CLFun F ι ℓ → ℕ → (ι → F) → Finset ι
  | _, zero, _, _ => ∅
  | _, cons S _ _, 0, _ => S
  | _, cons S L₁ next, k + 1, x => (next (L₁ x)).factorAt k (regComplProj S x)

/-- The register linear map `L_{k+1, u}` applied at 0-indexed stage `k` on input `x`. Returns `0`
for `k ≥ ℓ`. -/
@[expose] def mapAt : {ℓ : ℕ} → (P : CLFun F ι ℓ) → (k : ℕ) → (x : ι → F) →
    RegLinear F (P.factorAt k x)
  | _, zero, _, _ => 0
  | _, cons _ L₁ _, 0, _ => L₁
  | _, cons S L₁ next, k + 1, x => (next (L₁ x)).mapAt k (regComplProj S x)

/-- `factorAt` on `CLFun.zero`. -/
@[simp, scoped grind =]
theorem factorAt_zero (k : ℕ) (x : ι → F) :
    (zero : CLFun F ι 0).factorAt k x = ∅ :=
  rfl

/-- `factorAt` at stage `0` of `cons`. -/
@[simp, scoped grind =]
theorem factorAt_cons_zero {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (x : ι → F) : (cons S L₁ next).factorAt 0 x = S :=
  rfl

/-- `factorAt` at stage `k + 1` of `cons`. -/
@[simp, scoped grind =]
theorem factorAt_cons_succ {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (k : ℕ) (x : ι → F) :
    (cons S L₁ next).factorAt (k + 1) x = (next (L₁ x)).factorAt k (regComplProj S x) :=
  rfl

/-- `mapAt` on `CLFun.zero`. -/
@[simp, scoped grind =]
theorem mapAt_zero (k : ℕ) (x y : ι → F) :
    (zero : CLFun F ι 0).mapAt k x y = 0 :=
  rfl

/-- `mapAt` at stage `0` of `cons`. -/
@[simp, scoped grind =]
theorem mapAt_cons_zero {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (x y : ι → F) : (cons S L₁ next).mapAt 0 x y = L₁ y :=
  rfl

/-- `mapAt` at stage `k + 1` of `cons`. -/
@[simp, scoped grind =]
theorem mapAt_cons_succ {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (k : ℕ) (x y : ι → F) :
    (cons S L₁ next).mapAt (k + 1) x y = (next (L₁ x)).mapAt k (regComplProj S x) y :=
  rfl

/-- For `k ≥ ℓ`, `factorAt` is empty. -/
theorem factorAt_of_ge {P : CLFun F ι ℓ} {k : ℕ} (hk : ℓ ≤ k) (x : ι → F) :
    P.factorAt k x = ∅ := by
  induction P generalizing k x with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with
    | zero => omega
    | succ k => exact ih (L₁ x) (Nat.le_of_succ_le_succ hk) _

/-- For `k ≥ ℓ`, `mapAt` is zero. -/
theorem mapAt_of_ge {P : CLFun F ι ℓ} {k : ℕ} (hk : ℓ ≤ k) (x y : ι → F) :
    P.mapAt k x y = 0 := by
  induction P generalizing k x with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with
    | zero => omega
    | succ k => exact ih (L₁ x) (Nat.le_of_succ_le_succ hk) _

/-- Every stage factor subspace lies inside the support `T`. -/
theorem SupportedOn.factorAt_subset {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) : P.factorAt k x ⊆ T := by
  induction P generalizing T k x with
  | zero => exact Finset.empty_subset T
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases k with
    | zero => exact hS
    | succ k => exact (ih (L₁ x) (hnext (L₁ x)) k _).trans Finset.sdiff_subset

/-- Distinct stages act on pairwise disjoint register subspaces
(JNVWY2020, §4.1, Lemma 4.6, condition 2). -/
theorem SupportedOn.disjoint_factorAt {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    {j k : ℕ} (hjk : j ≠ k) (x : ι → F) : Disjoint (P.factorAt j x) (P.factorAt k x) := by
  induction P generalizing T j k x with
  | zero => exact Finset.disjoint_empty_left _
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases j with
    | zero =>
      cases k with
      | zero => exact absurd rfl hjk
      | succ k =>
        exact Finset.disjoint_of_subset_right
          ((hnext (L₁ x)).factorAt_subset k _) Finset.disjoint_sdiff
    | succ j =>
      cases k with
      | zero =>
        exact (Finset.disjoint_of_subset_right
          ((hnext (L₁ x)).factorAt_subset j _) Finset.disjoint_sdiff).symm
      | succ k =>
        exact ih (L₁ x) (hnext (L₁ x)) (fun h => hjk (congrArg Nat.succ h)) _

private theorem biUnion_range_succ (n : ℕ) (f : ℕ → Finset ι) :
    (Finset.range (n + 1)).biUnion f = f 0 ∪ (Finset.range n).biUnion fun k => f (k + 1) := by
  ext i
  simp only [Finset.range_add_one', Finset.biUnion_insert, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_map, exists_exists_and_eq_and]
  rfl

/-- Under `ExactlyOn T`, the `ℓ` stage factor subspaces partition `T`
(JNVWY2020, §4.1, Lemma 4.6, condition 2). -/
theorem ExactlyOn.biUnion_factorAt {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T)
    (x : ι → F) : (Finset.range ℓ).biUnion (fun k => P.factorAt k x) = T := by
  induction P generalizing T x with
  | zero =>
    have hT : T = ∅ := hP
    simp [hT]
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    rw [biUnion_range_succ]
    simp only [factorAt_cons_zero, factorAt_cons_succ]
    rw [ih (L₁ x) (hnext (L₁ x)) (regComplProj S x), Finset.union_sdiff_of_subset hS]

/-- Under `ExactlyOn T`, the cardinalities of the `ℓ` stage factor subspaces sum to `T.card`. -/
theorem ExactlyOn.sum_card_factorAt {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T)
    (x : ι → F) : ∑ k ∈ Finset.range ℓ, (P.factorAt k x).card = T.card := by
  rw [← Finset.card_biUnion, hP.biUnion_factorAt x]
  intro j _ k _ hjk
  exact hP.supportedOn.disjoint_factorAt hjk x

/-! ## Marginal step and sum decomposition -/

/-- One-step marginal recursion: `L_{≤ k+1}(x) = L_{≤ k}(x) + L_{k+1, u}(x)`. -/
theorem SupportedOn.eval_truncate_succ {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) :
    (P.truncate (k + 1)).eval x = (P.truncate k).eval x + P.mapAt k x x := by
  induction P generalizing T k x with
  | zero => simp
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases k with
    | zero => simp
    | succ k =>
      simp only [truncate_succ_cons, eval_cons, mapAt_cons_succ]
      rw [ih (L₁ x) (hnext (L₁ x)) k (regComplProj S x), add_assoc]
      congr 2
      have hsub : (next (L₁ x)).factorAt k (regComplProj S x) ⊆ T \ S :=
        (hnext (L₁ x)).factorAt_subset k _
      have hdisj : Disjoint S ((next (L₁ x)).factorAt k (regComplProj S x)) :=
        Finset.disjoint_of_subset_right hsub Finset.disjoint_sdiff
      rw [← ((next (L₁ x)).mapAt k (regComplProj S x)).reads_only (regComplProj S x),
        regProj_regComplProj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
        ((next (L₁ x)).mapAt k (regComplProj S x)).reads_only]

/-- Marginal sum decomposition: `L_{≤ k}(x) = ∑_{j < k} L_{j+1, u_j}(x)`
(JNVWY2020, §4.1, Lemma 4.6, condition 3). -/
theorem SupportedOn.eval_truncate_eq_sum {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) :
    (P.truncate k).eval x = ∑ j ∈ Finset.range k, P.mapAt j x x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hP.eval_truncate_succ, ih, Finset.sum_range_succ]

/-- Full evaluation decomposes as the sum over all `ℓ` stages. -/
theorem SupportedOn.eval_eq_sum {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (x : ι → F) : P.eval x = ∑ j ∈ Finset.range ℓ, P.mapAt j x x := by
  simpa only [truncate_self] using hP.eval_truncate_eq_sum ℓ x

/-- Projecting the `k`-th marginal onto stage `j < k` recovers the `j`-th stage output. -/
theorem SupportedOn.regProj_factorAt_eval_truncate {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) {j k : ℕ} (hjk : j < k) (x : ι → F) :
    regProj (P.factorAt j x) ((P.truncate k).eval x) = P.mapAt j x x := by
  rw [hP.eval_truncate_eq_sum, map_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact (P.mapAt i x).regProj_apply_of_disjoint (hP.disjoint_factorAt hij.symm x) x
  · intro hj
    exact absurd (Finset.mem_range.mpr hjk) hj

/-- Projecting `P.eval x` onto stage `j` recovers the `j`-th stage output. -/
theorem SupportedOn.regProj_factorAt_eval {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (j : ℕ) (x : ι → F) : regProj (P.factorAt j x) (P.eval x) = P.mapAt j x x := by
  by_cases hj : j < ℓ
  · simpa only [truncate_self] using hP.regProj_factorAt_eval_truncate hj x
  · have hge : ℓ ≤ j := Nat.le_of_not_lt hj
    rw [mapAt_of_ge hge, factorAt_of_ge hge, regProj_empty]

/-! ## Prefix recovery (`factorOfPrefix`, `mapOfPrefix`) -/

/-- Recover the 0-indexed stage-`k` register subspace `V_{k+1, u}` solely from a prefix vector
`u` (answering the sampler `factor` query). -/
@[expose] def factorOfPrefix : {ℓ : ℕ} → CLFun F ι ℓ → ℕ → (ι → F) → Finset ι
  | _, zero, _, _ => ∅
  | _, cons S _ _, 0, _ => S
  | _, cons S _ next, k + 1, u => (next (regProj S u)).factorOfPrefix k (regComplProj S u)

/-- Recover the 0-indexed stage-`k` register linear map `L_{k+1, u}` solely from a prefix vector
`u` (answering the sampler `linear` query). -/
@[expose] def mapOfPrefix : {ℓ : ℕ} → (P : CLFun F ι ℓ) → (k : ℕ) → (u : ι → F) →
    RegLinear F (P.factorOfPrefix k u)
  | _, zero, _, _ => 0
  | _, cons _ L₁ _, 0, _ => L₁
  | _, cons S _ next, k + 1, u => (next (regProj S u)).mapOfPrefix k (regComplProj S u)

/-- `factorOfPrefix` on `CLFun.zero`. -/
@[simp, scoped grind =]
theorem factorOfPrefix_zero (k : ℕ) (u : ι → F) :
    (zero : CLFun F ι 0).factorOfPrefix k u = ∅ :=
  rfl

/-- `factorOfPrefix` at stage `0` of `cons`. -/
@[simp, scoped grind =]
theorem factorOfPrefix_cons_zero {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (u : ι → F) :
    (cons S L₁ next).factorOfPrefix 0 u = S :=
  rfl

/-- `factorOfPrefix` at stage `k + 1` of `cons`. -/
@[simp, scoped grind =]
theorem factorOfPrefix_cons_succ {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    (cons S L₁ next).factorOfPrefix (k + 1) u =
      (next (regProj S u)).factorOfPrefix k (regComplProj S u) :=
  rfl

/-- `mapOfPrefix` on `CLFun.zero`. -/
@[simp, scoped grind =]
theorem mapOfPrefix_zero (k : ℕ) (u y : ι → F) :
    (zero : CLFun F ι 0).mapOfPrefix k u y = 0 :=
  rfl

/-- `mapOfPrefix` at stage `0` of `cons`. -/
@[simp, scoped grind =]
theorem mapOfPrefix_cons_zero {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (u y : ι → F) :
    (cons S L₁ next).mapOfPrefix 0 u y = L₁ y :=
  rfl

/-- `mapOfPrefix` at stage `k + 1` of `cons`. -/
@[simp, scoped grind =]
theorem mapOfPrefix_cons_succ {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (u y : ι → F) :
    (cons S L₁ next).mapOfPrefix (k + 1) u y =
      (next (regProj S u)).mapOfPrefix k (regComplProj S u) y :=
  rfl

/-- `factorOfPrefix` always returns a subset of the support `T`. -/
theorem SupportedOn.factorOfPrefix_subset {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (u : ι → F) : P.factorOfPrefix k u ⊆ T := by
  induction P generalizing T k u with
  | zero => exact Finset.empty_subset T
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases k with
    | zero => exact hS
    | succ k => exact (ih (regProj S u) (hnext _) k _).trans Finset.sdiff_subset

/-- Distinct stages of `factorOfPrefix` are pairwise disjoint for every prefix `u`. -/
theorem SupportedOn.disjoint_factorOfPrefix {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) {j k : ℕ} (hjk : j ≠ k) (u : ι → F) :
    Disjoint (P.factorOfPrefix j u) (P.factorOfPrefix k u) := by
  induction P generalizing T j k u with
  | zero => exact Finset.disjoint_empty_left _
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases j with
    | zero =>
      cases k with
      | zero => exact absurd rfl hjk
      | succ k =>
        exact Finset.disjoint_of_subset_right
          ((hnext (regProj S u)).factorOfPrefix_subset k _) Finset.disjoint_sdiff
    | succ j =>
      cases k with
      | zero =>
        exact (Finset.disjoint_of_subset_right
          ((hnext (regProj S u)).factorOfPrefix_subset j _) Finset.disjoint_sdiff).symm
      | succ k =>
        exact ih (regProj S u) (hnext _) (fun h => hjk (congrArg Nat.succ h)) _

/-- Under `ExactlyOn T`, the `ℓ` stage subspaces of `factorOfPrefix` partition `T` for every `u`. -/
theorem ExactlyOn.biUnion_factorOfPrefix {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T)
    (u : ι → F) : (Finset.range ℓ).biUnion (fun k => P.factorOfPrefix k u) = T := by
  induction P generalizing T u with
  | zero =>
    have hT : T = ∅ := hP
    simp [hT]
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    rw [biUnion_range_succ]
    simp only [factorOfPrefix_cons_zero, factorOfPrefix_cons_succ]
    rw [ih (regProj S u) (hnext (regProj S u)) (regComplProj S u),
      Finset.union_sdiff_of_subset hS]

/-- Projecting an `(m + 1)`-stage truncation of `cons S L₁ next` onto `S` recovers `L₁ x`,
while projecting onto the complement recovers the `m`-stage truncation of `next (L₁ x)`,
assuming `next (L₁ x)` is supported on a register set `U` disjoint from `S`. -/
theorem eval_truncate_cons_proj_compl {S U : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (m : ℕ) (x : ι → F)
    (hnext : (next (L₁ x)).SupportedOn U) (hdisj : Disjoint S U) :
    regProj S (((cons S L₁ next).truncate (m + 1)).eval x) = L₁ x ∧
      regComplProj S (((cons S L₁ next).truncate (m + 1)).eval x) =
        ((next (L₁ x)).truncate m).eval (regComplProj S x) := by
  have htail := hnext.truncate m
  constructor
  · simp only [truncate_succ_cons, eval_cons, LinearMap.map_add, L₁.regProj_apply]
    rw [htail.regProj_eval_of_disjoint hdisj, add_zero]
  · simp only [truncate_succ_cons, eval_cons, LinearMap.map_add]
    have hL0 : regComplProj S (L₁ x) = 0 := by
      rw [← L₁.writes_only x, regComplProj_regProj, Finset.sdiff_self, regProj_empty]
    rw [hL0, zero_add, htail.regComplProj_eval_of_disjoint hdisj]

/-- Prefix factorization for `factorOfPrefix` (JNVWY2020, §4.1, Lemma 4.6, data item 2):
evaluating `factorOfPrefix k` on any marginal `(P.truncate m).eval x` with `k ≤ m` recovers
`factorAt k x`. -/
theorem SupportedOn.factorOfPrefix_eval_truncate_of_le {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) {k m : ℕ} (hkm : k ≤ m) (x : ι → F) :
    P.factorOfPrefix k ((P.truncate m).eval x) = P.factorAt k x := by
  induction P generalizing T k m x with
  | zero => rfl
  | cons S L₁ next ih =>
    obtain ⟨_, hnext⟩ := hP
    cases k with
    | zero => rfl
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨hproj, hcompl⟩ :=
          eval_truncate_cons_proj_compl L₁ next m x (hnext (L₁ x)) Finset.disjoint_sdiff
        rw [factorOfPrefix_cons_succ, hproj, hcompl, factorAt_cons_succ]
        exact ih (L₁ x) (hnext (L₁ x)) (Nat.le_of_succ_le_succ hkm) _

/-- Prefix factorization for `mapOfPrefix` (JNVWY2020, §4.1, Lemma 4.6, data item 3):
evaluating `mapOfPrefix k` on any marginal `(P.truncate m).eval x` with `k ≤ m` yields the exact
linear map `mapAt k x`. -/
theorem SupportedOn.mapOfPrefix_eval_truncate_of_le {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) {k m : ℕ} (hkm : k ≤ m) (x y : ι → F) :
    P.mapOfPrefix k ((P.truncate m).eval x) y = P.mapAt k x y := by
  induction P generalizing T k m x with
  | zero => rfl
  | cons S L₁ next ih =>
    obtain ⟨_, hnext⟩ := hP
    cases k with
    | zero => rfl
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨hproj, hcompl⟩ :=
          eval_truncate_cons_proj_compl L₁ next m x (hnext (L₁ x)) Finset.disjoint_sdiff
        rw [mapOfPrefix_cons_succ, hproj, hcompl, mapAt_cons_succ]
        exact ih (L₁ x) (hnext (L₁ x)) (Nat.le_of_succ_le_succ hkm) _

/-- `factorOfPrefix k` applied to the exact prefix `(P.truncate k).eval x` equals `factorAt k x`. -/
theorem SupportedOn.factorOfPrefix_eval_truncate {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (x : ι → F) :
    P.factorOfPrefix k ((P.truncate k).eval x) = P.factorAt k x :=
  hP.factorOfPrefix_eval_truncate_of_le le_rfl x

/-- `mapOfPrefix k` applied to the exact prefix `(P.truncate k).eval x` equals `mapAt k x`. -/
theorem SupportedOn.mapOfPrefix_eval_truncate {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (x y : ι → F) :
    P.mapOfPrefix k ((P.truncate k).eval x) y = P.mapAt k x y :=
  hP.mapOfPrefix_eval_truncate_of_le le_rfl x y

/-- `factorOfPrefix k` applied to the full output `P.eval x` recovers `factorAt k x`. -/
theorem SupportedOn.factorOfPrefix_eval {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) : P.factorOfPrefix k (P.eval x) = P.factorAt k x := by
  rw [← eval_truncate_of_ge (Nat.le_max_left ℓ k)]
  exact hP.factorOfPrefix_eval_truncate_of_le (Nat.le_max_right ℓ k) x

/-- `mapOfPrefix k` applied to the full output `P.eval x` recovers `mapAt k x`. -/
theorem SupportedOn.mapOfPrefix_eval {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x y : ι → F) : P.mapOfPrefix k (P.eval x) y = P.mapAt k x y := by
  rw [← eval_truncate_of_ge (Nat.le_max_left ℓ k)]
  exact hP.mapOfPrefix_eval_truncate_of_le (Nat.le_max_right ℓ k) x y

/-! ## Prefix supports and conditional linearity -/

/-- The union of the first `k` stage factor subspaces along the run of `P` on `x`. -/
@[expose] def prefixSupport (P : CLFun F ι ℓ) (k : ℕ) (x : ι → F) : Finset ι :=
  (Finset.range k).biUnion fun j => P.factorAt j x

/-- The union of the first `k` stage factor subspaces recovered from a prefix vector `u`. -/
@[expose] def prefixSupportOfPrefix (P : CLFun F ι ℓ) (k : ℕ) (u : ι → F) : Finset ι :=
  (Finset.range k).biUnion fun j => P.factorOfPrefix j u

/-- The 0-stage prefix support is empty. -/
@[simp, scoped grind =]
theorem prefixSupport_zero (P : CLFun F ι ℓ) (x : ι → F) : P.prefixSupport 0 x = ∅ := by
  simp [prefixSupport]

/-- The `(k + 1)`-stage prefix support adjoins `factorAt k x`. -/
theorem prefixSupport_succ (P : CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    P.prefixSupport (k + 1) x = P.prefixSupport k x ∪ P.factorAt k x := by
  simp [prefixSupport, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

/-- `prefixSupport` of `cons` at `k + 1` is `S ∪ prefixSupport` of the continuation. -/
theorem prefixSupport_cons_succ {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    (cons S L₁ next).prefixSupport (k + 1) x =
      S ∪ (next (L₁ x)).prefixSupport k (regComplProj S x) := by
  unfold prefixSupport
  rw [biUnion_range_succ]
  rfl

/-- `prefixSupportOfPrefix k` applied to `(P.truncate k).eval x` equals `prefixSupport k x`. -/
theorem SupportedOn.prefixSupportOfPrefix_eval_truncate {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (x : ι → F) :
    P.prefixSupportOfPrefix k ((P.truncate k).eval x) = P.prefixSupport k x := by
  refine Finset.biUnion_congr rfl fun j hj => ?_
  exact hP.factorOfPrefix_eval_truncate_of_le (Nat.le_of_lt (Finset.mem_range.mp hj)) x

/-- Projecting `P.eval x` onto `prefixSupport P k x` recovers the `k`-th marginal
`(P.truncate k).eval x`. -/
theorem SupportedOn.regProj_prefixSupport_eval {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (x : ι → F) :
    regProj (P.prefixSupport k x) (P.eval x) = (P.truncate k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdisj : Disjoint (P.prefixSupport k x) (P.factorAt k x) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi1
      exact Finset.disjoint_left.mp
        (hP.disjoint_factorAt (Nat.ne_of_lt (Finset.mem_range.mp hj)) x) hij hi2
    rw [prefixSupport_succ, regProj_union_of_disjoint hdisj, ih,
      hP.regProj_factorAt_eval k x, hP.eval_truncate_succ]

/-- Two inputs agreeing on `prefixSupport P k x` produce the exact same `k`-th marginal. -/
theorem eval_truncate_eq_of_eq_on_prefixSupport (P : CLFun F ι ℓ) (k : ℕ) {x y : ι → F}
    (hxy : ∀ i ∈ P.prefixSupport k x, x i = y i) :
    (P.truncate k).eval y = (P.truncate k).eval x := by
  induction k generalizing ℓ P x y with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero => simp
    | cons S L₁ next =>
      rw [prefixSupport_cons_succ] at hxy
      have hL : L₁ y = L₁ x :=
        L₁.apply_eq_of_eq_on fun i hi => (hxy i (Finset.mem_union_left _ hi)).symm
      simp only [truncate_succ_cons, eval_cons, hL]
      congr 1
      refine ih (next (L₁ x)) fun i hi => ?_
      by_cases hiS : i ∈ S
      · simp [hiS]
      · simp [hiS, hxy i (Finset.mem_union_right _ hi)]

/-- **Conditional linearity (JNVWY2020, §4.1)**: adding a perturbation `z` supported outside
`prefixSupport P k x` leaves the `k`-th marginal invariant and shifts the `(k + 1)`-th marginal
linearly by `P.mapOfPrefix k ((P.truncate k).eval x) z`. -/
theorem SupportedOn.eval_truncate_succ_add_of_regProj_prefixSupport_eq_zero
    {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T) (k : ℕ) {x z : ι → F}
    (hz : regProj (P.prefixSupport k x) z = 0) :
    (P.truncate (k + 1)).eval (x + z) =
      (P.truncate (k + 1)).eval x + P.mapOfPrefix k ((P.truncate k).eval x) z := by
  have hxy : ∀ i ∈ P.prefixSupport k x, x i = (x + z) i := by
    intro i hi
    have hzi : z i = 0 := by
      have := congrFun hz i
      simpa [hi] using this
    simp [hzi]
  have hpre : (P.truncate k).eval (x + z) = (P.truncate k).eval x :=
    P.eval_truncate_eq_of_eq_on_prefixSupport k hxy
  rw [hP.eval_truncate_succ k (x + z), hP.eval_truncate_succ k x, hpre,
    ← hP.mapOfPrefix_eval_truncate k (x + z), hpre,
    ← hP.mapOfPrefix_eval_truncate k x, RegLinear.map_add, add_assoc]

/-! ### Concrete structure witness -/

section Witness

private def twoStageWitness : CLFun (ZMod 2) (Fin 2) 2 :=
  .cons {0} (RegLinear.id {0}) fun v =>
    .cons {1} (if v 0 = 1 then RegLinear.id {1} else 0) fun _ => .zero

private example :
    let e₀ : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0
    let e₁ : Fin 2 → ZMod 2 := fun i => if i = 1 then 1 else 0
    twoStageWitness.factorOfPrefix 1 e₀ = {1} ∧
      twoStageWitness.mapOfPrefix 1 e₀ e₁ = e₁ ∧
      twoStageWitness.mapOfPrefix 1 0 e₁ = 0 := by
  intro e₀ e₁
  refine ⟨rfl, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [twoStageWitness, e₀, e₁]
  · ext i
    fin_cases i <;> simp [twoStageWitness, e₁]

end Witness

end Cslib.PCP.CL.CLFun
