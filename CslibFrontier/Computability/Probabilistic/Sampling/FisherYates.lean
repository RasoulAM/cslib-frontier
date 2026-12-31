/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Exact Fisher–Yates Uniform Permutation Batch Sampler

This module implements a strict probabilistic polynomial-time (`Cslib.Probability.IsPPTOn`)
`4 * n + 4`-step Fisher–Yates rejection batch `fyBatch n i perm` and proves:

1. **Exact uniformity target** (`fisherYatesTarget_zero`): running Fisher–Yates from `(0, 1)`
   yields `PMF.uniformOfFintype (Equiv.Perm (Fin n))`.
2. **Support preservation** (`fyBatch_support`): every supported output of `fyBatch n i
   (permOfEquiv π)` is a valid permutation state `(i', permOfEquiv π')` with `i' ≤ n`.
3. **Exact harmonicity** (`fyBatch_harmonic`): `fisherYatesTarget n` is harmonic under `fyBatch n`,
   so repeating `fyBatch` in a Las Vegas loop preserves exact uniformity without bias.
4. **Constant-probability completion** (`fyBatch_retry_le_half`): from any partial state `i ≤ n`,
   a single `4 * n + 4`-step batch fails to complete (`i' < n`) with probability at most `1 / 2`
   (proved via the potential function $\Phi(i) = 2^{n - i} \cdot \mathbf{1}_{i < n}$).
5. **Strict PPT certificate** (`isPPTOn_fyBatch`): `fyBatch` is realized in strict probabilistic
   polynomial time on native multi-tape fair-coin Turing machines.

## Main definitions

* `Cslib.Probability.permOfEquiv`: list representation `List.ofFn (fun u => (π u).val)` of
  `π : Equiv.Perm (Fin n)`.
* `Cslib.Probability.listSwap`: computable index swap on `List ℕ`.
* `Cslib.Probability.encPermList`: list of unary-encoded natural numbers.
* `Cslib.Probability.fisherYatesTarget`: exact Fisher–Yates continuation distribution.
* `Cslib.Probability.fyBatch`: `4 * n + 4`-step strict-PPT Fisher–Yates batch.
* `Cslib.Probability.samplePermList`: iterated `Option (List ℕ)` strict-PPT uniform permutation
  sampler (`some` completed permutation, or `none` on incomplete exhaustion).

## Main results

* `Cslib.Probability.fisherYatesTarget_zero`: exact uniformity on `Equiv.Perm (Fin n)`.
* `Cslib.Probability.fyBatch_support`: preservation of valid permutation states
  `(i, permOfEquiv π)`.
* `Cslib.Probability.fyBatch_harmonic`: harmonicity of `fisherYatesTarget` under `fyBatch`.
* `Cslib.Probability.fyBatch_retry_le_half`: probability of `i' < n` is at most `2⁻¹`.
* `Cslib.Probability.isPPTOn_fyBatch`: `IsPPTOn` certificate for `fyBatch`.
* `Cslib.Probability.samplePermList_zero_of_pos`,
  `Cslib.Probability.mem_support_samplePermList`,
  `Cslib.Probability.closeTo_samplePermList_uniform`,
  `Cslib.Probability.eval_samplePermList_none_le`,
  `Cslib.Probability.eval_samplePermList_some_le`,
  `Cslib.Probability.isPPTOn_samplePermList`: zero-fuel, support, `(2⁻¹) ^ fuel` closeness and
  failure, `(n!)⁻¹` pointwise cap, and `IsPPTOn` certificate for `samplePermList`.
-/

public section

namespace Cslib.Probability

open Cslib Cslib.OracleComp Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. List representation of permutations and computable swaps -/

/-- List representation of `π : Equiv.Perm (Fin n)` as `[π(0), π(1), ..., π(n - 1)]`. -/
@[expose] def permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun u : Fin n => (π u).val

/-- `permOfEquiv` has length `n`. -/
@[simp] theorem length_permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permOfEquiv π).length = n := by
  simp [permOfEquiv]

/-- `permOfEquiv 1 = List.range n`. -/
theorem permOfEquiv_one (n : ℕ) : permOfEquiv (1 : Equiv.Perm (Fin n)) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp [permOfEquiv]

/-- `permOfEquiv` is injective on `Equiv.Perm (Fin n)`. -/
theorem permOfEquiv_injective (n : ℕ) : Function.Injective (@permOfEquiv n) := by
  intro π₁ π₂ h
  ext u
  have hget : (permOfEquiv π₁)[u.val]'(by simp [u.isLt]) =
    (permOfEquiv π₂)[u.val]'(by simp [u.isLt]) := by
    simp [h]
  simpa [permOfEquiv] using hget

/-- Swap positions `i` and `j` of a list `l : List ℕ`. -/
@[expose] def listSwap (l : List ℕ) (i j : ℕ) : List ℕ :=
  (List.range l.length).map fun k =>
    if decide (k = i) then (l[j]?).getD 0
    else if decide (k = j) then (l[i]?).getD 0
    else (l[k]?).getD 0

/-- `listSwap` preserves list length. -/
@[simp] theorem length_listSwap (l : List ℕ) (i j : ℕ) : (listSwap l i j).length = l.length := by
  simp [listSwap]

/-- `listSwap` on `permOfEquiv π` corresponds to right multiplication by `Equiv.swap i j`. -/
theorem listSwap_permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    listSwap (permOfEquiv π) i.val j.val = permOfEquiv (π * Equiv.swap i j) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [length_listSwap, length_permOfEquiv] at hk1
    simp only [listSwap, List.getElem_map, List.getElem_range, permOfEquiv, List.getElem_ofFn,
      List.getElem?_ofFn, i.isLt, j.isLt, hk1, ↓reduceDIte, Option.getD_some, Equiv.Perm.mul_apply]
    by_cases hki : k = i.val
    · subst hki
      simp [Equiv.swap_apply_left]
    · by_cases hkj : k = j.val
      · subst hkj
        simp [hki, Equiv.swap_apply_right]
      · have hui : (⟨k, hk1⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
        have huj : (⟨k, hk1⟩ : Fin n) ≠ j := fun h => hkj (congrArg Fin.val h)
        simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hui huj]

/-! ### 2. Exact Fisher–Yates continuation target and uniformity -/

/-- Exact Fisher–Yates continuation distribution from position `i` and current permutation `π`. -/
noncomputable def fisherYatesTarget (n : ℕ) :
    ℕ → Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))
  | i, π =>
    if hi : i < n then
      have : Nonempty (Fin (n - i)) := ⟨⟨0, by omega⟩⟩
      (PMF.uniformOfFintype (Fin (n - i))).bind fun j =>
        fisherYatesTarget n (i + 1) (π * Equiv.swap ⟨i, hi⟩ ⟨i + j.val, by omega⟩)
    else
      PMF.pure π
termination_by i _ => n - i

/-- Evaluation of `fisherYatesTarget` at `i < n`. -/
theorem fisherYatesTarget_of_lt {n i : ℕ} (hi : i < n) (π : Equiv.Perm (Fin n))
    [Nonempty (Fin (n - i))] :
    fisherYatesTarget n i π =
      (PMF.uniformOfFintype (Fin (n - i))).bind fun j =>
        fisherYatesTarget n (i + 1) (π * Equiv.swap ⟨i, hi⟩ ⟨i + j.val, by omega⟩) := by
  rw [fisherYatesTarget]
  simp [hi]

/-- Evaluation of `fisherYatesTarget` at `n ≤ i`. -/
theorem fisherYatesTarget_of_ge {n i : ℕ} (hi : n ≤ i) (π : Equiv.Perm (Fin n)) :
    fisherYatesTarget n i π = PMF.pure π := by
  rw [fisherYatesTarget]
  simp [Nat.not_lt.mpr hi]

/-- Explicit coset formula: `fisherYatesTarget n i π` puts mass `((n - i)!)⁻¹` on every
permutation `τ` agreeing with `π` on `{u : Fin n | u.1 < i}`, and `0` elsewhere. -/
private theorem fisherYatesTarget_apply {n i : ℕ} (π τ : Equiv.Perm (Fin n)) :
    fisherYatesTarget n i π τ =
      if ∀ u : Fin n, u.val < i → τ u = π u then ((Nat.factorial (n - i) : ℝ≥0∞))⁻¹ else 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = n - i := ⟨n - i, rfl⟩
  induction d generalizing i π with
  | zero =>
    have hge : n ≤ i := by omega
    rw [fisherYatesTarget_of_ge hge, PMF.pure_apply, ← hd, Nat.factorial_zero, Nat.cast_one,
      inv_one]
    have hiff : (τ = π) ↔ ∀ u : Fin n, u.val < i → τ u = π u :=
      ⟨fun h _ _ => h ▸ rfl, fun h => Equiv.ext fun u => h u (lt_of_lt_of_le u.isLt hge)⟩
    simp [hiff]
  | succ d ih =>
    have hilt : i < n := by omega
    have : Nonempty (Fin (n - i)) := ⟨⟨0, by omega⟩⟩
    rw [fisherYatesTarget_of_lt hilt, PMF.bind_apply, tsum_fintype]
    have hswap_lt (j : Fin (n - i)) (u : Fin n) (hu : u.val < i) :
        (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j.val, by omega⟩ : Fin n)) u = π u := by
      have hu1 : u ≠ ⟨i, hilt⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hu2 : u ≠ ⟨i + j.val, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
    have hcond (j : Fin (n - i)) :
        (∀ u : Fin n, u.val < i + 1 →
            τ u = (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j.val, by omega⟩ : Fin n)) u) ↔
          (∀ u : Fin n, u.val < i → τ u = π u) ∧
            τ ⟨i, hilt⟩ = π ⟨i + j.val, by omega⟩ := by
      constructor
      · intro h
        refine ⟨fun u hu => by simpa [hswap_lt j u hu] using h u (Nat.lt_succ_of_lt hu), ?_⟩
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using h ⟨i, hilt⟩ (Nat.lt_succ_self i)
      · rintro ⟨hprev, hi_eq⟩ u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
        · rw [hswap_lt j u hlt, hprev u hlt]
        · have : u = ⟨i, hilt⟩ := Fin.ext heq
          subst this
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hi_eq]
    simp_rw [ih (i := i + 1) _ (by omega), PMF.uniformOfFintype_apply, Fintype.card_fin, hcond]
    by_cases hagree : ∀ u : Fin n, u.val < i → τ u = π u
    · let w : Fin n := π.symm (τ ⟨i, hilt⟩)
      have hw_ge : i ≤ w.val := by
        by_contra hlt
        have h3 : w = ⟨i, hilt⟩ := τ.injective ((hagree w (by omega)).trans (π.apply_symm_apply _))
        have := congrArg Fin.val h3
        dsimp at this
        omega
      let j₀ : Fin (n - i) := ⟨w.val - i, by omega⟩
      have hjeq (j : Fin (n - i)) : (τ ⟨i, hilt⟩ = π ⟨i + j.val, by omega⟩) ↔ j = j₀ := by
        rw [← Equiv.symm_apply_eq π]
        refine ⟨fun h => Fin.ext ?_, fun h => ?_⟩
        · have := congrArg Fin.val h
          dsimp [j₀, w] at *
          omega
        · subst h
          exact Fin.ext (by dsimp [j₀, w]; omega)
      simp only [eq_true hagree, true_and, ↓reduceIte, hjeq, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
      have hfac : (n - i).factorial = (n - i) * (n - (i + 1)).factorial := by
        rw [Nat.sub_add_eq, ← Nat.mul_factorial_pred (by omega)]
      rw [hfac, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast (by omega : n - i ≠ 0)))
        (Or.inl (ENNReal.natCast_ne_top _))]
    · simp [hagree]

/-- **Exact uniformity of Fisher–Yates**: `fisherYatesTarget n 0 1` is the uniform distribution on
`Equiv.Perm (Fin n)`. -/
theorem fisherYatesTarget_zero (n : ℕ) :
    fisherYatesTarget n 0 1 = PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
  ext τ
  rw [fisherYatesTarget_apply, PMF.uniformOfFintype_apply,
    Fintype.card_perm, Fintype.card_fin, Nat.sub_zero]
  simp

/-! ### 3. The `4 * n + 4`-step strict-PPT Fisher–Yates batch -/

/-- State of the deterministic `4 * n + 4`-step Fisher–Yates batch fold: current position `step`,
current permutation list `perm`, and remaining random coins `coins`. -/
private structure FYBatchState where
  /-- Current Fisher–Yates index `0 ≤ step ≤ n`. -/
  step : ℕ
  /-- Current permutation list of length `n`. -/
  perm : List ℕ
  /-- Remaining unused random coin bits. -/
  coins : List Bool
  deriving DecidableEq

/-- List of unary-encoded natural numbers (representing a permutation of `Fin n`). -/
abbrev encPermList : List ℕ ↪ List Bool := encList encUnary

/-- Framing of `FYBatchState`. -/
private enc_structure encFYBatchState : FYBatchState where
  step : encUnary, perm : encPermList, coins : encBits

/-- One deterministic sub-step consuming `w` random bits from `st.coins` to attempt position
`st.step` of Fisher–Yates on length `n`. -/
private def fyBatchStep (n w : ℕ) (st : FYBatchState) : FYBatchState :=
  let chunk := st.coins.take w
  let rest := st.coins.drop w
  if decide (st.step < n) then
    let rem := n - st.step
    let wi := Nat.log 2 rem + 1
    let j := Cslib.BitString.boundedBinaryValue rem (chunk.take wi)
    if decide (j < rem) then
      ⟨st.step + 1, listSwap st.perm st.step (st.step + j), rest⟩
    else
      ⟨st.step, st.perm, rest⟩
  else
    ⟨st.step, st.perm, rest⟩

/-- Run `k` sub-steps of `fyBatchStep n (Nat.log 2 n + 1)` on supplied random coins. -/
private def fyBatchRun (n k i : ℕ) (perm : List ℕ) (coins : List Bool) : ℕ × List ℕ :=
  let res := (fyBatchStep n (Nat.log 2 n + 1))^[k] ⟨i, perm, coins⟩
  (res.step, res.perm)

/-- The `4 * n + 4`-step probabilistic Fisher–Yates batch sampler. -/
noncomputable def fyBatch (n i : ℕ) (perm : List ℕ) : ProbComp (ℕ × List ℕ) :=
  (fun coins => fyBatchRun n (4 * n + 4) i perm coins) <$>
    Cslib.BitString.sampleList ((4 * n + 4) * (Nat.log 2 n + 1))

/-- Single-step exact Fisher–Yates rejection kernel. -/
private noncomputable def fyOneStep (n : ℕ) (st : ℕ × List ℕ) : PMF (ℕ × List ℕ) :=
  if st.1 < n then
    (ProbComp.eval (ProbComp.sampleBoundedIndex (n - st.1))).map fun j =>
      if j < n - st.1 then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st
  else
    PMF.pure st

/-- `k`-fold Markov iterate of `fyOneStep n`. -/
private noncomputable def fyIter (n : ℕ) : ℕ → ℕ × List ℕ → PMF (ℕ × List ℕ)
  | 0, st => PMF.pure st
  | k + 1, st => (fyOneStep n st).bind (fyIter n k)

private theorem eval_fyBatchRun_eq_fyIter (n k i : ℕ) (perm : List ℕ) :
    (Cslib.BitString.uniformList (k * (Nat.log 2 n + 1))).map (fyBatchRun n k i perm) =
      fyIter n k (i, perm) := by
  set w := Nat.log 2 n + 1 with hw
  induction k generalizing i perm with
  | zero =>
    rw [fyIter]
    exact PMF.map_const _ (i, perm)
  | succ k ih =>
    let stepPair (chunk : List Bool) : ℕ × List ℕ :=
      if i < n then
        let rem := n - i
        let j := Cslib.BitString.boundedBinaryValue rem (chunk.take (Nat.log 2 rem + 1))
        if j < rem then (i + 1, listSwap perm i (i + j)) else (i, perm)
      else (i, perm)
    have hsplit (coins : List Bool) :
        fyBatchRun n (k + 1) i perm coins =
          fyBatchRun n k (stepPair (coins.take w)).1 (stepPair (coins.take w)).2
            (coins.drop w) := by
      dsimp only [fyBatchRun]
      rw [Function.iterate_succ_apply, ← hw]
      dsimp only [fyBatchStep, stepPair]
      by_cases hi : i < n
      · simp only [hi, decide_true, ↓reduceIte, decide_eq_true_eq]
        split_ifs <;> rfl
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmap :
        (Cslib.BitString.uniformList ((k + 1) * w)).map (fyBatchRun n (k + 1) i perm) =
          (Cslib.BitString.uniformList w).bind fun chunk => fyIter n k (stepPair chunk) := by
      rw [show (k + 1) * w = w + k * w by ring, PMF.map]
      simp_rw [Function.comp_def, hsplit]
      rw [Cslib.BitString.uniformList_bind_split w (k * w)
        (fun chunk rest => PMF.pure (fyBatchRun n k (stepPair chunk).1 (stepPair chunk).2 rest))]
      exact congrArg (PMF.bind _) (funext fun chunk => ih _ _)
    rw [hmap, fyIter, fyOneStep]
    by_cases hi : i < n
    · simp only [hi, ↓reduceIte, stepPair, PMF.bind_map]
      have hwi_le : Nat.log 2 (n - i) + 1 ≤ w :=
        Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le n i)) 1
      have hlaw : ProbComp.eval (ProbComp.sampleBoundedIndex (n - i)) =
          (Cslib.BitString.uniformList w).map
            (fun chunk => Cslib.BitString.boundedBinaryValue (n - i)
              (chunk.take (Nat.log 2 (n - i) + 1))) := by
        rw [ProbComp.sampleBoundedIndex, ProbComp.eval_map, Cslib.BitString.eval_sampleList,
          ← Cslib.BitString.uniformList_take hwi_le, PMF.map_comp]
        rfl
      rw [hlaw, PMF.bind_map]
      rfl
    · simp only [hi, ↓reduceIte, stepPair, PMF.pure_bind, PMF.bind_const]

/-- Exact law of `fyBatch` equals `4 * n + 4` iterations of `fyOneStep n`. -/
private theorem eval_fyBatch_eq_fyIter (n i : ℕ) (perm : List ℕ) :
    ProbComp.eval (fyBatch n i perm) = fyIter n (4 * n + 4) (i, perm) := by
  rw [fyBatch, ProbComp.eval_map, Cslib.BitString.eval_sampleList]
  exact eval_fyBatchRun_eq_fyIter n (4 * n + 4) i perm

/-! ### 4. Support invariant, harmonicity, and retry-probability bound `≤ 1 / 2` -/

/-- Lift `fisherYatesTarget` to states `(i, permOfEquiv π)`. -/
private theorem fyOneStep_support {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (fyOneStep n (i, permOfEquiv π)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  intro st' hst'
  rw [fyOneStep] at hst'
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, PMF.mem_support_map_iff] at hst'
    obtain ⟨j, _, rfl⟩ := hst'
    by_cases hj : j < n - i
    · simp only [hj, ↓reduceIte]
      refine ⟨i + 1, π * Equiv.swap ⟨i, hlt⟩ ⟨i + j, by omega⟩, by omega, ?_⟩
      rw [← listSwap_permOfEquiv]
    · simp only [hj, ↓reduceIte]
      exact ⟨i, π, hi, rfl⟩
  · simp only [hlt, ↓reduceIte, PMF.mem_support_pure_iff] at hst'
    subst hst'
    exact ⟨i, π, hi, rfl⟩

/-- `fyIter` preserves valid permutation states `(i, permOfEquiv π)` with `i ≤ n`. -/
private theorem fyIter_support {n k i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (fyIter n k (i, permOfEquiv π)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  induction k generalizing i π with
  | zero =>
    intro st' hst'
    rw [fyIter, PMF.mem_support_pure_iff] at hst'
    exact ⟨i, π, hi, hst'⟩
  | succ k ih =>
    intro st' hst'
    rw [fyIter, PMF.mem_support_bind_iff] at hst'
    obtain ⟨mid, hmid, hst'⟩ := hst'
    obtain ⟨i₁, π₁, hi₁, rfl⟩ := fyOneStep_support hi π mid hmid
    exact ih hi₁ π₁ st' hst'

/-- **`fyBatch` support invariant**: applying `fyBatch n` to a valid state `(i, permOfEquiv π)`
with `i ≤ n` only produces valid states `(i', permOfEquiv π')` with `i' ≤ n`. -/
theorem fyBatch_support {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (ProbComp.eval (fyBatch n i (permOfEquiv π))).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  rw [eval_fyBatch_eq_fyIter]
  exact fyIter_support hi π

/-- Split a `tsum` weighted by `ProbComp.sampleBoundedIndex m` into the `m` accepted indices
and the rejection sentinel `m`, using `BoundedUniform` support and mass lemmas. -/
private theorem tsum_sampleBoundedIndex_mul (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' j, ProbComp.eval (ProbComp.sampleBoundedIndex m) j * f j =
      (dyadicSize m : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.range m, f j) +
        (ProbComp.intervalFailure m : ℝ≥0∞) * f m := by
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun j hj => by
    have hgt : m < j := by simp only [Finset.mem_range] at hj; omega
    have hz : ProbComp.eval (ProbComp.sampleBoundedIndex m) j = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
        (not_le_of_gt hgt) (ProbComp.le_bound_of_mem_support_sampleBoundedIndex hm)
    rw [hz, zero_mul]]
  rw [Finset.sum_range_succ, ProbComp.eval_sampleBoundedIndex_sentinel, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ProbComp.eval_sampleBoundedIndex_lt m j (Finset.mem_range.mp hj)]

private theorem div_dyadicSize_add_intervalFailure (m : ℕ) :
    (m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞) + (ProbComp.intervalFailure m : ℝ≥0∞) = 1 := by
  have hpos : (dyadicSize m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (dyadicSize_pos m).ne'
  have htop : (dyadicSize m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hfail : (ProbComp.intervalFailure m : ℝ≥0∞) =
      ((dyadicSize m - m : ℕ) : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞) := by
    have hD_nn : (dyadicSize m : NNReal) ≠ 0 := by exact_mod_cast (dyadicSize_pos m).ne'
    simp [ProbComp.intervalFailure, ENNReal.coe_div hD_nn]
  rw [hfail, ← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le (lt_dyadicSize m).le,
    ENNReal.div_self hpos htop]

/-- Exact harmonicity of `fisherYatesTarget` under one step `fyOneStep n`. -/
private theorem fyOneStep_harmonic {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n))
    (target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)))
    (htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ) :
    (fyOneStep n (i, permOfEquiv π)).bind target = fisherYatesTarget n i π := by
  rw [fyOneStep]
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, PMF.bind_map]
    set m := n - i
    have hm_pos : 0 < m := by omega
    ext τ
    rw [PMF.bind_apply]
    simp only [Function.comp_def]
    rw [tsum_sampleBoundedIndex_mul]
    simp only [lt_irrefl, ↓reduceIte, htarget i π hi]
    have hsum_lt :
        (dyadicSize m : ℝ≥0∞)⁻¹ *
          (∑ j ∈ Finset.range m,
            target (if j < m then (i + 1, listSwap (permOfEquiv π) i (i + j))
              else (i, permOfEquiv π)) τ) =
        ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * fisherYatesTarget n i π τ := by
      have h1 :
          ∑ j ∈ Finset.range m,
            target (if j < m then (i + 1, listSwap (permOfEquiv π) i (i + j))
              else (i, permOfEquiv π)) τ =
          ∑ j : Fin m,
            fisherYatesTarget n (i + 1) (π * Equiv.swap ⟨i, hlt⟩ ⟨i + j.val, by omega⟩) τ := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [j.isLt, ↓reduceIte]
        have hsw := listSwap_permOfEquiv π ⟨i, hlt⟩ ⟨i + j.val, by omega⟩
        rw [hsw, htarget (i + 1) _ (by omega)]
      have : Nonempty (Fin (n - i)) := ⟨⟨0, by omega⟩⟩
      rw [h1, fisherYatesTarget_of_lt hlt, ENNReal.div_eq_inv_mul,
        mul_assoc (dyadicSize m : ℝ≥0∞)⁻¹,
        show (m : ℝ≥0∞) = (Fintype.card (Fin (n - i)) : ℝ≥0∞) by rw [Fintype.card_fin],
        Cslib.Probability.PMF.card_mul_uniformOfFintype_bind_apply]
    rw [hsum_lt, ← add_mul, div_dyadicSize_add_intervalFailure, one_mul]
  · simp only [hlt, ↓reduceIte, PMF.pure_bind]
    exact htarget i π hi

/-- **Harmonicity of `fisherYatesTarget` under `fyBatch`**: applying `fyBatch n` to a valid state
`(i, permOfEquiv π)` preserves the exact continuation law `fisherYatesTarget n i π`. -/
theorem fyBatch_harmonic {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n))
    (target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)))
    (htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ) :
    (ProbComp.eval (fyBatch n i (permOfEquiv π))).bind target = fisherYatesTarget n i π := by
  rw [eval_fyBatch_eq_fyIter]
  have hgen : ∀ (k j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      (fyIter n k (j, permOfEquiv σ)).bind target = fisherYatesTarget n j σ := by
    intro k
    induction k with
    | zero =>
      intro j σ hj
      rw [fyIter, PMF.pure_bind]
      exact htarget j σ hj
    | succ k ih =>
      intro j σ hj
      rw [fyIter, PMF.bind_bind]
      have hcongr :
          (fyOneStep n (j, permOfEquiv σ)).bind (fun mid => (fyIter n k mid).bind target) =
          (fyOneStep n (j, permOfEquiv σ)).bind target := by
        refine PMF.bind_congr_on_support _ _ _ fun mid hmid => ?_
        obtain ⟨j', σ', hj', rfl⟩ := fyOneStep_support hj σ mid hmid
        rw [ih j' σ' hj', htarget j' σ' hj']
      rw [hcongr]
      exact fyOneStep_harmonic hj σ target htarget
  exact hgen (4 * n + 4) i π hi

/-- Potential function $\Phi(i) = 2^{n - i}$ for $i < n$, and $0$ for $i \ge n$. -/
private noncomputable def fyPot (n i : ℕ) : ℝ≥0∞ :=
  if i < n then (2 : ℝ≥0∞) ^ (n - i) else 0

/-- One step `fyOneStep n` contracts the expected potential by at least `3 / 4`. -/
private theorem fyOneStep_pot_le (n : ℕ) (st : ℕ × List ℕ) :
    ∑' st', fyOneStep n st st' * fyPot n st'.1 ≤ (3 / 4 : ℝ≥0∞) * fyPot n st.1 := by
  rw [fyOneStep]
  by_cases hlt : st.1 < n
  · simp only [hlt, ↓reduceIte]
    set m := n - st.1
    have hm_pos : 0 < m := by omega
    rw [Cslib.Probability.PMF.tsum_map_mul, tsum_sampleBoundedIndex_mul]
    simp only [lt_irrefl, ↓reduceIte]
    have hnext_le : fyPot n (st.1 + 1) ≤ (2 : ℝ≥0∞)⁻¹ * fyPot n st.1 := by
      dsimp only [fyPot]
      by_cases hlt1 : st.1 + 1 < n
      · simp only [hlt, hlt1, ↓reduceIte]
        rw [show n - st.1 = (n - (st.1 + 1)) + 1 by omega, pow_succ', ← mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      · simp [hlt, hlt1]
    have hsum_eq :
        (dyadicSize m : ℝ≥0∞)⁻¹ *
          (∑ j ∈ Finset.range m,
            fyPot n (if j < m then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st).1) =
        ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * fyPot n (st.1 + 1) := by
      have h1 : ∀ j ∈ Finset.range m,
          fyPot n (if j < m then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st).1 =
            fyPot n (st.1 + 1) := fun j hj => by simp [Finset.mem_range.mp hj]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, ENNReal.div_eq_inv_mul]
    have hfail_le : (ProbComp.intervalFailure m : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ := by
      simpa [one_div] using ENNReal.coe_le_coe.mpr (ProbComp.intervalFailure_le_half hm_pos)
    have hcoeff :
        ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ +
          (ProbComp.intervalFailure m : ℝ≥0∞) ≤ 3 / 4 := by
      have h34 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 3 / 4 := by
        rw [show (3 / 4 : ℝ≥0∞) = (2 + 1) * (2 * 2 : ℝ≥0∞)⁻¹ by
          rw [ENNReal.div_eq_inv_mul, mul_comm]; norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          add_mul, one_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      calc ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ +
              (ProbComp.intervalFailure m : ℝ≥0∞)
          = ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞) + (ProbComp.intervalFailure m : ℝ≥0∞)) *
              (2 : ℝ≥0∞)⁻¹ + (ProbComp.intervalFailure m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
            rw [add_mul, add_assoc, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
        _ = (2 : ℝ≥0∞)⁻¹ + (ProbComp.intervalFailure m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
            rw [div_dyadicSize_add_intervalFailure, one_mul]
        _ ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by gcongr
        _ = 3 / 4 := h34
    rw [hsum_eq]
    calc _ ≤ ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * ((2 : ℝ≥0∞)⁻¹ * fyPot n st.1) +
              (ProbComp.intervalFailure m : ℝ≥0∞) * fyPot n st.1 := by gcongr
      _ = (((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ +
            (ProbComp.intervalFailure m : ℝ≥0∞)) * fyPot n st.1 := by ring
      _ ≤ (3 / 4 : ℝ≥0∞) * fyPot n st.1 := by gcongr
  · simp only [hlt, ↓reduceIte]
    rw [Cslib.Probability.PMF.tsum_pure_mul]
    simp [fyPot, hlt]

/-- **Retry probability bound**: after one `4 * n + 4`-step batch `fyBatch n i perm`, the
probability that `step' < n` is at most `2⁻¹` for every `n, i : ℕ` and `perm`. -/
theorem fyBatch_retry_le_half (n i : ℕ) (perm : List ℕ) :
    (ProbComp.eval (fyBatch n i perm)).toOuterMeasure {p : ℕ × List ℕ | p.1 < n} ≤ 2⁻¹ := by
  rw [eval_fyBatch_eq_fyIter]
  have hpot (k : ℕ) : ∀ st : ℕ × List ℕ,
      ∑' st', fyIter n k st st' * fyPot n st'.1 ≤ (3 / 4 : ℝ≥0∞) ^ k * fyPot n st.1 := by
    induction k with
    | zero =>
      intro st
      simp [fyIter]
    | succ k ih =>
      intro st
      rw [fyIter, Cslib.Probability.PMF.tsum_bind_mul]
      calc _ ≤ ∑' mid, fyOneStep n st mid * ((3 / 4 : ℝ≥0∞) ^ k * fyPot n mid.1) :=
              tsum_le_tsum fun mid => mul_le_mul_of_nonneg_left (ih mid) zero_le
        _ = (3 / 4 : ℝ≥0∞) ^ k * ∑' mid, fyOneStep n st mid * fyPot n mid.1 := by
              rw [← ENNReal.tsum_mul_left]
              exact tsum_congr fun mid => by ring
        _ ≤ (3 / 4 : ℝ≥0∞) ^ k * ((3 / 4 : ℝ≥0∞) * fyPot n st.1) := by
              gcongr
              exact fyOneStep_pot_le n st
        _ = (3 / 4 : ℝ≥0∞) ^ (k + 1) * fyPot n st.1 := by rw [pow_succ, mul_assoc]
  have hpot_init : fyPot n i ≤ (2 : ℝ≥0∞) ^ n := by
    dsimp only [fyPot]
    split_ifs
    · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Nat.sub_le n i)
    · exact zero_le
  have hmarkov :
      (fyIter n (4 * n + 4) (i, perm)).toOuterMeasure {p : ℕ × List ℕ | p.1 < n} ≤
        ∑' st', fyIter n (4 * n + 4) (i, perm) st' * fyPot n st'.1 := by
    have hsub : {p : ℕ × List ℕ | p.1 < n} ⊆ {p : ℕ × List ℕ | (1 : ℝ≥0∞) ≤ fyPot n p.1} := by
      intro p (hp : p.1 < n)
      simp only [Set.mem_ofPred_eq, fyPot, hp, ↓reduceIte]
      exact one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h1 := Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum
      (fyIter n (4 * n + 4) (i, perm)) (fun p : ℕ × List ℕ => fyPot n p.1) 1
    rw [one_mul] at h1
    exact le_trans ((fyIter n (4 * n + 4) (i, perm)).toOuterMeasure.mono hsub) h1
  have hpow4 : (3 / 4 : ℝ≥0∞) ^ 4 * 2 ≤ 1 := by
    rw [ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow, mul_assoc, ← ENNReal.div_eq_inv_mul]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  have hpow4_half : (3 / 4 : ℝ≥0∞) ^ 4 ≤ 2⁻¹ := by
    rw [← one_div]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr hpow4
  calc _ ≤ (3 / 4 : ℝ≥0∞) ^ (4 * n + 4) * fyPot n i := hmarkov.trans (hpot (4 * n + 4) (i, perm))
    _ ≤ (3 / 4 : ℝ≥0∞) ^ (4 * n + 4) * (2 : ℝ≥0∞) ^ n := by gcongr
    _ = ((3 / 4 : ℝ≥0∞) ^ 4 * 2) ^ n * (3 / 4 : ℝ≥0∞) ^ 4 := by
          rw [pow_add, pow_mul, mul_pow]
          ring
    _ ≤ 1 ^ n * (2 : ℝ≥0∞)⁻¹ := by gcongr
    _ = 2⁻¹ := by simp

/-! ### 5. Native multi-tape strict PPT certificate for `fyBatch` -/

@[local fun_prop]
private theorem computableInPolyTime_listSwap {α : Type} {encIn : α ↪ List Bool}
    {l : α → List ℕ} {i j : α → ℕ}
    (hl : ComputableInPolyTime l encIn encPermList)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => listSwap (l a) (i a) (j a)) encIn encPermList := by
  polytime [listSwap]

private theorem computableInPolyTime_fyBatchStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FYBatchState => fyBatchStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encFYBatchState) encFYBatchState := by
  polytime [fyBatchStep]

/-- Swapping two indices never increases the sum of entries (an out-of-bounds index writes `0`). -/
private theorem sum_listSwap_le (l : List ℕ) (i j : ℕ) : (listSwap l i j).sum ≤ l.sum := by
  have hsum (m : List ℕ) : m.sum = ∑ k : Fin m.length, m[k.val] := by
    rw [← List.sum_ofFn, List.ofFn_getElem]
  have hswap_eq : listSwap l i j = List.ofFn fun k : Fin l.length =>
      if k.val = i then (l[j]?).getD 0
      else if k.val = j then (l[i]?).getD 0
      else l[k.val] := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hkl : k < l.length := by simpa using hk1
      simp [listSwap, List.getElem?_eq_getElem hkl]
  rw [hswap_eq, List.sum_ofFn, hsum l]
  by_cases h : i < l.length ∧ j < l.length
  · refine le_of_eq ((Equiv.sum_comp (Equiv.swap (⟨i, h.1⟩ : Fin l.length) ⟨j, h.2⟩)
      (fun k => l[k.val])).symm.trans (Finset.sum_congr rfl fun k _ => ?_)).symm
    by_cases hki : k.val = i
    · have hk : k = ⟨i, h.1⟩ := Fin.ext hki
      subst hk
      simp [Equiv.swap_apply_left, h.2]
    · by_cases hkj : k.val = j
      · have hk : k = ⟨j, h.2⟩ := Fin.ext hkj
        subst hk
        simp [hki, Equiv.swap_apply_right, h.1]
      · have h1 : k ≠ ⟨i, h.1⟩ := Fin.ne_of_val_ne hki
        have h2 : k ≠ ⟨j, h.2⟩ := Fin.ne_of_val_ne hkj
        simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · refine Finset.sum_le_sum fun k _ => ?_
    by_cases hki : k.val = i
    · have hj : l.length ≤ j := by omega
      simp [hki, List.getElem?_eq_none hj]
    · by_cases hkj : k.val = j
      · have hi : l.length ≤ i := by omega
        simp only [ite_eq_right hki, ite_eq_left hkj, List.getElem?_eq_none hi, Option.getD_none,
          Nat.zero_le]
      · simp [hki, hkj]

private theorem length_encFYBatchState_fyBatchStep_le (n w : ℕ) (st : FYBatchState) :
    (encFYBatchState (fyBatchStep n w st)).length ≤ (encFYBatchState st).length + 2 := by
  have hswap (i j : ℕ) :
      (encPermList (listSwap st.perm i j)).length ≤ (encPermList st.perm).length := by
    simp only [encPermList, Cslib.Encoding.length_encList, encUnary_apply, List.length_replicate,
      List.map_id_fun', id_eq, length_listSwap]
    have := sum_listSwap_le st.perm i j
    omega
  dsimp only [fyBatchStep]
  split_ifs
  · have := hswap st.step (st.step +
      Cslib.BitString.boundedBinaryValue (n - st.step)
        ((st.coins.take w).take (Nat.log 2 (n - st.step) + 1)))
    enc_len [encFYBatchState_apply, List.length_drop]
  · enc_len [encFYBatchState_apply, List.length_drop]
  · enc_len [encFYBatchState_apply, List.length_drop]

/-- Parametric polynomial-time certificate for `fyBatchRun` with unary iteration count `k`.
Keeping `k` as a unary input prevents `Function.iterate` from reducing a constant `+ 4` during
kernel definitional equality checks. -/
@[local fun_prop]
private theorem computableInPolyTime_fyBatchRun {α : Type} {encIn : α ↪ List Bool}
    {n k i : α → ℕ} {perm : α → List ℕ} {coins : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hperm : ComputableInPolyTime perm encIn encPermList)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => fyBatchRun (n x) (k x) (i x) (perm x) (coins x))
      encIn (encProd encUnary encPermList) := by
  have hiter : ComputableInPolyTime
      (fun x => (fyBatchStep (n x) (Nat.log 2 (n x) + 1))^[k x] ⟨i x, perm x, coins x⟩)
      encIn encFYBatchState := by
    refine ComputableInPolyTime.iterateWith_of_bounded_growth
      (par := fun x => (n x, Nat.log 2 (n x) + 1))
      (step := fun p : ℕ × ℕ => fyBatchStep p.1 p.2)
      ?_ hk ?_ computableInPolyTime_fyBatchStep
      (.const 2) (fun _ st => length_encFYBatchState_fyBatchStep_le _ _ st)
    · polytime
    · polytime
  unfold fyBatchRun
  polytime

/-- **Strict PPT certificate for `fyBatch`**: sampling the `4 * n + 4`-step Fisher–Yates batch on
inputs `(n, i, perm)` is `IsPPTOn`. -/
theorem isPPTOn_fyBatch :
    IsPPTOn (encProd encUnary (encProd encUnary encPermList)) (encProd encUnary encPermList)
      (fun q : ℕ × ℕ × List ℕ => fyBatch q.1 q.2.1 q.2.2) := by
  unfold fyBatch
  refine IsPPTOn.of_seeded
    (count := fun q : ℕ × ℕ × List ℕ => (4 * q.1 + 4) * (Nat.log 2 q.1 + 1))
    (f := fun x : (ℕ × ℕ × List ℕ) × List Bool =>
      fyBatchRun x.1.1 (4 * x.1.1 + 4) x.1.2.1 x.1.2.2 x.2) ?_ ?_
  · polytime
  · polytime

/-! ### 4. Iterated `Option (List ℕ)` strict-PPT permutation sampler (`samplePermList`) -/

section SamplePermList

/-- Decode a list of natural numbers as a permutation in `Equiv.Perm (Fin n)` via
`permOfEquiv`, falling back to `1` if `l` is not a valid `permOfEquiv` image. -/
private noncomputable def permFromList (n : ℕ) (l : List ℕ) : Equiv.Perm (Fin n) :=
  letI := Classical.propDecidable
  Function.extend (permOfEquiv (n := n)) id (fun _ => 1) l

private theorem permFromList_permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permFromList n (permOfEquiv π) = π := by
  classical
  exact (permOfEquiv_injective n).extend_apply id (fun _ => 1) π

private noncomputable def fyLoopStep (n : ℕ) (st : ℕ × List ℕ) : ProbComp (ℕ × List ℕ) :=
  if st.1 < n then fyBatch n st.1 st.2 else pure st

private noncomputable def samplePermState (n fuel : ℕ) : ProbComp (ℕ × List ℕ) :=
  OracleComp.iterate fuel (fyLoopStep n) (0, List.range n)

/-- Strict-PPT uniform permutation-list sampler in `Option (List ℕ)`: iterates `fyBatch` for
`fuel` batches and returns `some st.2` only when Fisher-Yates reaches step `n` (`st.1 == n`), or
`none` on incomplete exhaustion (never falling back to `List.range n` or emitting a partial
shuffle). -/
noncomputable def samplePermList (n fuel : ℕ) : ProbComp (Option (List ℕ)) :=
  (fun st => if st.1 == n then some st.2 else none) <$> samplePermState n fuel

/-- For `n > 0` and zero retry fuel, `samplePermList n 0` deterministically returns `none` rather
than falling back to the unshuffled identity list `List.range n`. -/
theorem samplePermList_zero_of_pos {n : ℕ} (hn : 0 < n) :
    ProbComp.eval (samplePermList n 0) = PMF.pure none := by
  simp [samplePermList, samplePermState, Nat.ne_of_lt hn]

private theorem fyLoopStep_support {n : ℕ} {i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (ProbComp.eval (fyLoopStep n (i, permOfEquiv π))).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  intro st' hst'
  unfold fyLoopStep at hst'
  split_ifs at hst'
  · exact fyBatch_support hi π st' hst'
  · exact ⟨i, π, hi, by simpa using hst'⟩

private theorem samplePermState_support (n fuel : ℕ) :
    ∀ st' ∈ (ProbComp.eval (samplePermState n fuel)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') :=
  ProbComp.iterate_invariant fuel (fyLoopStep n) (0, List.range n)
    (fun _ st => ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st = (i', permOfEquiv π'))
    ⟨0, 1, Nat.zero_le n, by rw [permOfEquiv_one]⟩
    fun _ _ _ ⟨i, π, hi, hst⟩ next hnext => fyLoopStep_support hi π next (hst ▸ hnext)

/-- Every accepted output `some perm` of `samplePermList n fuel` represents an
`Equiv.Perm (Fin n)`. -/
theorem mem_support_samplePermList {n fuel : ℕ} {perm : List ℕ}
    (hp : some perm ∈ (ProbComp.eval (samplePermList n fuel)).support) :
    ∃ π : Equiv.Perm (Fin n), perm = permOfEquiv π := by
  obtain ⟨st, hst, hcond⟩ := (PMF.mem_support_map_iff ..).mp (ProbComp.eval_map .. ▸ hp)
  obtain ⟨i, π, _, rfl⟩ := samplePermState_support n fuel st hst
  split_ifs at hcond
  cases hcond
  exact ⟨π, rfl⟩

private theorem toOuterMeasure_samplePermState_lt_le (n fuel : ℕ) :
    (ProbComp.eval (samplePermState n fuel)).toOuterMeasure {p | p.1 < n} ≤
      (2⁻¹ : ℝ≥0∞) ^ fuel := by
  induction fuel with
  | zero => simpa using PMF.toOuterMeasure_le_one _ _
  | succ fuel ih =>
    rw [samplePermState, OracleComp.iterate_succ, ProbComp.eval_bind, pow_succ]
    refine PMF.toOuterMeasure_bind_le_mul_ennreal
      (ProbComp.eval (samplePermState n fuel)) (fun st => ProbComp.eval (fyLoopStep n st))
      {p | p.1 < n} {p | p.1 < n} ih
      (fun st _ hlt => by
        simpa [fyLoopStep, show st.1 < n from hlt] using fyBatch_retry_le_half n st.1 st.2)
      (fun st _ hge => by
        simp [fyLoopStep, show ¬ st.1 < n from hge, PMF.toOuterMeasure_pure_apply])

private theorem samplePermState_bind_fisherYatesTarget (n fuel : ℕ) :
    (ProbComp.eval (samplePermState n fuel)).bind
        (fun st => fisherYatesTarget n st.1 (permFromList n st.2)) =
      PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
  induction fuel with
  | zero => simp [samplePermState, ← permOfEquiv_one n, fisherYatesTarget_zero,
      permFromList_permOfEquiv]
  | succ fuel ih =>
    rw [samplePermState, OracleComp.iterate_succ, ProbComp.eval_bind, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans ih
    obtain ⟨i, π, hi, rfl⟩ := samplePermState_support n fuel st hst
    simp only [fyLoopStep]
    split_ifs with hlt
    · simpa [permFromList_permOfEquiv] using fyBatch_harmonic hi π _ fun _ _ _ => by
        simp [permFromList_permOfEquiv]
    · simp

/-- **Exponential closeness of `samplePermList` to uniform `Sₙ`:** for every `n` and `fuel`,
`samplePermList n fuel` is within statistical distance `(2⁻¹) ^ fuel` of `some`-embedded uniform
`Equiv.Perm (Fin n)` encoded via `permOfEquiv`. -/
theorem closeTo_samplePermList_uniform (n fuel : ℕ) :
    CloseTo (ProbComp.eval (samplePermList n fuel))
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π => some (permOfEquiv π))
      ((2⁻¹ : ℝ≥0∞) ^ fuel) := by
  have huni := congrArg (PMF.map fun π => some (permOfEquiv π))
    (samplePermState_bind_fisherYatesTarget n fuel)
  rw [PMF.map_bind] at huni
  rw [← huni, samplePermList, ProbComp.eval_map, ← PMF.bind_pure_comp]
  refine (CloseTo.bind_of_bad _ {p | p.1 < n} (δ := 0) fun st hst hge => ?_).mono
    (by simpa only [add_zero] using toOuterMeasure_samplePermState_lt_le n fuel)
  obtain ⟨i, π, hi, rfl⟩ := samplePermState_support n fuel st hst
  obtain rfl : i = n := le_antisymm hi (not_lt.mp hge)
  simp [permFromList_permOfEquiv, fisherYatesTarget_of_ge le_rfl]

/-- Failure probability bound for `samplePermList`: incomplete exhaustion (`none`) occurs with
probability at most `(2⁻¹) ^ fuel`. -/
theorem eval_samplePermList_none_le (n fuel : ℕ) :
    (ProbComp.eval (samplePermList n fuel) none).toNNReal ≤ (2⁻¹ : ℝ≥0) ^ fuel := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_pow,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  simpa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] using
    closeTo_samplePermList_uniform n fuel {none}

/-- Pointwise uniform cap for `samplePermList`: every permutation `π : Equiv.Perm (Fin n)`
(including `List.range n = permOfEquiv 1`) is returned with probability at most `(n!)⁻¹`. -/
theorem eval_samplePermList_some_le (n fuel : ℕ) (π : Equiv.Perm (Fin n)) :
    (ProbComp.eval (samplePermList n fuel) (some (permOfEquiv π))).toNNReal ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0)⁻¹ := by
  have hcard0 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_inv hcard0, ENNReal.coe_natCast]
  have hmap : ProbComp.eval (samplePermList n fuel) (some (permOfEquiv π)) =
      ProbComp.eval (samplePermState n fuel) (n, permOfEquiv π) :=
    ProbComp.eval_map .. ▸ PMF.map_apply_eq_of_unique _ (by simp) fun st _ h => by
      split_ifs at h with h1
      exact Prod.ext (beq_iff_eq.mp h1) (Option.some.inj h)
  rw [hmap, ← PMF.uniformOfFintype_apply π, ← samplePermState_bind_fisherYatesTarget n fuel,
    PMF.bind_apply]
  refine le_trans ?_ (le_tsum (f := _) (n, permOfEquiv π))
  simp [permFromList_permOfEquiv, fisherYatesTarget_of_ge le_rfl]

/-- **Strict-PPT certificate for `samplePermList`:** for polynomial-time unary `(n, fuel)`,
`samplePermList (n a) (fuel a)` is uniformly `IsPPTOn` with `encSilentOption encPermList`. -/
@[fun_prop]
theorem isPPTOn_samplePermList {α : Type} {input : α ↪ List Bool} {n fuel : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input (encSilentOption encPermList) (fun a => samplePermList (n a) (fuel a)) := by
  have := hn.polyBounded
  have := isPPTOn_fyBatch
  exact (IsPPTOn.iterateWith_spec (input := input)
    (stateEncoding := encProd encUnary encPermList) (initial := fun a => (0, List.range (n a)))
    (step := fun a => fyLoopStep (n a)) hfuel (by realize_ppt) (by realize_ppt [fyLoopStep])
    (fun a _ st => ∃ (i : ℕ) (π : Equiv.Perm (Fin (n a))), i ≤ n a ∧ st = (i, permOfEquiv π))
    (fun a => ⟨0, 1, Nat.zero_le _, by rw [permOfEquiv_one]⟩)
    (fun a _ st _ ⟨i, π, hi, hst⟩ next hnext => fyLoopStep_support hi π next (hst ▸ hnext))
    (size := fun a => 2 * n a + 2 + n a * (2 * n a + 1)) (by growth_poly)
    (fun a _ st _ ⟨i, π, hi, hst⟩ => by
      subst hst
      have hlist : (encPermList (permOfEquiv π)).length ≤ n a * (2 * n a + 1) := by
        rw [length_encList]
        refine (List.sum_le_sum (g := fun _ => 2 * n a + 1) fun x hx => ?_).trans_eq (by simp)
        rcases List.mem_ofFn.mp hx with ⟨u, rfl⟩
        enc_len
      have hprod : (encProd encUnary encPermList (i, permOfEquiv π)).length =
          2 * i + 1 + (encPermList (permOfEquiv π)).length := by enc_len
      omega)).1.map_with (f := fun a st => if st.1 == n a then some st.2 else none)
    (by realize_ppt)

end SamplePermList

end Cslib.Probability
