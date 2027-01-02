/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Crypto.Computational.LPN.FieldLPN
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse bucket partitioning, rank-1 factorization, and tail bounds for JLS21 `sPRG`

Implements the combinatorial and probabilistic core of the Section 4 structured-seed PRG of
[JainLinSahai2021] (`arXiv:2008.09317v1`, pp. 10-19): bucket partitioning, direct sparse rank-1
outer-product factorization `M_i = U_i * V_i`, certified `O(log m)`-depth De Morgan circuits, and
JLS21 Claim 4.4 Markov and Chernoff-union failure bounds with integer-root parameters.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.BucketParams`, `bucketFiber`, `UnderCapacity`, `bucketRank`,
  `canonicalSlot`, `activeRank`, `bucketMatrix`, `factorU`, `factorV`, `factorUBitCircuit`,
  `factorVBitCircuit`, `badOutputs`, `bucketFlag`, `bucketFlagCircuit`, `gatedFactorUBitCircuit`,
  `gatedFactorVBitCircuit`, `jlsBucketParams`.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.canonicalSlot_injective_on_fiber`,
  `factorU_mul_factorV_eq_bucketMatrix`, `factorU_mul_factorV_entry_eq`,
  `eval_factorUBitCircuit`, `depth_factorUBitCircuit_le`, `size_factorUBitCircuit_le`,
  `eval_factorVBitCircuit`, `depth_factorVBitCircuit_le`, `size_factorVBitCircuit_le`,
  `eval_bucketFlagCircuit`, `depth_bucketFlagCircuit_le`, `size_bucketFlagCircuit_le`,
  `eval_gatedFactorUBitCircuit`, `depth_gatedFactorUBitCircuit_le`,
  `size_gatedFactorUBitCircuit_le`, `eval_gatedFactorVBitCircuit`,
  `depth_gatedFactorVBitCircuit_le`, `size_gatedFactorVBitCircuit_le`,
  `prob_badOutputs_gt_le`, `prob_badBucketOverflow_le`,
  `prob_capacityOverflow_le`, `prob_bucketFlag_false_le`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `6a0124e409434758a4f803f7e3d6fc991d9b8b25`):
  `CslibFrontier/Probability/Chernoff.lean` (Samuel Schlesinger, Edward Lockhart),
  `CslibFrontier/Probability/PMF/Event.lean` (Josha Dekker, Devon Tuma, Kexing Ying, Samuel
  Schlesinger, Renfei Zhou), and
  `CslibFrontier/Probability/PMF/Union.lean` (Samuel Schlesinger, Renfei Zhou).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.FieldLPN
open Cslib.Probability Finset
open scoped BigOperators NNReal _root_.Matrix

/-! ### 1. Sparse bucket partitioning and canonical matrix indexing -/

/-- Parameters for JLS21 Section 4 bucket partitioning (`m, B, s, t, T` with capacity `s * s`). -/
structure BucketParams where
  /-- Number of PRG output coordinates `m`. -/
  outLen : ℕ
  /-- Number of hash buckets `B`. -/
  numBuckets : ℕ
  /-- Square matrix side length `s` (bucket capacity `c = s * s`). -/
  matDim : ℕ
  /-- Per-bucket active-entry rank cap `t`. -/
  rankCap : ℕ
  /-- Global bad-output count threshold `T`. -/
  badCap : ℕ

/-- Bucket capacity `matDim * matDim`. -/
@[expose, simp, scoped grind =]
def BucketParams.capacity (P : BucketParams) : ℕ := P.matDim * P.matDim

/-- Output coordinates mapped by `φ` into bucket `i`. -/
@[expose] def bucketFiber {m B : ℕ} (φ : Fin m → Fin B) (i : Fin B) : Finset (Fin m) :=
  Finset.univ.filter fun j => φ j = i

/-- Membership characterization for `bucketFiber`. -/
@[simp, scoped grind =]
theorem mem_bucketFiber {m B : ℕ} (φ : Fin m → Fin B) (i : Fin B) (j : Fin m) :
    j ∈ bucketFiber φ i ↔ φ j = i := by simp [bucketFiber]

/-- Every bucket under `φ` holds at most `cap` output coordinates. -/
@[expose] def UnderCapacity {m B : ℕ} (φ : Fin m → Fin B) (cap : ℕ) : Prop :=
  ∀ i : Fin B, (bucketFiber φ i).card ≤ cap

instance instDecidableUnderCapacity {m B : ℕ} (φ : Fin m → Fin B) (cap : ℕ) :
    Decidable (UnderCapacity φ cap) := Fintype.decidableForallFintype

/-- In-bucket rank of `j`: number of earlier indices `j' < j` in bucket `φ j`. -/
@[expose] def bucketRank {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun j' : Fin m => j'.val < j.val ∧ φ j' = φ j).card

/-- `bucketRank φ j` is strictly less than the load of bucket `φ j`. -/
theorem bucketRank_lt_card {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m) :
    bucketRank φ j < (bucketFiber φ (φ j)).card :=
  Finset.card_lt_card ⟨fun j' hj' => (mem_bucketFiber φ (φ j) j').mpr
    (Finset.mem_filter.mp hj').2.2,
    fun hsub => (Finset.mem_filter.mp (hsub ((mem_bucketFiber φ (φ j) j).mpr rfl))).2.1.false⟩

/-- `bucketRank` is strictly increasing on each bucket fiber. -/
theorem bucketRank_lt_of_lt {m B : ℕ} (φ : Fin m → Fin B) {j₁ j₂ : Fin m}
    (hφ : φ j₁ = φ j₂) (hlt : j₁.val < j₂.val) : bucketRank φ j₁ < bucketRank φ j₂ :=
  Finset.card_lt_card
    ⟨fun _ hj' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj').2.1.trans hlt, (Finset.mem_filter.mp hj').2.2.trans hφ⟩,
      fun hsub => (Finset.mem_filter.mp
        (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hφ⟩))).2.1.false⟩

/-- Distinct coordinates in the same bucket have distinct in-bucket ranks. -/
theorem bucketRank_injective_on_fiber {m B : ℕ} (φ : Fin m → Fin B) {j₁ j₂ : Fin m}
    (hφ : φ j₁ = φ j₂) (hr : bucketRank φ j₁ = bucketRank φ j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · exact absurd hr (ne_of_lt (bucketRank_lt_of_lt φ hφ hlt))
  · exact Fin.ext heq
  · exact absurd hr (ne_of_gt (bucketRank_lt_of_lt φ hφ.symm hgt))

/-- Canonical JLS21 slot assignment `φ_ind : [m] → [s] × [s]`: `(rank / s, rank % s)` under
`UnderCapacity φ (s * s)`, else `(0, 0)`. -/
@[expose] def canonicalSlot {m B s : ℕ} [NeZero s] (φ : Fin m → Fin B) (j : Fin m) :
    Fin s × Fin s :=
  if h : UnderCapacity φ (s * s) then
    have hr : bucketRank φ j < s * s := (bucketRank_lt_card φ j).trans_le (h (φ j))
    (⟨bucketRank φ j / s, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
      ⟨bucketRank φ j % s, Nat.mod_lt _ (NeZero.pos s)⟩)
  else (⟨0, NeZero.pos s⟩, ⟨0, NeZero.pos s⟩)

/-- Whenever `UnderCapacity φ (s * s)` holds, `canonicalSlot` is injective on every fiber. -/
theorem canonicalSlot_injective_on_fiber {m B s : ℕ} [NeZero s] (φ : Fin m → Fin B)
    (hcap : UnderCapacity φ (s * s)) {j₁ j₂ : Fin m}
    (hφ : φ j₁ = φ j₂) (hslot : canonicalSlot (s := s) φ j₁ = canonicalSlot (s := s) φ j₂) :
    j₁ = j₂ := by
  simp only [canonicalSlot, dite_eq_left hcap, Prod.mk.injEq, Fin.ext_iff] at hslot
  have hrank : bucketRank φ j₁ = bucketRank φ j₂ := by
    rw [← Nat.div_add_mod (bucketRank φ j₁) s, ← Nat.div_add_mod (bucketRank φ j₂) s,
      hslot.1, hslot.2]
  exact bucketRank_injective_on_fiber φ hφ hrank

/-! ### 2. Direct sparse rank-1 outer-product factorization `M_i = U_i * V_i` -/

/-- Active in-bucket rank of `j`: number of earlier active coordinates `j' < j` in bucket `φ j`. -/
@[expose] def activeRank {m B : ℕ} (φ : Fin m → Fin B) (act : Fin m → Bool) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun j' : Fin m => j'.val < j.val ∧ φ j' = φ j ∧ act j' = true).card

/-- For active `j`, `activeRank φ act j` is strictly less than the active load of bucket `φ j`. -/
theorem activeRank_lt_card {m B : ℕ} (φ : Fin m → Fin B) (act : Fin m → Bool) {j : Fin m}
    (hact : act j = true) :
    activeRank φ act j < ((bucketFiber φ (φ j)).filter fun j' => act j' = true).card :=
  Finset.card_lt_card
    ⟨fun j' hj' => Finset.mem_filter.mpr ⟨(mem_bucketFiber φ (φ j) j').mpr
        (Finset.mem_filter.mp hj').2.2.1, (Finset.mem_filter.mp hj').2.2.2⟩,
      fun hsub => (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨(mem_bucketFiber φ (φ j) j).mpr rfl, hact⟩))).2.1.false⟩

/-- `activeRank` is strictly increasing on active coordinates in the same bucket. -/
theorem activeRank_lt_of_lt {m B : ℕ} (φ : Fin m → Fin B) (act : Fin m → Bool) {j₁ j₂ : Fin m}
    (hφ : φ j₁ = φ j₂) (hact₁ : act j₁ = true) (hlt : j₁.val < j₂.val) :
    activeRank φ act j₁ < activeRank φ act j₂ :=
  Finset.card_lt_card
    ⟨fun _ hj' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj').2.1.trans hlt, (Finset.mem_filter.mp hj').2.2.1.trans hφ,
        (Finset.mem_filter.mp hj').2.2.2⟩,
      fun hsub => (Finset.mem_filter.mp
        (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hφ, hact₁⟩))).2.1.false⟩

/-- Active coordinates in the same bucket have pairwise distinct `activeRank` values. -/
theorem activeRank_injective_on_active_fiber {m B : ℕ} (φ : Fin m → Fin B) (act : Fin m → Bool)
    {j₁ j₂ : Fin m} (hφ : φ j₁ = φ j₂) (hact₁ : act j₁ = true) (hact₂ : act j₂ = true)
    (hr : activeRank φ act j₁ = activeRank φ act j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · exact absurd hr (ne_of_lt (activeRank_lt_of_lt φ act hφ hact₁ hlt))
  · exact Fin.ext heq
  · exact absurd hr (ne_of_gt (activeRank_lt_of_lt φ act hφ.symm hact₂ hgt))

/-- Bucket correction matrix `M_i ∈ R^{s × s}` placing `corr j` at `ind j` for `j ∈ fiber i`. -/
@[expose] def bucketMatrix {R : Type*} [AddCommMonoid R] {m B s : ℕ}
    (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s) (corr : Fin m → R) (i : Fin B) :
    Matrix (Fin s) (Fin s) R :=
  Matrix.of fun k l => ∑ j ∈ bucketFiber φ i, if ind j = (k, l) then corr j else 0

/-- Whenever `ind` is injective on bucket `φ j`, `bucketMatrix` at `ind j` equals `corr j`. -/
theorem bucketMatrix_apply_eq {R : Type*} [AddCommMonoid R] {m B s : ℕ}
    (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s) (corr : Fin m → R) {j : Fin m}
    (hinj : ∀ j' ∈ bucketFiber φ (φ j), ind j' = ind j → j' = j) :
    bucketMatrix φ ind corr (φ j) (ind j).1 (ind j).2 = corr j := by
  simp only [bucketMatrix, Matrix.of_apply, Prod.mk.eta]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' hj' hne
    have hneq : ind j' ≠ ind j := fun h => hne (hinj j' hj' h)
    simp [hneq]
  · exact fun hnot => absurd ((mem_bucketFiber φ (φ j) j).mpr rfl) hnot

/-- Left rank-1 outer-product factor `U_i ∈ R^{s × t}` (column `a` is `e_{r_a}`). -/
@[expose] def factorU {R : Type*} [Semiring R] {m B s : ℕ} (t : ℕ)
    (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s) (act : Fin m → Bool) (i : Fin B) :
    Matrix (Fin s) (Fin t) R :=
  Matrix.of fun k a =>
    ∑ j ∈ bucketFiber φ i,
      if act j = true ∧ activeRank φ act j = a.val ∧ (ind j).1 = k then (1 : R) else 0

/-- Right rank-1 outer-product factor `V_i ∈ R^{t × s}` (row `a` is `corr_a * e_{c_a}^T`). -/
@[expose] def factorV {R : Type*} [AddCommMonoid R] {m B s : ℕ} (t : ℕ)
    (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s) (act : Fin m → Bool)
    (corr : Fin m → R) (i : Fin B) : Matrix (Fin t) (Fin s) R :=
  Matrix.of fun a l =>
    ∑ j ∈ bucketFiber φ i,
      if act j = true ∧ activeRank φ act j = a.val ∧ (ind j).2 = l then corr j else 0

private theorem factorUV_inner_sum {R : Type*} [Semiring R] {m B s : ℕ}
    (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s) (act : Fin m → Bool) (corr : Fin m → R)
    (i : Fin B) (k l : Fin s) (a : ℕ) {j₂ : Fin m} (hj₂ : j₂ ∈ bucketFiber φ i) :
    ∑ j₁ ∈ bucketFiber φ i,
      (if act j₁ = true ∧ activeRank φ act j₁ = a ∧ (ind j₁).1 = k then (1 : R) else 0) *
        (if act j₂ = true ∧ activeRank φ act j₂ = a ∧ (ind j₂).2 = l then corr j₂ else 0) =
      if act j₂ = true ∧ activeRank φ act j₂ = a ∧ ind j₂ = (k, l) then corr j₂ else 0 := by
  rw [Finset.sum_eq_single j₂]
  · by_cases h2 : act j₂ = true ∧ activeRank φ act j₂ = a
    · cases hkj : ind j₂ with
      | mk r c => by_cases hr : r = k <;> by_cases hc : c = l <;> simp_all
    · simp only [show ¬ (act j₂ = true ∧ activeRank φ act j₂ = a ∧ (ind j₂).1 = k) from
          fun h => h2 ⟨h.1, h.2.1⟩,
        show ¬ (act j₂ = true ∧ activeRank φ act j₂ = a ∧ ind j₂ = (k, l)) from
          fun h => h2 ⟨h.1, h.2.1⟩, ↓reduceIte, zero_mul]
  · intro j₁ hj₁ hne
    by_cases h1 : act j₁ = true ∧ activeRank φ act j₁ = a ∧ (ind j₁).1 = k
    · by_cases h2 : act j₂ = true ∧ activeRank φ act j₂ = a ∧ (ind j₂).2 = l
      · have hφ : φ j₁ = φ j₂ :=
          ((mem_bucketFiber φ i j₁).mp hj₁).trans ((mem_bucketFiber φ i j₂).mp hj₂).symm
        exact absurd (activeRank_injective_on_active_fiber φ act hφ h1.1 h2.1
          (h1.2.1.trans h2.2.1.symm)) hne
      · simp [h2]
    · simp [h1]
  · exact fun hnot => absurd hj₂ hnot

/-- **Direct sparse rank-1 outer-product factorization (`M_i = U_i * V_i`)**: over any semiring `R`,
when inactive coordinates have `corr j = 0` and bucket `i` has at most `t` active entries,
`factorU * factorV = bucketMatrix`. -/
theorem factorU_mul_factorV_eq_bucketMatrix {R : Type*} [Semiring R] {m B s t : ℕ}
    (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s) (act : Fin m → Bool)
    (corr : Fin m → R) (i : Fin B)
    (hzero : ∀ j ∈ bucketFiber φ i, act j = false → corr j = 0)
    (hcard : ((bucketFiber φ i).filter fun j => act j = true).card ≤ t) :
    factorU (R := R) t φ ind act i * factorV t φ ind act corr i =
      bucketMatrix φ ind corr i := by
  ext k l
  simp only [Matrix.mul_apply, factorU, factorV, bucketMatrix, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
  rw [Finset.sum_congr rfl fun a _ => factorUV_inner_sum φ ind act corr i k l a.val hj₂]
  by_cases hact : act j₂ = true
  · have hlt : activeRank φ act j₂ < t := (activeRank_lt_card φ act hact).trans_le
      (by simpa [(mem_bucketFiber φ i j₂).mp hj₂] using hcard)
    rw [Finset.sum_eq_single ⟨activeRank φ act j₂, hlt⟩]
    · simp [hact]
    · intro a _ ha
      simp [show activeRank φ act j₂ ≠ a.val from fun h => ha (Fin.ext h.symm)]
    · exact fun hnot => absurd (Finset.mem_univ _) hnot
  · rw [hzero j₂ hj₂ (Bool.eq_false_iff.mpr hact)]
    simp only [ite_self, Finset.sum_const_zero]

/-- Combined entry recovery under `UnderCapacity`, `canonicalSlot`, and per-bucket active cap `t`:
`(factorU (φ j) * factorV (φ j)) (slot.1) (slot.2) = corr j`. -/
theorem factorU_mul_factorV_entry_eq {R : Type*} [Semiring R] {m B s t : ℕ} [NeZero s]
    (φ : Fin m → Fin B) (act : Fin m → Bool) (corr : Fin m → R) (j : Fin m)
    (hcap : UnderCapacity φ (s * s))
    (hzero : ∀ j' ∈ bucketFiber φ (φ j), act j' = false → corr j' = 0)
    (hcard : ((bucketFiber φ (φ j)).filter fun j' => act j' = true).card ≤ t) :
    (factorU (R := R) t φ (canonicalSlot (s := s) φ) act (φ j) *
      factorV t φ (canonicalSlot (s := s) φ) act corr (φ j))
      (canonicalSlot (s := s) φ j).1 (canonicalSlot (s := s) φ j).2 = corr j := by
  rw [factorU_mul_factorV_eq_bucketMatrix φ (canonicalSlot (s := s) φ) act corr (φ j) hzero hcard]
  exact bucketMatrix_apply_eq φ (canonicalSlot (s := s) φ) corr fun j' hj' hslot =>
    canonicalSlot_injective_on_fiber φ hcap ((mem_bucketFiber φ (φ j) j').mp hj') hslot

/-! ### 3. Certified `O(log m)`-depth De Morgan circuits for sparse factorization -/

private def orGate2 : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate Op.or fun i => if i.val = 0 then (0 : Fin (1 + 1)) else 1

private def andGate2 : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate Op.and fun i => if i.val = 0 then (0 : Fin (1 + 1)) else 1

private theorem eval_orGate2 (u v : BitString 1) :
    orGate2.eval interpretation (Fin.append u v) = fun _ => u 0 || v 0 := funext fun j => by
  fin_cases j
  have h0 : Fin.append u v (0 : Fin (1 + 1)) = u 0 := Fin.append_left u v 0
  have h1 : Fin.append u v (1 : Fin (1 + 1)) = v 0 := Fin.append_right u v 0
  simp [orGate2, Circuit.eval_oneGate, interpretation, h0, h1]

private theorem eval_andGate2 (u v : BitString 1) :
    andGate2.eval interpretation (Fin.append u v) = fun _ => u 0 && v 0 := funext fun j => by
  fin_cases j
  have h0 : Fin.append u v (0 : Fin (1 + 1)) = u 0 := Fin.append_left u v 0
  have h1 : Fin.append u v (1 : Fin (1 + 1)) = v 0 := Fin.append_right u v 0
  simp [andGate2, Circuit.eval_oneGate, interpretation, h0, h1]

private def orTreeCircuit {n : ℕ} (cs : List (Circuit signature n 1)) : Circuit signature n 1 :=
  Circuit.balanced orGate2 (Circuit.oneGate (.const false) Fin.elim0) cs

private def andTreeCircuit {n : ℕ} (cs : List (Circuit signature n 1)) : Circuit signature n 1 :=
  Circuit.balanced andGate2 (Circuit.oneGate (.const true) Fin.elim0) cs

private theorem eval_orTreeCircuit {n : ℕ} (cs : List (Circuit signature n 1)) (x : BitString n) :
    (orTreeCircuit cs).eval interpretation x 0 = cs.any fun C => C.eval interpretation x 0 := by
  rw [orTreeCircuit, Circuit.eval_balanced]
  simp only [eval_orGate2]
  exact List.balancedFold_induction (op := fun u v : BitString 1 => fun _ => u 0 || v 0)
    (e := fun _ => false) (f := fun C => C.eval interpretation x)
    (p := fun l (r : BitString 1) => r 0 = l.any fun C => C.eval interpretation x 0)
    rfl (fun C => by simp) (fun _ _ _ _ _ _ hr₁ hr₂ => by simp [List.any_append, hr₁, hr₂]) cs

private theorem eval_andTreeCircuit {n : ℕ} (cs : List (Circuit signature n 1)) (x : BitString n) :
    (andTreeCircuit cs).eval interpretation x 0 = cs.all fun C => C.eval interpretation x 0 := by
  rw [andTreeCircuit, Circuit.eval_balanced]
  simp only [eval_andGate2]
  exact List.balancedFold_induction (op := fun u v : BitString 1 => fun _ => u 0 && v 0)
    (e := fun _ => true) (f := fun C => C.eval interpretation x)
    (p := fun l (r : BitString 1) => r 0 = l.all fun C => C.eval interpretation x 0)
    rfl (fun C => by simp) (fun _ _ _ _ _ _ hr₁ hr₂ => by simp [List.all_append, hr₁, hr₂]) cs

private theorem depth_orTreeCircuit_le {n : ℕ} (cs : List (Circuit signature n 1)) {D : ℕ}
    (hD : ∀ C ∈ cs, C.depth ≤ D) : (orTreeCircuit cs).depth ≤ max D 1 + Nat.clog 2 cs.length := by
  simpa only [orTreeCircuit, show orGate2.depth = 1 by simp [orGate2, Circuit.depth_oneGate],
    one_mul] using Circuit.depth_balanced_le orGate2 (Circuit.oneGate (.const false) Fin.elim0)
      (D := max D 1) (fun C hC => (hD C hC).trans (le_max_left _ _))
      (fun _ => by simp [Circuit.depth_oneGate])

private theorem depth_andTreeCircuit_le {n : ℕ} (cs : List (Circuit signature n 1)) {D : ℕ}
    (hD : ∀ C ∈ cs, C.depth ≤ D) : (andTreeCircuit cs).depth ≤ max D 1 + Nat.clog 2 cs.length := by
  simpa only [andTreeCircuit, show andGate2.depth = 1 by simp [andGate2, Circuit.depth_oneGate],
    one_mul] using Circuit.depth_balanced_le andGate2 (Circuit.oneGate (.const true) Fin.elim0)
      (D := max D 1) (fun C hC => (hD C hC).trans (le_max_left _ _))
      (fun _ => by simp [Circuit.depth_oneGate])

private theorem size_balanced_gate1_le {n : ℕ} (g : Circuit signature (1 + 1) 1)
    (e : Circuit signature n 1) (hg : g.size = 1) (he : e.size = 1)
    (cs : List (Circuit signature n 1)) {S : ℕ} (hS : ∀ C ∈ cs, C.size ≤ S) :
    (Circuit.balanced g e cs).size ≤ 1 + cs.length * (S + 1) := by
  cases cs with
  | nil => simp [Circuit.balanced, he]
  | cons c rest =>
    rw [Circuit.size_balanced _ _ (List.cons_ne_nil c rest), hg, mul_one]
    have hsum : ((c :: rest).map Circuit.size).sum ≤ (c :: rest).length * S :=
      (List.sum_le_length_nsmul _ S fun x hx => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
        exact hS C hC).trans (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel] at hsum ⊢
    nlinarith

private def bitEqConstCircuit {w : ℕ} (i : Fin w) (b : Bool) : Circuit signature w 1 :=
  if b then Circuit.wiring signature (fun _ => i) else Circuit.oneGate Op.not (fun _ => i)

private def eqConstCircuit (w val : ℕ) : Circuit signature w 1 :=
  if h : val < 2 ^ w then
    let target := (BitString.equivFin w).symm ⟨val, h⟩
    andTreeCircuit (List.ofFn fun i : Fin w => bitEqConstCircuit i (target i))
  else Circuit.oneGate (.const false) Fin.elim0

private theorem eval_eqConstCircuit (w val : ℕ) (x : BitString w) :
    (eqConstCircuit w val).eval interpretation x 0 =
      decide ((BitString.equivFin w x : ℕ) = val) := by
  have hbit (i : Fin w) (b : Bool) :
      (bitEqConstCircuit i b).eval interpretation x 0 = (x i == b) := by
    cases b <;> simp [bitEqConstCircuit, Circuit.eval_oneGate, interpretation]
  dsimp only [eqConstCircuit]
  split_ifs with h
  · rw [eval_andTreeCircuit, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun hall => ?_, fun hEq C hC => ?_⟩
    · have hx : x = (BitString.equivFin w).symm ⟨val, h⟩ := funext fun i => by
        simpa only [hbit, beq_iff_eq] using hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [hx, Equiv.apply_symm_apply]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
      have hx : x = (BitString.equivFin w).symm ⟨val, h⟩ :=
        (BitString.equivFin w).injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hEq)
      rw [hbit, hx]
      simp
  · simp [Circuit.eval_oneGate, interpretation,
      show (BitString.equivFin w x : ℕ) ≠ val from fun h' => h (h' ▸ (BitString.equivFin w x).isLt)]

private theorem depth_eqConstCircuit_le (w val : ℕ) :
    (eqConstCircuit w val).depth ≤ 1 + Nat.clog 2 w := by
  dsimp only [eqConstCircuit]
  split_ifs with h
  · simpa only [max_self, List.length_ofFn] using depth_andTreeCircuit_le
      (List.ofFn fun i : Fin w => bitEqConstCircuit i ((BitString.equivFin w).symm ⟨val, h⟩ i))
      (D := 1) fun C hC => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
        cases ((BitString.equivFin w).symm ⟨val, h⟩ i) <;>
          simp [bitEqConstCircuit, Circuit.depth_oneGate]
  · simp [Circuit.depth_oneGate]

private theorem size_eqConstCircuit_le (w val : ℕ) : (eqConstCircuit w val).size ≤ 1 + 2 * w := by
  dsimp only [eqConstCircuit]
  split_ifs with h
  · have hsz := size_balanced_gate1_le andGate2 (Circuit.oneGate (.const true) Fin.elim0)
      (by simp [andGate2]) (by simp)
      (List.ofFn fun i : Fin w => bitEqConstCircuit i ((BitString.equivFin w).symm ⟨val, h⟩ i))
      (S := 1) fun C hC => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
        cases ((BitString.equivFin w).symm ⟨val, h⟩ i) <;> simp [bitEqConstCircuit]
    simpa [andTreeCircuit, mul_comm] using hsz
  · simp

private def prefixMaskCircuit {m : ℕ} (mask : Fin m → Bool) (j : Fin m) :
    Circuit signature m j.val :=
  Circuit.pi fun k : Fin j.val =>
    if mask ⟨k.val, k.isLt.trans j.isLt⟩ then
      Circuit.wiring signature fun _ => ⟨k.val, k.isLt.trans j.isLt⟩
    else Circuit.oneGate (.const false) Fin.elim0

private theorem weight_prefixMask_eq_activeRank {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m)
    (act : BitString m) :
    BitString.weight ((prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j).eval
      interpretation act) = activeRank φ act j := by
  have hev (k : Fin j.val) :
      (prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j).eval interpretation act k =
        (decide (φ ⟨k.val, k.isLt.trans j.isLt⟩ = φ j) && act ⟨k.val, k.isLt.trans j.isLt⟩) := by
    simp only [prefixMaskCircuit, Circuit.eval_pi]
    split_ifs with h <;> simp [h, Circuit.eval_oneGate, interpretation]
  have hsum : ∑ k : Fin j.val,
        ((prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j).eval interpretation act k).toNat =
      (Finset.univ.filter fun k : Fin j.val =>
        (prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j).eval interpretation act k =
          true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun k _ => by
      cases ((prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j).eval interpretation act k) <;>
        rfl
  rw [BitString.weight_eq_sum_toNat, activeRank, hsum]
  exact Finset.card_bij (fun k _ => ⟨k.val, k.isLt.trans j.isLt⟩)
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev, Bool.and_eq_true,
        decide_eq_true_eq] at hk ⊢
      exact ⟨k.isLt, hk.1, hk.2⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j' hj' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      exact ⟨⟨j'.val, hj'.1⟩, by simp [hev, hj'.2.1, hj'.2.2], Fin.ext rfl⟩)

private def activeRankEqCircuit {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m) (a : ℕ) :
    Circuit signature m 1 :=
  (eqConstCircuit (Nat.clog 2 (j.val + 1)) a).comp
    ((weightCircuit j.val).comp (prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j))

private theorem eval_activeRankEqCircuit {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m) (a : ℕ)
    (act : BitString m) :
    (activeRankEqCircuit φ j a).eval interpretation act 0 =
      decide (activeRank φ act j = a) := by
  simp only [activeRankEqCircuit, Circuit.eval_comp, eval_eqConstCircuit,
    val_eval_weightCircuit, weight_prefixMask_eq_activeRank]

private theorem depth_activeRankEqCircuit_le {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m) (a : ℕ) :
    (activeRankEqCircuit φ j a).depth ≤ 3 + 20 * Nat.clog 2 (m + 1) := by
  have h1 := depth_eqConstCircuit_le (Nat.clog 2 (j.val + 1)) a
  have hclog : Nat.clog 2 (Nat.clog 2 (j.val + 1)) ≤ Nat.clog 2 (j.val + 1) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hmono : Nat.clog 2 (j.val + 1) ≤ Nat.clog 2 (m + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ j.isLt.le)
  have h2 := depth_weightCircuit_le j.val
  have h3 : (prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j).depth ≤ 1 := by
    circuit_bound [prefixMaskCircuit]
  circuit_bound [activeRankEqCircuit]

private theorem size_activeRankEqCircuit_le {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m) (a : ℕ) :
    (activeRankEqCircuit φ j a).size ≤
      2 + 2 * m + m * (40 * Nat.clog 2 (m + 1)) +
        Nat.clog 2 (m + 1) * (20 * Nat.clog 2 (m + 1) + 3) := by
  set W := Nat.clog 2 (m + 1)
  have hmono : Nat.clog 2 (j.val + 1) ≤ W := Nat.clog_mono_right 2 (Nat.succ_le_succ j.isLt.le)
  have h1 := size_eqConstCircuit_le (Nat.clog 2 (j.val + 1)) a
  have h2 := size_weightCircuit_le j.val
  have h3 : (prefixMaskCircuit (fun j' => decide (φ j' = φ j)) j).size ≤ j.val := by
    rw [prefixMaskCircuit, Circuit.size_pi]
    exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ => by split_ifs <;> simp).trans
      (by simp)
  have hm1 : j.val * (40 * Nat.clog 2 (j.val + 1)) ≤ m * (40 * W) :=
    Nat.mul_le_mul j.isLt.le (Nat.mul_le_mul_left 40 hmono)
  have hm2 : Nat.clog 2 (j.val + 1) * (20 * Nat.clog 2 (j.val + 1) + 1) ≤ W * (20 * W + 1) :=
    Nat.mul_le_mul hmono (by omega)
  simp only [activeRankEqCircuit, Circuit.size_comp]
  have hmax : max 1 j.val ≤ m + 1 := max_le (by omega) (by omega)
  nlinarith [j.isLt]

private theorem eval_orTree_ofFn_iff {m n : ℕ} (f : Fin m → Circuit signature n 1)
    (P : Fin m → Prop) [∀ j, Decidable (P j)] (x : BitString n)
    (hf : ∀ j, (f j).eval interpretation x 0 = decide (P j)) :
    (orTreeCircuit (List.ofFn f)).eval interpretation x 0 = decide (∃ j, P j) := by
  rw [eval_orTreeCircuit, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_ofFn, decide_eq_true_eq]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, hj⟩ => ⟨j, by simpa [hf] using hj⟩,
    fun ⟨j, hj⟩ => ⟨_, ⟨j, rfl⟩, by simpa [hf] using hj⟩⟩

private theorem depth_and2_comp_append_le {n : ℕ} (A B : Circuit signature n 1) {dA dB : ℕ}
    (hA : A.depth ≤ dA) (hB : B.depth ≤ dB) :
    (andGate2.comp (A.append B)).depth ≤ 1 + max dA dB := by
  circuit_bound [andGate2]

private theorem size_orTree_ofFn_le {m n : ℕ} (f : Fin m → Circuit signature n 1) {S : ℕ}
    (hS : ∀ j, (f j).size ≤ S) : (orTreeCircuit (List.ofFn f)).size ≤ 1 + m * (S + 1) := by
  simpa only [orTreeCircuit, List.length_ofFn] using
    size_balanced_gate1_le orGate2 (Circuit.oneGate (.const false) Fin.elim0)
      (by simp [orGate2]) (by simp) (List.ofFn f) (S := S) fun C hC => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
        exact hS j

private def factorULeafCircuit {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (k : Fin s) (a : ℕ) (j : Fin m) : Circuit signature m 1 :=
  if φ j = i ∧ (ind j).1 = k then
    andGate2.comp ((Circuit.wiring signature fun _ : Fin 1 => j).append (activeRankEqCircuit φ j a))
  else Circuit.oneGate (.const false) Fin.elim0

/-- Certified `O(log m)`-depth De Morgan circuit computing entry `(k, a)` of `U_i` from `act`. -/
def factorUBitCircuit {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (k : Fin s) (a : ℕ) : Circuit signature m 1 :=
  orTreeCircuit (List.ofFn (factorULeafCircuit φ ind i k a))

/-- `factorUBitCircuit` returns `true` iff some active `j` in bucket `i` has rank `a` and row
`(ind j).1 = k`. -/
theorem eval_factorUBitCircuit {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (k : Fin s) (a : ℕ) (act : BitString m) :
    (factorUBitCircuit φ ind i k a).eval interpretation act 0 =
      decide (∃ j : Fin m, φ j = i ∧ act j = true ∧ activeRank φ act j = a ∧ (ind j).1 = k) := by
  refine eval_orTree_ofFn_iff (factorULeafCircuit φ ind i k a) _ act fun j => ?_
  dsimp only [factorULeafCircuit]
  split_ifs with h
  · rw [Circuit.eval_comp, Circuit.eval_append, eval_andGate2]
    simp [eval_activeRankEqCircuit, h.1, h.2]
  · simp only [Circuit.eval_oneGate, interpretation, Bool.false_eq, decide_eq_false_iff_not]
    exact fun h' => h ⟨h'.1, h'.2.2.2⟩

/-- `factorUBitCircuit` has logarithmic depth `≤ 4 + 21 * ⌈log₂ (m + 1)⌉`. -/
theorem depth_factorUBitCircuit_le {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (k : Fin s) (a : ℕ) :
    (factorUBitCircuit φ ind i k a).depth ≤ 4 + 21 * Nat.clog 2 (m + 1) := by
  have hleaf : ∀ C ∈ List.ofFn (factorULeafCircuit φ ind i k a),
      C.depth ≤ 4 + 20 * Nat.clog 2 (m + 1) := by
    intro C hC
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
    dsimp only [factorULeafCircuit]
    split_ifs
    · have h := depth_and2_comp_append_le (dA := 0)
        (Circuit.wiring signature fun _ : Fin 1 => j)
        (activeRankEqCircuit φ j a) (by simp) (depth_activeRankEqCircuit_le φ j a)
      omega
    · simp only [Circuit.depth_oneGate]
      omega
  have htree := depth_orTreeCircuit_le (List.ofFn (factorULeafCircuit φ ind i k a)) hleaf
  have hclog : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  rw [List.length_ofFn] at htree
  dsimp only [factorUBitCircuit]
  omega

/-- `factorUBitCircuit` has polynomial size `O(m² log m)`. -/
theorem size_factorUBitCircuit_le {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (k : Fin s) (a : ℕ) :
    (factorUBitCircuit φ ind i k a).size ≤
      1 + m * (4 + 2 * m + m * (40 * Nat.clog 2 (m + 1)) +
        Nat.clog 2 (m + 1) * (20 * Nat.clog 2 (m + 1) + 3)) :=
  (size_orTree_ofFn_le (factorULeafCircuit φ ind i k a)
    (S := 3 + 2 * m + m * (40 * Nat.clog 2 (m + 1)) +
      Nat.clog 2 (m + 1) * (20 * Nat.clog 2 (m + 1) + 3)) fun j => by
    dsimp only [factorULeafCircuit]
    split_ifs
    · have := size_activeRankEqCircuit_le φ j a
      simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, andGate2,
        Circuit.size_oneGate]
      omega
    · simp only [Circuit.size_oneGate]; omega).trans_eq (by ring)

private def factorVLeafCircuit {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (l : Fin s) (a : ℕ) (j : Fin m) : Circuit signature (m + m) 1 :=
  if φ j = i ∧ (ind j).2 = l then
    let aw : Circuit signature (m + m) 1 :=
      Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd m j
    let vw : Circuit signature (m + m) 1 :=
      Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd m j
    let rc := (activeRankEqCircuit φ j a).comp (Circuit.wiring signature (Fin.castAdd m))
    andGate2.comp ((andGate2.comp (aw.append vw)).append rc)
  else Circuit.oneGate (.const false) Fin.elim0

/-- Certified `O(log m)`-depth De Morgan circuit computing one bit of entry `(a, l)` of `V_i` from
`(act, corrBit) : BitString (m + m)`. -/
def factorVBitCircuit {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (l : Fin s) (a : ℕ) : Circuit signature (m + m) 1 :=
  orTreeCircuit (List.ofFn (factorVLeafCircuit φ ind i l a))

/-- `factorVBitCircuit` returns `true` iff the unique active `j` in bucket `i` of rank `a` has
column `(ind j).2 = l` and `corrBit j = true`. -/
theorem eval_factorVBitCircuit {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (l : Fin s) (a : ℕ) (act corrBit : BitString m) :
    (factorVBitCircuit φ ind i l a).eval interpretation (Fin.append act corrBit) 0 =
      decide (∃ j : Fin m,
        φ j = i ∧ act j = true ∧ activeRank φ act j = a ∧ (ind j).2 = l ∧ corrBit j = true) := by
  refine eval_orTree_ofFn_iff (factorVLeafCircuit φ ind i l a) _ (Fin.append act corrBit)
    fun j => ?_
  dsimp only [factorVLeafCircuit]
  split_ifs with h
  · simp only [Circuit.eval_comp, Circuit.eval_append, eval_andGate2, Circuit.eval_wiring,
      Function.comp_def, Fin.append_left, Fin.append_right, eval_activeRankEqCircuit]
    cases h1 : act j <;> cases h2 : corrBit j <;> simp [h.1, h.2]
  · simp only [Circuit.eval_oneGate, interpretation, Bool.false_eq, decide_eq_false_iff_not]
    exact fun h' => h ⟨h'.1, h'.2.2.2.1⟩

/-- `factorVBitCircuit` has logarithmic depth `≤ 5 + 21 * ⌈log₂ (m + 1)⌉`. -/
theorem depth_factorVBitCircuit_le {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (l : Fin s) (a : ℕ) :
    (factorVBitCircuit φ ind i l a).depth ≤ 5 + 21 * Nat.clog 2 (m + 1) := by
  have hleaf : ∀ C ∈ List.ofFn (factorVLeafCircuit φ ind i l a),
      C.depth ≤ 5 + 20 * Nat.clog 2 (m + 1) := by
    intro C hC
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
    dsimp only [factorVLeafCircuit]
    split_ifs
    · have hrc : ((activeRankEqCircuit φ j a).comp
          (Circuit.wiring signature (Fin.castAdd m))).depth ≤ 3 + 20 * Nat.clog 2 (m + 1) := by
        have := depth_activeRankEqCircuit_le φ j a
        circuit_bound
      refine (depth_and2_comp_append_le _ _
        (depth_and2_comp_append_le (dA := 0) (dB := 0) _ _ (by simp) (by simp)) hrc).trans ?_
      omega
    · simp only [Circuit.depth_oneGate]
      omega
  have htree := depth_orTreeCircuit_le (List.ofFn (factorVLeafCircuit φ ind i l a)) hleaf
  have hclog : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  rw [List.length_ofFn] at htree
  dsimp only [factorVBitCircuit]
  omega

/-- `factorVBitCircuit` has polynomial size `O(m² log m)`. -/
theorem size_factorVBitCircuit_le {m B s : ℕ} (φ : Fin m → Fin B) (ind : Fin m → Fin s × Fin s)
    (i : Fin B) (l : Fin s) (a : ℕ) :
    (factorVBitCircuit φ ind i l a).size ≤
      1 + m * (5 + 2 * m + m * (40 * Nat.clog 2 (m + 1)) +
        Nat.clog 2 (m + 1) * (20 * Nat.clog 2 (m + 1) + 3)) :=
  (size_orTree_ofFn_le (factorVLeafCircuit φ ind i l a)
    (S := 4 + 2 * m + m * (40 * Nat.clog 2 (m + 1)) +
      Nat.clog 2 (m + 1) * (20 * Nat.clog 2 (m + 1) + 3)) fun j => by
    dsimp only [factorVLeafCircuit]
    split_ifs
    · have := size_activeRankEqCircuit_le φ j a
      simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, andGate2,
        Circuit.size_oneGate]
      omega
    · simp only [Circuit.size_oneGate]; omega).trans_eq (by ring)

/-! ### 4. Markov and Chernoff-union tail bounds (JLS21 Claim 4.4) -/

/-- Output indices `j : Fin m` depending on at least one nonzero LPN error coordinate `e i ≠ 0`. -/
@[expose] def badOutputs {n m p : ℕ} (vars : Fin m → Finset (Fin n)) (e : Fin n → ZMod p) :
    Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ i ∈ vars j, e i ≠ 0

/-- Membership characterization for `badOutputs`. -/
@[simp, scoped grind =]
theorem mem_badOutputs {n m p : ℕ} (vars : Fin m → Finset (Fin n)) (e : Fin n → ZMod p)
    (j : Fin m) : j ∈ badOutputs vars e ↔ ∃ i ∈ vars j, e i ≠ 0 := by simp [badOutputs]

/-- JLS21 Section 4 validity flag (`true` iff `|BAD| ≤ T`, `UnderCapacity`, and `≤ t` bad per
bucket). -/
@[expose] def bucketFlag (P : BucketParams) (φ : Fin P.outLen → Fin P.numBuckets)
    (bad : Finset (Fin P.outLen)) : Bool :=
  decide (bad.card ≤ P.badCap ∧ UnderCapacity φ P.capacity ∧
    ∀ i : Fin P.numBuckets, (bucketFiber φ i ∩ bad).card ≤ P.rankCap)

/-- When `bucketFlag = true`, all three JLS21 goodness invariants hold. -/
theorem bucketFlag_eq_true_iff (P : BucketParams) (φ : Fin P.outLen → Fin P.numBuckets)
    (bad : Finset (Fin P.outLen)) :
    bucketFlag P φ bad = true ↔
      bad.card ≤ P.badCap ∧ UnderCapacity φ P.capacity ∧
        ∀ i : Fin P.numBuckets, (bucketFiber φ i ∩ bad).card ≤ P.rankCap := by
  rw [bucketFlag, decide_eq_true_eq]

private def maskCircuit {m : ℕ} (mask : Fin m → Bool) : Circuit signature m m :=
  Circuit.pi fun j : Fin m =>
    if mask j then Circuit.wiring signature fun _ => j
    else Circuit.oneGate (.const false) Fin.elim0

private theorem weight_maskCircuit_eq {m B : ℕ} (φ : Fin m → Fin B) (i : Fin B)
    (act : BitString m) :
    BitString.weight ((maskCircuit (fun j => decide (φ j = i))).eval interpretation act) =
      (bucketFiber φ i ∩ Finset.univ.filter fun j => act j = true).card := by
  have hev (j : Fin m) :
      (maskCircuit (fun k => decide (φ k = i))).eval interpretation act j =
        (decide (φ j = i) && act j) := by
    simp only [maskCircuit, Circuit.eval_pi]
    split_ifs with h <;> simp [h, Circuit.eval_oneGate, interpretation]
  rw [BitString.weight_eq_sum_toNat]
  have hfilt : (bucketFiber φ i ∩ Finset.univ.filter fun j => act j = true).card =
      (Finset.univ.filter fun j : Fin m => φ j = i ∧ act j = true).card :=
    congrArg Finset.card (Finset.ext fun j => by simp)
  rw [hfilt, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hev j]
  by_cases hφ : φ j = i <;> cases act j <;> simp [hφ]

/-- Certified `O(log (m + B))`-depth De Morgan circuit computing `bucketFlag` from `act`. -/
def bucketFlagCircuit (P : BucketParams) (φ : Fin P.outLen → Fin P.numBuckets) :
    Circuit signature P.outLen 1 :=
  if UnderCapacity φ P.capacity then
    andGate2.comp
      (((Circuit.oneGate Op.not id).comp
          (thresholdDeMorganCircuit P.outLen (P.badCap + 1))).append
        (andTreeCircuit (List.ofFn fun i : Fin P.numBuckets =>
          ((Circuit.oneGate Op.not id).comp
            (thresholdDeMorganCircuit P.outLen (P.rankCap + 1))).comp
              (maskCircuit fun j => decide (φ j = i)))))
  else Circuit.oneGate (.const false) Fin.elim0

/-- `bucketFlagCircuit P φ` computes `bucketFlag P φ {j | act j = true}` identically. -/
theorem eval_bucketFlagCircuit (P : BucketParams) (φ : Fin P.outLen → Fin P.numBuckets)
    (act : BitString P.outLen) :
    (bucketFlagCircuit P φ).eval interpretation act 0 =
      bucketFlag P φ (Finset.univ.filter fun j => act j = true) := by
  have hwt : BitString.weight act = (Finset.univ.filter fun j => act j = true).card := by
    rw [BitString.weight_eq_sum_toNat, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => by cases act j <;> rfl
  have hnot (b : ℕ) (x : BitString P.outLen) :
      ((Circuit.oneGate (σ := signature) Op.not id).comp
        (thresholdDeMorganCircuit P.outLen (b + 1))).eval interpretation x 0 =
        decide (BitString.weight x ≤ b) := by
    simp only [Circuit.eval_comp, Circuit.eval_oneGate, eval_thresholdDeMorganCircuit,
      interpretation, single_apply, threshold_apply, id_eq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_le,
      Nat.lt_succ_iff]
  dsimp only [bucketFlagCircuit]
  split_ifs with hcap
  · rw [Circuit.eval_comp, Circuit.eval_append, eval_andGate2, hnot, hwt, eval_andTreeCircuit,
      Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      bucketFlag_eq_true_iff]
    constructor
    · rintro ⟨hbad, hall⟩
      refine ⟨hbad, hcap, fun i => ?_⟩
      have hi := hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simpa only [Circuit.eval_comp, hnot, weight_maskCircuit_eq, decide_eq_true_eq] using hi
    · rintro ⟨hbad, -, hrank⟩
      refine ⟨hbad, fun C hC => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
      simpa only [Circuit.eval_comp, hnot, weight_maskCircuit_eq, decide_eq_true_eq] using hrank i
  · rw [Circuit.eval_oneGate, interpretation, Bool.false_eq, Bool.eq_false_iff]
    intro h
    exact hcap ((bucketFlag_eq_true_iff P φ _).mp h).2.1

/-- `bucketFlagCircuit P φ` has depth `≤ 5 + 23 * ⌈log₂ (m + 1)⌉ + ⌈log₂ B⌉`. -/
theorem depth_bucketFlagCircuit_le (P : BucketParams) (φ : Fin P.outLen → Fin P.numBuckets) :
    (bucketFlagCircuit P φ).depth ≤
      5 + 23 * Nat.clog 2 (P.outLen + 1) + Nat.clog 2 P.numBuckets := by
  dsimp only [bucketFlagCircuit]
  split_ifs
  · have hnot (b : ℕ) :
        ((Circuit.oneGate (σ := signature) Op.not id).comp
          (thresholdDeMorganCircuit P.outLen (b + 1))).depth ≤
            3 + 23 * Nat.clog 2 (P.outLen + 1) := by
      have := depth_thresholdDeMorganCircuit_le P.outLen (b + 1)
      circuit_bound
    have hleaf : ∀ C ∈ List.ofFn (fun i : Fin P.numBuckets =>
        ((Circuit.oneGate Op.not id).comp
          (thresholdDeMorganCircuit P.outLen (P.rankCap + 1))).comp
            (maskCircuit fun j => decide (φ j = i))),
        C.depth ≤ 4 + 23 * Nat.clog 2 (P.outLen + 1) := by
      intro C hC
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
      have hmask : (maskCircuit fun j => decide (φ j = i)).depth ≤ 1 := by
        circuit_bound [maskCircuit]
      have := hnot P.rankCap
      circuit_bound
    have htree := depth_andTreeCircuit_le _ hleaf
    rw [List.length_ofFn] at htree
    exact (depth_and2_comp_append_le _ _ (hnot P.badCap) htree).trans (by omega)
  · simp only [Circuit.depth_oneGate]
    omega

/-- `bucketFlagCircuit P φ` has polynomial size `O((B + 1) * m * log m)`. -/
theorem size_bucketFlagCircuit_le (P : BucketParams) (φ : Fin P.outLen → Fin P.numBuckets) :
    (bucketFlagCircuit P φ).size ≤
      7 + P.outLen + 40 * P.outLen * Nat.clog 2 (P.outLen + 1) +
        Nat.clog 2 (P.outLen + 1) * (20 * Nat.clog 2 (P.outLen + 1) + 6) +
        P.numBuckets * (6 + 2 * P.outLen + 40 * P.outLen * Nat.clog 2 (P.outLen + 1) +
          Nat.clog 2 (P.outLen + 1) * (20 * Nat.clog 2 (P.outLen + 1) + 6)) := by
  dsimp only [bucketFlagCircuit]
  split_ifs
  · have hbad := size_thresholdDeMorganCircuit_le P.outLen (P.badCap + 1)
    have hrk := size_thresholdDeMorganCircuit_le P.outLen (P.rankCap + 1)
    set W := Nat.clog 2 (P.outLen + 1)
    set S := 5 + 2 * P.outLen + 40 * P.outLen * W + W * (20 * W + 6)
    have htree := size_balanced_gate1_le andGate2 (Circuit.oneGate (.const true) Fin.elim0)
      (by simp [andGate2]) (by simp)
      (List.ofFn fun i : Fin P.numBuckets =>
        ((Circuit.oneGate Op.not id).comp
          (thresholdDeMorganCircuit P.outLen (P.rankCap + 1))).comp
            (maskCircuit fun j => decide (φ j = i))) (S := S)
      fun C hC => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
        have hmask : (maskCircuit fun j => decide (φ j = i)).size ≤ P.outLen := by
          rw [maskCircuit, Circuit.size_pi]
          exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ => by split_ifs <;> simp).trans
            (by simp)
        simp only [Circuit.size_comp, Circuit.size_oneGate]
        dsimp only [S]
        omega
    simp only [Circuit.size_comp, Circuit.size_append, andGate2, Circuit.size_oneGate,
      andTreeCircuit] at htree ⊢
    rw [List.length_ofFn] at htree
    have hS1 : S + 1 = 6 + 2 * P.outLen + 40 * P.outLen * W + W * (20 * W + 6) := by
      dsimp only [S]
      omega
    rw [hS1] at htree
    omega
  · simp only [Circuit.size_oneGate]
    omega

/-- Flag-gated `O(log (m + B))`-depth De Morgan circuit computing entry `(k, a)` of the honest
`SdSamp'` factor `U_i` (`if flag then factorU else 0`). -/
def gatedFactorUBitCircuit (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (k : Fin P.matDim) (a : ℕ) :
    Circuit signature P.outLen 1 :=
  andGate2.comp ((bucketFlagCircuit P φ).append
    (factorUBitCircuit φ (canonicalSlot (s := P.matDim) φ) i k a))

/-- `gatedFactorUBitCircuit` computes `bucketFlag && factorUBitCircuit` identically. -/
theorem eval_gatedFactorUBitCircuit (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (k : Fin P.matDim) (a : ℕ)
    (act : BitString P.outLen) :
    (gatedFactorUBitCircuit P φ i k a).eval interpretation act 0 =
      (bucketFlag P φ (Finset.univ.filter fun j => act j = true) &&
        decide (∃ j : Fin P.outLen, φ j = i ∧ act j = true ∧ activeRank φ act j = a ∧
          (canonicalSlot (s := P.matDim) φ j).1 = k)) := by
  simp only [gatedFactorUBitCircuit, Circuit.eval_comp, Circuit.eval_append, eval_andGate2,
    eval_bucketFlagCircuit, eval_factorUBitCircuit]

/-- `gatedFactorUBitCircuit` has logarithmic depth `≤ 6 + 23 * ⌈log₂ (m + 1)⌉ + ⌈log₂ B⌉`. -/
theorem depth_gatedFactorUBitCircuit_le (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (k : Fin P.matDim) (a : ℕ) :
    (gatedFactorUBitCircuit P φ i k a).depth ≤
      6 + 23 * Nat.clog 2 (P.outLen + 1) + Nat.clog 2 P.numBuckets := by
  exact (depth_and2_comp_append_le _ _ (depth_bucketFlagCircuit_le P φ)
    (depth_factorUBitCircuit_le φ (canonicalSlot (s := P.matDim) φ) i k a)).trans (by omega)

/-- `gatedFactorUBitCircuit` has size at most
`1 + (bucketFlagCircuit P φ).size + (factorUBitCircuit ...).size`. -/
theorem size_gatedFactorUBitCircuit_le (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (k : Fin P.matDim) (a : ℕ) :
    (gatedFactorUBitCircuit P φ i k a).size ≤
      1 + (bucketFlagCircuit P φ).size +
        (factorUBitCircuit φ (canonicalSlot (s := P.matDim) φ) i k a).size := by
  simp only [gatedFactorUBitCircuit, Circuit.size_comp, Circuit.size_append, andGate2,
    Circuit.size_oneGate]
  omega

/-- Flag-gated `O(log (m + B))`-depth De Morgan circuit computing one bit of entry `(a, l)` of the
honest `SdSamp'` factor `V_i` (`if flag then factorV else 0`). -/
def gatedFactorVBitCircuit (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (l : Fin P.matDim) (a : ℕ) :
    Circuit signature (P.outLen + P.outLen) 1 :=
  andGate2.comp
    (((bucketFlagCircuit P φ).comp (Circuit.wiring signature (Fin.castAdd P.outLen))).append
      (factorVBitCircuit φ (canonicalSlot (s := P.matDim) φ) i l a))

/-- `gatedFactorVBitCircuit` computes `bucketFlag && factorVBitCircuit` identically. -/
theorem eval_gatedFactorVBitCircuit (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (l : Fin P.matDim) (a : ℕ)
    (act corrBit : BitString P.outLen) :
    (gatedFactorVBitCircuit P φ i l a).eval interpretation (Fin.append act corrBit) 0 =
      (bucketFlag P φ (Finset.univ.filter fun j => act j = true) &&
        decide (∃ j : Fin P.outLen, φ j = i ∧ act j = true ∧ activeRank φ act j = a ∧
          (canonicalSlot (s := P.matDim) φ j).2 = l ∧ corrBit j = true)) := by
  simp only [gatedFactorVBitCircuit, Circuit.eval_comp, Circuit.eval_append, eval_andGate2,
    Circuit.eval_wiring, Function.comp_def, Fin.append_left, eval_bucketFlagCircuit,
    eval_factorVBitCircuit]

/-- `gatedFactorVBitCircuit` has logarithmic depth `≤ 6 + 23 * ⌈log₂ (m + 1)⌉ + ⌈log₂ B⌉`. -/
theorem depth_gatedFactorVBitCircuit_le (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (l : Fin P.matDim) (a : ℕ) :
    (gatedFactorVBitCircuit P φ i l a).depth ≤
      6 + 23 * Nat.clog 2 (P.outLen + 1) + Nat.clog 2 P.numBuckets := by
  have hfl : ((bucketFlagCircuit P φ).comp
      (Circuit.wiring signature (Fin.castAdd P.outLen))).depth ≤
      5 + 23 * Nat.clog 2 (P.outLen + 1) + Nat.clog 2 P.numBuckets := by
    have := depth_bucketFlagCircuit_le P φ
    circuit_bound
  exact (depth_and2_comp_append_le _ _ hfl
    (depth_factorVBitCircuit_le φ (canonicalSlot (s := P.matDim) φ) i l a)).trans (by omega)

/-- `gatedFactorVBitCircuit` has size at most
`1 + (bucketFlagCircuit P φ).size + (factorVBitCircuit ...).size`. -/
theorem size_gatedFactorVBitCircuit_le (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (i : Fin P.numBuckets) (l : Fin P.matDim) (a : ℕ) :
    (gatedFactorVBitCircuit P φ i l a).size ≤
      1 + (bucketFlagCircuit P φ).size +
        (factorVBitCircuit φ (canonicalSlot (s := P.matDim) φ) i l a).size := by
  simp only [gatedFactorVBitCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    andGate2, Circuit.size_oneGate]
  omega

private theorem prob_pi_coord_ne_zero_le {n p : ℕ} [NeZero p] {r : ℝ≥0} (hr : r ≤ 1) (i : Fin n) :
    ((PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr).toOuterMeasure
      {e : Fin n → ZMod p | e i ≠ 0}).toReal ≤ (r : ℝ) := by
  have h1 :
      ((bernoulliFieldNoise p r hr).toOuterMeasure {x : ZMod p | x ≠ 0}).toReal ≤ (r : ℝ) := by
    have hcompl : {x : ZMod p | x ≠ 0} = ({(0 : ZMod p)} : Set (ZMod p))ᶜ :=
      Set.ext fun _ => by simp
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (bernoulliFieldNoise p r hr)
      {(0 : ZMod p)}
    have h0 : ((bernoulliFieldNoise p r hr).toOuterMeasure {(0 : ZMod p)}).toReal =
        (1 - (r : ℝ)) + (r : ℝ) / p := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simpa using bernoulliFieldNoise_apply_zero p r hr
    rw [hcompl]
    linarith [show (0 : ℝ) ≤ (r : ℝ) / p by positivity]
  have hmap := Cslib.Probability.PMF.pi_map_eval (fun _ : Fin n => bernoulliFieldNoise p r hr) i
  have hpre : (PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr).toOuterMeasure
      {e : Fin n → ZMod p | e i ≠ 0} =
      (bernoulliFieldNoise p r hr).toOuterMeasure {x : ZMod p | x ≠ 0} := by
    conv_rhs => rw [← hmap]
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rwa [hpre]

/-- **JLS21 Claim 4.4, Bound 1 (Markov on `|BAD|`)**: under i.i.d. sparse Bernoulli noise of rate
`r` and `c`-local dependency sets, `Pr[badCap < |badOutputs vars e|] ≤ (m * c * r)/(badCap + 1)`. -/
theorem prob_badOutputs_gt_le {n m p c badCap : ℕ} [NeZero p] {r : ℝ≥0} (hr : r ≤ 1)
    (vars : Fin m → Finset (Fin n)) (hloc : ∀ j, (vars j).card ≤ c) :
    ((PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr).toOuterMeasure
      {e : Fin n → ZMod p | badCap < (badOutputs vars e).card}).toReal ≤
      (m : ℝ) * (c : ℝ) * (r : ℝ) / ((badCap : ℝ) + 1) := by
  let μ := PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (badCap : ℝ) + 1)]
  have hmarkov :
      ((badCap : ℝ) + 1) * (μ.toOuterMeasure {e | badCap < (badOutputs vars e).card}).toReal ≤
        ∑ e, (μ e).toReal * ((badOutputs vars e).card : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hgt : badCap < (badOutputs vars e).card
    · simp only [Set.mem_ofPred_eq, hgt, ↓reduceIte]
      nlinarith [ENNReal.toReal_nonneg (a := μ e),
        show (badCap : ℝ) + 1 ≤ ((badOutputs vars e).card : ℝ) by exact_mod_cast hgt]
    · simp only [Set.mem_ofPred_eq, hgt, ↓reduceIte, mul_zero]
      positivity
  have hexp : ∑ e, (μ e).toReal * ((badOutputs vars e).card : ℝ) =
      ∑ j : Fin m, (μ.toOuterMeasure {e | j ∈ badOutputs vars e}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Set.mem_ofPred_eq, Finset.sum_boole]
    exact congrArg (fun s : Finset (Fin m) => (s.card : ℝ)) (Finset.ext fun _ => by simp)
  have hsum : ∑ j : Fin m, (μ.toOuterMeasure {e | j ∈ badOutputs vars e}).toReal ≤
      (m : ℝ) * (c : ℝ) * (r : ℝ) :=
    (Finset.sum_le_sum fun j _ =>
      (Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul μ (vars j)
        (fun i => {e : Fin n → ZMod p | e i ≠ 0}) (E := {e | j ∈ badOutputs vars e})
        (c := (r : ℝ)) (fun e he => (mem_badOutputs vars e j).mp he)
        (fun i _ => prob_pi_coord_ne_zero_le hr i)).trans
        (mul_le_mul_of_nonneg_right (show ((vars j).card : ℝ) ≤ c by exact_mod_cast hloc j)
          r.coe_nonneg)).trans_eq
      (by simp [mul_assoc])
  linarith

private theorem prob_singleBucket_subset_gt_le {m B : ℕ} [NeZero B] (S : Finset (Fin m))
    (i : Fin B) (K : ℕ) :
    ((PMF.uniformOfFintype (Fin m → Fin B)).toOuterMeasure
      {φ : Fin m → Fin B | K < (bucketFiber φ i ∩ S).card}).toReal ≤
      Real.exp (-(K + 1 : ℝ) + ((S.card : ℝ) / B) * (Real.exp 1 - 1)) := by
  let p : Fin m → PMF (Fin B) := fun _ => PMF.uniformOfFintype (Fin B)
  let score : Fin m → Fin B → ℝ := fun j b => if j ∈ S ∧ b = i then 1 else 0
  have hmean : ∑ j : Fin m, ∑ b : Fin B, (p j b).toReal * score j b = (S.card : ℝ) / B := by
    have hcoord (j : Fin m) :
        ∑ b : Fin B, (p j b).toReal * score j b = if j ∈ S then (B : ℝ)⁻¹ else 0 := by
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, score, true_and, p]
        rw [Finset.sum_eq_single i (fun _ _ hb => by simp [hb])
          (fun hnot => absurd (Finset.mem_univ i) hnot)]
        simp [PMF.uniformOfFintype_apply]
      · simp [hj, score]
    simp_rw [hcoord, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hch := Cslib.Probability.PMF.pi_sum_ge_le_exp p score
    (fun j b _ => by dsimp only [score]; split_ifs <;> norm_num) (t := 1) zero_le_one (K + 1 : ℝ)
  rw [hmean, neg_one_mul] at hch
  rw [← Cslib.Probability.PMF.pi_uniformOfFintype (α := fun _ : Fin m => Fin B)]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (PMF.pi p) fun φ hφ => ?_).trans hch
  simp only [Set.mem_ofPred_eq, score, Finset.sum_boole] at hφ ⊢
  have hcard : (Finset.univ.filter fun j : Fin m => j ∈ S ∧ φ j = i) = bucketFiber φ i ∩ S :=
    Finset.ext fun _ => by simp [and_comm]
  rw [hcard]
  exact_mod_cast hφ

/-- **JLS21 Claim 4.4, Bound 2 (bad outputs per bucket)**: for any subset `S` with `2 * |S| ≤ B`,
`Pr_φ[∃ i, rankCap < |(bucketFiber φ i ∩ S)|] ≤ B * exp (-rankCap)`. -/
theorem prob_badBucketOverflow_le {m B rankCap : ℕ} [NeZero B] (S : Finset (Fin m))
    (hS : 2 * S.card ≤ B) :
    ((PMF.uniformOfFintype (Fin m → Fin B)).toOuterMeasure
      {φ : Fin m → Fin B | ∃ i : Fin B, rankCap < (bucketFiber φ i ∩ S).card}).toReal ≤
      (B : ℝ) * Real.exp (-(rankCap : ℝ)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have hmean : ((S.card : ℝ) / B) * (Real.exp 1 - 1) ≤ 1 := by
    have hratio : (S.card : ℝ) / B ≤ 1 / 2 := (div_le_div_iff₀ hBpos two_pos).mpr (by cast_linarith)
    have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) / B := by positivity
    cast_nlinarith [Real.exp_one_lt_d9, Real.add_one_le_exp (1 : ℝ)]
  have hper (i : Fin B) :
      ((PMF.uniformOfFintype (Fin m → Fin B)).toOuterMeasure
        {φ | rankCap < (bucketFiber φ i ∩ S).card}).toReal ≤ Real.exp (-(rankCap : ℝ)) :=
    (prob_singleBucket_subset_gt_le S i rankCap).trans (Real.exp_le_exp.mpr (by linarith))
  simpa using Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul
    (PMF.uniformOfFintype (Fin m → Fin B)) Finset.univ
    (fun i : Fin B => {φ : Fin m → Fin B | rankCap < (bucketFiber φ i ∩ S).card})
    (E := {φ : Fin m → Fin B | ∃ i : Fin B, rankCap < (bucketFiber φ i ∩ S).card})
    (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩) (fun i _ => hper i)

/-- **JLS21 Claim 4.4, Bound 3 (bucket capacity overflow)**: whenever `4 * m ≤ B * cap`,
`Pr_φ[¬ UnderCapacity φ cap] ≤ B * exp (-(cap / 2))`. -/
theorem prob_capacityOverflow_le {m B cap : ℕ} [NeZero B] (hcap : 4 * m ≤ B * cap) :
    ((PMF.uniformOfFintype (Fin m → Fin B)).toOuterMeasure
      {φ : Fin m → Fin B | ¬ UnderCapacity φ cap}).toReal ≤
      (B : ℝ) * Real.exp (-((cap : ℝ) / 2)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have hmean : ((m : ℝ) / B) * (Real.exp 1 - 1) ≤ (cap : ℝ) / 2 := by
    have h4 : (4 : ℝ) * m ≤ (B : ℝ) * cap := by exact_mod_cast hcap
    have hratio : (m : ℝ) / B ≤ (cap : ℝ) / 4 :=
      (div_le_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) / B := by positivity
    nlinarith [Real.exp_one_lt_d9, Real.add_one_le_exp (1 : ℝ)]
  have hper (i : Fin B) :
      ((PMF.uniformOfFintype (Fin m → Fin B)).toOuterMeasure
        {φ | cap < (bucketFiber φ i).card}).toReal ≤ Real.exp (-((cap : ℝ) / 2)) := by
    have h1 := prob_singleBucket_subset_gt_le (Finset.univ : Finset (Fin m)) i cap
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  simpa using Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul
    (PMF.uniformOfFintype (Fin m → Fin B)) Finset.univ
    (fun i : Fin B => {φ : Fin m → Fin B | cap < (bucketFiber φ i).card})
    (E := {φ : Fin m → Fin B | ¬ UnderCapacity φ cap})
    (fun φ hnot => by
      simp only [Set.mem_ofPred_eq, UnderCapacity, not_forall, not_le] at hnot
      obtain ⟨i, hi⟩ := hnot
      exact ⟨i, Finset.mem_univ i, hi⟩) (fun i _ => hper i)

private theorem prob_joint_badBucketOverflow_le {n p : ℕ} [NeZero p] {r : ℝ≥0} (hr : r ≤ 1)
    (P : BucketParams) [NeZero P.numBuckets] (vars : Fin P.outLen → Finset (Fin n))
    (hbad : 2 * P.badCap ≤ P.numBuckets) :
    let μΦ := PMF.uniformOfFintype (Fin P.outLen → Fin P.numBuckets)
    let μE := PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr
    ((μΦ.bind fun φ => μE.map fun e => (φ, e)).toOuterMeasure
      {q | (badOutputs vars q.2).card ≤ P.badCap ∧
        ∃ i : Fin P.numBuckets,
          P.rankCap < (bucketFiber q.1 i ∩ badOutputs vars q.2).card}).toReal ≤
      (P.numBuckets : ℝ) * Real.exp (-(P.rankCap : ℝ)) := by
  intro μΦ μE
  have hjoint (φ : Fin P.outLen → Fin P.numBuckets) (e : Fin n → ZMod p) :
      ((μΦ.bind fun φ' => μE.map fun e' => (φ', e')) (φ, e)).toReal =
        (μΦ φ).toReal * (μE e).toReal := by
    rw [← ENNReal.toReal_mul]
    congr 1
    simp only [PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single φ (fun _ h => by simp [h.symm]),
      tsum_eq_single e (fun _ h => by simp [h.symm])]
    simp
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type_right]
  refine (Finset.sum_le_sum fun e _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μE, one_mul])
  by_cases hcard : (badOutputs vars e).card ≤ P.badCap
  · refine (Finset.sum_congr rfl fun φ _ => ?_).trans_le
      (by
        rw [← Finset.mul_sum, ← Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        exact mul_le_mul_of_nonneg_left
          (prob_badBucketOverflow_le (badOutputs vars e) ((Nat.mul_le_mul_left 2 hcard).trans hbad))
          ENNReal.toReal_nonneg)
    simp only [Set.mem_ofPred_eq, hcard, true_and, hjoint]
    split_ifs <;> ring
  · simp only [Set.mem_ofPred_eq, hcard, false_and, ↓reduceIte, Finset.sum_const_zero]
    positivity

private theorem prob_bucketFlag_false_eq {n p : ℕ} [NeZero p] {r : ℝ≥0} (hr : r ≤ 1)
    (P : BucketParams) [NeZero P.numBuckets] (vars : Fin P.outLen → Finset (Fin n)) :
    let μΦ := PMF.uniformOfFintype (Fin P.outLen → Fin P.numBuckets)
    let μE := PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr
    ((μΦ.bind fun φ => μE.map fun e => bucketFlag P φ (badOutputs vars e)) false).toReal =
      ((μΦ.bind fun φ => μE.map fun e => (φ, e)).toOuterMeasure
        {q | bucketFlag P q.1 (badOutputs vars q.2) = false}).toReal := by
  intro μΦ μE
  set joint := μΦ.bind fun φ => μE.map fun e => (φ, e)
  have hmap : (μΦ.bind fun φ => μE.map fun e => bucketFlag P φ (badOutputs vars e)) =
      joint.map fun q => bucketFlag P q.1 (badOutputs vars q.2) := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, hmap, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]]
  exact Finset.sum_congr rfl fun q _ => by
    by_cases h : bucketFlag P q.1 (badOutputs vars q.2) = false <;> simp [h]

/-- **Combined JLS21 Claim 4.4 failure bound**: under independent uniform `φ : Fin m → Fin B` and
i.i.d. sparse Bernoulli noise `e`, `Pr[bucketFlag P φ (badOutputs vars e) = false]` is at most
`(m * c * r) / (badCap + 1) + 2 * B * exp (-rankCap)`. -/
theorem prob_bucketFlag_false_le {n p c : ℕ} [NeZero p] {r : ℝ≥0} (hr : r ≤ 1)
    (P : BucketParams) [NeZero P.numBuckets]
    (vars : Fin P.outLen → Finset (Fin n)) (hloc : ∀ j, (vars j).card ≤ c)
    (hbad : 2 * P.badCap ≤ P.numBuckets) (hcap : 4 * P.outLen ≤ P.numBuckets * P.capacity)
    (hrc : 2 * P.rankCap ≤ P.capacity) :
    (((PMF.uniformOfFintype (Fin P.outLen → Fin P.numBuckets)).bind fun φ =>
        (PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr).map fun e =>
          bucketFlag P φ (badOutputs vars e)) false).toReal ≤
      (P.outLen : ℝ) * (c : ℝ) * (r : ℝ) / ((P.badCap : ℝ) + 1) +
        2 * (P.numBuckets : ℝ) * Real.exp (-(P.rankCap : ℝ)) := by
  let μΦ := PMF.uniformOfFintype (Fin P.outLen → Fin P.numBuckets)
  let μE := PMF.pi fun _ : Fin n => bernoulliFieldNoise p r hr
  let joint := μΦ.bind fun φ => μE.map fun e => (φ, e)
  let E₁ := {q : (Fin P.outLen → Fin P.numBuckets) × (Fin n → ZMod p) |
    P.badCap < (badOutputs vars q.2).card}
  let E₂ := {q : (Fin P.outLen → Fin P.numBuckets) × (Fin n → ZMod p) |
    ¬ UnderCapacity q.1 P.capacity}
  let E₃ := {q : (Fin P.outLen → Fin P.numBuckets) × (Fin n → ZMod p) |
    (badOutputs vars q.2).card ≤ P.badCap ∧
      ∃ i : Fin P.numBuckets, P.rankCap < (bucketFiber q.1 i ∩ badOutputs vars q.2).card}
  have hcover : ∀ q ∈ {q | bucketFlag P q.1 (badOutputs vars q.2) = false},
      q ∈ E₁ ∨ q ∈ (E₂ ∪ E₃) := fun q hq => by
    have hne := (bucketFlag_eq_true_iff _ _ _).not.mp (Bool.eq_false_iff.mp hq)
    by_cases h1 : (badOutputs vars q.2).card ≤ P.badCap
    · by_cases h2 : UnderCapacity q.1 P.capacity
      · refine Or.inr (Or.inr ⟨h1, ?_⟩)
        by_contra h3
        push Not at h3
        exact hne ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl h2)
    · exact Or.inl (Nat.lt_of_not_le h1)
  have h1 : (joint.toOuterMeasure E₁).toReal ≤
      (P.outLen : ℝ) * (c : ℝ) * (r : ℝ) / ((P.badCap : ℝ) + 1) := by
    have hmarg : joint.map Prod.snd = μE := by
      simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
      exact PMF.map_id μE
    have hpre : joint.toOuterMeasure E₁ =
        μE.toOuterMeasure {e | P.badCap < (badOutputs vars e).card} := by
      rw [← hmarg, PMF.toOuterMeasure_map_apply]
      rfl
    exact hpre.symm ▸ prob_badOutputs_gt_le hr vars hloc
  have h2 :
      (joint.toOuterMeasure E₂).toReal ≤ (P.numBuckets : ℝ) * Real.exp (-(P.rankCap : ℝ)) := by
    have hmarg : joint.map Prod.fst = μΦ := by
      simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
      simp_rw [show ∀ φ : Fin P.outLen → Fin P.numBuckets, μE.map (fun _ => φ) = PMF.pure φ from
        PMF.map_const μE]
      exact PMF.bind_pure μΦ
    have hpre : joint.toOuterMeasure E₂ =
        μΦ.toOuterMeasure {φ | ¬ UnderCapacity φ P.capacity} := by
      rw [← hmarg, PMF.toOuterMeasure_map_apply]
      rfl
    have h2' : (2 : ℝ) * P.rankCap ≤ P.capacity := by exact_mod_cast hrc
    exact hpre.symm ▸ (prob_capacityOverflow_le hcap).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))
  have hu1 :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_le_add joint (s := E₁) (t := E₂ ∪ E₃) hcover
  have hu2 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_add joint (E := E₂ ∪ E₃) (s := E₂)
    (t := E₃) fun _ hq => hq
  rw [prob_bucketFlag_false_eq hr P vars]
  linarith [prob_joint_badBucketOverflow_le (p := p) hr P vars hbad]

/-! ### 5. Concrete integer-root JLS21 bucket parameter schedule -/

/-- Concrete integer-root bucket parameters for JLS21 Section 4 (`L = max 1 (Nat.nthRoot q ℓ)`). -/
@[expose] def jlsBucketParams (q m ℓ κ : ℕ) : BucketParams :=
  let L := max 1 (Nat.nthRoot q ℓ)
  { outLen := m
    numBuckets := (m * κ) / (L * L) + 2
    matDim := 2 * κ * L + 2
    rankCap := κ
    badCap := (m * (Nat.log 2 (κ + 2) + 1)) / (L * L) + 1 }

/-- `jlsBucketParams` always has a strictly positive number of buckets (`≥ 2`). -/
instance instNeZeroJlsBucketParamsNumBuckets (q m ℓ κ : ℕ) :
    NeZero (jlsBucketParams q m ℓ κ).numBuckets := ⟨by simp [jlsBucketParams]⟩

/-- `jlsBucketParams` always has a strictly positive matrix dimension (`≥ 2`). -/
instance instNeZeroJlsBucketParamsMatDim (q m ℓ κ : ℕ) :
    NeZero (jlsBucketParams q m ℓ κ).matDim := ⟨by simp [jlsBucketParams]⟩

/-- Capacity condition `4 * outLen ≤ numBuckets * capacity` holds for all `κ ≥ 1`. -/
theorem jlsBucketParams_four_mul_outLen_le (q m ℓ κ : ℕ) (hκ : 1 ≤ κ) :
    4 * (jlsBucketParams q m ℓ κ).outLen ≤
      (jlsBucketParams q m ℓ κ).numBuckets * (jlsBucketParams q m ℓ κ).capacity := by
  dsimp only [jlsBucketParams, BucketParams.capacity]
  set L := max 1 (Nat.nthRoot q ℓ)
  have hL : 1 ≤ L := le_max_left 1 _
  have hdiv : m * κ ≤ ((m * κ) / (L * L) + 2) * (L * L) := by
    have hlt := Nat.lt_div_mul_add (a := m * κ) (b := L * L) (Nat.mul_pos hL hL)
    nlinarith
  have hmat : 4 * (L * L) ≤ (2 * κ * L + 2) * (2 * κ * L + 2) := by
    have h1 : 2 * L ≤ 2 * κ * L + 2 := by nlinarith
    nlinarith
  nlinarith [Nat.le_mul_of_pos_right m hκ]

/-- Rank-cap condition `2 * rankCap ≤ capacity` holds for all `κ`. -/
theorem jlsBucketParams_two_mul_rankCap_le (q m ℓ κ : ℕ) :
    2 * (jlsBucketParams q m ℓ κ).rankCap ≤ (jlsBucketParams q m ℓ κ).capacity := by
  dsimp only [jlsBucketParams, BucketParams.capacity]
  have hL : 1 ≤ max 1 (Nat.nthRoot q ℓ) := le_max_left 1 _
  have h1 : 2 * κ ≤ 2 * κ * max 1 (Nat.nthRoot q ℓ) + 2 := by nlinarith
  nlinarith

/-- Bad-cap condition `2 * badCap ≤ numBuckets` holds whenever `2 * (log₂ (κ + 2) + 1) ≤ κ`. -/
theorem jlsBucketParams_two_mul_badCap_le (q m ℓ κ : ℕ)
    (hκ : 2 * (Nat.log 2 (κ + 2) + 1) ≤ κ) :
    2 * (jlsBucketParams q m ℓ κ).badCap ≤ (jlsBucketParams q m ℓ κ).numBuckets := by
  dsimp only [jlsBucketParams]
  set L := max 1 (Nat.nthRoot q ℓ)
  have hLL : 0 < L * L := Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _)
  have h1 : 2 * ((m * (Nat.log 2 (κ + 2) + 1)) / (L * L)) ≤ (m * κ) / (L * L) :=
    (Nat.le_div_iff_mul_le hLL).mpr (by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)).trans (by nlinarith))
  omega

end Cslib.Crypto.Obfuscation.SPRG
