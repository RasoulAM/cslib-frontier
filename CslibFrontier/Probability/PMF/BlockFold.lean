/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.BitString

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect

/-!
# Block-Sliced Uniform Coin Folds and Unit-Interval Expectation Helpers

Generic `PMF` lemmas for adaptive `Fin.foldlM` loops consuming disjoint fixed-length slices of a
uniform coin tape via `Cslib.BitString.listBlock`, together with unit-interval real expectation
comparison and iterated-sum identities over `PMF.bind`.

## Main results

* `Cslib.Probability.PMF.bind_uniformList_mul_foldlM`: averaging a `k`-round adaptive
  `Fin.foldlM` loop over `BitString.uniformList (k * r)` into independent per-round marginals.
* `Cslib.Probability.PMF.tsum_toReal_mul_le_bind_toOuterMeasure`,
  `Cslib.Probability.PMF.tsum_bind_uniform_unit_eq`: real-valued expectation comparison and
  dependent `(pool, coins)` iterated-sum splitting for `[0, 1]`-valued integrands.

## References

Original formalization infrastructure extending `CslibFrontier.Probability.BitString`.
-/

public section

namespace Cslib.Probability.PMF

open Cslib Cslib.BitString Cslib.Probability
open scoped ENNReal

/-- The `0`-th `r`-bit block of `c0 ++ rest` is `c0` when `c0.length = r`. -/
private theorem listBlock_append_zero {α : Type*} {r : ℕ} {c0 rest : List α} (hc0 : c0.length = r) :
    BitString.listBlock r (c0 ++ rest) 0 = c0 := by
  simp [BitString.listBlock, List.take_left' hc0]

/-- The `(i + 1)`-th `r`-bit block of `c0 ++ rest` is the `i`-th block of `rest` when
`c0.length = r`. -/
private theorem listBlock_append_succ {α : Type*} {r : ℕ} {c0 rest : List α} (hc0 : c0.length = r)
    (i : ℕ) : BitString.listBlock r (c0 ++ rest) (i + 1) = BitString.listBlock r rest i := by
  simp only [BitString.listBlock, Nat.succ_mul, Nat.add_comm (i * r), ← List.drop_drop,
    List.drop_left' hc0]

private theorem bind_uniformList_add_foldlM_step {S : Type} (m r base : ℕ) (st0 : S)
    (step : ℕ → S → List Bool → PMF S) :
    (BitString.uniformList r).bind (fun c0 =>
        ((BitString.uniformList (m * r)).map (c0 ++ ·)).bind fun coins =>
          Fin.foldlM (m + 1) (fun st i =>
            step (base + i.val) st (BitString.listBlock r coins i.val)) st0) =
      (BitString.uniformList r).bind fun c0 =>
        (step base st0 c0).bind fun st1 =>
          (BitString.uniformList (m * r)).bind fun rest =>
            Fin.foldlM m (fun st i =>
              step (base + 1 + i.val) st (BitString.listBlock r rest i.val)) st1 := by
  refine bind_congr_on_support _ _ _ fun c0 hc0 => ?_
  have hc0_len : c0.length = r := BitString.length_of_mem_support_uniformList hc0
  rw [PMF.bind_map, PMF.bind_comm]
  refine congrArg _ (funext fun rest => ?_)
  dsimp only [Function.comp_apply]
  rw [Fin.foldlM_succ]
  dsimp only
  rw [PMF.monad_bind_eq_bind]
  simp only [Fin.val_zero, Nat.add_zero, listBlock_append_zero hc0_len,
    show ∀ i : Fin m, BitString.listBlock r (c0 ++ rest) i.succ.val =
      BitString.listBlock r rest i.val from fun i => listBlock_append_succ hc0_len i.val,
    show ∀ i : Fin m, base + i.succ.val = base + 1 + i.val from fun i => by
      simp only [Fin.val_succ]
      omega]

/-- Averaging a `k`-round adaptive `Fin.foldlM` loop that consumes disjoint `r`-bit coin blocks
`BitString.listBlock r coins i.val` against `BitString.uniformList (k * r)` equals marginalizing
each round over `BitString.uniformList r` independently along any preserved invariant `Inv`. -/
theorem bind_uniformList_mul_foldlM {S : Type} (k r : ℕ) (init : S)
    (Inv : ℕ → S → Prop) (hInit : Inv 0 init)
    (step : ℕ → S → List Bool → PMF S) (stepMarg : ℕ → S → PMF S)
    (hInv : ∀ i < k, ∀ st, Inv i st → ∀ c, c.length = r →
      ∀ st' ∈ (step i st c).support, Inv (i + 1) st')
    (hstep : ∀ i < k, ∀ st, Inv i st → (BitString.uniformList r).bind (step i st) = stepMarg i st) :
    (BitString.uniformList (k * r)).bind (fun coins =>
        Fin.foldlM k (fun st i => step i.val st (BitString.listBlock r coins i.val)) init) =
      Fin.foldlM k (fun st i => stepMarg i.val st) init := by
  have haux : ∀ m : ℕ, ∀ (base : ℕ) (st0 : S), Inv base st0 →
      (∀ i < m, ∀ st, Inv (base + i) st → ∀ c, c.length = r →
        ∀ st' ∈ (step (base + i) st c).support, Inv (base + i + 1) st') →
      (∀ i < m, ∀ st, Inv (base + i) st →
        (BitString.uniformList r).bind (step (base + i) st) = stepMarg (base + i) st) →
      (BitString.uniformList (m * r)).bind (fun coins =>
          Fin.foldlM m (fun st i => step (base + i.val) st (BitString.listBlock r coins i.val))
            st0) =
        Fin.foldlM m (fun st i => stepMarg (base + i.val) st) st0 := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _
      simp [Fin.foldlM_zero]
    | succ m ih =>
      intro base st0 hst0 hInv' hmarg
      rw [Nat.succ_mul, Nat.add_comm (m * r), BitString.uniformList_add, PMF.bind_bind,
        bind_uniformList_add_foldlM_step]
      have hm0 : (BitString.uniformList r).bind (step base st0) = stepMarg base st0 := by
        simpa only [Nat.add_zero] using hmarg 0 (Nat.succ_pos m) st0 hst0
      rw [← PMF.bind_bind, hm0, Fin.foldlM_succ]
      dsimp only
      rw [PMF.monad_bind_eq_bind]
      simp only [Fin.val_zero, Nat.add_zero]
      refine bind_congr_on_support _ _ _ fun st1 hst1 => ?_
      obtain ⟨c0, hc0, hs0⟩ := (PMF.mem_support_bind_iff _ _ _).mp (hm0.symm ▸ hst1)
      have hst1_inv := hInv' 0 (Nat.succ_pos m) st0 hst0 c0
        (BitString.length_of_mem_support_uniformList hc0) st1 hs0
      have hsub := ih (base + 1) st1 hst1_inv
        (fun i hi st hst c hc st' hst' => by
          have heq : base + 1 + i = base + (i + 1) := by omega
          exact heq ▸ hInv' (i + 1) (Nat.succ_lt_succ hi) st (heq ▸ hst) c hc st' (heq ▸ hst'))
        (fun i hi st hst => by
          have heq : base + 1 + i = base + (i + 1) := by omega
          exact heq ▸ hmarg (i + 1) (Nat.succ_lt_succ hi) st (heq ▸ hst))
      simpa only [show ∀ (x : S) (j : Fin m), stepMarg (base + 1 + j.val) x =
        stepMarg (base + j.succ.val) x from fun _ j => congrArg (stepMarg · _) (by
          simp only [Fin.val_succ]
          omega)] using hsub
  simpa only [Nat.zero_add] using haux k 0 init hInit (by simpa using hInv) (by simpa using hstep)

/-- Pointwise expectation comparison against a `PMF.bind` outer-measure probability: if
`0 ≤ f x` and `f x ≤ ((ν x).toOuterMeasure E).toReal` for all `x`, then
`∑' x, (μ x).toReal * f x ≤ ((μ.bind ν).toOuterMeasure E).toReal`. -/
theorem tsum_toReal_mul_le_bind_toOuterMeasure {α β : Type} (μ : PMF α) (ν : α → PMF β)
    (E : Set β) (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ ((ν x).toOuterMeasure E).toReal) :
    (∑' x, (μ x).toReal * f x) ≤ ((μ.bind ν).toOuterMeasure E).toReal := by
  have hν1 (x : α) : ((ν x).toOuterMeasure E).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.toOuterMeasure_le_one _ _)
  have hf_sum : Summable fun x => (μ x).toReal * f x :=
    PMF.summable_toReal_mul_of_abs_le μ f (C := 1) fun x _ =>
      (abs_of_nonneg (hf0 x)).trans_le ((hle x).trans (hν1 x))
  have hg_sum : Summable fun x => (μ x).toReal * ((ν x).toOuterMeasure E).toReal :=
    PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun x _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact hν1 x
  have hsum : (∑' x, (μ x).toReal * f x) ≤
      ∑' x, (μ x).toReal * ((ν x).toOuterMeasure E).toReal :=
    hf_sum.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg) hg_sum
  refine hsum.trans_eq ?_
  rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
  exact tsum_congr fun _ => ENNReal.toReal_mul.symm

/-- Iterated-sum identity splitting the expectation of any `[0, 1]`-valued function over the
dependent `(pool, coins)` distribution `μ.bind (fun b => (uniformList (coinLen b)).map (b, ·))`.
-/
theorem tsum_bind_uniform_unit_eq {β : Type*} (μ : PMF β) (coinLen : β → ℕ)
    (f : β → List Bool → ℝ) (h0 : ∀ b c, 0 ≤ f b c) (h1 : ∀ b c, f b c ≤ 1) :
    let joint := μ.bind fun b => (BitString.uniformList (coinLen b)).map (b, ·)
    (∑' q : β × List Bool, (joint q).toReal * f q.1 q.2) =
      ∑' b : β, (μ b).toReal *
        ∑' c : List Bool, (BitString.uniformList (coinLen b) c).toReal * f b c := by
  intro joint
  have hE : (∑' q : β × List Bool, joint q * ENNReal.ofReal (f q.1 q.2)) =
      ∑' b, μ b * ∑' c, BitString.uniformList (coinLen b) c * ENNReal.ofReal (f b c) := by
    rw [PMF.tsum_bind_mul]
    simp_rw [PMF.tsum_map_mul]
  have hto := congrArg ENNReal.toReal hE
  rw [ENNReal.tsum_toReal_eq (fun q =>
      ENNReal.mul_ne_top (joint.apply_ne_top q) ENNReal.ofReal_ne_top),
    ENNReal.tsum_toReal_eq (fun b => ENNReal.mul_ne_top (μ.apply_ne_top b)
      ((tsum_le_tsum fun c => mul_le_of_le_one_right zero_le
        (ENNReal.ofReal_le_one.mpr (h1 b c))).trans_lt
        (by rw [PMF.tsum_coe]; exact ENNReal.one_lt_top)).ne)] at hto
  refine (tsum_congr fun q => ?_).trans (hto.trans (tsum_congr fun b => ?_))
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 _ _)]
  · rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq (fun c =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top)]
    exact congrArg _ (tsum_congr fun c => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 _ _)])

end Cslib.Probability.PMF

end
