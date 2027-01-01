/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Information-Theoretic XEX Tweakable PRF Bound

This module proves the adaptive `q`-query distinguishing bound between the XEX-style tweakable
function `(t, x) |-> block (x + mask t) + mask t` (for independent uniform `mask` and `block`)
and a uniform random function `g : Tweak x BitString m -> BitString m`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTweakable.xexFn`: pure XEX evaluation from independent mask and block
  functions.

## Main results

* `Cslib.Crypto.AIROM.SaltedTweakable.xex_prf_advantage_le`: every adaptive `q`-query distinguisher
  has advantage at most `q.choose 2 / 2 ^ m`.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakable

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-- Pure XEX-style tweakable PRF evaluation from mask oracle `mask` and block oracle `block`. -/
@[expose] public def xexFn {Tweak : Type} {m : ℕ}
    (mask : Tweak → BitString m) (block : BitString m → BitString m)
    (p : Tweak × BitString m) : BitString m :=
  block (p.2 + mask p.1) + mask p.1

section Cache

variable {Tweak : Type} [DecidableEq Tweak] {m : ℕ}

private abbrev xexCoord (mask : Tweak → BitString m) (p : Tweak × BitString m) : BitString m :=
  p.2 + mask p.1

private noncomputable def xexBadProg (mask : Tweak → BitString m)
    (cache : Finset (Tweak × BitString m)) :
    ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool →
      ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool
  | .pure _ => pure false
  | .liftBind (.inl n) cont =>
      OracleComp.query (Sum.inl n) >>= fun c => xexBadProg mask cache (cont c)
  | .liftBind (.inr q) cont =>
      if q ∈ cache then
        OracleComp.query (Sum.inr q) >>= fun r => xexBadProg mask cache (cont r)
      else if ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q then
        pure true
      else
        OracleComp.query (Sum.inr q) >>= fun r => xexBadProg mask (insert q cache) (cont r)

private theorem xexBadProg_pure (mask : Tweak → BitString m)
    (cache : Finset (Tweak × BitString m)) (b : Bool) :
    xexBadProg mask cache (pure b) = pure false := rfl

private theorem xexBadProg_inl (mask : Tweak → BitString m)
    (cache : Finset (Tweak × BitString m)) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    xexBadProg mask cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) =
      OracleComp.query (Sum.inl n) >>= fun c => xexBadProg mask cache (cont c) := rfl

private theorem xexBadProg_inr (mask : Tweak → BitString m)
    (cache : Finset (Tweak × BitString m)) (q : Tweak × BitString m)
    (cont : BitString m → ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    xexBadProg mask cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) =
      if q ∈ cache then
        OracleComp.query (Sum.inr q) >>= fun r => xexBadProg mask cache (cont r)
      else if ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q then
        pure true
      else
        OracleComp.query (Sum.inr q) >>= fun r => xexBadProg mask (insert q cache) (cont r) := rfl

private theorem injOn_insert_xexCoord (mask : Tweak → BitString m)
    {cache : Finset (Tweak × BitString m)} (hinj : Set.InjOn (xexCoord mask) (cache : Set _))
    {q : Tweak × BitString m} (hcol : ¬ ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q) :
    Set.InjOn (xexCoord mask) ((insert q cache : Finset _) : Set _) := by
  intro a ha b hb hab
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exact absurd ⟨b, hb, hab.symm⟩ hcol
  · exact absurd ⟨a, ha, hab⟩ hcol
  · exact hinj ha hb hab

private def runCache (g : Tweak × BitString m → BitString m)
    (cache : Finset (Tweak × BitString m)) :
    ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool →
      ProbComp (Finset (Tweak × BitString m))
  | .pure _ => pure cache
  | .liftBind (.inl n) cont => ProbComp.unifFin n >>= fun c => runCache g cache (cont c)
  | .liftBind (.inr q) cont => runCache g (insert q cache) (cont (g q))

private theorem runCache_pure (g : Tweak × BitString m → BitString m)
    (cache : Finset (Tweak × BitString m)) (b : Bool) :
    runCache g cache (pure b) = pure cache := rfl

private theorem runCache_inl (g : Tweak × BitString m → BitString m)
    (cache : Finset (Tweak × BitString m)) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    runCache g cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) =
      ProbComp.unifFin n >>= fun c => runCache g cache (cont c) := rfl

private theorem runCache_inr (g : Tweak × BitString m → BitString m)
    (cache : Finset (Tweak × BitString m)) (q : Tweak × BitString m)
    (cont : BitString m → ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    runCache g cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) =
      runCache g (insert q cache) (cont (g q)) := rfl

private theorem subset_of_mem_support_runCache (g : Tweak × BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    ∀ (cache s : Finset (Tweak × BitString m)),
      s ∈ (ProbComp.eval (runCache g cache prog)).support → cache ⊆ s := by
  induction prog using OracleComp.induction with
  | pure _ =>
    intro cache s hs
    rw [runCache_pure] at hs
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
    exact hs ▸ Finset.Subset.rfl
  | query_bind q cont ih =>
    intro cache s hs
    cases q with
    | inl n =>
      rw [runCache_inl] at hs
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
      obtain ⟨c, _, hc⟩ := hs
      exact ih c cache s hc
    | inr q =>
      rw [runCache_inr] at hs
      exact (Finset.subset_insert q cache).trans (ih (g q) (insert q cache) s hs)

private theorem card_le_of_mem_support_runCache (g : Tweak × BitString m → BitString m)
    {prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool} {r : ℕ}
    (hprog : prog.IsQueryBounded r) :
    ∀ (cache s : Finset (Tweak × BitString m)),
      s ∈ (ProbComp.eval (runCache g cache prog)).support → s.card ≤ cache.card + r := by
  induction hprog with
  | pure _ k =>
    intro cache s hs
    rw [runCache_pure] at hs
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    omega
  | liftBind q cont k _ ih =>
    intro cache s hs
    cases q with
    | inl n =>
      have hs' : s ∈ (ProbComp.eval
          (runCache g cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont))).support :=
        hs
      rw [runCache_inl] at hs'
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs'
      obtain ⟨c, _, hc⟩ := hs'
      simpa using ih c cache s hc
    | inr q =>
      have hs' : s ∈ (ProbComp.eval
          (runCache g cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont))).support :=
        hs
      rw [runCache_inr] at hs'
      have h1 := ih (g q) (insert q cache) s hs'
      have h2 : (insert q cache).card ≤ cache.card + 1 := Finset.card_insert_le q cache
      simp only [Sum.elim_inr] at h1 ⊢
      omega

end Cache

section Helpers

variable {Tweak : Type} [Fintype Tweak] [DecidableEq Tweak] {m : ℕ}

private noncomputable def realCyl (mask : Tweak → BitString m)
    (cache : Finset (Tweak × BitString m)) (z : Tweak × BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) : ℝ :=
  ∑ block : BitString m → BitString m,
    if ∀ q ∈ cache, xexFn mask block q = z q then
      (uniformOracle (BitString m) (BitString m) block).toReal *
        Pr[prog.run fun q => pure (xexFn mask block q)]
    else 0

private theorem realCyl_empty (mask : Tweak → BitString m) (z : Tweak × BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    realCyl mask ∅ z prog =
      ∑ block : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) block).toReal *
          Pr[prog.run fun q => pure (xexFn mask block q)] := by
  simp [realCyl]

private theorem realCyl_nonneg (mask : Tweak → BitString m)
    (cache : Finset (Tweak × BitString m)) (z : Tweak × BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    0 ≤ realCyl mask cache z prog :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

omit [Fintype Tweak] [DecidableEq Tweak] in
private theorem realCyl_prob_event (mask : Tweak → BitString m)
    {cache : Finset (Tweak × BitString m)} (hinj : Set.InjOn (xexCoord mask) (cache : Set _))
    (z : Tweak × BitString m → BitString m) :
    Pr[uniformOracle (BitString m) (BitString m),
      {block | ∀ q ∈ cache, xexFn mask block q = z q}] =
      1 / ((2 : ℝ) ^ m) ^ cache.card := by
  classical
  let w : BitString m → BitString m := fun u =>
    if h : ∃ q ∈ cache, xexCoord mask q = u then
      z (Classical.choose h) + mask (Classical.choose h).1
    else 0
  have hev : {block : BitString m → BitString m | ∀ q ∈ cache, xexFn mask block q = z q} =
      {block | ∀ u ∈ cache.image (xexCoord mask), block u = w u} := by
    ext block
    constructor
    · intro h u hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      have hex : ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q := ⟨q, hq, rfl⟩
      have hspec := Classical.choose_spec hex
      have heq := hinj hspec.1 hq hspec.2
      simp only [w, dite_eq_left hex, heq]
      have hq' := h q hq
      have := congrArg (· + mask q.1) hq'
      simpa [xexFn, xexCoord, BitString.add_cancel_right] using this
    · intro h q hq
      have hex : ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q := ⟨q, hq, rfl⟩
      have hspec := Classical.choose_spec hex
      have heq := hinj hspec.1 hq hspec.2
      have hu := h (xexCoord mask q) (Finset.mem_image_of_mem _ hq)
      simp only [w, dite_eq_left hex, heq] at hu
      change block (xexCoord mask q) + mask q.1 = z q
      rw [hu, BitString.add_cancel_right]
  rw [hev, uniformOracle_cylinder_toReal, Finset.card_image_of_injOn hinj]
  simp [BitString]

private theorem realCyl_le_bound (mask : Tweak → BitString m)
    {cache : Finset (Tweak × BitString m)} (hinj : Set.InjOn (xexCoord mask) (cache : Set _))
    (z : Tweak × BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    realCyl mask cache z prog ≤ 1 / ((2 : ℝ) ^ m) ^ cache.card := by
  classical
  rw [← realCyl_prob_event mask hinj z, Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun block _ => ?_
  by_cases h : ∀ q ∈ cache, xexFn mask block q = z q
  · have hm : block ∈ {block | ∀ q ∈ cache, xexFn mask block q = z q} := h
    rw [ite_eq_left h, ite_eq_left hm]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _)
  · have hm : block ∉ {block | ∀ q ∈ cache, xexFn mask block q = z q} := h
    rw [ite_eq_right h, ite_eq_right hm]

private theorem realCyl_pure (mask : Tweak → BitString m)
    {cache : Finset (Tweak × BitString m)} (hinj : Set.InjOn (xexCoord mask) (cache : Set _))
    (z : Tweak × BitString m → BitString m) (b : Bool) :
    realCyl mask cache z (pure b) =
      if b then 1 / ((2 : ℝ) ^ m) ^ cache.card else 0 := by
  classical
  cases b
  · refine Finset.sum_eq_zero fun block _ => ?_
    simp [run_pure, ProbComp.eval_pure, PMF.pure_apply]
  · simp only [↓reduceIte, ← realCyl_prob_event mask hinj z,
      Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun block _ => ?_
    by_cases h : ∀ q ∈ cache, xexFn mask block q = z q
    · have hm : block ∈ {block | ∀ q ∈ cache, xexFn mask block q = z q} := h
      rw [ite_eq_left h, ite_eq_left hm]
      simp [run_pure, ProbComp.eval_pure, PMF.pure_apply]
    · have hm : block ∉ {block | ∀ q ∈ cache, xexFn mask block q = z q} := h
      rw [ite_eq_right h, ite_eq_right hm]

private theorem realCyl_query_inl (mask : Tweak → BitString m)
    (cache : Finset (Tweak × BitString m)) (z : Tweak × BitString m → BitString m) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    realCyl mask cache z (OracleComp.query (Sum.inl n) >>= cont) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1), realCyl mask cache z (cont c) := by
  unfold realCyl
  rw [Finset.mul_sum]
  trans ∑ block, ∑ c : Fin (n + 1), ((n + 1 : ℕ) : ℝ)⁻¹ *
      if ∀ q ∈ cache, xexFn mask block q = z q then
        (uniformOracle (BitString m) (BitString m) block).toReal *
          Pr[(cont c).run fun q => pure (xexFn mask block q)]
      else 0
  · refine Finset.sum_congr rfl fun block _ => ?_
    by_cases h : ∀ q ∈ cache, xexFn mask block q = z q
    · rw [ite_eq_left h, prob_run_query_inl, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        rw [ite_eq_left h]
        ring
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun c _ => by rw [ite_eq_right h, mul_zero]).symm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm

private theorem realCyl_query_inr_mem (mask : Tweak → BitString m)
    {cache : Finset (Tweak × BitString m)} (z : Tweak × BitString m → BitString m)
    {q : Tweak × BitString m} (hq : q ∈ cache)
    (cont : BitString m → ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    realCyl mask cache z (OracleComp.query (Sum.inr q) >>= cont) =
      realCyl mask cache z (cont (z q)) := by
  refine Finset.sum_congr rfl fun block _ => ?_
  by_cases h : ∀ q' ∈ cache, xexFn mask block q' = z q'
  · rw [ite_eq_left h, ite_eq_left h, prob_run_query_inr, h q hq]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem realCyl_query_inr_fresh (mask : Tweak → BitString m)
    {cache : Finset (Tweak × BitString m)} (z : Tweak × BitString m → BitString m)
    {q : Tweak × BitString m} (hq : q ∉ cache)
    (cont : BitString m → ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    realCyl mask cache z (OracleComp.query (Sum.inr q) >>= cont) =
      ∑ y : BitString m,
        realCyl mask (insert q cache) (Function.update z q y) (cont y) := by
  unfold realCyl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun block _ => ?_
  by_cases h : ∀ q' ∈ cache, xexFn mask block q' = z q'
  · rw [ite_eq_left h, prob_run_query_inr]
    rw [Finset.sum_eq_single (xexFn mask block q)]
    · have hins : ∀ q' ∈ insert q cache,
          xexFn mask block q' = Function.update z q (xexFn mask block q) q' := by
        intro q' hq'
        rcases Finset.mem_insert.mp hq' with rfl | hq'
        · simp
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hq' hq)]
          exact h q' hq'
      rw [ite_eq_left hins]
    · intro y _ hy
      have hbad : ¬ ∀ q' ∈ insert q cache,
          xexFn mask block q' = Function.update z q y q' := by
        intro hins
        exact hy ((by simpa using hins q (Finset.mem_insert_self q cache) :
          xexFn mask block q = y).symm)
      exact ite_eq_right hbad
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    exact ite_eq_right fun hins => h fun q' hq' => by
      simpa [Function.update_of_ne (ne_of_mem_of_not_mem hq' hq)] using
        hins q' (Finset.mem_insert_of_mem hq')

private theorem idealCyl_pure_eq (cache : Finset (Tweak × BitString m))
    (z : Tweak × BitString m → BitString m) (b : Bool) :
    cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z (pure b) =
      if b then 1 / ((2 : ℝ) ^ m) ^ cache.card else 0 := by
  cases b
  · simp [cylinderAcc_pure_false]
  · simp only [↓reduceIte]
    rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal]
    simp [BitString]

private theorem abs_realCyl_sub_idealCyl_col_le (mask : Tweak → BitString m)
    {cache : Finset (Tweak × BitString m)} (hinj : Set.InjOn (xexCoord mask) (cache : Set _))
    (z : Tweak × BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    |realCyl mask cache z prog -
      cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z prog| ≤
      cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z (pure true) := by
  rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal]
  have hcard : (Fintype.card (BitString m) : ℝ) = (2 : ℝ) ^ m := by simp [BitString]
  rw [hcard]
  have hr1 := realCyl_le_bound mask hinj z prog
  have hr0 := realCyl_nonneg mask cache z prog
  have hi1 := cylinderAcc_le_cylinder (uniformOracle (Tweak × BitString m) (BitString m))
    cache z prog
  rw [uniformOracle_cylinder_toReal, hcard] at hi1
  have hi0 := cylinderAcc_nonneg (uniformOracle (Tweak × BitString m) (BitString m)) cache z prog
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem abs_realCyl_sub_idealCyl_le (mask : Tweak → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    ∀ (cache : Finset (Tweak × BitString m)),
      Set.InjOn (xexCoord mask) (cache : Set _) →
      ∀ (z : Tweak × BitString m → BitString m),
        |realCyl mask cache z prog -
          cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z prog| ≤
          cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z
            (xexBadProg mask cache prog) := by
  induction prog using OracleComp.induction with
  | pure b =>
    intro cache hinj z
    rw [realCyl_pure mask hinj, idealCyl_pure_eq, xexBadProg_pure, cylinderAcc_pure_false,
      sub_self, abs_zero]
  | query_bind q cont ih =>
    intro cache hinj z
    cases q with
    | inl n =>
      change |realCyl mask cache z (OracleComp.query (Sum.inl n) >>= cont) -
          cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z
            (OracleComp.query (Sum.inl n) >>= cont)| ≤
        cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z
          (xexBadProg mask cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont))
      rw [xexBadProg_inl, realCyl_query_inl, cylinderAcc_query_inl, cylinderAcc_query_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c cache hinj z))
        (by positivity)
    | inr q =>
      change |realCyl mask cache z (OracleComp.query (Sum.inr q) >>= cont) -
          cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z
            (OracleComp.query (Sum.inr q) >>= cont)| ≤
        cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) cache z
          (xexBadProg mask cache (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont))
      rw [xexBadProg_inr]
      by_cases hq : q ∈ cache
      · rw [ite_eq_left hq, realCyl_query_inr_mem mask z hq, cylinderAcc_query_inr_mem _ z hq,
          cylinderAcc_query_inr_mem _ z hq]
        exact ih (z q) cache hinj z
      · rw [ite_eq_right hq]
        by_cases hcol : ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q
        · rw [ite_eq_left hcol]
          exact abs_realCyl_sub_idealCyl_col_le mask hinj z _
        · rw [ite_eq_right hcol, realCyl_query_inr_fresh mask z hq,
            cylinderAcc_split_coord _ z hq, cylinderAcc_split_coord _ z hq,
            ← Finset.sum_sub_distrib]
          have hinj' := injOn_insert_xexCoord mask hinj hcol
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun y _ => ih y (insert q cache) hinj' (Function.update z q y))

private theorem sum_runCache_not_injOn_of_col (mask : Tweak → BitString m)
    (g : Tweak × BitString m → BitString m) {cache : Finset (Tweak × BitString m)}
    {q : Tweak × BitString m} (hq : q ∉ cache)
    (hcol : ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q)
    (cont : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    ∑ s : Finset (Tweak × BitString m),
      (ProbComp.eval (runCache g (insert q cache) cont) s).toReal *
        (if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0) = 1 := by
  obtain ⟨q', hq', heq⟩ := hcol
  have hne : q' ≠ q := fun h => hq (h ▸ hq')
  have hterm (s : Finset (Tweak × BitString m)) :
      (ProbComp.eval (runCache g (insert q cache) cont) s).toReal *
        (if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0) =
        (ProbComp.eval (runCache g (insert q cache) cont) s).toReal := by
    by_cases hs : s ∈ (ProbComp.eval (runCache g (insert q cache) cont)).support
    · have hsub := subset_of_mem_support_runCache g cont (insert q cache) s hs
      have hn : ¬ Set.InjOn (xexCoord mask) (s : Set _) := fun h =>
        hne (h (hsub (Finset.mem_insert_of_mem hq'))
          (hsub (Finset.mem_insert_self q cache)) heq)
      simp [hn]
    · rw [(PMF.apply_eq_zero_iff (ProbComp.eval (runCache g (insert q cache) cont)) s).mpr hs]
      simp
  simp_rw [hterm]
  exact Probability.PMF.sum_toReal _

private theorem prob_xexBadProg_eq_runCache (mask : Tweak → BitString m)
    (g : Tweak × BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool) :
    ∀ (cache : Finset (Tweak × BitString m)),
      Set.InjOn (xexCoord mask) (cache : Set _) →
      Pr[(xexBadProg mask cache prog).run fun q => pure (g q)] =
        ∑ s : Finset (Tweak × BitString m),
          (ProbComp.eval (runCache g cache prog) s).toReal *
            (if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0) := by
  induction prog using OracleComp.induction with
  | pure _ =>
    intro cache hinj
    rw [xexBadProg_pure, runCache_pure]
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero]
    rw [Finset.sum_eq_single cache]
    · simp [hinj]
    · intro s _ hs
      simp [hs]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | query_bind q cont ih =>
    intro cache hinj
    cases q with
    | inl n =>
      rw [xexBadProg_inl, runCache_inl]
      have hrew : ProbOracleComp.run
          (OracleComp.query (Sum.inl n) >>= fun c => xexBadProg mask cache (cont c))
          (fun p => pure (g p)) =
          ProbComp.unifFin n >>= fun c =>
            (xexBadProg mask cache (cont c)).run fun p => pure (g p) := by
        rw [run_bind]
        rfl
      rw [hrew, ProbComp.probability_bind]
      simp only [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal,
        ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
      simp_rw [ih _ cache hinj, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    | inr q =>
      rw [xexBadProg_inr, runCache_inr]
      by_cases hq : q ∈ cache
      · rw [ite_eq_left hq, prob_run_query_inr, ih (g q) cache hinj, Finset.insert_eq_of_mem hq]
      · rw [ite_eq_right hq]
        by_cases hcol : ∃ q' ∈ cache, xexCoord mask q' = xexCoord mask q
        · rw [ite_eq_left hcol, sum_runCache_not_injOn_of_col mask g hq hcol]
          simp [run_pure, ProbComp.eval_pure, PMF.pure_apply]
        · rw [ite_eq_right hcol, prob_run_query_inr,
            ih (g q) (insert q cache) (injOn_insert_xexCoord mask hinj hcol)]

omit [Fintype Tweak] in
private theorem two_mul_not_injOn_le_sum_offDiag (mask : Tweak → BitString m)
    (s : Finset (Tweak × BitString m)) :
    2 * (if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0) ≤
      ∑ pq ∈ s.offDiag,
        if pq.1.1 ≠ pq.2.1 ∧ xexCoord mask pq.1 = xexCoord mask pq.2 then (1 : ℝ) else 0 := by
  by_cases h : Set.InjOn (xexCoord mask) (s : Set _)
  · simp only [h, not_true_eq_false, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · rw [ite_eq_left h, mul_one]
    simp only [Set.InjOn, not_forall, Finset.mem_coe] at h
    obtain ⟨p, hp, q', hq', heq, hne⟩ := h
    have htw : p.1 ≠ q'.1 := fun ht => by
      apply hne
      have h' : p.2 + mask p.1 = q'.2 + mask p.1 := by simpa [xexCoord, ht] using heq
      exact Prod.ext ht (add_right_cancel h')
    have hsub : ({(p, q'), (q', p)} : Finset _) ⊆ s.offDiag := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_offDiag.mpr ⟨hp, hq', hne⟩
      · exact (Finset.mem_singleton.mp hx) ▸ Finset.mem_offDiag.mpr ⟨hq', hp, Ne.symm hne⟩
    have hpair : (p, q') ≠ (q', p) := fun e => hne (congrArg Prod.fst e)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun pq : (Tweak × BitString m) × (Tweak × BitString m) =>
        if pq.1.1 ≠ pq.2.1 ∧ xexCoord mask pq.1 = xexCoord mask pq.2 then (1 : ℝ) else 0)
      hsub fun _ _ _ => by positivity
    rw [Finset.sum_pair hpair, ite_eq_left ⟨htw, heq⟩, ite_eq_left ⟨htw.symm, heq.symm⟩] at hle
    linarith

private theorem prob_mask_not_injOn_le (s : Finset (Tweak × BitString m)) {q : ℕ}
    (hs : s.card ≤ q) :
    ∑ mask : Tweak → BitString m, (uniformOracle Tweak (BitString m) mask).toReal *
      (if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0) ≤
      ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  have h2 : 2 * ∑ mask : Tweak → BitString m, (uniformOracle Tweak (BitString m) mask).toReal *
      (if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0) ≤
      (s.offDiag.card : ℝ) / (2 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ mask, (uniformOracle Tweak (BitString m) mask).toReal *
            ∑ pq ∈ s.offDiag,
              if pq.1.1 ≠ pq.2.1 ∧ xexCoord mask pq.1 = xexCoord mask pq.2 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun mask _ => by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (two_mul_not_injOn_le_sum_offDiag mask s)
              ENNReal.toReal_nonneg
      _ = ∑ pq ∈ s.offDiag, ∑ mask, (uniformOracle Tweak (BitString m) mask).toReal *
            if pq.1.1 ≠ pq.2.1 ∧ xexCoord mask pq.1 = xexCoord mask pq.2 then (1 : ℝ) else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ _pq ∈ s.offDiag, 1 / (2 : ℝ) ^ m := Finset.sum_le_sum fun pq _ => by
          by_cases htw : pq.1.1 ≠ pq.2.1
          · simp only [htw, true_and, ne_eq, not_false_eq_true]
            have heq (mask : Tweak → BitString m) :
                (xexCoord mask pq.1 = xexCoord mask pq.2) ↔
                  mask pq.1.1 = pq.1.2 + (pq.2.2 + mask pq.2.1) := by
              constructor
              · intro h
                simpa [xexCoord, BitString.add_cancel_left] using congrArg (pq.1.2 + ·) h
              · intro h
                simpa [xexCoord, BitString.add_cancel_left] using congrArg (pq.1.2 + ·) h
            simp_rw [heq]
            exact (prob_uniformOracle_apply_eq htw fun r => pq.1.2 + (pq.2.2 + r)).le.trans_eq
              (by simp [BitString])
          · simp only [htw, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
            positivity
      _ = (s.offDiag.card : ℝ) / (2 : ℝ) ^ m := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hcard_le : s.offDiag.card ≤ 2 * q.choose 2 := by
    rw [Nat.two_mul_choose_two q, Finset.offDiag_card]
    calc s.card * s.card - s.card = s.card * (s.card - 1) := by
          cases s.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.succ_mul]
      _ ≤ q * (q - 1) := Nat.mul_le_mul hs (Nat.sub_le_sub_right hs 1)
  have hcardR : (s.offDiag.card : ℝ) ≤ 2 * ((q.choose 2 : ℕ) : ℝ) := by exact_mod_cast hcard_le
  have hdiv : (s.offDiag.card : ℝ) / (2 : ℝ) ^ m ≤
      2 * (((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
    calc (s.offDiag.card : ℝ) / (2 : ℝ) ^ m
        ≤ (2 * ((q.choose 2 : ℕ) : ℝ)) / (2 : ℝ) ^ m := by gcongr
      _ = 2 * (((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by ring
  linarith

end Helpers

/-- **Information-Theoretic XEX Tweakable PRF Bound.** For independent uniform `mask` and `block`
oracles, every adaptive `q`-query distinguisher distinguishes `xexFn mask block` from a uniform
random function `Tweak x BitString m -> BitString m` with advantage at most `q.choose 2 / 2 ^ m`. -/
public theorem xex_prf_advantage_le {Tweak : Type} [Fintype Tweak] [DecidableEq Tweak] {m q : ℕ}
    (prog : ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool)
    (hprog : prog.IsQueryBounded q) :
    |(∑ mask : Tweak → BitString m, (uniformOracle Tweak (BitString m) mask).toReal *
        ∑ block : BitString m → BitString m,
          (uniformOracle (BitString m) (BitString m) block).toReal *
            Pr[prog.run fun p => pure (xexFn mask block p)]) -
      ∑ g : Tweak × BitString m → BitString m,
        (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
          Pr[prog.run fun p => pure (g p)]| ≤
      ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  let z0 : Tweak × BitString m → BitString m := fun _ => 0
  refine (?_ : _ ≤ ∑ mask, (uniformOracle Tweak (BitString m) mask).toReal *
      ∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
        Pr[(xexBadProg mask ∅ prog).run fun p => pure (g p)]).trans ?_
  · have hideal : ∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
        Pr[prog.run fun p => pure (g p)] = ∑ mask, (uniformOracle Tweak (BitString m) mask).toReal *
          cylinderAcc (uniformOracle (Tweak × BitString m) (BitString m)) ∅ z0 prog := by
      rw [cylinderAcc_empty, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
        evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    rw [hideal, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun mask _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← realCyl_empty mask z0 prog]
    have hb := abs_realCyl_sub_idealCyl_le mask prog ∅ (by simp) z0
    nth_rw 2 [cylinderAcc_empty] at hb
    rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal] at hb
    exact mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg
  simp_rw [prob_xexBadProg_eq_runCache _ _ prog ∅ (by simp), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun g =>
      (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
        (((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m)) fun g _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun s =>
      (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
        ((ProbComp.eval (runCache g ∅ prog) s).toReal *
          (((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m))) fun s _ => ?_).trans_eq
    (by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
        Probability.PMF.sum_toReal (ProbComp.eval (runCache g ∅ prog)), one_mul])
  calc ∑ mask, (uniformOracle Tweak (BitString m) mask).toReal *
        ((uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
          ((ProbComp.eval (runCache g ∅ prog) s).toReal *
            if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0))
      = (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
          ((ProbComp.eval (runCache g ∅ prog) s).toReal *
            ∑ mask, (uniformOracle Tweak (BitString m) mask).toReal *
              if ¬ Set.InjOn (xexCoord mask) (s : Set _) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun mask _ => by ring
    _ ≤ _ := by
        by_cases hs : s ∈ (ProbComp.eval (runCache g ∅ prog)).support
        · have hc : s.card ≤ q := by simpa using card_le_of_mem_support_runCache g hprog ∅ s hs
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (prob_mask_not_injOn_le s hc) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        · rw [(PMF.apply_eq_zero_iff (ProbComp.eval (runCache g ∅ prog)) s).mpr hs]
          simp

end Cslib.Crypto.AIROM.SaltedTweakable
