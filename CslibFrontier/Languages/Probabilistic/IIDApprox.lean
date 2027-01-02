/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Positivity

/-!
# Approximating arbitrary `PMF`s and i.i.d. pools by `ProbComp`

Low-fan-out semantic bridge laws connecting arbitrary `PMF`s (including distributions with infinite
support or irrational weights) to closed `ProbComp` programs and i.i.d. pool traversals.

## Main results

* `Cslib.ProbComp.bind_iid_eval_mapM`: mapping a `ProbComp` kernel across `m` i.i.d. draws from
  `ProbComp.eval dgs` equals `ProbComp.eval (OracleComp.replicate m (dgs >>= f))`.
* `Cslib.ProbComp.exists_probComp_closeTo`: every `PMF α` can be approximated within any positive
  `CloseTo` tolerance `η` by a closed `ProbComp α` program.
* `Cslib.ProbComp.bind_pool_prob_ge_of_closeTo_iid`: transfer an i.i.d. `ProbComp`-sampler
  probability lower bound to any `CloseTo`-approximate pool distribution `μ_pool : PMF (List α)`.
* `Cslib.ProbComp.closeTo_eval_replicate_pi`: lift single-sample `CloseTo` approximation of a
  postprocessed `ProbComp` sampler to `OracleComp.replicate n` vs `PMF.pi`.

## References

* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `2493c86c58cf1fb7d874e3d8c86bca366680e080`), including
  `CslibFrontier/Probability/PMF/Event.lean` (Josha Dekker, Devon Tuma, Kexing Ying,
  Samuel Schlesinger, Renfei Zhou).
-/

public section

namespace Cslib.ProbComp

open Cslib.Probability
open scoped ENNReal

/-- Mapping a `ProbComp` kernel `f` across `m` i.i.d. draws from `ProbComp.eval dgs` matches
`OracleComp.replicate m (dgs >>= f)`. -/
theorem bind_iid_eval_mapM {α β : Type} (dgs : ProbComp α) (f : α → ProbComp β) :
    ∀ m : ℕ,
      ((PMF.iid (ProbComp.eval dgs) m).map List.ofFn).bind
          (fun batch => ProbComp.eval (batch.mapM f)) =
        ProbComp.eval (OracleComp.replicate m (dgs >>= f))
  | 0 => by
    rw [show PMF.iid (ProbComp.eval dgs) 0 = PMF.pure Fin.elim0 from rfl]
    simp [pmf_norm]
  | m + 1 => by
    rw [show PMF.iid (ProbComp.eval dgs) (m + 1) =
      (ProbComp.eval dgs).bind fun x => (PMF.iid (ProbComp.eval dgs) m).map (Fin.cons x) from rfl]
    simp only [pmf_norm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.mapM_cons,
      OracleComp.replicate_succ]
    pmf_swap with x y
    have h := congrArg (PMF.map (List.cons y)) (bind_iid_eval_mapM dgs f m)
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using h

/-- Every `PMF α` (possibly with infinite support or irrational weights) can be approximated within
any positive `CloseTo` tolerance `η` by a closed `ProbComp α` program (via finite-support
truncation and uniform-grid rounding of atom masses). -/
theorem exists_probComp_closeTo {α : Type} (μ : PMF α) {η : ℝ} (hη : 0 < η) :
    ∃ p : ProbComp α, CloseTo (ProbComp.eval p) μ (ENNReal.ofReal η) := by
  classical
  obtain ⟨x₀, -⟩ := μ.support_nonempty
  obtain ⟨S, hS⟩ := lt_iSup_iff.mp ((ENNReal.ofReal_lt_one.mpr
    (by linarith : 1 - η / 2 < 1)).trans_eq (μ.tsum_coe.symm.trans tsum_eq_iSup_sum))
  let M : ℕ := Nat.ceil (2 * (S.card : ℝ) / η) + 1
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let w : α → ℕ := fun x => Nat.floor ((M : ℝ) * (μ x).toReal)
  let T := Σ x : S, Fin (w x.val)
  have hcard : Fintype.card T ≤ M := (Nat.cast_le (α := ℝ)).mp <| by
    simp only [T, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach,
      Finset.sum_attach S w, Nat.cast_sum]
    refine (Finset.sum_le_sum fun x _ => Nat.floor_le (by positivity)).trans ?_
    rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun x _ => μ.apply_ne_top x]
    nlinarith [ENNReal.toReal_le_of_le_ofReal zero_le_one
      (show ∑ x ∈ S, μ x ≤ ENNReal.ofReal 1 by simpa using (sum_le_tsum S).trans_eq μ.tsum_coe)]
  let e := Fintype.equivFin T
  let f : Fin M → α := fun i => if h : i.val < Fintype.card T then (e.symm ⟨i, h⟩).1 else x₀
  refine ⟨f <$> ProbComp.uniform (Fin M), CloseTo.symm (closeTo_iff_tsum_tsub_le.mpr ?_)⟩
  have hpt (x : α) : μ x - ProbComp.eval (f <$> ProbComp.uniform (Fin M)) x ≤
      (S : Set α).indicator (fun _ => ENNReal.ofReal (1 / (M : ℝ))) x +
        (S : Set α)ᶜ.indicator μ x := by
    by_cases hx : x ∈ (S : Set α)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_not.mpr hx), add_zero]
      have hcnt : w x ≤ (Finset.univ.filter fun i : Fin M => x = f i).card :=
        (Finset.card_fin _).symm.le.trans <| Finset.card_le_card_of_injOn
          (fun j => Fin.castLE hcard (e ⟨⟨x, hx⟩, j⟩))
          (fun j _ => by simp [f, (e ⟨⟨x, hx⟩, j⟩).isLt])
          fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj (e.injective (Fin.castLE_injective _ h))).2
      have hge : ENNReal.ofReal ((w x : ℝ) / M) ≤
          ProbComp.eval (f <$> ProbComp.uniform (Fin M)) x := by
        simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, tsum_fintype,
          ENNReal.ofReal_div_of_pos hMR, ENNReal.ofReal_natCast, PMF.uniformOfFintype_apply,
          Fintype.card_fin, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcnt) _
      have hfl : (μ x).toReal ≤ (w x : ℝ) / M + 1 / M := by
        rw [← add_div, le_div_iff₀ hMR, mul_comm]
        linarith [Nat.lt_floor_add_one ((M : ℝ) * (μ x).toReal)]
      exact tsub_le_iff_left.mpr ((ENNReal.ofReal_toReal (μ.apply_ne_top x)).symm.le.trans
        ((ENNReal.ofReal_le_ofReal hfl).trans
          ((ENNReal.ofReal_add (by positivity) (by positivity)).le.trans (add_le_add hge le_rfl))))
    · simp [hx]
  refine (tsum_le_tsum hpt).trans ?_
  rw [tsum_add, tsum_eq_sum (s := S) (fun x hx => Set.indicator_of_notMem hx _),
    Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (Finset.mem_coe.mpr hx) _),
    Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← PMF.toOuterMeasure_apply]
  have hgrid : (S.card : ℝ) * (1 / M) ≤ η / 2 := by
    rw [mul_one_div, div_le_iff₀ hMR]
    have h2 : (Nat.ceil (2 * (S.card : ℝ) / η) : ℝ) ≤ M := Nat.cast_le.mpr (Nat.le_succ _)
    nlinarith [(div_le_iff₀ hη).mp (Nat.le_ceil (2 * (S.card : ℝ) / η))]
  have htail : μ.toOuterMeasure (S : Set α)ᶜ ≤ ENNReal.ofReal (η / 2) :=
    (PMF.toOuterMeasure_compl_le_one_sub μ _
      (by simpa only [PMF.toOuterMeasure_apply_finset] using hS.le)).trans
      (tsub_le_iff_left.mpr (by simpa using ENNReal.ofReal_add_le (p := 1 - η / 2) (q := η / 2)))
  exact (add_le_add (ENNReal.ofReal_le_ofReal hgrid) htail).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

/-- Transfer an i.i.d. `ProbComp`-sampler probability lower bound to any `CloseTo`-approximate pool
distribution `μ_pool : PMF (List α)` by approximating the ideal single-sample law `π` arbitrarily
closely via `exists_probComp_closeTo`. -/
theorem bind_pool_prob_ge_of_closeTo_iid {α β : Type} (N : ℕ) (π : PMF α)
    (μ_pool : PMF (List α)) {δ_pool base : ℝ} (hδ_pool : 0 ≤ δ_pool)
    (hpool : CloseTo μ_pool ((PMF.iid π N).map List.ofFn) (ENNReal.ofReal δ_pool))
    (poolAlg : List α → ProbComp β) (dgsAlg : ProbComp α → ProbComp β) (E : Set β)
    (hbridge : ∀ dgs : ProbComp α,
      ((PMF.iid (ProbComp.eval dgs) N).map List.ofFn).bind
          (fun pool => ProbComp.eval (poolAlg pool)) =
        ProbComp.eval (dgsAlg dgs))
    (hdgs_ge : ∀ (dgs : ProbComp α) {η : ℝ}, 0 < η →
      CloseTo (ProbComp.eval dgs) π (ENNReal.ofReal η) →
      base - (N : ℝ) * η ≤ ((ProbComp.eval (dgsAlg dgs)).toOuterMeasure E).toReal) :
    base - δ_pool ≤
      ((μ_pool.bind fun pool => ProbComp.eval (poolAlg pool)).toOuterMeasure E).toReal := by
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  let η : ℝ := τ / (2 * (N : ℝ) + 1)
  have hη_pos : 0 < η := div_pos hτ (by positivity)
  obtain ⟨dgs, hdgs⟩ := exists_probComp_closeTo π hη_pos
  have hiid : CloseTo ((PMF.iid π N).map List.ofFn)
      ((PMF.iid (ProbComp.eval dgs) N).map List.ofFn) (ENNReal.ofReal ((N : ℝ) * η)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    exact (hdgs.symm.iid N).map List.ofFn
  have hclose : CloseTo
      (μ_pool.bind fun pool => ProbComp.eval (poolAlg pool))
      (ProbComp.eval (dgsAlg dgs))
      (ENNReal.ofReal (δ_pool + (N : ℝ) * η)) := by
    rw [← hbridge dgs, ENNReal.ofReal_add hδ_pool (by positivity)]
    exact (hpool.trans hiid).bind_left _
  have hdiff := hclose.abs_toReal_sub_le (by positivity) E
  have hbase := hdgs_ge dgs hη_pos hdgs
  have hmul : η * (2 * (N : ℝ) + 1) = τ := div_mul_cancel₀ τ (by positivity)
  linarith [(abs_le.mp hdiff).1]

/-- If `f <$> samp` is `err`-close to `law`, then indexing `n` coordinates of
`OracleComp.replicate n samp` via `xs.getD i.val d` and mapping `f` is `n * err`-close to the
`n`-fold product distribution `PMF.pi fun _ : Fin n => law`. -/
theorem closeTo_eval_replicate_pi {α β : Type} [Finite β] (n : ℕ)
    (samp : ProbComp α) (d : α) (f : α → β) (law : PMF β) {err : ℝ≥0∞}
    (hclose : CloseTo ((ProbComp.eval samp).map f) law err) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate n samp)).map
        fun xs (i : Fin n) => f (xs.getD i.val d))
      (PMF.pi fun _ : Fin n => law) ((n : ℝ≥0∞) * err) := by
  have heq :
      ((ProbComp.eval (OracleComp.replicate n samp)).map
        fun xs (i : Fin n) => f (xs.getD i.val d)) =
      PMF.iid ((ProbComp.eval samp).map f) n := by
    rw [ProbComp.eval_replicate_iid, PMF.map_comp, PMF.iid_map]
    congr 1 with v : 1
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [heq, ← PMF.iid_eq_pi]
  exact hclose.iid n

end Cslib.ProbComp
