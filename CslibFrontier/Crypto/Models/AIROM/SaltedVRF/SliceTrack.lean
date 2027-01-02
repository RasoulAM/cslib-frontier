/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice-Tracking and Cylinder-Coupling Helpers for Salted VRFs

This internal module provides generic `ProbOracleComp` slice-forwarding, query-tracking
(`bindTrack`), and `cylinderAcc` coordinate-resampling inequalities used by
`CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVRF.bindTrack`: run an oracle program while recording queried slice
  coordinates in a list.
* `Cslib.Crypto.AIROM.SaltedVRF.sliceHandler`: forward queries on slice `(a, pk)` to `X → Out`
  and answer all other queries from a fixed base oracle `H₀`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVRF.cylinderAcc_bindTrack_mem`: once `pStar ∈ seen`, `bindTrack`
  accepts on the entire cylinder.
* `Cslib.Crypto.AIROM.SaltedVRF.abs_cylinderAcc_insert_sub_le_bindTrack`: difference between an
  inserted fresh coordinate `pStar ∉ J` and an independent uniform draw is bounded by the
  `bindTrack` probability of querying `pStar`.
* `Cslib.Crypto.AIROM.SaltedVRF.abs_cylinderAcc_bind_sub_le`: lifts cylinder-acceptance
  differences across a shared prefix program while tracking queried coordinates.
* `Cslib.Crypto.AIROM.SaltedVRF.run_simulate_sliceHandler`,
  `Cslib.Crypto.AIROM.SaltedVRF.run_bindTrack_simulate_eq_runState`: exact bridges between
  slice-simulated execution / tracking and `plantOracle` / `runState` logging.
-/

namespace Cslib.Crypto.AIROM.SaltedVRF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Generic `cylinderAcc` Target-Hitting and Tracking Lemmas -/

section CylinderTrack

variable {D Out : Type}

/-- Run `p` while prepending each queried coordinate to `seen`, then invoke `k`. -/
@[expose] public def bindTrack {α β : Type} (p : ProbOracleComp (fun _ : D => Out) α)
    (seen : List D) (k : α → List D → ProbOracleComp (fun _ : D => Out) β) :
    ProbOracleComp (fun _ : D => Out) β :=
  match p with
  | .pure a => k a seen
  | .liftBind (.inl m) cont =>
    OracleComp.query (Sum.inl m) >>= fun c => bindTrack (cont c) seen k
  | .liftBind (.inr q) cont =>
    OracleComp.query (Sum.inr q) >>= fun r => bindTrack (cont r) (q :: seen) k

private theorem bindTrack_query_bind {α β : Type} (p : D)
    (cont : Out → ProbOracleComp (fun _ : D => Out) α) (seen : List D)
    (k : α → List D → ProbOracleComp (fun _ : D => Out) β) :
    bindTrack (ProbOracleComp.query p >>= cont) seen k =
      ProbOracleComp.query p >>= fun r => bindTrack (cont r) (p :: seen) k := by
  change bindTrack (PFunctor.FreeM.liftBind (Sum.inr p)
    (fun r => PFunctor.FreeM.pure r >>= cont)) seen k = _
  simp only [bindTrack]
  rfl

private theorem eval_run_bindTrack_mem {α : Type} [DecidableEq D] (pStar : D)
    (prog : ProbOracleComp (fun _ : D => Out) α) (f : D → Out) :
    ∀ (seen : List D), pStar ∈ seen →
      ProbComp.eval ((bindTrack prog seen fun _ s => pure (decide (pStar ∈ s))).run
        fun p => pure (f p)) = PMF.pure true := by
  induction prog with
  | pure _ =>
    intro seen h
    simp [bindTrack, h, run_pure, ProbComp.eval_pure]
  | liftBind q cont ih =>
    intro seen h
    cases q with
    | inl m =>
      change ProbComp.eval (ProbComp.unifFin m >>= fun c => ProbOracleComp.run
        (bindTrack (cont c) seen fun _ s => pure (decide (pStar ∈ s))) fun p => pure (f p)) = _
      simp only [ProbComp.eval_bind, ih _ seen h, PMF.bind_const]
    | inr p =>
      change ProbComp.eval (ProbOracleComp.run (ProbOracleComp.query p >>= fun r =>
        bindTrack (cont r) (p :: seen) fun _ s => pure (decide (pStar ∈ s)))
        fun q => pure (f q)) = _
      simpa [run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
        ih (f p) (p :: seen) (List.mem_cons_of_mem p h)

/-- Once `pStar` is already in `seen`, `bindTrack` accepts with probability `1` on the cylinder. -/
public theorem cylinderAcc_bindTrack_mem {α : Type}
    [Fintype D] [DecidableEq D] [Fintype Out] [DecidableEq Out]
    (μ : PMF (D → Out)) (pStar : D) (prog : ProbOracleComp (fun _ : D => Out) α)
    (J : Finset D) (z : D → Out) {seen : List D} (h : pStar ∈ seen) :
    cylinderAcc μ J z (bindTrack prog seen fun _ s => pure (decide (pStar ∈ s))) =
      Pr[μ, {H | ∀ x ∈ J, H x = z x}] := by
  rw [← cylinderAcc_pure_true]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x <;>
    simp [hJ, eval_run_bindTrack_mem pStar prog H seen h, run_pure, ProbComp.eval_pure]

private theorem abs_cylinderAcc_insert_hit_le
    [Fintype D] [DecidableEq D] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (p : D) (yStar : Out) (cont : Out → ProbOracleComp (fun _ : D => Out) Bool)
    {J : Finset D} (hp : p ∉ J) (z : D → Out) (seen : List D) :
    |cylinderAcc (uniformOracle D Out) (insert p J) (Function.update z p yStar)
        (OracleComp.query (Sum.inr p) >>= cont) -
      (Fintype.card Out : ℝ)⁻¹ * cylinderAcc (uniformOracle D Out) J z
        (OracleComp.query (Sum.inr p) >>= cont)| ≤
      (Fintype.card Out : ℝ)⁻¹ * cylinderAcc (uniformOracle D Out) J z
        (OracleComp.query (Sum.inr p) >>= fun r =>
          bindTrack (cont r) (p :: seen) fun _ s => pure (decide (p ∈ s))) := by
  have hOut : (Fintype.card Out : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Out)
  have h1 := (cylinderAcc_le_cylinder (uniformOracle D Out) (insert p J)
    (Function.update z p yStar) (OracleComp.query (Sum.inr p) >>= cont)).trans_eq
    (uniformOracle_cylinder_toReal _ _)
  have h2 := mul_le_mul_of_nonneg_left ((cylinderAcc_le_cylinder (uniformOracle D Out) J z
    (OracleComp.query (Sum.inr p) >>= cont)).trans_eq (uniformOracle_cylinder_toReal _ _))
    (by positivity : (0 : ℝ) ≤ (Fintype.card Out : ℝ)⁻¹)
  have hnn1 := cylinderAcc_nonneg (uniformOracle D Out) (insert p J)
    (Function.update z p yStar) (OracleComp.query (Sum.inr p) >>= cont)
  have hnn2 : 0 ≤ (Fintype.card Out : ℝ)⁻¹ *
      cylinderAcc (uniformOracle D Out) J z (OracleComp.query (Sum.inr p) >>= cont) :=
    mul_nonneg (by positivity) (cylinderAcc_nonneg _ _ _ _)
  have hbd : (1 : ℝ) / (Fintype.card Out : ℝ) ^ (insert p J).card =
      (Fintype.card Out : ℝ)⁻¹ * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
    rw [Finset.card_insert_of_notMem hp, pow_succ]
    field_simp [hOut]
  have hrhs : cylinderAcc (uniformOracle D Out) J z (OracleComp.query (Sum.inr p) >>= fun r =>
      bindTrack (cont r) (p :: seen) fun _ s => pure (decide (p ∈ s))) =
      1 / (Fintype.card Out : ℝ) ^ J.card := by
    rw [cylinderAcc_split_coord _ z hp]
    simp only [cylinderAcc_bindTrack_mem _ p _ _ _ List.mem_cons_self,
      uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hp, pow_succ, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hOut]
  rw [hrhs]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Fixing a fresh coordinate `pStar ∉ J` to `yStar` differs from leaving `pStar` unconstrained
by at most the scaled `bindTrack` probability of querying `pStar`. -/
public theorem abs_cylinderAcc_insert_sub_le_bindTrack
    [Fintype D] [DecidableEq D] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (pStar : D) (yStar : Out) (prog : ProbOracleComp (fun _ : D => Out) Bool) :
    ∀ (J : Finset D), pStar ∉ J → ∀ (z : D → Out) (seen : List D),
      |cylinderAcc (uniformOracle D Out) (insert pStar J) (Function.update z pStar yStar) prog -
        (Fintype.card Out : ℝ)⁻¹ * cylinderAcc (uniformOracle D Out) J z prog| ≤
        (Fintype.card Out : ℝ)⁻¹ *
          cylinderAcc (uniformOracle D Out) J z
            (bindTrack prog seen fun _ s => pure (decide (pStar ∈ s))) := by
  have hOut : (Fintype.card Out : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Out)
  induction prog with
  | pure b =>
    intro J hp z seen
    cases b with
    | false =>
      change |cylinderAcc _ _ _ (pure false) - _ * cylinderAcc _ _ _ (pure false)| ≤ _
      rw [cylinderAcc_pure_false, cylinderAcc_pure_false, mul_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (cylinderAcc_nonneg _ _ _ _)
    | true =>
      have h0 : (1 : ℝ) / ((Fintype.card Out : ℝ) ^ J.card * (Fintype.card Out : ℝ)) -
          (Fintype.card Out : ℝ)⁻¹ * (1 / (Fintype.card Out : ℝ) ^ J.card) = 0 := by
        field_simp [hOut]
        ring
      change |cylinderAcc _ _ _ (pure true) - _ * cylinderAcc _ _ _ (pure true)| ≤ _
      rw [cylinderAcc_pure_true, cylinderAcc_pure_true, uniformOracle_cylinder_toReal,
        uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hp, pow_succ, h0, abs_zero]
      exact mul_nonneg (by positivity) (cylinderAcc_nonneg _ _ _ _)
  | liftBind q cont ih =>
    intro J hp z seen
    cases q with
    | inl m =>
      change |cylinderAcc _ _ _ (OracleComp.query (Sum.inl m) >>= cont) -
          _ * cylinderAcc _ _ _ (OracleComp.query (Sum.inl m) >>= cont)| ≤
        _ * cylinderAcc _ _ _ (OracleComp.query (Sum.inl m) >>= fun c =>
          bindTrack (cont c) seen fun _ s => pure (decide (pStar ∈ s)))
      rw [cylinderAcc_query_inl, cylinderAcc_query_inl, cylinderAcc_query_inl,
        mul_left_comm ((Fintype.card Out : ℝ)⁻¹), mul_left_comm ((Fintype.card Out : ℝ)⁻¹),
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun c _ => ih c J hp z seen)) (by positivity)
    | inr p =>
      change |cylinderAcc _ _ _ (OracleComp.query (Sum.inr p) >>= cont) -
          _ * cylinderAcc _ _ _ (OracleComp.query (Sum.inr p) >>= cont)| ≤
        _ * cylinderAcc _ _ _ (OracleComp.query (Sum.inr p) >>= fun r =>
          bindTrack (cont r) (p :: seen) fun _ s => pure (decide (pStar ∈ s)))
      by_cases hpeq : p = pStar
      · subst hpeq
        exact abs_cylinderAcc_insert_hit_le p yStar cont hp z seen
      · by_cases hpJ : p ∈ J
        · rw [cylinderAcc_query_inr_mem _ _ (Finset.mem_insert_of_mem hpJ),
            cylinderAcc_query_inr_mem _ z hpJ, cylinderAcc_query_inr_mem _ z hpJ,
            Function.update_of_ne hpeq]
          exact ih (z p) J hp z (p :: seen)
        · rw [cylinderAcc_split_coord _ _ (by simp [hpJ, hpeq]), cylinderAcc_split_coord _ z hpJ,
            cylinderAcc_split_coord _ z hpJ, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [Finset.insert_comm p pStar J, Function.update_comm (Ne.symm hpeq)]
          exact ih r (insert p J) (by simp [hp, Ne.symm hpeq]) (Function.update z p r) (p :: seen)

/-- Lift a `cylinderAcc` difference bound across a shared prefix `p`, tracking every queried
coordinate in `seen`. -/
public theorem abs_cylinderAcc_bind_sub_le {α : Type}
    [Fintype D] [DecidableEq D] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (p : ProbOracleComp (fun _ : D => Out) α)
    (f g : α → ProbOracleComp (fun _ : D => Out) Bool)
    (h : α → List D → ProbOracleComp (fun _ : D => Out) Bool) :
    ∀ (J : Finset D) (z : D → Out) (seen : List D),
      (∀ (a : α) (J' : Finset D) (z' : D → Out) (seen' : List D),
        (∀ q ∈ seen, q ∈ seen') → (∀ q ∈ J', q ∈ J ∨ q ∈ seen') →
        |cylinderAcc (uniformOracle D Out) J' z' (f a) -
          cylinderAcc (uniformOracle D Out) J' z' (g a)| ≤
          cylinderAcc (uniformOracle D Out) J' z' (h a seen')) →
      |cylinderAcc (uniformOracle D Out) J z (p >>= f) -
        cylinderAcc (uniformOracle D Out) J z (p >>= g)| ≤
        cylinderAcc (uniformOracle D Out) J z (bindTrack p seen h) := by
  induction p with
  | pure a =>
    intro J z seen hcont
    simpa [bindTrack] using hcont a J z seen (fun _ hq => hq) (fun _ hq => Or.inl hq)
  | liftBind q cont ih =>
    intro J z seen hcont
    cases q with
    | inl m =>
      change |cylinderAcc _ J z (OracleComp.query (Sum.inl m) >>= fun c => cont c >>= f) -
          cylinderAcc _ J z (OracleComp.query (Sum.inl m) >>= fun c => cont c >>= g)| ≤
        cylinderAcc _ J z (OracleComp.query (Sum.inl m) >>= fun c => bindTrack (cont c) seen h)
      rw [cylinderAcc_query_inl, cylinderAcc_query_inl, cylinderAcc_query_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun c _ => ih c J z seen hcont)) (by positivity)
    | inr d =>
      change |cylinderAcc _ J z (OracleComp.query (Sum.inr d) >>= fun r => cont r >>= f) -
          cylinderAcc _ J z (OracleComp.query (Sum.inr d) >>= fun r => cont r >>= g)| ≤
        cylinderAcc _ J z (OracleComp.query (Sum.inr d) >>= fun r =>
          bindTrack (cont r) (d :: seen) h)
      by_cases hd : d ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hd, cylinderAcc_query_inr_mem _ z hd,
          cylinderAcc_query_inr_mem _ z hd]
        exact ih (z d) J z (d :: seen) fun a J' z' seen' hsub hJ' =>
          hcont a J' z' seen' (fun q hq => hsub q (List.mem_cons_of_mem d hq)) hJ'
      · rw [cylinderAcc_split_coord _ z hd, cylinderAcc_split_coord _ z hd,
          cylinderAcc_split_coord _ z hd, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine ih r (insert d J) (Function.update z d r) (d :: seen)
          fun a J' z' seen' hsub hJ' => hcont a J' z' seen'
            (fun q hq => hsub q (List.mem_cons_of_mem d hq)) fun q hq =>
              (hJ' q hq).elim (fun hqI => (Finset.mem_insert.mp hqI).elim
                (fun hqd => Or.inr (hqd ▸ hsub d List.mem_cons_self)) Or.inl) Or.inr

end CylinderTrack

/-! ### Slice Forwarding and `runState` Logging Bridge -/

section SliceBridge

variable {Salt PK X Out : Type}

/-- Forward queries inside slice `(a, pk)` to `X → Out` and answer all other queries via `H₀`. -/
@[expose] public def sliceHandler [DecidableEq Salt] [DecidableEq PK]
    (a : Salt) (pk : PK) (H₀ : Salt × PK × X → Out) :
    Salt × PK × X → ProbOracleComp (fun _ : X => Out) Out :=
  fun (a', pk', p) =>
    if a' = a ∧ pk' = pk then ProbOracleComp.query p else pure (H₀ (a', pk', p))

/-- Running a `sliceHandler`-simulated program against `f` matches running against
`plantOracle a pk H₀ f`. -/
public theorem run_simulate_sliceHandler {α : Type} [DecidableEq Salt] [DecidableEq PK]
    (a : Salt) (pk : PK) (H₀ : Salt × PK × X → Out) (f : X → Out)
    (prog : ProbOracleComp (fun _ : Salt × PK × X => Out) α) :
    (ProbOracleComp.simulate (sliceHandler a pk H₀) prog).run (fun p => pure (f p)) =
      prog.run (fun d => pure (plantOracle a pk H₀ f d)) := by
  induction prog with
  | pure _ => rfl
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        (ProbOracleComp.simulate (sliceHandler a pk H₀) (cont c)) _) =
        ProbComp.unifFin m >>= fun c => ProbOracleComp.run (cont c) _
      simp_rw [ih]
    | inr d =>
      rcases d with ⟨a', pk', p⟩
      change ProbOracleComp.run (sliceHandler a pk H₀ (a', pk', p) >>= fun r =>
        ProbOracleComp.simulate (sliceHandler a pk H₀) (cont r)) _ =
        ProbOracleComp.run (cont (plantOracle a pk H₀ f (a', pk', p))) _
      by_cases h : a' = a ∧ pk' = pk
      · simpa [sliceHandler, plantOracle, h, run_bind, run_query] using ih (f p)
      · simpa [sliceHandler, plantOracle, h, run_bind, run_pure] using ih (H₀ (a', pk', p))

/-- Bridge `bindTrack` over a `sliceHandler`-simulated program to `runState` query logging under
`plantOracle a pk H₀ f`. -/
public theorem run_bindTrack_simulate_eq_runState {α β : Type}
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (a : Salt) (pk : PK) (H₀ : Salt × PK × X → Out) (f : X → Out)
    (p : ProbOracleComp (fun _ : Salt × PK × X => Out) α)
    (k₁ : α → List X → ProbOracleComp (fun _ : X => Out) β)
    (k₂ : α → List ((Salt × PK × X) × Out) → ProbComp β) :
    ∀ (seen : List X) (pre : List ((Salt × PK × X) × Out)),
      (∀ pStar : X, decide (pStar ∈ seen) = pre.any fun q => decide (q.1 = (a, pk, pStar))) →
      (∀ (v : α) (seen' : List X) (pre' : List ((Salt × PK × X) × Out)),
        (∀ pStar : X, decide (pStar ∈ seen') = pre'.any fun q => decide (q.1 = (a, pk, pStar))) →
        (k₁ v seen').run (fun q => pure (f q)) = k₂ v pre') →
      (bindTrack (ProbOracleComp.simulate (sliceHandler a pk H₀) p) seen k₁).run
          (fun q => pure (f q)) =
        ((p.runState fun d l =>
            pure (plantOracle a pk H₀ f d, l ++ [(d, plantOracle a pk H₀ f d)])).run pre) >>=
          fun z => k₂ z.1 z.2 := by
  induction p with
  | pure v =>
    intro seen pre hseen hk
    change (k₁ v seen).run (fun q => pure (f q)) =
      ((ProbOracleComp.runState (pure v) _).run pre) >>= _
    simpa [runState_pure, StateT.run_pure] using hk v seen pre hseen
  | liftBind q cont ih =>
    intro seen pre hseen hk
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        (bindTrack (ProbOracleComp.simulate (sliceHandler a pk H₀) (cont c)) seen k₁) _) =
        (ProbComp.unifFin m >>= fun c => (ProbOracleComp.runState (cont c) _).run pre) >>= _
      rw [bind_assoc]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c seen pre hseen hk)
    | inr d =>
      rcases d with ⟨a', pk', x⟩
      change ProbOracleComp.run (bindTrack (sliceHandler a pk H₀ (a', pk', x) >>= fun r =>
          ProbOracleComp.simulate (sliceHandler a pk H₀) (cont r)) seen k₁) _ =
        ((ProbOracleComp.runState (cont (plantOracle a pk H₀ f (a', pk', x))) _).run
          (pre ++ [((a', pk', x), plantOracle a pk H₀ f (a', pk', x))])) >>= _
      by_cases h : a' = a ∧ pk' = pk
      · have hseen' (pStar : X) : decide (pStar ∈ x :: seen) =
            (pre ++ [((a', pk', x), f x)]).any fun q => decide (q.1 = (a, pk, pStar)) := by
          simp only [List.mem_cons, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
            Prod.mk.injEq, h.1, h.2, true_and, ← hseen pStar]
          by_cases hx : pStar = x <;> simp [hx, Ne.symm]
        simpa [sliceHandler, plantOracle, h, bindTrack_query_bind, run_bind, run_query] using
          ih (f x) (x :: seen) (pre ++ [((a', pk', x), f x)]) hseen' hk
      · have hne (pStar : X) : (a', pk', x) ≠ (a, pk, pStar) := fun heq => by
          obtain ⟨ha, hrest⟩ := Prod.mk.inj heq
          exact h ⟨ha, (Prod.mk.inj hrest).1⟩
        have hseen' (pStar : X) : decide (pStar ∈ seen) =
            (pre ++ [((a', pk', x), H₀ (a', pk', x))]).any fun q =>
              decide (q.1 = (a, pk, pStar)) := by simp [List.any_append, hne pStar, hseen pStar]
        simpa [sliceHandler, plantOracle, h, pure_bind, run_bind, run_pure] using
          ih (H₀ (a', pk', x)) seen (pre ++ [((a', pk', x), H₀ (a', pk', x))]) hseen' hk

end SliceBridge

end Cslib.Crypto.AIROM.SaltedVRF
