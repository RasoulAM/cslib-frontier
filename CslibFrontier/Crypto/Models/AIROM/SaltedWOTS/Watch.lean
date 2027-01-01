/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.ChainPlant
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Target-Hitting Watchers for Salted WOTS

Defines `viaPlantCut`, `wotsTarget`, `watchHandler`, and `watchTarget`, proves the watcher
comparison and bind-`1` lemmas (`prob_watchTarget_ge`, `prob_watchTarget_mono_next`,
`prob_watchTarget_bind_eq_one_of_left`, `prob_watchTarget_bind_eq_one_of_run_pure`), and proves the
`cylinderAcc` upper bound `cylinderAcc_watchTarget_le` used by `EventB`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `viaPlantCut` and `watchTarget` Combinators -/

/-- Translate a `ProbOracleComp` to intercept planted queries at or above `cut`, returning
`k (i, r + 1)` without querying the underlying oracle. -/
@[expose] public noncomputable def viaPlantCut {Salt X α : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ)
    (p : ProbOracleComp (fun _ : WotsDom Salt X L w => X) α) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) α :=
  OracleComp.substitute (fun q =>
    match q with
    | Sum.inl m => OracleComp.query (Sum.inl m)
    | Sum.inr (a', i', r', x') =>
      if h : a' = a ∧ cut i' ≤ r'.val ∧ r'.val + 1 < w ∧ x' = k (i', r') then
        let ⟨_, _, hr, _⟩ := h
        pure (k (i', ⟨r'.val + 1, hr⟩))
      else ProbOracleComp.query (a', i', r', x')) p

/-- `viaPlantCut` distributes over monadic bind. -/
@[simp] public theorem viaPlantCut_bind {Salt X α β : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ)
    (p : ProbOracleComp (fun _ : WotsDom Salt X L w => X) α)
    (c : α → ProbOracleComp (fun _ : WotsDom Salt X L w => X) β) :
    viaPlantCut a k cut (p >>= c) =
      viaPlantCut a k cut p >>= fun v => viaPlantCut a k cut (c v) :=
  OracleComp.substitute_bind _ _ _

/-- Intercepting planted queries via `viaPlantCut` preserves query bounds. -/
public theorem isQueryBounded_viaPlantCut {Salt X α : Type} {L w T : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ)
    {p : ProbOracleComp (fun _ : WotsDom Salt X L w => X) α} (hp : p.IsQueryBounded T) :
    (viaPlantCut a k cut p).IsQueryBounded T := by
  unfold viaPlantCut
  induction hp with
  | pure v n => exact .pure v n
  | liftBind q cont n _ ih =>
    change (viaPlantCut a k cut (PFunctor.FreeM.bind (OracleComp.query q) cont)).IsQueryBounded _
    unfold viaPlantCut
    rw [OracleComp.substitute_bind, OracleComp.substitute_query]
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      simpa using (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inl m)).bind ih
    | inr x =>
      rcases x with ⟨a', i', r', x'⟩
      simp only [Sum.elim_inr]
      split_ifs with h
      · rcases h with ⟨_, _, hr, _⟩
        simpa [add_comm] using (OracleComp.IsCostBounded.pure
          (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (k (i', ⟨r'.val + 1, hr⟩)) 1).bind ih
      · simpa [add_comm] using (IsQueryBounded.query (spec := fun _ : WotsDom Salt X L w => X)
          (a', i', r', x')).bind ih

/-- Running `viaPlantCut a k cut p` against `H0` equals running `p` against
`plantCut H0 a k cut`. -/
public theorem run_viaPlantCut {Salt X α : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ)
    (p : ProbOracleComp (fun _ : WotsDom Salt X L w => X) α) :
    ProbOracleComp.run (viaPlantCut a k cut p) (fun q => pure (H₀ q)) =
      ProbOracleComp.run p (fun q => pure (plantCut H₀ a k cut q)) := by
  unfold viaPlantCut
  induction p using OracleComp.induction with
  | pure v => simp
  | query_bind q cont ih =>
    change ProbOracleComp.run
        (OracleComp.substitute _ (PFunctor.FreeM.bind (OracleComp.query q) cont)) _ =
      ProbOracleComp.run (OracleComp.query q >>= cont) _
    rw [OracleComp.substitute_bind]
    change ProbOracleComp.run (_ >>= fun a => OracleComp.substitute _ (cont a)) _ = _
    rw [run_bind, run_bind]
    cases q with
    | inl m =>
      change (ProbComp.unifFin m >>= fun c => _) = (ProbComp.unifFin m >>= fun c => _)
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c)
    | inr x =>
      rcases x with ⟨a', i', r', x'⟩
      rw [OracleComp.substitute_query]
      dsimp only
      rw [show ProbOracleComp.run (OracleComp.query (Sum.inr (a', i', r', x')))
            (fun q => pure (plantCut H₀ a k cut q)) =
          pure (plantCut H₀ a k cut (a', i', r', x')) from rfl]
      split_ifs with h
      · simp [plantCut, h, ih]
      · simp [plantCut, h, ih]

/-- Target predicate mapping each salted step-indexed query `(a, i, r, _)` with `r + 1 < w` to
the next planted chain value `k (i, r + 1)`. -/
@[expose] public def wotsTarget {Salt X : Type} {L w : ℕ} [DecidableEq Salt]
    (a : Salt) (k : Fin L × Fin w → X) : WotsDom Salt X L w → Option X :=
  fun (a', i', r', _) =>
    if h : a' = a ∧ r'.val + 1 < w then some (k (i', ⟨r'.val + 1, h.2⟩)) else none

/-- Stateful oracle handler that forwards all queries while latching `true` if any reply matches
`target`. -/
@[expose] public noncomputable def watchHandler {D R : Type} [DecidableEq R]
    (target : D → Option R) :
    (q : Sum ℕ D) → StateT Bool (ProbOracleComp (fun _ : D => R))
      (probOracleSpec (fun _ : D => R) q)
  | Sum.inl m => StateT.lift (OracleComp.query (Sum.inl m))
  | Sum.inr x => fun s =>
    ProbOracleComp.query x >>= fun r =>
      pure (r, s || match target x with | some y => decide (r = y) | none => false)

/-- Run `p` under `watchHandler target`, latching `true` if any target reply is observed and
skipping `next` upon completion. -/
@[expose] public noncomputable def watchTarget {D R α : Type} [DecidableEq R]
    (target : D → Option R) (p : ProbOracleComp (fun _ : D => R) α)
    (next : α → ProbOracleComp (fun _ : D => R) Bool) :
    ProbOracleComp (fun _ : D => R) Bool :=
  (OracleComp.interpret (watchHandler target) p).run false >>=
    fun vb => if vb.2 then pure true else next vb.1

/-- Simplification rule for `watchTarget` on a pure program. -/
public theorem watchTarget_pure {D R α : Type} [DecidableEq R]
    (target : D → Option R) (v : α) (next : α → ProbOracleComp (fun _ : D => R) Bool) :
    watchTarget target (pure v) next = next v := by
  simp [watchTarget]

private theorem watchTarget_inl {D R α : Type} [DecidableEq R]
    (target : D → Option R) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) α)
    (next : α → ProbOracleComp (fun _ : D => R) Bool) :
    watchTarget target (OracleComp.query (Sum.inl m) >>= cont) next =
      OracleComp.query (Sum.inl m) >>= fun c => watchTarget target (cont c) next := by
  simp [watchTarget, watchHandler, bind_assoc]

private theorem run_watchHandler_true {D R α : Type} [DecidableEq R]
    (H : D → R) (target : D → Option R) (p : ProbOracleComp (fun _ : D => R) α)
    (next : α → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[ProbOracleComp.run ((OracleComp.interpret (watchHandler target) p).run true >>=
      fun vb => if vb.2 then pure true else next vb.1) fun q => pure (H q)] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [ProbComp.eval_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have heq : (OracleComp.interpret (watchHandler target)
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)).run true =
          OracleComp.query (Sum.inl m) >>= fun c =>
            (OracleComp.interpret (watchHandler target) (cont c)).run true := by
        change (OracleComp.interpret (watchHandler target)
          (OracleComp.query (Sum.inl m) >>= cont)).run true = _
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        rfl
      rw [heq, bind_assoc, prob_run_query_inl]
      simp_rw [ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by positivity)]
    | inr x =>
      have heq : (OracleComp.interpret (watchHandler target)
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont)).run true =
          ProbOracleComp.query x >>= fun r =>
            (OracleComp.interpret (watchHandler target) (cont r)).run true := by
        change (OracleComp.interpret (watchHandler target)
          (OracleComp.query (Sum.inr x) >>= cont)).run true = _
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        dsimp only [watchHandler, StateT.run, bind, StateT.bind]
        simp only [Bool.true_or]
        change (ProbOracleComp.query x >>= fun r => pure (r, true)) >>=
            (fun ab => OracleComp.interpret (watchHandler target) (cont ab.1) ab.2) =
          ProbOracleComp.query x >>= fun r =>
            OracleComp.interpret (watchHandler target) (cont r) true
        simp only [bind_assoc, pure_bind]
      rw [heq, bind_assoc]
      change Pr[ProbOracleComp.run (OracleComp.query (Sum.inr x) >>= _) _] = 1
      rw [prob_run_query_inr]
      exact ih (H x)

private theorem watchTarget_inr_eq {D R α : Type} [DecidableEq R]
    (target : D → Option R) (x : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α)
    (next : α → ProbOracleComp (fun _ : D => R) Bool) :
    watchTarget target (OracleComp.query (Sum.inr x) >>= cont) next =
      ProbOracleComp.query x >>= fun r =>
        match target x with
        | some y =>
          if r = y then (OracleComp.interpret (watchHandler target) (cont r)).run true >>=
            fun vb => if vb.2 then pure true else next vb.1
          else watchTarget target (cont r) next
        | none => watchTarget target (cont r) next := by
  simp only [watchTarget, OracleComp.interpret_bind, OracleComp.interpret_query,
    StateT.run_bind, bind_assoc]
  rw [show (watchHandler target (Sum.inr x)).run false =
      ProbOracleComp.query x >>= fun r =>
        pure (r, match target x with | some y => decide (r = y) | none => false) by
    simp [watchHandler, StateT.run]]
  simp only [bind_assoc, pure_bind]
  congr 1
  funext r
  cases target x with
  | none => rfl
  | some y =>
    by_cases hry : r = y
    · simp [hry]
    · simp [hry]

/-- Step rule for `watchTarget` on an oracle query `Sum.inr x`. -/
public theorem prob_run_watchTarget_inr {D R α : Type} [DecidableEq R]
    (H : D → R) (target : D → Option R) (x : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α)
    (next : α → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inr x) >>= cont) next)
        fun q => pure (H q)] =
      match target x with
      | some y => if H x = y then 1
        else Pr[ProbOracleComp.run (watchTarget target (cont (H x)) next) fun q => pure (H q)]
      | none => Pr[ProbOracleComp.run (watchTarget target (cont (H x)) next)
        fun q => pure (H q)] := by
  rw [watchTarget_inr_eq]
  change Pr[ProbOracleComp.run (OracleComp.query (Sum.inr x) >>= _) _] = _
  rw [prob_run_query_inr]
  cases target x with
  | none => rfl
  | some y =>
    by_cases h : H x = y
    · simp only [h, ↓reduceIte]
      exact run_watchHandler_true H target (cont y) next
    · simp only [h, ↓reduceIte]

/-- Associativity of `watchTarget` across monadic bind under a deterministic oracle. -/
public theorem prob_watchTarget_bind_eq {D R α β : Type} [DecidableEq R]
    (H : D → R) (target : D → Option R) (p : ProbOracleComp (fun _ : D => R) α)
    (c : α → ProbOracleComp (fun _ : D => R) β)
    (next : β → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[ProbOracleComp.run (watchTarget target (p >>= c) next) fun q => pure (H q)] =
      Pr[ProbOracleComp.run (watchTarget target p fun v => watchTarget target (c v) next)
        fun q => pure (H q)] := by
  induction p using OracleComp.induction with
  | pure v => simp [watchTarget_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[ProbOracleComp.run
          (watchTarget target (OracleComp.query (Sum.inl m) >>= fun a => cont a >>= c) next) _] =
        Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inl m) >>= cont)
          fun v => watchTarget target (c v) next) _]
      rw [watchTarget_inl, watchTarget_inl, prob_run_query_inl, prob_run_query_inl]
      congr 1
      exact Finset.sum_congr rfl fun a _ => ih a
    | inr x =>
      change Pr[ProbOracleComp.run
          (watchTarget target (OracleComp.query (Sum.inr x) >>= fun r => cont r >>= c) next) _] =
        Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inr x) >>= cont)
          fun v => watchTarget target (c v) next) _]
      rw [prob_run_watchTarget_inr, prob_run_watchTarget_inr]
      cases target x with
      | none => exact ih (H x)
      | some y =>
        dsimp only
        split_ifs
        · rfl
        · exact ih (H x)

/-- Pointwise continuation dominance lifts through `watchTarget`. -/
public theorem prob_watchTarget_ge {D R α : Type} [DecidableEq R]
    (H : D → R) (target : D → Option R)
    (p : ProbOracleComp (fun _ : D => R) α)
    (c : α → ProbComp Bool) (next : α → ProbOracleComp (fun _ : D => R) Bool)
    (hstep : ∀ v, Pr[c v] ≤ Pr[ProbOracleComp.run (next v) fun q => pure (H q)]) :
    Pr[ProbOracleComp.run p (fun q => pure (H q)) >>= c] ≤
      Pr[ProbOracleComp.run (watchTarget target p next) fun q => pure (H q)] := by
  induction p using OracleComp.induction with
  | pure v => simpa [watchTarget_pure] using hstep v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) _ >>= c] ≤
        Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inl m) >>= cont) next) _]
      rw [run_bind, bind_assoc, watchTarget_inl, prob_run_query_inl]
      change Pr[ProbComp.unifFin m >>= fun a =>
        ProbOracleComp.run (cont a) (fun q => pure (H q)) >>= c] ≤ _
      rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih a) (by positivity)
    | inr x =>
      change Pr[ProbOracleComp.run (OracleComp.query (Sum.inr x) >>= cont) _ >>= c] ≤
        Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inr x) >>= cont) next) _]
      rw [run_bind, prob_run_watchTarget_inr]
      change Pr[(pure (H x) >>= fun r =>
          ProbOracleComp.run (cont r) (fun q => pure (H q))) >>= c] ≤ _
      rw [pure_bind]
      cases target x with
      | none => exact ih (H x)
      | some y =>
        dsimp only
        by_cases h : H x = y
        · rw [ite_eq_left h]
          exact Probability.PMF.toReal_apply_le_one _ _
        · rw [ite_eq_right h]
          exact ih (H x)

/-- Monotonicity of `watchTarget` in the continuation `next`. -/
public theorem prob_watchTarget_mono_next {D R α : Type} [DecidableEq R]
    (H : D → R) (target : D → Option R)
    (p : ProbOracleComp (fun _ : D => R) α)
    (n₁ n₂ : α → ProbOracleComp (fun _ : D => R) Bool)
    (hstep : ∀ v, Pr[ProbOracleComp.run (n₁ v) fun q => pure (H q)] ≤
      Pr[ProbOracleComp.run (n₂ v) fun q => pure (H q)]) :
    Pr[ProbOracleComp.run (watchTarget target p n₁) fun q => pure (H q)] ≤
      Pr[ProbOracleComp.run (watchTarget target p n₂) fun q => pure (H q)] := by
  induction p using OracleComp.induction with
  | pure v => simpa [watchTarget_pure] using hstep v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inl m) >>= cont) n₁)
        _] ≤ Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inl m) >>= cont) n₂)
        _]
      rw [watchTarget_inl, watchTarget_inl, prob_run_query_inl, prob_run_query_inl]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih a) (by positivity)
    | inr x =>
      change Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inr x) >>= cont) n₁)
        _] ≤ Pr[ProbOracleComp.run (watchTarget target (OracleComp.query (Sum.inr x) >>= cont) n₂)
        _]
      rw [prob_run_watchTarget_inr, prob_run_watchTarget_inr]
      cases target x with
      | none => exact ih (H x)
      | some y =>
        dsimp only
        split_ifs
        · exact le_rfl
        · exact ih (H x)

/-- If `watchTarget target p` already hits probability `1`, binding any continuation `c`
preserves probability `1`. -/
public theorem prob_watchTarget_bind_eq_one_of_left {D R α β : Type} [DecidableEq R]
    (H : D → R) (target : D → Option R) (p : ProbOracleComp (fun _ : D => R) α)
    (c : α → ProbOracleComp (fun _ : D => R) β)
    (next : β → ProbOracleComp (fun _ : D => R) Bool)
    (hp : Pr[ProbOracleComp.run (watchTarget target p (fun _ => pure false))
      fun q => pure (H q)] = 1) :
    Pr[ProbOracleComp.run (watchTarget target (p >>= c) next) fun q => pure (H q)] = 1 := by
  rw [prob_watchTarget_bind_eq]
  exact le_antisymm (Probability.PMF.toReal_apply_le_one _ _)
    (hp.symm.trans_le (prob_watchTarget_mono_next H target p _ _ fun _ => by simp))

/-- If `p` deterministically returns `v` against `H` and `watchTarget target (c v)` hits
probability `1`, then `watchTarget target (p >>= c)` hits probability `1`. -/
public theorem prob_watchTarget_bind_eq_one_of_run_pure {D R α β : Type} [DecidableEq R]
    (H : D → R) (target : D → Option R) (p : ProbOracleComp (fun _ : D => R) α)
    (v : α) (c : α → ProbOracleComp (fun _ : D => R) β)
    (next : β → ProbOracleComp (fun _ : D => R) Bool)
    (hp : ProbOracleComp.run p (fun q => pure (H q)) = pure v)
    (hc : Pr[ProbOracleComp.run (watchTarget target (c v) next) fun q => pure (H q)] = 1) :
    Pr[ProbOracleComp.run (watchTarget target (p >>= c) next) fun q => pure (H q)] = 1 := by
  rw [prob_watchTarget_bind_eq]
  refine le_antisymm (Probability.PMF.toReal_apply_le_one _ _)
    (le_trans ?_ (prob_watchTarget_ge H target p
      (fun u => ProbOracleComp.run (watchTarget target (c u) next) fun q => pure (H q))
      (fun u => watchTarget target (c u) next) fun _ => le_rfl))
  rw [hp, pure_bind, hc]

/-! ### `cylinderAcc` Upper Bound for `watchTarget` -/

/-- Single-query `cylinderAcc` step bound for a target-watching query against a bit-fixing
oracle `O`. -/
private theorem cylinderAcc_query_target_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P m : ℕ} (O : BitFixingOracle D R P) (target : D → Option R)
    (hI : ∀ u ∈ O.fixed, ∀ y, target u = some y → O.vals u ≠ y)
    {J : Finset D} (hJI : Disjoint J O.fixed) {z : D → R}
    (hJ : ∀ u ∈ J, ∀ y, target u = some y → z u ≠ y) (q : D)
    (f : R → ProbOracleComp (fun _ : D => R) Bool)
    (hstep : ∀ J' z' r, Disjoint J' O.fixed →
      (∀ u ∈ J', ∀ y, target u = some y → z' u ≠ y) →
      cylinderAcc O.toPMF J' z' (f r) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z
      (ProbOracleComp.query q >>= fun r =>
        match target q with | some y => if r = y then pure true else f r | none => f r) ≤
      ((m + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  have hm := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
    (show (0 : ℝ) ≤ (Fintype.card R : ℝ) ^ (J.card + 1) by positivity)
  by_cases hqI : q ∈ O.fixed
  · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr q) >>= _) ≤ _
    rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ h => (O.mem_support_toPMF_iff _).mp h) hqI]
    cases ht : target q with
    | none => exact (hstep J z (O.vals q) hJI hJ).trans hm
    | some y => simpa [hI q hqI y ht] using (hstep J z (O.vals q) hJI hJ).trans hm
  by_cases hqJ : q ∈ J
  · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr q) >>= _) ≤ _
    rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    cases ht : target q with
    | none => exact (hstep J z (z q) hJI hJ).trans hm
    | some y => simpa [hJ q hqJ y ht] using (hstep J z (z q) hJI hJ).trans hm
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hR_ne : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr q) >>= _) ≤ _
  cases ht : target q with
  | none =>
    rw [cylinderAcc_split_coord O.toPMF z hqJ]
    calc ∑ r : R, cylinderAcc O.toPMF (insert q J) (Function.update z q r) (f r)
        ≤ ∑ _r : R, (m : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 2) :=
          Finset.sum_le_sum fun r _ => (hstep _ _ r hJI' fun u hu y hy =>
            (Finset.mem_insert.mp hu).elim (fun h => by simp [h, ht] at hy)
              (fun h => by simp [show u ≠ q from fun e => hqJ (e ▸ h), hJ u h y hy])).trans_eq
            (by rw [Finset.card_insert_of_notMem hqJ])
      _ = (m : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ _ (J.card + 1),
            ← mul_div_assoc, mul_comm (Fintype.card R : ℝ), mul_div_mul_right _ _ hR_ne]
      _ ≤ _ := hm
  | some y =>
    have hhit := cylinderAcc_query_inr_hit_le O (z := z) hJI hqI hqJ (fun r => r = y)
      (fun _ _ h1 h2 => h1.trans h2.symm) f fun r hr =>
        (hstep _ _ r hJI' fun u hu y' hy' =>
          (Finset.mem_insert.mp hu).elim
            (fun h => by
              subst h
              simp [Option.some.inj (hy'.symm.trans ht), hr])
            (fun h => by simp [show u ≠ q from fun e => hqJ (e ▸ h), hJ u h y' hy'])).trans_eq
          (by
            rw [Finset.card_insert_of_notMem hqJ, pow_succ _ (J.card + 1)]
            field_simp [hR_ne])
    refine (le_of_eq ?_).trans (hhit.trans_eq ?_)
    · congr 2
      ext r
      dsimp only
      split_ifs
      · rfl
      · rfl
    · rw [pow_succ _ J.card]
      field_simp [hR_ne]

/-- `cylinderAcc` upper bound for a `k`-query program run under `watchTarget`. -/
public theorem cylinderAcc_watchTarget_le {D R α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P k m : ℕ} (O : BitFixingOracle D R P) (target : D → Option R)
    (hI : ∀ u ∈ O.fixed, ∀ y, target u = some y → O.vals u ≠ y)
    {p : ProbOracleComp (fun _ : D => R) α} (hp : p.IsQueryBounded k)
    (next : α → ProbOracleComp (fun _ : D => R) Bool)
    (hnext : ∀ v J z, Disjoint J O.fixed →
      (∀ u ∈ J, ∀ y, target u = some y → z u ≠ y) →
      cylinderAcc O.toPMF J z (next v) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1)) :
    ∀ J z, Disjoint J O.fixed → (∀ u ∈ J, ∀ y, target u = some y → z u ≠ y) →
      cylinderAcc O.toPMF J z (watchTarget target p next) ≤
        ((k + m : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure v n =>
    intro J z hJI hJ
    rw [watchTarget_pure]
    exact (hnext v J z hJI hJ).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left m n) (by positivity))
  | liftBind q cont n _ ih =>
    intro J z hJI hJ
    cases q with
    | inl d =>
      rw [watchTarget_inl, cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J z hJI hJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr x =>
      have heq_cyl (J' : Finset D) (z' : D → R) :
          cylinderAcc O.toPMF J' z' (watchTarget target (OracleComp.query (Sum.inr x) >>= cont)
            next) =
          cylinderAcc O.toPMF J' z' (ProbOracleComp.query x >>= fun r =>
            match target x with
            | some y => if r = y then pure true else watchTarget target (cont r) next
            | none => watchTarget target (cont r) next) := by
        simp only [cylinderAcc]
        refine Finset.sum_congr rfl fun H _ => ?_
        split_ifs
        · congr 1
          rw [prob_run_watchTarget_inr]
          change _ = Pr[ProbOracleComp.run (OracleComp.query (Sum.inr x) >>= _) _]
          rw [prob_run_query_inr]
          cases target x with
          | none => rfl
          | some y =>
            dsimp only
            by_cases h : H x = y
            · simp [h, ProbComp.eval_pure]
            · simp [h]
        · rfl
      rw [heq_cyl]
      simp only [Sum.elim_inr]
      have h := cylinderAcc_query_target_le (m := n + m) O target hI hJI hJ x
        (fun r => watchTarget target (cont r) next) fun J' z' r hJI' hJ' => ih r J' z' hJI' hJ'
      rwa [show n + m + 1 = n + 1 + m by omega] at h

end Cslib.Crypto.AIROM.SaltedWOTS
