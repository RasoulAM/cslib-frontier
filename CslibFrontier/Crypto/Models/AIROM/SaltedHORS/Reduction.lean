/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.BadEvents
import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Planting
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle HORS `BF-ROM` Unforgeability Reduction

Proves an unconditional, information-theoretic `(P, T)`-`BF-ROM` bound on the adaptive
`EUF-r-CMA` forgery probability of salted HORS (`H : Salt x Fin t x K -> R`):

```
Pr[bfromGame O (saltedHorsUncoveredExp S r) B] <=
  P / (|Salt| * |K|) + ((r + 1) * T + 1) / |K| +
  P / (|Salt| * |R|) + ((r + 1) * T + 1) / |R|.
```

## Main results

* `Cslib.Crypto.AIROM.SaltedHORS.bfrom_saltedHorsUncovered_le`: unconditional `(P, T)`-`BF-ROM`
  bound valid for all `t, k, r, P, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedHORS.bfrom_saltedHors_le`: standard `EUF-r-CMA` `(P, T)`-`BF-ROM`
  bound under `IsSubsetResilient S r`.
-/

namespace Cslib.Crypto.AIROM.SaltedHORS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {Salt K R Msg State : Type} {t k : ℕ}

/-! ### Image-Hitting Oracle Program `winYProg` -/

/-- Intercept revealed secret-key queries `(a, i, x)` (`rev i = some x`) with `y i`. -/
private noncomputable def interceptRev [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (y : Fin t → R) (rev : Fin t → Option K) {α : Type} :
    ProbOracleComp (fun _ : Salt × Fin t × K => R) α →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) α :=
  ProbOracleComp.simulate fun (qa, qi, qx) =>
    if qa = a ∧ rev qi = some qx then pure (y qi)
    else ProbOracleComp.query (qa, qi, qx)

/-- Running `interceptRev a y rev p` against `H` equals running `p` against
`blindOracle a y H rev`. -/
private theorem run_interceptRev [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (y : Fin t → R) (H : Salt × Fin t × K → R) (rev : Fin t → Option K) {α : Type}
    (p : ProbOracleComp (fun _ : Salt × Fin t × K => R) α) :
    (interceptRev a y rev p).run (fun q => pure (H q)) =
      p.run (fun q => pure (blindOracle a y H rev q)) := by
  rw [interceptRev, run_simulate]
  congr 1
  funext ⟨qa, qi, qx⟩
  by_cases h : qa = a ∧ rev qi = some qx
  · simp [h, blindOracle]
  · simp [h, blindOracle]

/-- `interceptRev` preserves query bounds. -/
private theorem isQueryBounded_interceptRev [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (y : Fin t → R) (rev : Fin t → Option K) {α : Type}
    {p : ProbOracleComp (fun _ : Salt × Fin t × K => R) α} {n : ℕ} (hp : p.IsQueryBounded n) :
    (interceptRev a y rev p).IsQueryBounded n := by
  refine hp.simulate fun ⟨qa, qi, qx⟩ => ?_
  by_cases h : qa = a ∧ rev qi = some qx
  · simp only [h, and_self, ↓reduceIte]
    exact .pure (y qi) 1
  · simp only [h, ↓reduceIte]
    exact .query (qa, qi, qx)

/-- Residual `y`-image-hitting oracle program after latching unrevealed secret-key hits. -/
private noncomputable def winYProg [DecidableEq Salt] [DecidableEq K]
    [DecidableEq Msg] [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (sk : Fin t → K) (y : Fin t → R)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ℕ → List Msg → (Fin t → Option K) → Option (State × (Fin k → K)) →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool
  | rem, log, rev, st => do
    match ← interceptRev a y rev (B ⟨a, y, st⟩) with
    | .forge m sig =>
      match firstUncovered S log m with
      | some j =>
        if m ∉ log then
          let z ← ProbOracleComp.query (a, S m j, sig j)
          return decide (z = y (S m j))
        else return false
      | none => return false
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        winYProg S a sk y B rem' (m :: log) (revealRev S rev m sk) (some (st', horsSign S sk m))

private theorem prob_forge_le_hit_add_y
    [DecidableEq Salt] [DecidableEq K] [DecidableEq Msg] [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (sk : Fin t → K) (y : Fin t → R)
    (H : Salt × Fin t × K → R) (log : List Msg) (m : Msg) (sig : Fin k → K) :
    ProbComp.eval ((horsVerifyM S a y m sig >>= fun ok =>
      pure (decide (m ∉ log ∧ (!true || (firstUncovered S log m).isSome) = true ∧ ok = true))).run
        fun q => pure (plantKey a sk H y q)) true ≤
      hitKeyForgeTerm S log sk m sig +
      (match firstUncovered S log m with
        | some j =>
          if m ∉ log then if H (a, S m j, sig j) = y (S m j) then (1 : ℝ≥0∞) else 0 else 0
        | none => 0) := by
  simp only [run_bind, run_horsVerifyM, run_pure, pure_bind, ProbComp.eval_pure, PMF.pure_apply,
    hitKeyForgeTerm]
  cases hj : firstUncovered S log m with
  | none => simp
  | some j =>
    by_cases hm : m ∉ log
    · by_cases hok : horsVerify S (plantKey a sk H y) a y m sig = true
      · have hslot := (of_decide_eq_true hok) j
        by_cases hsk : sig j = sk (S m j)
        · simp [hm, hok, hsk]
        · simp only [plantKey, true_and, hsk, ↓reduceIte] at hslot
          simp [hm, hok, hsk, hslot]
      · simp [hm, hok]
    · simp [hm]

private theorem prob_winYProg_eq
    [DecidableEq Salt] [DecidableEq K] [DecidableEq Msg] [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (sk : Fin t → K) (y : Fin t → R)
    (H : Salt × Fin t × K → R)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State))
    (rem : ℕ) (log : List Msg) (rev : Fin t → Option K) (st : Option (State × (Fin k → K))) :
    ProbComp.eval ((winYProg S a sk y B rem log rev st).run fun q => pure (H q)) true =
      ∑' resp, ProbComp.eval ((B ⟨a, y, st⟩).run fun q => pure (blindOracle a y H rev q)) resp *
        match resp with
        | .forge m sig => match firstUncovered S log m with
          | some j => if m ∉ log then if H (a, S m j, sig j) = y (S m j) then 1 else 0 else 0
          | none => 0
        | .sign m st' => match rem with
          | 0 => 0
          | rem' + 1 => ProbComp.eval ((winYProg S a sk y B rem' (m :: log) (revealRev S rev m sk)
              (some (st', horsSign S sk m))).run fun q => pure (H q)) true := by
  rw [winYProg, run_bind, run_interceptRev, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_congr fun resp => ?_
  cases resp with
  | sign _ _ =>
    cases rem with
    | zero => simp [run_pure, ProbComp.eval_pure, PMF.pure_apply]
    | succ _ => simp
  | forge m sig =>
    dsimp only
    cases hj : firstUncovered S log m with
    | none => simp [run_pure, ProbComp.eval_pure, PMF.pure_apply]
    | some j =>
      by_cases hm : m ∉ log
      · by_cases hH : H (a, S m j, sig j) = y (S m j)
        · simp [hm, hH, run_query, ProbComp.eval_pure, PMF.pure_apply]
        · simp [hm, hH, run_query, ProbComp.eval_pure, PMF.pure_apply]
      · simp [hm, run_pure, ProbComp.eval_pure, PMF.pure_apply]

/-- Decomposes the planted real-experiment forgery probability into `hitKeyMass` plus `winYProg`. -/
private theorem prob_real_le_hitKey_add_winY
    [DecidableEq Salt] [DecidableEq K] [DecidableEq Msg] [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (sk : Fin t → K) (y : Fin t → R)
    (H : Salt × Fin t × K → R)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ∀ (rem : ℕ) (log : List Msg) (rev : Fin t → Option K) (st : Option (State × (Fin k → K))),
      RevAgrees rev sk →
      ProbComp.eval ((saltedHorsLoopWith true S a y sk B rem log st).run
        fun q => pure (plantKey a sk H y q)) true ≤
        hitKeyMass S a y H B rem log rev st sk +
          ProbComp.eval ((winYProg S a sk y B rem log rev st).run fun q => pure (H q)) true
  | rem, log, rev, st, hag => by
    let c₁ : HorsQuery Msg k K State → ℝ≥0∞
      | .forge m sig => ProbComp.eval ((horsVerifyM S a y m sig >>= fun ok =>
          pure (decide (m ∉ log ∧ (!true || (firstUncovered S log m).isSome) = true ∧
            ok = true))).run fun q => pure (plantKey a sk H y q)) true
      | .sign m st' => match rem with
        | 0 => 0
        | rem' + 1 => ProbComp.eval ((saltedHorsLoopWith true S a y sk B rem' (m :: log)
            (some (st', horsSign S sk m))).run fun q => pure (plantKey a sk H y q)) true
    let cHit : HorsQuery Msg k K State → ℝ≥0∞
      | .forge m sig => hitKeyForgeTerm S log sk m sig
      | .sign m st' => match rem with
        | 0 => 0
        | rem' + 1 => hitKeyMass S a y H B rem' (m :: log) (revealRev S rev m sk)
            (some (st', horsSign S sk m)) sk
    let c₂ : HorsQuery Msg k K State → ℝ≥0∞
      | .forge m sig => match firstUncovered S log m with
        | some j => if m ∉ log then if H (a, S m j, sig j) = y (S m j) then 1 else 0 else 0
        | none => 0
      | .sign m st' => match rem with
        | 0 => 0
        | rem' + 1 => ProbComp.eval ((winYProg S a sk y B rem' (m :: log) (revealRev S rev m sk)
            (some (st', horsSign S sk m))).run fun q => pure (H q)) true
    have hlhs : ProbComp.eval ((saltedHorsLoopWith true S a y sk B rem log st).run
        fun q => pure (plantKey a sk H y q)) true = ∑' resp,
          ProbComp.eval ((B ⟨a, y, st⟩).run fun q => pure (plantKey a sk H y q)) resp *
            c₁ resp := by
      rw [saltedHorsLoopWith, run_bind, ProbComp.eval_bind, PMF.bind_apply]
      refine tsum_congr fun resp => ?_
      cases resp with
      | forge m sig => simp [c₁, ProbComp.eval_pure, PMF.pure_apply]
      | sign m st' =>
        cases rem with
        | zero => simp [c₁, run_pure, ProbComp.eval_pure, PMF.pure_apply]
        | succ _ => simp [c₁]
    rw [hlhs, prob_winYProg_eq S a sk y H B rem log rev st]
    unfold hitKeyMass
    refine prob_run_le_latch_add (plantKey a sk H y) (blindOracle a y H rev) (unrevHit a sk rev)
      (B ⟨a, y, st⟩) c₁ c₂ cHit (fun resp => by
        cases resp with
        | forge _ _ => exact PMF.coe_le_one _ _
        | sign _ _ =>
          cases rem with
          | zero => exact zero_le
          | succ _ => exact PMF.coe_le_one _ _)
      (fun _ hno => plantKey_eq_blindOracle a sk y H hag hno) fun resp => by
        cases resp with
        | forge m sig => exact prob_forge_le_hit_add_y S a sk y H log m sig
        | sign m st' =>
          cases rem with
          | zero => simp [c₁, cHit, c₂]
          | succ rem' =>
            exact prob_real_le_hitKey_add_winY S a sk y H B rem' (m :: log) (revealRev S rev m sk)
              (some (st', horsSign S sk m)) (revAgrees_reveal hag m)

/-! ### `cylinderAcc` Bound on `winYProg` -/

/-- Invariant asserting that all `a`-salt entries of `z` on `J` avoid the planted image `y`. -/
private def avoidsY (a : Salt) (y : Fin t → R) (J : Finset (Salt × Fin t × K))
    (z : Salt × Fin t × K → R) : Prop :=
  ∀ i x, (a, i, x) ∈ J → z (a, i, x) ≠ y i

/-- Single-query `cylinderAcc` step bound preserving `avoidsY` across `O.fixed` and `J`. -/
private theorem cylinderAcc_query_hitY_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle (Salt × Fin t × K) R P) {a : Salt} {y : Fin t → R}
    {m : ℕ} {J : Finset (Salt × Fin t × K)} (hJI : Disjoint J O.fixed)
    {z : Salt × Fin t × K → R} {qa : Salt} {qi : Fin t} {qx : K}
    (hyI : avoidsY a y O.fixed O.vals)
    (hyJ : avoidsY a y J z)
    (f : R → ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool)
    (hstep : ∀ J' z' r, Disjoint J' O.fixed → avoidsY a y J' z' →
      (qa = a → r ≠ y qi) →
      cylinderAcc O.toPMF J' z' (f r) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr (qa, qi, qx)) >>= f) ≤
      ((m + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  let q : Salt × Fin t × K := (qa, qi, qx)
  have hm := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
    (show (0 : ℝ) ≤ (Fintype.card R : ℝ) ^ (J.card + 1) by positivity)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ h => (O.mem_support_toPMF_iff _).mp h) hqI]
    exact (hstep J z (O.vals q) hJI hyJ fun h => by
      subst h
      exact hyI qi qx hqI).trans hm
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (hstep J z (z q) hJI hyJ fun h => by
      subst h
      exact hyJ qi qx hqJ).trans hm
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hhit : cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= fun r =>
        @ite _ (qa = a ∧ r = y qi) (Classical.propDecidable _) (pure true) (f r)) := by
    rw [cylinderAcc_split_coord O.toPMF z hqJ, cylinderAcc_split_coord O.toPMF z hqJ]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : qa = a ∧ r = y qi
    · rw [ite_eq_left hr, cylinderAcc_pure_true]
      exact cylinderAcc_le_cylinder _ _ _ _
    · rw [ite_eq_right hr]
  have hcore := cylinderAcc_query_inr_hit_le (n := m) (z := z) O hJI hqI hqJ
    (fun r => qa = a ∧ r = y qi)
    (fun _ _ h1 h2 => h1.2.trans h2.2.symm) f fun r hnr => by
      refine (hstep _ _ r hJI' (fun i x hu => (Finset.mem_insert.mp hu).elim
        (fun h => by
          obtain ⟨ha, hix⟩ := Prod.mk.inj h
          obtain ⟨hi, hx⟩ := Prod.mk.inj hix
          subst ha
          subst hi
          subst hx
          simpa [q] using fun heq => hnr ⟨rfl, heq⟩)
        (fun h => by
          have hne : (a, i, x) ≠ q := fun e => hqJ (e ▸ h)
          simpa [Function.update_of_ne hne] using hyJ i x h))
        (fun h heq => hnr ⟨h, heq⟩)).trans_eq ?_
      rw [Finset.card_insert_of_notMem hqJ, mul_one_div, div_div, ← pow_succ']
  exact (hhit.trans hcore).trans_eq (by rw [mul_one_div, div_div, ← pow_succ'])

/-- Bind `cylinderAcc` bound preserving `avoidsY` over an `n`-query-bounded prefix. -/
private theorem cylinderAcc_bind_hitY_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    {P n m : ℕ} {α : Type} (O : BitFixingOracle (Salt × Fin t × K) R P) {a : Salt}
    {y : Fin t → R} (hyI : avoidsY a y O.fixed O.vals)
    {p : ProbOracleComp (fun _ : Salt × Fin t × K => R) α} (hp : p.IsQueryBounded n)
    (cont : α → ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool)
    (hcont : ∀ v J' z', Disjoint J' O.fixed → avoidsY a y J' z' →
      cylinderAcc O.toPMF J' z' (cont v) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1)) :
    ∀ J, Disjoint J O.fixed → ∀ z, avoidsY a y J z →
      cylinderAcc O.toPMF J z (p >>= cont) ≤
        ((n + m : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure v n' =>
    intro J hJI z hyJ
    simp only [pure_bind]
    exact (hcont v J z hJI hyJ).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left m n') (by positivity))
  | liftBind q cont' n' _ ih =>
    intro J hJI z hyJ
    simp only [bind_assoc]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl, Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z hyJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      rcases q with ⟨qa, qi, qx⟩
      simp only [Sum.elim_inr]
      exact (cylinderAcc_query_hitY_le (m := n' + m) O hJI hyI hyJ _
        fun J' z' r hJ' hyJ' _ => ih r J' hJ' z' hyJ').trans_eq (by
          congr 2
          omega)

/-- `cylinderAcc` upper bound `((rem + 1) * T + 1) / |R| ^ (|J| + 1)` on `winYProg`. -/
private theorem cylinderAcc_winYProg_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] [DecidableEq Msg]
    {P T : ℕ} (O : BitFixingOracle (Salt × Fin t × K) R P)
    (S : Msg → Fin k → Fin t) (a : Salt) (sk : Fin t → K) (y : Fin t → R)
    (hyI : avoidsY a y O.fixed O.vals)
    {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List Msg) (rev : Fin t → Option K) (st : Option (State × (Fin k → K)))
      (J : Finset (Salt × Fin t × K)), Disjoint J O.fixed →
      ∀ z, avoidsY a y J z →
      cylinderAcc O.toPMF J z (winYProg S a sk y B rem log rev st) ≤
        (((rem + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1)
  | rem, log, rev, st, J, hJI, z, hyJ => by
    unfold winYProg
    refine (cylinderAcc_bind_hitY_le O hyI (isQueryBounded_interceptRev a y rev (hB ⟨a, y, st⟩))
      _ (m := rem * T + 1) (fun resp J' z' hJ' hyJ' => ?_) J hJI z hyJ).trans_eq (by
        congr 2
        ring)
    cases resp with
    | forge m sig =>
      dsimp only
      cases firstUncovered S log m with
      | none =>
        rw [cylinderAcc_pure_false]
        positivity
      | some j =>
        by_cases hm : m ∉ log
        · simp only [ite_eq_left hm]
          change cylinderAcc O.toPMF J' z'
            (OracleComp.query (Sum.inr (a, S m j, sig j)) >>=
              fun z => pure (decide (z = y (S m j)))) ≤ _
          exact (cylinderAcc_query_hitY_le (m := 0) O hJ' hyI hyJ' _ fun _ _ _ _ _ hr => by
            rw [decide_eq_false (hr rfl), cylinderAcc_pure_false]
            simp).trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos _)
              (by positivity))
        · simp only [ite_eq_right hm, cylinderAcc_pure_false]
          positivity
    | sign m st' =>
      dsimp only
      cases rem with
      | zero =>
        rw [cylinderAcc_pure_false]
        positivity
      | succ rem' =>
        exact cylinderAcc_winYProg_le O S a sk y hyI hB rem' (m :: log) (revealRev S rev m sk)
          (some (st', horsSign S sk m)) J' hJ' z' hyJ'

/-! ### Averaging Bounds -/

private theorem avg_salt_y_le {Salt K R : Type} {t P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R]
    (O : BitFixingOracle (Salt × Fin t × K) R P)
    (f : Salt → (Fin t → K) → (Salt × Fin t × K → R) → (Fin t → R) → ℝ)
    (g : Salt → (Fin t → R) → ℝ) (c : ℝ)
    (hbound : ∀ a sk y, ∑ H, (O.toPMF H).toReal * f a sk H y ≤ g a y + c) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ sk : Fin t → K,
      (uniformOracle (Fin t) K sk).toReal * ∑ H, (O.toPMF H).toReal *
        ∑ y : Fin t → R, (uniformOracle (Fin t) R y).toReal * f a sk H y ≤
      ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ y : Fin t → R, (uniformOracle (Fin t) R y).toReal * g a y) + c := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hstep a sk : ∑ H, (O.toPMF H).toReal *
      ∑ y, (uniformOracle (Fin t) R y).toReal * f a sk H y ≤
      (∑ y, (uniformOracle (Fin t) R y).toReal * g a y) + c := by
    have hswap : ∑ H, (O.toPMF H).toReal * ∑ y, (uniformOracle (Fin t) R y).toReal * f a sk H y =
        ∑ y, (uniformOracle (Fin t) R y).toReal * ∑ H, (O.toPMF H).toReal * f a sk H y := by
      sum_ring
    rw [hswap]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbound a sk y)
      ENNReal.toReal_nonneg).trans_eq (by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Probability.PMF.sum_toReal, one_mul])
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun sk _ =>
    mul_le_mul_of_nonneg_left (hstep a sk) ENNReal.toReal_nonneg) (by positivity)).trans_eq ?_
  simp_rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hSalt.ne']

private theorem avg_hitKey_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq Msg]
    {P r T : ℕ} (S : Msg → Fin k → Fin t)
    (O : BitFixingOracle (Salt × Fin t × K) R P)
    {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ sk : Fin t → K,
      (uniformOracle (Fin t) K sk).toReal * ∑ H, (O.toPMF H).toReal * ∑ y : Fin t → R,
        (uniformOracle (Fin t) R y).toReal *
          (hitKeyMass S a y H B r [] (fun _ => none) none sk).toReal ≤
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hinner a y H : ∑ sk, (uniformOracle (Fin t) K sk).toReal *
        (hitKeyMass S a y H B r [] (fun _ => none) none sk).toReal ≤
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (skDist_none (K := K) (t := t) ▸
        expect_hitKeyMass_le S a y H hB r [] (fun _ => none) none (by simp [RevCovers]))
    rw [ENNReal.toReal_sum fun sk _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (hitKeyMass_ne_top S a y H B r [] (fun _ => none) none sk),
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
    simpa only [ENNReal.toReal_mul] using h
  have hbound := avg_salt_y_le (K := K) O
    (fun a _ H y => ∑ sk, (uniformOracle (Fin t) K sk).toReal *
      (hitKeyMass S a y H B r [] (fun _ => none) none sk).toReal) (fun _ _ => 0)
    ((((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ))
    fun a _ y => (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hinner a y H)
      ENNReal.toReal_nonneg).trans_eq (by simp [← Finset.sum_mul, Probability.PMF.sum_toReal])
  simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, mul_zero,
    Finset.sum_const_zero, zero_add] at hbound
  exact (le_of_eq (by sum_ring)).trans hbound

private theorem avg_winY_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] [DecidableEq Msg]
    {P r T : ℕ} (S : Msg → Fin k → Fin t)
    (O : BitFixingOracle (Salt × Fin t × K) R P)
    {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ sk : Fin t → K,
      (uniformOracle (Fin t) K sk).toReal * ∑ H, (O.toPMF H).toReal * ∑ y : Fin t → R,
        (uniformOracle (Fin t) R y).toReal *
          Pr[(winYProg S a sk y B r [] (fun _ => none) none).run fun q => pure (H q)] ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  let badY (a : Salt) (y : Fin t → R) : Prop :=
    ∃ u ∈ O.fixed, (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
  refine (avg_salt_y_le O
    (fun a sk H y => Pr[(winYProg S a sk y B r [] (fun _ => none) none).run fun q => pure (H q)])
    (fun a y => if badY a y then (1 : ℝ) else 0)
    ((((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) fun a sk y => ?_).trans
    (add_le_add (prob_badY_le O) le_rfl)
  by_cases hb : badY a y
  · rw [ite_eq_left hb]
    exact (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Probability.PMF.toReal_apply_le_one _ _)).trans <|
      (Probability.PMF.sum_toReal O.toPMF).le.trans (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_right hb, zero_add]
    have hyI : avoidsY a y O.fixed O.vals := fun ui ux hu hv =>
      hb ⟨(a, ui, ux), hu, rfl, hv⟩
    have h0 := cylinderAcc_winYProg_le O S a sk y hyI hB r [] (fun _ => none) none ∅
      (Finset.disjoint_empty_left _) O.vals (by simp [avoidsY])
    rwa [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      Finset.card_empty, zero_add, pow_one] at h0

end Helpers

/-! ### Main `BF-ROM` Unforgeability Bounds -/

/-- **Unconditional `BF-ROM` Salted HORS Unforgeability Bound.** Against any `P`-bit-fixing
oracle `O` on `Salt x Fin t x K -> R`, every adaptive `r`-signing-query adversary making at most
`T` random-oracle queries per round wins the uncovered-index `EUF-r-CMA` game with probability at
most `P / (|Salt| * |K|) + ((r + 1) * T + 1) / |K| + P / (|Salt| * |R|) + ((r + 1) * T + 1) / |R|`.
Valid for all `t, k, r, P, T : Nat`. -/
public theorem bfrom_saltedHorsUncovered_le {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    [DecidableEq Msg]
    {P r T : ℕ} (S : Msg → Fin k → Fin t)
    (O : BitFixingOracle (Salt × Fin t × K) R P)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedHorsUncoveredExp S r) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  let : Fintype (Salt × Fin t × K → R) := Pi.instFintype
  let realP a sk y (H : Salt × Fin t × K → R) :=
    Pr[(saltedHorsLoopWith true S a y sk B r [] none).run fun q => pure (H q)]
  let badKey (a : Salt) (sk : Fin t → K) : Prop := ∃ i : Fin t, (a, i, sk i) ∈ O.fixed
  let hitK a y (H : Salt × Fin t × K → R) sk :=
    (hitKeyMass S a y H B r [] (fun _ => none) none sk).toReal
  let winY a sk y (H : Salt × Fin t × K → R) :=
    Pr[(winYProg S a sk y B r [] (fun _ => none) none).run fun q => pure (H q)]
  have hsplit : (Game.succProbability (bfromGame O (saltedHorsUncoveredExp S r) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ sk : Fin t → K,
        (uniformOracle (Fin t) K sk).toReal * ∑ H, (O.toPMF H).toReal *
          realP a sk (horsPk H a sk) H := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun H : Pr[(saltedHorsUncoveredExp S r B).run fun q => pure (H q)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a, ∑ sk,
          (uniformOracle (Fin t) K sk).toReal * realP a sk (horsPk H a sk) H := by
      simp only [saltedHorsUncoveredExp, run_bind, run_sample, run_horsPkM, pure_bind,
        ProbComp.probability_bind, ProbComp.eval_uniform, div_eq_inv_mul, uniformOracle, realP,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
    simp_rw [hrun, mul_left_comm _ (Fintype.card Salt : ℝ)⁻¹, ← Finset.mul_sum]
    refine congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun sk _ => Finset.sum_congr rfl fun H _ => by ring
  have hplant a sk : ∑ H, (O.toPMF H).toReal * realP a sk (horsPk H a sk) H ≤
      (if badKey a sk then (1 : ℝ) else 0) + ∑ H, (O.toPMF H).toReal *
        ∑ y, (uniformOracle (Fin t) R y).toReal * (hitK a y H sk + winY a sk y H) := by
    by_cases hb : badKey a sk
    · rw [ite_eq_left hb]
      exact (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans <|
        (Probability.PMF.sum_toReal O.toPMF).le.trans <| le_add_of_nonneg_right <|
          Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
            Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by positivity)
    · rw [ite_eq_right hb, zero_add, sum_toReal_plantKey_eq O a sk (fun i hi => hb ⟨i, hi⟩)
        (fun H => realP a sk (horsPk H a sk) H)]
      refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg
      rw [show horsPk (plantKey a sk H y) a sk = y from funext fun _ => by simp [horsPk, plantKey]]
      have hfin := hitKeyMass_ne_top S a y H B r [] (fun _ => none) none sk
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, PMF.apply_ne_top _ _⟩)
        (prob_real_le_hitKey_add_winY S a sk y H B r [] (fun _ => none) none
          (by simp [RevAgrees]))).trans_eq
        (ENNReal.toReal_add hfin (PMF.apply_ne_top _ _))
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun sk _ =>
    mul_le_mul_of_nonneg_left (hplant a sk) ENNReal.toReal_nonneg)
    (show (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹ by positivity)).trans ?_
  repeat simp_rw [mul_add, Finset.sum_add_distrib]
  linarith [prob_badKey_le O, avg_hitKey_le (r := r) S O hB, avg_winY_le (r := r) S O hB]

/-- **Standard `BF-ROM` Salted HORS `EUF-r-CMA` Bound.** Under `IsSubsetResilient S r`, the same
unconditional bound applies to the standard `EUF-r-CMA` experiment `saltedHorsExp S r`. -/
public theorem bfrom_saltedHors_le {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    [DecidableEq Msg]
    {P r T : ℕ} {S : Msg → Fin k → Fin t} (hres : IsSubsetResilient S r)
    (O : BitFixingOracle (Salt × Fin t × K) R P)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedHorsExp S r) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  unfold bfromGame
  rw [saltedHorsExp_eq_uncovered_of_isSubsetResilient hres]
  exact bfrom_saltedHorsUncovered_le S O B hB

end Cslib.Crypto.AIROM.SaltedHORS
