/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Depth-Truncation and Coin-Fixing Reductions for Closed UC Machines

Library infrastructure (no cited result): reduces distinguishing-advantage bounds and exact output
equality for two closed interactive machines against an arbitrary (possibly unbounded-depth)
Boolean-valued program to the same statement against every finite-depth query-bounded program. Each
program is truncated at depth `n` by returning `false` when the depth budget runs out; acceptance
probabilities increase monotonically to the untruncated acceptance probability by monotone
convergence of extended nonnegative real series.

It also eliminates private uniform samples at a fixed external-query budget: a one-sided
coin-fixing induction over weighted state distributions selects, at each private sample, an outcome
maximizing the one-sided acceptance-mass difference, lifting a bound over
`Cslib.OracleComp.IsQueryBounded` programs (which count private samples) to
`Cslib.ProbOracleComp.IsQueryBounded` programs (which count only external queries) of the same
budget. Unlike `Cslib.ProbOracleComp.coinLaw`, this requires no finiteness on the reply types.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.advantage_run_le_of_queryBounded`: lifts a uniform
  `Cslib.Crypto.Game.advantage` bound over all `Cslib.OracleComp.IsQueryBounded` Boolean programs
  to any Boolean program.
* `Cslib.Crypto.Protocols.UC.Machine.eval_run_eq_of_queryBounded`: lifts exact output-distribution
  equality over all `Cslib.OracleComp.IsQueryBounded` Boolean programs to any Boolean program.
* `Cslib.Crypto.Protocols.UC.Machine.advantage_run_le_of_extQueryBounded`: lifts a
  `Cslib.Crypto.Game.advantage` bound over `Cslib.OracleComp.IsQueryBounded` Boolean programs of
  budget `q` to any `Cslib.ProbOracleComp.IsQueryBounded` Boolean program of the same budget `q`,
  over arbitrary (possibly infinite) reply types.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

open Cslib.Crypto
open scoped ENNReal NNReal

private def truncFalse {ι : Type} {spec : OracleSpec ι} (n : ℕ) :
    OracleComp spec Bool → OracleComp spec Bool
  | .pure b => .pure b
  | .liftBind q k => match n with
    | 0 => .pure false
    | m + 1 => .liftBind q fun r => truncFalse m (k r)

private theorem isQueryBounded_truncFalse {ι : Type} {spec : OracleSpec ι} :
    ∀ (n : ℕ) (p : OracleComp spec Bool), OracleComp.IsQueryBounded (truncFalse n p) n
  | n, .pure b => by
    rw [truncFalse]
    exact .pure b n
  | 0, .liftBind _ _ => by
    rw [truncFalse]
    exact .pure false 0
  | n + 1, .liftBind q k =>
    .liftBind q (fun r => truncFalse n (k r)) n fun r => isQueryBounded_truncFalse n (k r)

private theorem truncFalse_runFrom_mono_iSup {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool) :
    ∀ s : M.State,
      (Monotone fun n => (closeEval (M.runFrom (truncFalse n p) s)).map Prod.fst true) ∧
        (⨆ n, (closeEval (M.runFrom (truncFalse n p) s)).map Prod.fst true) =
          (closeEval (M.runFrom p s)).map Prod.fst true := by
  induction p using OracleComp.induction with
  | pure b =>
    intro s
    have hp (n : ℕ) : truncFalse (spec := probOracleSpec E) n (pure b) = pure b := by
      unfold truncFalse
      rfl
    simp_rw [hp]
    exact ⟨fun _ _ _ => le_rfl, ciSup_const⟩
  | query_bind q k ih =>
    intro s
    have hstep (n : ℕ) :
        (closeEval (M.runFrom (truncFalse (n + 1)
          (PFunctor.FreeM.bind (OracleComp.query q) k)) s)).map Prod.fst true =
        ∑' x, closeEval (M.runFrom (OracleComp.query q) s) x *
          (closeEval (M.runFrom (truncFalse n (k x.1)) x.2)).map Prod.fst true := by
      change (closeEval (M.runFrom (OracleComp.query q >>=
        fun r => truncFalse n (k r)) s)).map Prod.fst true = _
      rw [runFrom_bind, closeEval_bind, PMF.map_bind, PMF.bind_apply]
    have hmono : Monotone fun n => (closeEval (M.runFrom (truncFalse n
        (PFunctor.FreeM.bind (OracleComp.query q) k)) s)).map Prod.fst true :=
      monotone_nat_of_le_succ fun
        | 0 => by
          change (closeEval (M.runFrom (pure false) s)).map Prod.fst true ≤ _
          simp
        | n + 1 => by
          rw [hstep n, hstep (n + 1)]
          exact tsum_le_tsum fun x =>
            mul_le_mul_of_nonneg_left ((ih x.1 x.2).1 (Nat.le_succ n)) zero_le
    refine ⟨hmono, ?_⟩
    rw [← hmono.iSup_nat_add 1]
    simp_rw [hstep]
    rw [← ENNReal.tsum_iSup_of_monotone (f := fun n (x : probOracleSpec E q × M.State) =>
        closeEval (M.runFrom (OracleComp.query q) s) x *
          (closeEval (M.runFrom (truncFalse n (k x.1)) x.2)).map Prod.fst true)
      fun x _ _ hmn => mul_le_mul_of_nonneg_left ((ih x.1 x.2).1 hmn) zero_le]
    change _ = (closeEval (M.runFrom (OracleComp.query q >>= k) s)).map Prod.fst true
    rw [runFrom_bind, closeEval_bind, PMF.map_bind, PMF.bind_apply]
    exact tsum_congr fun x => (ENNReal.mul_iSup _ _).symm.trans (congrArg _ (ih x.1 x.2).2)

private theorem truncFalse_eval_run_iSup {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool) :
    (⨆ n, (M.run (truncFalse n p)).eval true) = (M.run p).eval true := by
  simp_rw [eval_run_eq_bind_closeEval, PMF.bind_apply]
  rw [← ENNReal.tsum_iSup_of_monotone (f := fun n (s : M.State) =>
      M.init.eval s * (closeEval (M.runFrom (truncFalse n p) s)).map Prod.fst true)
    fun s _ _ hmn =>
      mul_le_mul_of_nonneg_left ((truncFalse_runFrom_mono_iSup M p s).1 hmn) zero_le]
  exact tsum_congr fun s =>
    (ENNReal.mul_iSup _ _).symm.trans (congrArg _ (truncFalse_runFrom_mono_iSup M p s).2)

/-- If two closed machines have distinguishing advantage at most `ε` on every query-bounded Boolean
program, then they have distinguishing advantage at most `ε` on every Boolean program `p`. -/
theorem advantage_run_le_of_queryBounded {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool) {ε : ℝ≥0}
    (h : ∀ (n : ℕ) (q : ProbOracleComp E Bool), OracleComp.IsQueryBounded q n →
      Game.advantage (M₁.run q).eval (M₂.run q).eval ≤ ε) :
    Game.advantage (M₁.run p).eval (M₂.run p).eval ≤ ε := by
  have hside (u v : Game) (fu fv : ℕ → Game)
      (hu : (⨆ n, fu n true) = u true) (hv : (⨆ n, fv n true) = v true)
      (huv : ∀ n, (fu n).succProbability - (fv n).succProbability ≤ ε) :
      u.succProbability - v.succProbability ≤ ε := by
    refine tsub_le_iff_left.mpr (ENNReal.coe_le_coe.mp ?_)
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (u.apply_ne_top true),
      ENNReal.coe_toNNReal (v.apply_ne_top true), ← hu]
    refine iSup_le fun n => ?_
    have hne : fu n true ≤ fv n true + (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal ((fu n).apply_ne_top true),
        ← ENNReal.coe_toNNReal ((fv n).apply_ne_top true), ← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.mpr (tsub_le_iff_left.mp (huv n))
    exact hne.trans (add_le_add_left (hv ▸ le_iSup (fun k => fv k true) n) _)
  have h₁ := truncFalse_eval_run_iSup M₁ p
  have h₂ := truncFalse_eval_run_iSup M₂ p
  have hn (n : ℕ) := h n (truncFalse n p) (isQueryBounded_truncFalse n p)
  rw [Game.advantage, NNReal.nnDist_eq]
  refine max_le (hside _ _ _ _ h₁ h₂ fun n => ?_) (hside _ _ _ _ h₂ h₁ fun n => ?_)
  · exact (le_max_left _ _).trans (by simpa only [Game.advantage, NNReal.nnDist_eq] using hn n)
  · exact (le_max_right _ _).trans (by simpa only [Game.advantage, NNReal.nnDist_eq] using hn n)

/-- If two closed machines produce the same output distribution on every query-bounded Boolean
program, then they produce the same output distribution on every Boolean program `p`. -/
theorem eval_run_eq_of_queryBounded {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool)
    (h : ∀ (n : ℕ) (q : ProbOracleComp E Bool), OracleComp.IsQueryBounded q n →
      (M₁.run q).eval = (M₂.run q).eval) :
    (M₁.run p).eval = (M₂.run p).eval :=
  Game.advantage_eq_zero_iff.mp <| nonpos_iff_eq_zero.mp <|
    advantage_run_le_of_queryBounded M₁ M₂ p fun n q hq => by
      rw [h n q hq, Game.advantage_self]

/-! ### Coin-fixing from external query count to total call count -/

private noncomputable def acceptMass {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (p : ProbOracleComp E Bool) : ℝ≥0∞ :=
  ∑' s, μ s * (closeEval (M.runFrom p s)).map Prod.fst true

private theorem acceptMass_ne_top {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {μ : M.State → ℝ≥0∞} (hμ : ∑' s, μ s ≠ ⊤)
    (p : ProbOracleComp E Bool) : acceptMass M μ p ≠ ⊤ :=
  ne_top_of_le_ne_top hμ <| tsum_le_tsum fun _ =>
    mul_le_of_le_one_right' (PMF.coe_le_one _ true)

private theorem acceptMass_coin {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp E Bool) :
    acceptMass M μ (OracleComp.query (Sum.inl k) >>= cont) =
      ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a : Fin (k + 1), acceptMass M μ (cont a) := by
  have hrow (s : M.State) :
      μ s * (closeEval (M.runFrom (OracleComp.query (Sum.inl k) >>= cont) s)).map Prod.fst true =
        ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a : Fin (k + 1),
          μ s * (closeEval (M.runFrom (cont a) s)).map Prod.fst true := by
    rw [runFrom_bind, runFrom_query_inl, bind_map_left, closeEval_bind, closeEval_sample,
      ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_apply, tsum_fintype]
    simp_rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
  simp only [acceptMass, hrow, ENNReal.tsum_mul_left]
  exact congrArg _ (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable)

private noncomputable def stepMass {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (q : ι) (r : E q)
    (s' : M.State) : ℝ≥0∞ :=
  ∑' s, μ s * closeEval ((M.handle q).run s) (r, s')

private theorem stepMass_tsum_ne_top {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {μ : M.State → ℝ≥0∞} (hμ : ∑' s, μ s ≠ ⊤)
    (q : ι) (r : E q) : ∑' s', stepMass M μ q r s' ≠ ⊤ := by
  refine ne_top_of_le_ne_top hμ ?_
  unfold stepMass
  rw [tsum_comm]
  refine tsum_le_tsum fun s => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  calc ∑' s', closeEval ((M.handle q).run s) (r, s')
      ≤ ∑' r', ∑' s', closeEval ((M.handle q).run s) (r', s') :=
        le_tsum (fun r' => ∑' s', closeEval ((M.handle q).run s) (r', s')) r
    _ = ∑' x, closeEval ((M.handle q).run s) x := tsum_prod'.symm
    _ = 1 := PMF.tsum_coe _

private theorem acceptMass_query {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (q : ι)
    (cont : E q → ProbOracleComp E Bool) :
    acceptMass M μ (OracleComp.query (Sum.inr q) >>= cont) =
      ∑' r, acceptMass M (stepMass M μ q r) (cont r) := by
  have hrow (s : M.State) :
      μ s * (closeEval (M.runFrom (OracleComp.query (Sum.inr q) >>= cont) s)).map Prod.fst true =
        ∑' r, ∑' s', (μ s * closeEval ((M.handle q).run s) (r, s')) *
          (closeEval (M.runFrom (cont r) s')).map Prod.fst true := by
    change μ s * (closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s)).map Prod.fst true = _
    rw [runFrom_bind, runFrom_query, closeEval_bind, PMF.map_bind, PMF.bind_apply,
      ← ENNReal.tsum_mul_left, tsum_prod']
    simp_rw [mul_assoc]
  simp only [acceptMass, hrow, stepMass]
  rw [tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_comm]
  exact tsum_congr fun s' => ENNReal.tsum_mul_right

private theorem exists_coinless_acceptMass_le {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) {p : ProbOracleComp E Bool} {q : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p q) :
    ∀ (μ₁ : M₁.State → ℝ≥0∞) (μ₂ : M₂.State → ℝ≥0∞),
      ∑' s, μ₁ s ≠ ⊤ → ∑' s, μ₂ s ≠ ⊤ →
      ∃ p' : ProbOracleComp E Bool, OracleComp.IsQueryBounded p' q ∧
        acceptMass M₁ μ₁ p + acceptMass M₂ μ₂ p' ≤
          acceptMass M₁ μ₁ p' + acceptMass M₂ μ₂ p := by
  induction hp with
  | pure b m => exact fun _ _ _ _ => ⟨.pure b, .pure b m, le_rfl⟩
  | liftBind op cont m _ ih =>
    intro μ₁ μ₂ hμ₁ hμ₂
    cases op with
    | inl k =>
      obtain ⟨a₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1)))
        (fun a => (acceptMass M₁ μ₁ (cont a)).toReal - (acceptMass M₂ μ₂ (cont a)).toReal)
        Finset.univ_nonempty
      have h10 := acceptMass_ne_top M₁ hμ₁ (cont a₀)
      have h20 := acceptMass_ne_top M₂ hμ₂ (cont a₀)
      have hpt (a : Fin (k + 1)) :
          acceptMass M₁ μ₁ (cont a) + acceptMass M₂ μ₂ (cont a₀) ≤
            acceptMass M₁ μ₁ (cont a₀) + acceptMass M₂ μ₂ (cont a) := by
        have h1a := acceptMass_ne_top M₁ hμ₁ (cont a)
        have h2a := acceptMass_ne_top M₂ hμ₂ (cont a)
        ennreal_to_real
        linarith [hmax a (Finset.mem_univ a)]
      have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hne0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have havg := mul_le_mul_of_nonneg_left hsum (zero_le : (0 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
      rw [mul_add, mul_add, ENNReal.inv_mul_cancel_left hne0 (ENNReal.natCast_ne_top _),
        ENNReal.inv_mul_cancel_left hne0 (ENNReal.natCast_ne_top _),
        ← acceptMass_coin, ← acceptMass_coin] at havg
      obtain ⟨p', hp', hle⟩ := ih a₀ μ₁ μ₂ hμ₁ hμ₂
      refine ⟨p', hp', (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨h10, h20⟩)).mp ?_⟩
      exact (le_of_eq (by ac_rfl)).trans ((add_le_add havg hle).trans_eq (by ac_rfl))
    | inr e =>
      choose cont' hq' hle using fun r => ih r (stepMass M₁ μ₁ e r) (stepMass M₂ μ₂ e r)
        (stepMass_tsum_ne_top M₁ hμ₁ e r) (stepMass_tsum_ne_top M₂ hμ₂ e r)
      refine ⟨OracleComp.query (Sum.inr e) >>= cont',
        OracleComp.IsCostBounded.liftBind (Sum.inr e) cont' m hq', ?_⟩
      rw [acceptMass_query, acceptMass_query, acceptMass_query, acceptMass_query,
        ← tsum_add, ← tsum_add]
      exact tsum_le_tsum hle

/-- If two closed machines have distinguishing advantage at most `ε` on every Boolean program with
at most `q` total steps (`OracleComp.IsQueryBounded`, counting private samples), then they have
distinguishing advantage at most `ε` on every Boolean program `p` making at most `q` external oracle
queries (`ProbOracleComp.IsQueryBounded`, ignoring private samples). Reply types `E e` may be
infinite. -/
theorem advantage_run_le_of_extQueryBounded {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) {p : ProbOracleComp E Bool} {q : ℕ} {ε : ℝ≥0}
    (hp : ProbOracleComp.IsQueryBounded p q)
    (hbd : ∀ p' : ProbOracleComp E Bool, OracleComp.IsQueryBounded p' q →
      Game.advantage (M₁.run p').eval (M₂.run p').eval ≤ ε) :
    Game.advantage (M₁.run p).eval (M₂.run p).eval ≤ ε := by
  have hinit (M : Machine OracleSpec.empty E) (r : ProbOracleComp E Bool) :
      acceptMass M M.init.eval r = (Game.succProbability (M.run r).eval : ℝ≥0∞) := by
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
      eval_run_eq_bind_closeEval, PMF.bind_apply, acceptMass]
  have hside (N₁ N₂ : Machine OracleSpec.empty E)
      (hN : ∀ p', OracleComp.IsQueryBounded p' q →
        Game.succProbability (N₁.run p').eval - Game.succProbability (N₂.run p').eval ≤ ε) :
      Game.succProbability (N₁.run p).eval - Game.succProbability (N₂.run p).eval ≤ ε := by
    obtain ⟨p', hp', hle⟩ := exists_coinless_acceptMass_le N₁ N₂ hp N₁.init.eval N₂.init.eval
      (by simp) (by simp)
    rw [hinit, hinit, hinit, hinit, ← ENNReal.coe_add, ← ENNReal.coe_add,
      ENNReal.coe_le_coe] at hle
    exact tsub_le_iff_right.mpr <| le_of_add_le_add_right <| hle.trans <|
      (add_le_add (tsub_le_iff_right.mp (hN p' hp')) le_rfl).trans_eq (add_right_comm _ _ _)
  rw [Game.advantage, NNReal.nnDist_eq]
  refine max_le (hside M₁ M₂ fun p' hp' => ?_) (hside M₂ M₁ fun p' hp' => ?_)
  · exact (le_max_left _ _).trans
      (by simpa only [Game.advantage, NNReal.nnDist_eq] using hbd p' hp')
  · exact (le_max_right _ _).trans
      (by simpa only [Game.advantage, NNReal.nnDist_eq] using hbd p' hp')

end Cslib.Crypto.Protocols.UC.Machine

end
