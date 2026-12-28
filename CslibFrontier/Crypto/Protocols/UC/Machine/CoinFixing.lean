/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Coin-fixing advantage reductions for closed UC machines

Library infrastructure (no cited result): reduces distinguishing-advantage bounds for two closed
interactive machines `M₁, M₂ : Machine OracleSpec.empty E` (and hence UC execution advantage
`Cslib.Crypto.Protocols.UC.advantage`) against a randomized program making at most `q` external
queries (`Cslib.ProbOracleComp.IsQueryBounded`, private coins uncharged) to a deterministic-coin
program making at most `q` total calls (`Cslib.OracleComp.IsQueryBounded`), without loss of
distinguishing advantage.

At each private coin choice `Fin (k + 1)` and each external query `q`, the internal state-weighted
acceptance sum expands linearly while preserving the finite total-weight invariant `∑' s, w s ≠ ⊤`.
An averaging step over the finite coin distribution picks a coin choice that preserves the relative
acceptance gap, constructing a coin tree `ω : ProbOracleComp.Coins prog` whose deterministic-coin
program (`ProbOracleComp.fixCoins`) achieves at least the original `Game.advantage`.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.exists_isQueryBounded_advantage_le`: converts an external-only
  `ProbOracleComp.IsQueryBounded` distinguisher for two closed machines into an all-call
  `OracleComp.IsQueryBounded` distinguisher without lowering `Game.advantage`.
* `Cslib.Crypto.Protocols.UC.exists_isQueryBounded_env_advantage_le`: UC execution specialization
  turning a `ProbOracleComp.IsQueryBounded` environment into an `OracleComp.IsQueryBounded`
  program without lowering `Cslib.Crypto.Protocols.UC.advantage`.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped ENNReal NNReal

namespace Machine

/-- Acceptance probability of `prog` against the stateful oracle `o`, summed over initial states
with weights `w`. -/
private def weightedAccept {Q S : Type} {E : Q → Type} (o : (q : Q) → S → PMF (E q × S))
    (prog : ProbOracleComp E Bool) (w : S → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s, w s * ProbOracleComp.acceptProbWith o prog s

private theorem weightedAccept_ne_top {Q S : Type} {E : Q → Type}
    (o : (q : Q) → S → PMF (E q × S)) (prog : ProbOracleComp E Bool) {w : S → ℝ≥0∞}
    (hw : ∑' s, w s ≠ ⊤) : weightedAccept o prog w ≠ ⊤ :=
  ne_top_of_le_ne_top hw (tsum_le_tsum fun _ => mul_le_of_le_one_right' (PMF.coe_le_one _ _))

private theorem weightedAccept_coin {Q S : Type} {E : Q → Type}
    (o : (q : Q) → S → PMF (E q × S)) (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp E Bool)
    (w : S → ℝ≥0∞) :
    weightedAccept o (.liftBind (.inl k) cont) w =
      ∑' c, ProbComp.unifOracle k c * weightedAccept o (cont c) w := by
  have h (s : S) : ProbOracleComp.acceptProbWith o (.liftBind (.inl k) cont) s =
      ∑' c, ProbComp.unifOracle k c * ProbOracleComp.acceptProbWith o (cont c) s := by
    change ((ProbOracleComp.runWith o (ProbOracleComp.sample (.unifFin k) >>= cont) s).map
      Prod.fst) true = _
    rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.bind_apply, ProbComp.eval_unifFin]
    rfl
  simp only [weightedAccept, h, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  simp only [mul_left_comm]

private theorem weightedAccept_query {Q S : Type} {E : Q → Type}
    (o : (q : Q) → S → PMF (E q × S)) (q : Q) (cont : E q → ProbOracleComp E Bool)
    (w : S → ℝ≥0∞) :
    weightedAccept o (.liftBind (.inr q) cont) w =
      ∑' r, weightedAccept o (cont r) fun s' => ∑' s, w s * o q s (r, s') := by
  have h (s : S) : ProbOracleComp.acceptProbWith o (.liftBind (.inr q) cont) s =
      ∑' r, ∑' s', o q s (r, s') * ProbOracleComp.acceptProbWith o (cont r) s' := by
    change ((ProbOracleComp.runWith o (ProbOracleComp.query q >>= cont) s).map Prod.fst) true = _
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_apply,
      tsum_prod']
    rfl
  simp only [weightedAccept, h, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_comm]
  simp only [mul_assoc]

private theorem tsum_reply_ne_top {Q S : Type} {E : Q → Type}
    (o : (q : Q) → S → PMF (E q × S)) (q : Q) (r : E q) {w : S → ℝ≥0∞} (hw : ∑' s, w s ≠ ⊤) :
    ∑' s', ∑' s, w s * o q s (r, s') ≠ ⊤ := by
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  refine ne_top_of_le_ne_top hw (tsum_le_tsum fun s => mul_le_of_le_one_right' ?_)
  exact (tsum_comp_le_tsum_of_injective (Prod.mk_right_injective r) (o q s)).trans
    (PMF.tsum_coe _).le

private theorem exists_average_add_le {ι : Type*} [Finite ι] [Nonempty ι] (u : PMF ι)
    {a b x y : ι → ℝ≥0∞} (ha : ∀ c, a c ≠ ⊤) (hb : ∀ c, b c ≠ ⊤) (hx : ∀ c, x c ≠ ⊤)
    (hy : ∀ c, y c ≠ ⊤) (h : ∀ c, a c + y c ≤ x c + b c) :
    ∃ c, ∑' d, u d * a d + y c ≤ x c + ∑' d, u d * b d := by
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => (x c).toReal - (y c).toReal
  have hstep (d) : a d + y c ≤ x c + b d := by
    have hd := h d
    ennreal_to_real at hd ⊢
    linarith [hc d]
  have havg (f : ι → ℝ≥0∞) (e : ℝ≥0∞) : ∑' d, u d * (f d + e) = ∑' d, u d * f d + e := by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine ⟨c, ?_⟩
  rw [← havg, add_comm (x c), ← havg]
  exact tsum_le_tsum fun d => mul_le_mul_right (add_comm (b d) (x c) ▸ hstep d) (u d)

private abbrev fixedCoins {Q : Type} {E : Q → Type} (prog : ProbOracleComp E Bool)
    (ω : ProbOracleComp.Coins prog) : ProbOracleComp E Bool :=
  OracleComp.interpret (fun q => ProbOracleComp.query (spec := E) q)
    (ProbOracleComp.fixCoins prog ω)

private theorem exists_fixedCoins_accept_le {Q S₁ S₂ : Type} {E : Q → Type}
    (o₁ : (q : Q) → S₁ → PMF (E q × S₁)) (o₂ : (q : Q) → S₂ → PMF (E q × S₂))
    (prog : ProbOracleComp E Bool) {w₁ : S₁ → ℝ≥0∞} {w₂ : S₂ → ℝ≥0∞}
    (h₁ : ∑' s, w₁ s ≠ ⊤) (h₂ : ∑' s, w₂ s ≠ ⊤) :
    ∃ ω, weightedAccept o₁ prog w₁ + weightedAccept o₂ (fixedCoins prog ω) w₂ ≤
      weightedAccept o₁ (fixedCoins prog ω) w₁ + weightedAccept o₂ prog w₂ := by
  induction prog generalizing w₁ w₂ with
  | pure b => exact ⟨PUnit.unit, le_rfl⟩
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      choose ω hω using fun c : Fin (k + 1) => ih c h₁ h₂
      obtain ⟨c, hc⟩ := exists_average_add_le (ProbComp.unifOracle k)
        (fun _ => weightedAccept_ne_top _ _ h₁) (fun _ => weightedAccept_ne_top _ _ h₂)
        (fun _ => weightedAccept_ne_top _ _ h₁) (fun _ => weightedAccept_ne_top _ _ h₂) hω
      refine ⟨⟨c, ω c⟩, ?_⟩
      rw [weightedAccept_coin, weightedAccept_coin]
      exact hc
    | inr q =>
      choose ω hω using fun r => ih r (tsum_reply_ne_top o₁ q r h₁) (tsum_reply_ne_top o₂ q r h₂)
      refine ⟨ω, ?_⟩
      change _ + weightedAccept o₂ (.liftBind (.inr q) fun r => fixedCoins (cont r) (ω r)) w₂ ≤
        weightedAccept o₁ (.liftBind (.inr q) fun r => fixedCoins (cont r) (ω r)) w₁ + _
      simp only [weightedAccept_query, ← tsum_add]
      exact tsum_le_tsum hω

private theorem eval_run_true_eq_weightedAccept {Q : Type} {E : Q → Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E Bool) :
    (M.run prog).eval true = weightedAccept
      (fun q t => closeEval ((M.handle q).run t)) prog M.init.eval := by
  rw [eval_run_eq_bind_closeEval, PMF.bind_apply]
  refine tsum_congr fun s => ?_
  rw [closeEval_runFrom]
  rfl

/-- Any Boolean program `prog` making at most `q` external calls (`ProbOracleComp.IsQueryBounded`,
private coins uncharged) is matched on two closed machines `M₁`, `M₂` by a deterministic-coin
program `prog'` making at most `q` calls in total (`OracleComp.IsQueryBounded`) without decreasing
`Game.advantage`. -/
theorem exists_isQueryBounded_advantage_le {Q : Type} {E : Q → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) {prog : ProbOracleComp E Bool} {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded prog q) :
    ∃ prog' : ProbOracleComp E Bool, OracleComp.IsQueryBounded prog' q ∧
      Game.advantage (M₁.run prog).eval (M₂.run prog).eval ≤
        Game.advantage (M₁.run prog').eval (M₂.run prog').eval := by
  wlog h : (M₂.run prog).eval true ≤ (M₁.run prog).eval true generalizing M₁ M₂
  · obtain ⟨prog', hprog', hle⟩ := this M₂ M₁ (le_of_not_ge h)
    exact ⟨prog', hprog', by rwa [Game.advantage_comm, Game.advantage_comm (M₁.run prog').eval]⟩
  obtain ⟨ω, hω⟩ := exists_fixedCoins_accept_le
    (fun q t => closeEval ((M₁.handle q).run t))
    (fun q t => closeEval ((M₂.handle q).run t)) prog
    (PMF.tsum_coe_ne_top M₁.init.eval) (PMF.tsum_coe_ne_top M₂.init.eval)
  simp only [← eval_run_true_eq_weightedAccept] at hω
  refine ⟨fixedCoins prog ω, (ProbOracleComp.isQueryBounded_fixCoins hq ω).interpret
    fun _ => OracleComp.IsCostBounded.query _, ?_⟩
  have hfin (g : Game) : g true ≠ ⊤ := PMF.apply_ne_top _ _
  ennreal_to_real at h hω
  simp only [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact le_trans (by linarith) (le_abs_self _)

end Machine

/-- Any UC environment `Z` making at most `q` external calls at `(κ, z)`
(`ProbOracleComp.IsQueryBounded`, private coins uncharged) is matched by a deterministic-coin
program `prog` making at most `q` total calls (`OracleComp.IsQueryBounded`) without lowering
distinguishing `advantage`. -/
theorem exists_isQueryBounded_env_advantage_le {n : ℕ} {I O NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
    (π : Protocol n I O NQ₁ NR₁) (φ : Protocol n I O NQ₂ NR₂)
    (A : ExecAdversary n I O NQ₁ NR₁ Q R) (S : ExecAdversary n I O NQ₂ NR₂ Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) {κ q : ℕ} {z : List Bool}
    (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    ∃ prog : ProbOracleComp (execSpec n I O Q R) Bool, OracleComp.IsQueryBounded prog q ∧
      advantage π φ A S C Z κ z ≤ advantage π φ A S C (fun _ _ => prog) κ z :=
  Machine.exists_isQueryBounded_advantage_le (execMachine π A κ C) (execMachine φ S κ C) hq

end Cslib.Crypto.Protocols.UC

end
