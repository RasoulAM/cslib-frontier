/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.ZkBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Fiat-Shamir NIZK: Adaptive Zero Knowledge in the `BF-ROM` and `AI-ROM`

For any Sigma protocol with special honest-verifier zero knowledge (`SpecialHVZK`), a `ProbComp`
commitment sampler (`CommitRealizedBy`), and `delta`-unpredictable commitments
(`UnpredictableCommitments`), the adaptive `q`-prove-query salted Fiat-Shamir NIZK real game is
statistically close to the witness-free programmable-ROM simulation game `nizkZkSimGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.bfrom_nizkZk_le`: `(P, T)`-`BF-ROM` zero-knowledge bound
  `P / |Salt| + (q * ((q + 1) * T) + q.choose 2) * delta`.
* `Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_exp_le`,
  `Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_le`,
  `Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_le_sqrt`: concrete `(S, T)`-`AI-ROM` exponential,
  linear (`hP : 1 <= P`, `0 < slack`), and balanced square-root bounds.
* `Cslib.Crypto.AIROM.SaltedNIZK.rom_nizkZk_le`: junk-free `S = 0` pure-ROM bound
  `(q * ((q + 1) * T) + q.choose 2) * delta`.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Crypto.Protocols Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section MainZK

variable {Wit Stmt Com Chal Resp Salt State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Stmt] [DecidableEq Stmt]
  [Fintype Com] [DecidableEq Com]
  [Fintype Chal] [Nonempty Chal]

omit [Nonempty Salt] in
private theorem bfrom_nizkZk_clean_salt_le {P q T : ℕ} {δ : ℝ≥0}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit)
    {R : Wit → Stmt → Prop} (valid : Wit → Stmt → Bool) (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    (sim : Stmt → Chal → ProbComp (Com × Resp))
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (hUnpred : sp.UnpredictableCommitments R δ)
    (O : BitFixingOracle (Salt × (Stmt × Com)) Chal P)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State)
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt)
    (hfree : ∀ y : Stmt × Com, (a, y) ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (nizkZkRealLoop sp sampleCommit valid a B q none))
      (evalAgainstOracle O.toPMF (nizkZkSimLoop valid sim a B q none [])) : ℝ) ≤
      ((q * ((q + 1) * T) + q.choose 2 : ℕ) : ℝ) * (δ : ℝ) := by
  have hminEnt : ∀ p : Wit × Stmt, valid p.1 p.2 = true → ∀ y : Stmt × Com,
      ((sp.commit p.1 p.2).map (fun ts => (p.2, ts.1))) y ≤ (δ : ℝ≥0∞) := by
    rintro ⟨w, x⟩ hv y
    exact RandomOracle.map_comp_apply_le_of_injective
      (fun _ _ h => (Prod.mk.inj h).2) (hUnpred w x (hvalid w x hv)) y
  have hclose : CloseTo
      (evalAgainstOracle O.toPMF (nizkZkRealLoop sp sampleCommit valid a B q none))
      (evalAgainstOracle O.toPMF (nizkZkSimLoop valid sim a B q none []))
      ((((q * ((q + 1) * T) + q.choose 2 : ℕ) * δ : ℝ≥0) : ℝ≥0∞)) := by
    rw [evalAgainstOracle_realLoop_eq sp hcommit valid O B a hfree,
      evalAgainstOracle_simLoop_eq hvalid hHVZK hsim O B a hfree]
    refine CloseTo.bind_right O.toPMF fun H₀ _ => ?_
    have hraw := RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two
      (PMF.uniformOfFintype Chal) (fun p : Wit × Stmt => valid p.1 p.2)
      (fun _ _ _ => PMF.pure (none, ())) (fun p => sp.commit p.1 p.2)
      (fun p ts => (p.2, ts.1))
      (fun p ts c _ => (some (ts.1, sp.respond p.1 p.2 ts.2 c), ()))
      hminEnt (isCostBounded_inl_nizkZkInteract a H₀ hB q none)
      (isCostBounded_inr_nizkZkInteract a H₀ hB q none) [] ()
    refine (hraw.map Prod.fst).mono (le_of_eq ?_)
    simp only [List.length_nil, mul_zero, zero_add, ENNReal.coe_mul, ENNReal.coe_natCast]
  exact NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose)

private theorem evalAgainstOracle_sample_bind {α D R : Type} [Fintype α] [Nonempty α]
    (μ : PMF (D → R)) (f : α → ProbOracleComp (fun _ : D => R) Bool) :
    evalAgainstOracle μ (ProbOracleComp.sample ($ᵗ α) >>= f) =
      (PMF.uniformOfFintype α).bind fun a => evalAgainstOracle μ (f a) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PMF.bind_comm _ _ _

private theorem tsum_uniform_ite_le {Salt : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] (badSalt : Finset Salt) (ε₀ : ℝ≥0) :
    (∑' a : Salt, (PMF.uniformOfFintype Salt) a *
        if a ∈ badSalt then (1 : ℝ≥0∞) else (ε₀ : ℝ≥0∞)) ≤
      (((badSalt.card : ℝ≥0) / Fintype.card Salt + ε₀ : ℝ≥0) : ℝ≥0∞) := by
  rw [tsum_fintype, ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  calc ∑ a : Salt, (PMF.uniformOfFintype Salt) a *
        (if a ∈ badSalt then (1 : ℝ≥0∞) else (ε₀ : ℝ≥0∞))
      ≤ ∑ a : Salt, ((PMF.uniformOfFintype Salt) a * (if a ∈ badSalt then (1 : ℝ≥0∞) else 0) +
          (PMF.uniformOfFintype Salt) a * (ε₀ : ℝ≥0∞)) :=
        Finset.sum_le_sum fun a _ => by by_cases ha : a ∈ badSalt <;> simp [ha]
    _ = (((badSalt.card : ℝ≥0∞) / Fintype.card Salt) + (ε₀ : ℝ≥0∞)) := by
        have hsum1 : (∑ _i : Salt, (PMF.uniformOfFintype Salt) _i) = 1 := by
          simp only [PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
        simp [PMF.uniformOfFintype_apply, mul_ite, Finset.sum_ite_mem, div_eq_mul_inv]

/-- **`BF-ROM` Adaptive Zero Knowledge of Salted Fiat-Shamir.** Against any `P`-bit-fixing
oracle, every `q`-prove-query, `T`-RO-query-per-round distinguisher has advantage at most
`P / |Salt| + (q * ((q + 1) * T) + q.choose 2) * delta`. Valid for all `P, q, T : Nat`. -/
public theorem bfrom_nizkZk_le {P q T : ℕ} {δ : ℝ≥0}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit)
    {R : Wit → Stmt → Prop} (valid : Wit → Stmt → Bool) (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    (sim : Stmt → Chal → ProbComp (Com × Resp))
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (hUnpred : sp.UnpredictableCommitments R δ)
    (O : BitFixingOracle (Salt × (Stmt × Com)) Chal P)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (nizkZkRealExp sp sampleCommit valid q) B)
      (bfromGame O (nizkZkSimExp valid sim q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((q * ((q + 1) * T) + q.choose 2 : ℕ) : ℝ) * (δ : ℝ) := by
  let badSalt : Finset Salt := O.fixed.image Prod.fst
  let ε₀ : ℝ≥0 := (q * ((q + 1) * T) + q.choose 2 : ℕ) * δ
  have hreal : bfromGame O (nizkZkRealExp sp sampleCommit valid q) B =
      (PMF.uniformOfFintype Salt).bind fun a =>
        evalAgainstOracle O.toPMF (nizkZkRealLoop sp sampleCommit valid a B q none) := by
    simpa only [bfromGame, nizkZkRealExp] using evalAgainstOracle_sample_bind O.toPMF _
  have hsimExp : bfromGame O (nizkZkSimExp valid sim q) B =
      (PMF.uniformOfFintype Salt).bind fun a =>
        evalAgainstOracle O.toPMF (nizkZkSimLoop valid sim a B q none []) := by
    simpa only [bfromGame, nizkZkSimExp] using evalAgainstOracle_sample_bind O.toPMF _
  have hclose : CloseTo (bfromGame O (nizkZkRealExp sp sampleCommit valid q) B)
      (bfromGame O (nizkZkSimExp valid sim q) B)
      (((badSalt.card : ℝ≥0) / Fintype.card Salt + ε₀ : ℝ≥0) : ℝ≥0∞) := by
    rw [hreal, hsimExp]
    refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype Salt)
      (err := fun a => if a ∈ badSalt then (1 : ℝ≥0∞) else (ε₀ : ℝ≥0∞)) fun a _ => ?_).mono
      (tsum_uniform_ite_le badSalt ε₀)
    by_cases ha : a ∈ badSalt
    · simp only [ha, ↓reduceIte]
      exact Game.closeTo_iff_advantage_le.mpr (Game.advantage_le_one _ _)
    · have hadv := bfrom_nizkZk_clean_salt_le (q := q) sp hcommit valid hvalid hHVZK sim hsim
        hUnpred O B hB a fun y hy => ha (Finset.mem_image.mpr ⟨(a, y), hy, rfl⟩)
      simp only [ha, ↓reduceIte]
      exact Game.closeTo_iff_advantage_le.mpr (NNReal.coe_le_coe.mp (by simpa [ε₀] using hadv))
  have hadv := NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose)
  have hdiv : ((badSalt.card : ℝ≥0) / Fintype.card Salt : ℝ) ≤ (P : ℝ) / Fintype.card Salt := by
    push_cast
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_image_le.trans O.card_le) (Nat.cast_nonneg _)
  exact hadv.trans (add_le_add hdiv le_rfl)

/-- **`AI-ROM` Adaptive Zero Knowledge (exponential CDGS form).** For every `(S, T)`-`AI-ROM`
distinguisher, presampling budget `1 <= P`, and `0 < slack`, the distinguishing advantage between
`nizkZkRealGame` and `nizkZkSimGame` is at most
`P / |Salt| + (q * ((q + 1) * T) + q.choose 2) * delta + 2 * (1 - exp (-log 2 * (S + slack) *
  ((q + 1) * T + q) / P)) + 2 ^ (-slack)`. -/
public theorem airom_nizkZk_exp_le {S q T P : ℕ} {δ : ℝ≥0}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit)
    {R : Wit → Stmt → Prop} (valid : Wit → Stmt → Bool) (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    (sim : Stmt → Chal → ProbComp (Com × Resp))
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (hUnpred : sp.UnpredictableCommitments R δ)
    (A : NizkZkAdversary Salt Wit Stmt Com Chal Resp State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (nizkZkRealGame sp sampleCommit valid q A)
      (nizkZkSimGame valid sim q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((q * ((q + 1) * T) + q.choose 2 : ℕ) : ℝ) * (δ : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (nizkZkRealExp sp sampleCommit valid q)
    (nizkZkSimExp valid sim q)
    (fun _ hB => isQueryBounded_nizkZkRealExp sp sampleCommit valid q hB)
    (fun _ hB => (isQueryBounded_nizkZkSimExp valid sim q hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ =>
      bfrom_nizkZk_le sp hcommit valid hvalid hHVZK sim hsim hUnpred O (A.online σ)
        (hA.online_bounded σ)

/-- **`AI-ROM` Adaptive Zero Knowledge (linear CDGS form).** For every `(S, T)`-`AI-ROM`
distinguisher, presampling budget `1 <= P`, and `0 < slack`, the distinguishing advantage is at most
`P / |Salt| + (q * ((q + 1) * T) + q.choose 2) * delta + 2 * log 2 * (S + slack) *
  ((q + 1) * T + q) / P + 2 ^ (-slack)`. -/
public theorem airom_nizkZk_le {S q T P : ℕ} {δ : ℝ≥0}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit)
    {R : Wit → Stmt → Prop} (valid : Wit → Stmt → Bool) (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    (sim : Stmt → Chal → ProbComp (Com × Resp))
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (hUnpred : sp.UnpredictableCommitments R δ)
    (A : NizkZkAdversary Salt Wit Stmt Com Chal Resp State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (nizkZkRealGame sp sampleCommit valid q A)
      (nizkZkSimGame valid sim q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((q * ((q + 1) * T) + q.choose 2 : ℕ) : ℝ) * (δ : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (nizkZkRealExp sp sampleCommit valid q)
    (nizkZkSimExp valid sim q)
    (fun _ hB => isQueryBounded_nizkZkRealExp sp sampleCommit valid q hB)
    (fun _ hB => (isQueryBounded_nizkZkSimExp valid sim q hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ =>
      bfrom_nizkZk_le sp hcommit valid hvalid hHVZK sim hsim hUnpred O (A.online σ)
        (hA.online_bounded σ)

/-- **`AI-ROM` Adaptive Zero Knowledge (balanced square-root form).** Optimizes `P` in
`airom_nizkZk_exp_le` via `airom_sqrt_of_exp_le` for any `0 < slack`. -/
public theorem airom_nizkZk_le_sqrt {S q T : ℕ} {δ : ℝ≥0}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit)
    {R : Wit → Stmt → Prop} (valid : Wit → Stmt → Bool) (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    (sim : Stmt → Chal → ProbComp (Com × Resp))
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (hUnpred : sp.UnpredictableCommitments R δ)
    (A : NizkZkAdversary Salt Wit Stmt Com Chal Resp State S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (nizkZkRealGame sp sampleCommit valid q A)
      (nizkZkSimGame valid sim q A) : ℝ) ≤
      (1 + 2 * Real.log 2) *
          Real.sqrt (((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) /
            (Fintype.card Salt : ℝ)) +
        1 / (Fintype.card Salt : ℝ) +
        ((q * ((q + 1) * T) + q.choose 2 : ℕ) : ℝ) * (δ : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  refine airom_sqrt_of_exp_le hSalt (by positivity) fun P hP => ?_
  have h := airom_nizkZk_exp_le (q := q) sp hcommit valid hvalid hHVZK sim hsim hUnpred A hA hP
    hslack
  have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) =
      Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ)) / (P : ℝ) := by ring
  rw [harg] at h
  linarith

/-- **Pure-ROM Adaptive Zero Knowledge (`S = 0`).** With no auxiliary input, the zero-knowledge
advantage is at most `(q * ((q + 1) * T) + q.choose 2) * delta` with zero salt or presampling
loss. -/
public theorem rom_nizkZk_le {q T : ℕ} {δ : ℝ≥0}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit)
    {R : Wit → Stmt → Prop} (valid : Wit → Stmt → Bool) (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    (sim : Stmt → Chal → ProbComp (Com × Resp))
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (hUnpred : sp.UnpredictableCommitments R δ)
    (A : NizkZkAdversary Salt Wit Stmt Com Chal Resp State 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (nizkZkRealGame sp sampleCommit valid q A)
      (nizkZkSimGame valid sim q A) : ℝ) ≤
      ((q * ((q + 1) * T) + q.choose 2 : ℕ) : ℝ) * (δ : ℝ) := by
  let O : BitFixingOracle (Salt × (Stmt × Com)) Chal 0 :=
    ⟨∅, le_rfl, fun _ => Classical.arbitrary _⟩
  have h := bfrom_nizkZk_le (q := q) sp hcommit valid hvalid hHVZK sim hsim hUnpred O
    (A.online fun _ => false) (hA.online_bounded _)
  rw [nizkZkRealGame, nizkZkSimGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A O.vals fun _ => false,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A O.vals fun _ => false]
  simpa using h

end MainZK

end Cslib.Crypto.AIROM.SaltedNIZK
