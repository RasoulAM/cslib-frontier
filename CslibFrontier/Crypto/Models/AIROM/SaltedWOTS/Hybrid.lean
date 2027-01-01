/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.BelowCut
import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.ChainPlant
import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.EventB
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Assembly for the `(P, T)`-`BF-ROM` Salted WOTS Bound

Assembles the chain-planting coupling (`ChainPlant`), round-1/round-2 and below-cut bounds
(`BelowCut`), and Event-B target-watcher bound (`EventB`) into private intermediate lemmas
and the unified `bfrom_saltedWotsAux_le` bound.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Winning predicate for the EUF-1-CMA experiment given oracle `H`, salt `a`, public key `pk`,
optional signed message `om0`, and adversary response `resp`. -/
private def wotsWin {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (H : WotsDom Salt X L w → X)
    (a : Salt) (pk : Fin L → X) (om₀ : Option Msg) (resp : WotsQuery Msg X State L) : Bool :=
  match resp with
  | .sign _ _ => false
  | .forge m sig =>
    match om₀ with
    | none => if requireSign then false else wotsVerify enc H a pk m sig
    | some m₀ => decide (m ≠ m₀) && wotsVerify enc H a pk m sig

/-- Round-2 continuation running round 2 against `O₂ m₀` and verifying against `Oᵥ`. -/
private abbrev wotsRunCont {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (O₂ : Msg → WotsDom Salt X L w → X) (Oᵥ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (k : Fin L × Fin w → X) (pk : Fin L → X)
    (resp : WotsQuery Msg X State L) : ProbComp Bool :=
  match resp with
  | .forge _ _ => pure (wotsWin requireSign enc Oᵥ a pk none resp)
  | .sign m₀ st' =>
    ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
      (fun q => pure (O₂ m₀ q)) >>=
      fun resp₂ => pure (wotsWin requireSign enc Oᵥ a pk (some m₀) resp₂)

/-- Two-round experiment evaluation against oracle `H`, salt `a`, and chain table `y`. -/
private noncomputable def wotsRunReal {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq X] [DecidableEq Msg] [Nonempty X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (a : Salt) (H : WotsDom Salt X L w → X) (y : Fin L × Fin w → X) : ℝ :=
  Pr[ProbOracleComp.run (B ⟨a, tablePk y, none⟩) (fun q => pure (H q)) >>=
    wotsRunCont requireSign enc (fun _ => H) H a B y (tablePk y)]

/-- Round-2 continuation for the hybrid salted WOTS game under oracle `plantAll` (`useAll = true`)
or `plantCut` (`useAll = false`). -/
private abbrev wotsRunR2 {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (useAll : Bool) (k : Fin L × Fin w → X) (pk : Fin L → X)
    (resp : WotsQuery Msg X State L) : ProbComp Bool :=
  wotsRunCont requireSign enc
    (fun m₀ => if useAll then plantAll H₀ a k else plantCut H₀ a k (fun i => (enc m₀ i).val))
    (plantAll H₀ a k) a B k pk resp

/-- Round-2 continuation tracking `hitBelowCut` in the hybrid salted WOTS game. -/
private abbrev wotsHitR2 {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (k : Fin L × Fin w → X) (pk : Fin L → X)
    (resp : WotsQuery Msg X State L) : ProbComp Bool :=
  match resp with
  | .forge m sig =>
    pure (if requireSign then false else hitBelowCut enc H₀ a k (fun _ => w - 1) m sig)
  | .sign m₀ st' =>
    ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
      (fun q => pure (plantCut H₀ a k (fun i => (enc m₀ i).val) q)) >>=
      fun resp₂ => pure (match resp₂ with
        | .sign _ _ => false
        | .forge m sig => hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig)

/-- Round-2 continuation tracking `wotsWin && !hitBelowCut` in the hybrid salted WOTS game. -/
private noncomputable def wotsNoHitR2 {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (k : Fin L × Fin w → X) (pk : Fin L → X)
    (resp : WotsQuery Msg X State L) : ProbComp Bool :=
  match resp with
  | .forge m sig =>
    pure (wotsWin (State := State) requireSign enc (plantAll H₀ a k) a pk none (.forge m sig) &&
      !(if requireSign then false else hitBelowCut enc H₀ a k (fun _ => w - 1) m sig))
  | .sign m₀ st' =>
    ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
      (fun q => pure (plantCut H₀ a k (fun i => (enc m₀ i).val) q)) >>= fun resp₂ =>
      pure (wotsWin requireSign enc (plantAll H₀ a k) a pk (some m₀) resp₂ && match resp₂ with
        | .sign _ _ => false
        | .forge m sig => !hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig)

/-- Pointwise dominance relating `wotsRunR2 false` minus `wotsHitR2` to `hybridWatchProg`. -/
private theorem bfrom_saltedWots_win_sub_hitA_le {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (pk : Fin L → X)
    (hpk : ∀ i : Fin L, ∀ hw : 0 < w, pk i = k (i, ⟨w - 1, by omega⟩))
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    Pr[ProbOracleComp.run (B ⟨a, pk, none⟩) (fun q => pure (H₀ q)) >>=
        wotsRunR2 requireSign enc H₀ a B false k pk] -
      Pr[ProbOracleComp.run (B ⟨a, pk, none⟩) (fun q => pure (H₀ q)) >>=
        wotsHitR2 requireSign enc H₀ a B k pk] ≤
      Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k pk B) fun q => pure (H₀ q)] := by
  refine le_trans ?_ (hybrid_win_sub_hitA_le_watch requireSign enc hinc hdom H₀ a k pk hpk B)
  let p := ProbComp.eval (ProbOracleComp.run (B ⟨a, pk, none⟩) (fun q => pure (H₀ q)))
  have hle : (p.bind fun r => ProbComp.eval (wotsRunR2 requireSign enc H₀ a B false k pk r)) true ≤
      (p.bind fun r => ProbComp.eval (wotsHitR2 requireSign enc H₀ a B k pk r)) true +
        (p.bind fun r => ProbComp.eval (wotsNoHitR2 requireSign enc H₀ a B k pk r)) true := by
    simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
    refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ (zero_le (a := p r))
    cases r with
    | forge m sig =>
      cases requireSign <;> simp [wotsRunR2, wotsRunCont, wotsHitR2, wotsNoHitR2, wotsWin,
        ProbComp.eval_pure, PMF.pure_apply]
      cases wotsVerify enc (plantAll H₀ a k) a pk m sig <;>
        cases hitBelowCut enc H₀ a k (fun _ => w - 1) m sig <;> simp
    | sign m₀ st' =>
      simpa only [Game.succProbability, ENNReal.coe_add,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ← ProbComp.eval_pure, ← ProbComp.eval_bind,
        wotsRunR2, wotsRunCont, wotsHitR2, wotsNoHitR2, Bool.false_eq_true, ↓reduceIte] using
          ENNReal.coe_le_coe.mpr (Game.succProbability_bind_pure_le_add
            (ProbComp.eval (ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
              (fun q => pure (plantCut H₀ a k (fun i => (enc m₀ i).val) q))))
            fun r _ hr => match r with
              | .sign _ _ => by simp [wotsWin] at hr
              | .forge m sig => by
                cases hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig <;> simp [hr])
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
    PMF.apply_ne_top _ _⟩) hle
  simp only [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ProbComp.eval_bind, p] at hr
  exact le_of_le_of_eq (by linarith)
    (congrArg (fun g => Pr[_ >>= g]) (funext fun r => by cases r <;> rfl))

/-- Exact expansion of the `BF-ROM` EUF-1-CMA experiment into an expectation over salt `a`,
oracle `H`, and secret key `sk`. -/
private theorem bfrom_wots1CmaExpAux_eq_avg {Salt X Msg State : Type} {L w P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    (Game.succProbability (bfromGame O (wots1CmaExpAux requireSign enc) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        ∑ sk, (uniformOracle (Fin L) X sk).toReal *
          wotsRunReal requireSign enc B a H
            (fun (i, r) => wotsChain H a i 0 r.val (sk i)) := by
  have hwL : ¬ (w = 0 ∧ 0 < L) := fun ⟨hw, hL⟩ =>
    match (ProbComp.eval (ProbOracleComp.run
      (B ⟨Classical.arbitrary Salt, fun _ => Classical.arbitrary X, none⟩)
      fun _ => pure (Classical.arbitrary X))).support_nonempty with
    | ⟨.sign m _, _⟩ | ⟨.forge m _, _⟩ => absurd (enc m ⟨0, hL⟩).isLt (by simp [hw])
  have hpk_real (H : WotsDom Salt X L w → X) (a : Salt) (sk : Fin L → X) :
      wotsPk H a sk = tablePk (fun ((i, r) : Fin L × Fin w) => wotsChain H a i 0 r.val (sk i)) :=
    funext fun i => if h0 : 0 < w then by simp [tablePk, wotsPk, h0]
      else absurd ⟨by omega, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ hwL
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hswap (H : WotsDom Salt X L w → X) :
      Pr[ProbOracleComp.run (wots1CmaExpAux requireSign enc B) fun q => pure (H q)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ sk, (uniformOracle (Fin L) X sk).toReal *
          wotsRunReal requireSign enc B a H (fun (i, r) => wotsChain H a i 0 r.val (sk i)) := by
    simp only [wots1CmaExpAux, run_bind, run_sample, run_wotsPkM, pure_bind, hpk_real,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun sk _ =>
      congrArg _ (congrArg _ (congrArg (fun g => Pr[_ >>= g]) (funext fun resp => ?_)))
    cases resp
    · simp only [run_wotsSignM, pure_bind, run_bind, wotsRunCont]
      exact congrArg (_ >>= ·) (funext fun resp₂ => by cases resp₂ <;> simp [wotsWin])
    · cases requireSign <;> simp [wotsRunCont, wotsWin]
  simp_rw [hswap, mul_left_comm _ ((Fintype.card Salt : ℝ)⁻¹), ← Finset.mul_sum]
  exact congrArg _ (by simp_rw [Finset.mul_sum]; exact Finset.sum_comm)

/-- For fixed base oracle `H0` and salt `a`, combines round-1/round-2 hops, Event A, and Event B
dominance over a uniform chain table `k`. -/
private theorem hybrid_planted_win_le {Salt X Msg State : Type} {L w T : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
      wotsRunReal requireSign enc B a (plantAll H₀ a k) k ≤
      2 * (T : ℝ) / (Fintype.card X : ℝ) + ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
      ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
        Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
          fun q => pure (H₀ q)] := by
  refine (le_trans (le_of_eq ?_) (add_le_add (add_le_add (add_le_add
    (hop1_round1_le H₀ a B hB (wotsRunR2 requireSign enc H₀ a B true))
    (hop2_round2_le enc H₀ a B hB
      (fun k pk om₀ r => wotsWin requireSign enc (plantAll H₀ a k) a pk om₀ r)))
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (bfrom_saltedWots_win_sub_hitA_le requireSign enc hinc hdom H₀ a k (tablePk k)
        (fun i hw => by simp [tablePk, hw]) B) ENNReal.toReal_nonneg))
    (eventA_hitBelowCut_le requireSign enc H₀ a B))).trans_eq (by ring)
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun k _ => congrArg _ (Eq.symm ?_)
  convert (show ∀ x y z t : ℝ, (x - y) + (y - z) + (z - t) + t = x from
    fun _ _ _ _ => by ring) _ _ _ _
  case e'_3 => rfl
  · rename_i r
    cases r <;> simp [wotsRunR2, wotsRunCont]
  · rename_i r
    cases r <;> simp [wotsRunR2, wotsRunCont]
  · rename_i r
    cases r <;> simp [wotsHitR2]
    rfl

/-- Averages `evalAgainstOracle_hybridWatchProg_le` over uniform chain tables `k`, separating the
`badVal O a k` event. -/
private theorem avg_hybridWatchProg_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (a : Salt)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal * ∑ H₀, (O.toPMF H₀).toReal *
        Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
          fun q => pure (H₀ q)] ≤
      (∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
        (if badVal O a k then (1 : ℝ) else 0)) +
      ((2 * T + L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  simp_rw [← Probability.PMF.bind_apply_toReal O.toPMF]
  refine (Finset.sum_le_sum (g := fun k => (uniformOracle (Fin L × Fin w) X k).toReal *
      ((if badVal O a k then (1 : ℝ) else 0) +
        ((2 * T + L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ))) fun k _ =>
    mul_le_mul_of_nonneg_left (if hbv : badVal O a k then by
      rw [ite_eq_left hbv]
      exact (Probability.PMF.toReal_apply_le_one (evalAgainstOracle O.toPMF _) true).trans
        (le_add_of_nonneg_right (by positivity))
    else by
      rw [ite_eq_right hbv, zero_add]
      exact evalAgainstOracle_hybridWatchProg_le requireSign enc a k (tablePk k) O hbv B hB)
    ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ X), one_mul]

/-- Per-salt `(P, T)`-`BF-ROM` bound combining chain-planting coupling, hybrid hops, Event A, and
Event B. -/
private theorem bfrom_saltedWots_fixed_salt_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ H, (O.toPMF H).toReal * ∑ sk, (uniformOracle (Fin L) X sk).toReal *
      wotsRunReal requireSign enc B a H
        (fun (i, r) => wotsChain H a i 0 r.val (sk i)) ≤
      (∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
          (if badFix O a k then (1 : ℝ) else 0)) +
        (∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
          (if badVal O a k then (1 : ℝ) else 0)) +
        ((4 * T + 2 * (L * (w - 1)) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  refine (plantAll_coupling_le O a (wotsRunReal requireSign enc B a)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)).trans ?_
  refine (Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left (by
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact add_le_add_left (hybrid_planted_win_le requireSign enc hinc hdom H₀ a B hB) _)
    ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    Probability.PMF.sum_toReal O.toPMF, one_mul]
  have hw := avg_hybridWatchProg_le requireSign enc a O B hB
  simp_rw [Finset.mul_sum, mul_left_comm (uniformOracle (Fin L × Fin w) X _).toReal] at hw
  rw [Finset.sum_comm] at hw
  simp_rw [Finset.mul_sum]
  push_cast at hw ⊢
  ring_nf at hw ⊢
  linarith

/-- Unified unconditional `(P, T)`-`BF-ROM` EUF-1-CMA bound for `wots1CmaExpAux`. -/
public theorem bfrom_saltedWotsAux_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (wots1CmaExpAux requireSign enc) B) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        ((4 * T + 2 * (L * (w - 1)) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  rw [bfrom_wots1CmaExpAux_eq_avg requireSign enc O B]
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    bfrom_saltedWots_fixed_salt_le requireSign enc hinc hdom O a B hB) (by positivity)).trans ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, inv_mul_cancel_left₀ hSalt_pos.ne']
  linarith [avg_badFix_le O, avg_badVal_le O,
    show 2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) =
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) by ring]

end Cslib.Crypto.AIROM.SaltedWOTS
