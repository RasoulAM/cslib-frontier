/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgeComputational
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SplitSessionPPT
import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgePlainModel
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

/-!
# Typed-push form of the plain-model impossibility of UC zero knowledge

The extraction bounds of `CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledge` and
`CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgeComputational`, with the real and
ideal executions run by the typed push scheduler of `UC.TypedPush`.

A schedule with `q` external calls gives both distinguishers `q + 2` external calls, however many
calls the internally run party or simulator makes. The scheduler fuel is `ucPullBridgeFuel` at this
budget and at the external calls per activation of the simulator.

## Scope

The push systems embed pull-based protocols, simulators and environments through
`ucTypedPushSystem`. Call bounds and fuel occur only in the advantage and closeness hypotheses. They
are not part of an eligibility condition, and strict PPT does not imply them. The simulators are
fixed; the statements do not quantify over native push adversaries.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.zkSplitAcceptProb_le_extract_add_typedPush_advantage`
* `Cslib.Crypto.Protocols.UC.TypedPush.zkSplitAcceptProb_le_of_typedPush_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.TypedPush.negligible_zkSplitGame_of_typedPush_close`
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {W X NQ NR : Type} [DecidableEq X]

/-! ### External calls of the two environments -/

/-- The split experiment makes two external calls more than its schedule. -/
private theorem isExtQueryBounded_zkSplitProgram {sched : ZKSchedule X W NQ NR} {κ q : ℕ} {x : X}
    (h : ProbOracleComp.IsQueryBounded (sched κ x) q) (w : W) :
    ProbOracleComp.IsQueryBounded (zkSplitProgram sched κ x w) (q + 2) := by
  have hq : q + 2 = 1 + (q + (1 + 0)) := by omega
  rw [hq]
  exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => h.bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Running the honest verifier internally does not add external calls. -/
private theorem isExtQueryBounded_corruptVerifierEnv
    (π : UC.Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR)
    {sched : ZKSchedule X W NQ NR} {κ q : ℕ} {x : X}
    (h : ProbOracleComp.IsQueryBounded (sched κ x) q) (w : W) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptVerifierEnv π sched x w κ z) (q + 2) :=
  Machine.isCostBounded_link_absorbRight (fun _ => le_rfl) _ (isExtQueryBounded_zkSplitProgram h w)

/-- Running the simulated prover internally does not add external calls, whatever the simulator
does. -/
private theorem isExtQueryBounded_corruptProverEnv (S₁ : ZKSim X W NQ NR)
    {sched : ZKSchedule X W NQ NR} {κ q : ℕ} {x : X}
    (h : ProbOracleComp.IsQueryBounded (sched κ x) q) (w₀ : W) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptProverEnv S₁ sched w₀ x κ z) (q + 2) := by
  dsimp only [corruptProverEnv]
  rw [Machine.link_absorbLeft_eq_swap]
  exact Machine.isCostBounded_link_absorbRight (fun _ => le_rfl) _
    (Machine.isCostBounded_swapProgram (isExtQueryBounded_zkSplitProgram h w₀))

/-! ### The trade-off -/

/-- **Witness extraction from typed-push UC zero knowledge.** The trade-off
`zkSplitAcceptProb_le_extract_add_advantage` with both advantages measured between typed push
executions of the embedded pull components. Each scheduler fuel must cover the `q + 2` external
calls of the environment and the `t1` or `t0` external calls per activation of the simulator. -/
theorem zkSplitAcceptProb_le_extract_add_typedPush_advantage (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (π : UC.Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR)
    {S₁ S₀ : ZKSim X W NQ NR} {sched : ZKSchedule X W NQ NR} (w₀ : W) {x : X} {w : W}
    (hxw : R w x) {κ q t₁ t₀ : ℕ} {z₁ z₀ : List Bool}
    (hq : ProbOracleComp.IsQueryBounded (sched κ x) q)
    (hS₁ : ∀ r s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle r).run s) t₁)
    (hS₀ : ∀ r s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle r).run s) t₀)
    {fuel₁ fuel₀ : ℕ → List Bool → ℕ}
    (hfuel₁ : ucPullBridgeFuel (q + 2) (max 1 t₁) ≤ fuel₁ κ z₁)
    (hfuel₀ : ucPullBridgeFuel (q + 2) (max 1 t₀) ≤ fuel₀ κ z₀) :
    zkSplitAcceptProb π sched κ x w ≤
      Game.succProbability (findsWitness R (extractWitness R S₁ S₀ sched w₀ κ x) x) +
        Game.advantage
          (ucTypedPushGame π (dummyAdversary 2 _ _) fuel₁
            ⟨{1}, corruptVerifierEnv π sched x w, z₁⟩ κ)
          (ucTypedPushGame (fzk R).toProtocol S₁ fuel₁
            ⟨{1}, corruptVerifierEnv π sched x w, z₁⟩ κ) +
        Game.advantage
          (ucTypedPushGame π (dummyAdversary 2 _ _) fuel₀
            ⟨{0}, corruptProverEnv S₁ sched w₀ x, z₀⟩ κ)
          (ucTypedPushGame (fzk R).toProtocol S₀ fuel₀
            ⟨{0}, corruptProverEnv S₁ sched w₀ x, z₀⟩ κ) := by
  have h₁ := isExtQueryBounded_corruptVerifierEnv π hq w z₁
  have h₀ := isExtQueryBounded_corruptProverEnv S₁ hq w₀ z₀
  rw [ucTypedPushGame_eq_ucGame π _ fuel₁ h₁ (fun r s => (Machine.isExtQueryBounded_id _ r s).mono
      (le_max_left 1 t₁)) hfuel₁,
    ucTypedPushGame_eq_ucGame _ S₁ fuel₁ h₁ (fun r s => (hS₁ r s).mono (le_max_right 1 t₁)) hfuel₁,
    ucTypedPushGame_eq_ucGame π _ fuel₀ h₀ (fun r s => (Machine.isExtQueryBounded_id _ r s).mono
      (le_max_left 1 t₀)) hfuel₀,
    ucTypedPushGame_eq_ucGame _ S₀ fuel₀ h₀ (fun r s => (hS₀ r s).mono (le_max_right 1 t₀)) hfuel₀]
  exact zkSplitAcceptProb_le_extract_add_advantage R π S₁ S₀ sched w₀ hxw κ z₁ z₀

/-- **Concrete typed-push form.** If the typed push executions of `pi` and `fzk R` are
indistinguishable with errors `eps1` and `eps0` for tests that make at most `m` external calls, then
the split acceptance probability of every valid pair is at most the success probability of the
extractor plus both errors at `m = q + 2`. -/
theorem zkSplitAcceptProb_le_of_typedPush_indistinguishableWithin (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (π : UC.Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR)
    {S₁ S₀ : ZKSim X W NQ NR} {sched : ZKSchedule X W NQ NR} (w₀ : W) {x : X} {w : W}
    (hxw : R w x) {κ q t₁ t₀ : ℕ} (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (sched κ x) q)
    (hS₁ : ∀ r s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle r).run s) t₁)
    (hS₀ : ∀ r s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle r).run s) t₀)
    {fuel₁ fuel₀ : ℕ → List Bool → ℕ}
    (hfuel₁ : ucPullBridgeFuel (q + 2) (max 1 t₁) ≤ fuel₁ κ z)
    (hfuel₀ : ucPullBridgeFuel (q + 2) (max 1 t₀) ≤ fuel₀ κ z) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h₁ : Game.IndistinguishableWithin (ucTypedPushGame π (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fzk R).toProtocol S₁ fuel₁) (fun κ m test => test.corrupted = {1} ∧
        ProbOracleComp.IsQueryBounded (test.env κ test.aux) m) ε₁)
    (h₀ : Game.IndistinguishableWithin (ucTypedPushGame π (dummyAdversary 2 _ _) fuel₀)
      (ucTypedPushGame (fzk R).toProtocol S₀ fuel₀) (fun κ m test => test.corrupted = {0} ∧
        ProbOracleComp.IsQueryBounded (test.env κ test.aux) m) ε₀) :
    zkSplitAcceptProb π sched κ x w ≤
      Game.succProbability (findsWitness R (extractWitness R S₁ S₀ sched w₀ κ x) x) +
        ε₁ κ (q + 2) + ε₀ κ (q + 2) :=
  (zkSplitAcceptProb_le_extract_add_typedPush_advantage R π w₀ hxw hq hS₁ hS₀ hfuel₁ hfuel₀).trans
    (add_le_add (add_le_add le_rfl
      (h₁ κ _ _ ⟨rfl, isExtQueryBounded_corruptVerifierEnv π hq w z⟩))
      (h₀ κ _ _ ⟨rfl, isExtQueryBounded_corruptProverEnv S₁ hq w₀ z⟩))

/-! ### Asymptotic form -/

/-- Closeness of typed push executions with sufficient fuel is closeness of the embedded pull
executions. -/
private theorem close_of_typedPush_close {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {P : UC.Protocol n I O N₁ R₁} {F : UC.Protocol n I O N₂ R₂}
    {A : UC.ExecAdversary n I O N₁ R₁ Q R} {S : UC.ExecAdversary n I O N₂ R₂ Q R}
    {C : Finset (Fin n)} {Z : UC.Environment n I O Q R} {bZ t : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ))
    (hA : ∀ κ r s, ProbOracleComp.IsQueryBounded (((A κ C).handle r).run s) (t κ))
    (hS : ∀ κ r s, ProbOracleComp.IsQueryBounded (((S κ C).handle r).run s) (t κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ) (t κ) ≤ fuel κ z)
    (h : UC.Computational.Close (fun κ z => exec (ucTypedPushSystem P A C Z κ) z (fuel κ z))
      (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (fuel κ z))) :
    UC.Computational.Close (UC.exec P A C Z) (UC.exec F S C Z) :=
  Game.Indistinguishable.trans
    (UC.Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem P A C Z κ z (hZ κ z) (hA κ) (hfuel κ z)).symm)
    (Game.Indistinguishable.trans h (UC.Computational.Close.of_eval_eq fun κ z =>
      eval_exec_ucTypedPushSystem F S C Z κ z (hZ κ z) (hS κ) (hfuel κ z)))

/-- **Asymptotic typed-push form for fixed simulators.** Closeness of the typed push executions of
the two environments at sufficient scheduler fuel makes the split acceptance probability negligible
when witnesses for `Gen` are hard to find. Strict PPT concerns the embedded pull components; the
external call bounds enter only through the fuel. -/
theorem negligible_zkSplitGame_of_typedPush_close {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    {decX : Decoder encX} {decW : Decoder encW} {net : WordPort NQ NR} {R : W → X → Prop}
    [∀ w x, Decidable (R w x)]
    (hR : ComputableInPolyTime (fun p : W × X => decide (R p.1 p.2)) (encProd encW encX) encBool)
    {π : UC.Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR} {S₁ S₀ : ZKSim X W NQ NR}
    (hS₁ : S₁.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net))
    (hS₀ : S₀.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net))
    {sched : ZKSchedule X W NQ NR} (hsched : sched.IsEfficient decX decW net)
    {Gen : ℕ → ProbComp (X × W)} (hGen : IsPPTOn encUnary (encProd encX encW) Gen)
    (hvalid : ∀ κ, ∀ p ∈ (Gen κ).eval.support, R p.2 p.1) (hhard : WitnessHard R encX encW Gen)
    (w₀ : W)
    {q t₁ t₀ : ℕ → ℕ} (hq : ∀ κ x, ProbOracleComp.IsQueryBounded (sched κ x) (q κ))
    (ht₁ : ∀ κ r s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle r).run s) (t₁ κ))
    (ht₀ : ∀ κ r s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle r).run s) (t₀ κ))
    {fuel₁ fuel₀ : ℕ → List Bool → ℕ}
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (q κ + 2) (max 1 (t₁ κ)) ≤ fuel₁ κ z)
    (hfuel₀ : ∀ κ z, ucPullBridgeFuel (q κ + 2) (max 1 (t₀ κ)) ≤ fuel₀ κ z)
    (close₁ : UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem π (dummyAdversary 2 _ _) {1}
        (pairVerifierEnv decX decW π sched) κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem (fzk R).toProtocol S₁ {1}
        (pairVerifierEnv decX decW π sched) κ) z (fuel₁ κ z)))
    (close₀ : UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem π (dummyAdversary 2 _ _) {0}
        (statementProverEnv decX S₁ sched w₀) κ) z (fuel₀ κ z))
      (fun κ z => exec (ucTypedPushSystem (fzk R).toProtocol S₀ {0}
        (statementProverEnv decX S₁ sched w₀) κ) z (fuel₀ κ z))) :
    Negligible fun κ => Game.succProbability
      ((Gen κ).eval.bind fun p => zkSplitGame π sched κ p.1 p.2) := by
  have h₁ κ z := isExtQueryBounded_corruptVerifierEnv π
    (hq κ ((Decoder.pair decX decW).decode z).1) ((Decoder.pair decX decW).decode z).2 z
  have h₀ κ z := isExtQueryBounded_corruptProverEnv S₁ (hq κ (decX.decode z)) w₀ z
  exact negligible_zkSplitGame_of_close hR hS₁ hS₀ hsched hGen hvalid hhard w₀
    (close_of_typedPush_close h₁
      (fun κ r s => (Machine.isExtQueryBounded_id _ r s).mono (le_max_left 1 (t₁ κ)))
      (fun κ r s => (ht₁ κ r s).mono (le_max_right 1 _)) hfuel₁ close₁)
    (close_of_typedPush_close h₀
      (fun κ r s => (Machine.isExtQueryBounded_id _ r s).mono (le_max_left 1 (t₀ κ)))
      (fun κ r s => (ht₀ κ r s).mono (le_max_right 1 _)) hfuel₀ close₀)

/-! ### Example -/

section Example

private abbrev eqRel (w x : Bool) : Prop := w = x

private def silentSim : ZKSim Bool Bool (PlainZKNetQ (Bool × Bool)) (Option (Bool × Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle q _ := pure (match q with | .inl _ => .inl none | .inr _ => .inr none, ()) }

/-- A closed instance of the typed-push bound: a complete protocol, one relayed message, and a
simulator without external calls. The acceptance probability on the left is one, and fuel `25`
covers both executions. -/
private example (κ : ℕ) (b : Bool) :
    let π := (canonicalWitnessProtocol eqRel).toProtocol
    let sched : ZKSchedule Bool Bool _ _ :=
      fun _ _ => PlainZKProtocol.relay Bool Bool (Bool × Bool) 1
    1 ≤ Game.succProbability (findsWitness eqRel
          (extractWitness eqRel silentSim silentSim sched false κ b) b) +
        Game.advantage
          (ucTypedPushGame π (dummyAdversary 2 _ _) (fun _ _ => 25)
            ⟨{1}, corruptVerifierEnv π sched b b, []⟩ κ)
          (ucTypedPushGame (fzk eqRel).toProtocol silentSim (fun _ _ => 25)
            ⟨{1}, corruptVerifierEnv π sched b b, []⟩ κ) +
        Game.advantage
          (ucTypedPushGame π (dummyAdversary 2 _ _) (fun _ _ => 25)
            ⟨{0}, corruptProverEnv silentSim sched false b, []⟩ κ)
          (ucTypedPushGame (fzk eqRel).toProtocol silentSim (fun _ _ => 25)
            ⟨{0}, corruptProverEnv silentSim sched false b, []⟩ κ) := by
  intro π sched
  have hsilent (C : Finset (Fin 2))
      (r : RoutedNetQ 2 (ZKInput Bool Bool) (PlainZKNetQ (Bool × Bool)))
      (s : (silentSim κ C).State) :
      ProbOracleComp.IsQueryBounded (((silentSim κ C).handle r).run s) 0 := .pure _ _
  refine le_of_eq_of_le ?_ (zkSplitAcceptProb_le_extract_add_typedPush_advantage eqRel π false
    (x := b) (w := b) rfl (q := 4)
    (PlainZKProtocol.isCostBounded_relay (by rintro (_ | _) <;> simp) 1) (hsilent {1})
    (hsilent {0}) (by decide) (by decide))
  rw [zkSplitAcceptProb, PlainZKProtocol.zkSplitGame_toProtocol,
    acceptGame_canonicalWitnessProtocol eqRel 0 κ rfl, Game.succProbability_pure_true]

end Example

end Cslib.Crypto.Protocols.UC.TypedPush
