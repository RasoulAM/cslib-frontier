/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Game.MultiGuess
import CslibFrontier.Crypto.Game.StatefulPRHL
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Vector.Perm
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# The multi-key MAC verification game

The multi-key verification game of [BonehShoup2023], Exercise 6.3(a), printed pp. 246–247,
at a fixed count or after the adversary chooses a positive count. The challenger samples
independent secret keys and uses each query's index to select its key. Freshness is
relative to signing replies under that index. Lean's `vqOracle` returns a verification verdict
on every pair and counts only fresh accepted pairs as wins. Attack Game 6.2 (printed p. 221)
admits only verification pairs absent from the signing log. The exercise lets the adversary
choose the key count before its queries. The setup experiment makes that choice before drawing
the keys and retains the continuation chosen with it.

Recording the slot of the first fresh accepted verification gives the event used in the
guessing argument of part (b). Guessing that slot costs precisely the number of keys.

## Main definitions

* `Cslib.Crypto.multiKeyVqForgeExperiment`: run the verification-query game with independent keys
  on indexed messages.
* `Cslib.Crypto.vqForgerAtKey`: direct a single-key program's signing and verification requests
  to one slot of the multi-key oracle.
* `Cslib.Crypto.multiKeyVqFirstWinExperiment`: record the first winning slot, if any.
* `Cslib.Crypto.firstWinSlotForger`: route a multi-key adversary's queries for one fixed slot to
  the single-key challenger, stopping at the first fresh accepted verification.
* `Cslib.Crypto.multiKeyVqToSingleForger`: choose the forwarded slot uniformly and sample
  the other keys independently, stopping at the first fresh accepted verification.
* `Cslib.Crypto.multiKeyVqToSingleDyadicForger`: draw a slot using a bounded number of fair
  bits, returning immediately when the draw is outside the slot range.
* `Cslib.Crypto.multiKeyVqForgeExperimentWithSetup`: let the adversary choose a positive
  key count and its continuation before generating keys.
* `Cslib.Crypto.multiKeyVqToSingleForgerWithSetup`: run the same setup in a single-key reduction.

## Main results

* `Cslib.Crypto.eval_multiKeyVqForgeExperiment_one`: the one-key experiment on an embedded forger
  has the same Boolean law as the single-key verification-query game.
* `Cslib.Crypto.eval_multiKeyVqFirstWinExperiment_isSome`: forgetting the winning slot recovers
  the Boolean law of the multi-key game.
* `Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_firstWinGuess`: the exact probability loss of
  an independent uniform guess of the first winning slot.
* `Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_single`: the multi-key win probability is
  the number of slots times the stopping reduction's win probability.
* `Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_singleDyadic`: the corresponding exact law
  with the power-of-two sampling range as the factor.
* `Cslib.Crypto.isCostBounded_multiKeyVqToSingleForger`,
  `Cslib.Crypto.isCostBounded_multiKeyVqToSingleDyadicForger`: the uniform and dyadic reductions
  preserve pathwise budgets for weighted signing and verification calls.
* `Cslib.Crypto.multiKeyVqForgeExperimentWithSetup_le_mul_single`: a cap on the chosen key
  count bounds the loss of the reduction with setup.
* `Cslib.Crypto.isCostBounded_multiKeyVqToSingleForgerWithSetup`: a shared query budget on the
  possible continuations bounds the reduction with setup.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.14, Exercise 6.3.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped ENNReal

/-- The adversary addresses each signing and verification request to a slot of `Fin count`.
The challenger draws one key per slot and uses the slot as part of the signing log's message
so that previous replies affect freshness only within their slot. -/
@[expose] def multiKeyVqForgeExperiment {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) : Experiment :=
  vqForgeExperiment (((), ·) <$> OracleComp.replicateFin count keyGen)
    (Signer.ofSign fun keys (i, m) => sign (keys i) m)
    (fun () keys (i, m) tag => verify (keys i) m tag) (fun () => A)

/-- Send all signing and verification requests from a single-key program to slot `i`, preserving
the original replies and private samples. -/
@[expose] def vqForgerAtKey {M Tag : Type} {count : ℕ} (i : Fin count)
    (A : ProbOracleComp (forgeVqSpec M Tag) Unit) :
    ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit :=
  ProbOracleComp.simulate (fun
    | .inl m => ProbOracleComp.query (Sum.inl (i, m))
    | .inr (m, tag) => ProbOracleComp.query (Sum.inr ((i, m), tag))) A

/-- Sending every request to the only key slot gives the same success law as the single-key
verification game. -/
theorem eval_multiKeyVqForgeExperiment_one {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (A : ProbOracleComp (forgeVqSpec M Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify (vqForgerAtKey (0 : Fin 1) A)).eval =
      (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign)
        (fun () => verify) (fun () => A)).eval := by
  simp only [multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
    OracleComp.replicateFin_succ,
    OracleComp.replicateFin_zero, ProbOracleComp.eval_runState,
    vqForgerAtKey, ProbOracleComp.runWith_simulate]
  refine congrArg (PMF.bind keyGen.eval) (funext fun k => ?_)
  let tagLog : VqOracleState M Tag → VqOracleState (Fin 1 × M) Tag :=
    fun st => ⟨st.log.map (fun (m, tag) => ((0, m), tag)), st.won⟩
  have h := ProbOracleComp.runWith_map_state
    (oracle := fun q st => (vqOracle (Signer.ofSign sign) (fun () => verify) () k q st).eval)
    (oracle' := fun q => ProbOracleComp.runWith
      (fun q' st => (vqOracle (Signer.ofSign fun keys (i, m) => sign (keys i) m)
        (fun () keys (i, m) tag => verify (keys i) m tag) () (Fin.cons k Fin.elim0) q' st).eval)
      (match q with
      | .inl m => ProbOracleComp.query (Sum.inl ((0 : Fin 1), m))
      | .inr (m, tag) => ProbOracleComp.query (Sum.inr ((0, m), tag))))
    tagLog (fun q st => ?_) A ⟨[], false⟩
  · simpa only [PMF.bind_map, Function.comp_def, tagLog, List.map_nil] using
      (congrArg (fun p : PMF (Unit × VqOracleState (Fin 1 × M) Tag) =>
        p.bind fun x => PMF.pure x.2.won) h).symm
  cases q with
  | inl m =>
    simp [ProbOracleComp.runWith_query, vqOracle, vqOracleWithFreshness, Signer.ofSign, tagLog,
      ProbComp.eval_map,
      PMF.map_comp, Function.comp_def, List.map_append]
  | inr p =>
    rcases p with ⟨m, tag⟩
    simp [ProbOracleComp.runWith_query, vqOracle, vqOracleWithFreshness, tagLog, freshPair]

/-- State tracked by the first-winning-slot observer in the multi-key verification game. -/
structure IndexedVqState (count : ℕ) (M Tag : Type) where
  /-- Signed `(indexed message, tag)` pairs recorded by the observer. -/
  log : List ((Fin count × M) × Tag)
  /-- Winning slots observed so far (at most one under `recordFirstWinningSlot`). -/
  winningSlots : List (Fin count)

private def recordWinningSlots {K M Tag : Type} [Inhabited Tag] [DecidableEq M] [DecidableEq Tag]
    {count : ℕ} (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (keys : Fin count → K) (q : (Fin count × M) ⊕ ((Fin count × M) × Tag))
    (st : IndexedVqState count M Tag) :
    ProbComp (forgeVqSpec (Fin count × M) Tag q × IndexedVqState count M Tag) := do
  -- Reset the Boolean flag to observe whether this request alone wins.
  let (reply, localState) ← vqOracle (Signer.ofSign fun ks (i, m) => sign (ks i) m)
    (fun () ks (i, m) tag => verify (ks i) m tag) () keys q ⟨st.log, false⟩
  let winningSlots := match q with
    | .inl _ => st.winningSlots
    | .inr ((i, _), _) => if localState.won then st.winningSlots ++ [i] else st.winningSlots
  return (reply, ⟨localState.log, winningSlots⟩)

/-- Multi-key verification-query observer that records the first winning slot and returns local
default replies on all subsequent queries. -/
def recordFirstWinningSlot {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (keys : Fin count → K) (q : (Fin count × M) ⊕ ((Fin count × M) × Tag))
    (st : IndexedVqState count M Tag) :
    ProbComp (forgeVqSpec (Fin count × M) Tag q × IndexedVqState count M Tag) :=
  if st.winningSlots.head?.isSome then
    match q with
    | .inl _ => pure (default, st)
    | .inr _ => pure (false, st)
  else recordWinningSlots sign verify keys q st

/-- Step equation for `recordFirstWinningSlot` in terms of `vqOracle`. -/
theorem recordFirstWinningSlot_eq {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (keys : Fin count → K) (q : (Fin count × M) ⊕ ((Fin count × M) × Tag))
    (st : IndexedVqState count M Tag) :
    recordFirstWinningSlot sign verify keys q st =
      if st.winningSlots.head?.isSome then
        match q with | .inl _ => pure (default, st) | .inr _ => pure (false, st)
      else do
        let (reply, localState) ← vqOracle (Signer.ofSign fun ks (i, m) => sign (ks i) m)
          (fun () ks (i, m) tag => verify (ks i) m tag) () keys q ⟨st.log, false⟩
        let winningSlots := match q with
          | .inl _ => st.winningSlots
          | .inr ((i, _), _) => if localState.won then st.winningSlots ++ [i] else st.winningSlots
        return (reply, ⟨localState.log, winningSlots⟩) := by
  cases q <;> simp only [recordFirstWinningSlot, recordWinningSlots]

/-- Run the fixed-count multi-key verification game and return the slot of its first accepted
fresh verification, or `none` if every verification is rejected or a replay. After recording
the slot, the observer supplies local default replies and keeps the recorded slot. -/
@[expose] def multiKeyVqFirstWinExperiment {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    ProbComp (Option (Fin count)) := do
  let keys ← OracleComp.replicateFin count keyGen
  let (_, st) ← (A.runState (recordFirstWinningSlot sign verify keys)).run ⟨[], []⟩
  return st.winningSlots.head?

/-- Existence of the recorded winning slot has the same law as the multi-key game's win flag. -/
theorem eval_multiKeyVqFirstWinExperiment_isSome {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map Option.isSome =
      (multiKeyVqForgeExperiment keyGen sign verify A).eval := by
  simp only [multiKeyVqFirstWinExperiment, multiKeyVqForgeExperiment,
    vqForgeExperimentWithFreshness, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin count keyGen)))
    (funext fun keys => Game.PRHL.coupled_eq_iff.mp <| Game.PRHL.rhl_bind
      (Game.PRHL.rhl_runState_until
        (fun st₁ st₂ => st₁.log = st₂.log ∧ st₁.winningSlots.head?.isSome = false ∧
          st₂.won = false)
        (fun st₁ st₂ => st₁.winningSlots.head?.isSome = true ∧ st₂.won = true)
        ?_ ?_ ?_ A (Or.inl ⟨rfl, rfl, rfl⟩)) ?_)
  · rintro (⟨i, m⟩ | ⟨⟨i, m⟩, tag⟩) st₁ st₂ ⟨hlog, h₁, h₂⟩
    · simp only [StateT.run, recordFirstWinningSlot, h₁, Bool.false_eq_true, ↓reduceIte,
        recordWinningSlots, vqOracle, vqOracleWithFreshness, hlog, h₂, pmf_norm]
      exact Game.PRHL.rhl_bind_same _ fun _ _ => Game.PRHL.rhl_pure (Or.inl ⟨rfl, rfl, h₁, rfl⟩)
    · simp only [StateT.run, recordFirstWinningSlot, h₁, Bool.false_eq_true, ↓reduceIte,
        recordWinningSlots, vqOracle, vqOracleWithFreshness, hlog, h₂, Bool.false_or, pmf_norm]
      cases hV : verify (keys i) m tag <;> cases hF : freshPair (i, m) tag st₂.log
      · exact Game.PRHL.rhl_pure (Or.inl ⟨rfl, rfl, by simp [h₁], rfl⟩)
      · exact Game.PRHL.rhl_pure (Or.inl ⟨rfl, rfl, by simp [h₁], rfl⟩)
      · exact Game.PRHL.rhl_pure (Or.inl ⟨rfl, rfl, by simp [h₁], rfl⟩)
      · exact Game.PRHL.rhl_pure (Or.inr ⟨by simp, rfl⟩)
  · rintro q st₁ st₂ ⟨h₁, h₂⟩ _ ht
    cases q <;> supp_cases ht [StateT.run, recordFirstWinningSlot, h₁] <;> exact ⟨h₁, h₂⟩
  · rintro q st₁ st₂ ⟨h₁, h₂⟩ _ ht
    cases q <;> supp_cases ht [StateT.run, vqOracleWithFreshness] <;> simp [h₁, h₂]
  · rintro ⟨_, st₁⟩ ⟨_, st₂⟩ (⟨_, _, h₁, h₂⟩ | ⟨h₁, h₂⟩) <;>
      exact Game.PRHL.rhl_pure (h₁.trans h₂.symm)

/-- The game-level guessing step of [BonehShoup2023], Exercise 6.3(b), printed pp. 246–247.
The success probability is the number of keys times the probability that a uniform independent
guess equals the first winning slot. The matched event is measured in the multi-key experiment. -/
theorem multiKeyVqForgeExperiment_eq_mul_firstWinGuess {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify A).eval true =
      ((count + 1 : ℕ) : ℝ≥0∞) * (do
        let guess ← ProbComp.unifFin count
        let firstWin ← multiKeyVqFirstWinExperiment keyGen sign verify A
        return decide (firstWin = some guess) : Experiment).eval true := by
  rw [← eval_multiKeyVqFirstWinExperiment_isSome]
  simpa only [Fintype.card_fin, ENNReal.coe_mul, ENNReal.coe_natCast, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ProbComp.eval_bind, ProbComp.eval_unifFin,
    ProbComp.eval_pure, ← PMF.bind_pure_comp, Function.comp_def] using
    congrArg ((↑) : NNReal → ℝ≥0∞)
      (Game.succProbability_map_isSome_eq_card_mul_uniform_guess
        (multiKeyVqFirstWinExperiment keyGen sign verify A).eval)

/-! ### Forwarding one slot to a single-key challenger -/

/-- Extract the signing-log entries belonging to `slot` in order. -/
@[expose] def projectSlotLog {M Tag : Type} {count : ℕ} (slot : Fin count) :
    List ((Fin count × M) × Tag) → List (M × Tag) :=
  List.filterMap fun ((i, m), tag) => if i = slot then some (m, tag) else none

/-- Freshness of `(m, tag)` in the log projected to `slot` coincides with freshness of
`((slot, m), tag)` in the indexed multi-key log. -/
theorem freshPair_projectSlotLog {M Tag : Type} [DecidableEq M] [DecidableEq Tag]
    {count : ℕ} (slot : Fin count) (log : List ((Fin count × M) × Tag)) (m : M) (tag : Tag) :
    freshPair m tag (projectSlotLog slot log) = freshPair (slot, m) tag log := by
  simp only [freshPair, decide_eq_decide, not_iff_not, projectSlotLog, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨i, msg⟩, t⟩, hmem, h⟩
    by_cases hi : i = slot
    · subst i
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hmem
    · simp [hi] at h
  · intro h
    exact ⟨_, h, by simp⟩

/-- Route a multi-key adversary's queries for one challenged `slot` to the single-key challenger
while answering all other slots using `localKeys`. After the first fresh accepted verification on
any slot, answer subsequent queries with local defaults without forwarding further calls. -/
@[expose] def firstWinSlotForger {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (slot : Fin (count + 1)) (localKeys : Fin count → K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    ProbOracleComp (forgeVqSpec M Tag) Unit :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (fun (q : (Fin (count + 1) × M) ⊕ ((Fin (count + 1) × M) × Tag))
          (st : IndexedVqState (count + 1) M Tag) =>
        if st.winningSlots.head?.isSome then
          match q with
          | .inl _ => pure (default, st)
          | .inr _ => pure (false, st)
        else
          match q with
          | .inl (i, m) => do
            let reply ← slot.insertNth
              (α := fun _ => ProbOracleComp (forgeVqSpec M Tag) Tag)
              (ProbOracleComp.query (Sum.inl m))
              (fun j => ProbOracleComp.sample (sign (localKeys j) m)) i
            return (reply, { st with log := st.log ++ [((i, m), reply)] })
          | .inr ((i, m), tag) => do
            let reply ← slot.insertNth
              (α := fun _ => ProbOracleComp (forgeVqSpec M Tag) Bool)
              (ProbOracleComp.query (Sum.inr (m, tag)))
              (fun j => pure (verify (localKeys j) m tag)) i
            let wins := reply && freshPair (i, m) tag st.log
            return (reply, { st with winningSlots := if wins then [i] else st.winningSlots })))
    A).run ⟨[], []⟩

private theorem eval_vqForgeExperiment_firstWinSlotForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (slot : Fin (count + 1)) (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign)
      (fun () => verify) (fun () => do
        let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin count keyGen)
        firstWinSlotForger slot localKeys sign verify A)).eval =
      (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map
        (fun winner => decide (winner = some slot)) := by
  simp only [vqForgeExperimentWithFreshness, multiKeyVqFirstWinExperiment, pmf_norm,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_replicateFin_insertNth slot]
  refine congrArg (PMF.bind keyGen.eval) (funext fun k => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin count keyGen)))
    (funext fun localKeys => ?_)
  let project (st : IndexedVqState (count + 1) M Tag) : VqOracleState M Tag :=
    ⟨projectSlotLog slot st.log, decide (st.winningSlots.head? = some slot)⟩
  simp only [firstWinSlotForger, ProbOracleComp.runWith_map, pmf_norm]
  refine (congrArg (fun p => p.bind fun x => PMF.pure x.2.won)
    (ProbOracleComp.runWith_run_interpret_map _
      (fun q st => (vqOracle (Signer.ofSign sign) (fun () => verify) () k q st).eval)
      (fun q st => (recordFirstWinningSlot sign verify (slot.insertNth k localKeys) q st).eval)
      id project (fun q st => ?_) A ⟨[], []⟩)).trans ?_
  · by_cases stopped : st.winningSlots.head?.isSome
    · cases q <;>
        simp [StateT.run, recordFirstWinningSlot, stopped, ProbComp.eval_pure]
    have hn : st.winningSlots = [] := by
      cases hw : st.winningSlots with
      | nil => rfl
      | cons i rest => simp [hw] at stopped
    cases q with
    | inl im =>
      obtain ⟨i, m⟩ := im
      rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · simp [StateT.run, recordFirstWinningSlot, stopped, recordWinningSlots, vqOracle,
          vqOracleWithFreshness, ProbOracleComp.logOracle, Signer.ofSign, project, projectSlotLog,
          pmf_norm, List.filterMap_append]
      · simp [StateT.run, recordFirstWinningSlot, stopped, recordWinningSlots, vqOracle,
          vqOracleWithFreshness, ProbOracleComp.logOracle, Signer.ofSign, project, projectSlotLog,
          pmf_norm, List.filterMap_append, Fin.succAbove_ne]
    | inr p =>
      obtain ⟨⟨i, m⟩, tag⟩ := p
      rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · cases hVerify : verify k m tag <;> cases hFresh : freshPair (i, m) tag st.log <;>
          simp [StateT.run, recordFirstWinningSlot, recordWinningSlots, vqOracle,
            vqOracleWithFreshness, project, hn, hVerify, hFresh, freshPair_projectSlotLog, pmf_norm]
      · cases hVerify : verify (localKeys j) m tag <;>
          cases hFresh : freshPair (slot.succAbove j, m) tag st.log <;>
          simp [StateT.run, recordFirstWinningSlot, recordWinningSlots, vqOracle,
            vqOracleWithFreshness, project, hn, hVerify, hFresh, Fin.succAbove_ne, pmf_norm]
  · simp only [project, projectSlotLog, pmf_norm, Function.comp_def, id_eq]

private theorem isCostBounded_firstWinSlotForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (slot : Fin (count + 1))
    (localKeys : Fin count → K) (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    {A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit}
    {signCost verifyCost budget : ℕ}
    (hA : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost))) A budget) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      (firstWinSlotForger slot localKeys sign verify A) budget := by
  let cost : M ⊕ (M × Tag) → ℕ := Sum.elim (fun _ => signCost) (fun _ => verifyCost)
  let indexedCost : (Fin (count + 1) × M) ⊕ ((Fin (count + 1) × M) × Tag) → ℕ :=
    Sum.elim (fun _ => signCost) (fun _ => verifyCost)
  unfold firstWinSlotForger
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (cost := indexedCost) ?_ hA
    (⟨[], []⟩ : IndexedVqState (count + 1) M Tag)
  intro q st
  by_cases stopped : st.winningSlots.head?.isSome
  · cases q <;> simp only [StateT.run, ite_eq_left stopped] <;> exact .pure _ _
  · rcases q with ⟨i, m⟩ | ⟨⟨i, m⟩, tag⟩
    · rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · simpa only [StateT.run, ite_eq_right stopped, Fin.insertNth_apply_same, cost, indexedCost,
          Sum.elim_inl] using
          (ProbOracleComp.isCostBounded_query cost (Sum.inl m)).bind_pure
      · simpa only [StateT.run, ite_eq_right stopped, Fin.insertNth_apply_succAbove, cost,
          indexedCost, Sum.elim_inl] using
          ((ProbOracleComp.isCostBounded_sample cost (sign (localKeys j) m)).mono
            (Nat.zero_le signCost)).bind_pure
    · rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · simpa only [StateT.run, ite_eq_right stopped, Fin.insertNth_apply_same, cost, indexedCost,
          Sum.elim_inr] using
          (ProbOracleComp.isCostBounded_query cost (Sum.inr (m, tag))).bind_pure
      · simpa only [StateT.run, ite_eq_right stopped, Fin.insertNth_apply_succAbove, cost,
          indexedCost, Sum.elim_inr] using
          (OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) cost)
            (verify (localKeys j) m tag) verifyCost).bind_pure

/-- Choose the challenged slot uniformly, sample the remaining keys independently, and run the
indexed adversary with those local keys and the single-key challenger. After the first fresh
accepted verification on any slot, answer with local defaults without forwarding further calls. -/
@[expose] def multiKeyVqToSingleForger {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    ProbOracleComp (forgeVqSpec M Tag) Unit := do
  let slot ← ProbOracleComp.sample (ProbComp.unifFin count)
  let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin count keyGen)
  firstWinSlotForger slot localKeys sign verify A

/-- The uniform-guess reduction keeps any pathwise external-query budget that charges
`signCost` for signing and `verifyCost` for verification. The choice of slot, key setup,
and local signing use private samples. -/
theorem isCostBounded_multiKeyVqToSingleForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ}
    (keyGen : ProbComp K) (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    {A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit}
    {signCost verifyCost budget : ℕ}
    (hA : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost))) A budget) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      (multiKeyVqToSingleForger keyGen sign verify A) budget :=
  ProbOracleComp.isCostBounded_sample_bind fun slot =>
    ProbOracleComp.isCostBounded_sample_bind fun localKeys =>
      isCostBounded_firstWinSlotForger slot localKeys sign verify hA

private theorem multiKeyVqForgeExperiment_mass_eq_mul_single {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify A).eval true = ((count + 1 : ℕ) : ℝ≥0∞) *
      (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
        (fun () => multiKeyVqToSingleForger keyGen sign verify A)).eval true := by
  have hLaw :
      (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
        (fun () => multiKeyVqToSingleForger keyGen sign verify A)).eval =
        (ProbComp.unifFin count).eval.bind
          (fun slot => (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map
            (fun winner => decide (winner = some slot))) := by
    simp only [← eval_vqForgeExperiment_firstWinSlotForger, multiKeyVqToSingleForger,
      vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_sample_bind]
    exact PMF.bind_comm _ _ _
  rw [multiKeyVqForgeExperiment_eq_mul_firstWinGuess, hLaw]
  simp only [pmf_norm, ← PMF.bind_pure_comp]

/-- Finite fixed-count probability law for the first-win wrapper of [BonehShoup2023],
Exercise 6.3(b), printed pp. 246–247. Lean answers all verification queries and credits only fresh
accepted pairs. The single-key reduction wins exactly when it guesses the first winning slot. -/
theorem multiKeyVqForgeExperiment_eq_mul_single {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    Pr[multiKeyVqForgeExperiment keyGen sign verify A] = ((count + 1 : ℕ) : ℝ) *
      Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
        (fun () => multiKeyVqToSingleForger keyGen sign verify A)] := by
  ennreal_to_real using multiKeyVqForgeExperiment_mass_eq_mul_single keyGen sign verify A

/-- Use fair bits to guess one of the `count + 1` slots, padding the range to
`Probability.dyadicSize count`. A padding index returns before drawing keys or making queries.
Valid indices use the same first-win router as `multiKeyVqToSingleForger`. -/
@[expose] noncomputable def multiKeyVqToSingleDyadicForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    ProbOracleComp (forgeVqSpec M Tag) Unit := do
  let index ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex count)
  if valid : index < count + 1 then
    let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin count keyGen)
    firstWinSlotForger ⟨index, valid⟩ localKeys sign verify A
  else
    return ()

/-- The dyadic fair-coin reduction keeps any pathwise external-query budget that charges
`signCost` for signing and `verifyCost` for verification. The dyadic index draw, key setup,
and local signing use private samples, and padding indices return immediately with cost `0`. -/
theorem isCostBounded_multiKeyVqToSingleDyadicForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ}
    (keyGen : ProbComp K) (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    {A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit}
    {signCost verifyCost budget : ℕ}
    (hA : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost))) A budget) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      (multiKeyVqToSingleDyadicForger keyGen sign verify A) budget := by
  refine ProbOracleComp.isCostBounded_sample_bind fun index => ?_
  split_ifs with valid
  · exact ProbOracleComp.isCostBounded_sample_bind fun localKeys =>
      isCostBounded_firstWinSlotForger ⟨index, valid⟩ localKeys sign verify hA
  · exact .pure () budget

/-- Running the dyadic single-key reduction in the single-key verification game samples a uniform
index below `Probability.dyadicSize count`; valid indices win iff the multi-key first winner
matches that slot, and padding indices output `false`. -/
theorem eval_vqForgeExperiment_multiKeyVqToSingleDyadicForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
      (fun () => multiKeyVqToSingleDyadicForger keyGen sign verify A)).eval =
      (Probability.PMF.uniformOfFintype (Fin (Probability.dyadicSize count))).bind fun guess =>
        if valid : guess.val < count + 1 then
          (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map
            (fun winner => decide (winner = some ⟨guess.val, valid⟩))
        else
          PMF.pure false := by
  simp only [multiKeyVqToSingleDyadicForger, vqForgeExperimentWithFreshness, pmf_norm,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_sampleDyadicIndex]
  pmf_swap with guess
  by_cases valid : guess.val < count + 1
  · simp only [valid, dite_true]
    rw [← eval_vqForgeExperiment_firstWinSlotForger ⟨guess.val, valid⟩]
    simp only [vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind]
  · simp [valid, pmf_norm]

/-- The fair-coin first-win reduction has exact loss `Probability.dyadicSize count`, where
`count + 1` is the number of keys. The padded range has size between `count + 1` and
`2 * (count + 1)`. This is the probability step for the bounded-randomness variant of
[BonehShoup2023], Exercise 6.3(b), in Lean's total-reply game. -/
theorem multiKeyVqForgeExperiment_eq_mul_singleDyadic {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify A).eval true =
      (Probability.dyadicSize count : ℝ≥0∞) *
        (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
          (fun () => multiKeyVqToSingleDyadicForger keyGen sign verify A)).eval true := by
  let padded : Fin (count + 1) → Fin (Probability.dyadicSize count) :=
    Fin.castLE (Nat.succ_le_of_lt (Probability.lt_dyadicSize count))
  let μ := (multiKeyVqFirstWinExperiment keyGen sign verify A).eval
  rw [← eval_multiKeyVqFirstWinExperiment_isSome,
    eval_vqForgeExperiment_multiKeyVqToSingleDyadicForger]
  have hbody (guess : Fin (Probability.dyadicSize count)) :
      (if valid : guess.val < count + 1 then
        μ.map (fun winner => decide (winner = some ⟨guess.val, valid⟩)) else PMF.pure false) =
      μ.map (fun winner => decide (winner.map padded = some guess)) := by
    by_cases valid : guess.val < count + 1
    · simp only [valid, dite_true]
      exact congrArg (PMF.map · μ) (funext fun w => by cases w <;> simp [padded, Fin.ext_iff])
    · simp only [valid, dite_false, ← PMF.map_const μ false]
      exact congrArg (PMF.map · μ) (funext fun
        | none => rfl
        | some i => (decide_eq_false fun h =>
            valid (congrArg Fin.val (Option.some.inj h) ▸ i.isLt)).symm)
  simpa only [hbody, μ, PMF.map_comp, Function.comp_def, Option.isSome_map, Fintype.card_fin,
    ENNReal.coe_mul, ENNReal.coe_natCast, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using
    congrArg ((↑) : NNReal → ℝ≥0∞)
      (Game.succProbability_map_isSome_eq_card_mul_uniform_guess (μ.map (Option.map padded)))

/-! ### Adversary-chosen key counts -/

/-- The adversary's initial choice of a positive key count and an oracle program for that count.
The program can retain private information from the same setup that chose the count. -/
structure MultiKeyVqSetup (M Tag : Type) where
  /-- Number of keys beyond the first. The total key count is `additionalKeys + 1`. -/
  additionalKeys : ℕ
  /-- The continuation with signing and verification access at each chosen slot. -/
  forger : ProbOracleComp (forgeVqSpec (Fin (additionalKeys + 1) × M) Tag) Unit

/-- Run the adversary's setup before sampling the chosen positive number of keys. -/
@[expose] def multiKeyVqForgeExperimentWithSetup {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (setup : ProbComp (MultiKeyVqSetup M Tag)) : Experiment := do
  let choice ← setup
  multiKeyVqForgeExperiment keyGen sign verify choice.forger

/-- Sample the adversary's setup privately and route one uniformly guessed slot of the
selected continuation to the single-key challenger. -/
@[expose] def multiKeyVqToSingleForgerWithSetup {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (setup : ProbComp (MultiKeyVqSetup M Tag)) : ProbOracleComp (forgeVqSpec M Tag) Unit := do
  let choice ← ProbOracleComp.sample setup
  multiKeyVqToSingleForger keyGen sign verify choice.forger

/-- A weighted external query budget on the supported setup choices bounds the reduction.
The key-count choice and the local key draws consume private randomness. -/
theorem isCostBounded_multiKeyVqToSingleForgerWithSetup {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag]
    (keyGen : ProbComp K) (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (setup : ProbComp (MultiKeyVqSetup M Tag)) {signCost verifyCost budget : ℕ}
    (hBudget : ∀ choice ∈ setup.eval.support, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      choice.forger budget) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      (multiKeyVqToSingleForgerWithSetup keyGen sign verify setup) budget := by
  let cost : M ⊕ (M × Tag) → ℕ := Sum.elim (fun _ => signCost) (fun _ => verifyCost)
  simpa only [multiKeyVqToSingleForgerWithSetup, Nat.zero_add] using
    (ProbOracleComp.isCostBounded_sample cost setup).bind_on_support fun choice hchoice =>
      isCostBounded_multiKeyVqToSingleForger keyGen sign verify
        (hBudget choice (ProbOracleComp.support_sample setup ▸ hchoice))

/-- Finite bounded-count step of [BonehShoup2023], Exercise 6.3(b), printed pp. 246–247.
Lean answers all verification queries and credits only fresh accepted pairs. If the setup chooses
at most `maxKeys` keys on every supported outcome, the single-key loss is at most `maxKeys`. -/
theorem multiKeyVqForgeExperimentWithSetup_le_mul_single {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (setup : ProbComp (MultiKeyVqSetup M Tag)) (maxKeys : ℕ)
    (hKeys : ∀ choice ∈ setup.eval.support, choice.additionalKeys + 1 ≤ maxKeys) :
    Pr[multiKeyVqForgeExperimentWithSetup keyGen sign verify setup] ≤
      (maxKeys : ℝ) *
        Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
          (fun () => multiKeyVqToSingleForgerWithSetup keyGen sign verify setup)] := by
  let reduced := vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
    (fun () => multiKeyVqToSingleForgerWithSetup keyGen sign verify setup)
  have hLaw :
      reduced.eval =
        setup.eval.bind fun choice =>
          (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
            (fun () => multiKeyVqToSingleForger keyGen sign verify choice.forger)).eval := by
    simp only [reduced, multiKeyVqToSingleForgerWithSetup, vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind]
    exact PMF.bind_comm _ _ _
  have hmass : (multiKeyVqForgeExperimentWithSetup keyGen sign verify setup).eval true ≤
      (maxKeys : ℝ≥0∞) * reduced.eval true := by
    rw [hLaw, multiKeyVqForgeExperimentWithSetup, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun choice hchoice => ?_
    exact (multiKeyVqForgeExperiment_mass_eq_mul_single keyGen sign verify choice.forger).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hKeys choice hchoice)) zero_le)
  ennreal_to_real using hmass

end Cslib.Crypto
