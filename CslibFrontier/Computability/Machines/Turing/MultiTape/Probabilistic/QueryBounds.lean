/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# External query bounds from the machine clock

Each instruction makes at most one external request and writes at most one symbol per query
buffer. Starting from empty channels, a run of `fuel` instructions therefore makes at most
`fuel` external calls, each with a request length at most `fuel`. Private coins are sampled
independently and do not count as external requests. The bound permits arbitrarily long replies
and arbitrary state shared by the external handlers.

Moreover, because each channel's answer head starts at position `0` on query reception and moves by
at most one cell per instruction, a `fuel`-step run from `initialConfig` never inspects reply
indices at or beyond `fuel`. Replacing every reply by `reply.take fuel` in `finiteRunFrom`
therefore yields the exact same `OracleComp` program as `machine.run`. The proof combines
reply-prefix invariance of the native run with the existing finite-storage simulation.

## Main results

* `Turing.MultiTapePTM.query_bounds_runFrom`: bounds from a partial run and its initial buffers.
* `Turing.MultiTapePTM.query_bounds_runOracle`: the clock bounds calls and request lengths.
* `Turing.MultiTapePTM.finiteRunFrom_take_init`: truncating replies to the clock preserves the
  exact typed program.
* `Turing.MultiTapePTM.runOracle_eq_simulate_take`: simulating `machine.runOracle` with
  clock-truncated external replies preserves the exact `ProbOracleComp` program.
* `Turing.MultiTapePTM.isQueryBounded_ptm_runFrom`: total call count (`≤ 2 * fuel`) for
  `runFrom` with fair-coin samples and external word queries.

## References

Adapted from Computability/Machines/Turing/MultiTape/Oracle/QueryBounds.lean on the cslib
`crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the common machine.
-/

public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

variable {k : ℕ} {Symbol Control Operation Query State : Type} [DecidableEq Operation]
  {input : List Symbol}

/-- A partial run adds at most one external call per instruction. Requests fit within the
initial buffer bound plus elapsed time, regardless of the oracle's reply sizes. -/
theorem query_bounds_runFrom (machine : MultiTapePTM k Symbol Control Operation)
    (request : Operation → List Symbol → Query) (size : Query → ℕ)
    (hrequest : ∀ op word, size (request op word) ≤ word.length)
    (oracle : Query → StateT State PMF (List Symbol)) (fuel : ℕ)
    (cfg : Config k Symbol Control Operation input) (bound : ℕ)
    (hbuffers : ∀ op, (cfg.channels op).queryBuffer.length ≤ bound)
    (s s' : State) (transcript transcript' : OracleComp.Transcript
      (fun _ : Query => List Symbol)) (output : List Symbol)
    (htranscript : ∀ entry ∈ transcript, size entry.1 ≤ bound)
    (h : (output, s', transcript') ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
      (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query (request op word)) fuel cfg)
          (s, transcript)).support) :
    transcript'.length ≤ transcript.length + fuel ∧
      ∀ entry ∈ transcript', size entry.1 ≤ bound + fuel := by
  induction fuel generalizing cfg bound s transcript with
  | zero =>
    simp only [runFrom_zero, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at h
    rw [h.2.2]
    exact ⟨by simp, by simpa using htranscript⟩
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none =>
      simp only [runFrom_succ, hs, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at h
      rw [h.2.2]
      exact ⟨by simp, fun entry hentry => (htranscript entry hentry).trans (Nat.le_add_right ..)⟩
    | some control =>
      simp only [runFrom_succ, hs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbComp.eval_uniform, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff] at h
      obtain ⟨coin, _, h⟩ := h
      cases ha : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols coin with
      | step action symbol move =>
        rw [ha] at h
        obtain ⟨hcount, hsize⟩ := ih _ (bound + 1) (fun op => by
          simpa only [Config.step, List.length_append] using
            Nat.add_le_add (hbuffers op) (symbol op).length_toList_le) _ _
          (fun e he => (htranscript e he).trans (Nat.le_add_right ..)) h
        exact ⟨by lia,
          fun e he => (hsize e he).trans (by lia)⟩
      | query op next =>
        simp only [ha, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          OracleComp.withTranscript, PMF.bind_map, Function.comp_def,
          PMF.mem_support_bind_iff] at h
        obtain ⟨⟨answer, _⟩, _, h⟩ := h
        obtain ⟨hcount, hsize⟩ := ih _ bound (fun other => by
          by_cases heq : other = op <;> simp [Config.receive, heq, hbuffers]) _ _
          (fun e he => (List.mem_cons.mp he).elim
            (fun h => h ▸ (hrequest op _).trans (hbuffers op)) (htranscript e)) h
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcount,
          fun e he => (hsize e he).trans (by lia)⟩

/-- From blank channels, the same clock bounds external calls and every request length. -/
theorem query_bounds_runOracle (machine : MultiTapePTM k Symbol Control Operation)
    (fuel : ℕ) (input : List Symbol) :
    (machine.runOracle fuel input).IsQueryBounded fuel ∧
      (machine.runOracle fuel input).QueriesSatisfy fun request => request.2.length ≤ fuel := by
  have hrun (State : Type) (oracle : Operation × List Symbol → StateT State PMF (List Symbol))
      (s s' : State) (output : List Symbol)
      (transcript : OracleComp.Transcript (fun _ : Operation × List Symbol => List Symbol))
      (h : (output, s', transcript) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
          (machine.runOracle fuel input) (s, [])).support) :
      transcript.length ≤ fuel ∧ ∀ entry ∈ transcript, entry.1.2.length ≤ fuel := by
    simpa using query_bounds_runFrom machine (fun op word => (op, word))
      (fun request => request.2.length) (by intros; exact le_rfl) oracle fuel
      (machine.initialConfig input) 0 (by simp [initialConfig])
      s s' [] transcript output (by simp) h
  exact ⟨ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' output
      transcript h => (hrun State oracle s s' output transcript h).1,
    ProbOracleComp.queriesSatisfy_of_forall_mem_transcript fun State oracle s s' output
      transcript h => (hrun State oracle s s' output transcript h).2⟩

/-- Keep only the first `limit` symbols of each oracle reply, at the same head position. -/
private def truncateAnswers
    (cfg : Config k Symbol Control Operation input) (limit : ℕ) :
    Config k Symbol Control Operation input :=
  { cfg with channels := fun op =>
      { cfg.channels op with answer := (cfg.channels op).answer.take limit } }

omit [DecidableEq Operation] in
private theorem answerSymbols_truncateAnswers (cfg : Config k Symbol Control Operation input)
    (limit : ℕ) (hpos : ∀ op, (cfg.channels op).answerPos < (limit : ℤ)) :
    (truncateAnswers cfg limit).answerSymbols = cfg.answerSymbols := by
  funext op
  change (if 0 ≤ (cfg.channels op).answerPos then
      ((cfg.channels op).answer.take limit)[(cfg.channels op).answerPos.toNat]? else none) =
    (cfg.channels op).answerSymbol
  rw [Channel.answerSymbol]
  split_ifs with hnonneg
  · exact List.getElem?_take_of_lt ((Int.toNat_lt hnonneg).2 (hpos op))
  · rfl

private theorem truncateAnswers_receive (cfg : Config k Symbol Control Operation input)
    (limit : ℕ) (op : Operation) (next : Control) (answer : List Symbol) :
    truncateAnswers (cfg.receive op next answer) limit =
      (truncateAnswers cfg limit).receive op next (answer.take limit) := by
  refine Config.ext rfl ?_
  exact Function.comp_update (fun ch : Channel Symbol => { ch with answer := ch.answer.take limit })
    cfg.channels op ⟨[], answer, 0⟩

/-- The remaining clock only lets the native run read the retained answer prefixes. -/
private theorem runFrom_truncateAnswers {spec : OracleSpec.{0, 0} Query}
    (machine : MultiTapePTM k Symbol Control Operation) (coin : OracleComp spec Bool)
    (query : Operation → List Symbol → OracleComp spec (List Symbol)) (fuel limit : ℕ)
    (cfg : Config k Symbol Control Operation input) (hfuel : fuel ≤ limit)
    (hpos : ∀ op, (cfg.channels op).answerPos + (fuel : ℤ) ≤ (limit : ℤ)) :
    machine.runFrom coin (fun op word => List.take limit <$> query op word) fuel
        (truncateAnswers cfg limit) = machine.runFrom coin query fuel cfg := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    have htapes : (truncateAnswers cfg limit).tapes = cfg.tapes := rfl
    simp only [runFrom_succ, htapes]
    cases cfg.tapes.state with
    | none => rfl
    | some state =>
      have hans := answerSymbols_truncateAnswers cfg limit fun op => by
        have := hpos op
        lia
      simp only [hans]
      congr 1 with bit : 1
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          bit with
      | step action symbol move =>
        refine ih (cfg.step action symbol move) (by lia) fun op => ?_
        have : ((move op : SignType) : ℤ) ≤ 1 := by cases move op <;> decide
        have := hpos op
        simp only [Config.step]
        lia
      | query op next =>
        simp only [show ((truncateAnswers cfg limit).channels op).queryBuffer =
          (cfg.channels op).queryBuffer from rfl, bind_map_left, ← truncateAnswers_receive]
        congr 1 with answer : 1
        refine ih (cfg.receive op next answer) (by lia) fun other => ?_
        have := hpos other
        simp only [Config.receive, Function.update_apply]
        split_ifs <;> lia

/-- Over `fuel` steps from blank initial storage, truncating every oracle reply to `fuel` symbols
preserves the exact typed `OracleComp` program. -/
theorem finiteRunFrom_take_init {spec : OracleSpec.{0, 0} Query}
    (machine : MultiTapePTM k Symbol Control Operation)
    (coin : OracleComp spec Bool)
    (query : Operation → List Symbol → OracleComp spec (List Symbol)) (fuel : ℕ)
    (input : List Symbol) :
    machine.finiteRunFrom (fun choices => choices <$> coin)
        (fun op word => List.take fuel <$> query op word) fuel
        (FiniteConfig.init machine.initial input) =
      machine.run coin query fuel input := by
  have hblank : truncateAnswers (machine.initialConfig input) fuel =
      machine.initialConfig input := by
    refine Config.ext rfl (funext fun _ => ?_)
    change (⟨[], ([] : List Symbol).take fuel, 0⟩ : Channel Symbol) = ⟨[], [], 0⟩
    rw [List.take_nil]
  refine (MultiTapeMachine.finiteRunFrom_init machine _ _ fuel input).trans ?_
  change machine.runFrom coin (fun op word => List.take fuel <$> query op word) fuel
      (machine.initialConfig input) = machine.run coin query fuel input
  simpa only [hblank, run] using runFrom_truncateAnswers machine coin query fuel fuel
    (machine.initialConfig input) le_rfl (fun _ => by simp [initialConfig])

/-- Specializing `finiteRunFrom_take_init` to `runOracle`: truncating every external reply to
`fuel` symbols preserves the exact `ProbOracleComp` program. -/
theorem finiteRunFrom_take_runOracle (machine : MultiTapePTM k Symbol Control Operation)
    (fuel : ℕ) (input : List Symbol) :
    machine.finiteRunFrom
        (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => List.take fuel <$> ProbOracleComp.query (op, word)) fuel
        (FiniteConfig.init machine.initial input) =
      machine.runOracle fuel input :=
  finiteRunFrom_take_init machine _ _ fuel input

/-- Truncating every external reply to `fuel` symbols via `ProbOracleComp.simulate` leaves
`machine.runOracle fuel input` unchanged. -/
theorem runOracle_eq_simulate_take (machine : MultiTapePTM k Symbol Control Operation)
    (fuel : ℕ) (input : List Symbol) :
    machine.runOracle fuel input =
      ProbOracleComp.simulate (fun cw => List.take fuel <$> ProbOracleComp.query cw)
        (machine.runOracle fuel input) := by
  have htake :
      machine.runOracle fuel input =
        MultiTapeMachine.run machine
          (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op word => List.take fuel <$> ProbOracleComp.query (op, word)) fuel input :=
    (finiteRunFrom_take_runOracle machine fuel input).symm.trans
      (MultiTapeMachine.finiteRunFrom_init machine _ _ fuel input)
  conv_rhs =>
    simp only [runOracle, MultiTapePTM.run, MultiTapePTM.runFrom, MultiTapePTM.runConfigFrom,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, OracleComp.interpret_map,
      MultiTapeMachine.interpret_runConfigFrom]
  have hsample :
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun n =>
            ProbOracleComp.sample (spec := fun _ : Operation × List Symbol => List Symbol)
              (ProbComp.unifFin n))
          (fun cw =>
            List.take fuel <$> ProbOracleComp.query
              (spec := fun _ : Operation × List Symbol => List Symbol) cw))
        (ProbOracleComp.sample (spec := fun _ : Operation × List Symbol => List Symbol)
          (ProbComp.uniform Bool)) =
      ProbOracleComp.sample (spec := fun _ : Operation × List Symbol => List Symbol)
        (ProbComp.uniform Bool) := by
    rw [← OracleComp.substitute_eq_interpret]
    exact ProbOracleComp.simulate_sample _ _
  have hquery : ∀ (oracle : Operation) (word : List Symbol),
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun n =>
            ProbOracleComp.sample (spec := fun _ : Operation × List Symbol => List Symbol)
              (ProbComp.unifFin n))
          (fun cw =>
            List.take fuel <$> ProbOracleComp.query
              (spec := fun _ : Operation × List Symbol => List Symbol) cw))
        (ProbOracleComp.query (spec := fun _ : Operation × List Symbol => List Symbol)
          (oracle, word)) =
      List.take fuel <$> ProbOracleComp.query
        (spec := fun _ : Operation × List Symbol => List Symbol) (oracle, word) :=
    fun oracle word => by
      rw [← OracleComp.substitute_eq_interpret]
      exact ProbOracleComp.simulate_query _ (oracle, word)
  simp only [hsample, hquery]
  exact htake

/-- A `fuel`-step `MultiTapePTM.runFrom` computation with fair-coin samples and external word
queries makes at most `2 * fuel` total calls (samples plus external queries). -/
theorem isQueryBounded_ptm_runFrom {k : ℕ} {Control Op : Type} [DecidableEq Op]
    (M : MultiTapePTM k Bool Control Op) {inp : List Bool} (fuel : ℕ)
    (cfg : MultiTapeMachine.Config k Bool Control Op inp) :
    OracleComp.IsQueryBounded (M.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op w => ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
      fuel cfg) (2 * fuel) := by
  induction fuel generalizing cfg with
  | zero =>
    rw [runFrom_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ f ih =>
    rw [runFrom_succ]
    cases cfg.tapes.state with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some ctrl =>
      have hsamp : OracleComp.IsQueryBounded
          (ProbOracleComp.sample (spec := fun _ : Op × List Bool => List Bool)
            (ProbComp.uniform Bool)) 1 := by
        rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret]
        exact (ProbComp.isQueryBounded_uniform Bool).interpret fun _ =>
          OracleComp.IsCostBounded.query _
      refine (hsamp.bind (m := 1 + 2 * f) fun coin => ?_).mono (by omega)
      cases M.tr ctrl cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
      | step _ _ _ => exact (ih _).mono (by omega)
      | query _ _ => exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind
          fun _ => ih _).mono (by omega)

end Turing.MultiTapePTM
