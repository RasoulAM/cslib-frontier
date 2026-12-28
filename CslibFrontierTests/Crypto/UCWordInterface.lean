/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordExecCut
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Crypto.Protocols.UC.WordInterfaceConcrete
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Tests for `UC.WordInterface`

Non-degenerate witnesses for `CslibFrontier.Crypto.Protocols.UC.WordInterface`:

1. `hfit` cannot be dropped: for `WordInterface.net` on `Unit / List Bool` with `encBits` and an
   oracle returning `[true, true, true]`, lowering with `limit = 2` truncates the reply and
   disagrees with the typed run, while `limit = 3` satisfies `hfit` and matches via
   `ProbOracleComp.runWith_lowerWith`.
2. `WordInterface.protocol` sum routing (`protocolSpec 2 Bool Bool Unit Bool`): queries on the
   party port and network port resolve to channels `.inl ()` and `.inr ()` respectively,
   `encodeOracle_sum` splits the sum handler across channels, `encodeOracle_eq_functionOracle`
   matches `toOracleCodec.functionOracle` on canonical requests while differing off-image, and
   `runWith_lowerWith` equates the lowered and typed joint laws against a stateful counter oracle
   with private coin sampling.
3. `WordPort.party` (`n = 2`), `WordPort.sum`, and `WordInterface.exec`: distinct party indices
   stay distinct under `WordPort.party`, round-trip cleanly, `WordInterface.exec` routes
   `execSpec 2 Bool Bool (Bool ⊕ Unit) (Bool ⊕ Bool)`, and
   `WordInterface.isOraclePPTOn_lowerWith_query` certifies a non-constant party query map.
4. Canonical-request normalizer (`WordInterface.normalizeRequests`): on a two-query word program
   issuing an off-image party request followed by a state-observing net request,
   `toOracleCodec.functionOracle` without normalization skips the first call (leaving state `0` for
   the net call) and ends in `([], [false])` at state `10`, whereas `encodeOracle` and
   `toOracleCodec.functionOracle` composed with `normalizeRequests` agree on
   `([true, false], [true])` and final state `11`; normalized programs issue only canonical
   requests, preserve query budgets, fix lowered programs, and preserve strict `IsOraclePPTOn` on a
   concrete off-image word adversary.
5. Concrete truncation tail bounds and UC word-lowering sharpness (`UC.WordInterfaceConcrete`):
   invariant-guarded `1 / 4` tail overflow bounds with a bad-state `= 1` overflow counterexample,
   non-reflexive `wordProgramGame` normalization transfers (`advantage = 1 / 4` witness),
   concrete `ucWordGame` / `ucWordRunGame` transfers at non-empty corruption `C = {0}`, and
   concrete `1`-query sharpness refutations (`1` vs `0` success probabilities at `limit ≤ L` and
   `limit = 0`).
-/

namespace CslibFrontierTests.Crypto.UCWordInterface

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

private def unitDecoder : Decoder encUnit where
  decode _ := ()
  decode_enc _ := rfl
  computable :=
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree

private def bitsPort : WordPort Unit (List Bool) where
  query := encUnit
  queryDecoder := unitDecoder
  reply := encBits
  replyDecoder := Decoder.bits

private def boolPort : WordPort Bool Bool where
  query := encBool
  queryDecoder := Decoder.bool
  reply := encBool
  replyDecoder := Decoder.bool

private def unitBoolPort : WordPort Unit Bool where
  query := encUnit
  queryDecoder := unitDecoder
  reply := encBool
  replyDecoder := Decoder.bool

section TruncationWitness

private def tripleInterface : WordInterface (netSpec Unit (List Bool)) :=
  WordInterface.net bitsPort

private noncomputable def tripleOracle : (q : Unit) → StateT Unit PMF (List Bool)
  | (), s => PMF.pure ([true, true, true], s)

/-- Lowering with `limit = 2` strictly changes the joint law of `query ()` against `tripleOracle`,
showing the `hfit` hypothesis of `ProbOracleComp.runWith_lowerWith` cannot be dropped. -/
theorem runWith_lowerWith_truncation_ne :
    ProbOracleComp.runWith (tripleInterface.encodeOracle tripleOracle)
        ((ProbOracleComp.query () : ProbOracleComp (netSpec Unit (List Bool)) (List Bool)).lowerWith
          tripleInterface 2) () ≠
      ProbOracleComp.runWith tripleOracle
        (ProbOracleComp.query () : ProbOracleComp (netSpec Unit (List Bool)) (List Bool)) () := by
  intro h
  have hval := congrArg (fun p => p ([true, true, true], ())) h
  have hlhs :
      ProbOracleComp.runWith (tripleInterface.encodeOracle tripleOracle)
          ((ProbOracleComp.query () :
            ProbOracleComp (netSpec Unit (List Bool)) (List Bool)).lowerWith tripleInterface 2) ()
          ([true, true, true], ()) = 0 := by
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      tripleInterface.encodeOracle_apply, tripleInterface.decodeQuery_request]
    simp only [tripleOracle, PMF.pure_map, Prod.map_apply, id_eq]
    have hdec :
        tripleInterface.decodeReply ()
            (List.take 2 (tripleInterface.reply () [true, true, true])) = [true, true] := rfl
    rw [hdec, PMF.pure_apply]
    simp
  have hrhs :
      ProbOracleComp.runWith tripleOracle
          (ProbOracleComp.query () : ProbOracleComp (netSpec Unit (List Bool)) (List Bool)) ()
          ([true, true, true], ()) = 1 := by
    rw [ProbOracleComp.runWith_query]
    simp [tripleOracle]
  rw [hlhs, hrhs] at hval
  exact zero_ne_one hval

/-- With `limit = 3`, every reply of `tripleOracle` fits in `limit` bits and
`ProbOracleComp.runWith_lowerWith` equates the lowered and typed runs. -/
theorem runWith_lowerWith_limit_three :
    ProbOracleComp.runWith (tripleInterface.encodeOracle tripleOracle)
        ((ProbOracleComp.query () : ProbOracleComp (netSpec Unit (List Bool)) (List Bool)).lowerWith
          tripleInterface 3) () =
      ProbOracleComp.runWith tripleOracle
        (ProbOracleComp.query () : ProbOracleComp (netSpec Unit (List Bool)) (List Bool)) () := by
  refine ProbOracleComp.runWith_lowerWith tripleInterface tripleOracle ?_ _ ()
  intro q s x hx
  simp only [tripleOracle, PMF.support_pure, Set.mem_singleton_iff] at hx
  rcases hx with rfl
  simp [tripleInterface, WordInterface.net, bitsPort, encBits_apply]

end TruncationWitness

section ProtocolWitness

private def protoInterface : WordInterface (protocolSpec 2 Bool Bool Unit Bool) :=
  WordInterface.protocol (WordPort.party (n := 2) boolPort) unitBoolPort

theorem protoInterface_channel_party_zero :
    protoInterface.channel (Sum.inl ((0 : Fin 2), true)) = Sum.inl () := rfl

theorem protoInterface_channel_party_one :
    protoInterface.channel (Sum.inl ((1 : Fin 2), false)) = Sum.inl () := rfl

theorem protoInterface_channel_net :
    protoInterface.channel (Sum.inr ()) = Sum.inr () := rfl

private noncomputable def counterPartyOracle :
    (q : Fin 2 × Bool) → StateT ℕ PMF (partySpec 2 Bool Bool q)
  | (i, b), k => PMF.pure (some (b ^^ (i == 1) ^^ decide (k % 2 = 1)), k + 1)

private noncomputable def counterNetOracle :
    (q : Unit) → StateT ℕ PMF (netSpec Unit Bool q)
  | (), k => PMF.pure (decide (0 < k), k + 10)

private noncomputable abbrev counterOracle :
    (q : (Fin 2 × Bool) ⊕ Unit) → StateT ℕ PMF (protocolSpec 2 Bool Bool Unit Bool q) :=
  OracleComp.sumHandler counterPartyOracle counterNetOracle

private def protoProgram :
    ProbOracleComp (protocolSpec 2 Bool Bool Unit Bool) (Option Bool × Bool) := do
  let r₁ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), true))
  let r₂ ← ProbOracleComp.query (Sum.inr ())
  return (r₁, r₂)

private theorem counterOracle_reply_length_le :
    ∀ (q : (Fin 2 × Bool) ⊕ Unit) (k : ℕ)
      (x : protocolSpec 2 Bool Bool Unit Bool q × ℕ),
      x ∈ (counterOracle q k).support → (protoInterface.reply q x.1).length ≤ 2 := by
  rintro (⟨i, b⟩ | ⟨⟩) k ⟨r, k'⟩ hx
  · simp only [counterOracle, OracleComp.sumHandler, counterPartyOracle,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    simp [protoInterface, WordInterface.sum, WordInterface.net, WordPort.party, boolPort]
  · simp only [counterOracle, OracleComp.sumHandler, counterNetOracle,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    simp [protoInterface, WordInterface.sum, WordInterface.net, unitBoolPort]

/-- `encodeOracle_sum` splits `protoInterface.encodeOracle` across the party and net channels. -/
theorem protoInterface_encodeOracle_sum :
    protoInterface.encodeOracle counterOracle =
      fun cw => Sum.elim
        (fun c₁ => (WordInterface.net (WordPort.party (n := 2) boolPort)).encodeOracle
          counterPartyOracle (c₁, cw.2))
        (fun c₂ => (WordInterface.net unitBoolPort).encodeOracle counterNetOracle (c₂, cw.2))
        cw.1 :=
  WordInterface.encodeOracle_sum _ _ counterPartyOracle counterNetOracle

/-- On canonical requests `toOracleCodec.functionOracle` agrees with `encodeOracle`, whereas on an
off-image request (here `[]` on the party channel, which decodes to `(0, false)` whose canonical
encoding is `[false, false]`) `toOracleCodec.functionOracle` returns `[]` without calling the
oracle, while `encodeOracle` normalizes to `[false, false]` and delegates to
`toOracleCodec.functionOracle`, calling `counterOracle` once on `(0, false)`. -/
theorem protoInterface_functionOracle_offImage_ne :
    protoInterface.toOracleCodec.functionOracle counterOracle (Sum.inl (), []) 0 ≠
      protoInterface.encodeOracle counterOracle (Sum.inl (), []) 0 := by
  have hdec :
      protoInterface.toOracleCodec.decodeQuery (Sum.inl (), []) = none := by
    decide
  have hword :
      protoInterface.toOracleCodec.functionOracle counterOracle (Sum.inl (), []) 0 =
        PMF.pure ([], 0) := by
    rw [OracleCodec.functionOracle_of_decodeQuery_eq_none (c := protoInterface.toOracleCodec)
      counterOracle hdec]
    rfl
  have hdecq : protoInterface.decodeQuery (Sum.inl ()) [] = Sum.inl ((0 : Fin 2), false) := rfl
  have henc :
      protoInterface.encodeOracle counterOracle (Sum.inl (), []) 0 =
        PMF.pure ([true, false], 1) := by
    rw [protoInterface.encodeOracle_apply counterOracle (Sum.inl ()) [] 0, hdecq]
    simp [counterOracle, OracleComp.sumHandler, counterPartyOracle, protoInterface,
      WordInterface.sum, WordInterface.net, WordPort.party, boolPort]
  intro h
  rw [hword, henc] at h
  have hval := congrArg (fun p => p ([], 0)) h
  simp only [PMF.pure_apply, Prod.mk.injEq] at hval
  simp at hval

/-- Lowering `protoProgram` with `limit = 2` matches the typed run against the stateful
`counterOracle` and reaches the non-trivial final counter state `11`. -/
theorem runWith_lowerWith_protoProgram :
    ProbOracleComp.runWith (protoInterface.encodeOracle counterOracle)
        (protoProgram.lowerWith protoInterface 2) 0 =
      PMF.pure ((some false, true), 11) := by
  rw [ProbOracleComp.runWith_lowerWith protoInterface counterOracle counterOracle_reply_length_le]
  rw [protoProgram, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [counterOracle, OracleComp.sumHandler, counterPartyOracle, counterNetOracle,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  rfl

end ProtocolWitness

section PartyAndExecWitness

private def partyTwoPort : WordPort (Fin 2 × Bool) (Option Bool) :=
  WordPort.party (n := 2) boolPort

theorem partyTwoPort_distinct_parties :
    partyTwoPort.query ((0 : Fin 2), true) ≠ partyTwoPort.query ((1 : Fin 2), true) := by
  decide

theorem partyTwoPort_roundtrip_one :
    partyTwoPort.queryDecoder.decode (partyTwoPort.query ((1 : Fin 2), true)) =
      ((1 : Fin 2), true) :=
  partyTwoPort.queryDecoder.decode_enc _

/-- Non-constant party/net query map driven by `Bool × Bool`, varying both the channel and
party index, certified uniform strict oracle PPT by `WordInterface.isOraclePPTOn_lowerWith_query`.
-/
theorem protoInterface_isOraclePPTOn_partyQuery :
    IsOraclePPTOn (encProd encBool encBool) encBits
      (fun a : Bool × Bool =>
        let q : (Fin 2 × Bool) ⊕ Unit :=
          if a.1 then Sum.inl (⟨if a.2 then 1 else 0, by split_ifs <;> decide⟩, a.2)
          else Sum.inr ()
        protoInterface.reply q <$>
          ProbOracleComp.lowerWith protoInterface 2 (ProbOracleComp.query q)) := by
  let q : Bool × Bool → (Fin 2 × Bool) ⊕ Unit :=
    fun a =>
      if a.1 then Sum.inl (⟨if a.2 then 1 else 0, by split_ifs <;> decide⟩, a.2)
      else Sum.inr ()
  have hchannel :
      ComputableInPolyTime (fun a => protoInterface.channel (q a))
        (encProd encBool encBool) (encFinite protoInterface.Channel) :=
    ComputableInPolyTime.of_finite _
  have hrequest :
      ComputableInPolyTime (fun a => protoInterface.request (q a))
        (encProd encBool encBool) encBits :=
    ComputableInPolyTime.of_finite _
  have hlimit :
      ComputableInPolyTime (fun _ : Bool × Bool => 2) (encProd encBool encBool) encUnary :=
    ComputableInPolyTime.const 2
  exact protoInterface.isOraclePPTOn_lowerWith_query hchannel hrequest hlimit

private def execInterface : WordInterface (execSpec 2 Bool Bool (Bool ⊕ Unit) (Bool ⊕ Bool)) :=
  WordInterface.exec partyTwoPort (WordPort.sum boolPort unitBoolPort)

theorem execInterface_channel_adv :
    execInterface.channel (Sum.inr (Sum.inl false)) = Sum.inr () := rfl

private noncomputable def coinExecOracle :
    (q : (Fin 2 × Bool) ⊕ (Bool ⊕ Unit)) →
      StateT ℕ PMF (execSpec 2 Bool Bool (Bool ⊕ Unit) (Bool ⊕ Bool) q)
  | Sum.inl (i, b), k => PMF.pure (some (b ^^ (i == 0)), k + 1)
  | Sum.inr (Sum.inl b), k => PMF.pure (Sum.inl (!b), k + 2)
  | Sum.inr (Sum.inr ()), k => PMF.pure (Sum.inr (decide (0 < k)), k + 3)

private def execProgram :
    ProbOracleComp (execSpec 2 Bool Bool (Bool ⊕ Unit) (Bool ⊕ Bool)) (Option Bool × Bool) := do
  let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let r₁ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), decide (c = 0)))
  let r₂ ← ProbOracleComp.query (Sum.inr (Sum.inr ()))
  match r₂ with
  | Sum.inl b => return (r₁, b)
  | Sum.inr b => return (r₁, b)

theorem runWith_lowerWith_execProgram :
    ProbOracleComp.runWith (execInterface.encodeOracle coinExecOracle)
        (execProgram.lowerWith execInterface 3) 0 =
      ProbOracleComp.runWith coinExecOracle execProgram 0 := by
  refine ProbOracleComp.runWith_lowerWith execInterface coinExecOracle ?_ _ 0
  rintro (⟨i, b⟩ | b | ⟨⟩) k ⟨r, k'⟩ hx <;>
  · simp only [coinExecOracle, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    simp [execInterface, WordInterface.sum, WordInterface.net, partyTwoPort, WordPort.party,
      WordPort.sum, boolPort, unitBoolPort]

end PartyAndExecWitness

section NormalizeRequestsWitness

private def offImageProg :
    FunctionOracleComp protoInterface.Channel (List Bool × List Bool) := do
  let r₁ ← ProbOracleComp.query
    (spec := fun _ : protoInterface.Channel × List Bool => List Bool) (Sum.inl (), [])
  let r₂ ← ProbOracleComp.query
    (spec := fun _ : protoInterface.Channel × List Bool => List Bool) (Sum.inr (), [])
  return (r₁, r₂)

private theorem protoInterface_net_functionOracle_eq_encode (k : ℕ) :
    protoInterface.toOracleCodec.functionOracle counterOracle (Sum.inr (), []) k =
      protoInterface.encodeOracle counterOracle (Sum.inr (), []) k :=
  congrFun (protoInterface.encodeOracle_eq_functionOracle counterOracle (Sum.inr ())).symm k

/-- Without normalization, the strict `toOracleCodec.functionOracle` ignores the off-image party
request `(Sum.inl (), [])` without mutating state, so the subsequent net call sees `k = 0` and
returns `[false]` with final state `10`. -/
theorem protoInterface_functionOracle_offImageProg_eval :
    ProbOracleComp.runWith (protoInterface.toOracleCodec.functionOracle counterOracle)
        offImageProg 0 =
      PMF.pure (([], [false]), 10) := by
  have hdec : protoInterface.toOracleCodec.decodeQuery (Sum.inl (), []) = none := by decide
  have hword₁ :
      protoInterface.toOracleCodec.functionOracle counterOracle (Sum.inl (), []) 0 =
        PMF.pure ([], 0) := by
    rw [OracleCodec.functionOracle_of_decodeQuery_eq_none (c := protoInterface.toOracleCodec)
      counterOracle hdec]
    rfl
  have hword₂ :
      protoInterface.toOracleCodec.functionOracle counterOracle (Sum.inr (), []) 0 =
        PMF.pure ([false], 10) := by
    rw [protoInterface_net_functionOracle_eq_encode,
      protoInterface.encodeOracle_apply counterOracle (Sum.inr ()) [] 0]
    have hdecq : protoInterface.decodeQuery (Sum.inr ()) [] = Sum.inr () := rfl
    rw [hdecq]
    simp [counterOracle, OracleComp.sumHandler, counterNetOracle, protoInterface,
      WordInterface.sum, WordInterface.net, unitBoolPort]
  rw [offImageProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hword₁,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hword₂,
    PMF.pure_bind, ProbOracleComp.runWith_pure]

/-- Against `encodeOracle`, the off-image party request `(Sum.inl (), [])` is normalized to
`(0, false)`, returning `[true, false]` and incrementing the counter to `1`, so the net call
observes `0 < 1` and returns `[true]` with final state `11`. -/
theorem protoInterface_encodeOracle_offImageProg_eval :
    ProbOracleComp.runWith (protoInterface.encodeOracle counterOracle) offImageProg 0 =
      PMF.pure (([true, false], [true]), 11) := by
  have henc₁ :
      protoInterface.encodeOracle counterOracle (Sum.inl (), []) 0 =
        PMF.pure ([true, false], 1) := by
    rw [protoInterface.encodeOracle_apply counterOracle (Sum.inl ()) [] 0]
    have hdecq : protoInterface.decodeQuery (Sum.inl ()) [] = Sum.inl ((0 : Fin 2), false) := rfl
    rw [hdecq]
    simp [counterOracle, OracleComp.sumHandler, counterPartyOracle, protoInterface,
      WordInterface.sum, WordInterface.net, WordPort.party, boolPort]
  have henc₂ :
      protoInterface.encodeOracle counterOracle (Sum.inr (), []) 1 =
        PMF.pure ([true], 11) := by
    rw [protoInterface.encodeOracle_apply counterOracle (Sum.inr ()) [] 1]
    have hdecq : protoInterface.decodeQuery (Sum.inr ()) [] = Sum.inr () := rfl
    rw [hdecq]
    simp [counterOracle, OracleComp.sumHandler, counterNetOracle, protoInterface,
      WordInterface.sum, WordInterface.net, unitBoolPort]
  rw [offImageProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, henc₁,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, henc₂,
    PMF.pure_bind, ProbOracleComp.runWith_pure]

/-- Composing `offImageProg` with `WordInterface.normalizeRequests` makes
`toOracleCodec.functionOracle` (which leaves oracle state unchanged on off-image requests) reproduce
the exact joint output and state `(([true, false], [true]), 11)` of `encodeOracle`. -/
theorem protoInterface_functionOracle_normalizeRequests_offImageProg_eval :
    ProbOracleComp.runWith (protoInterface.toOracleCodec.functionOracle counterOracle)
        (protoInterface.normalizeRequests offImageProg) 0 =
      PMF.pure (([true, false], [true]), 11) := by
  rw [← protoInterface.runWith_encodeOracle_eq_functionOracle_normalizeRequests counterOracle
    offImageProg 0]
  exact protoInterface_encodeOracle_offImageProg_eval

theorem protoInterface_normalizeRequests_offImageProg_queriesSatisfy :
    (protoInterface.normalizeRequests offImageProg).QueriesSatisfy
      (fun cw => ∃ q, cw = (protoInterface.channel q, protoInterface.request q)) :=
  protoInterface.queriesSatisfy_normalizeRequests offImageProg

theorem protoInterface_normalizeRequests_offImageProg_idempotent :
    protoInterface.normalizeRequests (protoInterface.normalizeRequests offImageProg) =
      protoInterface.normalizeRequests offImageProg := by
  simp

theorem protoInterface_normalizeRequests_offImageProg_isQueryBounded :
    (protoInterface.normalizeRequests offImageProg).IsQueryBounded 2 := by
  refine protoInterface.isQueryBounded_normalizeRequests ?_
  have h1 : (ProbOracleComp.query (spec := fun _ : protoInterface.Channel × List Bool => List Bool)
      (Sum.inl (), [])).IsQueryBounded 1 :=
    ProbOracleComp.IsQueryBounded.query _
  have h2 : ∀ r₁ : List Bool,
      (do
        let r₂ ← ProbOracleComp.query
          (spec := fun _ : protoInterface.Channel × List Bool => List Bool) (Sum.inr (), [])
        return (r₁, r₂)).IsQueryBounded 1 := fun r₁ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun r₂ =>
      OracleComp.IsCostBounded.pure (r₁, r₂) 0
  simpa only [offImageProg] using h1.bind h2

theorem protoInterface_normalizeRequests_lowerWith_protoProgram :
    protoInterface.normalizeRequests (protoProgram.lowerWith protoInterface 2) =
      protoProgram.lowerWith protoInterface 2 := by
  simp

/-- `WordInterface.isOraclePPTOn_normalizeRequests` preserves strict uniform oracle PPT on a
concrete adversary issuing off-image party queries (`[]` and `[true]`) without needing an external
reply-length hypothesis. -/
theorem protoInterface_isOraclePPTOn_normalizeRequests_offImage :
    IsOraclePPTOn encBool encBits
      (fun b : Bool =>
        protoInterface.normalizeRequests
          (List.take 2 <$>
            ProbOracleComp.query (spec := fun _ : protoInterface.Channel × List Bool => List Bool)
              (Sum.inl (), if b then [] else [true]))) := by
  refine protoInterface.isOraclePPTOn_normalizeRequests ?_
  exact IsOraclePPTOn.query_take (op := (Sum.inl () : protoInterface.Channel))
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.const 2)

/-- Bare `simp` exercises all five structural `@[simp]` rules (`normalizeRequests_bind`,
`normalizeRequests_sample`, `normalizeRequests_map`, `normalizeRequests_query`, and
`normalizeRequests_pure`) symbolically over an arbitrary `WordInterface`. -/
example {ι : Type} {E : ι → Type} (I : WordInterface E) (c : I.Channel) (w : List Bool) :
    I.normalizeRequests
        (do
          let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
          let r ← List.length <$>
            ProbOracleComp.query (spec := fun _ : I.Channel × List Bool => List Bool) (c, b :: w)
          pure r) =
      (do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let r ← List.length <$>
          ProbOracleComp.query (spec := fun _ : I.Channel × List Bool => List Bool)
            (c, I.requestNormalize c (b :: w))
        pure r) := by
  simp

end NormalizeRequestsWitness

section ConcreteWordInterfaceTests

open Cslib.Crypto
open scoped ENNReal NNReal

private noncomputable def quarterCoinOracle : (q : Unit) → StateT PUnit PMF (List Bool)
  | (), s => do
    let c ← ProbComp.eval (ProbComp.unifFin 3)
    pure (if c = 0 then [true, true, true] else [false], s)

private noncomputable def constFalseOracle : (q : Unit) → StateT PUnit PMF (List Bool)
  | (), s => PMF.pure ([false], s)

private noncomputable def invOverflowOracle : (q : Unit) → StateT Bool PMF (List Bool)
  | (), false => do
    let c ← ProbComp.eval (ProbComp.unifFin 3)
    pure (if c = 0 then [true, true, true] else [false], false)
  | (), true => PMF.pure ([true, true, true], true)

private def mixedCoinQueryProg : ProbOracleComp (netSpec Unit (List Bool)) Bool := do
  let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let r ← ProbOracleComp.query ()
  return decide (c = 0) ^^ decide (r.length = 3)

private theorem closeTo_unifFin3_branch {α : Type} (a b : α) :
    CloseTo ((ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        PMF.pure (if c = 0 then a else b))
      (PMF.pure b) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  intro E
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Fin.sum_univ_four]
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h30 : ((3 : Fin 4) = 0) = False := by decide
  simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Fin.isValue, ↓reduceIte, h10, h20, h30, PMF.toOuterMeasure_pure_apply]
  have h31 : ((3 + 1 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  have hquarter : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ := by simp [one_div, ENNReal.coe_inv]
  rw [h31, hquarter]
  by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;> simp only [ha, hb, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add, zero_le]
  · calc (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
        = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      _ ≤ 1 + (4 : ℝ≥0∞)⁻¹ := le_self_add
  · exact le_rfl
  · calc (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
        ≤ (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := le_self_add
      _ = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      _ ≤ 1 + (4 : ℝ≥0∞)⁻¹ := le_self_add

private theorem unifFin3_overflow_tail {α : Type} (p : α → Prop) (a b : α) (hb : ¬ p b) :
    ((ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        PMF.pure (if c = 0 then a else b)).toOuterMeasure {x | p x} ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Fin.sum_univ_four]
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h30 : ((3 : Fin 4) = 0) = False := by decide
  simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Fin.isValue, ↓reduceIte, h10, h20, h30, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hb,
    mul_zero, add_zero]
  by_cases ha : p a
  · simp [ha, one_div, ENNReal.coe_inv]
  · simp [ha]

private theorem invOverflowOracle_preserves (q : Unit) (s : Bool) (hs : s = false)
    (x : List Bool × Bool) (hx : x ∈ (invOverflowOracle q s).support) : x.2 = false := by
  subst hs
  rcases q with ⟨⟩
  change x ∈ ((ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
    PMF.pure (if c = 0 then [true, true, true] else [false], false)).support at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨_, _, hc⟩ := hx
  exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2

private theorem invOverflowOracle_tail (q : Unit) (s : Bool) (hs : s = false) :
    (invOverflowOracle q s).toOuterMeasure
        {x | 2 < (tripleInterface.reply q x.1).length} ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  subst hs
  rcases q with ⟨⟩
  have hfun : (invOverflowOracle () false) = (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
      PMF.pure (if c = 0 then ([true, true, true], false) else ([false], false)) := by
    refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
    split_ifs <;> rfl
  rw [hfun]
  exact unifFin3_overflow_tail _ ([true, true, true], false) ([false], false) (by
    simp [tripleInterface, WordInterface.net, bitsPort])

/-- Invariant-guarded `1 / 4` truncation tail bound on `invOverflowOracle` (`s = false`), paired
with explicit evaluation showing the unreachable state `s = true` overflows with mass `1` (so the
state invariant cannot be dropped). -/
example :
    ((invOverflowOracle () true).toOuterMeasure
        {x | 2 < (tripleInterface.reply () x.1).length} = 1) ∧
      CloseTo (ProbOracleComp.runWith invOverflowOracle mixedCoinQueryProg false)
        (ProbOracleComp.runWith (tripleInterface.encodeOracle invOverflowOracle)
          (mixedCoinQueryProg.lowerWith tripleInterface 2) false)
        (1 * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
      Game.IndistinguishableWithin
        (typedOracleGame (fun _ => invOverflowOracle) (fun _ => PMF.pure false) [])
        (wordInterfaceLoweredGame tripleInterface
          (fun _ => tripleInterface.toOracleCodec.functionOracle invOverflowOracle)
          (fun _ => PMF.pure false) (fun _ => 2) [])
        Game.WithinQueries (fun _ q => q * (1 / 4 : ℝ≥0)) := by
  have hq : mixedCoinQueryProg.IsQueryBounded 1 := by
    unfold mixedCoinQueryProg
    simpa using (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 1)).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query ()).bind fun _ => .pure _ 0
  have hbad : (invOverflowOracle () true).toOuterMeasure
      {x | 2 < (tripleInterface.reply () x.1).length} = 1 := by
    simp [invOverflowOracle, tripleInterface, WordInterface.net, bitsPort]
  have hclose : CloseTo (ProbOracleComp.runWith invOverflowOracle mixedCoinQueryProg false)
      (ProbOracleComp.runWith (tripleInterface.encodeOracle invOverflowOracle)
        (mixedCoinQueryProg.lowerWith tripleInterface 2) false)
      (1 * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
    simpa only [Nat.cast_one] using
      ProbOracleComp.closeTo_runWith_lowerWith_of_inv tripleInterface 2
        invOverflowOracle (fun s => s = false) invOverflowOracle_preserves
        invOverflowOracle_tail hq (s := false) rfl
  have hinit : ∀ (_ : ℕ), ∀ s ∈ (PMF.pure false).support, s = false := fun _ _ hs =>
    (PMF.mem_support_pure_iff _ _).mp hs
  exact ⟨hbad, hclose, wordInterfaceLoweredGame_functionOracle_indistinguishableWithin_of_tail
    tripleInterface (fun _ => invOverflowOracle) (fun _ => PMF.pure false) (fun _ s => s = false)
    hinit (fun _ => invOverflowOracle_preserves) (fun _ => 2) (fun _ => 1 / 4)
    (fun _ => invOverflowOracle_tail) []⟩

private theorem unifFin3_decide_zero_prob :
    ((ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        PMF.pure (if c = 0 then true else false)) true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h30 : ((3 : Fin 4) = 0) = False := by decide
  simp [ProbComp.eval_unifFin, h10, h20, h30, one_div, ENNReal.coe_inv]

private def quarterLen3Adv : ℕ → List Bool → FunctionOracleComp tripleInterface.Channel Bool :=
  fun _ _ => (fun r => decide (r.length = 3)) <$>
    ProbOracleComp.query (spec := fun _ : tripleInterface.Channel × List Bool => List Bool)
      ((), [])

private theorem quarterCoin_vs_constFalse_functionOracle :
    Game.IndistinguishableWithin
      (wordProgramFunctionOracleGame tripleInterface (fun _ => quarterCoinOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (wordProgramFunctionOracleGame tripleInterface (fun _ => constFalseOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (WithinOracleQueries []) (fun _ q => q * (1 / 4 : ℝ≥0)) := by
  have hstep : ∀ q s, CloseTo (quarterCoinOracle q s) (constFalseOracle q s)
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rintro ⟨⟩ ⟨⟩
    have hfun : quarterCoinOracle () PUnit.unit =
        (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
          PMF.pure (if c = 0 then ([true, true, true], PUnit.unit) else ([false], PUnit.unit)) := by
      refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
      split_ifs <;> rfl
    rw [hfun]
    exact closeTo_unifFin3_branch ([true, true, true], PUnit.unit) ([false], PUnit.unit)
  intro κ q W hq
  refine Game.closeTo_iff_advantage_le.mp ?_
  unfold wordProgramFunctionOracleGame typedOracleGame
  refine Probability.CloseTo.bind_right _ fun s _ => ?_
  have hstepW : ∀ cw t,
      CloseTo (tripleInterface.toOracleCodec.functionOracle quarterCoinOracle cw t)
        (tripleInterface.toOracleCodec.functionOracle constFalseOracle cw t)
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) := fun cw t => by
    unfold OracleCodec.functionOracle
    cases tripleInterface.toOracleCodec.decodeQuery cw with
    | none => exact (Probability.CloseTo.refl _).mono zero_le
    | some q' => exact (hstep q' t).map _
  simpa only [Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
    (ProbOracleComp.closeTo_runWith_of_isQueryBounded hstepW hq s).map Prod.fst

/-- Non-reflexive canonical-request normalization transfers between `quarterCoinOracle` and
`constFalseOracle` (`< 1` error `q * (1 / 4)`), paired with an explicit `1`-query distinguisher
achieving `Game.advantage = 1 / 4 ≠ 0`. -/
example :
    (Game.advantage
      (wordProgramEncodeGame tripleInterface (fun _ => quarterCoinOracle)
        (fun _ => PMF.pure PUnit.unit) [] quarterLen3Adv 0)
      (wordProgramEncodeGame tripleInterface (fun _ => constFalseOracle)
        (fun _ => PMF.pure PUnit.unit) [] quarterLen3Adv 0) = (1 / 4 : ℝ≥0)) ∧
    Game.IndistinguishableWithin
      (wordProgramEncodeGame tripleInterface (fun _ => quarterCoinOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (wordProgramEncodeGame tripleInterface (fun _ => constFalseOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (WithinOracleQueries []) (fun _ q => q * (1 / 4 : ℝ≥0)) := by
  refine ⟨?_, wordProgramGame_functionOracle_to_encodeOracle tripleInterface
    (fun _ => quarterCoinOracle) (fun _ => constFalseOracle)
    (fun _ => PMF.pure PUnit.unit) (fun _ => PMF.pure PUnit.unit) []
    quarterCoin_vs_constFalse_functionOracle⟩
  have hq : wordProgramEncodeGame tripleInterface (fun _ => quarterCoinOracle)
      (fun _ => PMF.pure PUnit.unit) [] quarterLen3Adv 0 =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        PMF.pure (if c = 0 then true else false) := by
    unfold wordProgramEncodeGame typedOracleGame quarterLen3Adv
    rw [PMF.pure_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    let ch : tripleInterface.Channel := ()
    change PMF.map Prod.fst (PMF.map (Prod.map (fun r => decide (r.length = 3)) id)
        (tripleInterface.encodeOracle quarterCoinOracle (ch, []) PUnit.unit)) = _
    rw [WordInterface.encodeOracle_apply]
    have hdecq : tripleInterface.decodeQuery ch [] = () := rfl
    rw [hdecq]
    have hq_unfold : quarterCoinOracle () PUnit.unit =
        (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
          PMF.pure (if c = 0 then [true, true, true] else [false], PUnit.unit) := rfl
    rw [hq_unfold, PMF.map_bind, PMF.map_bind, PMF.map_bind]
    refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
    rw [PMF.pure_map, PMF.pure_map, PMF.pure_map]
    cases c using Fin.cases <;> rfl
  have hc : wordProgramEncodeGame tripleInterface (fun _ => constFalseOracle)
      (fun _ => PMF.pure PUnit.unit) [] quarterLen3Adv 0 = PMF.pure false := by
    unfold wordProgramEncodeGame typedOracleGame quarterLen3Adv
    rw [PMF.pure_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    let ch : tripleInterface.Channel := ()
    change PMF.map Prod.fst (PMF.map (Prod.map (fun r => decide (r.length = 3)) id)
        (tripleInterface.encodeOracle constFalseOracle (ch, []) PUnit.unit)) = _
    rw [WordInterface.encodeOracle_apply]
    have hdecq : tripleInterface.decodeQuery ch [] = () := rfl
    rw [hdecq]
    simp only [constFalseOracle, PMF.pure_map, Prod.map_apply, id_eq]
    rfl
  rw [hq, hc, Game.advantage_comm, Game.advantage_pure_false_left, Game.succProbability,
    unifFin3_decide_zero_prob, ENNReal.toNNReal_coe]

private def ucQuarterProtocol (L : ℕ) : Protocol 1 Unit Bool Unit (List Bool) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => do
        let c ← ProbOracleComp.sample (ProbComp.unifFin 3)
        pure (if c = 0 then List.replicate (L + 1) true else [], s) }

private def ucEmptyProtocol : Protocol 1 Unit Bool Unit (List Bool) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure ([], s) }

private def ucPassAdv : ExecAdversary 1 Unit Bool Unit (List Bool) Unit (List Bool) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle _ := StateT.lift do
      let r ← queryNet (.inr ())
      pure (match r with | .inl _ => [] | .inr bits => bits) }

private def ucLenTest (L : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    UCTest 1 Unit Bool Unit (List Bool) where
  corrupted := C
  env _ _ := (fun r => decide (r.length = L + 1)) <$> queryAdv ()
  aux := aux

private def punitExecCodec :
    StateCodec (fun κ C => execMachine ucEmptyProtocol ucPassAdv κ C) :=
  fun _ _ => {
    enc := ⟨fun _ => [], fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ _ => rfl⟩
    decode := fun _ => (PUnit.unit, PUnit.unit)
    decode_enc := fun ⟨⟨⟩, ⟨⟩⟩ => rfl }

private theorem ucQuarter_handle_inr (L κ : ℕ) (C : Finset (Fin 1))
    (s : (execMachine (ucQuarterProtocol L) ucPassAdv κ C).State) :
    Machine.closeEval (((execMachine (ucQuarterProtocol L) ucPassAdv κ C).handle (.inr ())).run s) =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        PMF.pure (if c = 0 then List.replicate (L + 1) true else [], s) := by
  rw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
  let sA : (ucPassAdv κ C).State := s.1
  let sP : (ucQuarterProtocol L κ C).State := s.2
  let sR : (corruptRouter C (ucQuarterProtocol L κ C)).State := s.2
  have hadv : ((ucPassAdv κ C).handle ()).run sA =
      (fun x => (x, sA)) <$> (ProbOracleComp.query (.inr ()) >>= fun r =>
        pure (match r with | .inl _ => [] | .inr bits => bits)) :=
    (StateT.run_lift _ _).trans (bind_pure_comp _ _)
  have hproto : Machine.closeEval (((ucQuarterProtocol L κ C).handle (.inr ())).run sP) =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        PMF.pure (if c = 0 then List.replicate (L + 1) true else [], sP) := by
    change Machine.closeEval (ProbOracleComp.sample (do
      let c ← ProbComp.unifFin 3
      pure (if c = 0 then List.replicate (L + 1) true else [], sP))) = _
    rw [Machine.closeEval_sample, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
  let f : (List Bool × (ucPassAdv κ C).State) ×
      (corruptRouter C (ucQuarterProtocol L κ C)).State →
      List Bool × (execMachine (ucQuarterProtocol L) ucPassAdv κ C).State :=
    fun x => (x.1.1, (x.1.2, x.2))
  let g : protocolSpec 1 Unit Bool Unit (List Bool) (.inr ()) ×
      (ucQuarterProtocol L κ C).State →
      RoutedNetR Bool (List Bool) × (corruptRouter C (ucQuarterProtocol L κ C)).State :=
    fun p => (Sum.inr p.1, p.2)
  let k : RoutedNetR Bool (List Bool) ×
      (corruptRouter C (ucQuarterProtocol L κ C)).State →
      PMF (List Bool × (corruptRouter C (ucQuarterProtocol L κ C)).State) :=
    fun x => ProbOracleComp.runWith
      (fun q t => Machine.closeEval (((corruptRouter C (ucQuarterProtocol L κ C)).handle
        (.inr q)).run t))
      (pure (match x.1 with | .inl _ => [] | .inr bits => bits)) x.2
  change PMF.map f (ProbOracleComp.runWith
      (fun q t => Machine.closeEval (((corruptRouter C (ucQuarterProtocol L κ C)).handle
        (.inr q)).run t))
      (((ucPassAdv κ C).handle ()).run sA) sR) = _
  rw [hadv, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    closeEval_corruptRouter_inr_inr C (ucQuarterProtocol L κ C) () sR]
  have hmap : PMF.map g (Machine.closeEval (((ucQuarterProtocol L κ C).handle (.inr ())).run sP)) =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        PMF.pure (g (if c = 0 then List.replicate (L + 1) true else [], sP)) := by
    rw [hproto, PMF.map_bind]
    refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
    rw [PMF.pure_map]
  change PMF.map f (PMF.map (Prod.map (fun x => (x, sA)) id) ((PMF.map g _).bind k)) = _
  rw [hmap, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
  rw [PMF.pure_bind]
  dsimp only [k]
  rw [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
  rfl

private theorem closeEval_execMachine_inl_notMem_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (hi : i ∉ C) (inp : In)
    (s : (execMachine π A κ C).State)
    (hp : ((π κ C).handle (.inl (i, inp))).run s.2 =
      (pure ((none : Option Out), s.2) :
        ProbOracleComp OracleSpec.empty (Option Out × (π κ C).State))) :
    Machine.closeEval (((execMachine π A κ C).handle (.inl (i, inp))).run s) =
      PMF.pure (none, s) := by
  rw [execMachine_handle_inl_of_notMem (hi := hi), Machine.closeEval_map]
  let sP : (π κ C).State := s.2
  have hp' : ((π κ C).handle (.inl (i, inp))).run sP =
      (pure ((none : Option Out), sP) :
        ProbOracleComp OracleSpec.empty (Option Out × (π κ C).State)) := hp
  change PMF.map (fun p : Option Out × (π κ C).State => (p.1, (s.1, p.2)))
    (Machine.closeEval (((π κ C).handle (.inl (i, inp))).run sP)) = PMF.pure (none, s)
  rw [hp', Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem ucQuarter_vs_ucEmpty (L : ℕ) :
    Game.IndistinguishableWithin (ucGame (ucQuarterProtocol L) ucPassAdv)
      (ucGame ucEmptyProtocol ucPassAdv) ucWithinCalls (fun _ qZ => qZ * (1 / 4 : ℝ≥0)) := by
  let rep : ∀ κ C, (ucQuarterProtocol L κ C).State → (ucEmptyProtocol κ C).State :=
    fun _ _ s => s
  refine (ucGame_indistinguishableWithin_of_protocol_closeTo
    (π₁ := ucQuarterProtocol L) (π₂ := ucEmptyProtocol) (A := ucPassAdv)
    (Within := ucWithinCalls) (qZ := fun _ qZ => qZ) (qA := fun _ => 1)
    (δ := fun _ => 0) (ε := fun _ => (1 / 4 : ℝ≥0))
    rep
    (fun κ C => by
      change CloseTo ((PMF.pure PUnit.unit).map id) (PMF.pure PUnit.unit) ↑(0 : ℝ≥0)
      rw [PMF.map_id]
      exact (Probability.CloseTo.refl _).mono zero_le)
    (fun κ C q s => ?_)
    (fun κ C a sA => ?_)
    (fun κ qZ test hZ => ucWithinCalls_to_isQueryBounded hZ)).mono fun _ qZ => by simp
  · let sP : PUnit := s
    rcases q with ⟨i, u⟩ | u <;> cases u
    · have hL : (Machine.closeEval (((ucQuarterProtocol L κ C).handle (.inl (i, ()))).run s)).map
          (Prod.map _root_.id (rep κ C)) = PMF.pure ((none : Option Bool), sP) := by
        change PMF.map (Prod.map _root_.id fun x : PUnit => x)
          (Machine.closeEval (pure (none, sP))) = _
        rw [Machine.closeEval_pure, PMF.pure_map]
        rfl
      have hR : Machine.closeEval (((ucEmptyProtocol κ C).handle (.inl (i, ()))).run (rep κ C s)) =
          PMF.pure ((none : Option Bool), sP) := by
        change Machine.closeEval (pure (none, sP)) = _
        rw [Machine.closeEval_pure]
      rw [hL, hR]
      exact (Probability.CloseTo.refl _).mono zero_le
    · have hq : Machine.closeEval (((ucQuarterProtocol L κ C).handle (.inr ())).run s) =
          (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
            PMF.pure (if c = 0 then List.replicate (L + 1) true else [], s) := by
        change Machine.closeEval (ProbOracleComp.sample (do
          let c ← ProbComp.unifFin 3
          pure (if c = 0 then List.replicate (L + 1) true else [], s))) = _
        rw [Machine.closeEval_sample, ProbComp.eval_bind]
        simp only [ProbComp.eval_pure]
      have hL : (Machine.closeEval (((ucQuarterProtocol L κ C).handle (.inr ())).run s)).map
          (Prod.map _root_.id (rep κ C)) =
          (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
            PMF.pure (if c = 0 then (List.replicate (L + 1) true, rep κ C s)
              else ([], rep κ C s)) := by
        rw [hq, PMF.map_bind]
        refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
        rw [PMF.pure_map]
        split_ifs <;> rfl
      have hR : Machine.closeEval (((ucEmptyProtocol κ C).handle (.inr ())).run (rep κ C s)) =
          PMF.pure ([], rep κ C s) := by
        change Machine.closeEval (pure ([], rep κ C s)) = _
        rw [Machine.closeEval_pure]
      rw [hL, hR]
      exact closeTo_unifFin3_branch (List.replicate (L + 1) true, rep κ C s) ([], rep κ C s)
  · have hrun : ((ucPassAdv κ C).handle a).run sA =
        (fun x => (x, sA)) <$> (ProbOracleComp.query (.inr ()) >>= fun r =>
          pure (match r with | .inl _ => [] | .inr bits => bits)) :=
      (StateT.run_lift _ _).trans (bind_pure_comp _ _)
    rw [hrun]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.IsQueryBounded.query (Sum.inr ())).bind fun _ => .pure _ 0)

private theorem ucQuarter_tail (L limit κ : ℕ) (C : Finset (Fin 1)) (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine (ucQuarterProtocol L) ucPassAdv κ C).State) :
    (Machine.closeEval (((execMachine (ucQuarterProtocol L) ucPassAdv κ C).handle q).run s)
      ).toOuterMeasure {x | limit < ((WordInterface.exec (WordPort.party (n := 1) unitBoolPort)
        bitsPort).reply q x.1).length} ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rcases q with ⟨i, u⟩ | u
  · cases u
    by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure, Machine.closeEval_pure,
        PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party, unitBoolPort]
    · rw [closeEval_execMachine_inl_notMem_pure (ucQuarterProtocol L) ucPassAdv κ C i hi () s rfl,
        PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party, unitBoolPort]
  · cases u
    rw [ucQuarter_handle_inr]
    have hfun : (ProbComp.eval (ProbComp.unifFin 3)).bind (fun c =>
        PMF.pure (if c = 0 then List.replicate (L + 1) true else [], s)) =
        (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
          PMF.pure (if c = 0 then (List.replicate (L + 1) true, s) else ([], s)) := by
      refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
      split_ifs <;> rfl
    rw [hfun]
    exact unifFin3_overflow_tail _ (List.replicate (L + 1) true, s) ([], s) (by
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort])

private theorem ucEmpty_tail (limit κ : ℕ) (C : Finset (Fin 1)) (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine ucEmptyProtocol ucPassAdv κ C).State) :
    (Machine.closeEval (((execMachine ucEmptyProtocol ucPassAdv κ C).handle q).run s)
      ).toOuterMeasure {x | limit < ((WordInterface.exec (WordPort.party (n := 1) unitBoolPort)
        bitsPort).reply q x.1).length} ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rcases q with ⟨i, u⟩ | u
  · cases u
    by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure, Machine.closeEval_pure,
        PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party, unitBoolPort]
    · rw [closeEval_execMachine_inl_notMem_pure ucEmptyProtocol ucPassAdv κ C i hi () s rfl,
        PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party, unitBoolPort]
  · cases u
    rcases s with ⟨⟨⟩, ⟨⟩⟩
    let s0 : (execMachine ucEmptyProtocol ucPassAdv κ C).State := (PUnit.unit, PUnit.unit)
    have hrep : Machine.closeEval
        (((execMachine ucEmptyProtocol ucPassAdv κ C).handle (.inr ())).run s0) =
        PMF.pure (([] : execSpec 1 Unit Bool Unit (List Bool) (.inr ())), s0) := rfl
    change (Machine.closeEval
      (((execMachine ucEmptyProtocol ucPassAdv κ C).handle (.inr ())).run s0)).toOuterMeasure _ ≤ _
    rw [hrep, PMF.toOuterMeasure_pure_apply]
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort]

/-- Concrete UC word-to-typed transfer (`ucWordGame_transfer` in `< 1` regime `1/4 + 1/4 + 0`),
plus evaluated non-zero `1 / 4` separation between `ucQuarterProtocol 3` and `ucEmptyProtocol` at
`C = {0}`. -/
example (κ : ℕ) :
    (Game.advantage
      (ucGame (ucQuarterProtocol 3) ucPassAdv (ucLenTest 3 {0} [true]) κ)
      (ucGame ucEmptyProtocol ucPassAdv (ucLenTest 3 {0} [true]) κ) = (1 / 4 : ℝ≥0)) ∧
    Game.IndistinguishableWithin
      (ucWordGame (WordPort.party (n := 1) unitBoolPort) bitsPort (fun _ => 3)
        (ucQuarterProtocol 3) ucPassAdv)
      (ucWordGame (WordPort.party (n := 1) unitBoolPort) bitsPort (fun _ => 3)
        ucEmptyProtocol ucPassAdv)
      ucWithinCalls (fun _ qZ => qZ * (1 / 4 : ℝ≥0) + qZ * (1 / 4 : ℝ≥0) + qZ * 0) := by
  have hadv : Game.advantage
      (ucGame (ucQuarterProtocol 3) ucPassAdv (ucLenTest 3 {0} [true]) κ)
      (ucGame ucEmptyProtocol ucPassAdv (ucLenTest 3 {0} [true]) κ) = (1 / 4 : ℝ≥0) := by
    have hq : ucGame (ucQuarterProtocol 3) ucPassAdv (ucLenTest 3 {0} [true]) κ =
        (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
          PMF.pure (if c = 0 then true else false) := by
      unfold ucGame exec ucLenTest
      rw [Machine.eval_run_eq_bind_closeEval]
      let s0 : (execMachine (ucQuarterProtocol 3) ucPassAdv κ {0}).State :=
        (PUnit.unit, PUnit.unit)
      have hinit : (execMachine (ucQuarterProtocol 3) ucPassAdv κ {0}).init.eval =
          PMF.pure s0 := rfl
      rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
      simp only [queryAdv, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rw [ucQuarter_handle_inr 3 κ {0} s0, PMF.map_bind, PMF.map_bind]
      refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
      rw [PMF.pure_map]
      cases c using Fin.cases <;> simp
    have he : ucGame ucEmptyProtocol ucPassAdv (ucLenTest 3 {0} [true]) κ = PMF.pure false := by
      unfold ucGame exec ucLenTest
      rw [Machine.eval_run_eq_bind_closeEval]
      let s0 : (execMachine ucEmptyProtocol ucPassAdv κ {0}).State := (PUnit.unit, PUnit.unit)
      have hinit : (execMachine ucEmptyProtocol ucPassAdv κ {0}).init.eval = PMF.pure s0 := rfl
      rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
      simp only [queryAdv, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        PMF.map_comp, Function.comp_def]
      have hstep : Machine.closeEval (((execMachine ucEmptyProtocol ucPassAdv κ {0}).handle
          (.inr ())).run s0) =
          PMF.pure (([] : execSpec 1 Unit Bool Unit (List Bool) (.inr ())), s0) := rfl
      rw [hstep, PMF.pure_map]
      simp
    rw [hq, he, Game.advantage_comm, Game.advantage_pure_false_left, Game.succProbability,
      unifFin3_decide_zero_prob, ENNReal.toNNReal_coe]
  refine ⟨hadv, ucWordGame_transfer (WordPort.party (n := 1) unitBoolPort) bitsPort
    (fun _ => 3) (fun _ => 3) (ucQuarter_vs_ucEmpty 3)
    (fun _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ => 1 / 4) (fun κ' C q s _ => ucQuarter_tail 3 3 κ' C q s)
    (fun _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ => 0) (fun κ' C q s _ => ucEmpty_tail 3 κ' C q s)⟩

/-- `ucWordRunGame` / `Computational.sampled` `0`-error transfer at non-empty corruption `C = {0}`,
paired with concrete `1`-query sharpness thresholds
(`WordInterface.exists_wordInterfaceLoweredGame_truncation_sharpness` and
`WordInterface.exists_ucWordGame_truncation_sharpness`) at `L = 3`, `limit = 4` (`0` error),
`limit = 3`, `limit = 0` (`= 1` / refuted), and `aux = [true]`. -/
example :
    Game.IndistinguishableWithin
      (fun draw n => (draw n).eval.bind fun z =>
        ucWordRunGame (WordPort.party (n := 1) unitBoolPort) bitsPort ucEmptyProtocol ucPassAdv
          punitExecCodec (fun _ => 0) ⟨{0}, (ucLenTest 3 {0} [true]).env, z⟩ n)
      (Computational.sampled
        (exec ucEmptyProtocol ucPassAdv {0} (ucLenTest 3 {0} [true]).env))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    (∃ (I : WordInterface (netSpec Unit (List Bool)))
      (oracle : (q : Unit) → StateT PUnit PMF (List Bool))
      (A : ℕ → List Bool → ProbOracleComp (netSpec Unit (List Bool)) Bool),
      (∀ κ, WithinOracleQueries [true] κ 1 A) ∧
      Game.IndistinguishableWithin
        (typedOracleGame (fun _ => oracle) (fun _ => PMF.pure PUnit.unit) [true])
        (wordInterfaceLoweredGame I (fun _ => I.encodeOracle oracle)
          (fun _ => PMF.pure PUnit.unit) (fun _ => 4) [true])
        (WithinOracleQueries [true]) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (typedOracleGame (fun _ => oracle) (fun _ => PMF.pure PUnit.unit) [true])
        (wordInterfaceLoweredGame I (fun _ => I.encodeOracle oracle)
          (fun _ => PMF.pure PUnit.unit) (fun _ => 3) [true])
        (WithinOracleQueries [true]) (fun _ _ => 3 / 4) ∧
      ¬ Game.IndistinguishableWithin
        (typedOracleGame (fun _ => oracle) (fun _ => PMF.pure PUnit.unit) [true])
        (wordInterfaceLoweredGame I (fun _ => I.encodeOracle oracle)
          (fun _ => PMF.pure PUnit.unit) (fun _ => 0) [true])
        (WithinOracleQueries [true]) (fun _ _ => 3 / 4)) ∧
    (∃ (party : WordPort (Fin 1 × Unit) (Option Bool)) (adv : WordPort Unit (List Bool))
      (π : Protocol 1 Unit Bool Unit (List Bool))
      (A : ExecAdversary 1 Unit Bool Unit (List Bool) Unit (List Bool))
      (test : UCTest 1 Unit Bool Unit (List Bool)),
      test.corrupted = {0} ∧ test.aux = [true] ∧ (∀ κ, ucWithinCalls κ 1 test) ∧
      Game.IndistinguishableWithin (ucGame π A) (ucWordGame party adv (fun _ => 4) π A)
        ucWithinCalls (fun _ _ => 0) ∧
      Game.advantage (ucGame π A test 0) (ucWordGame party adv (fun _ => 3) π A test 0) = 1 ∧
      ¬ Game.IndistinguishableWithin (ucGame π A) (ucWordGame party adv (fun _ => 0) π A)
        ucWithinCalls (fun _ _ => 3 / 4)) := by
  obtain ⟨I, oracle, A, hq, _, _, hupper_sha, hsharp⟩ :=
    WordInterface.exists_wordInterfaceLoweredGame_truncation_sharpness 3 [true]
  obtain ⟨party, adv, π, A_uc, test, hC, haux, hcall, _, hupper_uc, huc⟩ :=
    WordInterface.exists_ucWordGame_truncation_sharpness 3 {0} [true]
  refine ⟨?_, ⟨I, oracle, A, hq, hupper_sha (limit := 4) le_rfl,
      (hsharp (limit := 3) le_rfl).2 (fun _ _ => 3 / 4) ⟨0, by norm_num⟩,
      (hsharp (limit := 0) (Nat.zero_le 3)).2 (fun _ _ => 3 / 4) ⟨0, by norm_num⟩⟩,
    ⟨party, adv, π, A_uc, test, hC, haux, hcall, hupper_uc (limit := 4) le_rfl,
      (huc (limit := 3) le_rfl).1 0,
      (huc (limit := 0) (Nat.zero_le 3)).2 (fun _ _ => 3 / 4) ⟨0, by norm_num⟩⟩⟩
  refine ucWordRun_sampled_indistinguishableWithin_of_replyCap
    (WordPort.party (n := 1) unitBoolPort) bitsPort ucEmptyProtocol ucPassAdv
    punitExecCodec {0} (ucLenTest 3 {0} [true]).env (fun _ => 0) _ ?_
  intro κ _ draw _ z _ s0 _
  have heq : ((execMachine ucEmptyProtocol ucPassAdv κ {0}).handle (.inr ())).run s0 =
      Pure.pure (([] : execSpec 1 Unit Bool Unit (List Bool) (.inr ())), s0) := by
    rcases s0 with ⟨⟨⟩, ⟨⟩⟩
    rfl
  have hlen : ((WordInterface.exec (WordPort.party (n := 1) unitBoolPort) bitsPort).reply
      (.inr ()) []).length ≤ 0 := by
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort]
  change RepliesFitOn _ _ _ _ _ _
    (ProbOracleComp.query (Sum.inr ()) >>= fun r => pure (decide (r.length = 4))) s0 PUnit.unit
  exact RepliesFitOn.query_of_run_eq_pure
    (k := fun r : List Bool => pure (decide (r.length = 4))) (.inr ()) s0 s0 heq hlen
    (.pure _ s0 PUnit.unit)

end ConcreteWordInterfaceTests

/-! ### Tests for `AuthGMWFromHComMul.WordExecCut` (`#1212`, `#10521`) -/

section WordExecCutTests

private def wordBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private theorem computable_authGMW2CommitInput {α : Type} {enc : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime
      (fun a => (authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 (b a))) enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 true)))
    (.const ((authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 false))) using 2 with a
  cases b a <;> rfl

/-- `(κ, z)`-scaling environment that commits party `0`'s first auxiliary bit, sends a control
query `q`, and polls wire `0` across `κ + z.length + 1` iterations. -/
private def agmwScalingEnvOn {Q R : Type} (q : Q) :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .commitInput 0 0 (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr q)
  OracleComp.iterate (κ + z.length + 1)
    (fun b => (fun o => b || o.isSome) <$>
      ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .queryOpen 0)))
    (z.headD false)

private theorem agmwScalingEnvOn_isPPT {Q R : Type} (control : WordPort Q R) (q : Q) :
    (agmwScalingEnvOn (R := R) q).IsPPT (authGMWPartyPort 2) control := by
  let iE := WordInterface.exec (authGMWPartyPort 2) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_authGMW2CommitInput hb) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const (encIn := encProd encEnvParam encBool)
      ((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0)))
    (hlim.comp (ComputableInPolyTime.fst encEnvParam encBool))
  have _ := (authGMWPartyPort 2).replyDecoder.computableInPolyTime
  have hbool : ComputableInPolyTime (fun p : (EnvParam × Bool) × List Bool =>
      p.1.2 || ((authGMWPartyPort 2).replyDecoder.decode p.2).isSome)
      (encProd (encProd encEnvParam encBool) encBits) encBool := by
    realize_ppt
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length + 1)
      encEnvParam encUnary := by
    realize_ppt
  let step (e : EnvParam) (b : Bool) : FunctionOracleComp iE.Channel Bool :=
    (fun u => b || ((authGMWPartyPort 2).replyDecoder.decode u).isSome) <$>
      (List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), (authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0)))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (step := step) (growth := fun _ => 0)
    hcnt hb
    (hq₃.map_with (f := fun p u => p.2 || ((authGMWPartyPort 2).replyDecoder.decode u).isSome)
      hbool)
    (.const 0)
    (fun _ _ next _ => by
      simp only [encBool_apply, List.length_singleton, Nat.add_zero, le_refl])
  refine (hq₁.seq (hq₂.seq hloop)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  dsimp only [iE]
  rw [agmwScalingEnvOn, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, WordInterface.lowerQuery, bind_map_left, bind_map_left,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => _ >>= fun _ => _ >>= fun _ => p)
    (congrArg (fun f => OracleComp.iterate (e.secParam + e.aux.length + 1) f _)
      (funext fun b => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery]
  simp only [step, Functor.map_map, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.map_inl, Sum.elim_inl]
  rfl

private theorem iterate_queryOpen_cost {Q R : Type} (control : WordPort Q R) (k : ℕ) (b : Bool) :
    OracleComp.IsCostBounded (WordInterface.exec (authGMWPartyPort 2) control).requestCost
      (OracleComp.iterate k
        (fun acc => (fun (o : Option AuthGMWOutput) => acc || o.isSome) <$>
          ProbOracleComp.query (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput Q R)
            (.inl ((0 : Fin 2), .queryOpen 0)))
        b)
      (k * (((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0)).length + 1)) := by
  induction k generalizing b with
  | zero => exact OracleComp.IsCostBounded.pure b 0
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind]
    have hstep : OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost
        ((fun (o : Option AuthGMWOutput) => b || o.isSome) <$>
          ProbOracleComp.query (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput Q R)
            (Sum.inl ((0 : Fin 2), AuthGMWInput.queryOpen 0)))
        (((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0)).length + 1) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    exact (hstep.bind ih).mono (by
      simp only [Nat.succ_mul]
      omega)

private theorem agmwScalingEnvOn_cost {Q R : Type} (control : WordPort Q R) (q : Q) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost
        (agmwScalingEnvOn (R := R) q κ z) (B (κ, z)) := by
  have _ := computable_authGMW2CommitInput (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt)
  refine ⟨fun p =>
      ((authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 (p.2.headD false))).length + 1 +
      (((control.query q).length + 1) +
      (p.1 + p.2.length + 1) *
        (((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0)).length + 1)),
    by realize_ppt, fun κ z => ?_⟩
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => iterate_queryOpen_cost control _ _

-- Positive coverage of all 4 public declarations at `cap κ = κ` and `cap κ = 0`, across all 4
-- static corruption sets `C : Finset (Fin 2)`, with `dummyAdversary` and `(κ, z)`-scaling `Z`.
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let D := dummyAdversary 2 AGMWRealQ AGMWRealR
    let Z := agmwScalingEnvOn (R := AGMWRealR) (.inr (.inl (.startWire 0 0 (.input 0))))
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (authGMW2ExecCutSource agmwRealNetPort).Eligible agmwRealNetPort D ∧
    (authGMW2ExecCutSource agmwRealNetPort).Tests (authGMWPartyPort 2) agmwRealNetPort D C Z ∧
    (∀ {Q R : Type} (control : WordPort Q R),
      Computational.EmulatesOn (authGMWPartyPort 2) control
        (authGMW2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
        (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol) ∧
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) D) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocol cap) D C Z κ z) ∧
    (∃ S, (authGMWExecCutTarget 2 (fun _ => 0) agmwRealNetPort).Tests (authGMWPartyPort 2)
        agmwRealNetPort S C Z ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (authGMW2WordProtocol (fun _ => 0)) D C Z) draw κ)
        (Computational.sampled
          (exec (fAuthGMWWord 2 (fun _ => 0)).toProtocol S C Z) draw κ))) := by
  intro cap D Z draw
  have hcap : ComputableInPolyTime cap encUnary encNat := ComputableInPolyTime.unary_to_binary
  have hD : (authGMW2ExecCutSource agmwRealNetPort).Eligible agmwRealNetPort D :=
    ⟨Adversary.isPPT_dummyAdversary 2 agmwRealNetPort,
      (steadyAdversaryAdmissible_dummy 2 agmwRealNetPort).requestCostBounded⟩
  have hZ : (authGMW2ExecCutSource agmwRealNetPort).Tests (authGMWPartyPort 2)
      agmwRealNetPort D C Z :=
    ⟨agmwScalingEnvOn_isPPT agmwRealNetPort _, agmwScalingEnvOn_cost agmwRealNetPort _⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨S, _, hcarry, hclose⟩ :=
    authGMW2_execCut_emulatesOn_of_syncBarrier (ComputableInPolyTime.const 0) agmwRealNetPort D hD
  exact ⟨hD, hZ, fun control => authGMW2_execCut_emulatesOn_of_syncBarrier hcap control,
    isPPT_ideal_exec_authGMW2_execCut hcap agmwRealNetPort hD C hZ,
    isPPT_real_exec_authGMW2_execCut hcap agmwRealNetPort hD C hZ,
    S, hcarry C Z hZ, hclose C Z hZ draw hdraw⟩

private def agmwStashAdv (q : AGMWRealQ) :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR
      (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, agmwRealNetPort.reply r)) <$> queryNet q }

private theorem agmwStashAdv_isPPT (q : AGMWRealQ) :
    (agmwStashAdv q).IsPPT agmwRealNetPort wordBitsPort := by
  let iN := WordInterface.net agmwRealNetPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net wordBitsPort).Channel)
    encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun x => by
              dsimp only [wordHandle, agmwStashAdv, StateT.run]
              rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
            preserve := fun p req s y hy => ?_ }⟩
  dsimp only [wordHandle, agmwStashAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
  have hb := hle p q u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem agmwStashAdv_cost (q : AGMWRealQ) :
    AdversaryRequestCostBounded agmwRealNetPort wordBitsPort (agmwStashAdv q) :=
  ⟨fun _ _ => (agmwRealNetPort.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_agmwStashAdv (q : AGMWRealQ) :
    ¬ SteadyAdversaryAdmissible agmwRealNetPort wordBitsPort (agmwStashAdv q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (agmwStashAdv q 0 ∅).State := ([] : List Bool)
  let r : ℕ → AGMWRealR := fun k => .inr (.inr (.inr (.hcomAnd (some (.andVerified 0 k k k)))))
  let st (k : ℕ) : (agmwStashAdv q 0 ∅).State := agmwRealNetPort.reply (r k)
  let req : (WordInterface.net wordBitsPort).Channel × List Bool := ((), [])
  have hinj : Function.Injective (fun k => (cert.codec 0 ∅).enc (st k)) := fun a b h => by
    have hr := agmwRealNetPort.reply.injective ((cert.codec 0 ∅).enc.injective h)
    exact (HComAndOutput.andVerified.inj (Option.some.inj
      (HComMulBackR.hcomAnd.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hr)))))).2.1
  refine Set.infinite_of_injective_forall_mem hinj (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (agmwRealNetPort.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (agmwStashAdv q) (WordInterface.net agmwRealNetPort)
        (WordInterface.net wordBitsPort) cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [agmwStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net agmwRealNetPort).mem_support_lowerWith_query q (r k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

-- Non-steady `AdversaryRequestCostBounded` witness across all 4 static corruption sets:
-- `agmwStashAdv` fails `SteadyAdversaryAdmissible` (rejected by `authGMW2Source`), yet is
-- eligible for `authGMW2ExecCutSource` and discharges `authGMW2_execCut_emulatesOn_of_syncBarrier`
-- and both closed `IsPPT encBool` theorems for `(κ, z)`-scaling environments.
private example (C : Finset (Fin 2)) :
    let q : AGMWRealQ := .inr (.inr (.inr (.hcomAnd (.queryAnd 0 0))))
    let A := agmwStashAdv q
    let Z := agmwScalingEnvOn (R := List Bool) []
    let cap : ℕ → ℕ := fun κ => κ
    ¬ SteadyAdversaryAdmissible agmwRealNetPort wordBitsPort A ∧
    ¬ (authGMW2Source wordBitsPort).Eligible wordBitsPort A ∧
    (authGMW2ExecCutSource wordBitsPort).Eligible wordBitsPort A ∧
    (authGMW2ExecCutSource wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort A C Z ∧
    (∃ S, (authGMWExecCutTarget 2 cap wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort S C
      Z) ∧
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) A) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocol cap) A C Z κ z) := by
  intro q A Z cap
  have hcap : ComputableInPolyTime cap encUnary encNat := ComputableInPolyTime.unary_to_binary
  have hnot : ¬ SteadyAdversaryAdmissible agmwRealNetPort wordBitsPort A :=
    not_steady_agmwStashAdv q
  have hA : (authGMW2ExecCutSource wordBitsPort).Eligible wordBitsPort A :=
    ⟨agmwStashAdv_isPPT q, agmwStashAdv_cost q⟩
  have hZ : (authGMW2ExecCutSource wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort A C
      Z :=
    ⟨agmwScalingEnvOn_isPPT wordBitsPort [], agmwScalingEnvOn_cost wordBitsPort []⟩
  obtain ⟨S, _, hcarry, _⟩ :=
    authGMW2_execCut_emulatesOn_of_syncBarrier hcap wordBitsPort A hA
  exact ⟨hnot, fun h => hnot h.2, hA, hZ, ⟨S, hcarry C Z hZ⟩,
    isPPT_ideal_exec_authGMW2_execCut hcap wordBitsPort hA C hZ,
    isPPT_real_exec_authGMW2_execCut hcap wordBitsPort hA C hZ⟩

private def agmwDoublingAdv :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR
      (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem agmwDoublingAdv_isPPT :
    agmwDoublingAdv.IsPPT agmwRealNetPort wordBitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem agmwDoublingAdv_steady :
    SteadyAdversaryAdmissible agmwRealNetPort wordBitsPort agmwDoublingAdv where
  steady := by
    obtain ⟨a⟩ := agmwDoublingAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private def agmwFeedbackEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query
      (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem agmwFeedbackEnv_isPPT :
    agmwFeedbackEnv.IsPPT (authGMWPartyPort 2) wordBitsPort := by
  let iE := WordInterface.exec (authGMWPartyPort 2) wordBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop)
    (ComputableInPolyTime.const (encOut := encBits) [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [agmwFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem agmwTwoPow_le_of_repliesFitOn {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool →
      ProbOracleComp (execSpec 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (authGMWPartyPort 2) wordBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool)) (.inr u))
        w >>= cont)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_agmwFeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (authGMWPartyPort 2) net wordBitsPort S C agmwFeedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := agmwTwoPow_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Negative echo-doubling separation (#10521): `agmwDoublingAdv` is eligible for
-- `authGMW2ExecCutSource wordBitsPort` and uncapped `authGMW2Source` / `authGMW2Target` admit
-- `agmwFeedbackEnv`, yet `authGMWExecCutTarget` rejects `(S, C, agmwFeedbackEnv)`,
-- `authGMW2ExecCutSource` rejects `agmwFeedbackEnv`, and no uncapped-source-to-`execCut`-target
-- witness exists for `(agmwDoublingAdv, S)`.
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let S := compSim (authGMW2SimWord cap) agmwDoublingAdv
    (authGMW2ExecCutSource wordBitsPort).Eligible wordBitsPort agmwDoublingAdv ∧
    (authGMW2Source wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort agmwDoublingAdv C
      agmwFeedbackEnv ∧
    Computational.Witness (authGMWPartyPort 2) wordBitsPort (authGMW2Source wordBitsPort)
      (authGMW2Target (List Bool) (List Bool)) (authGMW2WordProtocol cap)
      (fAuthGMWWord 2 cap).toProtocol agmwDoublingAdv S ∧
    (authGMW2Target (List Bool) (List Bool)).Tests (authGMWPartyPort 2) wordBitsPort S C
      agmwFeedbackEnv ∧
    ¬ (authGMWExecCutTarget 2 cap wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort S C
      agmwFeedbackEnv ∧
    ¬ (authGMW2ExecCutSource wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort agmwDoublingAdv
      C agmwFeedbackEnv ∧
    ¬ Nonempty (Computational.Witness (authGMWPartyPort 2) wordBitsPort
      (authGMW2Source wordBitsPort) (authGMWExecCutTarget 2 cap wordBitsPort)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol agmwDoublingAdv S) := by
  intro cap S
  have hcap : ComputableInPolyTime cap encUnary encNat := ComputableInPolyTime.unary_to_binary
  have hA : (authGMW2Source wordBitsPort).Eligible wordBitsPort agmwDoublingAdv :=
    ⟨agmwDoublingAdv_isPPT, agmwDoublingAdv_steady⟩
  have hA' : (authGMW2ExecCutSource wordBitsPort).Eligible wordBitsPort agmwDoublingAdv :=
    ⟨agmwDoublingAdv_isPPT, agmwDoublingAdv_steady.requestCostBounded⟩
  have hnoCap : ¬ Computational.AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2)
      wordBitsPort S C agmwFeedbackEnv :=
    not_adversaryCap_agmwFeedbackEnv C fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, agmwDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hrej : ¬ (authGMWExecCutTarget 2 cap wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort
      S C agmwFeedbackEnv :=
    fun h => hnoCap
      ((tests_authGMWExecCutTarget_iff 2 cap wordBitsPort S C agmwFeedbackEnv).mp h).2
  have hnoSrc : ¬ (authGMW2ExecCutSource wordBitsPort).Tests (authGMWPartyPort 2) wordBitsPort
      agmwDoublingAdv C agmwFeedbackEnv := by
    rintro ⟨_, B, _, hB⟩
    have h1 := hB 1 []
    simp only [agmwFeedbackEnv, OracleComp.iterate_succ_bind, OracleComp.iterate_zero, pure_bind,
      bind_assoc] at h1
    obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h1
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp
      (hcont (List.replicate (B (1, [])) true))
    have hlen : (WordInterface.exec (authGMWPartyPort 2) wordBitsPort).requestCost
        (.inr (.inr (List.replicate (B (1, [])) true))) = B (1, []) + 1 := by
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.requestCost,
        wordBitsPort]
    omega
  exact ⟨hA', ⟨agmwFeedbackEnv_isPPT, trivial⟩,
    authGMW2Witness_of_syncBarrier hcap wordBitsPort hA,
    ⟨agmwFeedbackEnv_isPPT, trivial⟩, hrej, hnoSrc,
    fun ⟨w⟩ => hrej (w.carry C agmwFeedbackEnv ⟨agmwFeedbackEnv_isPPT, trivial⟩)⟩

/-- Stateless simulator appending `encUnary κ` to every query word, so its reply length is
`|w| + κ` (unbounded by any constant additive offset `dR : ℕ`). -/
private def kappaPadSim : Adversary 2 (List Bool) (List Bool) (List Bool) (List Bool) := fun κ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ encUnary κ, PUnit.unit) }

private theorem kappaPadSim_isPPT : kappaPadSim.IsPPT wordBitsPort wordBitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  have hsec : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => encUnary x.1.secParam)
      EArg encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).comp (by
        unfold EArg encHandlerCall
        fun_prop)
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hsec).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

-- Exercises both `Machine.IsPPTFamily.comp_of_linearReply_poly_cost` and
-- `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply_poly` with a genuinely non-constant
-- `PolynomiallyBounded` offset `dR = id` (rejected by every constant offset `dR : ℕ`).
private example :
    let D := dummyAdversary 2 (List Bool) (List Bool)
    (¬ ∃ dR : ℕ, ∀ κ, (wordBitsPort.reply ([] ++ encUnary κ)).length ≤
      1 * (wordBitsPort.query []).length + dR) ∧
    (compSim kappaPadSim D).IsPPT wordBitsPort wordBitsPort ∧
    Machine.IsPPTFamily (fun κ C => (D κ C).comp (kappaPadSim κ C))
      (WordInterface.net wordBitsPort) (WordInterface.net wordBitsPort) := by
  intro D
  have hD := Adversary.isPPT_dummyAdversary 2 wordBitsPort
  have hDcost := (steadyAdversaryAdmissible_dummy 2 wordBitsPort).requestCostBounded
  have hrep : ∀ (p : PPTParam 2) (q : List Bool) (s : (kappaPadSim p.secParam p.corrupted).State)
      (y : List Bool × (kappaPadSim p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net wordBitsPort)
        p.replyBound (((kappaPadSim p.secParam p.corrupted).handle q).run s)) →
      (wordBitsPort.reply y.1).length ≤ 1 * (wordBitsPort.query q).length + id p.secParam := by
    intro p q s y hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    simp [wordBitsPort, encUnary_apply]
  have ⟨budget, hbudget, hsends⟩ := hDcost
  refine ⟨?_,
    hDcost.isPPT_compSim_of_linearReply_poly hD kappaPadSim_isPPT 1 id .id hrep,
    hD.comp_of_linearReply_poly_cost kappaPadSim_isPPT 1 id .id hrep budget hbudget
      fun p req s => hsends p req.2 s⟩
  rintro ⟨dR, hdR⟩
  have h := hdR (dR + 1)
  simp [wordBitsPort, encUnary_apply] at h

end WordExecCutTests

end CslibFrontierTests.Crypto.UCWordInterface
