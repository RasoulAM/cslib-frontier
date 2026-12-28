/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.WordExecCut
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Tests for `UC.PPT`

Non-degenerate witnesses for `CslibFrontier.Crypto.Protocols.UC.PPT`:

1. End-to-end witness with growing state, real coins, and state-dependent replies (`coinStore`):
   `coinStore : IdealFunctionality 2 Bool (List Bool) Unit Unit` appends a coin-masked bit on
   party-`0` writes and returns the full stored list on party-`1` polls. We certify
   `coinStore_isPPT`, lift it to `coinStore_toProtocol_isPPT` via
   `IdealFunctionality.IsPPT.toProtocol`, and certify `dummyAdversary_isPPT` via
   `Adversary.isPPT_dummyAdversary`.
2. Non-vacuity of `preserve` and state-dependent replies: a party-`0` write produces two distinct
   supported next states (real coins) whose encoded length strictly increases (so `growth = 0`
   fails), while a party-`1` poll returns a reply of length `s.length + 1` (unbounded in
   `(p, request)` alone, exercising why `PPTCertificate` imposes no state-independent reply bound).
3. Interactive environment witness (`coinEnv_isPPT`) making two party calls and one adversary call,
   composed end-to-end with `coinStore.toProtocol`'s `PPTCertificate` as `wordRun` via
   `Environment.IsPPT.isOraclePPTOn_run_wordHandle`, plus an observable execution witness
   (`coinStore_wordRun_delivers_coin`) showing the stored fair coin reaches `coinEnv` when
   `replyBound = 2` and truncates at `replyBound = 1`.
4. Machine-level witness that `PPTParam.replyBound` matters: on `dummyAdversary 2 Unit (List Bool)`
   against an oracle returning `[true, true, true]`, `replyBound = 2` truncates the word reply to
   `[true, true]`, `replyBound = 3` fits and returns `[true, true, true]`, and the two runs differ.
5. External `module`-mode usability and boundary checks for `hComProtocol0Word_isPPT` and
   `steadyAdversaryAdmissible_hComSim0Word` at `cap κ = κ + 2`, paired with `hComWordDummyWitness`,
   party-swap certificate transport (`PPTCertificate.embedPair`), outer simulator composition
   (`SteadyAdversaryAdmissible.isPPT_compSim`), reply-bound independence and positivity of the
   simulator's request-cost budget, and a Cantor refutation of `Protocol.IsPPT` for the
   function-state `composeDyn` counterpart.
6. External `module`-mode tests for `HCom.WordExecCut` (`#1212`, `#10521`): positive non-vacuity
   across all static corruption sets `C : Finset (Fin 2)` with a `(κ, z)`-scaling interactive
   environment (`hcomScaleEnvOn`) and growing sampler `1 ^ κ`, `RuntimeBudget`-indexed concrete
   emulation (including zero-state rejection and strict `< 1` error at `κ = 3`), capacity-free
   ideal-side and simulator request-cost bounds (arbitrary `sender : Fin 2` and `cap : ℕ → ℕ`,
   including `2 ^ κ` and `2 ^ (2 ^ κ)`), real-side `execCap_hComProtocol0Word_of_cost` for
   arbitrary `Cslib.PolynomiallyBounded cap` (including a non-computable predicate-dependent
   schedule), a concrete non-steady reply-stashing adversary (`hcomStashAdv`, failing
   `SteadyAdversaryAdmissible`), and `#10521` echo-doubling separation (`hcomDoublingAdv` and
   `hcomFeedbackEnv`) against uncapped `hComSource` / `hComTarget` / `hComRuntimeSource` /
   `hComRuntimeTarget`, plus positive and negative checks for the shared `FixedLenOTWf` invariant
   and `mem_support_lowerWith_stateMap`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCPPT

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-- Trivial polynomial-time decoder for `encUnit`. -/
@[expose] public def unitDecoder : Decoder encUnit where
  decode _ := ()
  decode_enc _ := rfl
  computable :=
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree

/-- Trivial `Unit`/`Unit` word port. -/
@[expose] public def unitPort : WordPort Unit Unit where
  query := encUnit
  queryDecoder := unitDecoder
  reply := encUnit
  replyDecoder := unitDecoder

/-- Identity `List Bool` / `List Bool` word port. -/
@[expose] public def msgPort : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private def bitsPort : WordPort Unit (List Bool) where
  query := encUnit
  queryDecoder := unitDecoder
  reply := encBits
  replyDecoder := Decoder.bits

/-- Single-party `Bool`/`List Bool` word port for `coinStore`. -/
@[expose] public def coinInputPort : WordPort Bool (List Bool) where
  query := encBool
  queryDecoder := Decoder.bool
  reply := encBits
  replyDecoder := Decoder.bits

/-- Two-party indexed port for `coinStore`. -/
@[expose] public def coinPartyPort : WordPort (Fin 2 × Bool) (Option (List Bool)) :=
  WordPort.party (n := 2) coinInputPort

/-! ### 1. `coinStore` end-to-end witness -/

section CoinStoreWitness

/-- Two-party functionality with growing state and real coins: party `0` samples a fresh uniform
bit `c`, stores `(b ^^ c) :: s`, and returns `none`; party `1` polls and returns `some s`; the
backdoor is a no-op. -/
@[expose] public noncomputable def coinStore :
    IdealFunctionality 2 Bool (List Bool) Unit Unit where
  State := List Bool
  init _ _ := pure []
  onInput i b := do
    let s ← get
    if i = 0 then
      let c ← StateT.lift (ProbComp.uniform Bool)
      set ((b ^^ c) :: s)
      return none
    else
      return some s
  onBackdoor _ := return ()

private theorem coinStore_onInput_zero_eval (b : Bool) (s : List Bool) :
    ((coinStore.onInput (0 : Fin 2) b).run s).eval =
      PMF.map (fun c : Bool => ((none : Option (List Bool)), (b ^^ c) :: s))
        (ProbComp.uniform Bool).eval := by
  change (do
      let x ← (pure (s, s) : ProbComp _)
      let y ← ((fun c => (c, x.2)) <$> ProbComp.uniform Bool)
      let z ← (pure ((), (b ^^ y.1) :: x.1) : ProbComp _)
      pure ((none : Option (List Bool)), z.2)).eval =
    PMF.map (fun c : Bool => ((none : Option (List Bool)), (b ^^ c) :: s))
      (ProbComp.uniform Bool).eval
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind,
    PMF.bind_map]
  rfl

public theorem coinStore_onInput_one_eval (b : Bool) (s : List Bool) :
    ((coinStore.onInput (1 : Fin 2) b).run s).eval =
      PMF.pure ((some s : Option (List Bool)), s) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  change (do
      let x ← (pure (s, s) : ProbComp _)
      if (1 : Fin 2) = 0 then
        let y ← ((fun c => (c, x.2)) <$> ProbComp.uniform Bool)
        let z ← (pure ((), (b ^^ y.1) :: x.1) : ProbComp _)
        pure ((none : Option (List Bool)), z.2)
      else
        pure ((some x.1 : Option (List Bool)), x.2)).eval =
    PMF.pure ((some s : Option (List Bool)), s)
  simp only [hne, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

private theorem coinStore_onBackdoor_eval (u : Unit) (s : List Bool) :
    ((coinStore.onBackdoor u).run s).eval = PMF.pure ((), s) := by
  change (pure ((), s) : ProbComp _).eval = PMF.pure ((), s)
  exact ProbComp.eval_pure ((), s)

private theorem coinStore_onInput_zero_support (b : Bool) (s : coinStore.State)
    (r : Option (List Bool) × coinStore.State) :
    r ∈ ((coinStore.onInput (0 : Fin 2) b).run s).eval.support ↔
      ∃ c : Bool, r.1 = none ∧ (r.2 : List Bool) = (b ^^ c) :: (s : List Bool) := by
  let sBits : List Bool := s
  let rBits : Option (List Bool) × List Bool := (r.1, r.2)
  have h : ((coinStore.onInput (0 : Fin 2) b).run s).eval r =
      (PMF.map (fun c : Bool => ((none : Option (List Bool)), (b ^^ c) :: sBits))
        (ProbComp.uniform Bool).eval) rBits :=
    congrFun (congrArg DFunLike.coe (coinStore_onInput_zero_eval b sBits)) rBits
  rw [PMF.mem_support_iff, h, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c, (congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩
  · rintro ⟨c, h1, h2⟩
    exact ⟨c, by simp [ProbComp.eval_uniform], Prod.ext h1.symm h2.symm⟩

private theorem coinStore_onInput_one_support (b : Bool) (s : coinStore.State)
    (r : Option (List Bool) × coinStore.State) :
    r ∈ ((coinStore.onInput (1 : Fin 2) b).run s).eval.support ↔
      r.1 = some (s : List Bool) ∧ (r.2 : List Bool) = (s : List Bool) := by
  let sBits : List Bool := s
  let rBits : Option (List Bool) × List Bool := (r.1, r.2)
  have h : ((coinStore.onInput (1 : Fin 2) b).run s).eval r =
      (PMF.pure ((some sBits : Option (List Bool)), sBits)) rBits :=
    congrFun (congrArg DFunLike.coe (coinStore_onInput_one_eval b sBits)) rBits
  rw [PMF.mem_support_iff, h, ← PMF.mem_support_iff, PMF.mem_support_pure_iff]
  exact Prod.ext_iff

private theorem coinStore_onBackdoor_support (u : Unit) (s : coinStore.State)
    (r : Unit × coinStore.State) :
    r ∈ ((coinStore.onBackdoor u).run s).eval.support ↔
      r.1 = () ∧ (r.2 : List Bool) = (s : List Bool) := by
  let sBits : List Bool := s
  let rBits : Unit × List Bool := (r.1, r.2)
  have h : ((coinStore.onBackdoor u).run s).eval r = (PMF.pure ((), sBits)) rBits :=
    congrFun (congrArg DFunLike.coe (coinStore_onBackdoor_eval u sBits)) rBits
  rw [PMF.mem_support_iff, h, ← PMF.mem_support_iff, PMF.mem_support_pure_iff]
  exact Prod.ext_iff

/-- Identity `List Bool` state codec. -/
@[expose] public def bitsWordCodec : WordCodec (List Bool) where
  enc := encBits
  decode := id
  decode_enc _ := rfl

/-- Party-`0` coin-masked write step shared by `coinStore` and `windowProtocol`. -/
public theorem isPPTOn_coinWriteStep :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p =>
        (fun c => (coinPartyPort.reply none,
          ((coinPartyPort.queryDecoder.decode p.1).2 ^^ c) :: p.2)) <$> ProbComp.uniform Bool) := by
  have hbit : ComputableInPolyTime
      (fun p : List Bool × List Bool => (coinPartyPort.queryDecoder.decode p.1).2)
      (encProd encBits encBits) encBool :=
    (ComputableInPolyTime.snd (encFinEnum (Fin 2)) encBool).comp
      (coinPartyPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits encBits))
  refine (isPPTOn_uniform_bool (encProd encBits encBits)).map_with ?_
  have hfst : ComputableInPolyTime
      (fun _ : (List Bool × List Bool) × Bool => coinPartyPort.reply none)
      (encProd (encProd encBits encBits) encBool) encBits :=
    ComputableInPolyTime.const (coinPartyPort.reply none)
  have hxor : ComputableInPolyTime
      (fun x : (List Bool × List Bool) × Bool =>
        (coinPartyPort.queryDecoder.decode x.1.1).2 ^^ x.2)
      (encProd (encProd encBits encBits) encBool) encBool :=
    ComputableInPolyTime.bool_xor.comp
      ((hbit.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hhead : ComputableInPolyTime
      (fun x : (List Bool × List Bool) × Bool =>
        [(coinPartyPort.queryDecoder.decode x.1.1).2 ^^ x.2])
      (encProd (encProd encBits encBits) encBool) encBits :=
    (ComputableInPolyTime.of_finite (fun b : Bool => [b]) (encIn := encBool)
      (encOut := encBits)).comp hxor
  have htail : ComputableInPolyTime
      (fun x : (List Bool × List Bool) × Bool => x.1.2)
      (encProd (encProd encBits encBits) encBool) encBits := by
    fun_prop
  have hsnd : ComputableInPolyTime
      (fun x : (List Bool × List Bool) × Bool =>
        ((coinPartyPort.queryDecoder.decode x.1.1).2 ^^ x.2) :: x.1.2)
      (encProd (encProd encBits encBits) encBool) encBits :=
    ComputableInPolyTime.bitsAppend hhead htail
  exact hfst.prod hsnd

private theorem coinStore_onInput_isPPTOn :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep coinPartyPort bitsWordCodec
        fun q => coinStore.onInput q.1 q.2) := by
  have hcond : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide ((coinPartyPort.queryDecoder.decode p.1).1 = 0))
      (encProd encBits encBits) encBool := by
    have hfin : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
        (encFinite (Fin 2)) encBool :=
      ComputableInPolyTime.of_finite (fun i : Fin 2 => decide (i = 0))
    exact hfin.comp ((WordPort.computable_partyIndex coinInputPort).comp
      (ComputableInPolyTime.fst encBits encBits))
  have hno : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => pure (coinPartyPort.reply (some p.2), p.2)) := by
    have hrep : ComputableInPolyTime
        (fun p : List Bool × List Bool => coinPartyPort.reply (some p.2))
        (encProd encBits encBits) encBits := by
      have hsome : ComputableInPolyTime
          (fun p : List Bool × List Bool => some p.2)
          (encProd encBits encBits) (encSilentOption encBits) := by
        fun_prop
      exact (ComputableInPolyTime.of_eq (encIn := encSilentOption encBits) (encOut := encBits)
        (f := coinPartyPort.reply) (fun _ => rfl)).comp hsome
    have hstate : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encProd encBits encBits) encBits := by
      fun_prop
    exact (hrep.prod hstate).isPPTOn
  refine (IsPPTOn.ite (condition := fun p => (coinPartyPort.queryDecoder.decode p.1).1 = 0)
    hcond isPPTOn_coinWriteStep hno).congr fun p => ?_
  dsimp only [IdealFunctionality.wordStep]
  by_cases hi : (coinPartyPort.queryDecoder.decode p.1).1 = 0
  · simp only [hi, ↓reduceIte, ProbComp.eval_map]
    change _ = PMF.map (fun result : Option (List Bool) × List Bool =>
      (coinPartyPort.reply result.1, encBits result.2))
      ((coinStore.onInput 0 (coinPartyPort.queryDecoder.decode p.1).2).run p.2).eval
    rw [coinStore_onInput_zero_eval]
    rw [PMF.map_comp]
    rfl
  · have hi1 : (coinPartyPort.queryDecoder.decode p.1).1 = 1 := by omega
    simp only [hi, ↓reduceIte, ProbComp.eval_pure, ProbComp.eval_map]
    rw [hi1]
    change _ = PMF.map (fun result : Option (List Bool) × List Bool =>
      (coinPartyPort.reply result.1, encBits result.2))
      ((coinStore.onInput 1 (coinPartyPort.queryDecoder.decode p.1).2).run p.2).eval
    rw [coinStore_onInput_one_eval]
    rw [PMF.pure_map]
    rfl

private noncomputable def coinStoreCert :
    IdealFunctionality.PPTCertificate coinStore coinPartyPort unitPort where
  stateCodec := bitsWordCodec
  init := by
    change IsPPTOn (encProd encUnary (encFinite (Finset (Fin 2)))) encBits (fun _ => pure [])
    exact (ComputableInPolyTime.const []).isPPTOn
  onInput := coinStore_onInput_isPPTOn
  onBackdoor := by
    have hf : ComputableInPolyTime
        (fun p : List Bool × List Bool => (unitPort.reply (), p.2))
        (encProd encBits encBits) (encProd encBits encBits) := by
      fun_prop
    exact hf.isPPTOn.congr fun p => by
      simp only [IdealFunctionality.wordStep, ProbComp.eval_pure, ProbComp.eval_map]
      change _ = PMF.map (fun result : Unit × List Bool =>
        (unitPort.reply result.1, encBits result.2))
        ((coinStore.onBackdoor (unitPort.queryDecoder.decode p.1)).run p.2).eval
      rw [coinStore_onBackdoor_eval, PMF.pure_map]
      rfl
  normalize := ComputableInPolyTime.id'
  growth _ := 1
  growth_poly := PolyBounded.const 1
  preserve_onInput req s result hr := by
    by_cases hi : (coinPartyPort.queryDecoder.decode req).1 = 0
    · rw [hi, coinStore_onInput_zero_support] at hr
      rcases hr with ⟨c, _, hs⟩
      have hlen : (result.2 : List Bool).length = (s : List Bool).length + 1 :=
        (congrArg List.length hs).trans List.length_cons
      change (result.2 : List Bool).length ≤ (s : List Bool).length + 1
      omega
    · have hi1 : (coinPartyPort.queryDecoder.decode req).1 = 1 := by omega
      rw [hi1, coinStore_onInput_one_support] at hr
      change (result.2 : List Bool).length ≤ (s : List Bool).length + 1
      rw [hr.2]
      omega
  preserve_onBackdoor req s result hr := by
    rw [coinStore_onBackdoor_support] at hr
    change (result.2 : List Bool).length ≤ (s : List Bool).length + 1
    rw [hr.2]
    omega

/-- `coinStore` is a strict-PPT ideal functionality. -/
public theorem coinStore_isPPT : coinStore.IsPPT coinPartyPort unitPort :=
  ⟨coinStoreCert⟩

/-- Lifting `coinStore` via `IdealFunctionality.IsPPT.toProtocol` yields a strict-PPT protocol. -/
public theorem coinStore_toProtocol_isPPT : coinStore.toProtocol.IsPPT coinPartyPort unitPort :=
  coinStore_isPPT.toProtocol

-- `IdealFunctionality.PPTCertificate.toProtocol` preserves `cert.stateCodec` definitionally and
-- realizes `IdealFunctionality.IsPPT.toProtocol`.
example :
    coinStoreCert.toProtocol.codec = (fun _ _ => bitsWordCodec) ∧
      (⟨coinStoreCert.toProtocol⟩ : coinStore.toProtocol.IsPPT coinPartyPort unitPort) =
        coinStore_toProtocol_isPPT :=
  ⟨rfl, rfl⟩

/-- The dummy adversary forwarding `Unit / Unit` is strict PPT. -/
theorem dummyAdversary_isPPT : (dummyAdversary 2 Unit Unit).IsPPT unitPort unitPort :=
  Adversary.isPPT_dummyAdversary 2 unitPort

/-! ### 2. Non-vacuity: real coins, strict state growth, and state-dependent replies -/

private def coinStoreCodec : StateCodec coinStore.toProtocol := fun _ _ => bitsWordCodec

/-- A party-`0` store activation from `[false, true]` has two distinct supported next states
`[true, false, true]` and `[false, false, true]` (real coins), both strictly longer than the
input state (`3 > 2`), showing `growth = 0` cannot satisfy `PPTCertificate.preserve`. -/
theorem coinStore_state_grows_two_outcomes :
    let p : PPTParam 2 := ⟨1, 4, ∅⟩
    let req := (Sum.inl (), coinPartyPort.query ((0 : Fin 2), true))
    let s : List Bool := [false, true]
    (coinPartyPort.reply none, [true, false, true]) ∈
      OracleComp.support (wordHandle coinStore.toProtocol WordInterface.empty
        (WordInterface.protocol coinPartyPort unitPort) coinStoreCodec p req s) ∧
    (coinPartyPort.reply none, [false, false, true]) ∈
      OracleComp.support (wordHandle coinStore.toProtocol WordInterface.empty
        (WordInterface.protocol coinPartyPort unitPort) coinStoreCodec p req s) := by
  have hmem : ∀ c : Bool,
      (coinPartyPort.reply none, (true ^^ c) :: [false, true]) ∈
        OracleComp.support (wordHandle coinStore.toProtocol WordInterface.empty
          (WordInterface.protocol coinPartyPort unitPort) coinStoreCodec ⟨1, 4, ∅⟩
          (Sum.inl (), coinPartyPort.query ((0 : Fin 2), true)) [false, true]) := by
    intro c
    have hdec : coinPartyPort.queryDecoder.decode (coinPartyPort.query ((0 : Fin 2), true)) =
        ((0 : Fin 2), true) := coinPartyPort.queryDecoder.decode_enc ((0 : Fin 2), true)
    have hsupp : ((none : Option (List Bool)), ((true ^^ c) :: [false, true] : coinStore.State)) ∈
        ((coinStore.onInput (0 : Fin 2) true).run ([false, true] : coinStore.State)).eval.support :=
      (coinStore_onInput_zero_support true [false, true] _).2 ⟨c, rfl, rfl⟩
    simp only [wordHandle, IdealFunctionality.toProtocol, WordInterface.protocol,
      WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_sample, OracleComp.mem_supportWith_map_iff]
    refine ⟨(none, ((true ^^ c) :: [false, true] : coinStore.State)), ?_, rfl⟩
    change _ ∈ OracleComp.support (ProbOracleComp.sample _)
    rw [ProbOracleComp.support_sample, hdec]
    exact hsupp
  exact ⟨hmem false, hmem true⟩

/-- A party-`1` poll activation returns a reply encoding `some s` of length `s.length + 1`,
unbounded in `(p, request)` alone: no state-independent reply bound certifies `coinStore`. -/
theorem coinStore_reply_grows_with_state (s : List Bool) :
    let p : PPTParam 2 := ⟨1, 4, ∅⟩
    let req := (Sum.inl (), coinPartyPort.query ((1 : Fin 2), false))
    (coinPartyPort.reply (some s), s) ∈
      OracleComp.support (wordHandle coinStore.toProtocol WordInterface.empty
        (WordInterface.protocol coinPartyPort unitPort) coinStoreCodec p req s) ∧
    (coinPartyPort.reply (some s)).length = s.length + 1 := by
  refine ⟨?_, ?_⟩
  · have hdec : coinPartyPort.queryDecoder.decode (coinPartyPort.query ((1 : Fin 2), false)) =
        ((1 : Fin 2), false) := coinPartyPort.queryDecoder.decode_enc ((1 : Fin 2), false)
    have hsupp : ((some s : Option (List Bool)), (s : coinStore.State)) ∈
        ((coinStore.onInput (1 : Fin 2) false).run (s : coinStore.State)).eval.support :=
      (coinStore_onInput_one_support false s _).2 ⟨rfl, rfl⟩
    simp only [wordHandle, IdealFunctionality.toProtocol, WordInterface.protocol,
      WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_sample, OracleComp.mem_supportWith_map_iff]
    refine ⟨(some s, (s : coinStore.State)), ?_, rfl⟩
    change _ ∈ OracleComp.support (ProbOracleComp.sample _)
    rw [ProbOracleComp.support_sample, hdec]
    exact hsupp
  · simp [coinPartyPort, WordPort.party, coinInputPort, encSilentOption_some, encBits_apply]

/-! ### 3. Interactive environment witness and `SubstitutionGrowth` integration -/

/-- Environment making two party calls (store `true` at party `0`, poll at party `1`) and one
adversary call, outputting the head bit of the polled list (or `false`). -/
private def coinEnv : Environment 2 Bool (List Bool) Unit Unit :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), true))
    let polled ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), false))
    let _ ← ProbOracleComp.query (Sum.inr ())
    return match polled with
      | some (b :: _) => b
      | _ => false

private noncomputable def coinExec :=
  WordInterface.exec coinPartyPort unitPort

private noncomputable def coinConstQuery (q : (Fin 2 × Bool) ⊕ Unit) (e : EnvParam) :
    FunctionOracleComp coinExec.Channel (List Bool) :=
  coinExec.reply q <$>
    ProbOracleComp.lowerWith coinExec e.replyBound (ProbOracleComp.query q)

private theorem isOraclePPTOn_coinConstQuery (q : (Fin 2 × Bool) ⊕ Unit) :
    IsOraclePPTOn encEnvParam encBits (coinConstQuery q) :=
  coinExec.isOraclePPTOn_lowerWith_query
    (query := fun _ : EnvParam => q)
    (limit := fun e => e.replyBound)
    (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)
    (by fun_prop)

/-- `coinEnv` is uniform strict oracle PPT (`Environment.IsPPT`). -/
theorem coinEnv_isPPT : coinEnv.IsPPT coinPartyPort unitPort := by
  let q1 := coinConstQuery (Sum.inl ((0 : Fin 2), true))
  let q2 : EnvParam → List Bool → FunctionOracleComp coinExec.Channel (List Bool) :=
    fun e _ => coinConstQuery (Sum.inl ((1 : Fin 2), false)) e
  let q3 : EnvParam → List Bool → FunctionOracleComp coinExec.Channel (List Bool) :=
    fun e _ => coinConstQuery (Sum.inr ()) e
  have hq1 : IsOraclePPTOn encEnvParam encBits q1 := isOraclePPTOn_coinConstQuery _
  have hq2 : IsOraclePPTOn (encProd encEnvParam encBits) encBits (fun x => q2 x.1 x.2) :=
    (isOraclePPTOn_coinConstQuery _).preprocess (ComputableInPolyTime.fst encEnvParam encBits)
  have hq3 : IsOraclePPTOn (encProd encEnvParam encBits) encBits (fun x => q3 x.1 x.2) :=
    (isOraclePPTOn_coinConstQuery _).preprocess (ComputableInPolyTime.fst encEnvParam encBits)
  have h12 : IsOraclePPTOn encEnvParam encBits (fun e => q1 e >>= q2 e) :=
    hq1.bind_with (second := q2) hq2
  have hpost : ComputableInPolyTime
      (fun pair : (EnvParam × List Bool) × List Bool =>
        match coinPartyPort.replyDecoder.decode pair.1.2 with
        | some (b :: _) => b
        | _ => false)
      (encProd (encProd encEnvParam encBits) encBits) encBool := by
    have hproj : ComputableInPolyTime
        (fun pair : (EnvParam × List Bool) × List Bool => pair.1.2)
        (encProd (encProd encEnvParam encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encEnvParam encBits).comp
        (ComputableInPolyTime.fst (encProd encEnvParam encBits) encBits)
    have hdec : ComputableInPolyTime
        (fun pair : (EnvParam × List Bool) × List Bool =>
          coinPartyPort.replyDecoder.decode pair.1.2)
        (encProd (encProd encEnvParam encBits) encBits) (encSilentOption encBits) :=
      coinPartyPort.replyDecoder.computableInPolyTime.comp hproj
    have hlist : ComputableInPolyTime
        (fun pair : (EnvParam × List Bool) × List Bool =>
          (coinPartyPort.replyDecoder.decode pair.1.2).getD [])
        (encProd (encProd encEnvParam encBits) encBits) encBits :=
      (ComputableInPolyTime.optionGetD encBits).comp
        (hdec.prod (ComputableInPolyTime.const []))
    have hhead : ComputableInPolyTime
        (fun pair : (EnvParam × List Bool) × List Bool =>
          ((coinPartyPort.replyDecoder.decode pair.1.2).getD []).getD 0 false)
        (encProd (encProd encEnvParam encBits) encBits) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hlist (ComputableInPolyTime.const 0) false
    have heq : (fun pair : (EnvParam × List Bool) × List Bool =>
        ((coinPartyPort.replyDecoder.decode pair.1.2).getD []).getD 0 false) =
      (fun pair : (EnvParam × List Bool) × List Bool =>
        match coinPartyPort.replyDecoder.decode pair.1.2 with
        | some (b :: _) => b
        | _ => false) := by
      funext pair
      cases coinPartyPort.replyDecoder.decode pair.1.2 with
      | none => rfl
      | some l => cases l <;> rfl
    exact heq ▸ hhead
  have h3out : IsOraclePPTOn (encProd encEnvParam encBits) encBool fun x =>
      (fun _ => match coinPartyPort.replyDecoder.decode x.2 with
        | some (b :: _) => b
        | _ => false) <$> q3 x.1 x.2 := by
    refine (hq3.keep_input.map hpost).congr fun x State oracle s => ?_
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  have h123 : IsOraclePPTOn encEnvParam encBool fun e =>
      (q1 e >>= q2 e) >>= fun w =>
        (fun _ => match coinPartyPort.replyDecoder.decode w with
          | some (b :: _) => b
          | _ => false) <$> q3 e w :=
    h12.bind_with h3out
  refine h123.congr fun e State oracle s => ?_
  have hdec : ∀ r : Option (List Bool),
      coinPartyPort.replyDecoder.decode
        (coinExec.reply (Sum.inl ((1 : Fin 2), false)) r) = r :=
    fun r => coinPartyPort.replyDecoder.decode_enc r
  simp only [q1, q2, q3, coinConstQuery, coinEnv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_apply, hdec]
  rfl

/-- Direct end-to-end instantiation of `Environment.IsPPT.isOraclePPTOn_run_wordHandle`:
`wordRun` executing `coinEnv` against `coinStore.toProtocol` is uniform strict oracle PPT. -/
theorem coinEnv_run_coinStore_wordHandle_isOraclePPTOn :
    ∃ cert : PPTCertificate coinStore.toProtocol WordInterface.empty
      (WordInterface.protocol coinPartyPort unitPort),
      IsOraclePPTOn (Operation := WordInterface.empty.Channel) encEnvParam encBool
        (wordRun coinStore.toProtocol WordInterface.empty coinPartyPort unitPort
          cert.codec coinEnv (fun e => ⟨e.secParam, e.replyBound, ∅⟩) id) := by
  rcases coinStore_toProtocol_isPPT with ⟨cert⟩
  have hconst : ComputableInPolyTime (fun _ : EnvParam => (∅ : Finset (Fin 2)))
      encEnvParam (encFinite (Finset (Fin 2))) :=
    ComputableInPolyTime.const ∅
  exact ⟨cert, coinEnv_isPPT.isOraclePPTOn_run_wordHandle cert (by fun_prop)
    (ComputableInPolyTime.of_eq fun _ => rfl)⟩

/-- Empty function oracle on `WordInterface.empty`. -/
@[expose] public noncomputable def emptyFunctionOracle :
    WordInterface.empty.Channel × List Bool → StateT Unit PMF (List Bool)
  | cw, _ => cw.1.elim

private theorem runWith_lowerWith_empty_sample {α : Type} (k : ℕ) (p : ProbComp α) :
    ProbOracleComp.runWith emptyFunctionOracle
        (ProbOracleComp.lowerWith WordInterface.empty k (ProbOracleComp.sample p)) () =
      p.eval.map (·, ()) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample, ProbOracleComp.runWith_sample]

/-- Observable `wordRun` witness: for any `PPTCertificate` of `coinStore.toProtocol`, running
`coinEnv` through `wordRun` with fitting `replyBound = 2` delivers the fair stored coin to the
environment (`PMF` probability `1 / 2` on `true`), whereas truncating at `replyBound = 1` drops the
stored bit and forces `false` (probability `0` on `true`). -/
theorem coinStore_wordRun_delivers_coin
    (cert : PPTCertificate coinStore.toProtocol WordInterface.empty
      (WordInterface.protocol coinPartyPort unitPort))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.runWith emptyFunctionOracle
      (wordRun coinStore.toProtocol WordInterface.empty coinPartyPort unitPort
        cert.codec coinEnv (fun e => ⟨e.secParam, e.replyBound, ∅⟩) id ⟨κ, 2, z⟩) () (true, ()) =
      (1 / 2 : ENNReal) ∧
    ProbOracleComp.runWith emptyFunctionOracle
      (wordRun coinStore.toProtocol WordInterface.empty coinPartyPort unitPort
        cert.codec coinEnv (fun e => ⟨e.secParam, e.replyBound, ∅⟩) id ⟨κ, 1, z⟩) () (true, ()) =
      0 := by
  have hrun (k : ℕ) :
      ProbOracleComp.runWith emptyFunctionOracle
        (wordRun coinStore.toProtocol WordInterface.empty coinPartyPort unitPort
          cert.codec coinEnv (fun e => ⟨e.secParam, e.replyBound, ∅⟩) id ⟨κ, k, z⟩) () =
        (ProbComp.uniform Bool).eval.map (fun c =>
          (match coinPartyPort.replyDecoder.decode
              (List.take k (coinPartyPort.reply (some [true ^^ c]))) with
          | some (b :: _) => b
          | _ => false, ())) := by
    have hproto0 (s : (coinStore.toProtocol κ ∅).State) :
        ProbOracleComp.runWith emptyFunctionOracle
          (ProbOracleComp.lowerWith WordInterface.empty k
            ((coinStore.toProtocol κ ∅).handle
              (Sum.inl (coinPartyPort.queryDecoder.decode
                (coinPartyPort.query ((0 : Fin 2), true))))
              s)) () =
          PMF.map (fun c : Bool =>
              (((none : Option (List Bool)),
                (((true ^^ c) :: (s : List Bool)) : (coinStore.toProtocol κ ∅).State)), ()))
            (ProbComp.uniform Bool).eval := by
      let s' : List Bool := s
      let q0 := coinPartyPort.queryDecoder.decode (coinPartyPort.query ((0 : Fin 2), true))
      have hq0 : q0 = ((0 : Fin 2), true) := coinPartyPort.queryDecoder.decode_enc _
      change ProbOracleComp.runWith emptyFunctionOracle
          (ProbOracleComp.lowerWith WordInterface.empty k
            (ProbOracleComp.sample ((coinStore.onInput q0.1 q0.2).run s'))) () = _
      rw [hq0, runWith_lowerWith_empty_sample]
      dsimp only
      rw [coinStore_onInput_zero_eval]
      refine Eq.trans (PMF.map_comp
        (fun c : Bool => ((none : Option (List Bool)), (true ^^ c) :: s'))
        (ProbComp.uniform Bool).eval (fun x => (x, ()))) ?_
      rfl
    have hproto1 (s : (coinStore.toProtocol κ ∅).State) :
        ProbOracleComp.runWith emptyFunctionOracle
          (ProbOracleComp.lowerWith WordInterface.empty k
            ((coinStore.toProtocol κ ∅).handle
              (Sum.inl (coinPartyPort.queryDecoder.decode
                (coinPartyPort.query ((1 : Fin 2), false))))
              s)) () =
          PMF.pure (((some (s : List Bool) : Option (List Bool)), s), ()) := by
      let s' : List Bool := s
      let q1 := coinPartyPort.queryDecoder.decode (coinPartyPort.query ((1 : Fin 2), false))
      have hq1 : q1 = ((1 : Fin 2), false) := coinPartyPort.queryDecoder.decode_enc _
      change ProbOracleComp.runWith emptyFunctionOracle
          (ProbOracleComp.lowerWith WordInterface.empty k
            (ProbOracleComp.sample ((coinStore.onInput q1.1 q1.2).run s'))) () = _
      rw [hq1, runWith_lowerWith_empty_sample, coinStore_onInput_one_eval]
      exact PMF.pure_map (fun x : Option (List Bool) × List Bool => (x, ())) (some s', s')
    have hprotoU (s : (coinStore.toProtocol κ ∅).State) :
        ProbOracleComp.runWith emptyFunctionOracle
          (ProbOracleComp.lowerWith WordInterface.empty k
            ((coinStore.toProtocol κ ∅).handle (Sum.inr ()) s)) () =
          PMF.pure (((), s), ()) := by
      let s' : List Bool := s
      change ProbOracleComp.runWith emptyFunctionOracle
          (ProbOracleComp.lowerWith WordInterface.empty k
            (ProbOracleComp.sample ((coinStore.onBackdoor ()).run s'))) () = _
      rw [runWith_lowerWith_empty_sample, coinStore_onBackdoor_eval]
      exact PMF.pure_map (fun x : Unit × List Bool => (x, ())) ((), s')
    let sInit : (coinStore.toProtocol κ ∅).State := ([] : List Bool)
    have hinit : (coinStore.toProtocol κ ∅).init = pure sInit := rfl
    simp only [wordRun, hinit, map_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_bind]
    simp only [wordRunFrom, coinEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [wordHandle, StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_pure]
    dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map, Sum.elim,
      Function.comp_apply]
    simp only [(cert.codec κ ∅).decode_enc, hproto0, hproto1, hprotoU]
    simp only [PMF.bind_map, PMF.map_bind, PMF.pure_bind, PMF.pure_map,
      Prod.map, Function.comp_def, id_eq, (cert.codec κ ∅).decode_enc]
    change ((PMF.map (Prod.map
        (fun result : Option (List Bool) × (coinStore.toProtocol κ ∅).State =>
          (coinPartyPort.reply result.1, (cert.codec κ ∅).enc result.2)) id)
        (PMF.map (fun c : Bool =>
          (((none : Option (List Bool)),
            ((true ^^ c) :: (sInit : List Bool) : (coinStore.toProtocol κ ∅).State)), ()))
          (ProbComp.uniform Bool).eval)).bind fun a =>
      PMF.pure
        (match coinPartyPort.replyDecoder.decode
            (List.take k (coinPartyPort.reply (some ((cert.codec κ ∅).decode a.1.2)))) with
        | some (b :: _) => b
        | _ => false, ())) = _
    rw [PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def, Prod.map, id_eq, (cert.codec κ ∅).decode_enc, sInit]
    exact PMF.bind_pure_comp _ _
  refine ⟨?_, ?_⟩
  · rw [hrun 2]
    have hfit : ∀ x : Bool,
        coinPartyPort.replyDecoder.decode
          (List.take 2 (coinPartyPort.reply (some [x]))) = some [x] := by
      intro x
      have hlen : (coinPartyPort.reply (some [x])).length = 2 := by
        simp [coinPartyPort, WordPort.party, coinInputPort, encSilentOption_some, encBits_apply]
      rw [List.take_of_length_le (by omega), coinPartyPort.replyDecoder.decode_enc]
    simp only [hfit, Bool.true_xor, PMF.map_apply, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply, Fintype.card_bool]
    have hsum : (∑ x : Bool, if (true, ()) = (!x, ()) then (2⁻¹ : ENNReal) else 0) =
        (2⁻¹ : ENNReal) := by
      rw [Fintype.sum_bool]
      simp
    simp [one_div]
  · rw [hrun 1]
    have htrunc : ∀ x : Bool,
        coinPartyPort.replyDecoder.decode
          (List.take 1 (coinPartyPort.reply (some [x]))) = some [] := by
      intro x
      cases x <;> rfl
    simp only [htrunc, PMF.map_apply]
    simp

end CoinStoreWitness

/-! ### 4. `PPTParam.replyBound` matters at machine level -/

section ReplyBoundWitness

private noncomputable def tripleOracle : (q : Unit) → StateT Unit PMF (List Bool)
  | (), s => PMF.pure ([true, true, true], s)

/-- Machine-level witness that `PPTParam.replyBound` changes the lowered activation of
`dummyAdversary 2 Unit (List Bool)`: for any `PPTCertificate` of the dummy adversary, running
`wordHandle` against `tripleOracle` truncates to `[true, true]` at `replyBound = 2`, fits and
returns `[true, true, true]` at `replyBound = 3`, and the two distributions differ. -/
theorem dummyAdversary_wordHandle_replyBound_truncates_and_fits
    (cert : PPTCertificate (dummyAdversary 2 Unit (List Bool))
      (WordInterface.net bitsPort) (WordInterface.net bitsPort)) :
      let pTrunc : PPTParam 2 := ⟨1, 2, ∅⟩
      let pFit : PPTParam 2 := ⟨1, 3, ∅⟩
      let state0 := (cert.codec 1 ∅).enc PUnit.unit
      ProbOracleComp.runWith ((WordInterface.net bitsPort).encodeOracle tripleOracle)
        (wordHandle (dummyAdversary 2 Unit (List Bool))
          (WordInterface.net bitsPort) (WordInterface.net bitsPort)
          cert.codec pTrunc ((), []) state0) () =
        PMF.pure (([true, true], state0), ()) ∧
      ProbOracleComp.runWith ((WordInterface.net bitsPort).encodeOracle tripleOracle)
        (wordHandle (dummyAdversary 2 Unit (List Bool))
          (WordInterface.net bitsPort) (WordInterface.net bitsPort)
          cert.codec pFit ((), []) state0) () =
        PMF.pure (([true, true, true], state0), ()) ∧
      ProbOracleComp.runWith ((WordInterface.net bitsPort).encodeOracle tripleOracle)
        (wordHandle (dummyAdversary 2 Unit (List Bool))
          (WordInterface.net bitsPort) (WordInterface.net bitsPort)
          cert.codec pTrunc ((), []) state0) () ≠
      ProbOracleComp.runWith ((WordInterface.net bitsPort).encodeOracle tripleOracle)
        (wordHandle (dummyAdversary 2 Unit (List Bool))
          (WordInterface.net bitsPort) (WordInterface.net bitsPort)
          cert.codec pFit ((), []) state0) () := by
  have hrun : ∀ k : ℕ,
      ProbOracleComp.runWith ((WordInterface.net bitsPort).encodeOracle tripleOracle)
        (wordHandle (dummyAdversary 2 Unit (List Bool))
          (WordInterface.net bitsPort) (WordInterface.net bitsPort)
          cert.codec ⟨1, k, ∅⟩ ((), []) ((cert.codec 1 ∅).enc PUnit.unit)) () =
        PMF.pure ((List.take k [true, true, true], (cert.codec 1 ∅).enc PUnit.unit), ()) := by
    intro k
    simp only [wordHandle, dummyAdversary, Machine.id, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      WordInterface.encodeOracle_apply]
    simp only [WordInterface.net, bitsPort, tripleOracle, Decoder.bits, encBits_apply,
      PMF.pure_bind, PMF.pure_map, id_eq]
    exact congrArg
      (fun u => PMF.pure ((List.take k [true, true, true], (cert.codec 1 ∅).enc u), ()))
      ((cert.codec 1 ∅).decode_enc PUnit.unit)
  refine ⟨hrun 2, hrun 3, ?_⟩
  rw [hrun 2, hrun 3]
  intro h
  have hv := congrArg (fun p => p (([true, true], (cert.codec 1 ∅).enc PUnit.unit), ())) h
  simp at hv

end ReplyBoundWitness

/-! ### 5. `hComProtocol0Word_isPPT` and `steadyAdversaryAdmissible_hComSim0Word` -/

section HCom0PPTAndSteady

private def hCom0Cap (κ : ℕ) : ℕ := κ + 2

private theorem computable_hCom0Cap : ComputableInPolyTime hCom0Cap encUnary encUnary := by
  unfold hCom0Cap
  realize_ppt

-- At `cap κ = κ + 2`, `hComProtocol0Word_isPPT` (and its party swap via `embedPair`),
-- `steadyAdversaryAdmissible_hComSim0Word` (composed as a steady caller via `isPPT_compSim`),
-- and `hComWordDummyWitness` line up on `hComCompNetPort` and `hComRealNetPort` without conversion.
example :
    (hComProtocol0Word hCom0Cap).IsPPT hcomPartyPort hComCompNetPort ∧
      ((hComProtocol0Word hCom0Cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)).IsPPT
        hcomPartyPort hComCompNetPort ∧
      SteadyAdversaryAdmissible hComIdealNetPort hComRealNetPort (hComSim0Word hCom0Cap) ∧
      (compSim (dummyAdversary 2 _ _) (hComSim0Word hCom0Cap)).IsPPT
        hComIdealNetPort hComRealNetPort ∧
      Computational.Witness hcomPartyPort hComRealNetPort (hComSource hComRealNetPort)
        (hComTarget (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
        (hComProtocol0Word hCom0Cap) (fHComWord 0 hCom0Cap).toProtocol
        (dummyAdversary 2 _ _) (hComSim0Word hCom0Cap) := by
  have hπ := hComProtocol0Word_isPPT computable_hCom0Cap
  obtain ⟨certπ⟩ := hπ
  have hS := steadyAdversaryAdmissible_hComSim0Word computable_hCom0Cap
  exact ⟨⟨certπ⟩, ⟨certπ.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)⟩, hS,
    hS.isPPT_compSim (Adversary.isPPT_dummyAdversary 2 hComIdealNetPort),
    hComWordDummyWitness computable_hCom0Cap⟩

-- Non-vacuity of `steadyAdversaryAdmissible_hComSim0Word`: the certified growth is invariant under
-- changing `replyBound`, and the outgoing request-cost budget is strictly positive on a
-- corrupt-committer `recvCommit` activation (which emits ideal-network queries).
example (w : List Bool) :
    (∃ cert : PPTCertificate (hComSim0Word hCom0Cap)
        (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort),
      cert.growth ⟨1, 1000, ∅⟩ w = cert.growth ⟨1, 0, ∅⟩ w) ∧
    (∃ budget : PPTParam 2 → List Bool → ℕ,
      ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
        (encProd (encPPTParam 2) encBits) encUnary ∧
      (∀ p req s, OracleComp.IsCostBounded (WordInterface.net hComIdealNetPort).requestCost
        (((hComSim0Word hCom0Cap p.secParam p.corrupted).handle
          (hComRealNetPort.queryDecoder.decode req)).run s) (budget p req)) ∧
      1 ≤ budget ⟨1, 0, {0}⟩ (hComRealNetPort.query (.inr (.outer (.recvCommit 0 true))))) ∧
    ¬ OracleComp.IsCostBounded (WordInterface.net hComIdealNetPort).requestCost
        (((hComSim0Word hCom0Cap 1 {0}).handle
          (hComRealNetPort.queryDecoder.decode
            (hComRealNetPort.query (.inr (.outer (.recvCommit 0 true)))))).run
          ({ setupPassed := true } : HCom.HComSimWordState)) 0 := by
  obtain ⟨⟨cert, hsteady⟩, budget, hbudget, hsends⟩ :=
    steadyAdversaryAdmissible_hComSim0Word computable_hCom0Cap
  let s : HCom.HComSimWordState := { setupPassed := true }
  have hpos : ∀ b : ℕ,
      OracleComp.IsCostBounded (WordInterface.net hComIdealNetPort).requestCost
        (((hComSim0Word hCom0Cap 1 {0}).handle
          (hComRealNetPort.queryDecoder.decode
            (hComRealNetPort.query (.inr (.outer (.recvCommit 0 true)))))).run s) b → 1 ≤ b := by
    intro b hc
    rw [hComRealNetPort.queryDecoder.decode_enc] at hc
    dsimp only [hComSim0Word, StateT.run, HCom.HComSimWordState.netHandle,
      HCom.HComSimWordState.netRecvCommit, hCom0Cap, s] at hc
    have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    simp only [h1, h0, decide_false, decide_true, Bool.not_true, Bool.or_self,
      List.lookup_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      show (0 : ℕ) < 1 + 2 by omega] at hc
    have hc' := (OracleComp.isCostBounded_map_iff _ _ _).mp hc
    change OracleComp.IsCostBounded _
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ((0 : Fin 2), HComInput.commit 0 _))) _) _ at hc'
    exact (Nat.succ_le_succ (Nat.zero_le _)).trans
      (OracleComp.IsCostBounded.liftBind_iff.mp hc').1
  exact ⟨⟨cert, le_antisymm (hsteady ⟨1, 0, ∅⟩ 1000 w) (hsteady ⟨1, 1000, ∅⟩ 0 w)⟩,
    ⟨budget, hbudget, hsends,
      hpos _ (hsends ⟨1, 0, {0}⟩ (hComRealNetPort.query (.inr (.outer (.recvCommit 0 true)))) s)⟩,
    fun hzero => Nat.not_succ_le_zero 0 (hpos 0 hzero)⟩

-- Sharp boundary: replacing `composeDynWord` with function-state `composeDyn` gives an uncountable
-- session table `ℕ → Option FixedLenOTState`, so no `WordCodec` or `Protocol.IsPPT` exists.
example :
    ¬ (composeDyn (hComHybrid0Word hCom0Cap) (fotFixedLen (hComOTLen hCom0Cap)).toProtocol).IsPPT
      hcomPartyPort hComCompNetPort := by
  rintro ⟨cert⟩
  let emb : (ℕ → Bool) → List Bool := fun f =>
    (cert.codec 0 ∅).enc ({}, fun k => if f k then some {} else none)
  have hinj : Function.Injective emb := fun f g h => funext fun k => by
    have hk := congrFun (congrArg Prod.snd ((cert.codec 0 ∅).enc.injective h)) k
    cases hf : f k <;> cases hg : g k <;> simp [hf, hg] at hk ⊢
  have : Countable (ℕ → Bool) := hinj.countable
  classical
  obtain ⟨e, he⟩ := exists_injective_nat (ℕ → Bool)
  let surj : ℕ → (ℕ → Bool) := fun n =>
    if h : ∃ f, e f = n then Classical.choose h else fun _ => false
  have hsurj : Function.Surjective surj := fun f => ⟨e f, by
    dsimp only [surj]
    rw [dite_eq_left ⟨f, rfl⟩]
    exact he (Classical.choose_spec (⟨f, rfl⟩ : ∃ g, e g = e f))⟩
  obtain ⟨n, hn⟩ := hsurj fun k => !(surj k k)
  have hd := congrFun hn n
  cases h : surj n n <;> simp [h] at hd

end HCom0PPTAndSteady

/-! ### 6. `HCom.WordExecCut` (`Profile.execCut` target hardening, `#1212`, `#10521`) -/

section HComWordExecCut

open Cslib.Crypto
open scoped NNReal

private abbrev HComWordRealQ := RoutedNetQ 2 HComInput HComCompNetQ
private abbrev HComWordRealR := RoutedNetR HComOutput HComCompNetR

/-- Interactive `(κ, z)`-scaling environment: polls party `1` on a linear-opening list of length
`κ + z.length`, submits a commitment for party `0` at slot `κ + z.length` with bit `z.headD false`,
sends the control query `mkQ κ z`, and returns whether the poll replied or `z.headD false` holds. -/
private def hcomScaleEnvOn {Q R : Type} (mkQ : ℕ → List Bool → Q) :
    Environment 2 HComInput HComOutput Q R := fun κ z => do
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((1 : Fin 2), .queryOpen (List.replicate (κ + z.length) 0)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((0 : Fin 2), .commit (κ + z.length) (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr (mkQ κ z))
  pure (o.isSome || z.headD false)

private theorem computable_hcomOpenRep_query {γ : Type} {encIn : γ ↪ List Bool}
    {len : γ → ℕ} (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime
      (fun x => hcomPartyPort.query ((1 : Fin 2), .queryOpen (List.replicate (len x) 0)))
      encIn encBits := by
  have hl : ComputableInPolyTime (fun x => List.replicate (len x) (0 : ℕ))
      encIn (encList encNat) := by realize_ppt
  have hi : ComputableInPolyTime (fun x => HComInput.queryOpen (List.replicate (len x) 0))
      encIn encHComInput :=
    (ComputableInPolyTime.bitsAppend (.const [true, true, true]) hl.encoding_comp).of_enc_eq
      fun _ => rfl
  exact ((ComputableInPolyTime.const (1 : Fin 2)).prod hi).encoding_comp

private theorem computable_hcomCommit_query {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} {b : γ → Bool}
    (hid : ComputableInPolyTime id encIn encNat) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => hcomPartyPort.query ((0 : Fin 2), .commit (id x) (b x)))
      encIn encBits := by
  have hi : ComputableInPolyTime (fun x => HComInput.commit (id x) (b x)) encIn encHComInput :=
    (ComputableInPolyTime.bitsCons (.const false) (hid.prod hb).encoding_comp).of_enc_eq
      fun _ => rfl
  exact ((ComputableInPolyTime.const (0 : Fin 2)).prod hi).encoding_comp

private theorem hcomScaleEnvOn_isPPT {Q R : Type} (control : WordPort Q R)
    (mkQ : ℕ → List Bool → Q)
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (hcomScaleEnvOn mkQ).IsPPT hcomPartyPort control := by
  let iE := WordInterface.exec hcomPartyPort control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hlen : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hid : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encNat := ComputableInPolyTime.unary_to_binary.comp hlen
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hpair : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) := by realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_hcomOpenRep_query hlen) hlim
  have hq₂ := (IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_hcomCommit_query hid hb) hlim).preprocess (.fst encEnvParam encBits)
  have hq₃ := (IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (hmkQ.comp hpair) hlim).preprocess (.fst encEnvParam encBits)
  have _ := hcomPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        (hcomPartyPort.replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  let tail (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel Bool := do
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inl (), hcomPartyPort.query ((0 : Fin 2),
        .commit (e.secParam + e.aux.length) (e.aux.headD false)))
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inr (), control.query (mkQ e.secParam e.aux))
    pure ((hcomPartyPort.replyDecoder.decode w).isSome || e.aux.headD false)
  exact (hq₁.bind_with (second := tail) (hq₂.seq (hq₃.seq hfin.isOraclePPTOn))).congr
    fun e _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [hcomScaleEnvOn, tail, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem hcomScaleEnvOn_cost {Q R : Type} (control : WordPort Q R)
    (mkQ : ℕ → List Bool → Q)
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost
        (hcomScaleEnvOn (R := R) mkQ κ z) (B (κ, z)) := by
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encUnary := by realize_ppt
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encNat := ComputableInPolyTime.unary_to_binary.comp hlen
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_hcomOpenRep_query hlen
  have _ := computable_hcomCommit_query hid hb
  exact ⟨fun p =>
      ((hcomPartyPort.query ((1 : Fin 2),
        .queryOpen (List.replicate (p.1 + p.2.length) 0))).length + 1) +
      (((hcomPartyPort.query ((0 : Fin 2),
        .commit (p.1 + p.2.length) (p.2.headD false))).length + 1) +
      (((control.query (mkQ p.1 p.2)).length + 1) + 0)),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem hcomScaleEnvOn_cost_gt {Q R : Type} (control : WordPort Q R)
    (mkQ : ℕ → List Bool → Q) (κ : ℕ) (z : List Bool) {B : ℕ}
    (hB : B ≤ κ + z.length) :
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort control).requestCost
        (hcomScaleEnvOn (R := R) mkQ κ z) B := by
  intro hcost
  have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hcost).1
  change (encProd (encFinEnum (Fin 2)) encHComInput
    ((1 : Fin 2), .queryOpen (List.replicate (κ + z.length) 0))).length + 1 ≤ B at hle
  have hlist : κ + z.length ≤ (encList encNat (List.replicate (κ + z.length) 0)).length := by
    simpa only [List.length_replicate] using
      length_le_length_encList encNat (List.replicate (κ + z.length) 0)
  have hq : (encList encNat (List.replicate (κ + z.length) 0)).length ≤
      (encProd (encFinEnum (Fin 2)) encHComInput
        ((1 : Fin 2), .queryOpen (List.replicate (κ + z.length) 0))).length := by
    enc_len [encHComInput_apply, encHComInput_toSum]
  omega

private def hcomRealCtrlQ (κ : ℕ) (z : List Bool) : HComWordRealQ :=
  .inl ((0 : Fin 2), .commit κ (z.headD false))

private theorem computable_hcomRealCtrlQ :
    ComputableInPolyTime (fun p : ℕ × List Bool => hComRealNetPort.query (hcomRealCtrlQ p.1 p.2))
      (encProd encUnary encBits) encBits := by
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  exact ComputableInPolyTime.bitsCons (.const false) (computable_hcomCommit_query hid hb)

private def hcomMsgCtrlQ (κ : ℕ) (z : List Bool) : List Bool :=
  List.replicate κ true ++ z

private theorem computable_hcomMsgCtrlQ :
    ComputableInPolyTime (fun p : ℕ × List Bool => msgPort.query (hcomMsgCtrlQ p.1 p.2))
      (encProd encUnary encBits) encBits := by
  change ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true ++ p.2)
    (encProd encUnary encBits) encBits
  realize_ppt

-- Genuine `(κ, z)`-scaling of `hcomScaleEnvOn`: no constant request-cost bound holds in either `κ`
-- (at fixed `z = []`) or `z` (at fixed `κ = 0`).
private example (B : ℕ) :
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort hComRealNetPort).requestCost
        (hcomScaleEnvOn (R := HComWordRealR) hcomRealCtrlQ B []) B ∧
      ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort hComRealNetPort).requestCost
        (hcomScaleEnvOn (R := HComWordRealR) hcomRealCtrlQ 0 (List.replicate B true)) B :=
  ⟨hcomScaleEnvOn_cost_gt hComRealNetPort hcomRealCtrlQ B [] (by simp),
    hcomScaleEnvOn_cost_gt hComRealNetPort hcomRealCtrlQ 0 (List.replicate B true) (by simp)⟩

-- Positive non-vacuity across all four static corruption sets `C : Finset (Fin 2)` at
-- `cap = hCom0Cap` (`κ + 2`), with the `(κ, z)`-scaling environment and growing sampler `1 ^ κ`.
-- Exercises `hComExecCutSource`, definitional `hComSource_eligible_dummy`,
-- `hComBitOTExecCutTarget`, `hComWord_execCut_dummy_witness`,
-- `hComWord_execCut_admissible_witness`,
-- `execCap_hComProtocol0Word_of_cost`, `isPPT_ideal_exec_hComWord_execCut`, and
-- `isPPT_real_exec_hComWord_execCut`.
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 HComWordRealQ HComWordRealR
    let Z := hcomScaleEnvOn hcomRealCtrlQ
    let port := hComRealNetPort
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (hComExecCutSource port).Eligible port D ∧
    (hComExecCutSource port).Tests hcomPartyPort port D C Z ∧
    (hComBitOTExecCutTarget hCom0Cap port).Tests hcomPartyPort port (hComSim0Word hCom0Cap) C Z ∧
    (hComBitOTExecCutTarget hCom0Cap port).Tests hcomPartyPort port
      (compSim (hComSim0Word hCom0Cap) D) C Z ∧
    Computational.ExecCap hcomPartyPort hcomBackPort port (fHComWord 0 hCom0Cap).toProtocol
      (hComSim0Word hCom0Cap) C Z ∧
    Computational.ExecCap hcomPartyPort hComCompNetPort port
      (hComProtocol0Word hCom0Cap) D C Z ∧
    IsPPT encBool (fun κ z =>
      exec (fHComWord 0 hCom0Cap).toProtocol (hComSim0Word hCom0Cap) C Z κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fHComWord 0 hCom0Cap).toProtocol (compSim (hComSim0Word hCom0Cap) D) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (hComProtocol0Word hCom0Cap) D C Z κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComProtocol0Word hCom0Cap) D C Z) draw κ)
      (Computational.sampled (exec (fHComWord 0 hCom0Cap).toProtocol
        (hComSim0Word hCom0Cap) C Z) draw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComProtocol0Word hCom0Cap) D C Z) draw κ)
      (Computational.sampled (exec (fHComWord 0 hCom0Cap).toProtocol
        (compSim (hComSim0Word hCom0Cap) D) C Z) draw κ)) := by
  intro D Z port draw
  have hD : (hComExecCutSource port).Eligible port D := hComSource_eligible_dummy
  have hZppt := hcomScaleEnvOn_isPPT port hcomRealCtrlQ computable_hcomRealCtrlQ
  have hZcost := hcomScaleEnvOn_cost port hcomRealCtrlQ computable_hcomRealCtrlQ
  have hZ : (hComExecCutSource port).Tests hcomPartyPort port D C Z := ⟨hZppt, hZcost⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hdummy := hComWord_execCut_dummy_witness computable_hCom0Cap
  have hadm := hComWord_execCut_admissible_witness computable_hCom0Cap port hD
  have hcarryD := hdummy.carry C Z hZ
  exact ⟨hD, hZ, hcarryD, hadm.carry C Z hZ,
    ((Computational.Profile.tests_execCut_iff hcomPartyPort hcomBackPort port
      (fHComWord 0 hCom0Cap).toProtocol (hComSim0Word hCom0Cap) C Z).mp hcarryD).2,
    execCap_hComProtocol0Word_of_cost computable_hCom0Cap.polynomiallyBounded
      hD.1 hD.2.requestCostBounded C Z hZcost,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex hcomIn)
      (fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp computable_hCom0Cap)).toProtocol
      hZ,
    isPPT_ideal_exec_hComWord_execCut computable_hCom0Cap port hD.1 hD.2.requestCostBounded
      C hZppt hZcost,
    isPPT_real_exec_hComWord_execCut computable_hCom0Cap port hD.1 hD.2.requestCostBounded
      C hZppt hZcost,
    hdummy.close C Z hZ draw hdraw,
    hadm.close C Z hZ draw hdraw⟩

-- Concrete `RuntimeBudget`-indexed non-vacuity across all static corruption sets `C`
-- using `exists_polyRuntimeSchedule`, plus strict `< 1` error at `κ = 3` and polymorphic
-- control-port `ConcreteEmulates` / `EmulatesOn` at both `hCom0Cap` and boundary `cap = 0`.
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 HComWordRealQ HComWordRealR
    let Z := hcomScaleEnvOn hcomRealCtrlQ
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let err (κ : ℕ) : ℝ≥0 := ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (hComExecCutRuntimeSource hComRealNetPort).tester κ (budget κ) D C Z draw ∧
        (hComExecCutRuntimeTarget hCom0Cap hComRealNetPort).tester κ (budget κ)
          (compSim (hComSim0Word hCom0Cap) D) C Z draw ∧
        Game.advantage
          (Computational.sampled (exec (hComProtocol0Word hCom0Cap) D C Z) draw κ)
          (Computational.sampled (exec (fHComWord 0 hCom0Cap).toProtocol
            (compSim (hComSim0Word hCom0Cap) D) C Z) draw κ) ≤ err κ) ∧
    err 3 < 1 ∧
    Computational.ConcreteEmulates (hComExecCutRuntimeSource control)
      (hComExecCutRuntimeTarget hCom0Cap control) (hComProtocol0Word hCom0Cap)
      (fHComWord 0 hCom0Cap).toProtocol (fun _ b => b) (fun κ _ => err κ) ∧
    Computational.ConcreteEmulates (hComExecCutRuntimeSource control)
      (hComExecCutRuntimeTarget (fun _ => 0) control) (hComProtocol0Word fun _ => 0)
      (fHComWord 0 fun _ => 0).toProtocol (fun _ b => b) (fun κ _ => err κ) ∧
    Computational.EmulatesOn hcomPartyPort control (hComExecCutSource control)
      (hComBitOTExecCutTarget hCom0Cap control) (hComProtocol0Word hCom0Cap)
      (fHComWord 0 hCom0Cap).toProtocol ∧
    Computational.EmulatesOn hcomPartyPort control (hComExecCutSource control)
      (hComBitOTExecCutTarget (fun _ => 0) control) (hComProtocol0Word fun _ => 0)
      (fHComWord 0 fun _ => 0).toProtocol := by
  intro D Z draw err
  have hZppt := hcomScaleEnvOn_isPPT hComRealNetPort hcomRealCtrlQ computable_hcomRealCtrlQ
  have hZcost := hcomScaleEnvOn_cost hComRealNetPort hcomRealCtrlQ computable_hcomRealCtrlQ
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt hdraw (fun _ => 0) (.const 0)
  have hw := hComWord_execCut_concreteWitness computable_hCom0Cap hComRealNetPort
    hComSource_eligible_dummy
  have hzero : ComputableInPolyTime (fun _ : ℕ => (0 : ℕ)) encUnary encUnary := .const 0
  refine ⟨⟨budget, hpoly, fun κ => ?_⟩, by norm_num [err],
    hComWord_execCut_concreteEmulates computable_hCom0Cap control,
    hComWord_execCut_concreteEmulates hzero control,
    hComWord_emulatesOn_execCut_admissible computable_hCom0Cap control,
    hComWord_emulatesOn_execCut_admissible hzero control⟩
  have ht : (hComExecCutRuntimeSource hComRealNetPort).tester κ (budget κ) D C Z draw :=
    ⟨hZcost, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, hw.carry κ (budget κ) C Z draw ht, hw.bound κ (budget κ) C Z draw ht⟩

-- Zero-state rejection on both `hComExecCutRuntimeSource` and `hComExecCutRuntimeTarget`.
private example (cap : ℕ → ℕ) (κ : ℕ) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R)
    (S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (draw : Computational.Sampler) :
    ¬ (hComExecCutRuntimeSource control).tester κ ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩ A C Z draw ∧
    ¬ (hComExecCutRuntimeSource control).tester κ ⟨⟨1, 1, 1⟩, ⟨1, 0, 1⟩, 0, 0⟩ A C Z draw ∧
    ¬ (hComExecCutRuntimeTarget cap control).tester κ ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩ S C Z draw ∧
    ¬ (hComExecCutRuntimeTarget cap control).tester κ ⟨⟨1, 1, 1⟩, ⟨1, 0, 1⟩, 0, 0⟩ S C Z draw :=
  ⟨fun ⟨_, _, h, _⟩ => Computational.not_withinEnvControlTime_zero_states h,
    fun ⟨_, _, _, h, _⟩ => Computational.not_withinSamplerControlTime_zero_states h,
    fun ⟨_, _, h, _⟩ => Computational.not_withinEnvControlTime_zero_states h,
    fun ⟨_, _, _, h, _⟩ => Computational.not_withinSamplerControlTime_zero_states h⟩

-- Capacity-assumption-free and minimal-hypothesis checks:
-- `adversaryRequestCostBounded_hComSim0Word`, `protocolCap_fHComWord`, `execCap_fHComWord_of_cost`,
-- and `execCap_fHComWord_compSim_of_cost`
-- accept arbitrary `sender : Fin 2` and arbitrary `cap : ℕ → ℕ` (including `2 ^ κ`, which fails
-- `ComputableInPolyTime _ encUnary encUnary`, and `2 ^ (2 ^ κ)`), while `fHComWord` is not
-- globally `Machine.IsReplyBounded` because `.queryOpen ids` echoes `ids`.
private example (sender : Fin 2) (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let D_id := dummyAdversary 2 (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput))
    let Z_id := hcomScaleEnvOn (fun _ _ => (Sum.inr HComBackdoor.abort :
      RoutedNetQ 2 HComInput HComBackdoor))
    let Z_re := hcomScaleEnvOn hcomRealCtrlQ
    AdversaryRequestCostBounded hComIdealNetPort hComRealNetPort (hComSim0Word cap) ∧
    AdversaryRequestCostBounded hComIdealNetPort hComRealNetPort
      (hComSim0Word fun κ => 2 ^ (2 ^ κ)) ∧
    Computational.ProtocolCap hcomPartyPort hcomBackPort (fHComWord sender cap).toProtocol
      (hComSim0Word cap) C Z_re ∧
    Computational.ExecCap hcomPartyPort hcomBackPort hComIdealNetPort
      (fHComWord sender cap).toProtocol D_id C Z_id ∧
    Computational.ExecCap hcomPartyPort hcomBackPort hComIdealNetPort
      (fHComWord sender fun κ => 2 ^ (2 ^ κ)).toProtocol (compSim D_id D_id) C Z_id ∧
    ¬ ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encUnary ∧
    ¬ Machine.IsReplyBounded (fHComWord sender cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcomBackPort) := by
  intro D_id Z_id Z_re
  have hZid := hcomScaleEnvOn_cost hComIdealNetPort
    (fun _ _ => Sum.inr HComBackdoor.abort) (.const _)
  have hZre := hcomScaleEnvOn_cost hComRealNetPort hcomRealCtrlQ computable_hcomRealCtrlQ
  have hDid_ppt := Adversary.isPPT_dummyAdversary 2 hComIdealNetPort
  have hDid_cost := (steadyAdversaryAdmissible_dummy 2 hComIdealNetPort).requestCostBounded
  have hnoExp : ¬ ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encUnary := by
    intro h
    obtain ⟨c, d, hcd⟩ := h.polyBounded_length.exists_le
    obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
      (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
    have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
    have hle : 2 ^ κ ≤ c * (κ + 1) ^ d := by
      simpa only [encUnary_apply, List.length_replicate] using hcd κ
    omega
  have hnoRB : ¬ Machine.IsReplyBounded (fHComWord sender cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcomBackPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let ids : List ℕ := List.replicate (bound p + 1) 0
    let st : HComWordState := { cap := cap 0, opened := [(ids, false)], openDelivered := [ids] }
    have hne : (1 - sender : Fin 2) ≠ sender := by fin_cases sender <;> decide
    have hrun : (((fHComWord sender cap).toProtocol 0 ∅).handle
        (.inl (1 - sender, .queryOpen ids))).run st =
        pure (some (.openedLin ids false), st) := by
      simp [fHComWord, IdealFunctionality.toProtocol, StateT.run, HComWordState.stepInput,
        HComWordState.stepReceiver, hne, st]
    have hmem : (some (HComOutput.openedLin ids false), st) ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0
          ((((fHComWord sender cap).toProtocol 0 ∅).handle
            (.inl (1 - sender, .queryOpen ids))).run st)) := by
      rw [hrun]
      exact (OracleComp.supportWith_pure _ _).ge rfl
    have hle : (hcomPartyPort.reply (some (.openedLin ids false))).length ≤ bound p :=
      hbound p (.inl (1 - sender, .queryOpen ids)) st _ hmem
    have hlen : bound p + 1 ≤ (encList encNat ids).length := by
      simpa only [ids, List.length_replicate] using length_le_length_encList encNat ids
    have hout : (encList encNat ids).length ≤
        (encSilentOption encHComOutput (some (.openedLin ids false))).length := by
      enc_len [encHComOutput_apply, encHComOutput_toSum]
    change (encSilentOption encHComOutput (some (.openedLin ids false))).length ≤ bound p at hle
    omega
  exact ⟨adversaryRequestCostBounded_hComSim0Word cap,
    adversaryRequestCostBounded_hComSim0Word _,
    protocolCap_fHComWord sender cap C Z_re
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hComIdealNetPort hComRealNetPort
        (adversaryRequestCostBounded_hComSim0Word cap) C Z_re hZre),
    execCap_fHComWord_of_cost sender cap hDid_ppt hDid_cost C Z_id hZid,
    execCap_fHComWord_compSim_of_cost sender _ hDid_ppt hDid_cost hDid_ppt hDid_cost C Z_id hZid,
    hnoExp, hnoRB⟩

-- Parametric check: `execCap_hComProtocol0Word_of_cost` requires only `Cslib.PolynomiallyBounded`
-- on `cap` (including an arbitrary non-computable classical predicate schedule), and neither
-- `execCap_hComProtocol0Word_of_cost` nor `execCap_fHComWord_compSim_of_cost` requires
-- `SteadyAdversaryAdmissible` or `Environment.IsPPT`.
private example {Q R : Type} (control : WordPort Q R)
    (cap : ℕ → ℕ) (hcap : Cslib.PolynomiallyBounded cap) (P : ℕ → Prop)
    (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R)
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    let capP : ℕ → ℕ := by
      classical
      exact fun κ => if P κ then κ + 2 else 0
    Computational.ExecCap hcomPartyPort hcomBackPort control
        (fHComWord 0 hCom0Cap).toProtocol (compSim (hComSim0Word hCom0Cap) A) C Z ∧
      Computational.ExecCap hcomPartyPort hComCompNetPort control
        (hComProtocol0Word cap) A C Z ∧
      Computational.ExecCap hcomPartyPort hComCompNetPort control
        (hComProtocol0Word capP) A C Z := by
  classical
  intro capP
  have hcapP : Cslib.PolynomiallyBounded capP :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨3, 1, fun κ => by
      dsimp only [capP]
      rw [pow_one]
      split_ifs <;> omega⟩
  exact ⟨execCap_fHComWord_compSim_of_cost 0 hCom0Cap (hComSim0Word_isPPT computable_hCom0Cap)
      (adversaryRequestCostBounded_hComSim0Word hCom0Cap) hA hAcost C Z hcost,
    execCap_hComProtocol0Word_of_cost hcap hA hAcost C Z hcost,
    execCap_hComProtocol0Word_of_cost hcapP hA hAcost C Z hcost⟩

/-! #### Concrete non-steady adversary witness (failing `SteadyAdversaryAdmissible`) -/

/-- Stateful adversary returning its previously stored word and retaining the encoded network reply
to a fixed query `q` across activations. -/
private def hcomStashAdv {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary 2 (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem hcomStashAdv_isPPT {Q R : Type} (net : WordPort Q R) (q : Q) :
    (hcomStashAdv net q).IsPPT net msgPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net msgPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
            preserve := fun p _ _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, hcomStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, hcomStashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem hcomStashAdv_cost {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net msgPort (hcomStashAdv net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_hcomStashAdv {Q R : Type} (net : WordPort Q R) (q : Q) {r : ℕ → R}
    (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net msgPort (hcomStashAdv net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (hcomStashAdv net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (hcomStashAdv net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net msgPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun _ _ h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let lim := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (hcomStashAdv net q) (WordInterface.net net) (WordInterface.net msgPort)
        cert.codec ⟨0, lim, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [hcomStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) lim le_rfl, rfl⟩
  exact (cert.preserve ⟨0, lim, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ lim []) _)

-- `hcomStashAdv` fails `SteadyAdversaryAdmissible` (hence is ineligible for `hComExecCutSource` and
-- `hComExecCutRuntimeSource`), yet is accepted across every static corruption set `C` (with the
-- `(κ, z)`-scaling environment `hcomScaleEnvOn hcomMsgCtrlQ`) by
-- `execCap_fHComWord_compSim_of_cost`, `execCap_hComProtocol0Word_of_cost`,
-- `isPPT_ideal_exec_hComWord_execCut`, and
-- `isPPT_real_exec_hComWord_execCut`, and on `hComIdealNetPort` by `execCap_fHComWord_of_cost` at
-- arbitrary `sender` and `cap`.
private example (sender : Fin 2) (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let A := hcomStashAdv hComRealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
    let S := hcomStashAdv hComIdealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
    let Z := hcomScaleEnvOn hcomMsgCtrlQ
    ¬ SteadyAdversaryAdmissible hComRealNetPort msgPort A ∧
    ¬ (hComExecCutSource msgPort).Eligible msgPort A ∧
    ¬ (hComExecCutRuntimeSource msgPort).adversary A ∧
    ¬ SteadyAdversaryAdmissible hComIdealNetPort msgPort S ∧
    Computational.ExecCap hcomPartyPort hcomBackPort msgPort
      (fHComWord sender cap).toProtocol S C Z ∧
    Computational.ExecCap hcomPartyPort hcomBackPort msgPort
      (fHComWord 0 hCom0Cap).toProtocol (compSim (hComSim0Word hCom0Cap) A) C Z ∧
    Computational.ExecCap hcomPartyPort hComCompNetPort msgPort
      (hComProtocol0Word hCom0Cap) A C Z ∧
    IsPPT encBool (fun κ z =>
      exec (fHComWord 0 hCom0Cap).toProtocol (compSim (hComSim0Word hCom0Cap) A) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (hComProtocol0Word hCom0Cap) A C Z κ z) := by
  intro A S Z
  have hnotA : ¬ SteadyAdversaryAdmissible hComRealNetPort msgPort A :=
    not_steady_hcomStashAdv hComRealNetPort _
      (r := fun k => .inl (some (.committed k))) fun _ _ h =>
        HComOutput.committed.inj (Option.some.inj (Sum.inl.inj h))
  have hnotS : ¬ SteadyAdversaryAdmissible hComIdealNetPort msgPort S :=
    not_steady_hcomStashAdv hComIdealNetPort _
      (r := fun k => .inl (some (.committed k))) fun _ _ h =>
        HComOutput.committed.inj (Option.some.inj (Sum.inl.inj h))
  have hA := hcomStashAdv_isPPT hComRealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
  have hAc := hcomStashAdv_cost hComRealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
  have hS := hcomStashAdv_isPPT hComIdealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
  have hSc := hcomStashAdv_cost hComIdealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
  have hZppt := hcomScaleEnvOn_isPPT msgPort hcomMsgCtrlQ computable_hcomMsgCtrlQ
  have hZcost := hcomScaleEnvOn_cost msgPort hcomMsgCtrlQ computable_hcomMsgCtrlQ
  exact ⟨hnotA, fun h => hnotA h.2, fun h => hnotA h.2, hnotS,
    execCap_fHComWord_of_cost sender cap hS hSc C Z hZcost,
    execCap_fHComWord_compSim_of_cost 0 hCom0Cap (hComSim0Word_isPPT computable_hCom0Cap)
      (adversaryRequestCostBounded_hComSim0Word hCom0Cap) hA hAc C Z hZcost,
    execCap_hComProtocol0Word_of_cost computable_hCom0Cap.polynomiallyBounded hA hAc C Z hZcost,
    isPPT_ideal_exec_hComWord_execCut computable_hCom0Cap msgPort hA hAc C hZppt hZcost,
    isPPT_real_exec_hComWord_execCut computable_hCom0Cap msgPort hA hAc C hZppt hZcost⟩

/-! #### Echo-doubling separation from uncapped `hComSource` / `hComTarget` (`#10521`) -/

/-- Stateless adversary issuing zero network queries and answering every control word `w` with
`w ++ w`. -/
private def hcomDoublingAdv :
    ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem hcomDoublingAdv_eligible :
    (hComExecCutSource msgPort).Eligible msgPort hcomDoublingAdv := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  have hppt : hcomDoublingAdv.IsPPT hComRealNetPort msgPort := ⟨{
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
  obtain ⟨cert⟩ := hppt
  exact ⟨⟨cert⟩,
    ⟨cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
      ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds,
starting from `[true]`. -/
private def hcomFeedbackEnv :
    Environment 2 HComInput HComOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem hcomFeedbackEnv_isPPT : hcomFeedbackEnv.IsPPT hcomPartyPort msgPort := by
  let iE := WordInterface.exec hcomPartyPort msgPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits)
      (hlim.comp (.fst encEnvParam encBits))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [hcomFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem hcom_two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec 2 HComInput HComOutput (List Bool) (List Bool))}
    (hM : ∀ w s, (M.handle (.inr w)).run s = pure (w ++ w, s)) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec 2 HComInput HComOutput (List Bool) (List Bool))
      Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec hcomPartyPort msgPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool)) (.inr u)) w >>=
          cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      have hmem : ((w ++ w, s), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hM w s]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_hcomFeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ((S κ C).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap hcomPartyPort net msgPort S C hcomFeedbackEnv := by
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
  have h := hcom_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      have hs := hS κ w s
      dsimp only [liftAdversary, Machine.liftRight, StateT.run] at hs ⊢
      rw [hs, Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Asymptotic separation (`#10521`) across every static corruption set `C`: `hcomDoublingAdv` and
-- `hcomFeedbackEnv` are admitted by uncapped `hComSource` and `hComTarget` (with an explicit
-- uncapped witness), yet rejected by `hComBitOTExecCutTarget`, `hComExecCutSource`, real-side
-- `ExecCap`, and any `Witness` from `hComSource` into `hComBitOTExecCutTarget`.
private example (C : Finset (Fin 2)) :
    let A := hcomDoublingAdv
    let S := compSim (hComSim0Word hCom0Cap) A
    (hComSource msgPort).Tests hcomPartyPort msgPort A C hcomFeedbackEnv ∧
    (hComTarget (List Bool) (List Bool)).Tests hcomPartyPort msgPort S C hcomFeedbackEnv ∧
    Computational.Witness hcomPartyPort msgPort (hComSource msgPort)
      (hComTarget (List Bool) (List Bool))
      (hComProtocol0Word hCom0Cap) (fHComWord 0 hCom0Cap).toProtocol A S ∧
    ¬ Computational.AdversaryCap hcomPartyPort hComIdealNetPort msgPort S C hcomFeedbackEnv ∧
    ¬ Computational.ExecCap hcomPartyPort hcomBackPort msgPort
      (fHComWord 0 hCom0Cap).toProtocol S C hcomFeedbackEnv ∧
    ¬ Computational.ExecCap hcomPartyPort hComCompNetPort msgPort
      (hComProtocol0Word hCom0Cap) A C hcomFeedbackEnv ∧
    ¬ (hComBitOTExecCutTarget hCom0Cap msgPort).Tests hcomPartyPort msgPort S C hcomFeedbackEnv ∧
    ¬ (hComExecCutSource msgPort).Tests hcomPartyPort msgPort A C hcomFeedbackEnv ∧
    ¬ Computational.Witness hcomPartyPort msgPort (hComSource msgPort)
      (hComBitOTExecCutTarget hCom0Cap msgPort)
      (hComProtocol0Word hCom0Cap) (fHComWord 0 hCom0Cap).toProtocol A S := by
  intro A S
  have hA := hcomDoublingAdv_eligible
  have hnoS : ¬ Computational.AdversaryCap hcomPartyPort hComIdealNetPort msgPort S C
      hcomFeedbackEnv :=
    not_adversaryCap_hcomFeedbackEnv C fun _ _ _ => by
      simp only [S, A, compSim, Machine.comp, hcomDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl
  have hnoA : ¬ Computational.AdversaryCap hcomPartyPort hComRealNetPort msgPort A C
      hcomFeedbackEnv :=
    not_adversaryCap_hcomFeedbackEnv C fun _ _ _ => rfl
  have hnoT : ¬ (hComBitOTExecCutTarget hCom0Cap msgPort).Tests hcomPartyPort msgPort S C
      hcomFeedbackEnv := fun h => hnoS h.2.1
  have hadm := hComWord_execCut_admissible_witness computable_hCom0Cap msgPort hA
  exact ⟨⟨hcomFeedbackEnv_isPPT, trivial⟩, ⟨hcomFeedbackEnv_isPPT, trivial⟩,
    hComWordWitness computable_hCom0Cap msgPort hA,
    hnoS, fun h => hnoS h.1, fun h => hnoA h.1, hnoT,
    fun h => hnoT (hadm.carry C hcomFeedbackEnv h),
    fun w => hnoT (w.carry C hcomFeedbackEnv ⟨hcomFeedbackEnv_isPPT, trivial⟩)⟩

-- Concrete `RuntimeBudget` separation (`#10521`) and positive counterpart: uncapped
-- `hComRuntimeSource` / `hComRuntimeTarget` admit `(hcomDoublingAdv, hcomFeedbackEnv)`, whereas
-- `hComExecCutRuntimeSource` / `hComExecCutRuntimeTarget` reject it (blocking any
-- `ConcreteWitness` from `hComRuntimeSource` into `hComExecCutRuntimeTarget`). Conversely,
-- `hcomDoublingAdv` paired with `hcomScaleEnvOn hcomMsgCtrlQ` is admitted and yields closed
-- `IsPPT encBool` ideal and real executions.
private example (C : Finset (Fin 2)) :
    let A := hcomDoublingAdv
    let S := compSim (hComSim0Word hCom0Cap) A
    let draw : Computational.Sampler := fun _ => pure []
    let Zok := hcomScaleEnvOn hcomMsgCtrlQ
    (∃ b, (hComRuntimeSource msgPort).tester 0 b A C hcomFeedbackEnv draw ∧
      (hComRuntimeTarget msgPort).tester 0 b S C hcomFeedbackEnv draw) ∧
    (∀ κ b d, ¬ (hComExecCutRuntimeTarget hCom0Cap msgPort).tester κ b S C hcomFeedbackEnv d ∧
      ¬ (hComExecCutRuntimeSource msgPort).tester κ b A C hcomFeedbackEnv d) ∧
    (∀ Φ ε, ¬ Computational.ConcreteWitness (hComRuntimeSource msgPort)
      (hComExecCutRuntimeTarget hCom0Cap msgPort)
      (hComProtocol0Word hCom0Cap) (fHComWord 0 hCom0Cap).toProtocol A S Φ ε) ∧
    (hComBitOTExecCutTarget hCom0Cap msgPort).Tests hcomPartyPort msgPort S C Zok ∧
    IsPPT encBool (fun κ z => exec (fHComWord 0 hCom0Cap).toProtocol S C Zok κ z) ∧
    IsPPT encBool (fun κ z => exec (hComProtocol0Word hCom0Cap) A C Zok κ z) := by
  intro A S draw Zok
  have hA := hcomDoublingAdv_eligible
  have hnoS : ¬ Computational.AdversaryCap hcomPartyPort hComIdealNetPort msgPort S C
      hcomFeedbackEnv :=
    not_adversaryCap_hcomFeedbackEnv C fun _ _ _ => by
      simp only [S, A, compSim, Machine.comp, hcomDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl
  have hadm := hComWord_execCut_admissible_witness computable_hCom0Cap msgPort hA
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const []).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hcomFeedbackEnv_isPPT hdraw (fun _ => 0) (.const 0)
  have hZokP := hcomScaleEnvOn_isPPT msgPort hcomMsgCtrlQ computable_hcomMsgCtrlQ
  have hZokC := hcomScaleEnvOn_cost msgPort hcomMsgCtrlQ computable_hcomMsgCtrlQ
  exact ⟨⟨budget 0, ⟨trivial, Nat.zero_le _, hrun 0⟩, ⟨trivial, Nat.zero_le _, hrun 0⟩⟩,
    fun _ _ _ => ⟨fun h => hnoS h.1.1,
      fun h => hnoS (hadm.carry C hcomFeedbackEnv ⟨hcomFeedbackEnv_isPPT, h.1⟩).2.1⟩,
    fun _ _ w => hnoS (w.carry 0 (budget 0) C hcomFeedbackEnv draw
      ⟨trivial, Nat.zero_le _, hrun 0⟩).1.1,
    hadm.carry C Zok ⟨hZokP, hZokC⟩,
    isPPT_ideal_exec_hComWord_execCut computable_hCom0Cap msgPort hA.1 hA.2.requestCostBounded
      C hZokP hZokC,
    isPPT_real_exec_hComWord_execCut computable_hCom0Cap msgPort hA.1 hA.2.requestCostBounded
      C hZokP hZokC⟩

/-- External `module`-mode checks for the shared `FixedLenOTWf` invariant (including tight delivery
reply length and negative witnesses) and `mem_support_lowerWith_stateMap`. -/
private example :
    let s0 : FixedLenOTState := { msgLen := 2 }
    let s1 := (fotFixedLenInput 0 (.send ⟨[true, false], [false, true]⟩) s0).2
    let s2 := (fotFixedLenInput 1 (.choose true) s1).2
    let s3 := (fotFixedLenBackdoor .deliver s2).2
    let m : StateT ℕ (ProbOracleComp OracleSpec.empty) ℕ := fun k => pure (k + 1, k + 5)
    FixedLenOTWf 2 s0 ∧ FixedLenOTWf 2 s3 ∧
      (fotFixedLenPartyPort.reply (fotFixedLenInput 1 .query s3).1).length = 4 ∧
      (fotFixedLenPartyPort.reply (fotFixedLenInput 1 .query s3).1).length ≤ 4 ∧
      (fotBoolBackPort.reply (fotFixedLenBackdoor .deliver s2).1).length ≤ 11 ∧
      ¬ FixedLenOTWf 2 { msgLen := 1 } ∧
      ¬ FixedLenOTWf 2 { msgLen := 2, ot := { senderMsgs := some ⟨[true], [false, true]⟩ } } ∧
      ∀ y : Bool × ℕ,
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (((fun n : ℕ => decide (n = 8)) <$> m).run 7)) →
        y = (true, 12) := by
  have h0 : FixedLenOTWf 2 { msgLen := 2 } := fixedLenOTWf_init 2
  have h1 := fixedLenOTWf_input 0 (.send ⟨[true, false], [false, true]⟩) h0
  have h2 := fixedLenOTWf_input 1 (.choose true) h1.1
  have h3 := fixedLenOTWf_backdoor .deliver h2.1
  have h4 := fixedLenOTWf_input 1 .query h3.1
  refine ⟨h0, h3.1, by decide, h4.2, h3.2, fun h => absurd h.1 (by decide), fun h => ?_,
    fun y hy => ?_⟩
  · exact absurd (h.2 ⟨[true], [false, true]⟩ rfl).1 (by decide)
  · obtain ⟨z, hz, rfl⟩ := mem_support_lowerWith_stateMap (iI := WordInterface.empty) hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hz
    rfl

end HComWordExecCut

end CslibFrontierTests.Crypto.UCPPT
