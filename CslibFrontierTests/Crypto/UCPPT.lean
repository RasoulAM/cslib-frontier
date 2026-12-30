/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Coupling
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeDolevStrong
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeTwoParty
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.WordExecCut
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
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
   `SteadyAdversaryAdmissible`), and `#10521` echo-doubling separation (`doublingAdv` and
   `feedbackEnv`) against uncapped `hComSource` / `hComTarget` / `hComRuntimeSource` /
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
private def hcomStashAdv (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem hcomStashAdv_isPPT (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    (hcomStashAdv n net q).IsPPT net msgPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite (WordInterface.net msgPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := n)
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
              (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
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

private theorem hcomStashAdv_cost (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net msgPort (hcomStashAdv n net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_hcomStashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q)
    {r : ℕ → R} (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net msgPort (hcomStashAdv n net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (hcomStashAdv n net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (hcomStashAdv n net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net msgPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun _ _ h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let lim := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (hcomStashAdv n net q) (WordInterface.net net) (WordInterface.net msgPort)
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
    let A := hcomStashAdv 2 hComRealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
    let S := hcomStashAdv 2 hComIdealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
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
  have hA := hcomStashAdv_isPPT 2 hComRealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
  have hAc := hcomStashAdv_cost 2 hComRealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
  have hS := hcomStashAdv_isPPT 2 hComIdealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
  have hSc := hcomStashAdv_cost 2 hComIdealNetPort (.inl ((1 : Fin 2), .queryCommit 0))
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
private def doublingAdv (n : ℕ) (Q R : Type) : Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT {n : ℕ} {Q R : Type} (net : WordPort Q R) :
    (doublingAdv n Q R).IsPPT net msgPort := by
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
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

private theorem doublingAdv_steady {n : ℕ} {Q R : Type} (net : WordPort Q R) :
    SteadyAdversaryAdmissible net msgPort (doublingAdv n Q R) := by
  obtain ⟨cert⟩ := doublingAdv_isPPT net
  exact ⟨cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds,
starting from `[true]`. -/
private def feedbackEnv (n : ℕ) (In Out : Type) : Environment n In Out (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
      [true]
    pure true

private theorem feedbackEnv_isPPT {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    (feedbackEnv n In Out).IsPPT party msgPort := by
  let iE := WordInterface.exec party msgPort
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
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_repliesFitOn {n : ℕ} {In Out ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} (party : WordPort (Fin n × In) (Option Out))
    {M : Machine I (execSpec n In Out (List Bool) (List Bool))}
    (hM : ∀ w s, (M.handle (.inr w)).run s = pure (w ++ w, s)) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec n In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party msgPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec n In Out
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
        rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h

private theorem not_adversaryCap_feedbackEnv {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) {net : WordPort NQ NR}
    {S : Adversary n (List Bool) (List Bool) NQ NR} (C : Finset (Fin n))
    (hS : ∀ κ w s, ((S κ C).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap party net msgPort S C (feedbackEnv n In Out) := by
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
  have h := two_pow_mul_le_of_repliesFitOn party (M := liftAdversary (S κ C)) (fun w s => by
      have hs := hS κ w s
      dsimp only [liftAdversary, Machine.liftRight, StateT.run] at hs ⊢
      rw [hs, Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

private theorem compSim_doublingAdv_handle {n : ℕ} {In Out NQ NR BQ BR : Type}
    (S : ExecAdversary n In Out BQ BR (RoutedNetQ n In NQ) (RoutedNetR Out NR))
    (C : Finset (Fin n)) (κ : ℕ) (w : List Bool)
    (s : (compSim S (doublingAdv n (RoutedNetQ n In NQ) (RoutedNetR Out NR)) κ C).State) :
    ((compSim S (doublingAdv n (RoutedNetQ n In NQ) (RoutedNetR Out NR)) κ C).handle w).run s =
      pure (w ++ w, s) := by
  simp only [compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
  rfl

-- Asymptotic separation (`#10521`) across every static corruption set `C`: `doublingAdv` and
-- `feedbackEnv` are admitted by uncapped `hComSource` and `hComTarget` (with an explicit
-- uncapped witness), yet rejected by `hComBitOTExecCutTarget`, `hComExecCutSource`, real-side
-- `ExecCap`, and any `Witness` from `hComSource` into `hComBitOTExecCutTarget`.
private example (C : Finset (Fin 2)) :
    let A := doublingAdv 2 (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR)
    let S := compSim (hComSim0Word hCom0Cap) A
    let Z := feedbackEnv 2 HComInput HComOutput
    (hComSource msgPort).Tests hcomPartyPort msgPort A C Z ∧
    (hComTarget (List Bool) (List Bool)).Tests hcomPartyPort msgPort S C Z ∧
    Computational.Witness hcomPartyPort msgPort (hComSource msgPort)
      (hComTarget (List Bool) (List Bool))
      (hComProtocol0Word hCom0Cap) (fHComWord 0 hCom0Cap).toProtocol A S ∧
    ¬ Computational.AdversaryCap hcomPartyPort hComIdealNetPort msgPort S C Z ∧
    ¬ Computational.ExecCap hcomPartyPort hcomBackPort msgPort
      (fHComWord 0 hCom0Cap).toProtocol S C Z ∧
    ¬ Computational.ExecCap hcomPartyPort hComCompNetPort msgPort
      (hComProtocol0Word hCom0Cap) A C Z ∧
    ¬ (hComBitOTExecCutTarget hCom0Cap msgPort).Tests hcomPartyPort msgPort S C Z ∧
    ¬ (hComExecCutSource msgPort).Tests hcomPartyPort msgPort A C Z ∧
    ¬ Computational.Witness hcomPartyPort msgPort (hComSource msgPort)
      (hComBitOTExecCutTarget hCom0Cap msgPort)
      (hComProtocol0Word hCom0Cap) (fHComWord 0 hCom0Cap).toProtocol A S := by
  intro A S Z
  have hA : (hComExecCutSource msgPort).Eligible msgPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hZ : Z.IsPPT hcomPartyPort msgPort := feedbackEnv_isPPT hcomPartyPort
  have hnoS : ¬ Computational.AdversaryCap hcomPartyPort hComIdealNetPort msgPort S C Z :=
    not_adversaryCap_feedbackEnv hcomPartyPort C (compSim_doublingAdv_handle _ C)
  have hnoA : ¬ Computational.AdversaryCap hcomPartyPort hComRealNetPort msgPort A C Z :=
    not_adversaryCap_feedbackEnv hcomPartyPort C fun _ _ _ => rfl
  have hnoT : ¬ (hComBitOTExecCutTarget hCom0Cap msgPort).Tests hcomPartyPort msgPort S C Z :=
    fun h => hnoS h.2.1
  have hadm := hComWord_execCut_admissible_witness computable_hCom0Cap msgPort hA
  exact ⟨⟨hZ, trivial⟩, ⟨hZ, trivial⟩,
    hComWordWitness computable_hCom0Cap msgPort hA,
    hnoS, fun h => hnoS h.1, fun h => hnoA h.1, hnoT,
    fun h => hnoT (hadm.carry C Z h),
    fun w => hnoT (w.carry C Z ⟨hZ, trivial⟩)⟩

-- Concrete `RuntimeBudget` separation (`#10521`) and positive counterpart: uncapped
-- `hComRuntimeSource` / `hComRuntimeTarget` admit `(doublingAdv, feedbackEnv)`, whereas
-- `hComExecCutRuntimeSource` / `hComExecCutRuntimeTarget` reject it (blocking any
-- `ConcreteWitness` from `hComRuntimeSource` into `hComExecCutRuntimeTarget`). Conversely,
-- `doublingAdv` paired with `hcomScaleEnvOn hcomMsgCtrlQ` is admitted and yields closed
-- `IsPPT encBool` ideal and real executions.
private example (C : Finset (Fin 2)) :
    let A := doublingAdv 2 (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR)
    let S := compSim (hComSim0Word hCom0Cap) A
    let Z := feedbackEnv 2 HComInput HComOutput
    let draw : Computational.Sampler := fun _ => pure []
    let Zok := hcomScaleEnvOn hcomMsgCtrlQ
    (∃ b, (hComRuntimeSource msgPort).tester 0 b A C Z draw ∧
      (hComRuntimeTarget msgPort).tester 0 b S C Z draw) ∧
    (∀ κ b d, ¬ (hComExecCutRuntimeTarget hCom0Cap msgPort).tester κ b S C Z d ∧
      ¬ (hComExecCutRuntimeSource msgPort).tester κ b A C Z d) ∧
    (∀ Φ ε, ¬ Computational.ConcreteWitness (hComRuntimeSource msgPort)
      (hComExecCutRuntimeTarget hCom0Cap msgPort)
      (hComProtocol0Word hCom0Cap) (fHComWord 0 hCom0Cap).toProtocol A S Φ ε) ∧
    (hComBitOTExecCutTarget hCom0Cap msgPort).Tests hcomPartyPort msgPort S C Zok ∧
    IsPPT encBool (fun κ z => exec (fHComWord 0 hCom0Cap).toProtocol S C Zok κ z) ∧
    IsPPT encBool (fun κ z => exec (hComProtocol0Word hCom0Cap) A C Zok κ z) := by
  intro A S Z draw Zok
  have hA : (hComExecCutSource msgPort).Eligible msgPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hZ : Z.IsPPT hcomPartyPort msgPort := feedbackEnv_isPPT hcomPartyPort
  have hnoS : ¬ Computational.AdversaryCap hcomPartyPort hComIdealNetPort msgPort S C Z :=
    not_adversaryCap_feedbackEnv hcomPartyPort C (compSim_doublingAdv_handle _ C)
  have hadm := hComWord_execCut_admissible_witness computable_hCom0Cap msgPort hA
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const []).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hZokP := hcomScaleEnvOn_isPPT msgPort hcomMsgCtrlQ computable_hcomMsgCtrlQ
  have hZokC := hcomScaleEnvOn_cost msgPort hcomMsgCtrlQ computable_hcomMsgCtrlQ
  exact ⟨⟨budget 0, ⟨trivial, Nat.zero_le _, hrun 0⟩, ⟨trivial, Nat.zero_le _, hrun 0⟩⟩,
    fun _ _ _ => ⟨fun h => hnoS h.1.1,
      fun h => hnoS (hadm.carry C Z ⟨hZ, h.1⟩).2.1⟩,
    fun _ _ w => hnoS (w.carry 0 (budget 0) C Z draw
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

/-! ### 7. Randomized uniform circuit-family SFE (`RandSFE`, `#1212`, `#5285`, `#10521`) -/

namespace CslibFrontierTests.Crypto.UCPPT

section RandSFEFamily

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Input wire read by output wire `u` of `coinSwapFamily` for `n` parties, input and tape width
`w`. -/
private def coinSwapWire (n w u : ℕ) : ℕ :=
  if u % (2 * w) < w then n * w + u % (2 * w)
  else (u / (2 * w) + 1) % n * w + (u % (2 * w) - w)

private theorem coinSwapWire_lt (n w : ℕ) [NeZero n] (u : Fin (n * (2 * w))) :
    coinSwapWire n w u.val < n * w + w := by
  have hw : 0 < 2 * w := Nat.pos_of_ne_zero fun h => by
    have := u.isLt
    simp [h] at this
  have hm := Nat.mod_lt u.val hw
  have hle : ((u.val / (2 * w) + 1) % n + 1) * w ≤ n * w :=
    Nat.mul_le_mul_right _ (Nat.mod_lt _ (NeZero.pos n))
  rw [Nat.add_mul, Nat.one_mul] at hle
  dsimp only [coinSwapWire]
  split_ifs <;> omega

/-- Coin flipping with input exchange among `n` parties, for `wIn κ = wRand κ = κ + 1`: party `i`
receives the common random tape followed by the input of party `i + 1` modulo `n`. -/
private def coinSwapFamily {n : ℕ} [NeZero n] (κ : ℕ) :
    Circuit Boolean.signature (n * (κ + 1) + (κ + 1)) (n * (2 * (κ + 1))) :=
  Circuit.wiring _ fun u => ⟨coinSwapWire n (κ + 1) u.val, coinSwapWire_lt n (κ + 1) u⟩

private theorem computable_coinSwapWidth :
    ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by
  realize_ppt

private theorem computable_coinSwapFamily_code (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun κ => (coinSwapFamily (n := n) κ).code) encUnary
      Boolean.encCode := by
  have h : ComputableInPolyTime (fun κ : ℕ => (([] : List (Boolean.Op × List ℕ)),
      (List.range (n * (2 * (κ + 1)))).map (coinSwapWire n (κ + 1)))) encUnary
      Boolean.encCode := by
    unfold coinSwapWire
    realize_ppt
  exact h.of_enc_eq fun κ => congrArg Boolean.encCode (Circuit.code_wiring_eq_map fun _ => rfl)

private theorem randCircuitEval_coinSwap (κ : ℕ) {r x₀ x₁ : List Bool} (hr : r.length = κ + 1)
    (h₀ : x₀.length = κ + 1) (h₁ : x₁.length = κ + 1) (i : Fin 2) :
    randCircuitEval 2 (κ + 1) (κ + 1) (2 * (κ + 1)) (coinSwapFamily κ) r ![x₀, x₁] i =
      r ++ ![x₁, x₀] i := by
  have hcode : (coinSwapFamily (n := 2) κ).code =
      ([], (List.range (2 * (2 * (κ + 1)))).map (coinSwapWire 2 (κ + 1))) :=
    Circuit.code_wiring_eq_map fun _ => rfl
  have hin : (List.ofFn ![x₀, x₁]).flatten ++ r = x₀ ++ (x₁ ++ r) := by simp
  have heval (outs : List ℕ) (inp : List Bool) :
      Cslib.Complexity.evalCircuitOutputs ([], outs) inp = outs.map fun u => inp.getD u false := rfl
  rw [randCircuitEval, hcode, hin, heval, BitString.listBlock]
  refine List.ext_getElem ?_ fun j hj hj' => ?_
  · fin_cases i <;> simp [hr, h₀, h₁] <;> omega
  have hj₀ : j < 2 * (κ + 1) := by
    simp only [List.length_take] at hj
    omega
  have hdiv : (i.val * (2 * (κ + 1)) + j) / (2 * (κ + 1)) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj₀, Nat.add_zero]
  have hwire : coinSwapWire 2 (κ + 1) (i.val * (2 * (κ + 1)) + j) =
      if j < κ + 1 then 2 * (κ + 1) + j else (1 - i.val) * (κ + 1) + (j - (κ + 1)) := by
    rw [coinSwapWire, Nat.mul_add_mod', Nat.mod_eq_of_lt hj₀, hdiv,
      show (i.val + 1) % 2 = 1 - i.val by omega]
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, hwire,
    List.getD_eq_getElem?_getD]
  by_cases h : j < κ + 1
  · have hj : 2 * (κ + 1) + j = x₀.length + (x₁.length + j) := by omega
    rw [ite_eq_left h, List.getElem_append_left (by omega), hj, List.getElem?_append_right
      (by omega), Nat.add_sub_cancel_left, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [ite_eq_right h, List.getElem_append_right (by omega)]
    have hk : j - (κ + 1) < κ + 1 := by omega
    fin_cases i
    · have hne : ¬κ + 1 + (j - (κ + 1)) ≤ κ := by omega
      simp [h₀, hr, h₁, hk, hne, List.getElem?_append]
    · simp [h₀, hr, hk, List.getElem?_append]

-- The two parties submit, the adversary delivers, and party `i` polls: the output is a uniform
-- tape followed by the other party's input, for every `κ`. The tape is drawn by the second
-- submission; before it, polls and deliveries have no effect.
private example (κ : ℕ) {x₀ x₁ : List Bool} (h₀ : x₀.length = κ + 1) (h₁ : x₁.length = κ + 1)
    (i : Fin 2) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let step := RandSFEFamilyState.input w w (fun κ => 2 * (κ + 1)) coinSwapFamily
    let s₀ : RandSFEFamilyState 2 := ⟨{ secParam := κ }, List.replicate (κ + 1) false⟩
    (do let s₁ ← step 0 (.input x₀) s₀
        let s₂ ← step 1 (.input x₁) s₁.2
        Prod.fst <$> step i .query (RandSFEFamilyState.backdoor (.deliver i) s₂.2).2).eval =
      (BitString.uniformList (κ + 1)).map fun r => some (.output (r ++ ![x₁, x₀] i)) := by
  intro w step s₀
  let s₁ : RandSFEFamilyState 2 :=
    ⟨⟨κ, { inputs := Function.update (fun _ => none) 0 (some x₀) }⟩, List.replicate (κ + 1) false⟩
  let s₂ (r : List Bool) : RandSFEFamilyState 2 :=
    ⟨⟨κ, { inputs := Function.update s₁.base.sfe.inputs 1 (some x₁) }⟩, r⟩
  have h01 : step 0 (.input x₀) s₀ = pure (none, s₁) := by
    simp [step, w, s₀, s₁, RandSFEFamilyState.input, SFEFamilyState.submit, SFEState.input,
      SFEState.allSubmitted, h₀, Fin.forall_fin_two]
  have h12 : step 1 (.input x₁) s₁ =
      (fun r => (none, s₂ r)) <$> BitString.uniformBits (κ + 1) := by
    simp [step, w, s₁, s₂, RandSFEFamilyState.input, SFEFamilyState.submit, SFEState.input,
      SFEState.allSubmitted, h₁, Fin.forall_fin_two]
  have hpoll (r : List Bool) (hr : r.length = κ + 1) :
      step i .query (RandSFEFamilyState.backdoor (.deliver i) (s₂ r)).2 =
        pure (some (.output (r ++ ![x₁, x₀] i)),
          (RandSFEFamilyState.backdoor (.deliver i) (s₂ r)).2) := by
    rw [← randCircuitEval_coinSwap κ hr h₀ h₁ i]
    simp only [RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor,
      SFEState.allSubmitted, Fin.isValue, Fin.forall_fin_two, ne_eq, zero_ne_one,
      not_false_eq_true, Function.update_of_ne, Function.update_self, Option.isSome_some, and_self,
      decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, RandSFEFamilyState.input,
      RandSFEFamilyState.inputWith, SFEState.partyOutput, SFEState.eval?, ↓reduceDIte,
      Option.map_some, PFunctor.FreeM.pure_inj,
      Prod.mk.injEq, Option.some.injEq, SFEOutput.output.injEq, and_true, step, s₁, s₂]
    exact congrArg (randCircuitEval 2 _ _ _ _ r · i) (funext fun j => by fin_cases j <;> rfl)
  simp only [h01, h12, pure_bind, bind_map_left, ProbComp.eval_bind, ProbComp.eval_map,
    BitString.eval_uniformBits]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  rw [hpoll r (BitString.length_of_mem_support_uniformList hr), ProbComp.eval_pure, PMF.pure_map]
  rfl

/-! #### Environments and adversaries that scale with `(κ, z)` -/

/-- Submits inputs of length `κ + 1` for party `0` and `κ + z.length` for party `1`, sends the
control query `mkQ κ z`, and polls party `0`. The second input is accepted if `z` is one bit (for
`n = 1`, party `1` is party `0`). -/
private def randSFEEnv (n : ℕ) [NeZero n] {Q R : Type} (mkQ : ℕ → List Bool → Q) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl ((0 : Fin n), .input (List.replicate (κ + 1) true)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl ((1 : Fin n), .input (List.replicate κ true ++ z)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr (mkQ κ z))
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl ((0 : Fin n), .query))
  pure o.isSome

private theorem computable_sfeInput_query {n : ℕ} [NeZero n] {γ : Type} {encIn : γ ↪ List Bool}
    (i : Fin n) {v : γ → List Bool} (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => (sfeFamilyPartyPort n).query (i, .input (v x)))
      encIn encBits := by
  have hi : ComputableInPolyTime (fun x => SFEInput.input (v x)) encIn sfeFamilyInputPort.query :=
    ((ComputableInPolyTime.optionSome encBits).comp hv).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.const i).prod hi).encoding_comp

private theorem randSFEEnv_isPPT (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R)
    {mkQ : ℕ → List Bool → Q}
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (randSFEEnv n mkQ).IsPPT (sfeFamilyPartyPort n) control := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hv₀ : ComputableInPolyTime (fun e : EnvParam =>
      List.replicate (e.secParam + 1) true) encEnvParam encBits := by
    realize_ppt
  have hv₁ : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true ++ e.aux)
      encEnvParam encBits := by realize_ppt
  have hpair : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) := by realize_ppt
  have hq₀ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query (n := n) 0 hv₀) hlim
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query (n := n) 1 hv₁) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hmkQ.comp hpair) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (0, .query))) hlim
  have hdec : ComputableInPolyTime (fun w : List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode w).isSome) encBits encBool := by
    have := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
    realize_ppt
  exact (hq₀.seq (hq₁.seq (hq₂.seq (hq₃.map hdec)))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [randSFEEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem randSFEEnv_cost (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R)
    {mkQ : ℕ → List Bool → Q}
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort n) control (randSFEEnv n (R := R) mkQ) := by
  have hv₀ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      List.replicate (p.1 + 1) true) (encProd encUnary encBits) encBits := by
    realize_ppt
  have hv₁ : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true ++ p.2)
      (encProd encUnary encBits) encBits := by realize_ppt
  have _ := computable_sfeInput_query (n := n) 0 hv₀
  have _ := computable_sfeInput_query (n := n) 1 hv₁
  let port := sfeFamilyPartyPort n
  exact ⟨fun p =>
      ((port.query (0, .input (List.replicate (p.1 + 1) true))).length + 1) +
      (((port.query (1, .input (List.replicate p.1 true ++ p.2))).length + 1) +
      (((control.query (mkQ p.1 p.2)).length + 1) +
      (((port.query (0, .query)).length + 1) + 0))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem isQueryBounded_randSFEEnv {n : ℕ} [NeZero n] {Q R : Type}
    (mkQ : ℕ → List Bool → Q) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (randSFEEnv n (R := R) mkQ κ z) 4 :=
  (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
    fun _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_absorb_randSFEEnv {n : ℕ} [NeZero n] {NQ NR : Type}
    (C : Finset (Fin n)) (mkQ : ℕ → List Bool → RoutedNetQ n (SFEInput (List Bool)) NQ) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (absorbAdversary C
      (dummyAdversary n _ (RoutedNetR (SFEOutput (List Bool)) NR)) (randSFEEnv n mkQ) κ z) 4 := by
  rw [absorbAdversary_dummy]
  exact isQueryBounded_randSFEEnv mkQ κ z

-- The request cost of `randSFEEnv` grows with both `κ` and `z`: no constant bounds it at `z = []`,
-- nor at `κ = 0`.
private example {Q R : Type} (control : WordPort Q R) (mkQ : ℕ → List Bool → Q) (B : ℕ) :
    ¬ OracleComp.IsCostBounded (WordInterface.exec (sfeFamilyPartyPort 2) control).requestCost
        (randSFEEnv 2 (R := R) mkQ B []) B ∧
      ¬ OracleComp.IsCostBounded (WordInterface.exec (sfeFamilyPartyPort 2) control).requestCost
        (randSFEEnv 2 (R := R) mkQ 0 (List.replicate B true)) B := by
  have hlen (i : Fin 2) (v : List Bool) :
      v.length < ((sfeFamilyPartyPort 2).query (i, .input v)).length + 1 := by
    have hv : (sfeFamilyInputPort.query (.input v)).length = v.length + 1 := rfl
    change v.length < (encProd (encFinEnum (Fin 2)) sfeFamilyInputPort.query
      (i, .input v)).length + 1
    rw [length_encProd, hv]
    omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    have h₂ := hlen 0 (List.replicate (B + 1) true)
    rw [List.length_replicate] at h₂
    exact absurd (h₂.trans_le h₁) (by omega)
  · have h₁ := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 none
    have h₂ := (OracleComp.IsCostBounded.liftBind_iff.mp h₁).1
    have h₃ := hlen 1 (List.replicate B true)
    rw [List.length_replicate] at h₃
    exact absurd (h₃.trans_le (h₂.trans (Nat.sub_le _ _))) (lt_irrefl _)

/-! #### Emulation, execution caps, and output laws for `coinSwapFamily` -/

private abbrev coinSwapOut (κ : ℕ) : ℕ := 2 * (κ + 1)

/-- Control query for `randSFEEnv`: the adversary submits an input and a tape share for party `0`,
which has an effect if party `0` is corrupted. -/
private def randSFECtrlQ (κ : ℕ) (_ : List Bool) : RandSFERealQ 2 :=
  .inr (.inr (.inl (0, .input (List.replicate (κ + 1 + (κ + 1)) false))))

private theorem computable_randSFECtrlQ :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => (randSFERealNetPort 2).query (randSFECtrlQ p.1 p.2))
      (encProd encUnary encBits) encBits := by
  have hv : ComputableInPolyTime (fun p : ℕ × List Bool =>
      List.replicate (p.1 + 1 + (p.1 + 1)) false) (encProd encUnary encBits)
      encBits := by realize_ppt
  exact (ComputableInPolyTime.bitsAppend (.const [true, true, false])
    (computable_sfeInput_query 0 hv)).of_enc_eq fun _ => rfl

private theorem randSFESource_eligible_dummy :
    (randSFESource 2 (randSFERealNetPort 2)).Eligible (randSFERealNetPort 2)
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩

-- For every corruption set, including the full one: the simulated execution is admitted by the
-- target with an execution cap, both untruncated output laws are strict PPT, and the advantage is
-- `0`, also when `z` is drawn as `1 ^ κ`.
private example (C : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let D := dummyAdversary 2 (RandSFERealQ 2) (RandSFERealR 2)
    let S := compSim (randSFESim 2 w w coinSwapOut coinSwapFamily) D
    let π := randSFEProtocol 2 w w coinSwapOut coinSwapFamily
    let F := fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily
    let Z := randSFEEnv 2 (R := RandSFERealR 2) randSFECtrlQ
    let port := randSFERealNetPort 2
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily port).Tests (sfeFamilyPartyPort 2) port
        S C Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) port F.toProtocol S C Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort 2)) port
        π D C Z ∧
      IsPPT encBool (fun κ z => exec F.toProtocol S C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D C Z κ z) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port
            (randSFEExecCutSource 2 port) (fun _ => 0)).tester κ (budget κ) D C Z draw ∧
          Game.advantage (Computational.sampled (exec π D C Z) draw κ)
            (Computational.sampled (exec F.toProtocol S C Z) draw κ) ≤ 0) := by
  intro w D S π F Z port draw
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hD := randSFESource_eligible_dummy
  have hZ := randSFEEnv_isPPT 2 port computable_randSFECtrlQ
  have hcost := randSFEEnv_cost 2 port computable_randSFECtrlQ
  have hwit := randSFE_execCut_concreteWitness coinSwapFamily hw hw hcode hD
  have hS := isPPT_compSim_randSFESim coinSwapFamily hw hw hcode hD.2
  have hcap := execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily
    (computable_wOut_of_code 2 hcode).polynomiallyBounded hS C hcost
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  refine ⟨⟨hZ, hcap⟩, hcap, execCap_randSFEProtocol_of_cost coinSwapFamily hw hw hcode hD.1
      hD.2.requestCostBounded C hcost,
    isPPT_ideal_exec_randSFE_of_cost coinSwapFamily hw hw hcode hD.1 hD.2.requestCostBounded C hZ
      hcost,
    isPPT_real_exec_randSFE_of_cost coinSwapFamily hw hw hcode hD.1 hD.2.requestCostBounded C hZ
      hcost, budget, hpoly, fun κ => ?_⟩
  exact ⟨⟨hcost, Nat.zero_le _, hrun κ⟩,
    hwit.bound κ (budget κ) C Z draw ⟨hcost, Nat.zero_le _, hrun κ⟩⟩

-- Emulation for every control port, with and without the execution cap. The premises hold for the
-- growing family `coinSwapFamily` and for the widths `0` of a circuit without wires.
private example {Q R : Type} (control : WordPort Q R) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let O : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 0) (2 * 0) := fun _ => Circuit.wiring _ id
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control (randSFESource 2 control)
        (maliciousGMWCircuitFamilyTarget 2 Q R)
        (randSFEProtocol 2 w w coinSwapOut coinSwapFamily)
        (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control (randSFEExecCutSource 2 control)
        (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily control)
        (randSFEProtocol 2 w w coinSwapOut coinSwapFamily)
        (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control (randSFEExecCutSource 2 control)
        (randSFEExecCutTarget 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O control)
        (randSFEProtocol 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O)
        (fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O).toProtocol := by
  intro w O
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  exact ⟨randSFE_emulatesOn coinSwapFamily hw hw hcode,
    randSFE_emulatesOn_execCut coinSwapFamily hw hw hcode,
    randSFE_emulatesOn_execCut O (.const 0) (.const 0)
      (.const (encOut := Boolean.encCode) (O 0).code)⟩

-- Strict-PPT certificates for `coinSwapFamily`: functionality, protocols, and simulators.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let party := sfeFamilyPartyPort 2
    (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).IsPPT party (sfeBackPort 2) ∧
      (randSFEProtocol 2 w w coinSwapOut coinSwapFamily).IsPPT party
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort 2)) ∧
      (randSFESim 2 w w coinSwapOut coinSwapFamily).IsPPT (sfeFamilyIdealNetPort 2)
        (randSFERealNetPort 2) ∧
      (randSFEHonestSim 2 w w).IsPPT (sfeFamilyIdealNetPort 2) (randSFERealNetPort 2) ∧
      (randSFEProtocolOfBitOT 2 w w coinSwapOut coinSwapFamily).IsPPT party
        (randSFEOfBitOTNetPort 2) := by
  intro w party
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  exact ⟨fsfeRandCircuitFamily_isPPT 2 coinSwapFamily (ComputableInPolyTime.unary_to_binary.comp hw)
      hw hcode, randSFEProtocol_isPPT 2 coinSwapFamily hw hw hcode,
    randSFESim_isPPT 2 coinSwapFamily hw hw hcode, randSFEHonestSim_isPPT 2 hw hw,
    randSFEProtocolOfBitOT_isPPT coinSwapFamily hw hw hcode⟩

-- The deterministic family on inputs with shares `r₀` and `r₁` outputs the tape `r₀ ⊕ r₁`, followed
-- by the other party's input.
private example (κ : ℕ) {x₀ x₁ r₀ r₁ : List Bool} (h₀ : x₀.length = κ + 1)
    (h₁ : x₁.length = κ + 1) (hr₀ : r₀.length = κ + 1) (hr₁ : r₁.length = κ + 1) (i : Fin 2) :
    circuitFamilyEval 2 (κ + 1 + (κ + 1)) (coinSwapOut κ)
        (xorRandCircuit 2 (fun κ => κ + 1) (fun κ => κ + 1) coinSwapOut coinSwapFamily κ)
        (fun j => ![x₀, x₁] j ++ ![r₀, r₁] j) i =
      BitString.listXor (κ + 1) [r₀, r₁] ++ ![x₁, x₀] i := by
  rw [circuitFamilyEval_xorRandCircuit 2 (fun κ => κ + 1) (fun κ => κ + 1) coinSwapOut
    coinSwapFamily κ (x := ![x₀, x₁]) (r := ![r₀, r₁]) (by simp [Fin.forall_fin_two, h₀, h₁])
    (by simp [Fin.forall_fin_two, hr₀, hr₁])]
  exact (randCircuitEval_coinSwap κ (by simp) h₀ h₁ i).trans (by simp)

-- The deterministic family of `coinSwapFamily`: uniform compilation, exact size, and depth.
private example (κ : ℕ) :
    let D := xorRandCircuit 2 (fun κ => κ + 1) (fun κ => κ + 1) coinSwapOut coinSwapFamily
    ComputableInPolyTime (fun κ => (D κ).code) encUnary Boolean.encCode ∧
      (D κ).size = 1 + 8 * (κ + 1) ∧ (D κ).depth ≤ 1 + 8 * (κ + 1) := by
  intro D
  have hsize : (coinSwapFamily (n := 2) κ).size = 0 := rfl
  have hdepth : (coinSwapFamily (n := 2) κ).depth = 0 := Circuit.depth_wiring _
  refine ⟨computableInPolyTime_xorRandCircuit 2 computable_coinSwapWidth computable_coinSwapWidth
    (computable_coinSwapFamily_code 2), ?_, ?_⟩
  · rw [size_xorRandCircuit, hsize]
    ring
  · refine (depth_xorRandCircuit_le 2 _ _ _ coinSwapFamily κ).trans (le_of_eq ?_)
    rw [hdepth]
    ring

/-! #### Composition with malicious GMW over ideal bit OT -/

private abbrev RandOTQ := RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 2)
private abbrev RandOTR := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 2)

private theorem randSFEOfBitOTSource_eligible_dummy :
    (randSFEOfBitOTSource 2 (randSFEOfBitOTRealNetPort 2)).Eligible (randSFEOfBitOTRealNetPort 2)
      (dummyAdversary 2 RandOTQ RandOTR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩

/-- `randSFEEnv` with a control query to the coin-sharing layer, which has no network of its own. -/
private abbrev randOTEnv : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) RandOTQ
    RandOTR := randSFEEnv 2 fun _ _ => .inr (.inl ())

-- Every corruption set, including those that are not downward closed such as `{1}`: the simulated
-- execution is admitted by the target with an execution cap, the real one has an execution cap, and
-- both untruncated output laws are strict PPT.
private example (C : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let port := randSFEOfBitOTRealNetPort 2
    let D := dummyAdversary 2 RandOTQ RandOTR
    let S := compSim (randSFESimOfBitOT 2 w w coinSwapOut coinSwapFamily) D
    let π := randSFEProtocolOfBitOT 2 w w coinSwapOut coinSwapFamily
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily port).Tests (sfeFamilyPartyPort 2) port
        S C randOTEnv ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) (randSFEOfBitOTNetPort 2) port π D C
        randOTEnv ∧
      IsPPT encBool (fun κ z => exec F S C randOTEnv κ z) ∧
      IsPPT encBool (fun κ z => exec π D C randOTEnv κ z) := by
  intro w port D S π F
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  obtain ⟨hD, hDs⟩ := randSFEOfBitOTSource_eligible_dummy
  have hZ : randOTEnv.IsPPT (sfeFamilyPartyPort 2) port := randSFEEnv_isPPT 2 port (.const _)
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port randOTEnv :=
    randSFEEnv_cost 2 port (.const _)
  have hS := hDs.isPPT_compSim (randSFESimOfBitOT_isPPT coinSwapFamily hw hw hcode)
  exact ⟨⟨hZ, execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily
      (computable_wOut_of_code 2 hcode).polynomiallyBounded hS C hcost⟩,
    execCap_randSFEProtocolOfBitOT_of_cost coinSwapFamily hw hw hcode hD hDs.requestCostBounded C
      hcost,
    isPPT_ideal_exec_randSFEOfBitOT_of_cost coinSwapFamily hw hw hcode hD hDs.requestCostBounded C
      hZ hcost,
    isPPT_real_exec_randSFEOfBitOT_of_cost coinSwapFamily hw hw hcode hD hDs.requestCostBounded C
      hZ hcost⟩

-- `randOTEnv` makes four calls, so its advantage is at most an explicit negligible error, for every
-- corruption set, `κ`, and `z`.
private example (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let D := dummyAdversary 2 RandOTQ RandOTR
    advantage (randSFEProtocolOfBitOT 2 w w coinSwapOut coinSwapFamily)
        (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol D
        (compSim (randSFESimOfBitOT 2 w w coinSwapOut coinSwapFamily) D) C randOTEnv κ z ≤
      randSFEOfBitOTErr 2 w w coinSwapOut coinSwapFamily κ 4 := by
  intro w D
  exact advantage_randSFEOfBitOT_compSim_le 2 w w coinSwapOut coinSwapFamily D C randOTEnv κ 4 z
    (isQueryBounded_absorb_randSFEEnv C _ κ z)

private example : Negligible (fun κ =>
    randSFEOfBitOTErr 2 (fun κ => κ + 1) (fun κ => κ + 1) coinSwapOut coinSwapFamily κ 4) := by
  refine negligible_randSFEOfBitOTErr coinSwapFamily ?_ (.const 4)
  refine (show PolynomiallyBounded (fun κ =>
      2 * (2 * ((κ + 1) + (κ + 1))) + 2 + 3 * (0 + (1 + 2 * (4 * (κ + 1)))) +
        2 * (2 * (κ + 1))) by fun_prop).mono_of_le fun κ => ?_
  rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
  exact le_rfl

-- Emulation over bit OT for every control port, and the bound without calls when party `0` is
-- corrupted.
private example {Q R : Type} (control : WordPort Q R)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) RandOTQ RandOTR)
    (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let D := dummyAdversary 2 RandOTQ RandOTR
    let π := randSFEProtocolOfBitOT 2 w w coinSwapOut coinSwapFamily
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    Computational.ConcreteEmulates (randSFEOfBitOTCallSource 2 control)
        (maliciousGMWCircuitFamilyCallTarget 2 control) π F (fun _ q => q)
        (randSFEOfBitOTErr 2 w w coinSwapOut coinSwapFamily) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control (randSFEOfBitOTSource 2 control)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (randSFEOfBitOTExecCutSource 2 control)
        (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily control) π F ∧
      advantage π F D (compSim (randSFESimOfBitOT 2 w w coinSwapOut coinSwapFamily) D) {0} Z κ z ≤
        authGMWOfBitOTBaseErr 2 (gmwCircuitFamilyCap 2 (fun κ => w κ + w κ) coinSwapOut
          (xorRandCircuit 2 w w coinSwapOut coinSwapFamily)) κ := by
  intro w D π F
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  exact ⟨fun _ hA => ⟨_, randSFEOfBitOT_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode
      hA⟩,
    randSFEOfBitOT_emulatesOn_of_syncBarrier coinSwapFamily hw hw hcode,
    randSFEOfBitOT_emulatesOn_execCut_of_syncBarrier coinSwapFamily hw hw hcode,
    advantage_randSFEOfBitOT_compSim_le_of_exact 2 w w coinSwapOut coinSwapFamily D
      (by decide) Z κ z⟩

/-! #### A non-steady adversary -/

-- `hcomStashAdv` stores a network reply, so it is not steady and not eligible for `randSFESource`.
-- The execution caps and output laws still apply to it, for every corruption set, over ideal
-- deterministic SFE and over bit OT.
private example (C : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let A := hcomStashAdv 2 (randSFERealNetPort 2) (.inl (1, .query))
    let B := hcomStashAdv 2 (randSFEOfBitOTRealNetPort 2) (.inl (1, .query))
    let Z := randSFEEnv 2 (R := List Bool) hcomMsgCtrlQ
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    ¬ (randSFESource 2 msgPort).Eligible msgPort A ∧
      ¬ (randSFEOfBitOTSource 2 msgPort).Eligible msgPort B ∧
      Computational.ExecCap (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort 2))
        msgPort (randSFEProtocol 2 w w coinSwapOut coinSwapFamily) A C Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) (randSFEOfBitOTNetPort 2) msgPort
        (randSFEProtocolOfBitOT 2 w w coinSwapOut coinSwapFamily) B C Z ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim (randSFESim 2 w w coinSwapOut coinSwapFamily) A) C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim (randSFESimOfBitOT 2 w w coinSwapOut coinSwapFamily) B) C Z κ z) := by
  intro w A B Z F
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hinj {R' : Type} : Function.Injective
      (fun k : ℕ => (.inl (some (.output (encUnary k))) : Option (SFEOutput (List Bool)) ⊕ R')) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hA := hcomStashAdv_isPPT 2 (randSFERealNetPort 2) (.inl (1, .query))
  have hAc := hcomStashAdv_cost 2 (randSFERealNetPort 2) (.inl (1, .query))
  have hB := hcomStashAdv_isPPT 2 (randSFEOfBitOTRealNetPort 2) (.inl (1, .query))
  have hBc := hcomStashAdv_cost 2 (randSFEOfBitOTRealNetPort 2) (.inl (1, .query))
  have hZ := randSFEEnv_isPPT 2 msgPort computable_hcomMsgCtrlQ
  have hcost := randSFEEnv_cost 2 msgPort computable_hcomMsgCtrlQ
  exact ⟨fun h => not_steady_hcomStashAdv _ _ hinj h.2,
    fun h => not_steady_hcomStashAdv _ _ hinj h.2,
    execCap_randSFEProtocol_of_cost coinSwapFamily hw hw hcode hA hAc C hcost,
    execCap_randSFEProtocolOfBitOT_of_cost coinSwapFamily hw hw hcode hB hBc C hcost,
    isPPT_ideal_exec_randSFE_of_cost coinSwapFamily hw hw hcode hA hAc C hZ hcost,
    isPPT_ideal_exec_randSFEOfBitOT_of_cost coinSwapFamily hw hw hcode hB hBc C hZ hcost⟩

/-! #### Echo doubling is admitted without the execution cap and rejected with it (`#10521`) -/

-- For every corruption set: the source profiles without a cap admit the doubling adversary with
-- `feedbackEnv`, over ideal deterministic SFE and with the emulation `randSFE_emulatesOn`. The
-- profiles with an execution cap reject this pair on both sides, so no witness for `randSFESource`
-- reaches the target `randSFEExecCutTarget`.
private example (C : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let A := doublingAdv 2 (RandSFERealQ 2) (RandSFERealR 2)
    let S := compSim (randSFESim 2 w w coinSwapOut coinSwapFamily) A
    let Z := feedbackEnv 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let π := randSFEProtocol 2 w w coinSwapOut coinSwapFamily
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    (randSFESource 2 msgPort).Eligible msgPort A ∧
      (randSFESource 2 msgPort).Tests (sfeFamilyPartyPort 2) msgPort A C Z ∧
      (∀ κ z, advantage π F A S C Z κ z = 0) ∧
      ¬ (randSFEExecCutSource 2 msgPort).Tests (sfeFamilyPartyPort 2) msgPort A C Z ∧
      ¬ (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily msgPort).Tests
        (sfeFamilyPartyPort 2) msgPort S C Z ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 2) msgPort (randSFESource 2 msgPort)
        (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily msgPort) π F A S := by
  intro w A S Z π F
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hA : (randSFESource 2 msgPort).Eligible msgPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) msgPort := feedbackEnv_isPPT (sfeFamilyPartyPort 2)
  have hnoS : ¬ (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily msgPort).Tests
      (sfeFamilyPartyPort 2) msgPort S C Z := fun h =>
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 2) C (compSim_doublingAdv_handle _ C) h.2.1
  have hwit := randSFE_execCut_concreteWitness coinSwapFamily hw hw hcode (A := A) hA
  refine ⟨hA, ⟨hZ, trivial⟩, fun κ z => ?_, fun h => hnoS ⟨h.1, ?_⟩, hnoS,
    fun h => hnoS (h.carry C Z ⟨hZ, trivial⟩)⟩
  · rw [advantage, eval_exec_randSFE_compSim_eq]
    exact Game.advantage_self _
  · exact execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily
      (computable_wOut_of_code 2 hcode).polynomiallyBounded hwit.eligible.1 C h.2

/-! #### The share of every party is needed -/

/-- A run with law `μ` keeps the invariant `Inv`, and the expected value of `K` after it is `v`. -/
private def IsFair {Y : Type} (μ : PMF Y) (Inv : Y → Prop) (K : Y → PMF Bool) (v : PMF Bool) :
    Prop :=
  μ.bind K = v ∧ ∀ y ∈ μ.support, Inv y

private theorem IsFair.pure {Y : Type} {Inv : Y → Prop} (K : Y → PMF Bool) {y : Y} (hy : Inv y) :
    IsFair (PMF.pure y) Inv K (K y) :=
  ⟨PMF.pure_bind _ _, fun y' h => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact hy⟩

private theorem IsFair.pure_snd {α S : Type} {Inv : S → Prop} (K : S → PMF Bool) (a : α) {s : S}
    (hs : Inv s) : IsFair (PMF.pure (a, s)) (fun y => Inv y.2) (fun y => K y.2) (K s) :=
  .pure (Y := α × S) (fun y => K y.2) hs

private theorem IsFair.bind {Y Y' : Type} {μ : PMF Y} {Inv : Y → Prop} {K : Y → PMF Bool}
    {v : PMF Bool} (h : IsFair μ Inv K v) {f : Y → PMF Y'} {Inv' : Y' → Prop} {K' : Y' → PMF Bool}
    (hf : ∀ y, Inv y → IsFair (f y) Inv' K' (K y)) : IsFair (μ.bind f) Inv' K' v := by
  refine ⟨?_, fun y' hy' => ?_⟩
  · rw [PMF.bind_bind, ← h.1]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy => (hf y (h.2 y hy)).1
  · obtain ⟨y, hy, hy'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy'
    exact (hf y (h.2 y hy)).2 y' hy'

private theorem IsFair.map {Y Y' : Type} {μ : PMF Y} {g : Y → Y'} {Inv : Y' → Prop}
    {K : Y' → PMF Bool} {v : PMF Bool} (h : IsFair μ (fun y => Inv (g y)) (fun y => K (g y)) v) :
    IsFair (μ.map g) Inv K v :=
  h.bind fun _ hy => .pure K hy

/-- `K` is a fair game for `P` on the states satisfying `Inv`: every activation keeps `Inv` and the
expected value of `K`. -/
private def IsFairGame {ιE : Type} {E : ιE → Type} (P : Machine OracleSpec.empty E)
    (Inv : P.State → Prop) (K : P.State → PMF Bool) : Prop :=
  ∀ q s, Inv s → IsFair (Machine.closeEval ((P.handle q).run s)) (fun y => Inv y.2)
    (fun y => K y.2) (K s)

private theorem IsFairGame.runFrom {ιE : Type} {E : ιE → Type} {P : Machine OracleSpec.empty E}
    {Inv : P.State → Prop} {K : P.State → PMF Bool} (h : IsFairGame P Inv K) {α : Type}
    (prog : ProbOracleComp E α) (s : P.State) (hs : Inv s) :
    IsFair (Machine.closeEval (P.runFrom prog s)) (fun y => Inv y.2) (fun y => K y.2) (K s) := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => exact .pure_snd K a hs
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, Machine.runFrom_call,
      Machine.closeEval_bind]
    refine IsFair.bind (Inv := fun y => Inv y.2) (K := fun y => K y.2) ?_ fun y hy => ih y.1 y.2 hy
    rcases q with k | q
    · rw [Machine.closeEval_handler_coin]
      exact ⟨by simp, fun y hy => by
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
        obtain ⟨_, _, rfl⟩ := hy
        exact hs⟩
    · exact h q s hs

/-- If the poll `poll` accepts with probability at most the value of a fair game, then so does any
program that ends with this poll, whatever it does before. -/
private theorem IsFairGame.eval_run_le {ιE : Type} {E : ιE → Type}
    {P : Machine OracleSpec.empty E} {Inv : P.State → Prop} {K : P.State → PMF Bool}
    (h : IsFairGame P Inv K) (setup : ProbOracleComp E Unit) (poll : ProbOracleComp E Bool)
    (hpoll : ∀ s, Inv s →
      ((Machine.closeEval (P.runFrom poll s)).map Prod.fst) true ≤ K s true) {c : ENNReal}
    (hinit : ∀ s ∈ P.init.eval.support, Inv s ∧ K s true = c) :
    (P.run (setup >>= fun _ => poll)).eval true ≤ c := by
  rw [Machine.eval_run_eq_bind_closeEval, PMF.bind_apply]
  refine (tsum_le_tsum (g := fun s => P.init.eval s * c) fun s => ?_).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  if hs : P.init.eval s = 0 then simp [hs] else
  obtain ⟨hInv, hc⟩ := hinit s ((PMF.mem_support_iff _ _).mpr hs)
  obtain ⟨hK, hkeep⟩ := h.runFrom setup s hInv
  rw [← hc, ← hK, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind, PMF.bind_apply,
    PMF.bind_apply]
  exact mul_le_mul_right (tsum_le_tsum fun y => if hy : _ = 0 then by simp [hy]
    else mul_le_mul_right (hpoll y.2 (hkeep y ((PMF.mem_support_iff _ _).mpr hy))) _) _

/-- Coin flip among `n` parties: no inputs, one random bit, and every party outputs it. -/
private def coinFlipFamily {n : ℕ} (_ : ℕ) : Circuit Boolean.signature (n * 0 + 1) (n * 1) :=
  Circuit.wiring _ fun _ => 0

private theorem randCircuitEval_coinFlip {n : ℕ} (κ : ℕ) (b : Bool) (i : Fin n) :
    randCircuitEval n 0 1 1 (coinFlipFamily κ) [b] (fun _ => []) i = [b] := by
  have hcode : (coinFlipFamily (n := n) κ).code = ([], (List.range (n * 1)).map fun _ => 0) :=
    Circuit.code_wiring_eq_map fun _ => rfl
  have heval : Cslib.Complexity.evalCircuitOutputs
      ([], (List.range (n * 1)).map fun _ => 0) [b] = List.replicate n b := by
    change ((List.range (n * 1)).map fun _ => 0).map (fun u => [b].getD u false) = _
    simp
  have hi : min 1 (n - i.val) = 1 := by omega
  rw [randCircuitEval, hcode, List.ofFn_const, List.flatten_replicate_nil, List.nil_append, heval,
    BitString.listBlock, Nat.mul_one, List.drop_replicate, List.take_replicate, hi]
  rfl

/-- The deterministic circuit family that uses the share of party `0` as the tape of
`coinFlipFamily` and ignores the share of party `1`. -/
private def firstShareFamily (_ : ℕ) : Circuit Boolean.signature (2 * (0 + 1)) (2 * 1) :=
  Circuit.wiring _ fun _ => 0

/-- The coin-sharing protocol with `firstShareFamily` in place of `xorRandCircuit`. -/
private def firstShareProtocol : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) :=
  compose (randSFEHybrid 2 fun _ => 1)
    (fsfeCircuitFamily 2 (fun _ => 0 + 1) (fun _ => 1) firstShareFamily).toProtocol

/-- The activations of `zeroShareEnv` before its last one: party `1` submits, party `0` is
corrupted and submits the share `0`, and the adversary delivers to party `1`. -/
private def zeroShareSetup :
    ProbOracleComp (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RandSFERealQ 2)
      (RandSFERealR 2)) Unit := do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (RandSFERealQ 2) (RandSFERealR 2))
    (.inl (1, .input []))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (RandSFERealQ 2) (RandSFERealR 2))
    (.inr (.inr (.inr (.inl (0, .input [false])))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (RandSFERealQ 2) (RandSFERealR 2))
    (.inr (.inr (.inr (.inr (.deliver 1)))))
  pure ()

/-- Whether an output is the bit `0`. -/
private def isZeroOutput : Option (SFEOutput (List Bool)) → Bool
  | some (.output [false]) => true
  | _ => false

/-- Polls party `i` and tests whether its output is the bit `0`. -/
private def pollZero {n : ℕ} {Q R : Type} (i : Fin n) :
    ProbOracleComp (execSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) Bool := do
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (i, .query))
  pure (isZeroOutput o)

/-- Tests whether the output of the honest party `1` is the bit `0`. -/
private def zeroShareEnv : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFERealQ 2) (RandSFERealR 2) := fun _ _ => zeroShareSetup >>= fun _ => pollZero 1

/-- Ideal functionality of the coin flip among `n` parties. -/
private abbrev flipProt (n : ℕ) :=
  (fsfeRandCircuitFamily n (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily).toProtocol

private theorem eval_real_zeroShareEnv (κ : ℕ) (z : List Bool) :
    (exec firstShareProtocol (dummyAdversary 2 _ _) {0} zeroShareEnv κ z).eval = PMF.pure true := by
  let M := corruptRouter {0} (firstShareProtocol κ {0})
  let s₀ : M.State := (PUnit.unit, { secParam := κ })
  let st r := SFEFamilyState.input (fun _ => 0 + 1) (fun _ => 1) firstShareFamily 1
    (.input ([] ++ r)) { secParam := κ }
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    show M.init.eval = PMF.pure s₀ from rfl, PMF.pure_bind,
    show zeroShareEnv κ z = ProbOracleComp.query (.inl (1, .input [])) >>= _ from rfl,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    show (M.handle (.inl (1, .input []))).run s₀ =
      ProbOracleComp.sample (BitString.uniformBits 1) >>= fun r =>
        pure (((st r).1, (PUnit.unit, (st r).2)) : _ × M.State) from rfl]
  simp only [Machine.closeEval_bind, Machine.closeEval_sample, BitString.eval_uniformBits,
    Machine.closeEval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (BitString.length_of_mem_support_uniformList hr)
  cases b <;> exact PMF.pure_map (Prod.fst : Bool × (PUnit × SFEFamilyState 2) → Bool) (true, _)

/-- Reachable states of the ideal coin flip. -/
private def FlipInv {n : ℕ} (κ : ℕ) (s : RandSFEFamilyState n) : Prop :=
  s.tape.length = 1 ∧ s.base.Valid (fun _ => 0) κ

/-- Whether the coin is `0`: decided once all inputs are present, and fair before. -/
private noncomputable def flipValue {n : ℕ} (s : RandSFEFamilyState n) : PMF Bool :=
  if s.base.sfe.allSubmitted then PMF.pure (decide (s.tape = [false]))
  else (BitString.uniformList 1).map fun r => decide (r = [false])

/-- Party activation of the ideal coin flip. -/
private abbrev flipInput {n : ℕ} (i : Fin n) (x : SFEInput (List Bool)) (s : RandSFEFamilyState n) :
    ProbComp (Option (SFEOutput (List Bool)) × RandSFEFamilyState n) :=
  RandSFEFamilyState.input (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily i x s

private theorem flipInput_fair {n : ℕ} (κ : ℕ) (i : Fin n) (x : SFEInput (List Bool))
    {s : RandSFEFamilyState n} (hs : FlipInv κ s) :
    IsFair (flipInput i x s).eval (fun y => FlipInv κ y.2) (fun y => flipValue y.2)
      (flipValue s) := by
  cases x with
  | query => exact .pure_snd flipValue _ hs
  | input v =>
    let b := s.base.submit (fun _ => 0) i v
    have hInv t (ht : t.length = 1) : FlipInv κ ⟨b, t⟩ := ⟨ht, hs.2.inputWith _ i (.input v)⟩
    dsimp only [flipInput, RandSFEFamilyState.input, RandSFEFamilyState.inputWith]
    split_ifs with h
    · rw [ProbComp.eval_map, BitString.eval_uniformBits, hs.1]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact IsFair.map ⟨by simp [flipValue, h.1, h.2, PMF.map, Function.comp_def],
        fun r hr => hInv r (BitString.length_of_mem_support_uniformList hr)⟩
    · rw [ProbComp.eval_pure]
      have hall : b.sfe.allSubmitted = s.base.sfe.allSubmitted := by
        cases hs0 : s.base.sfe.allSubmitted
        · simpa only [hs0, Bool.not_false, Bool.true_and, Bool.not_eq_true] using h
        · simp only [b, SFEFamilyState.submit, SFEFamilyState.inputWith, SFEState.input]
          split_ifs with hv hi <;> first | exact hs0 |
            exact absurd ((SFEState.allSubmitted_eq_true _).mp hs0 i) (by simpa using hi)
      exact (show flipValue ⟨b, s.tape⟩ = flipValue s by simp only [flipValue, hall]) ▸
        .pure_snd flipValue _ (hInv s.tape hs.1)

/-- A poll that returns the bit `0` witnesses that the coin is decided and `0`. -/
private theorem flipValue_eq_of_isZeroOutput {n κ : ℕ} {s : RandSFEFamilyState n}
    (hs : FlipInv κ s) (i : Fin n)
    (h : isZeroOutput (s.base.sfe.partyOutput
      (randCircuitEval n 0 1 1 (coinFlipFamily s.base.secParam) s.tape) i) = true) :
    flipValue s = PMF.pure true := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hs.1
  by_cases hall : ∀ i : Fin n, (s.base.sfe.inputs i).isSome
  · simp only [SFEState.partyOutput, SFEState.eval?, dite_eq_left hall,
      show (fun i => (s.base.sfe.inputs i).get (hall i)) = fun _ => []
        from funext fun i => List.length_eq_zero_iff.mp (hs.2.inputs_length i _ (by simp)), hb,
      randCircuitEval_coinFlip, Option.map_some, flipValue,
      ite_eq_left ((SFEState.allSubmitted_eq_true _).mpr hall)] at h ⊢
    cases b <;> first | rfl | (split_ifs at h <;> simp [isZeroOutput] at h)
  · cases s.base.sfe.delivered i <;>
      simp [SFEState.partyOutput, SFEState.eval?, hall, isZeroOutput] at h

private theorem isFairGame_flip {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) :
    IsFairGame (corruptRouter C (flipProt n κ C)) (FlipInv κ) flipValue := by
  rintro (⟨i, x⟩ | ⟨i, x⟩ | q) s hs
  · erw [closeEval_corruptRouter_inl]
    split_ifs <;> first | exact .pure_snd flipValue _ hs |
      exact (Machine.closeEval_sample _ ▸ flipInput_fair κ i x hs)
  · by_cases hi : i ∈ C
    · exact (closeEval_corruptRouter_inr_inl_mem C (flipProt n κ C) hi x s).trans
        (congrArg _ (Machine.closeEval_sample _)) ▸ .map (flipInput_fair κ i x hs)
    · exact closeEval_corruptRouter_inr_inl_notMem C (flipProt n κ C) hi x s ▸ .pure_snd _ _ hs
  · erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_sample]
    cases q <;> simp only [flipProt, fsfeRandCircuitFamily, IdealFunctionality.toProtocol,
      RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor, StateT.run,
      ProbComp.eval_pure] <;> try split_ifs
    all_goals exact .map (.pure_snd flipValue _ ⟨hs.1, hs.2.secParam_eq, hs.2.inputs_length⟩)

private theorem isFairGame_execMachine {n : ℕ} {In Out NQ NR AQ AR : Type}
    {π : Protocol n In Out NQ NR} {κ : ℕ} {C : Finset (Fin n)} {Inv : (π κ C).State → Prop}
    {K : (π κ C).State → PMF Bool} (h : IsFairGame (corruptRouter C (π κ C)) Inv K)
    (S : ExecAdversary n In Out NQ NR AQ AR) :
    IsFairGame (execMachine π S κ C) (fun s => Inv s.2) (fun s => K s.2) := by
  rintro (⟨i, x⟩ | q) s hs
  · by_cases hi : i ∈ C
    · exact execMachine_handle_inl_of_mem _ _ _ _ hi x ▸ .pure_snd
        (S := (execMachine π S κ C).State) (Inv := fun s => Inv s.2) (fun s => K s.2) _ hs
    · rw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
      exact .map ((closeEval_corruptRouter_inl C (π κ C) i x s.2).trans (ite_eq_right hi) ▸
        h (.inl (i, x)) s.2 hs)
  · rw [execMachine_handle_inr, Machine.closeEval_map]
    exact .map (h.runFrom (liftNet (((S κ C).handle q).run s.1)) s.2 hs)

/-- No simulator makes the honest party `i` output the bit `0` in the ideal coin flip with
probability above `1 / 2`, whatever happens before the last activation: the simulator may learn the
coin early and withhold the output, but this only lowers the probability. -/
private theorem eval_ideal_flip_le {n : ℕ} {Q R : Type}
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n) Q R) {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (setup : ProbOracleComp (execSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) Unit)
    (κ : ℕ) (z : List Bool) :
    (exec (flipProt n) S C (fun _ _ => setup >>= fun _ => pollZero i) κ z).eval true ≤ 2⁻¹ := by
  refine IsFairGame.eval_run_le (isFairGame_execMachine (isFairGame_flip κ C) S) setup _
    (fun s hs => ?_) fun s hs => ?_
  · rw [pollZero, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      execMachine_handle_inl_of_notMem (flipProt n) S κ C hi]
    simp only [flipProt, fsfeRandCircuitFamily, IdealFunctionality.toProtocol, StateT.run,
      RandSFEFamilyState.input, RandSFEFamilyState.inputWith, ProbComp.eval_pure,
      Machine.closeEval_map, Machine.closeEval_sample,
      PMF.pure_map, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure]
    cases ho : isZeroOutput _ <;> simp [ho, flipValue_eq_of_isZeroOutput hs i]
  · rw [(PMF.mem_support_pure_iff _ _).mp (mem_support_execMachine_init hs).2]
    have : Nonempty (Fin n) := ⟨i⟩
    exact ⟨⟨rfl, rfl, by simp⟩, by simp [flipValue, SFEState.allSubmitted,
      BitString.uniformList_apply]⟩

private theorem eval_ideal_zeroShareEnv_le (S : Adversary 2 (RandSFERealQ 2) (RandSFERealR 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))) (κ : ℕ) (z : List Bool) :
    (exec (flipProt 2) S {0} zeroShareEnv κ z).eval true ≤ 2⁻¹ :=
  eval_ideal_flip_le S (by decide) zeroShareSetup κ z

-- Using the share of a single, corrupted party as the tape is insecure: every simulator has
-- advantage at least `1 / 2`. With the XOR of all shares the simulator is exact for every
-- corruption set, including the full one, and every environment.
private example (κ : ℕ) (z : List Bool)
    (S : Adversary 2 (RandSFERealQ 2) (RandSFERealR 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))) :
    2⁻¹ ≤ advantage firstShareProtocol (flipProt 2) (dummyAdversary 2 _ _) S {0} zeroShareEnv κ z ∧
      ∀ C Z, advantage (randSFEProtocol 2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily)
        (flipProt 2) (dummyAdversary 2 _ _)
        (randSFESim 2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily) C Z κ z = 0 := by
  refine ⟨?_, fun C Z => by rw [advantage, eval_exec_randSFESim_eq, Game.advantage_self]⟩
  have hreal := ENNReal.toReal_mono (by simp) (eval_ideal_zeroShareEnv_le S κ z)
  rw [advantage, eval_real_zeroShareEnv, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
  norm_num at hreal ⊢
  linarith

/-! #### Composition with malicious GMW over threshold Dolev–Strong -/

private abbrev RandDSQ (n : ℕ) := RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ n)
private abbrev RandDSR (n : ℕ) := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR n)
private abbrev RandDSOTQ (n : ℕ) :=
  RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ n)
private abbrev RandDSOTR (n : ℕ) :=
  RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR n)

-- Emulation among three parties with threshold `t = 1`, for every control port, with and without
-- the execution cap.
private example {Q R : Type} (control : WordPort Q R) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let party := sfeFamilyPartyPort 3
    let F := (fsfeRandCircuitFamily 3 w w coinSwapOut coinSwapFamily).toProtocol
    let π := randSFEProtocolOfDolevStrong 3 1 w w coinSwapOut coinSwapFamily
    let ρ := randSFEProtocolOfDolevStrongBitOT 3 1 w w coinSwapOut coinSwapFamily
    let tgt := maliciousGMWCircuitFamilyTarget 3 Q R
    let cut := randSFEExecCutTarget 3 w w coinSwapOut coinSwapFamily control
    Computational.EmulatesOn party control (randSFEOfDolevStrongThresholdSource 3 1 control) tgt
        π F ∧
      Computational.EmulatesOn party control
        (randSFEOfDolevStrongExecCutThresholdSource 3 1 control) cut π F ∧
      Computational.EmulatesOn party control (randSFEOfDolevStrongBitOTThresholdSource 3 1 control)
        tgt ρ F ∧
      Computational.EmulatesOn party control
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 control) cut ρ F := by
  intro w party F π ρ tgt cut
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 3
  exact ⟨randSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le _ hw hw hcode,
    randSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le _ hw hw hcode,
    randSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le _ hw hw hcode,
    randSFEOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le _ hw hw hcode⟩

-- The threshold is enforced: with three parties, the profiles reject two corrupted parties at
-- `t = 1` and accept one, also if it is not the first one, or all three.
private example (C : Finset (Fin 3)) (hC : C.card = 1 ∨ C = Finset.univ) :
    let party := sfeFamilyPartyPort 3
    let p := randSFEOfDolevStrongRealNetPort 3
    let q := randSFEOfDolevStrongBitOTRealNetPort 3
    let Y := randSFEEnv 3 (R := RandDSR 3) fun _ _ => (.inr (.inl ()) : RandDSQ 3)
    let Z := randSFEEnv 3 (R := RandDSOTR 3) fun _ _ => (.inr (.inl ()) : RandDSOTQ 3)
    let D := dummyAdversary 3 (RandDSQ 3) (RandDSR 3)
    let E := dummyAdversary 3 (RandDSOTQ 3) (RandDSOTR 3)
    (randSFEOfDolevStrongExecCutThresholdSource 3 1 p).Tests party p D C Y ∧
      (randSFEOfDolevStrongBitOTThresholdSource 3 1 q).Tests party q E C Z ∧
      (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 q).Tests party q E C Z ∧
      ¬ (randSFEOfDolevStrongThresholdSource 3 1 p).Tests party p D {0, 1} Y ∧
      ¬ (randSFEOfDolevStrongBitOTThresholdSource 3 1 q).Tests party q E {0, 1} Z ∧
      ¬ (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 q).Tests party q E {0, 1} Z := by
  intro party p q Y Z D E
  have hY : Y.IsPPT party p := randSFEEnv_isPPT 3 p (.const _)
  have hZ : Z.IsPPT party q := randSFEEnv_isPPT 3 q (.const _)
  have hYc : HasPolyRequestCost party p Y := randSFEEnv_cost 3 p (.const _)
  have hZc : HasPolyRequestCost party q Z := randSFEEnv_cost 3 q (.const _)
  have hC' : C.card ≤ 1 ∨ C = Finset.univ := hC.imp_left le_of_eq
  have hq (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary C E Z κ z) 4 :=
    (isQueryBounded_absorb_randSFEEnv C _ κ z).of_le fun c => by cases c <;> simp
  have hno : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) := by
    decide
  exact ⟨⟨hY, hC', hYc⟩,
    ⟨hZ, hC', .inr ⟨4, fun κ z => by simpa using hq κ z⟩⟩,
    ⟨hZ, hZc, hC'⟩, fun h => hno h.2, fun h => hno h.2.1, fun h => hno h.2.2⟩

-- `hcomStashAdv` is not eligible for the source profiles, but the execution caps and output laws
-- apply to it, for every corruption set, also above the threshold `t = 0`.
private example (C : Finset (Fin 3)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let party := sfeFamilyPartyPort 3
    let A := hcomStashAdv 3 (randSFEOfDolevStrongRealNetPort 3) (.inl (1, .query))
    let B := hcomStashAdv 3 (randSFEOfDolevStrongBitOTRealNetPort 3) (.inl (1, .query))
    let Z := randSFEEnv 3 (R := List Bool) hcomMsgCtrlQ
    let F := (fsfeRandCircuitFamily 3 w w coinSwapOut coinSwapFamily).toProtocol
    let π := randSFEProtocolOfDolevStrong 3 0 w w coinSwapOut coinSwapFamily
    let ρ := randSFEProtocolOfDolevStrongBitOT 3 0 w w coinSwapOut coinSwapFamily
    ¬ (randSFEOfDolevStrongThresholdSource 3 0 msgPort).Eligible msgPort A ∧
      ¬ (randSFEOfDolevStrongBitOTThresholdSource 3 0 msgPort).Eligible msgPort B ∧
      Computational.ExecCap party (randSFEOfDolevStrongNetPort 3) msgPort π A C Z ∧
      Computational.ExecCap party (randSFEOfDolevStrongBitOTNetPort 3) msgPort ρ B C Z ∧
      IsPPT encBool (fun κ z => exec π A C Z κ z) ∧
      IsPPT encBool (fun κ z => exec ρ B C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim (randSFESimOfDolevStrong 3 0 w w coinSwapOut coinSwapFamily) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec F
        (compSim (randSFESimOfDolevStrongBitOT 3 0 w w coinSwapOut coinSwapFamily) B) C Z κ z) := by
  intro w party A B Z F π ρ
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 3
  have hinj {R' : Type} : Function.Injective
      (fun k : ℕ => (.inl (some (.output (encUnary k))) : Option (SFEOutput (List Bool)) ⊕ R')) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hA : A.IsPPT _ msgPort := hcomStashAdv_isPPT _ _ _
  have hAc : AdversaryRequestCostBounded _ msgPort A := hcomStashAdv_cost _ _ _
  have hB : B.IsPPT _ msgPort := hcomStashAdv_isPPT _ _ _
  have hBc : AdversaryRequestCostBounded _ msgPort B := hcomStashAdv_cost _ _ _
  have hZ : Z.IsPPT party msgPort := randSFEEnv_isPPT 3 msgPort computable_hcomMsgCtrlQ
  have hcost : HasPolyRequestCost party msgPort Z :=
    randSFEEnv_cost 3 msgPort computable_hcomMsgCtrlQ
  exact ⟨fun h => not_steady_hcomStashAdv _ _ hinj h.2,
    fun h => not_steady_hcomStashAdv _ _ hinj h.2,
    execCap_randSFEProtocolOfDolevStrong_of_cost _ hw hw hcode hA hAc C hcost,
    execCap_randSFEProtocolOfDolevStrongBitOT_of_cost _ hw hw hcode hB hBc C hcost,
    isPPT_real_exec_randSFEOfDolevStrong_of_cost _ hw hw hcode hA hAc C hZ hcost,
    isPPT_real_exec_randSFEOfDolevStrongBitOT_of_cost _ hw hw hcode hB hBc C hZ hcost,
    isPPT_ideal_exec_randSFEOfDolevStrong_of_cost _ hw hw hcode hA hAc C hZ hcost,
    isPPT_ideal_exec_randSFEOfDolevStrongBitOT_of_cost _ hw hw hcode hB hBc C hZ hcost⟩

private theorem isQueryBounded_absorb_feedbackEnv {n : ℕ} {In Out Q R : Type} (C : Finset (Fin n))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (absorbAdversary C (doublingAdv n Q R) (feedbackEnv n In Out) κ z) (κ + 1) := by
  have hiter := OracleComp.IsCostBounded.iterate (fun w => ProbOracleComp.IsQueryBounded.query
    (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w)) (κ + 1) [true]
  rw [Nat.mul_one] at hiter
  have hZ : ProbOracleComp.IsQueryBounded (feedbackEnv n In Out κ z) (κ + 1) :=
    hiter.bind fun _ => .pure true 0
  have h := Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight
    (partySpec n In Out) (M := doublingAdv n Q R κ C) (qM := 0) fun _ _ => .pure _ 0) hZ
  rwa [Nat.max_eq_right (Nat.zero_le 1), Nat.one_mul] at h

-- Echo doubling (`#10521`), for one corrupted party of three at `t = 1`: the profiles without a cap
-- admit it, although it makes only `κ + 1` calls, and those with an execution cap reject it. So no
-- witness for the profiles without a cap reaches the target `randSFEExecCutTarget`.
private example (C : Finset (Fin 3)) (hC : C.card ≤ 1) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let party := sfeFamilyPartyPort 3
    let A := doublingAdv 3 (RandDSQ 3) (RandDSR 3)
    let B := doublingAdv 3 (RandDSOTQ 3) (RandDSOTR 3)
    let S := compSim (randSFESimOfDolevStrong 3 1 w w coinSwapOut coinSwapFamily) A
    let T := compSim (randSFESimOfDolevStrongBitOT 3 1 w w coinSwapOut coinSwapFamily) B
    let Z := feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let F := (fsfeRandCircuitFamily 3 w w coinSwapOut coinSwapFamily).toProtocol
    let π := randSFEProtocolOfDolevStrong 3 1 w w coinSwapOut coinSwapFamily
    let ρ := randSFEProtocolOfDolevStrongBitOT 3 1 w w coinSwapOut coinSwapFamily
    let cut := randSFEExecCutTarget 3 w w coinSwapOut coinSwapFamily msgPort
    (randSFEOfDolevStrongThresholdSource 3 1 msgPort).Eligible msgPort A ∧
      (randSFEOfDolevStrongBitOTThresholdSource 3 1 msgPort).Eligible msgPort B ∧
      ¬ (randSFEOfDolevStrongExecCutThresholdSource 3 1 msgPort).Tests party msgPort A C Z ∧
      ¬ (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 msgPort).Tests party msgPort B C Z ∧
      ¬ Computational.Witness party msgPort (randSFEOfDolevStrongThresholdSource 3 1 msgPort) cut
        π F A S ∧
      ¬ Computational.Witness party msgPort (randSFEOfDolevStrongBitOTThresholdSource 3 1 msgPort)
        cut ρ F B T := by
  intro w party A B S T Z F π ρ cut
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 3
  have hZ : Z.IsPPT party msgPort := feedbackEnv_isPPT party
  have hnoS : ¬ cut.Tests party msgPort S C Z := fun h =>
    not_adversaryCap_feedbackEnv party C (compSim_doublingAdv_handle _ C) h.2.1
  have hnoT : ¬ cut.Tests party msgPort T C Z := fun h =>
    not_adversaryCap_feedbackEnv party C (compSim_doublingAdv_handle _ C) h.2.1
  have hA : SteadyAdversaryAdmissible (randSFEOfDolevStrongRealNetPort 3) msgPort A :=
    doublingAdv_steady _
  have hB : SteadyAdversaryAdmissible (randSFEOfDolevStrongBitOTRealNetPort 3) msgPort B :=
    doublingAdv_steady _
  have hS := hA.isPPT_compSim (randSFESimOfDolevStrong_isPPT (t := 1) _ hw hw hcode)
  have hT := hB.isPPT_compSim (randSFESimOfDolevStrongBitOT_isPPT (t := 1) _ hw hw hcode)
  have hout := (computable_wOut_of_code 3 hcode).polynomiallyBounded
  exact ⟨⟨doublingAdv_isPPT _, hA⟩, ⟨doublingAdv_isPPT _, hB⟩,
    fun h => hnoS ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost _ hout hS C h.2.2⟩,
    fun h => hnoT ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost _ hout hT C h.2.1⟩,
    fun h => hnoS (h.carry C Z ⟨hZ, .inl hC⟩),
    fun h => hnoT (h.carry C Z ⟨hZ, .inl hC, .inr ⟨Polynomial.X + 1, fun κ z => by
      simpa using isQueryBounded_absorb_feedbackEnv C κ z⟩⟩)⟩

/-- Advantage of `Z` against the `n`-party coin flip over threshold Dolev–Strong. -/
private noncomputable abbrev flipAdvDS (n t : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (RandDSQ n) (RandDSR n)) :
    ℕ → List Bool → ℝ≥0 :=
  advantage (randSFEProtocolOfDolevStrong n t (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily)
    (flipProt n) (dummyAdversary n _ _) (compSim (randSFESimOfDolevStrong n t (fun _ => 0)
      (fun _ => 1) (fun _ => 1) coinFlipFamily) (dummyAdversary n _ _)) C Z

/-- Advantage of `Z` against the `n`-party coin flip over threshold Dolev–Strong and bit OT. -/
private noncomputable abbrev flipAdvDSOT (n t : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (RandDSOTQ n)
      (RandDSOTR n)) : ℕ → List Bool → ℝ≥0 :=
  advantage (randSFEProtocolOfDolevStrongBitOT n t (fun _ => 0) (fun _ => 1) (fun _ => 1)
      coinFlipFamily) (flipProt n) (dummyAdversary n _ _) (compSim (randSFESimOfDolevStrongBitOT n t
    (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily) (dummyAdversary n _ _)) C Z

-- Exact cases, for every environment: no party, one party, and full corruption, even at `t = 0`.
-- Without corruption the simulation is exact over Dolev–Strong, but not claimed to be over bit OT.
private example (t κ : ℕ) (z : List Bool) :
    (∀ Z, flipAdvDS 0 t ∅ Z κ z = 0) ∧ (∀ C Z, flipAdvDS 1 0 C Z κ z = 0) ∧
      (∀ Z, flipAdvDS 3 0 ∅ Z κ z = 0) ∧ (∀ Z, flipAdvDS 3 0 Finset.univ Z κ z = 0) ∧
      (∀ Z, flipAdvDSOT 0 t ∅ Z κ z = 0) ∧ (∀ C Z, flipAdvDSOT 1 0 C Z κ z = 0) ∧
      ∀ Z, flipAdvDSOT 3 0 Finset.univ Z κ z = 0 := by
  refine ⟨fun Z => ?_, fun C Z => ?_, fun Z => ?_, fun Z => ?_, fun Z => ?_, fun C Z => ?_,
    fun Z => ?_⟩
  · rw [flipAdvDS, advantage, eval_exec_randSFEOfDolevStrong_eq_of_le_one zero_le_one,
      Game.advantage_self]
  · rw [flipAdvDS, advantage, eval_exec_randSFEOfDolevStrong_eq_of_le_one le_rfl,
      Game.advantage_self]
  · rw [flipAdvDS, advantage,
      eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ 3 0 _ _ _ _ _ (.inl rfl),
      Game.advantage_self]
  · rw [flipAdvDS, advantage,
      eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ 3 0 _ _ _ _ _ (.inr rfl),
      Game.advantage_self]
  · rw [flipAdvDSOT, advantage, eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one zero_le_one,
      Game.advantage_self]
  · rw [flipAdvDSOT, advantage, eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one le_rfl,
      Game.advantage_self]
  · rw [flipAdvDSOT, advantage, eval_exec_randSFEOfDolevStrongBitOT_eq_of_univ,
      Game.advantage_self]

/-- Every party always outputs the bit `0`, whatever the inputs. -/
private def zeroProtocol (n : ℕ) {NQ NR : Type} (d : NR) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun
      | .inl _ => fun s => pure (some (.output [false]), s)
      | .inr _ => fun s => pure (d, s) }

-- For every number of parties, the constant `zeroProtocol` has advantage at least `1 / 2` against
-- the coin flip and every simulator, whatever happens before an honest party is polled.
private example {n : ℕ} {NQ NR Q R : Type} (d : NR)
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR Q R)
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n) Q R) {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (setup : ProbOracleComp (execSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) Unit)
    (κ : ℕ) (z : List Bool) :
    2⁻¹ ≤ advantage (zeroProtocol n d) (flipProt n) A S C
      (fun _ _ => setup >>= fun _ => pollZero i) κ z := by
  have hreal : (exec (zeroProtocol n d) A C (fun _ _ => setup >>= fun _ => pollZero i) κ z).eval =
      PMF.pure true := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_).trans (PMF.bind_const _ _)
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ?_).trans (PMF.bind_const _ _)
    rw [pollZero, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      execMachine_handle_inl_of_notMem _ _ _ _ hi]
    simp only [zeroProtocol, StateT.run, Machine.closeEval_map, Machine.closeEval_pure,
      Machine.runFrom_pure, PMF.pure_map, PMF.pure_bind, isZeroOutput]
  have hideal := ENNReal.toReal_mono (by simp) (eval_ideal_flip_le S hi setup κ z)
  rw [advantage, hreal, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
  norm_num at hideal ⊢
  linarith

-- Both protocols beat that bound at `κ = 64` with one corrupted party of three at `t = 1`, against
-- every environment. Over bit OT, the corruption set `{1}` is not downward closed and needs a bound
-- on external calls, and the bound also holds without corruption at `t = 0`.
private example (z : List Bool)
    (Y : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RandDSQ 3) (RandDSR 3))
    (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RandDSOTQ 3)
      (RandDSOTR 3)) :
    flipAdvDS 3 1 {1} Y 64 z < 2⁻¹ ∧ flipAdvDSOT 3 1 {0} Z 64 z < 2⁻¹ ∧
      (ProbOracleComp.IsQueryBounded (Z 64 z) 4 → flipAdvDSOT 3 1 {1} Z 64 z < 2⁻¹) ∧
      flipAdvDSOT 3 0 ∅ Z 64 z < 2⁻¹ := by
  have hs : (coinFlipFamily (n := 3) 64).size = 0 := rfl
  have hp : (pairList 3).length = 3 := by decide
  have hc (i : Fin 3) : ({i} : Finset (Fin 3)).card ≤ 1 ∨ {i} = Finset.univ := .inl le_rfl
  refine ⟨(advantage_randSFEOfDolevStrong_compSim_le 3 1 _ _ _ _ _ (hc 1) Y 64 z).trans_lt ?_,
    (advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact 3 1 _ _ _ _ _ (hc 0) (by decide) Z 64
      z).trans_lt ?_,
    fun hq => (advantage_randSFEOfDolevStrongBitOT_compSim_le 3 1 _ _ _ _ _ (hc 1) Z 64 4 z
      (by rwa [absorbAdversary_dummy])).trans_lt ?_,
    (advantage_randSFEOfDolevStrongBitOT_compSim_le_of_empty 3 0 _ _ _ _ _ Z 64 z).trans_lt ?_⟩
  · rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit, hs]
    norm_num
  all_goals
    simp only [randSFEOfDolevStrongBitOTErr, maliciousGMWCircuitFamilyOfDolevStrongBitOTErr,
      maliciousGMWCircuitFamilyComposeCalls, authGMWOfBCBitOTErr, hComMulBitOTOTErr,
      hComMulOTErr, hComMulOTCalls, hComMulBitOTSlotSimBudget, authGMWBCHybridBudget,
      authGMWHybridBudget, ucAbsorbBound, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, authGMWMultiCap, authGMWPairCap,
      mpGMWMultiStride, mpGMWPairStride, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen,
      pairCount, gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit, hs, hp]
    norm_num

/-! #### Composition with malicious GMW over explicit broadcast and bit OT -/

private abbrev RandBCOTQ (n : ℕ) :=
  RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n)
private abbrev RandBCOTR (n : ℕ) :=
  RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n)

/-- Advantage of `Z` against the `n`-party coin flip over explicit broadcast and bit OT. -/
private noncomputable abbrev flipAdvBCOT (n : ℕ) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (RandBCOTQ n) (RandBCOTR n)) :
    ℕ → List Bool → ℝ≥0 :=
  advantage
    (randSFEProtocolOfBCBitOT n (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily)
    (flipProt n) (dummyAdversary n _ _)
    (compSim
      (randSFESimOfBCBitOT n (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily)
      (dummyAdversary n _ _))
    Cset Z

-- Positive non-vacuity for `randSFEOfBCBitOTExecCutSource` and `randSFEOfBCBitOTExecCutCallSource`:
-- for three parties, every corruption set (including non-downward-closed `{1, 2}`), and every `κ`,
-- the `(κ, z)`-reading `randSFEEnv`, growing `coinSwapFamily`, growing sampler `1 ^ κ`, and
-- `dummyAdversary` inhabit both `ExecCut` source profiles, both `ExecCut` target profiles, real
-- `ExecCap`, and strict-PPT output laws of both untruncated executions.
private example (Cset : Finset (Fin 3)) (κ : ℕ) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let party := sfeFamilyPartyPort 3
    let port := randSFEOfBCBitOTRealNetPort 3
    let D := dummyAdversary 3 (RandBCOTQ 3) (RandBCOTR 3)
    let Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (RandBCOTQ 3) (RandBCOTR 3) :=
      randSFEEnv 3 fun _ _ => .inr (.inl ())
    let π := randSFEProtocolOfBCBitOT 3 w w coinSwapOut coinSwapFamily
    let S := compSim (randSFESimOfBCBitOT 3 w w coinSwapOut coinSwapFamily) D
    let F := (fsfeRandCircuitFamily 3 w w coinSwapOut coinSwapFamily).toProtocol
    let draw : Computational.Sampler := fun k => pure (encUnary k)
    (randSFEOfBCBitOTExecCutSource 3 port).Eligible port D ∧
      (randSFEOfBCBitOTExecCutSource 3 port).Tests party port D Cset Z ∧
      (randSFEOfBCBitOTExecCutCallSource 3 port).tester κ 4 D Cset Z draw ∧
      (randSFEExecCutTarget 3 w w coinSwapOut coinSwapFamily port).Tests party port S Cset Z ∧
      (randSFEExecCutCallTarget 3 w w coinSwapOut coinSwapFamily port).tester κ 4 S Cset Z draw ∧
      Computational.ExecCap party (randSFEOfBCBitOTNetPort 3) port π D Cset Z ∧
      IsPPT encBool (fun k z => exec F S Cset Z k z) ∧
      IsPPT encBool (fun k z => exec π D Cset Z k z) := by
  intro w party port D Z π S F draw
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 3
  have hD : (randSFEOfBCBitOTExecCutSource 3 port).Eligible port D :=
    randSFEOfBCBitOTSource_eligible_dummy 3
  have hZ : Z.IsPPT party port := randSFEEnv_isPPT 3 port (.const _)
  have hZc : HasPolyRequestCost party port Z := randSFEEnv_cost 3 port (.const _)
  have htest : (randSFEOfBCBitOTExecCutCallSource 3 port).tester κ 4 D Cset Z draw :=
    ⟨⟨hZ, hZc⟩, .inr fun z _ =>
      (isQueryBounded_absorb_randSFEEnv Cset _ κ z).of_le fun c => by cases c <;> simp⟩
  have hS := hD.2.isPPT_compSim (randSFESimOfBCBitOT_isPPT coinSwapFamily hw hw hcode)
  exact ⟨hD, ⟨hZ, hZc⟩, htest,
    ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily
      (computable_wOut_of_code 3 hcode).polynomiallyBounded hS Cset hZc⟩,
    (randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode hD).carry
      κ 4 Cset Z draw htest,
    execCap_randSFEProtocolOfBCBitOT_of_cost coinSwapFamily hw hw hcode hD.1
      hD.2.requestCostBounded Cset hZc,
    isPPT_ideal_exec_randSFEOfBCBitOT_of_cost coinSwapFamily hw hw hcode hD.1
      hD.2.requestCostBounded Cset hZ hZc,
    isPPT_real_exec_randSFEOfBCBitOT_of_cost coinSwapFamily hw hw hcode hD.1
      hD.2.requestCostBounded Cset hZ hZc⟩

-- Hidden randomness: every party outputs the random bit, and the protocol emulates this coin flip
-- among three parties into the capped target. At `κ = 64` an environment with four calls has
-- advantage below `1 / 2` for the corruption set `{1, 2}`, a majority that is not downward closed.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) (z : List Bool) :
    (∀ (b : Bool) (i : Fin 3),
        randCircuitEval 3 0 1 1 (coinFlipFamily 0) [b] (fun _ => []) i = [b]) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl (randSFEOfBCBitOTExecCutSource 3 ctl)
        (randSFEExecCutTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily ctl)
        (randSFEProtocolOfBCBitOT 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily)
        (flipProt 3) ∧
      ∀ Z, ProbOracleComp.IsQueryBounded (Z 64 z) 4 → flipAdvBCOT 3 {1, 2} Z 64 z < 2⁻¹ := by
  refine ⟨randCircuitEval_coinFlip 0,
    randSFEOfBCBitOT_emulatesOn_execCut_of_syncBarrier _ (.const 0) (.const 1)
      (.const (encOut := Boolean.encCode) (coinFlipFamily (n := 3) 0).code),
    fun Z hq => (advantage_randSFEOfBCBitOT_compSim_le 3 _ _ _ _ _ _ Z 64 4 z
      (by rwa [absorbAdversary_dummy])).trans_lt ?_⟩
  have hs : (coinFlipFamily (n := 3) 64).size = 0 := rfl
  have hp : (pairList 3).length = 3 := by decide
  simp only [randSFEOfBCBitOTErr, maliciousGMWCircuitFamilyComposeCalls, authGMWOfBCBitOTErr,
    hComMulBitOTOTErr, hComMulOTErr, hComMulOTCalls, hComMulBitOTSlotSimBudget,
    authGMWBCHybridBudget, authGMWHybridBudget, ucAbsorbBound, authGMWOfBitOTBaseErr,
    authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, authGMWMultiCap,
    authGMWPairCap, mpGMWMultiStride, mpGMWPairStride, mulExtCap, mulSlotStride, mulCheckReps,
    mulOTLen, pairCount, gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit, hs,
    hp]
  norm_num

-- Boundary cases, for every environment, without a bound on calls: no party, one party, all
-- parties corrupted (exact), and no party corrupted (below `1 / 2` at `κ = 64`).
private example (κ : ℕ) (z : List Bool) :
    (∀ Z, flipAdvBCOT 0 ∅ Z κ z = 0) ∧ (∀ Cset Z, flipAdvBCOT 1 Cset Z κ z = 0) ∧
      (∀ Z, flipAdvBCOT 3 Finset.univ Z κ z = 0) ∧ ∀ Z, flipAdvBCOT 3 ∅ Z 64 z < 2⁻¹ := by
  refine ⟨fun Z => ?_, fun Cset Z => ?_, fun Z => ?_, fun Z =>
    (advantage_randSFEOfBCBitOT_compSim_le_of_empty 3 _ _ _ _ _ Z 64 z).trans_lt ?_⟩
  · rw [flipAdvBCOT, advantage, eval_exec_randSFEOfBCBitOT_eq_of_le_one _ _ _ _ _ zero_le_one,
      Game.advantage_self]
  · rw [flipAdvBCOT, advantage, eval_exec_randSFEOfBCBitOT_eq_of_le_one _ _ _ _ _ le_rfl,
      Game.advantage_self]
  · rw [flipAdvBCOT, advantage, eval_exec_randSFEOfBCBitOT_eq_of_univ, Game.advantage_self]
  · have hs : (coinFlipFamily (n := 3) 64).size = 0 := rfl
    have hp : (pairList 3).length = 3 := by decide
    simp only [authGMWPairCap, mpGMWPairStride, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen,
      pairCount, gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit, hs, hp]
    norm_num

-- Echo doubling (`#10521`), for three parties and every corruption set: the uncapped profiles admit
-- the steady `doublingAdv` with `feedbackEnv`, which make only `κ + 1` external calls, but replies
-- of length `2 ^ (κ + 1)` exceed every execution cap. So the capped profiles reject this pair, and
-- `randSFESimOfBCBitOT` gives no witness (asymptotic or call-indexed) into the capped target.
private example (Cset : Finset (Fin 3)) (κ : ℕ) (draw : Computational.Sampler) :
    let party := sfeFamilyPartyPort 3
    let A := doublingAdv 3 (RandBCOTQ 3) (RandBCOTR 3)
    let Z := feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let π := randSFEProtocolOfBCBitOT 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily
    let S := compSim
      (randSFESimOfBCBitOT 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily) A
    let F := flipProt 3
    let cut := randSFEExecCutTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily msgPort
    (randSFEOfBCBitOTSource 3 msgPort).Tests party msgPort A Cset Z ∧
      ¬ (randSFEOfBCBitOTExecCutSource 3 msgPort).Tests party msgPort A Cset Z ∧
      ¬ Computational.Witness party msgPort (randSFEOfBCBitOTSource 3 msgPort) cut π F A S ∧
      (randSFEOfBCBitOTCallSource 3 msgPort).tester κ (κ + 1) A Cset Z draw ∧
      ∀ Φ ε, ¬ Computational.ConcreteWitness (randSFEOfBCBitOTCallSource 3 msgPort)
        (randSFEExecCutCallTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily msgPort)
        π F A S Φ ε := by
  intro party A Z π S F cut
  have hZ : (randSFEOfBCBitOTSource 3 msgPort).Tests party msgPort A Cset Z :=
    ⟨feedbackEnv_isPPT party, .inr ⟨Polynomial.X + 1, fun k z => by
      simpa using isQueryBounded_absorb_feedbackEnv Cset k z⟩⟩
  have hZc : (randSFEOfBCBitOTCallSource 3 msgPort).tester κ (κ + 1) A Cset Z draw :=
    .inr fun z _ => isQueryBounded_absorb_feedbackEnv Cset κ z
  have hnoS : ¬ cut.Tests party msgPort S Cset Z := fun h =>
    not_adversaryCap_feedbackEnv party Cset (compSim_doublingAdv_handle _ Cset) h.2.1
  have hA : (randSFEOfBCBitOTSource 3 msgPort).Eligible msgPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hS := hA.2.isPPT_compSim (randSFESimOfBCBitOT_isPPT coinFlipFamily (.const 0) (.const 1)
    (.const (encOut := Boolean.encCode) (coinFlipFamily (n := 3) 0).code))
  exact ⟨hZ, fun h => hnoS ⟨h.1, execCap_fsfeRandCircuitFamily_of_cost _ (.const 1) hS Cset h.2⟩,
    fun h => hnoS (h.carry Cset Z hZ), hZc,
    fun _ _ w => hnoS (w.carry κ (κ + 1) Cset Z draw hZc)⟩

/-! #### Direct coverage of `Functionality`, `Hybrid`, `FullCorruption`, `Operation`, `Coupling`,
`Simulation`, and `Realize` APIs -/

/-- Computable round-trip probe for `encRandSFEFamilyState` and `randSFEFamilyStateDecoder`. -/
private def roundTripRandSFEState (s : RandSFEFamilyState 2) : RandSFEFamilyState 2 :=
  (randSFEFamilyStateDecoder 2).decode (encRandSFEFamilyState 2 s)

-- State codec round-trip, wrong-length/write-once submission, exact output width, typed strict-PPT
-- party step, derived unary output width, and reply cap (including a non-uniform selector family).
private example (κ : ℕ) (sel : ℕ → Bool) (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let s : RandSFEFamilyState 2 :=
      ⟨⟨3, { inputs := ![some [true, false], none], delivered := ![true, false],
             aborted := true }⟩, [true, false, true]⟩
    let s0 : SFEFamilyState 2 := { secParam := 0 }
    let s1 := SFEFamilyState.submit w 0 [true] (SFEFamilyState.submit w 0 [true, false] s0)
    let Csel : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 2) (2 * 1) := fun κ =>
      Circuit.wiring _ fun _ => if sel κ then 0 else 1
    roundTripRandSFEState s = s ∧
      s1.sfe.inputs 0 = some [true] ∧
      (SFEFamilyState.submit w 0 [false] s1).sfe.inputs 0 = some [true] ∧
      (randCircuitEval 2 (κ + 1) (κ + 1) (coinSwapOut κ) (coinSwapFamily κ) []
        (fun _ => []) 0).length = coinSwapOut κ ∧
      ComputableInPolyTime coinSwapOut encUnary encUnary ∧
      ComputableInPolyTime (fun t : SFEState 2 (List Bool) => t.allSubmitted)
        (encSFEBitsState 2) encBool ∧
      ComputableInPolyTime
        (fun p : SFEBackdoor 2 × SFEFamilyState 2 => SFEFamilyState.backdoor p.1 p.2)
        (encProd (sfeBackPort 2).query (encSFEFamilyState 2))
        (encProd (sfeBackPort 2).reply (encSFEFamilyState 2)) ∧
      (encSFEFamilyState 2 (SFEFamilyState.backdoor .abort s0).2).length =
        (encSFEFamilyState 2 s0).length ∧
      IsPPTOn (encProd (sfeFamilyPartyPort 2).query (encRandSFEFamilyState 2))
        (encProd (sfeFamilyPartyPort 2).reply (encRandSFEFamilyState 2))
        (fun p : (Fin 2 × SFEInput (List Bool)) × RandSFEFamilyState 2 =>
          RandSFEFamilyState.input w w coinSwapOut coinSwapFamily p.1.1 p.1.2 p.2) ∧
      Computational.ReplyCap
        (fun κ set => corruptRouter set
          ((fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel).toProtocol κ set))
        WordInterface.empty (sfeFamilyPartyPort 2) (sfeFamilyIdealNetPort 2) C Z := by
  intro w s s0 s1 Csel
  have hw := ComputableInPolyTime.unary_to_binary.comp computable_coinSwapWidth
  exact ⟨(randSFEFamilyStateDecoder 2).decode_enc s, rfl, rfl,
    length_randCircuitEval 2 (κ + 1) (κ + 1) (coinSwapOut κ) (coinSwapFamily κ) [] _ 0,
    computable_wOut_of_code 2 (computable_coinSwapFamily_code 2),
    computable_sfe_allSubmitted (.id' (encIn := encSFEBitsState 2)),
    computable_sfeFamilyState_backdoor 2,
    length_encSFEFamilyState_backdoor .abort s0,
    RandSFEFamilyState.isPPTOn_input 2 hw (computable_coinSwapFamily_code 2),
    fsfeRandCircuitFamily_replyCap 2 Csel (.const 1) C Z⟩

-- Negligible errors over bit OT, with and without Dolev–Strong broadcast, at `n = 0` and on an
-- arbitrary non-uniform selector family.
private example (sel : ℕ → Bool) :
    let C0 : (κ : ℕ) → Circuit Boolean.signature (0 * 0 + 1) (0 * 0) :=
      fun _ => Circuit.wiring _ Fin.elim0
    let Csel : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 2) (2 * 1) := fun κ =>
      Circuit.wiring _ fun _ => if sel κ then 0 else 1
    let w (k : ℕ) : ℕ → ℕ := fun _ => k
    Negligible (fun κ => randSFEOfBitOTErr 0 (w 0) (w 1) (w 0) C0 κ κ) ∧
      Negligible (fun κ => randSFEOfBitOTErr 2 (w 0) (w 2) (w 1) Csel κ (κ + 1)) ∧
      Negligible (fun κ => randSFEOfDolevStrongBitOTErr 0 (w 0) (w 1) (w 0) C0 κ κ) ∧
      Negligible (fun κ => randSFEOfDolevStrongBitOTErr 2 (w 0) (w 2) (w 1) Csel κ (κ + 1)) := by
  intro C0 Csel w
  have h0 : PolynomiallyBounded (gmwCircuitFamilyCap 0 (fun κ => w 0 κ + w 1 κ) (w 0)
      (xorRandCircuit 0 (w 0) (w 1) (w 0) C0)) := by
    refine (PolynomiallyBounded.const 5).mono_of_le fun κ => ?_
    rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    exact le_rfl
  have hsel : PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun κ => w 0 κ + w 2 κ) (w 1)
      (xorRandCircuit 2 (w 0) (w 2) (w 1) Csel)) := by
    refine (PolynomiallyBounded.const 63).mono_of_le fun κ => ?_
    rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    exact le_rfl
  exact ⟨negligible_randSFEOfBitOTErr C0 h0 (by fun_prop),
    negligible_randSFEOfBitOTErr Csel hsel (by fun_prop),
    negligible_randSFEOfDolevStrongBitOTErr C0 h0 (by fun_prop),
    negligible_randSFEOfDolevStrongBitOTErr Csel hsel (by fun_prop)⟩

-- Simulator query/reply translation, single-step handler law, arbitrary-width reply boundedness,
-- and composition of `randSFEHybrid` over a strict-PPT subroutine (`firstShareProtocol`).
private example (wIn wRand : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : RandSFERealQ 2) :
    let rOut : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) :=
      .inl (some (.output [true]))
    stripTape 1 2 (.input [true, false, true]) = .input [true] ∧
      stripTape 1 2 (.input [true, false]) = .query ∧
      stripTape 1 2 .query = .query ∧
      randSFESimQuery (n := 2) 1 2 (.inl (0, .query)) = .inr .query ∧
      randSFESimQuery (n := 2) 1 2 (.inr (.inl ())) = .inr .query ∧
      randSFESimQuery (n := 2) 1 2 (.inr (.inr (.inl (0, .input [true, false, true])))) =
        .inl (0, .input [true]) ∧
      randSFESimQuery (n := 2) 1 2 (.inr (.inr (.inr (.deliver 1)))) = .inr (.deliver 1) ∧
      randSFESimReply (n := 2) (.inl (0, .query)) rOut = .inl none ∧
      randSFESimReply (n := 2) (.inr (.inl ())) rOut = .inr (.inl ()) ∧
      randSFESimReply (n := 2) (.inr (.inr (.inl (0, .input [true])))) rOut =
        .inr (.inr (.inl none)) ∧
      randSFESimReply (n := 2) (.inr (.inr (.inl (0, .query)))) rOut = .inr (.inr rOut) ∧
      randSFESimReply (n := 2) (.inr (.inr (.inr .query))) (.inr .ack) =
        .inr (.inr (.inr .ack)) ∧
      ((randSFEHonestSim 2 wIn wRand κ C).handle q).run PUnit.unit =
        (fun r => (randSFESimReply q r, PUnit.unit)) <$>
          queryNet (randSFESimQuery (wIn κ) (wRand κ) q) ∧
      Machine.IsReplyBounded (randSFEHonestSim 2 wIn wRand)
        (WordInterface.net (sfeFamilyIdealNetPort 2))
        (WordInterface.net (randSFERealNetPort 2)) ∧
      firstShareProtocol.IsPPT (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (sfeFamilyIdealNetPort 2)) := by
  have hsub := (fsfeCircuitFamily_isPPT 2 firstShareFamily (.const 1)
    (.const (encOut := Boolean.encCode) (firstShareFamily 0).code)).toProtocol
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    randSFEHonestSim_handle_run 2 wIn wRand κ C q PUnit.unit,
    randSFEHonestSim_isReplyBounded 2 wIn wRand,
    randSFEHybrid_isPPT_compose 2 (.const 1) hsub⟩

-- `FullCorruption`, `eval_exec_randSFEHonestSim_eq`, and uncapped `randSFE_concreteWitness`
-- (including definitional compatibility with `maliciousGMWCircuitFamilyRuntimeTarget`).
private example (κ : ℕ) (z : List Bool)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ 2) (RandSFERealR 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let F := (fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 1) (fun _ => 1)
      coinFlipFamily).toProtocol
    let S₀ := randSFEHonestSim 2 (fun _ => 0) (fun _ => 1)
    let Sloc : Adversary 2 (RandSFERealQ 2) (RandSFERealR 2)
        (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) := localSim firstShareProtocol
    let Sfull := fullCorruptionSim firstShareProtocol S₀
    let port := randSFERealNetPort 2
    (exec firstShareProtocol (dummyAdversary 2 _ _) Finset.univ Z κ z).eval =
        (exec F Sloc Finset.univ Z κ z).eval ∧
      (exec firstShareProtocol (dummyAdversary 2 _ _) Finset.univ Z κ z).eval =
        (exec F Sfull Finset.univ Z κ z).eval ∧
      exec F Sfull {0} Z = exec F S₀ {0} Z ∧
      Sloc.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      Sfull.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      Machine.IsPPTFamily (fun κ C => if (0 : Fin 2) ∈ C then Sloc κ C else S₀ κ C)
        (WordInterface.net (sfeFamilyIdealNetPort 2)) (WordInterface.net port) ∧
      (exec (randSFEProtocol 2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily)
          (dummyAdversary 2 _ _) {0} Z κ z).eval = (exec F S₀ {0} Z κ z).eval ∧
      Computational.ConcreteWitness
        (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port
          (randSFESource 2 port) (fun _ => 0))
        (maliciousGMWCircuitFamilyRuntimeTarget 2 port)
        (randSFEProtocol 2 w w coinSwapOut coinSwapFamily)
        (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
        (dummyAdversary 2 _ _)
        (compSim (randSFESim 2 w w coinSwapOut coinSwapFamily) (dummyAdversary 2 _ _))
        (fun _ b => b) (fun _ _ => 0) := by
  intro w F S₀ Sloc Sfull port
  have hπ : firstShareProtocol.IsPPT (sfeFamilyPartyPort 2)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort 2)) :=
    randSFEHybrid_isPPT_compose 2 (.const 1)
      (fsfeCircuitFamily_isPPT 2 firstShareFamily (.const 1)
        (.const (encOut := Boolean.encCode) (firstShareFamily 0).code)).toProtocol
  have hidx := WordPort.computable_partyIndex (n := 2) sfeFamilyInputPort
  have hS₀ : S₀.IsPPT (sfeFamilyIdealNetPort 2) port :=
    randSFEHonestSim_isPPT 2 (.const 0) (.const 1)
  have hloc : Sloc.IsPPT (sfeFamilyIdealNetPort 2) port :=
    Protocol.IsPPT.localSim (sfeFamilyIdealNetPort 2) hidx hπ
  have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  exact ⟨eval_exec_localSim_univ firstShareProtocol F Z κ z,
    eval_exec_fullCorruptionSim_univ firstShareProtocol F S₀ Z κ z,
    exec_fullCorruptionSim_of_ne firstShareProtocol F S₀ hne Z,
    hloc, Adversary.IsPPT.fullCorruptionSim hS₀ hidx hπ,
    Machine.IsPPTFamily.ite_corrupted (fun C : Finset (Fin 2) => (0 : Fin 2) ∈ C) hloc hS₀,
    eval_exec_randSFEHonestSim_eq 2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFamily hne Z κ z,
    randSFE_concreteWitness coinSwapFamily computable_coinSwapWidth computable_coinSwapWidth
      (computable_coinSwapFamily_code 2) randSFESource_eligible_dummy⟩

-- `Operation`: effect classification, reply wrapping, tape law, and both handler equations.
private example (κ : ℕ) (q : (Fin 2 × SFEInput (List Bool)) ⊕ RandSFERealQ 2) :
    let w0 : ℕ → ℕ := fun _ => 0
    let w1 : ℕ → ℕ := fun _ => 1
    let Cdet := xorRandCircuit 2 w0 w1 w1 coinFlipFamily
    let Q := (fsfeCircuitFamily 2 (fun κ => w0 κ + w1 κ) w1 Cdet).toProtocol κ {0}
    let π := (fsfeRandCircuitFamily 2 w0 w1 w1 coinFlipFamily).toProtocol
    let sR : SFEFamilyState 2 := { secParam := κ }
    let sI : RandSFEFamilyState 2 := ⟨sR, [false]⟩
    let rep : RandSFEOp.Reply 2 := .inl (some (.output [true]))
    let op : RandSFEOp 2 := RandSFEOp.ofQuery {0} 0 1 q
    RandSFEOp.ofSubroutineInput 1 2 (0 : Fin 2) (.input [true, false, true]) =
        .submit 0 [true] (some [false, true]) ∧
      RandSFEOp.ofSubroutineInput 1 2 (0 : Fin 2) (.input [true]) = .noop ∧
      RandSFEOp.ofQuery ({0} : Finset (Fin 2)) 1 2 (.inl (1, .input [false])) =
        .submit 1 [false] none ∧
      RandSFEOp.ofQuery ({0} : Finset (Fin 2)) 1 2 (.inr (.inl (0, .input [false]))) = .noop ∧
      RandSFEOp.wrapReply (n := 2) (.inl (1, .query)) rep = some (.output [true]) ∧
      randSFETapeLaw 2 none = BitString.uniformList 2 ∧
      randSFETapeLaw 2 (some [true, false]) = PMF.pure [true, false] ∧
      Machine.closeEval (((corruptRouter {0} ((hybridWrap (randSFEHybrid 2 w1 κ {0})).comp
          (corruptRouter {0} Q))).handle q).run (PUnit.unit, sR)) =
        (RandSFEOp.realStep (randSFEDetInput w0 w1 w1 coinFlipFamily) SFEFamilyState.backdoor 1
          op sR).map (fun y => (RandSFEOp.wrapReply q y.1, (PUnit.unit, y.2))) ∧
      Machine.closeEval (((execMachine π (randSFEHonestSim 2 w0 w1) κ {0}).handle q).run
          ((PUnit.unit, sI) : PUnit × RandSFEFamilyState 2)) =
        (RandSFEOp.idealStep (fun i x s =>
            (RandSFEFamilyState.input w0 w1 w1 coinFlipFamily i x s).eval)
          RandSFEFamilyState.backdoor op sI).map
            (fun y => (RandSFEOp.wrapReply q y.1, (PUnit.unit, y.2))) := by
  intro w0 w1 Cdet Q π sR sI rep op
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact closeEval_randSFE_real_handle w1 κ 0 {0} Q (randSFEDetInput w0 w1 w1 coinFlipFamily)
      SFEFamilyState.backdoor (fun _ _ _ => Machine.closeEval_sample _)
      (fun _ _ => Machine.closeEval_sample _)
      (fun _ _ _ => by
        dsimp only [randSFEDetInput, SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.input]
        split_ifs <;> rfl)
      q PUnit.unit sR fun i _ hy => congrArg Prod.snd (SFEFamilyState.input_of_length_ne _ _ _ i hy)
  · exact closeEval_randSFE_ideal_handle w0 w1 κ {0} π
      (fun i x s => (RandSFEFamilyState.input w0 w1 w1 coinFlipFamily i x s).eval)
      RandSFEFamilyState.backdoor (fun _ _ _ => Machine.closeEval_sample _)
      (fun _ _ => Machine.closeEval_sample _)
      (fun i x (s : RandSFEFamilyState 2) => show
          (RandSFEFamilyState.input w0 w1 w1 coinFlipFamily i (.input x) s).eval.map
            (fun y => (none, y.2)) =
          (RandSFEFamilyState.input w0 w1 w1 coinFlipFamily i (.input x) s).eval by
        dsimp only [RandSFEFamilyState.input, RandSFEFamilyState.inputWith]
        split_ifs
        · rw [ProbComp.eval_map, PMF.map_comp]
          rfl
        · exact PMF.pure_map _ _)
      (fun _ _ => PMF.pure_map _ _) (fun _ => rfl) q PUnit.unit sI

-- `Coupling`: corrupted party `0` submitting last (honest `i₀ = 1`), admissibility boundary,
-- posterior before and after completion, pointwise poll agreement, and invariant preservation.
private example :
    let w0 : ℕ → ℕ := fun _ => 0
    let w1 : ℕ → ℕ := fun _ => 1
    let g₁ : RandSFEGhost 2 :=
      ⟨⟨⟨0, { inputs := ![none, some []] }⟩, [false]⟩, ![[], [true]]⟩
    let g₂ : RandSFEGhost 2 :=
      ⟨⟨⟨0, { inputs := ![some [], some []], delivered := ![true, true] }⟩, [false]⟩,
        ![[true], [false]]⟩
    let op : RandSFEOp 2 := .submit 0 [] (some [true])
    RandSFEGhost.Valid w0 w1 0 1 g₁ ∧
      RandSFEOp.Admissible 1 1 op ∧
      ¬ RandSFEOp.Admissible 1 (1 : Fin 2) (.submit 1 [] (some [true])) ∧
      ¬ RandSFEOp.Admissible 1 (1 : Fin 2) (.submit 0 [] (some [true, false])) ∧
      RandSFEGhost.tapePosterior 1 1 g₁ = BitString.uniformList 1 ∧
      RandSFEGhost.otherTapes 1 1 g₂.ghost = [true] ∧
      RandSFEGhost.tapePosterior 1 1 g₂ = PMF.pure [true] ∧
      (randSFEDetInput w0 w1 w1 coinFlipFamily 1 .query (RandSFEGhost.toReal 1 g₂ [true])).1 =
        some (.output [false]) ∧
      (RandSFEGhost.step w0 w1 w1 coinFlipFamily 0 op g₁).eval.map (fun y => (y.1, y.2.ideal)) =
        RandSFEOp.idealStep (fun i x s =>
            (RandSFEFamilyState.input w0 w1 w1 coinFlipFamily i x s).eval)
          RandSFEFamilyState.backdoor op g₁.ideal ∧
      ((RandSFEGhost.tapePosterior 1 1 g₁).bind fun r =>
          RandSFEOp.realStep (randSFEDetInput w0 w1 w1 coinFlipFamily) SFEFamilyState.backdoor 1 op
            (RandSFEGhost.toReal 1 g₁ r)) =
        (RandSFEGhost.step w0 w1 w1 coinFlipFamily 0 op g₁).eval.bind (fun y =>
          (RandSFEGhost.tapePosterior 1 1 y.2).map fun r => (y.1, RandSFEGhost.toReal 1 y.2 r)) ∧
      (∀ y ∈ (RandSFEGhost.step w0 w1 w1 coinFlipFamily 0 op g₁).eval.support,
        RandSFEGhost.Valid w0 w1 0 1 y.2) := by
  intro w0 w1 g₁ g₂ op
  have hg₁ : RandSFEGhost.Valid w0 w1 0 1 g₁ :=
    ⟨⟨rfl, fun i v h => by fin_cases i <;> simp_all [g₁, w0]⟩, rfl,
      fun i hne h => by fin_cases i <;> simp_all [g₁]⟩
  have hg₂ : RandSFEGhost.Valid w0 w1 0 1 g₂ :=
    ⟨⟨rfl, fun i v h => by fin_cases i <;> simp_all [g₂, w0]⟩, rfl,
      fun i hne _ => by fin_cases i <;> simp_all [g₂, w1]⟩
  have hop : RandSFEOp.Admissible 1 1 op := ⟨rfl, by decide⟩
  have hother : RandSFEGhost.otherTapes 1 1 g₂.ghost = [true] := by decide
  have hpost₂ : RandSFEGhost.tapePosterior 1 1 g₂ = PMF.pure [true] := by
    have hall : g₂.ideal.base.sfe.allSubmitted = true := by decide
    have hxor : BitString.listXor 1 [[false], [true]] = [true] := by decide
    simp only [RandSFEGhost.tapePosterior, hall, ↓reduceIte, hother, g₂, hxor]
  have hmem : [true] ∈ (RandSFEGhost.tapePosterior (w1 0) 1 g₂).support := by
    change [true] ∈ (RandSFEGhost.tapePosterior 1 1 g₂).support
    rw [hpost₂]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  refine ⟨hg₁, hop, fun h => h.2 rfl, fun h => absurd h.1 (by decide), ?_, hother, hpost₂, ?_,
    RandSFEGhost.eval_step_ideal w0 w1 w1 coinFlipFamily 0 op g₁,
    RandSFEGhost.bind_tapePosterior_realStep w0 w1 w1 coinFlipFamily hg₁ hop,
    fun _ hy => RandSFEGhost.valid_step w0 w1 w1 coinFlipFamily hg₁ hop hy⟩
  · have hnot : g₁.ideal.base.sfe.allSubmitted = false := by decide
    simp only [RandSFEGhost.tapePosterior, hnot, Bool.false_eq_true, ↓reduceIte]
  · refine (RandSFEGhost.detInput_query_toReal w0 w1 w1 coinFlipFamily hg₂ hmem 1).trans ?_
    have hall : ∀ i : Fin 2, (g₂.ideal.base.sfe.inputs i).isSome := by decide
    have hx : (fun i => (g₂.ideal.base.sfe.inputs i).get (hall i)) = fun _ => [] :=
      funext fun i => by fin_cases i <;> rfl
    simp only [SFEState.partyOutput, SFEState.eval?, dite_eq_left hall, hx, Option.map_some]
    rfl

/-! #### Composition with two-party malicious GMW hybrids (`RandSFE.TwoParty`) -/

private abbrev Rand2BotQ := RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ
private abbrev Rand2BotR := RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR
private abbrev Rand2Hc2Q := RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ
private abbrev Rand2Hc2R := RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHCom2NetR
private abbrev Rand2HcaQ := RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHComAndNetQ
private abbrev Rand2HcaR := RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHComAndNetR

/-- Shared `RuntimeBudget` inhabitation, `execCut` carry, and zero-state rejection check for the
two-party runtime-indexed endpoints (`OfHCom2` and `OfHComAnd`). -/
private theorem randSFE2_runtime_nonvacuity {NQ NR : Type}
    {port : WordPort (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR))}
    {src : Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ NQ) (Unit ⊕ NR) (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR))}
    {tgt : Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR))}
    {π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (Unit ⊕ NQ) (Unit ⊕ NR)}
    {F : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2)}
    {S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR))}
    {err : ℕ → ℝ≥0}
    (hwit : Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port src (fun _ => 0))
      (maliciousGMWCircuitFamilyRuntimeTarget 2 port) π F
      (dummyAdversary 2 _ _) S (fun _ b => b) (fun κ _ => err κ))
    (hcut : Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port
        { src with tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) port Z }
        (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port tgt (fun _ => 0))
      π F (dummyAdversary 2 _ _) S (fun _ b => b) (fun κ _ => err κ))
    (htrue : ∀ A C Z, src.tester A C Z) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR))
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ :=
      randSFEEnv 2 fun _ _ => .inr (.inl ())
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let rSrc := Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port src (fun _ => 0)
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ k, rSrc.tester k (budget k) D C Z draw ∧
        (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port tgt
          (fun _ => 0)).tester k (budget k) S C Z draw ∧
        Game.advantage (Computational.sampled (exec π D C Z) draw k)
          (Computational.sampled (exec F S C Z) draw k) ≤ err k) ∧
      ¬ rSrc.tester 0 ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw := by
  intro D Z draw rSrc
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) port := randSFEEnv_isPPT 2 port (.const _)
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port Z := randSFEEnv_cost 2 port (.const _)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  exact ⟨⟨budget, hpoly, fun k =>
      ⟨⟨htrue D C Z, Nat.zero_le _, hrun k⟩,
        hcut.carry k (budget k) C Z draw ⟨hcost, Nat.zero_le _, hrun k⟩,
        hwit.bound k (budget k) C Z draw ⟨htrue D C Z, Nat.zero_le _, hrun k⟩⟩⟩,
    fun ⟨_, _, h0, _⟩ => Computational.not_withinEnvControlTime_zero_states h0⟩

-- Two-party bit-OT endpoint on `coinSwapFamily` (all corruption sets, `q = 4`, call-free `{0}`,
-- shared-status `∅`, call-indexed `randSFEExecCutCallTarget` carry) and zero-width boundary `O`.
private example {Q R : Type} (ctl : WordPort Q R) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let O : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 0) (2 * 0) := fun _ => Circuit.wiring _ id
    let port := randSFE2OfBitOTRealNetPort
    let D := dummyAdversary 2 Rand2BotQ Rand2BotR
    let π := randSFE2ProtocolOfBitOT w w coinSwapOut coinSwapFamily
    let S := randSFE2SimOfBitOT w w coinSwapOut coinSwapFamily
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Rand2BotQ Rand2BotR :=
      randSFEEnv 2 fun _ _ => .inr (.inl ())
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let cap := gmwCircuitFamilyCap 2 (fun κ => w κ + w κ) coinSwapOut
      (xorRandCircuit 2 w w coinSwapOut coinSwapFamily)
    π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort ∧
      S.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      advantage π F D (compSim S D) C Z κ z ≤
        randSFE2OfBitOTErr w w coinSwapOut coinSwapFamily κ 4 ∧
      advantage π F D (compSim S D) {0} Z κ z ≤ authGMW2OfBitOTErr cap κ ∧
      advantage π F D (compSim S D) ∅ Z κ z ≤
        (mulExtCap (authGMW2MulCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      (randSFEExecCutCallTarget 2 w w coinSwapOut coinSwapFamily port).tester κ 4
        (compSim S D) C Z draw ∧
      Computational.ConcreteEmulates (randSFE2OfBitOTCallSource ctl)
        (maliciousGMWCircuitFamilyCallTarget 2 ctl) π F (fun _ q => q)
        (randSFE2OfBitOTErr w w coinSwapOut coinSwapFamily) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfBitOTSource ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfBitOTExecCutSource ctl)
        (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily ctl) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfBitOTExecCutSource ctl)
        (randSFEExecCutTarget 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O ctl)
        (randSFE2ProtocolOfBitOT (fun _ => 0) (fun _ => 0) (fun _ => 0) O)
        (fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O).toProtocol := by
  intro w O port D π S F Z draw cap
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hD : (randSFE2OfBitOTExecCutSource port).Eligible port D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  have hq (z' : List Bool) : ProbOracleComp.IsQueryBounded (absorbAdversary C D Z κ z') 4 :=
    (isQueryBounded_absorb_randSFEEnv C _ κ z').of_le fun s => by cases s <;> simp
  have htest : (randSFE2OfBitOTExecCutCallSource port).tester κ 4 D C Z draw :=
    ⟨⟨randSFEEnv_isPPT 2 port (.const _), randSFEEnv_cost 2 port (.const _)⟩,
      .inr fun z' _ => hq z'⟩
  exact ⟨randSFE2ProtocolOfBitOT_isPPT coinSwapFamily hw hw hcode,
    randSFE2SimOfBitOT_isPPT coinSwapFamily hw hw hcode,
    advantage_randSFE2OfBitOT_compSim_le w w coinSwapOut coinSwapFamily D C Z κ 4 z (hq z),
    advantage_randSFE2OfBitOT_compSim_le_of_exact w w coinSwapOut coinSwapFamily D
      (by decide) Z κ z,
    advantage_randSFE2OfBitOT_compSim_le_of_iff w w coinSwapOut coinSwapFamily D
      (by decide) Z κ z,
    (randSFE2OfBitOT_execCut_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode hD).carry
      κ 4 C Z draw htest,
    fun _ hA => ⟨_, randSFE2OfBitOT_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode hA⟩,
    randSFE2OfBitOT_emulatesOn_of_syncBarrier coinSwapFamily hw hw hcode,
    randSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier coinSwapFamily hw hw hcode,
    randSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier O (.const 0) (.const 0)
      (.const (encOut := Boolean.encCode) (O 0).code)⟩

-- Two-party `(fHCom2Word, fMulOTWord)` endpoint: emulation, shared-status `∅` bound, zero-width
-- boundary, `RuntimeBudget` inhabitation, `execCut` carry, and zero-state rejection.
private example {Q R : Type} (ctl : WordPort Q R) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let O : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 0) (2 * 0) := fun _ => Circuit.wiring _ id
    let port := randSFE2OfHCom2RealNetPort
    let D := dummyAdversary 2 Rand2Hc2Q Rand2Hc2R
    let π := randSFE2ProtocolOfHCom2 w w coinSwapOut coinSwapFamily
    let S := randSFE2SimOfHCom2 w w coinSwapOut coinSwapFamily
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Rand2Hc2Q Rand2Hc2R :=
      randSFEEnv 2 fun _ _ => .inr (.inl ())
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let cap := gmwCircuitFamilyCap 2 (fun κ => w κ + w κ) coinSwapOut
      (xorRandCircuit 2 w w coinSwapOut coinSwapFamily)
    π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort ∧
      S.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      advantage π F D (compSim S D) ∅ Z κ z ≤
        (mulExtCap (authGMW2MulCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHCom2Source ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHCom2ExecCutSource ctl)
        (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily ctl) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHCom2ExecCutSource ctl)
        (randSFEExecCutTarget 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O ctl)
        (randSFE2ProtocolOfHCom2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O)
        (fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O).toProtocol ∧
      ((∃ budget : ℕ → Computational.RuntimeBudget,
          Computational.RuntimeBudget.IsPolynomial budget ∧
          ∀ k, (randSFE2OfHCom2RuntimeSource port).tester k (budget k) D C Z draw ∧
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port
              (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily port)
              (fun _ => 0)).tester k (budget k) (compSim S D) C Z draw ∧
            Game.advantage (Computational.sampled (exec π D C Z) draw k)
              (Computational.sampled (exec F (compSim S D) C Z) draw k) ≤
              randSFE2OfHCom2Err w w coinSwapOut coinSwapFamily k) ∧
        ¬ (randSFE2OfHCom2RuntimeSource port).tester 0
          ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw) := by
  intro w O port D π S F Z draw cap
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hD : (randSFE2OfHCom2Source port).Eligible port D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  exact ⟨randSFE2ProtocolOfHCom2_isPPT coinSwapFamily hw hw hcode,
    randSFE2SimOfHCom2_isPPT coinSwapFamily hw hw hcode,
    advantage_randSFE2OfHCom2_compSim_le_of_iff w w coinSwapOut coinSwapFamily D
      (by decide) Z κ z,
    randSFE2OfHCom2_emulatesOn_of_syncBarrier coinSwapFamily hw hw hcode,
    randSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier coinSwapFamily hw hw hcode,
    randSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier O (.const 0) (.const 0)
      (.const (encOut := Boolean.encCode) (O 0).code),
    randSFE2_runtime_nonvacuity
      (randSFE2OfHCom2_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode hD)
      (randSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode hD)
      (fun _ _ _ => trivial) C⟩

-- Two-party `(fHComAndWord, fMulOTWord)` endpoint: exact zero-error equality at `∅` and `{0, 1}`,
-- emulation, zero-width boundary, `RuntimeBudget` inhabitation, `execCut` carry, and zero-state
-- rejection.
private example {Q R : Type} (ctl : WordPort Q R) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let O : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 0) (2 * 0) := fun _ => Circuit.wiring _ id
    let port := randSFE2OfHComAndRealNetPort
    let D := dummyAdversary 2 Rand2HcaQ Rand2HcaR
    let π := randSFE2ProtocolOfHComAnd w w coinSwapOut coinSwapFamily
    let S := randSFE2SimOfHComAnd w w coinSwapOut coinSwapFamily
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Rand2HcaQ Rand2HcaR :=
      randSFEEnv 2 fun _ _ => .inr (.inl ())
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort ∧
      S.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      (exec π D ∅ Z κ z).eval = (exec F (compSim S D) ∅ Z κ z).eval ∧
      (exec π D Finset.univ Z κ z).eval = (exec F (compSim S D) Finset.univ Z κ z).eval ∧
      advantage π F D (compSim S D) C Z κ z ≤
        randSFE2OfHComAndErr w w coinSwapOut coinSwapFamily κ ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHComAndSource ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHComAndExecCutSource ctl)
        (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily ctl) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHComAndExecCutSource ctl)
        (randSFEExecCutTarget 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O ctl)
        (randSFE2ProtocolOfHComAnd (fun _ => 0) (fun _ => 0) (fun _ => 0) O)
        (fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 0) (fun _ => 0) O).toProtocol ∧
      ((∃ budget : ℕ → Computational.RuntimeBudget,
          Computational.RuntimeBudget.IsPolynomial budget ∧
          ∀ k, (randSFE2OfHComAndRuntimeSource port).tester k (budget k) D C Z draw ∧
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port
              (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily port)
              (fun _ => 0)).tester k (budget k) (compSim S D) C Z draw ∧
            Game.advantage (Computational.sampled (exec π D C Z) draw k)
              (Computational.sampled (exec F (compSim S D) C Z) draw k) ≤
              randSFE2OfHComAndErr w w coinSwapOut coinSwapFamily k) ∧
        ¬ (randSFE2OfHComAndRuntimeSource port).tester 0
          ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw) := by
  intro w O port D π S F Z draw
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hD : (randSFE2OfHComAndSource port).Eligible port D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  exact ⟨randSFE2ProtocolOfHComAnd_isPPT coinSwapFamily hw hw hcode,
    randSFE2SimOfHComAnd_isPPT coinSwapFamily hw hw hcode,
    eval_exec_randSFE2OfHComAnd_compSim_eq w w coinSwapOut coinSwapFamily D (by decide) Z κ z,
    eval_exec_randSFE2OfHComAnd_compSim_eq w w coinSwapOut coinSwapFamily D (by decide) Z κ z,
    advantage_randSFE2OfHComAnd_compSim_le w w coinSwapOut coinSwapFamily D C Z κ z,
    randSFE2OfHComAnd_emulatesOn_of_syncBarrier coinSwapFamily hw hw hcode,
    randSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier coinSwapFamily hw hw hcode,
    randSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier O (.const 0) (.const 0)
      (.const (encOut := Boolean.encCode) (O 0).code),
    randSFE2_runtime_nonvacuity
      (randSFE2OfHComAnd_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode hD)
      (randSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier coinSwapFamily hw hw hcode hD)
      (fun _ _ _ => trivial) C⟩

-- Negligibility of all three two-party error schedules on `coinSwapFamily` and on an arbitrary
-- non-uniform selector family (no uniformity premise), plus `randSFEExecCutCallTarget` at `n = 3`
-- and `isBounded_randSFEHybrid` at `n = 0`.
private example (sel : ℕ → Bool) (C3 : Finset (Fin 3)) (κ q : ℕ) (draw : Computational.Sampler) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let Csel : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 2) (2 * 1) := fun κ =>
      Circuit.wiring _ fun _ => if sel κ then 0 else 1
    let iport3 := sfeFamilyIdealNetPort 3
    let D3 := dummyAdversary 3 _ _
    let Z3 := randSFEEnv 3 (R := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 3))
      fun _ _ => .inr .query
    Negligible (fun κ => randSFE2OfBitOTErr w w coinSwapOut coinSwapFamily κ (κ + 1)) ∧
      Negligible (fun κ =>
        randSFE2OfBitOTErr (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel κ (κ + 1)) ∧
      Negligible (randSFE2OfHCom2Err (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel) ∧
      Negligible (randSFE2OfHComAndErr (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel) ∧
      (randSFEExecCutCallTarget 3 w w coinSwapOut coinSwapFamily iport3).tester κ q D3 C3 Z3 draw ∧
      (randSFEHybrid 0 w κ ∅).IsBounded 2 := by
  intro w Csel iport3 D3 Z3
  have hcap := polynomiallyBounded_randSFECap (n := 2) coinSwapFamily computable_coinSwapWidth
    computable_coinSwapWidth (computable_coinSwapFamily_code 2)
  have hsel : PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun _ => 0 + 2) (fun _ => 1)
      (xorRandCircuit 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel)) := by
    refine (PolynomiallyBounded.const 63).mono_of_le fun _ => ?_
    rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    exact le_rfl
  exact ⟨negligible_randSFE2OfBitOTErr coinSwapFamily hcap (by fun_prop),
    negligible_randSFE2OfBitOTErr Csel hsel (by fun_prop),
    negligible_randSFE2OfHCom2Err Csel hsel,
    negligible_randSFE2OfHComAndErr Csel hsel,
    ⟨randSFEEnv_isPPT 3 iport3 (.const _),
      execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily
        (computable_wOut_of_code 3 (computable_coinSwapFamily_code 3)).polynomiallyBounded
        (Adversary.isPPT_dummyAdversary 3 iport3) C3 (randSFEEnv_cost 3 iport3 (.const _))⟩,
    isBounded_randSFEHybrid 0 w κ ∅⟩

-- Non-steady `hcomStashAdv 2` is rejected by all three two-party steady sources, yet accepted by
-- all three real-side `ExecCap` and closed untruncated real/ideal strict-PPT output laws.
private example (C : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let Ab := hcomStashAdv 2 randSFE2OfBitOTRealNetPort (.inl (1, .query))
    let A2 := hcomStashAdv 2 randSFE2OfHCom2RealNetPort (.inl (1, .query))
    let Aa := hcomStashAdv 2 randSFE2OfHComAndRealNetPort (.inl (1, .query))
    let Z := randSFEEnv 2 (R := List Bool) hcomMsgCtrlQ
    let πb := randSFE2ProtocolOfBitOT w w coinSwapOut coinSwapFamily
    let π2 := randSFE2ProtocolOfHCom2 w w coinSwapOut coinSwapFamily
    let πa := randSFE2ProtocolOfHComAnd w w coinSwapOut coinSwapFamily
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    ¬ (randSFE2OfBitOTSource msgPort).Eligible msgPort Ab ∧
      ¬ (randSFE2OfHCom2Source msgPort).Eligible msgPort A2 ∧
      ¬ (randSFE2OfHComAndSource msgPort).Eligible msgPort Aa ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort msgPort πb Ab C Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort msgPort π2 A2 C Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort msgPort πa Aa C Z ∧
      IsPPT encBool (fun κ z => exec πb Ab C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π2 A2 C Z κ z) ∧
      IsPPT encBool (fun κ z => exec πa Aa C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim (randSFE2SimOfBitOT w w coinSwapOut coinSwapFamily) Ab) C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim (randSFE2SimOfHCom2 w w coinSwapOut coinSwapFamily) A2) C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim (randSFE2SimOfHComAnd w w coinSwapOut coinSwapFamily) Aa) C Z κ z) := by
  intro w Ab A2 Aa Z πb π2 πa F
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hinj {R' : Type} : Function.Injective
      (fun k : ℕ => (.inl (some (.output (encUnary k))) : Option (SFEOutput (List Bool)) ⊕ R')) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hZ := randSFEEnv_isPPT 2 msgPort computable_hcomMsgCtrlQ
  have hcost := randSFEEnv_cost 2 msgPort computable_hcomMsgCtrlQ
  exact ⟨fun h => not_steady_hcomStashAdv _ _ hinj h.2,
    fun h => not_steady_hcomStashAdv _ _ hinj h.2,
    fun h => not_steady_hcomStashAdv _ _ hinj h.2,
    execCap_randSFE2ProtocolOfBitOT_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hcost,
    execCap_randSFE2ProtocolOfHCom2_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hcost,
    execCap_randSFE2ProtocolOfHComAnd_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hcost,
    isPPT_real_exec_randSFE2OfBitOT_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hZ hcost,
    isPPT_real_exec_randSFE2OfHCom2_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hZ hcost,
    isPPT_real_exec_randSFE2OfHComAnd_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hZ hcost,
    isPPT_ideal_exec_randSFE2OfBitOT_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hZ hcost,
    isPPT_ideal_exec_randSFE2OfHCom2_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hZ hcost,
    isPPT_ideal_exec_randSFE2OfHComAnd_of_cost coinSwapFamily hw hw hcode
      (hcomStashAdv_isPPT 2 _ _) (hcomStashAdv_cost 2 _ _) C hZ hcost⟩

-- Echo-doubling separation (`#10521`) across every corruption set (including `{1}`): all three
-- uncapped two-party sources admit `(doublingAdv 2, feedbackEnv 2)`, whereas `randSFEExecCutTarget`
-- and all three `ExecCut` sources reject it, blocking any `Witness` from an uncapped source.
private example (C : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let party := sfeFamilyPartyPort 2
    let Ab := doublingAdv 2 Rand2BotQ Rand2BotR
    let A2 := doublingAdv 2 Rand2Hc2Q Rand2Hc2R
    let Aa := doublingAdv 2 Rand2HcaQ Rand2HcaR
    let Sb := compSim (randSFE2SimOfBitOT w w coinSwapOut coinSwapFamily) Ab
    let S2 := compSim (randSFE2SimOfHCom2 w w coinSwapOut coinSwapFamily) A2
    let Sa := compSim (randSFE2SimOfHComAnd w w coinSwapOut coinSwapFamily) Aa
    let Z := feedbackEnv 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let tgt := randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily msgPort
    let F := (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
    (randSFE2OfBitOTSource msgPort).Tests party msgPort Ab C Z ∧
      (randSFE2OfHCom2Source msgPort).Tests party msgPort A2 C Z ∧
      (randSFE2OfHComAndSource msgPort).Tests party msgPort Aa C Z ∧
      ¬ tgt.Tests party msgPort Sb C Z ∧
      ¬ tgt.Tests party msgPort S2 C Z ∧
      ¬ tgt.Tests party msgPort Sa C Z ∧
      ¬ (randSFE2OfBitOTExecCutSource msgPort).Tests party msgPort Ab C Z ∧
      ¬ (randSFE2OfHCom2ExecCutSource msgPort).Tests party msgPort A2 C Z ∧
      ¬ (randSFE2OfHComAndExecCutSource msgPort).Tests party msgPort Aa C Z ∧
      ¬ Computational.Witness party msgPort (randSFE2OfBitOTSource msgPort) tgt
        (randSFE2ProtocolOfBitOT w w coinSwapOut coinSwapFamily) F Ab Sb ∧
      ¬ Computational.Witness party msgPort (randSFE2OfHCom2Source msgPort) tgt
        (randSFE2ProtocolOfHCom2 w w coinSwapOut coinSwapFamily) F A2 S2 ∧
      ¬ Computational.Witness party msgPort (randSFE2OfHComAndSource msgPort) tgt
        (randSFE2ProtocolOfHComAnd w w coinSwapOut coinSwapFamily) F Aa Sa := by
  intro w party Ab A2 Aa Sb S2 Sa Z tgt F
  have hw := computable_coinSwapWidth
  have hcode := computable_coinSwapFamily_code 2
  have hout := (computable_wOut_of_code 2 hcode).polynomiallyBounded
  have hZ : Z.IsPPT party msgPort := feedbackEnv_isPPT party
  have hnoB : ¬ tgt.Tests party msgPort Sb C Z := fun h =>
    not_adversaryCap_feedbackEnv party C (compSim_doublingAdv_handle _ C) h.2.1
  have hno2 : ¬ tgt.Tests party msgPort S2 C Z := fun h =>
    not_adversaryCap_feedbackEnv party C (compSim_doublingAdv_handle _ C) h.2.1
  have hnoA : ¬ tgt.Tests party msgPort Sa C Z := fun h =>
    not_adversaryCap_feedbackEnv party C (compSim_doublingAdv_handle _ C) h.2.1
  have hSb := (doublingAdv_steady randSFE2OfBitOTRealNetPort).isPPT_compSim
    (randSFE2SimOfBitOT_isPPT coinSwapFamily hw hw hcode)
  have hS2 := (doublingAdv_steady randSFE2OfHCom2RealNetPort).isPPT_compSim
    (randSFE2SimOfHCom2_isPPT coinSwapFamily hw hw hcode)
  have hSa := (doublingAdv_steady randSFE2OfHComAndRealNetPort).isPPT_compSim
    (randSFE2SimOfHComAnd_isPPT coinSwapFamily hw hw hcode)
  have hqb (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary C Ab Z κ z) (κ + 1) := by
    have hiter := OracleComp.IsCostBounded.iterate (fun u => ProbOracleComp.IsQueryBounded.query
      (spec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (List Bool) (List Bool)) (.inr u)) (κ + 1) [true]
    rw [Nat.mul_one] at hiter
    have h := Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight
      (partySpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)))
      (M := Ab κ C) (qM := 0) fun _ _ => .pure _ 0) (hiter.bind fun _ => .pure true 0)
    rwa [Nat.max_eq_right (Nat.zero_le 1), Nat.one_mul] at h
  have hbitTest : (randSFE2OfBitOTSource msgPort).Tests party msgPort Ab C Z :=
    ⟨hZ, .inr ⟨Polynomial.X + 1, fun κ z => by simpa using hqb κ z⟩⟩
  exact ⟨hbitTest, ⟨hZ, trivial⟩, ⟨hZ, trivial⟩, hnoB, hno2, hnoA,
    fun h => hnoB ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily hout hSb C h.2⟩,
    fun h => hno2 ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily hout hS2 C h.2⟩,
    fun h => hnoA ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost coinSwapFamily hout hSa C h.2⟩,
    fun h => hnoB (h.carry C Z hbitTest),
    fun h => hno2 (h.carry C Z ⟨hZ, trivial⟩),
    fun h => hnoA (h.carry C Z ⟨hZ, trivial⟩)⟩

-- Hidden-randomness contrast on `coinFlipFamily`: reusing `firstShareProtocol`,
-- `eval_real_zeroShareEnv`, and `eval_ideal_zeroShareEnv_le`, reading only corrupted party `0`'s
-- share gives advantage at least `1 / 2` against every simulator, while all three two-party
-- endpoints satisfy their negligible error bounds (and `0` for `OfHComAnd` on `∅` and `{0, 1}`).
private example (κ : ℕ) (z : List Bool)
    (S : Adversary 2 (RandSFERealQ 2) (RandSFERealR 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
    (C : Finset (Fin 2)) (Zb : Environment 2 _ _ Rand2BotQ Rand2BotR)
    (Z2 : Environment 2 _ _ Rand2Hc2Q Rand2Hc2R) (Za : Environment 2 _ _ Rand2HcaQ Rand2HcaR) :
    let w0 : ℕ → ℕ := fun _ => 0
    let w1 : ℕ → ℕ := fun _ => 1
    2⁻¹ ≤ advantage firstShareProtocol (flipProt 2) (dummyAdversary 2 _ _) S {0} zeroShareEnv κ z ∧
      advantage (randSFE2ProtocolOfBitOT w0 w1 w1 coinFlipFamily) (flipProt 2)
        (dummyAdversary 2 _ _)
        (compSim (randSFE2SimOfBitOT w0 w1 w1 coinFlipFamily) (dummyAdversary 2 _ _))
        {0} Zb κ z ≤
        authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 (fun _ => 0 + 1) w1
          (xorRandCircuit 2 w0 w1 w1 coinFlipFamily)) κ ∧
      advantage (randSFE2ProtocolOfHCom2 w0 w1 w1 coinFlipFamily) (flipProt 2)
        (dummyAdversary 2 _ _)
        (compSim (randSFE2SimOfHCom2 w0 w1 w1 coinFlipFamily) (dummyAdversary 2 _ _))
        C Z2 κ z ≤ randSFE2OfHCom2Err w0 w1 w1 coinFlipFamily κ ∧
      advantage (randSFE2ProtocolOfHComAnd w0 w1 w1 coinFlipFamily) (flipProt 2)
        (dummyAdversary 2 _ _)
        (compSim (randSFE2SimOfHComAnd w0 w1 w1 coinFlipFamily) (dummyAdversary 2 _ _))
        ∅ Za κ z = 0 ∧
      advantage (randSFE2ProtocolOfHComAnd w0 w1 w1 coinFlipFamily) (flipProt 2)
        (dummyAdversary 2 _ _)
        (compSim (randSFE2SimOfHComAnd w0 w1 w1 coinFlipFamily) (dummyAdversary 2 _ _))
        Finset.univ Za κ z = 0 := by
  intro w0 w1
  refine ⟨?_,
    advantage_randSFE2OfBitOT_compSim_le_of_exact w0 w1 w1 coinFlipFamily _ (by decide) Zb κ z,
    advantage_randSFE2OfHCom2_compSim_le w0 w1 w1 coinFlipFamily _ C Z2 κ z, ?_, ?_⟩
  · have hreal := ENNReal.toReal_mono (by simp) (eval_ideal_zeroShareEnv_le S κ z)
    rw [advantage, eval_real_zeroShareEnv, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
    norm_num at hreal ⊢
    linarith
  · rw [advantage, eval_exec_randSFE2OfHComAnd_compSim_eq w0 w1 w1 coinFlipFamily _
      (by decide) Za κ z, Game.advantage_self]
  · rw [advantage, eval_exec_randSFE2OfHComAnd_compSim_eq w0 w1 w1 coinFlipFamily _
      (by decide) Za κ z, Game.advantage_self]

end RandSFEFamily

end CslibFrontierTests.Crypto.UCPPT

/-! ### 8. Randomized polynomial-time SFE (`RandSFE.PolyTime`, `#1212`, `#5285`, `#10521`) -/

namespace CslibFrontierTests.Crypto.UCPPT

section RandSFEPolyTime

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! #### Concrete randomized polynomial-time functions -/

/-- Two-party additive secret sharing of bitwise AND at growing width `w = κ + 1`: on
`x₀ ‖ x₁ ‖ r`, party `0` receives `r` and party `1` receives `r ⊕ (x₀ ∧ x₁)`. -/
private def randShareAnd (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let x₀ := p.2.take w
  let x₁ := (p.2.drop w).take w
  let r := (p.2.drop (2 * w)).take w
  r ++ List.zipWith Bool.xor r (List.zipWith Bool.and x₀ x₁)

private theorem computable_randShareAnd :
    ComputableInPolyTime randShareAnd (encProd encUnary encBits) encBits := by
  unfold randShareAnd
  realize_ppt

/-- `n`-party randomized parity and `κ`-threshold function: every party receives the parity of all
input-and-tape bits together with whether strictly more than `κ` of them are `true`. -/
private def maskedParity (n : ℕ) (p : ℕ × List Bool) : List Bool :=
  (List.replicate n [p.2.count true % 2 == 1, decide (p.1 < p.2.count true)]).flatten

private theorem computable_maskedParity (n : ℕ) :
    ComputableInPolyTime (maskedParity n) (encProd encUnary encBits) encBits := by
  unfold maskedParity
  realize_ppt

/-- Two-party coin flip as a word-level function: both parties receive the first tape bit. -/
private def coinFlipFn (p : ℕ × List Bool) : List Bool :=
  [p.2.getD 0 false, p.2.getD 0 false]

private theorem coinFlipFamily_eval (κ : ℕ) (x : Fin (2 * 0 + 1) → Bool) (j : Fin (2 * 1)) :
    (coinFlipFamily κ).eval Boolean.interpretation x j =
      (coinFlipFn (κ, List.ofFn x)).getD j.val false := by
  fin_cases j <;> rfl

/-- Exact per-party outputs of `randShareAnd` on `(κ + 1)`-bit inputs and tape. -/
private theorem polyTimeSFEEval_randShareAnd (κ : ℕ) {x₀ x₁ r : List Bool}
    (h₀ : x₀.length = κ + 1) (h₁ : x₁.length = κ + 1) (hr : r.length = κ + 1) (i : Fin 2) :
    polyTimeSFEEval 2 (κ + 1) (fun u => randShareAnd (κ, u ++ r)) ![x₀, x₁] i =
      ![r, List.zipWith Bool.xor r (List.zipWith Bool.and x₀ x₁)] i := by
  let m := List.zipWith Bool.xor r (List.zipWith Bool.and x₀ x₁)
  have hm : m.length = κ + 1 := by simp [m, h₀, h₁, hr]
  have hraw : randShareAnd (κ, (List.ofFn ![x₀, x₁]).flatten ++ r) = r ++ m := by
    have hflat : (List.ofFn ![x₀, x₁]).flatten ++ r = x₀ ++ (x₁ ++ r) := by simp
    have hd1 : (x₀ ++ (x₁ ++ r)).drop (κ + 1) = x₁ ++ r := List.drop_left' h₀
    have hd2 : (x₀ ++ (x₁ ++ r)).drop (2 * (κ + 1)) = r := by
      rw [two_mul, ← List.drop_drop, hd1, List.drop_left' h₁]
    simp only [randShareAnd, hflat, List.take_left' h₀, hd1, List.take_left' h₁, hd2,
      List.take_of_length_le hr.le, m]
  rw [polyTimeSFEEval, hraw]
  refine List.ext_getElem (by fin_cases i <;> simp [hr, hm, m]) fun j hj _ => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD]
  have hj' : j < κ + 1 := by simpa only [List.length_ofFn] using hj
  fin_cases i
  · change (r ++ m)[0 * (κ + 1) + j]?.getD false = r[j]
    rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    rfl
  · change (r ++ m)[1 * (κ + 1) + j]?.getD false = m[j]
    rw [Nat.one_mul, List.getElem?_append_right (by omega), hr, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    rfl

/-! #### Ideal functionality: single-share secrecy, non-determinism, and `C = ∅` execution -/

/-- Run `fsfeRandPolyTime` on `randShareAnd` through a rejected wrong-length input, party `0`'s
input, a rejected early delivery, party `1`'s input, a rejected duplicate input, delivery to `i`,
and party `i`'s poll. -/
private def randShareAndRun (κ : ℕ) (x₀ x₁ : List Bool) (i : Fin 2) :
    ProbComp (Option (SFEOutput (List Bool))) :=
  let w : ℕ → ℕ := fun κ => κ + 1
  let F := fsfeRandPolyTime 2 w w w randShareAnd
  do
    let s₀ ← F.init κ ∅
    let s₁ ← F.onInput 0 (.input []) s₀
    let s₂ ← F.onInput 0 (.input x₀) s₁.2
    let s₃ ← F.onBackdoor (.deliver i) s₂.2
    let s₄ ← F.onInput 1 (.input x₁) s₃.2
    let s₅ ← F.onInput 1 (.input (List.replicate (κ + 1) false)) s₄.2
    let s₆ ← F.onBackdoor (.deliver i) s₅.2
    Prod.fst <$> F.onInput i .query s₆.2

/-- Each party's output marginal in `randShareAndRun` is exactly uniform over `{0, 1}^(κ + 1)`,
independent of both inputs `(x₀, x₁)`. -/
private theorem eval_randShareAndRun (κ : ℕ) {x₀ x₁ : List Bool}
    (h₀ : x₀.length = κ + 1) (h₁ : x₁.length = κ + 1) (i : Fin 2) :
    (randShareAndRun κ x₀ x₁ i).eval =
      (BitString.uniformList (κ + 1)).map fun y => some (.output y) := by
  let w : ℕ → ℕ := fun κ => κ + 1
  let ev (κ' : ℕ) (t : List Bool) := polyTimeSFEEval 2 (w κ') fun u => randShareAnd (κ', u ++ t)
  let b₁ : SFEFamilyState 2 := ⟨κ, { inputs := Function.update (fun _ => none) 0 (some x₀) }⟩
  let b₂ : SFEFamilyState 2 := ⟨κ, { inputs := Function.update b₁.sfe.inputs 1 (some x₁) }⟩
  have hbad : RandSFEFamilyState.inputWith w ev 0 (.input [])
      ⟨{ secParam := κ }, List.replicate (κ + 1) false⟩ =
      pure (none, ⟨{ secParam := κ }, List.replicate (κ + 1) false⟩) := by
    simp [w, SFEFamilyState.submit, SFEState.allSubmitted]
  have h01 : RandSFEFamilyState.inputWith w ev 0 (.input x₀)
      ⟨{ secParam := κ }, List.replicate (κ + 1) false⟩ =
      pure (none, ⟨b₁, List.replicate (κ + 1) false⟩) := by
    simp [w, b₁, SFEFamilyState.submit, SFEState.input, SFEState.allSubmitted, h₀,
      Fin.forall_fin_two]
  have hearly : (RandSFEFamilyState.backdoor (.deliver i)
      ⟨b₁, List.replicate (κ + 1) false⟩).2 = ⟨b₁, List.replicate (κ + 1) false⟩ := by
    simp [RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor,
      SFEState.allSubmitted, b₁, Fin.forall_fin_two]
  have h12 : RandSFEFamilyState.inputWith w ev 1 (.input x₁)
      ⟨b₁, List.replicate (κ + 1) false⟩ =
      (fun r => (none, (⟨b₂, r⟩ : RandSFEFamilyState 2))) <$> BitString.uniformBits (κ + 1) := by
    simp [w, b₁, b₂, SFEFamilyState.submit, SFEState.input, SFEState.allSubmitted, h₁,
      Fin.forall_fin_two]
  have hdup (r : List Bool) : RandSFEFamilyState.inputWith w ev 1
      (.input (List.replicate (κ + 1) false)) ⟨b₂, r⟩ = pure (none, ⟨b₂, r⟩) := by
    simp [w, b₁, b₂, SFEFamilyState.submit, SFEState.input, SFEState.allSubmitted,
      Fin.forall_fin_two]
  have hpoll (r : List Bool) (hr : r.length = κ + 1) :
      (RandSFEFamilyState.backdoor (.deliver i) ⟨b₂, r⟩).2.base.sfe.partyOutput (ev κ r) i =
        some (.output (![r, List.zipWith Bool.xor r (List.zipWith Bool.and x₀ x₁)] i)) := by
    rw [← polyTimeSFEEval_randShareAnd κ h₀ h₁ hr i]
    simp only [RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor,
      SFEState.allSubmitted, Fin.forall_fin_two, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne, Function.update_self, Option.isSome_some, and_self, decide_true,
      Bool.not_false, Bool.and_self, ↓reduceIte, SFEState.partyOutput, SFEState.eval?,
      ↓reduceDIte, Option.map_some, Option.some.injEq, SFEOutput.output.injEq, b₁, b₂, ev, w]
    exact congrArg (polyTimeSFEEval 2 (κ + 1) _ · i) (funext fun j => by fin_cases j <;> rfl)
  have hlaw : (randShareAndRun κ x₀ x₁ i).eval = (BitString.uniformList (κ + 1)).map fun r =>
      some (.output (![r, List.zipWith Bool.xor r (List.zipWith Bool.and x₀ x₁)] i)) := by
    dsimp only [randShareAndRun, fsfeRandPolyTime]
    dsimp only [w, ev] at hbad h01 h12 hdup
    simp only [pure_bind, hbad, h01, hearly, h12, bind_map_left, hdup,
      RandSFEFamilyState.inputWith_query, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_uniformBits]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    exact congrArg PMF.pure (hpoll r (BitString.length_of_mem_support_uniformList hr))
  rw [hlaw]
  fin_cases i
  · rfl
  · have hmsg : (List.zipWith Bool.and x₀ x₁).length = κ + 1 := by simp [h₀, h₁]
    have hxor := BitString.uniformList_map_zipWith_xor (List.zipWith Bool.and x₀ x₁)
    rw [hmsg] at hxor
    exact (PMF.map_comp _ _ (fun y => some (SFEOutput.output y))).symm.trans
      (congrArg (PMF.map _) hxor)

-- Hidden-randomness / single-share secrecy, strict non-determinism, exact joint reconstruction of
-- `x₀ ∧ x₁`, and backdoor tape-independence (the random tape is never leaked).
private example (κ : ℕ) {x₀ x₁ x₀' x₁' : List Bool}
    (h₀ : x₀.length = κ + 1) (h₁ : x₁.length = κ + 1)
    (h₀' : x₀'.length = κ + 1) (h₁' : x₁'.length = κ + 1) (i : Fin 2) :
    let z0 := List.replicate (κ + 1) false
    let z1 := List.replicate (κ + 1) true
    (randShareAndRun κ x₀ x₁ i).eval = (randShareAndRun κ x₀' x₁' i).eval ∧
      some (.output z0) ∈ (randShareAndRun κ x₀ x₁ i).eval.support ∧
      some (.output z1) ∈ (randShareAndRun κ x₀ x₁ i).eval.support ∧
      (∀ o, (randShareAndRun κ x₀ x₁ i).eval ≠ PMF.pure o) ∧
      (∀ r : List Bool, r.length = κ + 1 →
        List.zipWith Bool.xor
          (polyTimeSFEEval 2 (κ + 1) (fun u => randShareAnd (κ, u ++ r)) ![x₀, x₁] 0)
          (polyTimeSFEEval 2 (κ + 1) (fun u => randShareAnd (κ, u ++ r)) ![x₀, x₁] 1) =
          List.zipWith Bool.and x₀ x₁) ∧
      (∀ (q : SFEBackdoor 2) (b : SFEFamilyState 2) (t₁ t₂ : List Bool),
        (RandSFEFamilyState.backdoor q ⟨b, t₁⟩).1 =
          (RandSFEFamilyState.backdoor q ⟨b, t₂⟩).1) := by
  intro z0 z1
  have hev := eval_randShareAndRun κ h₀ h₁ i
  have hmem (c : Bool) : some (.output (List.replicate (κ + 1) c)) ∈
      (randShareAndRun κ x₀ x₁ i).eval.support := by
    rw [hev, PMF.mem_support_map_iff]
    exact ⟨List.replicate (κ + 1) c,
      BitString.mem_support_uniformList_iff.mpr List.length_replicate, rfl⟩
  refine ⟨hev.trans (eval_randShareAndRun κ h₀' h₁' i).symm, hmem false, hmem true,
    fun o ho => ?_, fun r hr => ?_, fun _ _ _ _ => rfl⟩
  · have e0 := (PMF.mem_support_pure_iff _ _).mp (ho ▸ hmem false)
    have e1 := (PMF.mem_support_pure_iff _ _).mp (ho ▸ hmem true)
    have hne := SFEOutput.output.inj (Option.some.inj (e0.trans e1.symm))
    have hhd := congrArg (fun l : List Bool => l.getD 0 false) hne
    simp at hhd
  · rw [polyTimeSFEEval_randShareAnd κ h₀ h₁ hr 0, polyTimeSFEEval_randShareAnd κ h₀ h₁ hr 1]
    refine List.ext_getElem (by simp [h₀, h₁, hr]) fun j hj _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.length_zipWith, h₀, h₁, hr,
      Nat.min_self] at hj ⊢
    simp [List.getElem_zipWith]

-- Full `C = ∅` execution of `fsfeRandPolyTime` on `randShareAnd` at `κ = 0` (and its compiled
-- uniform circuit family): both parties submit `[true]`, early poll returns `none`, both receive
-- their shares, and XORing the two delivered shares recovers `true` with probability `1`, while
-- party `0`'s share equals `[false]` with probability `1 / 2`.
private example (z : List Bool) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let IQ := RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2)
    let IR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)
    let env : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) IQ IR := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ IQ IR) (.inl (0, .input [true]))
      let early ← ProbOracleComp.query (spec := execSpec 2 _ _ IQ IR) (.inl (0, .query))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ IQ IR) (.inl (1, .input [true]))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ IQ IR) (.inr (.inr (.deliver 0)))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ IQ IR) (.inr (.inr (.deliver 1)))
      let o₀ ← ProbOracleComp.query (spec := execSpec 2 _ _ IQ IR) (.inl (0, .query))
      let o₁ ← ProbOracleComp.query (spec := execSpec 2 _ _ IQ IR) (.inl (1, .query))
      pure (early.isNone && match o₀, o₁ with
        | some (.output [a]), some (.output [b]) => a ^^ b
        | _, _ => false)
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd).toProtocol
    (exec ideal (dummyAdversary 2 _ _) ∅ env 0 z).eval = PMF.pure true ∧
      (randShareAndRun 0 [true] [true] 0).eval (some (.output [false])) = 2⁻¹ ∧
      ∃ C, ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
        (exec (fsfeRandCircuitFamily 2 w w w C).toProtocol (dummyAdversary 2 _ _) ∅ env 0 z).eval =
          PMF.pure true := by
  intro w IQ IR env ideal
  have hex : (exec ideal (dummyAdversary 2 _ _) ∅ env 0 z).eval = PMF.pure true := by
    let M := corruptRouter ∅ (ideal 0 ∅)
    let ins₁ : Fin 2 → Option (List Bool) := Function.update (fun _ => none) 0 (some [true])
    let s₀ : M.State := (⟨{ secParam := 0 }, [false]⟩ : RandSFEFamilyState 2)
    let s₁ : M.State := (⟨⟨0, { inputs := ins₁ }⟩, [false]⟩ : RandSFEFamilyState 2)
    let s₂ (r : List Bool) : M.State :=
      (⟨⟨0, { inputs := Function.update ins₁ 1 (some [true]) }⟩, r⟩ : RandSFEFamilyState 2)
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
      show M.init.eval = PMF.pure s₀ from rfl, PMF.pure_bind]
    dsimp only [env]
    rw [Machine.runFrom_bind, Machine.runFrom_query,
      show (M.handle (.inl (0, .input [true]))).run s₀ = pure (none, s₁) from rfl, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query,
      show (M.handle (.inl (0, .query))).run s₁ = pure (none, s₁) from rfl, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      show (M.handle (.inl (1, .input [true]))).run s₁ =
        ProbOracleComp.sample ((fun r => (none, s₂ r)) <$> BitString.uniformBits 1) from rfl]
    simp only [Machine.closeEval_sample, ProbComp.eval_map, BitString.eval_uniformBits,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (BitString.length_of_mem_support_uniformList hr)
    cases b <;> exact PMF.pure_map (Prod.fst : Bool × RandSFEFamilyState 2 → Bool) (true, _)
  have hhalf : (randShareAndRun 0 [true] [true] 0).eval (some (.output [false])) = 2⁻¹ := by
    rw [eval_randShareAndRun 0 rfl rfl 0, PMF.map_apply]
    simp [BitString.uniformList_apply]
  obtain ⟨C, hcode, -, hCeq⟩ := exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 2
    computable_coinSwapWidth computable_coinSwapWidth computable_coinSwapWidth
    computable_randShareAnd
  exact ⟨hex, hhalf, C, hcode, (hCeq _ ∅ env 0 z).trans hex⟩

/-! #### Positive realization over ideal bit OT and ideal deterministic SFE -/

-- Two-party `randShareAnd` (growing width `κ + 1`) over local ideal bit OT into `Profile.execCut`:
-- single compiled circuit family fixed before `ctl`, `A`, `Cset`, `Z`, and `draw`; covers `∅`,
-- `{0}`, non-downward-closed `{1}`, and `Finset.univ` (all `Cset : Finset (Fin 2)`), concrete
-- call-indexed bound at `q = 4` with growing sampler `1 ^ κ`, downward-closed call-free bound at
-- `{0}`, exact `0` advantage at `Finset.univ`, `Witness.isPPT_ideal_exec` via
-- `fsfeRandPolyTime_isPPT`, and the non-steady adversary `hcomStashAdv`.
private example {Q R : Type} (ctl : WordPort Q R) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let F := fsfeRandPolyTime 2 w w w randShareAnd
    let port := randSFEOfBitOTRealNetPort 2
    let dum := dummyAdversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 2))
    let Zot : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 2)) := randOTEnv
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let stash := hcomStashAdv 2 port (.inl (1, .query))
    let Zmsg := randSFEEnv 2 (R := List Bool) hcomMsgCtrlQ
    F.IsPPT (sfeFamilyPartyPort 2) (sfeBackPort 2) ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      let π := randSFEProtocolOfBitOT 2 w w w C
      let D := randSFESimOfBitOT 2 w w w C
      let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
        port F.toProtocol
      π.IsPPT (sfeFamilyPartyPort 2) (randSFEOfBitOTNetPort 2) ∧
      Negligible (fun κ => randSFEOfBitOTErr 2 w w w C κ (κ ^ 2 + 4)) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (randSFEOfBitOTSource 2 ctl) (maliciousGMWCircuitFamilyTarget 2 Q R) π F.toProtocol ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (randSFEOfBitOTExecCutSource 2 ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl F.toProtocol)
        π F.toProtocol ∧
      Computational.ConcreteEmulates (randSFEOfBitOTCallSource 2 ctl)
        (maliciousGMWCircuitFamilyCallTarget 2 ctl) π F.toProtocol
        (fun _ q => q) (randSFEOfBitOTErr 2 w w w C) ∧
      (∀ Cset : Finset (Fin 2),
        tgt.Tests (sfeFamilyPartyPort 2) port D Cset Zot ∧
        tgt.Tests (sfeFamilyPartyPort 2) port (compSim D dum) Cset Zot ∧
        Computational.Close (exec π dum Cset Zot) (exec F.toProtocol D Cset Zot) ∧
        (∀ κ, Game.advantage (Computational.sampled (exec π dum Cset Zot) draw κ)
          (Computational.sampled (exec F.toProtocol (compSim D dum) Cset Zot) draw κ) ≤
          randSFEOfBitOTErr 2 w w w C κ 4) ∧
        IsPPT encBool (fun κ z => exec F.toProtocol D Cset Zot κ z) ∧
        IsPPT encBool (fun κ z => exec π dum Cset Zot κ z) ∧
        ¬ (randSFEOfBitOTExecCutSource 2 msgPort).Eligible msgPort stash ∧
        IsPPT encBool (fun κ z => exec π stash Cset Zmsg κ z) ∧
        IsPPT encBool (fun κ z => exec F.toProtocol (compSim D stash) Cset Zmsg κ z)) ∧
      (∀ (Z : Environment 2 _ _
          (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 2))
          (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 2))) κ z,
        advantage π F.toProtocol dum (compSim D dum) {0} Z κ z ≤
          authGMWOfBitOTBaseErr 2 (gmwCircuitFamilyCap 2 (fun κ => w κ + w κ) w
            (xorRandCircuit 2 w w w C)) κ ∧
        advantage π F.toProtocol dum D Finset.univ Z κ z = 0) := by
  intro w F port dum Zot draw stash Zmsg
  have hw : ComputableInPolyTime w encUnary encUnary := computable_coinSwapWidth
  have hF : F.IsPPT (sfeFamilyPartyPort 2) (sfeBackPort 2) :=
    fsfeRandPolyTime_isPPT 2 (ComputableInPolyTime.unary_to_binary.comp hw) hw hw
      computable_randShareAnd
  obtain ⟨C, -, hC, hπ, herr, hd, hall⟩ :=
    exists_randSFEOfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 2 hw hw hw
      computable_randShareAnd
  obtain ⟨hemU, hemE, hwitCtl, -⟩ := hall ctl
  obtain ⟨-, -, hwitP, hclosedP⟩ := hall (randSFEOfBitOTRealNetPort 2)
  obtain ⟨-, -, -, hclosedM⟩ := hall msgPort
  have hD : (randSFEOfBitOTExecCutSource 2 (randSFEOfBitOTRealNetPort 2)).Eligible
      (randSFEOfBitOTRealNetPort 2) dum := randSFEOfBitOTSource_eligible_dummy
  have hZ : Zot.IsPPT (sfeFamilyPartyPort 2) (randSFEOfBitOTRealNetPort 2) :=
    randSFEEnv_isPPT 2 _ (.const _)
  have hZc : HasPolyRequestCost (sfeFamilyPartyPort 2) (randSFEOfBitOTRealNetPort 2) Zot :=
    randSFEEnv_cost 2 _ (.const _)
  have hZm := randSFEEnv_isPPT 2 msgPort computable_hcomMsgCtrlQ
  have hZmc := randSFEEnv_cost 2 msgPort computable_hcomMsgCtrlQ
  have hinj : Function.Injective
      (fun k : ℕ => (.inl (some (.output (encUnary k))) : RandOTR)) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  refine ⟨hF, C, ?_⟩
  dsimp only [F, port] at hF ⊢
  refine ⟨hπ, herr _ (by fun_prop), hemU, hemE, fun A hA => ⟨_, (hwitCtl A hA).2⟩,
    fun Cset => ?_, fun Z κ z => ⟨?_, ?_⟩⟩
  · obtain ⟨wD, cwD⟩ := hwitP dum hD
    obtain ⟨hreal, -⟩ := hclosedP dum hD.1 hD.2.requestCostBounded Cset Zot hZ hZc
    obtain ⟨hrealS, hidealS⟩ := hclosedM stash (hcomStashAdv_isPPT 2 port _)
      (hcomStashAdv_cost 2 port _) Cset Zmsg hZm hZmc
    have htest (κ : ℕ) :
        (randSFEOfBitOTCallSource 2 (randSFEOfBitOTRealNetPort 2)).tester κ 4 dum Cset Zot draw :=
      Or.inr fun z _ => isQueryBounded_absorb_randSFEEnv (NQ := RandSFEOfBitOTNetQ 2)
        (NR := RandSFEOfBitOTNetR 2) Cset (fun _ _ => .inr (.inl ())) κ z
    refine ⟨hd.carry Cset Zot ⟨hZ, hZc⟩, wD.carry Cset Zot ⟨hZ, hZc⟩,
      hd.close Cset Zot ⟨hZ, hZc⟩, fun κ => ?_,
      hd.isPPT_ideal_exec rfl (fun h => h.2)
        (WordPort.computable_partyIndex sfeFamilyInputPort) hF.toProtocol ⟨hZ, hZc⟩,
      hreal, fun h => not_steady_hcomStashAdv port _ hinj h.2, hrealS, hidealS⟩
    exact cwD.bound κ 4 Cset Zot draw (htest κ)
  · rw [advantage, ← eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ)]
    exact advantage_randSFEOfBitOT_compSim_le_of_exact 2 w w w C dum (by decide) Z κ z
  · dsimp only [dum]
    rw [advantage, randSFESimOfBitOT, ← eval_exec_fullCorruptionSim_univ]
    exact Game.advantage_self _

-- Three-party `maskedParity 3` (asymmetric widths `κ + 1`, `1`, `2`) over ideal bit OT, covering
-- `∅`, non-downward-closed `{2}`, and `Finset.univ`, plus strict tape sensitivity and a
-- concrete polling environment.
private example :
    let wIn : ℕ → ℕ := fun κ => κ + 1
    let wRand : ℕ → ℕ := fun _ => 1
    let wOut : ℕ → ℕ := fun _ => 2
    let F := fsfeRandPolyTime 3 wIn wRand wOut (maskedParity 3)
    let port := randSFEOfBitOTRealNetPort 3
    let Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ := fun _ _ => do
      let o ← ProbOracleComp.query
        (spec := execSpec 3 _ _
          (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 3))
          (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 3)))
        (.inl ((0 : Fin 3), .query))
      pure o.isSome
    polyTimeSFEEval 3 2 (fun u => maskedParity 3 (0, u ++ [false])) ![[false], [false], [false]] ≠
      polyTimeSFEEval 3 2 (fun u => maskedParity 3 (0, u ++ [true])) ![[false], [false], [false]] ∧
    F.IsPPT (sfeFamilyPartyPort 3) (sfeBackPort 3) ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * wIn κ + wRand κ) (3 * wOut κ),
      let π := randSFEProtocolOfBitOT 3 wIn wRand wOut C
      let D := randSFESimOfBitOT 3 wIn wRand wOut C
      let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3)
        port F.toProtocol
      Computational.EmulatesOn (sfeFamilyPartyPort 3) port
        (randSFEOfBitOTExecCutSource 3 port) tgt π F.toProtocol ∧
      ∀ Cset ∈ ({∅, {2}, Finset.univ} : Finset (Finset (Fin 3))),
        tgt.Tests (sfeFamilyPartyPort 3) port D Cset Z ∧
        Computational.Close (exec π (dummyAdversary 3 _ _) Cset Z)
          (exec F.toProtocol D Cset Z) ∧
        IsPPT encBool (fun κ z => exec π (dummyAdversary 3 _ _) Cset Z κ z) ∧
        IsPPT encBool (fun κ z =>
          exec F.toProtocol (compSim D (dummyAdversary 3 _ _)) Cset Z κ z) := by
  intro wIn wRand wOut F port Z
  have hw := computable_coinSwapWidth
  obtain ⟨C, -, -, -, -, hd, hall⟩ :=
    exists_randSFEOfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3 hw (.const 1) (.const 2)
      (computable_maskedParity 3)
  obtain ⟨-, hemE, -, hclosed⟩ := hall port
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) port := by
    let iE := WordInterface.exec (sfeFamilyPartyPort 3) port
    have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
      (.const ((sfeFamilyPartyPort 3).query (0, .query)))
      (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by
        fun_prop)
    have hdec : ComputableInPolyTime (fun w : List Bool =>
        ((sfeFamilyPartyPort 3).replyDecoder.decode w).isSome) encBits encBool := by
      have := (sfeFamilyPartyPort 3).replyDecoder.computableInPolyTime
      realize_ppt
    exact (hq.map hdec).congr fun _ _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) rfl
  have hZc : HasPolyRequestCost (sfeFamilyPartyPort 3) port Z :=
    ⟨fun _ => ((sfeFamilyPartyPort 3).query (0, .query)).length + 1 + 0, .const _,
      fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  refine ⟨by decide,
    fsfeRandPolyTime_isPPT 3 (ComputableInPolyTime.unary_to_binary.comp hw) (.const 1) (.const 2)
      (computable_maskedParity 3),
    C, hemE, fun Cset _ => ⟨hd.carry Cset Z ⟨hZ, hZc⟩, hd.close Cset Z ⟨hZ, hZc⟩,
      hclosed _ (Adversary.isPPT_dummyAdversary 3 port)
        (steadyAdversaryAdmissible_dummy 3 port).requestCostBounded Cset Z hZ hZc⟩⟩

-- Edge case `n = 0`: uniform compilation and exact `0` advantage over ideal bit OT (every
-- `Cset : Finset (Fin 0)` is `∅ = Finset.univ`), plus `wRand κ = 0` recovery of `fsfePolyTime`
-- for arbitrary `n` (even when `wRand` is nonzero at `κ' ≠ κ`).
private example {Q R : Type} :
    let w : ℕ → ℕ := fun κ => κ + 1
    let F0 := (fsfeRandPolyTime 0 w w (fun _ => 2) (maskedParity 0)).toProtocol
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (0 * w κ + w κ) (0 * 2),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      ∀ (A : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBitOTNetQ 0) (RandSFEOfBitOTNetR 0) Q R)
        (Cset : Finset (Fin 0))
        (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ q : ℕ)
        (z : List Bool),
        advantage (randSFEProtocolOfBitOT 0 w w (fun _ => 2) C) F0 A
          (compSim (randSFESimOfBitOT 0 w w (fun _ => 2) C) A) Cset Z κ z = 0 ∧
        advantage (randSFEProtocolOfBitOT 0 w w (fun _ => 2) C) F0 A
          (compSim (randSFESimOfBitOT 0 w w (fun _ => 2) C) A) Cset Z κ z ≤
          randSFEOfBitOTErr 0 w w (fun _ => 2) C κ q) ∧
    (∀ (n : ℕ) (G : ℕ × List Bool → List Bool)
      (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
        (SFEBackdoor n) (SFEBackdoorReply n) Q R) (Cset : Finset (Fin n))
      (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (z : List Bool),
      (exec (fsfeRandPolyTime n w _root_.id w G).toProtocol A Cset Z 0 z).eval =
        (exec (fsfePolyTime n w w G).toProtocol A Cset Z 0 z).eval) := by
  intro w F0
  obtain ⟨C, hcode, -, hexec⟩ := exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 0
    computable_coinSwapWidth computable_coinSwapWidth (.const 2) (computable_maskedParity 0)
  refine ⟨⟨C, hcode, fun A Cset Z κ q z => ?_⟩,
    fun n G A Cset Z z =>
      eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero G rfl A Cset Z z⟩
  have hCset : Cset = Finset.univ := Subsingleton.elim _ _
  have h0 : advantage (randSFEProtocolOfBitOT 0 w w (fun _ => 2) C) F0 A
      (compSim (randSFESimOfBitOT 0 w w (fun _ => 2) C) A) Cset Z κ z = 0 := by
    rw [advantage_compSim, hCset, advantage, ← hexec, randSFESimOfBitOT,
      eval_exec_fullCorruptionSim_univ]
    exact Game.advantage_self _
  exact ⟨h0, h0.trans_le zero_le⟩

-- Over ideal deterministic SFE (`exists_randSFE_emulatesOn_fsfeRandPolyTime`): exact `0` error,
-- `RuntimeBudget`-indexed `ConcreteWitness` directly into `ConcreteProfile.ofRuntime` of
-- `Profile.execCut` on a `(κ, z)`-scaling environment and growing sampler `1 ^ κ`, direct dummy
-- witness, and steadiness-free closed output laws for `hcomStashAdv`.
private example (Cset : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd).toProtocol
    let port := randSFERealNetPort 2
    let dum := dummyAdversary 2 (RandSFERealQ 2) (RandSFERealR 2)
    let Z := randSFEEnv 2 (R := RandSFERealR 2) randSFECtrlQ
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let stash := hcomStashAdv 2 port (.inl (1, .query))
    let Zmsg := randSFEEnv 2 (R := List Bool) hcomMsgCtrlQ
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      let π := randSFEProtocol 2 w w w C
      let D := randSFESim 2 w w w C
      let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) port ideal
      π.IsPPT (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort 2)) ∧
      (∀ κ z, (exec π dum Cset Z κ z).eval = (exec ideal (compSim D dum) Cset Z κ z).eval) ∧
      tgt.Tests (sfeFamilyPartyPort 2) port D Cset Z ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) port (randSFEExecCutSource 2 port) tgt
        π ideal ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port tgt
            (fun _ => 0)).tester κ (budget κ) (compSim D dum) Cset Z draw ∧
          Game.advantage (Computational.sampled (exec π dum Cset Z) draw κ)
            (Computational.sampled (exec ideal (compSim D dum) Cset Z) draw κ) ≤ 0) ∧
      IsPPT encBool (fun κ z => exec ideal (compSim D stash) Cset Zmsg κ z) := by
  intro w ideal port dum Z draw stash Zmsg
  have hw := computable_coinSwapWidth
  obtain ⟨C, -, -, hπ, heq, hd, hall⟩ :=
    exists_randSFE_emulatesOn_fsfeRandPolyTime 2 hw hw hw computable_randShareAnd
  obtain ⟨-, hemE, hcw, -⟩ := hall port
  obtain ⟨-, -, -, hclosedM⟩ := hall msgPort
  have hZ := randSFEEnv_isPPT 2 port computable_randSFECtrlQ
  have hZc := randSFEEnv_cost 2 port computable_randSFECtrlQ
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have cw := hcw dum randSFESource_eligible_dummy
  refine ⟨C, hπ, heq dum Cset Z, hd.carry Cset Z ⟨hZ, hZc⟩, hemE,
    ⟨budget, hpoly, fun κ => ⟨cw.carry κ (budget κ) Cset Z draw ⟨hZc, Nat.zero_le _, hrun κ⟩,
      cw.bound κ (budget κ) Cset Z draw ⟨hZc, Nat.zero_le _, hrun κ⟩⟩⟩,
    (hclosedM stash (hcomStashAdv_isPPT 2 port _) (hcomStashAdv_cost 2 port _) Cset Zmsg
      (randSFEEnv_isPPT 2 msgPort computable_hcomMsgCtrlQ)
      (randSFEEnv_cost 2 msgPort computable_hcomMsgCtrlQ)).2⟩

/-! #### Shared `inputWith` API, designated witness, fixed-`κ` agreement, and unreachable states -/

-- Direct coverage of `RandSFEFamilyState.inputWith`, `inputWith_input`, `inputWith_query`,
-- `isPPTOn_inputWith`, `isPPT_of_inputWith`, `randSFEOfBitOT_execCut_witness_of_syncBarrier`, and
-- `witness_fsfeRandCircuitFamily_fsfeRandPolyTime` (including a non-uniform selector family).
private example (sel : ℕ → Bool) (s : RandSFEFamilyState 2) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let rev : ℕ → List Bool → (Fin 2 → List Bool) → Fin 2 → List Bool :=
      fun _ tape _ _ => tape.reverse
    let Csel : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 2) (2 * 1) := fun κ =>
      Circuit.wiring _ fun _ => if sel κ then 0 else 1
    let Fsel : ℕ × List Bool → List Bool := fun p =>
      let b := p.2.getD (if sel p.1 then 0 else 1) false
      [b, b]
    let iport := sfeFamilyIdealNetPort 2
    let oport := randSFEOfBitOTRealNetPort 2
    RandSFEFamilyState.inputWith w rev 0 (.input []) s = pure (none, s) ∧
      RandSFEFamilyState.inputWith w rev 0 .query s =
        pure (s.base.sfe.partyOutput (rev s.base.secParam s.tape) 0, s) ∧
      IsPPTOn (encProd (sfeFamilyPartyPort 2).query (encRandSFEFamilyState 2))
        (encProd (sfeFamilyPartyPort 2).reply (encRandSFEFamilyState 2))
        (fun ((i, x), st) => RandSFEFamilyState.inputWith w rev i x st) ∧
      IdealFunctionality.IsPPT
        { State := RandSFEFamilyState 2
          init := fun κ _ =>
            pure { base := { secParam := κ }, tape := List.replicate (w κ) false }
          onInput := fun i x st => RandSFEFamilyState.inputWith w rev i x st
          onBackdoor := fun q st => pure (RandSFEFamilyState.backdoor q st) }
        (sfeFamilyPartyPort 2) (sfeBackPort 2) ∧
      Computational.Witness (sfeFamilyPartyPort 2) oport
        (randSFEOfBitOTExecCutSource 2 oport)
        (randSFEExecCutTarget 2 w w coinSwapOut coinSwapFamily oport)
        (randSFEProtocolOfBitOT 2 w w coinSwapOut coinSwapFamily)
        (fsfeRandCircuitFamily 2 w w coinSwapOut coinSwapFamily).toProtocol
        (dummyAdversary 2 _ _)
        (compSim (randSFESimOfBitOT 2 w w coinSwapOut coinSwapFamily) (dummyAdversary 2 _ _)) ∧
      Computational.Witness (sfeFamilyPartyPort 2) iport
        (randSFEExecCutTarget 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel iport)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) iport
          (fsfeRandPolyTime 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Fsel).toProtocol)
        (fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel).toProtocol
        (fsfeRandPolyTime 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Fsel).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) := by
  intro w rev Csel Fsel iport oport
  have hw := computable_coinSwapWidth
  have hwNat := ComputableInPolyTime.unary_to_binary.comp hw
  have hrev : ∀ i : Fin 2, ComputableInPolyTime (fun ((κ, tape), x) => rev κ tape x i)
      (encProd (encProd encUnary encBits) (encFinFn 2 encBits)) encBits := fun _ => by
    have ht := (ComputableInPolyTime.fst (encProd encUnary encBits) (encFinFn 2 encBits)).snd'
    exact (ComputableInPolyTime.bitsReverse.comp ht).of_enc_eq fun ⟨⟨_, _⟩, _⟩ => rfl
  have hsel : ∀ κ x j, (Csel κ).eval Boolean.interpretation x j =
      (Fsel (κ, List.ofFn x)).getD j.val false := fun κ x j => by
    fin_cases j <;> cases h : sel κ <;> simp [Csel, Fsel, h, Circuit.eval_wiring]
  refine ⟨?_, RandSFEFamilyState.inputWith_query w rev 0 s,
    RandSFEFamilyState.isPPTOn_inputWith 2 hwNat hrev,
    RandSFEFamilyState.isPPT_of_inputWith 2 hwNat hw hrev,
    randSFEOfBitOT_execCut_witness_of_syncBarrier coinSwapFamily hw hw
      (computable_coinSwapFamily_code 2) randSFEOfBitOTSource_eligible_dummy,
    witness_fsfeRandCircuitFamily_fsfeRandPolyTime hsel
      ⟨Adversary.isPPT_dummyAdversary 2 iport, trivial⟩⟩
  rw [RandSFEFamilyState.inputWith_input]
  simp [w, SFEFamilyState.submit]

-- `randCircuitEval_eq_polyTimeSFEEval` (including misaligned blocks of matching total length),
-- fixed-`κ` `eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime` when `Cdiff 1` differs from `F`,
-- and unreachable-state disagreement on both a wrong-length tape and a wrong-length input.
private example (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 1) (SFEBackdoorReply 1) Unit Unit)
    (Cset : Finset (Fin 1))
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Unit Unit) (z : List Bool) :
    let notC : Circuit Boolean.signature (1 * 0 + 1) (1 * 1) := Circuit.oneGate .not _root_.id
    let Cdiff : (κ : ℕ) → Circuit Boolean.signature (1 * 0 + 1) (1 * 1) :=
      fun κ => if κ = 0 then notC else Circuit.id Boolean.signature 1
    let Fnot : ℕ × List Bool → List Bool := fun p => p.2.map not
    let sBadTape : RandSFEFamilyState 1 :=
      ⟨⟨0, ⟨fun _ => some [], fun _ => true, false⟩⟩, [true, true]⟩
    let sBadIn : RandSFEFamilyState 1 :=
      ⟨⟨0, ⟨fun _ => some [true], fun _ => true, false⟩⟩, [true]⟩
    (∀ b, randCircuitEval 1 0 1 1 notC [b] ![[]] 0 =
        polyTimeSFEEval 1 1 (fun u => (u ++ [b]).map not) ![[]] 0) ∧
      randCircuitEval 1 0 1 1 notC [] ![[true]] 0 =
        polyTimeSFEEval 1 1 (fun u => (u ++ []).map not) ![[true]] 0 ∧
      (Cdiff 1).eval Boolean.interpretation (fun _ => false) 0 ≠ true ∧
      (exec (fsfeRandCircuitFamily 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) Cdiff).toProtocol
          A Cset Z 0 z).eval =
        (exec (fsfeRandPolyTime 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) Fnot).toProtocol
          A Cset Z 0 z).eval ∧
      (fsfeRandCircuitFamily 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => notC)).onInput
          0 .query sBadTape ≠
        (fsfeRandPolyTime 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) Fnot).onInput
          0 .query sBadTape ∧
      (fsfeRandCircuitFamily 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => notC)).onInput
          0 .query sBadIn ≠
        (fsfeRandPolyTime 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) Fnot).onInput
          0 .query sBadIn := by
  intro notC Cdiff Fnot sBadTape sBadIn
  have hnot : ∀ x j, notC.eval Boolean.interpretation x j =
      ((List.ofFn x).map not).getD j.val false := by decide
  have hct : randCircuitEval 1 0 1 1 notC [true, true] (fun _ => []) 0 = [true] := by decide
  have hci : randCircuitEval 1 0 1 1 notC [true] (fun _ => [true]) 0 = [true] := by decide
  refine ⟨fun _ => randCircuitEval_eq_polyTimeSFEEval hnot rfl 0,
    randCircuitEval_eq_polyTimeSFEEval hnot rfl 0, by decide,
    eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime 0 hnot A Cset Z z, ?_, ?_⟩
  · simp [fsfeRandCircuitFamily, fsfeRandPolyTime, RandSFEFamilyState.input,
      SFEState.partyOutput, SFEState.eval?, sBadTape, Fnot, hct, polyTimeSFEEval]
  · simp [fsfeRandCircuitFamily, fsfeRandPolyTime, RandSFEFamilyState.input,
      SFEState.partyOutput, SFEState.eval?, sBadIn, Fnot, hci, polyTimeSFEEval]

/-! #### Negative witness (a): `#10521` echo-doubling `Profile.execCut` separation -/

private theorem absorbAdversary_doublingAdv_feedbackEnv {n : ℕ} {In Out Q R : Type}
    (Cset : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    absorbAdversary Cset (doublingAdv n Q R) (feedbackEnv n In Out) κ z = pure true := by
  have hiter : ∀ (k : ℕ) (u : List Bool)
      (s : (liftAdversary (Out := Out) (doublingAdv n Q R κ Cset)).State),
      (liftAdversary (Out := Out) (doublingAdv n Q R κ Cset)).runFrom
        (OracleComp.iterate k (fun v => ProbOracleComp.query
          (spec := execSpec n In Out (List Bool) (List Bool)) (.inr v)) u) s =
        pure (Nat.iterate (fun v => v ++ v) k u, s) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro u s
      rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Machine.runFrom_query]
      refine (pure_bind _ _).trans ((ih (u ++ u) PUnit.unit).trans ?_)
      have hs : s = (PUnit.unit : (liftAdversary (Out := Out)
          (doublingAdv n Q R κ Cset)).State) := Subsingleton.elim (α := PUnit) s PUnit.unit
      subst hs
      rw [Function.iterate_succ_apply]
  simp only [absorbAdversary, Machine.link, feedbackEnv, Machine.runFrom_bind,
    Machine.runFrom_pure, hiter, pure_bind, map_pure]
  rfl

-- Over ideal bit OT (for every corruption set, including non-downward-closed `{1}`): `doublingAdv`
-- and `feedbackEnv` make `0` absorbed network queries, so uncapped `randSFEOfBitOTSource`,
-- `randSFEOfBitOTCallSource` (at `q = 0`), and `maliciousGMWCircuitFamilyTarget` all admit them,
-- yet `randSFEOfBitOTExecCutSource`, real-side `ExecCap`, and `Profile.execCut` of
-- `fsfeRandPolyTime` all reject them, blocking any `Witness` from `randSFEOfBitOTSource` into
-- `Profile.execCut` with `compSim (randSFESimOfBitOT …) doublingAdv`.
private example (Cset : Finset (Fin 2)) (draw : Computational.Sampler) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd).toProtocol
    let A := doublingAdv 2 RandOTQ RandOTR
    let Z := feedbackEnv 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) msgPort ideal
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      let π := randSFEProtocolOfBitOT 2 w w w C
      let S := compSim (randSFESimOfBitOT 2 w w w C) A
      (randSFEOfBitOTSource 2 msgPort).Eligible msgPort A ∧
      (randSFEOfBitOTSource 2 msgPort).Tests (sfeFamilyPartyPort 2) msgPort A Cset Z ∧
      (∀ κ, (randSFEOfBitOTCallSource 2 msgPort).tester κ 0 A Cset Z draw) ∧
      (maliciousGMWCircuitFamilyTarget 2 (List Bool) (List Bool)).Tests
        (sfeFamilyPartyPort 2) msgPort S Cset Z ∧
      ¬ (randSFEOfBitOTExecCutSource 2 msgPort).Tests (sfeFamilyPartyPort 2) msgPort A Cset Z ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 2) (randSFEOfBitOTNetPort 2) msgPort
        π A Cset Z ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) msgPort S Cset Z ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 2) msgPort
        (randSFEOfBitOTSource 2 msgPort) tgt π ideal A S := by
  intro w ideal A Z tgt
  have hw := computable_coinSwapWidth
  obtain ⟨C, -, -, -, -, -, hall⟩ :=
    exists_randSFEOfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 2 hw hw hw
      computable_randShareAnd
  let S := compSim (randSFESimOfBitOT 2 w w w C) A
  have hA : (randSFEOfBitOTSource 2 msgPort).Eligible msgPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) msgPort := feedbackEnv_isPPT (sfeFamilyPartyPort 2)
  have hq0 (κ : ℕ) (z : List Bool) :
      OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) 0 :=
    absorbAdversary_doublingAdv_feedbackEnv Cset κ z ▸ OracleComp.IsCostBounded.pure true 0
  have hnoS : ¬ tgt.Tests (sfeFamilyPartyPort 2) msgPort S Cset Z := fun h =>
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 2) Cset (fun _ _ _ => by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl) h.2.1
  have hnoA : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) (randSFEOfBitOTRealNetPort 2)
      msgPort A Cset Z :=
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 2) Cset fun _ _ _ => rfl
  obtain ⟨-, -, hwitM, -⟩ := hall msgPort
  have hwit := (hwitM A hA).1
  have hpoly : (absorbAdversary Cset A Z).PolyBounded 0 := fun κ z => by
    simpa only [Polynomial.eval_zero] using hq0 κ z
  exact ⟨C, hA, ⟨hZ, .inr ⟨0, hpoly⟩⟩, fun κ => .inr fun z _ => hq0 κ z, ⟨hZ, trivial⟩,
    fun h => hnoS (hwit.carry Cset Z h), fun h => hnoA h.1, hnoS,
    fun h => hnoS (h.carry Cset Z ⟨hZ, .inr ⟨0, hpoly⟩⟩)⟩

-- Concrete `RuntimeBudget` echo-doubling separation over ideal deterministic SFE into
-- `Profile.execCut` of `fsfeRandPolyTime`: uncapped `ofRuntime (randSFESource …)` admits
-- `(doublingAdv, feedbackEnv)`, whereas `ofRuntime (Profile.execCut …)` rejects it, blocking any
-- `ConcreteWitness` for every cost transformer `Φ` and error `ε`.
private example (Cset : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd).toProtocol
    let A := doublingAdv 2 (RandSFERealQ 2) (RandSFERealR 2)
    let Z := feedbackEnv 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let draw : Computational.Sampler := fun _ => pure []
    let rSrc := Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) msgPort
      (randSFESource 2 msgPort) (fun _ => 0)
    let rTgt := Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) msgPort
      (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) msgPort ideal)
      (fun _ => 0)
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      let S := compSim (randSFESim 2 w w w C) A
      (∃ b, rSrc.tester 0 b A Cset Z draw) ∧
      (∀ κ b d, ¬ rTgt.tester κ b S Cset Z d) ∧
      ∀ Φ ε, ¬ Computational.ConcreteWitness rSrc rTgt (randSFEProtocol 2 w w w C) ideal
        A S Φ ε := by
  intro w ideal A Z draw rSrc rTgt
  have hw := computable_coinSwapWidth
  obtain ⟨C, -, -, -, -, -, -⟩ :=
    exists_randSFE_emulatesOn_fsfeRandPolyTime 2 hw hw hw computable_randShareAnd
  let S := compSim (randSFESim 2 w w w C) A
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) msgPort := feedbackEnv_isPPT (sfeFamilyPartyPort 2)
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const []).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hnoS : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) (sfeFamilyIdealNetPort 2)
      msgPort S Cset Z :=
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 2) Cset fun _ _ _ => by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl
  exact ⟨C, ⟨budget 0, trivial, Nat.zero_le _, hrun 0⟩, fun _ _ _ h => hnoS h.1.1,
    fun _ _ cw => hnoS (cw.carry 0 (budget 0) Cset Z draw ⟨trivial, Nat.zero_le _, hrun 0⟩).1.1⟩

/-! #### Negative witness (b): single-corrupted-share insecurity, corruption sharpness, and
`wRand = 0` sharpness -/

-- `zeroShareEnv` is strict PPT and has constant request cost, so replacing `xorRandCircuit` by
-- `firstShareFamily` (using only party `0`'s share) gives EVERY simulator advantage `≥ 1 / 2`
-- against `fsfeRandPolyTime` of `coinFlipFn` at `C = {0}`, refuting both `EmulatesOn` into
-- `Profile.execCut` and any `ConcreteWitness` with error `< 1 / 2`. By contrast, at
-- `C = Finset.univ` the advantage is `0` via `localSim` (corruption-set sharpness).
private example :
    let w0 : ℕ → ℕ := fun _ => 0
    let w1 : ℕ → ℕ := fun _ => 1
    let ideal := (fsfeRandPolyTime 2 w0 w1 w1 coinFlipFn).toProtocol
    let port := randSFERealNetPort 2
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) port ideal
    let dum := dummyAdversary 2 (RandSFERealQ 2) (RandSFERealR 2)
    (∀ (S : Adversary 2 (RandSFERealQ 2) (RandSFERealR 2)
        (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))) κ z,
      (2⁻¹ : ℝ≥0) ≤ advantage firstShareProtocol ideal dum S {0} zeroShareEnv κ z) ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port (randSFEExecCutSource 2 port) tgt
      firstShareProtocol ideal ∧
    (∃ b, ∀ S Φ ε, ε 0 b < 2⁻¹ →
      ¬ Computational.ConcreteWitness
        (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port
          (randSFEExecCutSource 2 port) (fun _ => 0))
        (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) port tgt (fun _ => 0))
        firstShareProtocol ideal dum S Φ ε) ∧
    (∀ Z κ z, advantage firstShareProtocol ideal dum (localSim firstShareProtocol)
      Finset.univ Z κ z = 0) := by
  intro w0 w1 ideal port tgt dum
  have hge (S κ z) :
      (2⁻¹ : ℝ≥0) ≤ advantage firstShareProtocol ideal dum S {0} zeroShareEnv κ z := by
    have hle := ENNReal.toReal_mono (by simp) (eval_ideal_zeroShareEnv_le S κ z)
    rw [advantage, ← eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (coinFlipFamily_eval κ),
      eval_real_zeroShareEnv, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
    norm_num at hle ⊢
    linarith
  let v₀ := (sfeFamilyPartyPort 2).query (1, .input [])
  let v₁ := port.query (.inr (.inr (.inl (0, .input [false]))))
  let v₂ := port.query (.inr (.inr (.inr (.deliver 1))))
  let v₃ := (sfeFamilyPartyPort 2).query (1, .query)
  have hZ : zeroShareEnv.IsPPT (sfeFamilyPartyPort 2) port := by
    let iE := WordInterface.exec (sfeFamilyPartyPort 2) port
    have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
      fun_prop
    have q (c : iE.Channel) (v : List Bool) :=
      IsOraclePPTOn.query_take (Operation := iE.Channel) c (.const v) hlim
    have hdec : ComputableInPolyTime (fun w : List Bool =>
        isZeroOutput ((sfeFamilyPartyPort 2).replyDecoder.decode w)) encBits encBool := by
      have hd := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
      refine (ComputableInPolyTime.decide_eq' hd
        (.const (some (SFEOutput.output [false])))).of_enc_eq fun w => ?_
      rcases (sfeFamilyPartyPort 2).replyDecoder.decode w with
        _ | (⟨_ | ⟨_ | _, _ | _⟩⟩ | _) <;> simp [isZeroOutput]
    refine ((q (.inl ()) v₀).seq ((q (.inr ()) v₁).seq
      ((q (.inr ()) v₂).seq ((q (.inl ()) v₃).map hdec)))).congr fun _ _ o t =>
      congrArg (fun p => ProbOracleComp.runWith o p t) ?_
    simp only [zeroShareEnv, zeroShareSetup, pollZero, bind_assoc, pure_bind,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, WordInterface.lowerQuery, map_eq_bind_pure_comp, iE,
      WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.map_inr,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  have hZc : HasPolyRequestCost (sfeFamilyPartyPort 2) port zeroShareEnv := by
    refine ⟨fun _ => v₀.length + 1 + (v₁.length + 1 + (v₂.length + 1 + (v₃.length + 1 + 0))),
      .const _, fun _ _ => ?_⟩
    simp only [zeroShareEnv, zeroShareSetup, bind_assoc, pure_bind]
    exact (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
      fun _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const []).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hsamp (S κ) : (2⁻¹ : ℝ≥0) ≤
      Game.advantage (Computational.sampled (exec firstShareProtocol dum {0} zeroShareEnv) draw κ)
        (Computational.sampled (exec ideal S {0} zeroShareEnv) draw κ) := by
    simpa only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind, advantage] using
      hge S κ []
  refine ⟨hge, fun hem => ?_, ⟨budget 0, fun S _ _ hlt =>
      Computational.ConcreteWitness.not_of_lt 0 (budget 0) {0} zeroShareEnv draw
        ⟨hZc, Nat.zero_le _, hrun 0⟩ (hlt.trans_le (hsamp S 0))⟩, fun Z κ z => ?_⟩
  · obtain ⟨S, w⟩ := hem dum randSFESource_eligible_dummy
    exact not_negligible_const (c := 2⁻¹) (by norm_num)
      (negligible_of_le (w.close {0} zeroShareEnv ⟨hZ, hZc⟩ draw hdraw) (hsamp S))
  · rw [advantage, eval_exec_localSim_univ]
    exact Game.advantage_self _

-- Sharpness of `wRand κ = 0` in `eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero`:
-- with `wRand = id`, `fsfeRandPolyTime` agrees with `fsfePolyTime` at `κ = 0` (tested above) yet
-- differs at `κ = 1` on `coinFlipFn` (probability `≤ 1 / 2` vs `1` on `zeroShareEnv`).
private example :
    let w0 : ℕ → ℕ := fun _ => 0
    let w1 : ℕ → ℕ := fun _ => 1
    (exec (fsfeRandPolyTime 2 w0 _root_.id w1 coinFlipFn).toProtocol
        (randSFEHonestSim 2 w0 w1) {0} zeroShareEnv 1 []).eval ≠
      (exec (fsfePolyTime 2 w0 w1 coinFlipFn).toProtocol
        (randSFEHonestSim 2 w0 w1) {0} zeroShareEnv 1 []).eval := by
  intro w0 w1 heq
  let ideal := (fsfeRandPolyTime 2 w0 w1 w1 coinFlipFn).toProtocol
  have hdet : (exec (fsfePolyTime 2 w0 w1 coinFlipFn).toProtocol
      (randSFEHonestSim 2 w0 w1) {0} zeroShareEnv 1 []).eval = PMF.pure true := rfl
  have hsame : (fsfeRandPolyTime 2 w0 _root_.id w1 coinFlipFn).toProtocol 1 {0} =
      ideal 1 {0} := rfl
  have hle : (exec (fsfeRandPolyTime 2 w0 _root_.id w1 coinFlipFn).toProtocol
      (randSFEHonestSim 2 w0 w1) {0} zeroShareEnv 1 []).eval true ≤ 2⁻¹ := by
    rw [show exec (fsfeRandPolyTime 2 w0 _root_.id w1 coinFlipFn).toProtocol
        (randSFEHonestSim 2 w0 w1) {0} zeroShareEnv 1 [] =
        exec ideal (randSFEHonestSim 2 w0 w1) {0} zeroShareEnv 1 [] from
        congrArg (fun m => ((liftAdversary _).comp (corruptRouter {0} m)).run _) hsame,
      ← eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime 1 (coinFlipFamily_eval 1)]
    exact eval_ideal_zeroShareEnv_le _ 1 []
  rw [heq, hdet, PMF.pure_apply, ite_eq_left rfl] at hle
  norm_num at hle

/-! #### Threshold Dolev–Strong randomized polynomial-time SFE (`RandSFE.PolyTimeDolevStrong`) -/

/-- Three-party additive secret sharing of bitwise AND at growing width `w = κ + 1`: on
`x₀ ‖ x₁ ‖ x₂ ‖ r₀ ‖ r₁`, parties `0`, `1`, `2` receive `r₀`, `r₁`, and
`r₀ ⊕ r₁ ⊕ (x₀ ∧ x₁ ∧ x₂)`. -/
private def randShareAnd3 (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let x₀ := p.2.take w
  let x₁ := (p.2.drop w).take w
  let x₂ := (p.2.drop (2 * w)).take w
  let r₀ := (p.2.drop (3 * w)).take w
  let r₁ := (p.2.drop (4 * w)).take w
  let prod := List.zipWith Bool.and x₀ (List.zipWith Bool.and x₁ x₂)
  r₀ ++ r₁ ++ List.zipWith Bool.xor r₀ (List.zipWith Bool.xor r₁ prod)

private theorem computable_randShareAnd3 :
    ComputableInPolyTime randShareAnd3 (encProd encUnary encBits) encBits := by
  unfold randShareAnd3
  realize_ppt

-- Positive non-vacuous witness: 3-party threshold `t = 1` randomized polytime secret sharing of
-- `x₀ ∧ x₁ ∧ x₂` with growing width `κ + 1` and `2 * (κ + 1)` hidden random bits realizes
-- `fsfeRandPolyTime` over both broadcast-free Dolev–Strong hybrids, admitting non-downward-closed
-- `{1}` and `dummyAdversary` while outputs genuinely depend on the hidden random tape.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let wR : ℕ → ℕ := fun κ => 2 * (κ + 1)
    let Cset : Finset (Fin 3) := {1}
    let ideal := (fsfeRandPolyTime 3 w wR w randShareAnd3).toProtocol
    (Cset.card ≤ 1 ∧ ¬ (∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset)) ∧
    (polyTimeSFEEval 3 1 (fun u => randShareAnd3 (0, u ++ [false, false]))
        ![[true], [true], [true]] 0 ≠
      polyTimeSFEEval 3 1 (fun u => randShareAnd3 (0, u ++ [true, false]))
        ![[true], [true], [true]] 0) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      Computational.Witness (sfeFamilyPartyPort 3) (randSFEOfDolevStrongRealNetPort 3)
        (randSFEOfDolevStrongExecCutThresholdSource 3 1 (randSFEOfDolevStrongRealNetPort 3))
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3)
          (randSFEOfDolevStrongRealNetPort 3) ideal)
        (randSFEProtocolOfDolevStrong 3 1 w wR w C) ideal
        (dummyAdversary 3 _ _) (randSFESimOfDolevStrong 3 1 w wR w C)) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      Computational.Witness (sfeFamilyPartyPort 3) (randSFEOfDolevStrongBitOTRealNetPort 3)
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1
          (randSFEOfDolevStrongBitOTRealNetPort 3))
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3)
          (randSFEOfDolevStrongBitOTRealNetPort 3) ideal)
        (randSFEProtocolOfDolevStrongBitOT 3 1 w wR w C) ideal
        (dummyAdversary 3 _ _) (randSFESimOfDolevStrongBitOT 3 1 w wR w C)) := by
  intro w wR Cset ideal
  have hw : ComputableInPolyTime w encUnary encUnary := computable_coinSwapWidth
  have hwR : ComputableInPolyTime wR encUnary encUnary := by realize_ppt
  obtain ⟨C₁, -, -, -, -, hd₁, -⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  obtain ⟨C₂, -, -, -, -, hd₂, -⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  have hnotdown : ¬ (∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset) := fun h => by
    have h0 := h 0 1 (by decide) (by decide)
    simp [Cset] at h0
  exact ⟨⟨by decide, hnotdown⟩, by decide, ⟨C₁, hd₁⟩, ⟨C₂, hd₂⟩⟩

-- Boundary witness: at `n = 1`, `wRand = 0`, `Cset = ∅`, both broadcast-free Dolev–Strong
-- protocols yield exact simulation of deterministic `fsfePolyTime`, emulate it via the zero-tape
-- specialization theorems (under the retained synchronous-barrier and corruption-threshold
-- boundary), and directly compose `witness_dummy_fsfeRandPolyTime` with
-- `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero`.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ 1) (RandSFEOfDolevStrongNetR 1) AdvQ AdvR)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    let w0 : ℕ → ℕ := fun _ => 0
    let Fid : ℕ × List Bool → List Bool := fun p => p.2
    let ideal := (fsfePolyTime 1 w w Fid).toProtocol
    let net := randSFEOfDolevStrongRealNetPort 1
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * w κ + w0 κ) (1 * w κ),
      (exec (randSFEProtocolOfDolevStrong 1 0 w w0 w C) A ∅ Z κ z).eval =
        (exec ideal (compSim (randSFESimOfDolevStrong 1 0 w w0 w C) A) ∅ Z κ z).eval ∧
      Computational.Witness (sfeFamilyPartyPort 1) net
        (randSFEOfDolevStrongExecCutThresholdSource 1 0 net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 1) (sfeBackPort 1) net ideal)
        (randSFEProtocolOfDolevStrong 1 0 w w0 w C) ideal
        (dummyAdversary 1 _ _) (randSFESimOfDolevStrong 1 0 w w0 w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 1) ctl
        (randSFEOfDolevStrongExecCutThresholdSource 1 0 ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 1) (sfeBackPort 1) ctl ideal)
        (randSFEProtocolOfDolevStrong 1 0 w w0 w C) ideal) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * w κ + w0 κ) (1 * w κ),
      Computational.EmulatesOn (sfeFamilyPartyPort 1) ctl
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 1 0 ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 1) (sfeBackPort 1) ctl ideal)
        (randSFEProtocolOfDolevStrongBitOT 1 0 w w0 w C) ideal) := by
  intro w w0 Fid ideal net
  have hw : ComputableInPolyTime w encUnary encUnary := .const 1
  have hF : ComputableInPolyTime Fid (encProd encUnary encBits) encBits := by
    unfold Fid
    realize_ppt
  obtain ⟨C₁, hcode₁, hC₁, hall₁⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      1 0 (fun _ => rfl) hw hw hF
  obtain ⟨C₂, -, -, hall₂⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      1 0 (fun _ => rfl) hw hw hF
  have hD₁ := randSFESimOfDolevStrong_isPPT (t := 0) C₁ hw (.const 0) hcode₁
  have hdw := (witness_dummy_fsfeRandPolyTime
    (src := randSFEOfDolevStrongExecCutThresholdSource 1 0 net) hC₁ hw.polynomiallyBounded hD₁
    (fun _ _ hZ => hZ.2.2) fun Cset Z _ => Computational.Close.of_eval_eq
      (eval_exec_randSFEOfDolevStrong_eq_of_le_one (le_rfl : 1 ≤ 1) 0 w w0 w C₁ _ Cset Z)).trans
    (witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero (fun _ => rfl) hD₁)
  refine ⟨⟨C₁, ?_, hdw, (hall₁ ctl).2⟩, ⟨C₂, (hall₂ ctl).2⟩⟩
  rw [eval_exec_randSFEOfDolevStrong_eq_of_le_one (le_rfl : 1 ≤ 1),
    eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC₁ κ),
    eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero Fid rfl]

-- Negative witness: threshold violation (`Cbad = {0, 1}` is rejected at `n = 3, t = 1` by both
-- threshold source profiles, yet accepted at `t = 2`) and echo-doubling `Profile.execCut`
-- separation at `Cset = {1}` (uncapped sources and targets accept `doublingAdv`/`feedbackEnv` with
-- `0` absorbed queries, whereas `ExecCutThresholdSource` and `Profile.execCut` reject them,
-- blocking any `Witness` into `Profile.execCut`).
private example (draw : Computational.Sampler) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let wR : ℕ → ℕ := fun κ => 2 * (κ + 1)
    let Cset : Finset (Fin 3) := {1}
    let Cbad : Finset (Fin 3) := {0, 1}
    let ideal := (fsfeRandPolyTime 3 w wR w randShareAnd3).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) msgPort ideal
    let A₁ := doublingAdv 3 (RandDSQ 3) (RandDSR 3)
    let A₂ := doublingAdv 3 (RandDSOTQ 3) (RandDSOTR 3)
    let Z := feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    ¬ (Cbad.card ≤ 1 ∨ Cbad = Finset.univ) ∧ (Cbad.card ≤ 2 ∨ Cbad = Finset.univ) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      let S₁ := compSim (randSFESimOfDolevStrong 3 1 w wR w C) A₁
      (randSFEOfDolevStrongThresholdSource 3 1 msgPort).Tests
        (sfeFamilyPartyPort 3) msgPort A₁ Cset Z ∧
      ¬ (randSFEOfDolevStrongExecCutThresholdSource 3 1 msgPort).Tests
        (sfeFamilyPartyPort 3) msgPort A₁ Cset Z ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 3) msgPort
        (randSFEOfDolevStrongThresholdSource 3 1 msgPort) tgt
        (randSFEProtocolOfDolevStrong 3 1 w wR w C) ideal A₁ S₁) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      let S₂ := compSim (randSFESimOfDolevStrongBitOT 3 1 w wR w C) A₂
      (∀ κ, (randSFEOfDolevStrongBitOTThresholdCallSource 3 1 msgPort).tester
        κ 0 A₂ Cset Z draw) ∧
      ¬ (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 msgPort).Tests
        (sfeFamilyPartyPort 3) msgPort A₂ Cset Z ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 3) msgPort
        (randSFEOfDolevStrongBitOTThresholdSource 3 1 msgPort) tgt
        (randSFEProtocolOfDolevStrongBitOT 3 1 w wR w C) ideal A₂ S₂) := by
  intro w wR Cset Cbad ideal tgt A₁ A₂ Z
  have hw : ComputableInPolyTime w encUnary encUnary := computable_coinSwapWidth
  have hwR : ComputableInPolyTime wR encUnary encUnary := by realize_ppt
  obtain ⟨C₁, -, hC₁, -, -, -, hall₁⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  obtain ⟨C₂, -, -, -, -, -, hall₂⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) msgPort := feedbackEnv_isPPT (sfeFamilyPartyPort 3)
  have hq0 (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary Cset A₂ Z κ z) 0 :=
    absorbAdversary_doublingAdv_feedbackEnv Cset κ z ▸ OracleComp.IsCostBounded.pure true 0
  have hno₁ : ¬ tgt.Tests (sfeFamilyPartyPort 3) msgPort
      (compSim (randSFESimOfDolevStrong 3 1 w wR w C₁) A₁) Cset Z := fun h =>
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 3) Cset (compSim_doublingAdv_handle _ Cset)
      h.2.1
  have hno₂ : ¬ tgt.Tests (sfeFamilyPartyPort 3) msgPort
      (compSim (randSFESimOfDolevStrongBitOT 3 1 w wR w C₂) A₂) Cset Z := fun h =>
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 3) Cset (compSim_doublingAdv_handle _ Cset)
      h.2.1
  have hS₁ := (hall₁ msgPort).2.2.2.1 A₁ ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hS₂ := (hall₂ msgPort).2.2.2.1 A₂ ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  exact ⟨by decide, by decide,
    ⟨C₁, ⟨hZ, .inl (by decide)⟩,
      fun h => hno₁ ⟨h.1, execCap_fsfeRandPolyTime_of_eval hC₁
        (execCap_fsfeRandCircuitFamily_of_cost C₁ hw.polynomiallyBounded
          hS₁.eligible.1 Cset h.2.2)⟩,
      fun hw => hno₁ (hw.carry Cset Z ⟨hZ, .inl (by decide)⟩)⟩,
    ⟨C₂, fun κ => ⟨.inl (by decide), .inr fun z _ => hq0 κ z⟩,
      fun h => hno₂ (hS₂.carry Cset Z h),
      fun hw => hno₂ (hw.carry Cset Z ⟨hZ, .inl (by decide), .inr ⟨0, fun κ z => by
        simpa only [Polynomial.eval_zero] using hq0 κ z⟩⟩)⟩⟩

/-! #### Two-party randomized polynomial-time SFE (`RandSFE.PolyTimeTwoParty`) -/

/-- Two-party deterministic bitwise XOR at growing width `w = κ + 1`, delivered to both parties. -/
private def detXor2 (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let out := List.zipWith Bool.xor (p.2.take w) ((p.2.drop w).take w)
  out ++ out

-- Positive witness: growing-width `randShareAnd` (strict tape sensitivity) realized over all
-- three two-party hybrids into `Computational.Profile.execCut`, including `OfHComAnd` exact error
-- `0` at `∅` and `Finset.univ` and `dummyAdversary` realization on all `Cset : Finset (Fin 2)`.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd).toProtocol
    polyTimeSFEEval 2 1 (fun u => randShareAnd (0, u ++ [false])) ![[true], [true]] ≠
      polyTimeSFEEval 2 1 (fun u => randShareAnd (0, u ++ [true])) ![[true], [true]] ∧
    (∃ C, (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFE2OfBitOTErr w w w C κ (q κ)) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort
        (randSFE2OfBitOTExecCutSource randSFE2OfBitOTRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfBitOTRealNetPort ideal)
        (randSFE2ProtocolOfBitOT w w w C) ideal) ∧
    (∃ C, Negligible (randSFE2OfHCom2Err w w w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHCom2RealNetPort
        (randSFE2OfHCom2ExecCutSource randSFE2OfHCom2RealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHCom2RealNetPort ideal)
        (randSFE2ProtocolOfHCom2 w w w C) ideal) ∧
    (∃ C, Negligible (randSFE2OfHComAndErr w w w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHComAndRealNetPort
        (randSFE2OfHComAndExecCutSource randSFE2OfHComAndRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHComAndRealNetPort ideal)
        (randSFE2ProtocolOfHComAnd w w w C) ideal ∧
      ∀ (Cset : Finset (Fin 2)), ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _)
          (κ : ℕ) (z : List Bool),
          (exec (randSFE2ProtocolOfHComAnd w w w C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
            (exec ideal (compSim (randSFE2SimOfHComAnd w w w C)
              (dummyAdversary 2 _ _)) Cset Z κ z).eval) := by
  intro w ideal
  have hw := computable_coinSwapWidth
  obtain ⟨C₁, -, -, -, herr₁, -, -, -, hall₁⟩ :=
    exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw
      computable_randShareAnd
  obtain ⟨C₂, -, -, -, herr₂, -, -, hall₂⟩ :=
    exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw
      computable_randShareAnd
  obtain ⟨C₃, -, -, -, herr₃, heq₃, -, -, hall₃⟩ :=
    exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw
      computable_randShareAnd
  exact ⟨by decide, ⟨C₁, herr₁, (hall₁ _).2.1⟩, ⟨C₂, herr₂, (hall₂ _).2.1⟩,
    ⟨C₃, herr₃, (hall₃ _).2.1, fun Cset hCset Z κ z => heq₃ _ hCset Z κ z⟩⟩

-- Boundary witness (`wRand = 0`): composing
-- `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero` lifts all three two-party endpoints
-- directly to deterministic `fsfePolyTime 2 w w detXor2` into `Profile.execCut`, directly composes
-- `witness_dummy_fsfeRandPolyTime`, and preserves exact error `0` over `OfHComAnd` at `∅` and
-- `Finset.univ`.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let w0 : ℕ → ℕ := fun _ => 0
    let idealD := (fsfePolyTime 2 w w detXor2).toProtocol
    (∃ C, Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort
        (randSFE2OfBitOTExecCutSource randSFE2OfBitOTRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfBitOTRealNetPort idealD)
        (randSFE2ProtocolOfBitOT w w0 w C) idealD) ∧
    (∃ C, Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHCom2RealNetPort
        (randSFE2OfHCom2ExecCutSource randSFE2OfHCom2RealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHCom2RealNetPort idealD)
        (randSFE2ProtocolOfHCom2 w w0 w C) idealD) ∧
    (∃ C, Computational.Witness (sfeFamilyPartyPort 2) randSFE2OfHComAndRealNetPort
        (randSFE2OfHComAndExecCutSource randSFE2OfHComAndRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHComAndRealNetPort idealD)
        (randSFE2ProtocolOfHComAnd w w0 w C) idealD
        (dummyAdversary 2 _ _) (randSFE2SimOfHComAnd w w0 w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHComAndRealNetPort
        (randSFE2OfHComAndExecCutSource randSFE2OfHComAndRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHComAndRealNetPort idealD)
        (randSFE2ProtocolOfHComAnd w w0 w C) idealD ∧
      ∀ (Cset : Finset (Fin 2)), ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _)
          (κ : ℕ) (z : List Bool),
          (exec (randSFE2ProtocolOfHComAnd w w0 w C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
            (exec idealD (compSim (randSFE2SimOfHComAnd w w0 w C)
              (dummyAdversary 2 _ _)) Cset Z κ z).eval) := by
  intro w w0 idealD
  have hw := computable_coinSwapWidth
  have hF : ComputableInPolyTime detXor2 (encProd encUnary encBits) encBits := by
    unfold detXor2
    realize_ppt
  have hdet {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
      (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (SFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR)
      (hS : S.IsPPT (sfeFamilyIdealNetPort 2) ctl) :=
    witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero (wIn := w) (wRand := w0) (wOut := w)
      (F := detXor2) (fun _ => rfl) hS
  obtain ⟨C₁, -, -, -, -, -, -, -, hall₁⟩ :=
    exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw (.const 0) hw hF
  obtain ⟨C₂, -, -, -, -, -, -, hall₂⟩ :=
    exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw (.const 0) hw hF
  obtain ⟨C₃, hcode₃, hC₃, -, -, heq₃, -, -, hall₃⟩ :=
    exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw (.const 0) hw hF
  have hD₃ := randSFE2SimOfHComAnd_isPPT C₃ hw (.const 0) hcode₃
  have hcap₃ := polynomiallyBounded_randSFECap C₃ hw (.const 0) hcode₃
  have hdw₃ := (witness_dummy_fsfeRandPolyTime
    (src := randSFE2OfHComAndExecCutSource randSFE2OfHComAndRealNetPort)
    hC₃ hw.polynomiallyBounded hD₃ (fun _ _ hZ => hZ.2)
    (fun Cset Z _ draw _ => negligible_of_le (negligible_randSFE2OfHComAndErr C₃ hcap₃) fun κ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_randSFE2OfHComAnd_compSim_le w w0 w C₃ (dummyAdversary 2 _ _) Cset Z κ z)).trans
    (hdet _ _ hD₃)
  exact ⟨⟨C₁, (hall₁ _).2.1.trans fun _ hS => ⟨_, hdet _ _ hS.1⟩⟩,
    ⟨C₂, (hall₂ _).2.1.trans fun _ hS => ⟨_, hdet _ _ hS.1⟩⟩,
    ⟨C₃, hdw₃, (hall₃ _).2.1.trans fun _ hS => ⟨_, hdet _ _ hS.1⟩, fun Cset hCset Z κ z =>
      (heq₃ _ hCset Z κ z).trans
        (eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero detXor2 rfl _ Cset Z z)⟩⟩

-- Negative witness (`#10521` echo-doubling separation): uncapped `randSFE2OfHCom2Source` and
-- `maliciousGMWCircuitFamilyTarget` admit `(doublingAdv, feedbackEnv)`, whereas
-- `randSFE2OfHCom2ExecCutSource`, `ExecCap`, and `Profile.execCut` of `fsfeRandPolyTime` reject
-- them, blocking any `Computational.Witness` into `Profile.execCut` for `compSim D doublingAdv`.
private example (Cset : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd).toProtocol
    let A := doublingAdv 2
      (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHCom2NetR)
    let Z := feedbackEnv 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) msgPort ideal
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      let π := randSFE2ProtocolOfHCom2 w w w C
      let S := compSim (randSFE2SimOfHCom2 w w w C) A
      (randSFE2OfHCom2Source msgPort).Eligible msgPort A ∧
      (randSFE2OfHCom2Source msgPort).Tests (sfeFamilyPartyPort 2) msgPort A Cset Z ∧
      (maliciousGMWCircuitFamilyTarget 2 (List Bool) (List Bool)).Tests
        (sfeFamilyPartyPort 2) msgPort S Cset Z ∧
      ¬ (randSFE2OfHCom2ExecCutSource msgPort).Tests (sfeFamilyPartyPort 2) msgPort A Cset Z ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort msgPort π A Cset Z ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) msgPort S Cset Z ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 2) msgPort
        (randSFE2OfHCom2Source msgPort) tgt π ideal A S := by
  intro w ideal A Z tgt
  have hw := computable_coinSwapWidth
  obtain ⟨C, -, hC, -, -, -, -, hall⟩ :=
    exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw
      computable_randShareAnd
  let S := compSim (randSFE2SimOfHCom2 w w w C) A
  have hA : (randSFE2OfHCom2Source msgPort).Eligible msgPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) msgPort := feedbackEnv_isPPT (sfeFamilyPartyPort 2)
  have hnoS : ¬ tgt.Tests (sfeFamilyPartyPort 2) msgPort S Cset Z := fun h =>
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 2) Cset (compSim_doublingAdv_handle _ Cset)
      h.2.1
  have hnoA : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) randSFE2OfHCom2RealNetPort
      msgPort A Cset Z :=
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 2) Cset fun _ _ _ => rfl
  have hS := ((hall msgPort).2.2.1 A hA).eligible.1
  exact ⟨C, hA, ⟨hZ, trivial⟩, ⟨hZ, trivial⟩,
    fun h => hnoS ⟨hZ, execCap_fsfeRandPolyTime_of_eval hC
      (execCap_fsfeRandCircuitFamily_of_cost C hw.polynomiallyBounded hS Cset h.2)⟩,
    fun h => hnoA h.1, hnoS, fun h => hnoS (h.carry Cset Z ⟨hZ, trivial⟩)⟩

end RandSFEPolyTime

end CslibFrontierTests.Crypto.UCPPT
