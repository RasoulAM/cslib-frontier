/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped Target Hardening (`Profile.execCut`) for `UCGlobalSetup` Local RO

Word-port presentation, uniform strict-PPT certificates, execution caps (`Computational.ExecCap`),
zero-error concrete and asymptotic `Computational.Profile.execCut` emulation, closed untruncated
execution PPT laws, and non-vacuity / impossibility separations for `localROProto outLen` and
`indepROFunc outLen` from `UCGlobalSetup.GlobalROConcrete` (`#10521`, `#8377`).

## Model boundary and design notes

* **Word ports:** `roBitsPort` wraps `Decoder.bits` on `List Bool`, `localROPartyPort :=
  WordPort.party roBitsPort` serves single-party bitstring queries and optional replies, and
  `roUnitNetPort := WordPort.ofDecoder .unit .unit` serves the unit network/backdoor channel.
* **Weakest `outLen` hypotheses:**
  - `localROProto_execCut_pptBudget_witness`, `localROProto_execCut_concreteEmulates_indepROFunc`,
    `localROProto_execCut_runtime_witness`,
    `localROProto_execCut_concreteEmulates_indepROFunc_runtime`,
    `localROProto_execCut_witness_indepROFunc`, and `localROProto_execCut_emulatesOn_indepROFunc`
    hold for **arbitrary** `outLen : ℕ → ℕ` with zero hypotheses on `outLen`, `A`, `C`, or `Z`
    beyond `Profile.execCut` itself (using the identity simulator `A`).
  - `protocolCap_localROProto_of_length`, `protocolCap_indepROFunc_of_length`, and
    `protocolCap_localUncachedROProto_of_length` hold unconditionally for every adversary,
    corruption set, and environment whenever `PolynomiallyBounded outLen` (no computability
    assumption on `outLen`, no `AdversaryRequestCostBounded`, no `HasPolyRequestCost`, and no
    `SteadyAdversaryAdmissible`).
  - `execCap_localROProto_of_cost` and `execCap_indepROFunc_of_cost` require only
    `PolynomiallyBounded outLen`, a PPT adversary `A`, and `HasPolyRequestCost` (no
    `AdversaryRequestCostBounded` and no `SteadyAdversaryAdmissible`).
  - `localROProto_isPPT`, `localUncachedROProto_isPPT`, `isPPT_real_exec_localROProto_of_cost`,
    and `isPPT_ideal_exec_indepROFunc_of_cost` require `ComputableInPolyTime outLen encUnary
    encUnary` (matching `ComputableInPolyTime.uniformBits`).
* **Why `indepROFunc` is certified via `localROProto`:** `indepROFunc outLen` stores the security
  parameter `s.1 : ℕ` inside its state rather than reading `κ` from the outer machine parameter,
  while `IdealFunctionality.PPTCertificate` uses a `κ`-independent `stateCodec` and `growth req`.
  As proved in `not_isPPT_indepROFunc_id`, `(indepROFunc id).IsPPT localROPartyPort
  roUnitNetPort` is false by a pigeonhole bound on distinct cached entries. Following the
  reachable-proxy pattern
  used for `RandomOracleState`, we certify `localROProto outLen` (which reads `κ` directly from
  `gRO outLen κ`) and transfer `ProtocolCap`, `ExecCap`, emulation, and closed `IsPPT encBool`
  execution laws along the state map `((), cache) ↦ (κ, cache)`.
* **Scope vs. `ProgrammableRO.indepTypedROFunc`:** `indepTypedROFunc X Val` stores a
  function cache `Unit → X → Option Val` (`RandomOracle.Cache`), which is uncountable for
  `X = List Bool` and therefore admits no `WordCodec`; variable-length word-port certificates live
  on the list-cached `localROProto` / `indepROFunc` family.
* **No ITM equivalence or hardness assumptions:** all statements live in this library's
  single-party, static-corruption, pull-based uniform strict-PPT word-port UC model with zero
  computational hardness assumptions and standard axioms only. Context: [CanettiDPW2007] and
  [Canetti2020].

## Main definitions

* `Cslib.Crypto.Protocols.UC.roBitsPort`, `Cslib.Crypto.Protocols.UC.localROPartyPort`,
  `Cslib.Crypto.Protocols.UC.roUnitNetPort`: word ports for `localROProto` and `indepROFunc`.
* `Cslib.Crypto.Protocols.UC.localROExecCutSource`,
  `Cslib.Crypto.Protocols.UC.indepROExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.localROExecCutPPTBudgetSource`,
  `Cslib.Crypto.Protocols.UC.indepROExecCutPPTBudgetTarget`,
  `Cslib.Crypto.Protocols.UC.localROExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.indepROExecCutRuntimeTarget`: asymptotic and concrete
  `Computational.Profile.execCut` profiles.
* `Cslib.Crypto.Protocols.UC.localUncachedROProto`: plain-UC local uncached random-oracle
  protocol built on `uncachedROSetup`, used for the `Profile.execCut` separation.
* `Cslib.Crypto.Protocols.UC.roSameKeyEnv`: `2`-query environment comparing two calls on `[]`.

## Main results

* `Cslib.Crypto.Protocols.UC.localROProto_isPPT`,
  `Cslib.Crypto.Protocols.UC.localUncachedROProto_isPPT`,
  `Cslib.Crypto.Protocols.UC.roSameKeyEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.roSameKeyEnv_hasPolyRequestCost`: uniform strict-PPT certificates and
  request-cost bound.
* `Cslib.Crypto.Protocols.UC.not_isPPT_indepROFunc_id`: impossibility of `IdealFunctionality.IsPPT`
  for `indepROFunc id`.
* `Cslib.Crypto.Protocols.UC.protocolCap_localROProto_of_length`,
  `Cslib.Crypto.Protocols.UC.protocolCap_indepROFunc_of_length`,
  `Cslib.Crypto.Protocols.UC.execCap_localROProto_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_indepROFunc_of_cost`: protocol and execution caps.
* `Cslib.Crypto.Protocols.UC.localROProto_execCut_concreteEmulates_indepROFunc`,
  `Cslib.Crypto.Protocols.UC.localROProto_execCut_concreteEmulates_indepROFunc_runtime`,
  `Cslib.Crypto.Protocols.UC.localROProto_execCut_emulatesOn_indepROFunc`: zero-error concrete and
  asymptotic `Profile.execCut` emulation.
* `Cslib.Crypto.Protocols.UC.isPPT_real_exec_localROProto_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_indepROFunc_of_cost`: closed untruncated execution
  strict-PPT output laws.
* `Cslib.Crypto.Protocols.UC.advantage_localRO_uncachedRO_roSameKeyEnv_eq`,
  `Cslib.Crypto.Protocols.UC.not_emulatesOn_execCut_localRO_uncachedRO`: exact
  `1 - (2⁻¹) ^ outLen κ` separation and `Profile.execCut` non-emulation refutation against
  `localUncachedROProto`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word ports and `Profile.execCut` profiles -/

/-- Word port encoding arbitrary bitstring queries and replies (`List Bool`). -/
@[expose] def roBitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

/-- Single-party word port for `localROProto`, `indepROFunc`, and `localUncachedROProto`. -/
@[expose] def localROPartyPort : WordPort (Fin 1 × List Bool) (Option (List Bool)) :=
  WordPort.party roBitsPort

/-- Unit network/backdoor word port for `localROProto`, `indepROFunc`, and
`localUncachedROProto`. -/
abbrev roUnitNetPort : WordPort Unit Unit := WordPort.ofDecoder .unit .unit

/-- `Computational.Profile.execCut`-hardened source profile for `localROProto outLen` over
control port `control` (`#10521`). -/
@[expose] def localROExecCutSource (outLen : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 1 (List Bool) (List Bool) Unit Unit Q R :=
  Computational.Profile.execCut localROPartyPort roUnitNetPort control (localROProto outLen)

/-- `Computational.Profile.execCut`-hardened ideal target profile for
`(indepROFunc outLen).toProtocol` over control port `control` (`#10521`). -/
@[expose] def indepROExecCutTarget (outLen : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 1 (List Bool) (List Bool) Unit Unit Q R :=
  Computational.Profile.execCut localROPartyPort roUnitNetPort control
    (indepROFunc outLen).toProtocol

/-- Concrete `PPTEnvBudget` source profile wrapping `localROExecCutSource`. -/
@[expose] def localROExecCutPPTBudgetSource (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 (List Bool) (List Bool) Unit Unit Q R
      Computational.PPTEnvBudget :=
  Computational.ConcreteProfile.ofPPTBudget localROPartyPort control
    (localROExecCutSource outLen control) minCap

/-- Concrete `PPTEnvBudget` target profile wrapping `indepROExecCutTarget`. -/
@[expose] def indepROExecCutPPTBudgetTarget (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 (List Bool) (List Bool) Unit Unit Q R
      Computational.PPTEnvBudget :=
  Computational.ConcreteProfile.ofPPTBudget localROPartyPort control
    (indepROExecCutTarget outLen control) minCap

/-- Concrete `RuntimeBudget` source profile wrapping `localROExecCutSource`. -/
@[expose] def localROExecCutRuntimeSource (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 (List Bool) (List Bool) Unit Unit Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime localROPartyPort control
    (localROExecCutSource outLen control) minCap

/-- Concrete `RuntimeBudget` target profile wrapping `indepROExecCutTarget`. -/
@[expose] def indepROExecCutRuntimeTarget (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 (List Bool) (List Bool) Unit Unit Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime localROPartyPort control
    (indepROExecCutTarget outLen control) minCap

/-- Plain-UC protocol closing `gROReaderProto`'s query port against a local `uncachedROSetup`
instance, used to separate memoized `localROProto` from a stateless oracle under `Profile.execCut`.
-/
@[expose] def localUncachedROProto (outLen : ℕ → ℕ) :
    Protocol 1 (List Bool) (List Bool) Unit Unit :=
  HybridFunctionality.close
    { State := Unit
      init := fun _ _ => pure ()
      onInput := fun _ x => StateT.lift (some <$> ProbOracleComp.query
        (spec := netSpec (List Bool) (List Bool)) x)
      onBackdoor := fun _ => pure () }
    (fun κ _ => uncachedROSetup outLen κ)

/-! ### Uniform strict-PPT certificates -/

private def roCacheDec : Decoder (encMemoCache encBits encBits) :=
  Decoder.list (Decoder.pair Decoder.bits Decoder.bits)

private def localROStateCodec : WordCodec (Unit × List (List Bool × List Bool)) :=
  WordCodec.prod punitWordCodec (WordCodec.ofDecoder roCacheDec)

private theorem localROProto_handle_inl (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 1))
    (i : Fin 1) (x : List Bool) (s : Unit × List (List Bool × List Bool)) :
    ((localROProto outLen κ C).handle (.inl (i, x))).run s =
      (fun r => (some r.1, ((), r.2))) <$>
        ProbOracleComp.sample (memoize (fun _ => BitString.uniformBits (outLen κ)) x s.2) := by
  simp only [localROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, gRO, StateT.run, StateT.lift, Machine.runFrom_map, Machine.runFrom_query,
    Functor.map_map, bind_pure_comp]
  rfl

private theorem localROProto_handle_inr (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 1))
    (u : Unit) (s : Unit × List (List Bool × List Bool)) :
    ((localROProto outLen κ C).handle (.inr u)).run s = pure ((), s) := by
  simp only [localROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, StateT.run]
  rfl

private theorem localROProto_wordHandle_inl (outLen : ℕ → ℕ) (p : PPTParam 1) (w s : List Bool) :
    wordHandle (localROProto outLen) WordInterface.empty
      (WordInterface.protocol localROPartyPort roUnitNetPort) (fun _ _ => localROStateCodec)
      p (.inl (), w) s =
      ProbOracleComp.sample ((fun r : List Bool × List (List Bool × List Bool) =>
        (localROPartyPort.reply (some r.1), localROStateCodec.enc ((), r.2))) <$>
        memoize (fun _ => BitString.uniformBits (outLen p.secParam))
          (localROPartyPort.queryDecoder.decode w).2 (localROStateCodec.decode s).2) := by
  dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
    localROProto, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, gRO]
  simp only [StateT.run, StateT.lift, Machine.runFrom_map, Machine.runFrom_query,
    ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_sample, Functor.map_map,
    bind_pure_comp, ProbOracleComp.sample_map]
  rfl

private theorem localROProto_wordHandle_inr (outLen : ℕ → ℕ) (p : PPTParam 1) (w s : List Bool) :
    wordHandle (localROProto outLen) WordInterface.empty
      (WordInterface.protocol localROPartyPort roUnitNetPort) (fun _ _ => localROStateCodec)
      p (.inr (), w) s =
      pure (roUnitNetPort.reply (), localROStateCodec.enc (localROStateCodec.decode s)) := by
  dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
    localROProto, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, gRO]
  simp only [StateT.run]
  rfl

private theorem localROProto_wordStep_inl_isPPT {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (Operation := Empty)
      (encHandlerCall (encPPTParam 1) (encFinite (Unit ⊕ Unit)) encBits)
      (encProd encBits encBits)
      (fun x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool =>
        wordHandle (localROProto outLen) WordInterface.empty
          (WordInterface.protocol localROPartyPort roUnitNetPort)
          (fun _ _ => localROStateCodec) x.1 (.inl (), x.2.1.2) x.2.2) := by
  let X := PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool
  let encIn := encHandlerCall (encPPTParam 1) (encFinite (Unit ⊕ Unit)) encBits
  have _ := localROPartyPort.queryDecoder.computableInPolyTime
  have _ := roCacheDec.computableInPolyTime
  have hdecQ : ComputableInPolyTime (fun x : X => (localROPartyPort.queryDecoder.decode x.2.1.2).2)
      encIn encBits := by realize_ppt [X, encIn, encHandlerCall]
  have hdecC : ComputableInPolyTime (fun x : X => (localROStateCodec.decode x.2.2).2)
      encIn (encMemoCache encBits encBits) := by
    change ComputableInPolyTime (fun x : X => roCacheDec.decode (dropDelimited x.2.2)) encIn _
    realize_ppt [X, encIn, encHandlerCall]
  have hlen : ComputableInPolyTime (fun x : X => outLen x.1.secParam) encIn encUnary := by
    realize_ppt [X, encIn, encHandlerCall]
  have hpost : ComputableInPolyTime (fun r : List Bool × List (List Bool × List Bool) =>
      (localROPartyPort.reply (some r.1), localROStateCodec.enc ((), r.2)))
      (encProd encBits (encMemoCache encBits encBits)) (encProd encBits encBits) := by
    change ComputableInPolyTime (fun r : List Bool × List (List Bool × List Bool) =>
      (encSilentOption encBits (some r.1), encProd encUnit _ ((), r.2))) _ _
    realize_ppt
  exact (((IsPPTOn.memoize (compute := fun x _ => BitString.uniformBits (outLen x.1.secParam))
    hlen.uniformBits hdecQ hdecC).map hpost).isOraclePPTOn (Operation := Empty)).congr
    fun x _ _ _ => congrArg (fun p => ProbOracleComp.runWith _ p _)
      (localROProto_wordHandle_inl outLen x.1 x.2.1.2 x.2.2).symm

/-- `localROProto outLen` is uniform strict PPT on `(localROPartyPort, roUnitNetPort)` whenever
`outLen` is polynomial-time computable in unary (with no clamping of pre-existing cache entries). -/
theorem localROProto_isPPT {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    (localROProto outLen).IsPPT localROPartyPort roUnitNetPort := by
  let iE := WordInterface.protocol localROPartyPort roUnitNetPort
  have hlenEq (c' : List (List Bool × List Bool)) :
      (localROStateCodec.enc ((), c')).length = 1 + (encMemoCache encBits encBits c').length := by
    change (delimit ([] : List Bool) ++ encMemoCache encBits encBits c').length = _
    simp [delimit_nil, Nat.add_comm]
  have hnorm := (WordCodec.normalize_prod (e := encPPTParam 1) (fun _ => punitWordCodec)
    (fun _ => WordCodec.ofDecoder roCacheDec) (by realize_ppt [punitWordCodec])
    (roCacheDec.computableInPolyTime.encoding_comp.comp (.snd _ _))).of_enc_eq fun _ => rfl
  exact ⟨{
    codec := fun _ _ => localROStateCodec
    init := (ComputableInPolyTime.const (localROStateCodec.enc ((), []))).isPPTOn.congr fun _ => by
      simp only [localROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
        Machine.comp, gRO, map_pure, bind_pure_comp, ProbComp.eval_pure]
      rfl
    handle := IsOraclePPTOn.finite_cases (Operation := Empty) (Tag := Unit ⊕ Unit)
      (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => wordHandle (localROProto outLen) WordInterface.empty iE
        (fun _ _ => localROStateCodec) x.1 (ch, x.2.1.2) x.2.2)
      (by realize_ppt [encHandlerCall]) fun
        | .inl () => localROProto_wordStep_inl_isPPT hout
        | .inr () => (((ComputableInPolyTime.const (roUnitNetPort.reply ())).prod
            (hnorm.comp ((ComputableInPolyTime.fst _ _).prod
              ((ComputableInPolyTime.snd _ _).comp (.snd _ _))))).isPPTOn.isOraclePPTOn
            (Operation := Empty)).congr fun x _ _ _ =>
              congrArg (fun p => ProbOracleComp.runWith _ p _)
                (localROProto_wordHandle_inr outLen x.1 x.2.1.2 x.2.2).symm
    normalize := hnorm
    growth := fun p req => 4 * req.length + 2 * outLen p.secParam + 3
    growth_poly := by
      growth_poly [PolyBounded.of_polynomiallyBounded_comp
        (size := fun pair : PPTParam 1 × List Bool => (encProd (encPPTParam 1) encBits pair).length)
        hout.polynomiallyBounded (by growth_poly)]
    preserve := fun p req s res hres => by
      rcases s with ⟨⟨⟩, cache⟩
      let s0 := localROStateCodec.enc ((), cache)
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
      · have hres' : res ∈ OracleComp.support (wordHandle (localROProto outLen)
            WordInterface.empty iE (fun _ _ => localROStateCodec) p (.inl (), w) s0) := hres
        rw [localROProto_wordHandle_inl, localROStateCodec.decode_enc,
          ProbOracleComp.sample_map, OracleComp.mem_supportWith_map_iff] at hres'
        obtain ⟨r, hr, rfl⟩ := hres'
        have hcl := mem_closeEval_of_mem_lowerWith_empty
          ((ProbOracleComp.lowerWith_sample WordInterface.empty 0 _).symm ▸ hr)
        rw [Machine.closeEval_sample, ProbComp.eval_memoize] at hcl
        have hgr := memoize_cache_growth_le encBits encBits
          (fun _ => BitString.uniformList (outLen p.secParam))
          (localROPartyPort.queryDecoder.decode w).2 cache (outLen p.secParam)
          (fun _ hw => (BitString.length_of_mem_support_uniformList hw).le) r
          (by simpa only [BitString.eval_uniformBits] using hcl)
        have hq : (localROPartyPort.queryDecoder.decode w).2.length ≤ w.length :=
          length_dropDelimited_le w
        rw [encBits_apply] at hgr
        change (localROStateCodec.enc ((), r.2)).length ≤ s0.length + (4 * w.length + _ + 3)
        rw [hlenEq r.2, hlenEq cache]
        omega
      · have hres' : res ∈ OracleComp.support (wordHandle (localROProto outLen)
            WordInterface.empty iE (fun _ _ => localROStateCodec) p (.inr (), w) s0) := hres
        rw [localROProto_wordHandle_inr, localROStateCodec.decode_enc] at hres'
        exact (OracleComp.eq_of_mem_supportWith_pure hres').symm ▸ Nat.le_add_right _ _ }⟩

private theorem localUncachedROProto_handle_inl (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 1))
    (i : Fin 1) (x : List Bool) (s : Unit × Unit) :
    ((localUncachedROProto outLen κ C).handle (.inl (i, x))).run s =
      (fun v => (some v, ((), ()))) <$>
        ProbOracleComp.sample (BitString.uniformBits (outLen κ)) := by
  simp only [localUncachedROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, uncachedROSetup, StateT.run, StateT.lift, Machine.runFrom_map,
    Machine.runFrom_query, Functor.map_map, bind_pure_comp]
  rfl

private def localUncachedROStateCodec : WordCodec (Unit × Unit) :=
  WordCodec.prod punitWordCodec punitWordCodec

private theorem localUncachedROProto_wordHandle_inl (outLen : ℕ → ℕ) (p : PPTParam 1)
    (w s : List Bool) :
    wordHandle (localUncachedROProto outLen) WordInterface.empty
      (WordInterface.protocol localROPartyPort roUnitNetPort)
      (fun _ _ => localUncachedROStateCodec) p (.inl (), w) s =
      ProbOracleComp.sample ((fun v : List Bool =>
        (localROPartyPort.reply (some v), localUncachedROStateCodec.enc ((), ()))) <$>
        BitString.uniformBits (outLen p.secParam)) := by
  dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
    localUncachedROProto, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp,
    uncachedROSetup]
  simp only [StateT.run, StateT.lift, Machine.runFrom_map, Machine.runFrom_query,
    ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_sample, Functor.map_map,
    bind_pure_comp, ProbOracleComp.sample_map]
  rfl

private theorem localUncachedROProto_wordHandle_inr (outLen : ℕ → ℕ) (p : PPTParam 1)
    (w s : List Bool) :
    wordHandle (localUncachedROProto outLen) WordInterface.empty
      (WordInterface.protocol localROPartyPort roUnitNetPort)
      (fun _ _ => localUncachedROStateCodec) p (.inr (), w) s =
      pure (roUnitNetPort.reply (), localUncachedROStateCodec.enc ((), ())) := by
  dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
    localUncachedROProto, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp,
    uncachedROSetup]
  simp only [StateT.run]
  rfl

/-- `localUncachedROProto outLen` is uniform strict PPT on `(localROPartyPort, roUnitNetPort)`
whenever `outLen` is polynomial-time computable in unary. -/
theorem localUncachedROProto_isPPT {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    (localUncachedROProto outLen).IsPPT localROPartyPort roUnitNetPort := by
  let iE := WordInterface.protocol localROPartyPort roUnitNetPort
  have hlen : ComputableInPolyTime
      (fun x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool => outLen x.1.secParam)
      (encHandlerCall (encPPTParam 1) (encFinite (Unit ⊕ Unit)) encBits) encUnary := by
    unfold encHandlerCall
    realize_ppt
  have hpost : ComputableInPolyTime (fun v : List Bool =>
      (localROPartyPort.reply (some v), localUncachedROStateCodec.enc ((), ()))) encBits
      (encProd encBits encBits) := by
    change ComputableInPolyTime (fun v => (encSilentOption encBits (some v),
      encProd encUnit encUnit ((), ()))) encBits _
    realize_ppt
  exact ⟨{
    codec := fun _ _ => localUncachedROStateCodec
    init := (ComputableInPolyTime.const (localUncachedROStateCodec.enc ((), ()))).isPPTOn.congr
      fun _ => by
        simp only [localUncachedROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
          Machine.comp, uncachedROSetup, map_pure, bind_pure_comp, ProbComp.eval_pure]
        rfl
    handle := IsOraclePPTOn.finite_cases (Operation := Empty) (Tag := Unit ⊕ Unit)
      (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch (x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool) =>
        wordHandle (localUncachedROProto outLen) WordInterface.empty iE
          (fun _ _ => localUncachedROStateCodec) x.1 (ch, x.2.1.2) x.2.2)
      (by
        unfold encHandlerCall
        realize_ppt) fun ch => by
        rcases ch with ⟨⟩ | ⟨⟩
        · exact ((hlen.uniformBits.map hpost).isOraclePPTOn (Operation := Empty)).congr
            fun x _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _)
              (localUncachedROProto_wordHandle_inl outLen x.1 x.2.1.2 x.2.2).symm
        · exact (((ComputableInPolyTime.const
              (roUnitNetPort.reply (), localUncachedROStateCodec.enc ((), ())))
            : ComputableInPolyTime _ (encHandlerCall (encPPTParam 1) (encFinite (Unit ⊕ Unit))
              encBits) (encProd encBits encBits)).isPPTOn.isOraclePPTOn
            (Operation := Empty)).congr fun x _ _ _ =>
              congrArg (fun prog => ProbOracleComp.runWith _ prog _)
                (localUncachedROProto_wordHandle_inr outLen x.1 x.2.1.2 x.2.2).symm
    normalize := (ComputableInPolyTime.const (localUncachedROStateCodec.enc ((), ()))).of_enc_eq
      fun _ => rfl
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p req s res hres => by
      rcases s with ⟨⟨⟩, ⟨⟩⟩
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
      · have hres' : res ∈ OracleComp.support (wordHandle (localUncachedROProto outLen)
            WordInterface.empty iE (fun _ _ => localUncachedROStateCodec) p (.inl (), w)
            (localUncachedROStateCodec.enc ((), ()))) := hres
        rw [localUncachedROProto_wordHandle_inl, ProbOracleComp.sample_map,
          OracleComp.mem_supportWith_map_iff] at hres'
        obtain ⟨_, _, rfl⟩ := hres'
        exact le_rfl
      · have hres' : res ∈ OracleComp.support (wordHandle (localUncachedROProto outLen)
            WordInterface.empty iE (fun _ _ => localUncachedROStateCodec) p (.inr (), w)
            (localUncachedROStateCodec.enc ((), ()))) := hres
        rw [localUncachedROProto_wordHandle_inr] at hres'
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres'
        exact le_rfl }⟩

/-! ### Impossibility of `IdealFunctionality.IsPPT` for `indepROFunc id` -/

private theorem enc_cache_length_le_of_cert
    (cert : IdealFunctionality.PPTCertificate (indepROFunc id) localROPartyPort roUnitNetPort)
    (κ G : ℕ) (qs vs : List (List Bool)) (hnd : qs.Nodup) (hl : vs.length = qs.length)
    (hG : ∀ q ∈ qs, cert.growth (localROPartyPort.query (0, q)) ≤ G)
    (hv : ∀ v ∈ vs, v.length = κ) :
    (cert.stateCodec.enc (κ, qs.zip vs)).length ≤
      (cert.stateCodec.enc (κ, [])).length + qs.length * G := by
  induction qs generalizing vs with
  | nil => simp
  | cons q qs ih =>
    rcases vs with _ | ⟨v, vs⟩
    · simp at hl
    have hnd' := List.nodup_cons.mp hnd
    have hl' : vs.length = qs.length := by simpa using hl
    have hmiss : (qs.zip vs).lookup q = none :=
      List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun (heq : q = p.1) =>
        hnd'.1 (heq ▸ (List.map_fst_zip (le_of_eq hl'.symm) ▸ List.mem_map_of_mem hp))
    have hstep := cert.preserve_onInput (localROPartyPort.query (0, q)) (κ, qs.zip vs)
      (some v, (κ, (q, v) :: qs.zip vs)) (by
        simp only [localROPartyPort.queryDecoder.decode_enc, indepROFunc, StateT.run,
          ProbComp.eval_bind]
        refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨(v, (q, v) :: qs.zip vs), ?_, by simp⟩
        rw [ProbComp.eval_memoize, memoize_of_none _ _ _ hmiss]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v, by
          simpa only [id_eq, BitString.eval_uniformBits] using
            BitString.mem_support_uniformList_iff.mpr (hv v (List.mem_cons_self ..)), by simp⟩)
    have hih := ih vs hnd'.2 hl' (fun q' hq' => hG q' (List.mem_cons_of_mem _ hq'))
      (fun w hw => hv w (List.mem_cons_of_mem _ hw))
    have hgq := hG q (List.mem_cons_self ..)
    simp only [List.zip_cons_cons, List.length_cons, Nat.succ_mul] at hstep ⊢
    omega

private theorem indepROFunc_id_pigeonhole
    (cert : IdealFunctionality.PPTCertificate (indepROFunc id) localROPartyPort roUnitNetPort)
    (κ r G : ℕ)
    (hG : ∀ q : List Bool, q.length = r → cert.growth (localROPartyPort.query (0, q)) ≤ G) :
    2 ^ r * κ ≤ (cert.stateCodec.enc (κ, [])).length + 2 ^ r * G := by
  let qs := (BitString.wordsOfLength r).toList
  have hlen : qs.length = 2 ^ r := by simp [qs, BitString.card_wordsOfLength]
  let encF : (Fin qs.length → List.Vector Bool κ) → List Bool := fun f =>
    cert.stateCodec.enc (κ, qs.zip (List.ofFn fun j => (f j).val))
  have hinj : Function.Injective encF := fun f g h => by
    have hm := congrArg (List.map Prod.snd) (Prod.mk.inj (cert.stateCodec.enc.injective h)).2
    rw [List.map_snd_zip (l₁ := qs) (by simp), List.map_snd_zip (l₁ := qs) (by simp)] at hm
    funext j
    exact Subtype.ext (by simpa [List.getElem?_ofFn, j.isLt] using congrArg (·[j.val]?) hm)
  let B := (cert.stateCodec.enc (κ, [])).length + 2 ^ r * G
  have hsub : Finset.univ.image encF ⊆ BitString.shortWords B :=
    Finset.image_subset_iff.mpr fun f _ => BitString.mem_shortWords.mpr
      ((enc_cache_length_le_of_cert cert κ G qs (List.ofFn fun j => (f j).val)
        (Finset.nodup_toList _) (by simp)
        (fun q hq => hG q (BitString.mem_wordsOfLength.mp (Finset.mem_toList.mp hq)))
        fun v hv => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
          exact (f j).property).trans_eq (by rw [hlen]))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp <|
    calc 2 ^ (2 ^ r * κ) = (Finset.univ.image encF).card := by
            rw [Finset.card_image_of_injective _ hinj]
            simp [← pow_mul, hlen, mul_comm]
      _ ≤ (BitString.shortWords B).card := Finset.card_le_card hsub
      _ < 2 ^ (B + 1) := BitString.card_shortWords_lt B)

/-- `indepROFunc id` cannot satisfy `IdealFunctionality.IsPPT`: because `stateCodec` and `growth`
are `κ`-independent while `onInput` samples `s.1` bits from the state-stored `s.1`, a pigeonhole
bound forces `2 ^ t ≤ poly(t)` on `κ = 2 ^ t` (`r = O(t)` distinct keys of length `r`). -/
theorem not_isPPT_indepROFunc_id :
    ¬ (indepROFunc id).IsPPT localROPartyPort roUnitNetPort := by
  rintro ⟨cert⟩
  obtain ⟨cI, dI, hI⟩ := cert.init.length_le
  obtain ⟨bg, hbg, hG0⟩ := cert.growth_poly
  obtain ⟨cG, dG, -, -, hG1⟩ := ControlTime.exists_le_gluePoly hbg
  let K0 := Nat.card (Finset (Fin 1)) + 4
  let r (t : ℕ) := cI + dI * (t + K0)
  have h2K : 2 + K0 ≤ 2 ^ K0 := (show K0 = 6 by simp [K0]) ▸ (by decide : 2 + 6 ≤ 2 ^ 6)
  have hL (t : ℕ) : (cert.stateCodec.enc (2 ^ t, [])).length ≤ 2 ^ r t := by
    have hC := length_encFinite_lt (∅ : Finset (Fin 1))
    have hlen : (encProd encUnary (encFinite (Finset (Fin 1))) (2 ^ t, ∅)).length + 1 ≤
        2 ^ (t + K0) :=
      (by enc_len [encUnary_apply, K0] : _ ≤ 2 * 2 ^ t + K0).trans (by
        rw [pow_add]
        nlinarith [Nat.one_le_two_pow (n := t), Nat.mul_le_mul_left (2 ^ t) h2K])
    exact (hI (2 ^ t, ∅) (cert.stateCodec.enc (2 ^ t, [])) (by simp [indepROFunc])).trans <|
      (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hlen dI)).trans_eq
        (by rw [← pow_mul, ← pow_add, mul_comm (t + K0) dI])
  let A1 := 2 * (cI + dI * K0) + 4 + 2 * dI
  have hbound (t : ℕ) : 2 ^ t ≤ 1 + cG * (A1 * (t + 1)) ^ dG :=
    Nat.le_of_mul_le_mul_left (by
      rw [Nat.mul_add, Nat.mul_one]
      exact (indepROFunc_id_pigeonhole cert (2 ^ t) (r t) (cG * (A1 * (t + 1)) ^ dG) fun q hq => by
        have h0 : (encFinEnum (Fin 1) 0).length ≤ 1 := by decide
        have hql : (localROPartyPort.query (0, q)).length ≤ 2 * r t + 3 := by
          enc_len [localROPartyPort, roBitsPort, WordPort.party, WordPort.ofDecoder, hq]
        exact ((hG0 _).trans (hG1 _)).trans (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by
          dsimp only [r, A1] at hql ⊢
          nlinarith [Nat.mul_le_mul_left (2 * (cI + dI * K0) + 4) (Nat.succ_pos t),
            Nat.mul_le_mul_left (2 * dI) (Nat.le_succ t)]) dG))).trans
        (Nat.add_le_add_right (hL t) _)) (Nat.pow_pos (by decide : 0 < 2))
  obtain ⟨t, htR⟩ := Filter.eventually_atTop.mp (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow
    ((1 + cG * A1 ^ dG : ℕ) : ℝ) dG (by norm_num : (1 : ℝ) < 2))
  have ht : (1 + cG * A1 ^ dG) * (t + 1) ^ dG < 2 ^ t := by exact_mod_cast htR t le_rfl
  exact not_lt_of_ge ((hbound t).trans (by
    rw [mul_pow, Nat.add_mul, Nat.one_mul, ← mul_assoc]
    exact Nat.add_le_add_right (Nat.one_le_pow dG (t + 1) (Nat.succ_pos t)) _)) ht

/-! ### Unconditional `ProtocolCap` and `ExecCap` transfer -/

/-- `Computational.ProtocolCap` is equivalent for `localROProto outLen` and
`(indepROFunc outLen).toProtocol` for every `outLen`, adversary `A`, corruption set `C`, and
environment `Z`. -/
theorem protocolCap_localROProto_iff_indepROFunc (outLen : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) Q R) :
    Computational.ProtocolCap localROPartyPort roUnitNetPort (localROProto outLen) A C Z ↔
      Computational.ProtocolCap localROPartyPort roUnitNetPort
        (indepROFunc outLen).toProtocol A C Z := by
  constructor <;> rintro ⟨cap, hcap, hreach⟩ <;> refine ⟨cap, hcap, fun e _ o sO s0 hs0 => ?_⟩
  · exact RepliesFitOn.of_eval_run_eq
      (fun p => by
        simpa only [exec_dummyAdversary] using
          (eval_exec_localROProto outLen (dummyAdversary 1 _ _) C (fun _ _ => p)
            e.secParam []).symm)
      hs0 fun s₂ hs₂ => hreach e _ o sO s₂ hs₂
  · exact RepliesFitOn.of_eval_run_eq
      (fun p => by
        simpa only [exec_dummyAdversary] using
          eval_exec_localROProto outLen (dummyAdversary 1 _ _) C (fun _ _ => p) e.secParam [])
      hs0 fun s₂ hs₂ => hreach e _ o sO s₂ hs₂

/-- `Computational.ExecCap` is equivalent for `localROProto outLen` and
`(indepROFunc outLen).toProtocol` for every `outLen`, control port, adversary, `C`, and `Z`. -/
theorem execCap_localROProto_iff_indepROFunc (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R)
    (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) Q R) :
    Computational.ExecCap localROPartyPort roUnitNetPort control (localROProto outLen) A C Z ↔
      Computational.ExecCap localROPartyPort roUnitNetPort control
        (indepROFunc outLen).toProtocol A C Z :=
  and_congr_right fun _ => protocolCap_localROProto_iff_indepROFunc outLen A C Z

private theorem length_roPartyReply_le {v : List Bool} {L : ℕ} (hv : v.length ≤ L) :
    (localROPartyPort.reply (some v)).length ≤ L + 1 := by
  enc_len [localROPartyPort, roBitsPort, WordPort.party, WordPort.ofDecoder]

private theorem protocol_step_reply_le_aux (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 1))
    (M : Machine OracleSpec.empty (protocolSpec 1 (List Bool) (List Bool) Unit Unit))
    (inv : M.State → Prop)
    (hIn : ∀ (i : Fin 1) (x : List Bool) (s : M.State), inv s →
      ∀ (r : Option (List Bool)) (s' : M.State),
        (r, s') ∈ (Machine.closeEval ((M.handle (.inl (i, x))).run s)).support →
        (localROPartyPort.reply r).length ≤ outLen κ + 1 ∧ inv s')
    (hOut : ∀ (u : Unit) (s : M.State), inv s →
      ∀ (r : Unit) (s' : M.State),
        (r, s') ∈ (Machine.closeEval ((M.handle (.inr u)).run s)).support → inv s')
    (q : (Fin 1 × List Bool) ⊕ RoutedNetQ 1 (List Bool) Unit) (s : M.State) (hs : inv s)
    {r : protocolSpec 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit) q} {s' : M.State}
    (h : (r, s') ∈ (Machine.closeEval (((corruptRouter C M).handle q).run s)).support) :
    ((WordInterface.protocol localROPartyPort (WordPort.sum localROPartyPort roUnitNetPort)).reply q
      r).length ≤ outLen κ + 3 ∧ inv s' := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | u)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi] at h
      change (r, s') ∈ (PMF.pure (none, s)).support at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
      exact ⟨by enc_len [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        localROPartyPort, roBitsPort, WordPort.party, WordPort.ofDecoder], hs⟩
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at h
      have h' := hIn i x s hs r s' h
      exact ⟨h'.1.trans (by omega), h'.2⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at h
      have h' : (r, s') ∈ (Machine.closeEval
          ((fun p => (Sum.inl p.1, p.2)) <$> (M.handle (.inl (i, x))).run s)).support := by
        rw [← StateT.run_map]
        exact h
      rw [Machine.closeEval_map, PMF.mem_support_map_iff] at h'
      obtain ⟨⟨r0, s0⟩, hr0, hEq⟩ := h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hres := hIn i x s hs r0 s0 hr0
      exact ⟨by enc_len [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        WordPort.sum], hres.2⟩
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] at h
      change (r, s') ∈ (PMF.pure (Sum.inl none, s)).support at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
      exact ⟨by enc_len [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        WordPort.sum, localROPartyPort, roBitsPort, WordPort.party, WordPort.ofDecoder], hs⟩
  · rw [corruptRouter_handle_inr_inr] at h
    have h' : (r, s') ∈ (Machine.closeEval
        ((fun p => (Sum.inr p.1, p.2)) <$> (M.handle (.inr u)).run s)).support := by
      rw [← StateT.run_map]
      exact h
    rw [Machine.closeEval_map, PMF.mem_support_map_iff] at h'
    obtain ⟨⟨r0, s0⟩, hr0, hEq⟩ := h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hr0len : (Encoding.encSubsingleton Unit r0).length = 0 := by
      cases r0
      rfl
    exact ⟨by enc_len [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordPort.sum, roUnitNetPort, WordPort.ofDecoder, encUnit, hr0len],
      hOut u s hs r0 s0 hr0⟩

/-- Unconditional `Computational.ProtocolCap` for `localROProto outLen` whenever
`PolynomiallyBounded outLen` (no `ComputableInPolyTime outLen`, `AdversaryRequestCostBounded`,
`HasPolyRequestCost`, `A.IsPPT`, `Z.IsPPT`, or `SteadyAdversaryAdmissible` required). -/
theorem protocolCap_localROProto_of_length {outLen : ℕ → ℕ}
    (hout : PolynomiallyBounded outLen) {Q R : Type}
    (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) Q R) :
    Computational.ProtocolCap localROPartyPort roUnitNetPort (localROProto outLen) A C Z := by
  obtain ⟨c, d, -, -, hcd⟩ := ControlTime.exists_le_gluePoly hout
  refine ⟨fun e => c * (e.secParam + 1) ^ d + 3, by realize_ppt,
    fun e _ o sO s0 hs0 => ?_⟩
  have h0 : s0 = ((), []) := (PMF.mem_support_pure_iff _ _).mp
    (by simpa [corruptRouter, localROProto, HybridFunctionality.close,
      HybridFunctionality.toMachine, Machine.comp, gRO] using hs0)
  subst h0
  refine RepliesFitOn.of_inv (corruptRouter C (localROProto outLen e.secParam C))
    WordInterface.empty
    (WordInterface.protocol localROPartyPort (WordPort.sum localROPartyPort roUnitNetPort))
    e.replyBound (c * (e.secParam + 1) ^ d + 3)
    (fun s : Unit × List (List Bool × List Bool) =>
      ∀ entry ∈ s.2, entry.2.length ≤ outLen e.secParam)
    (fun q s x hs hx => ?_) o _ ((), []) (fun _ h => by cases h) sO
  rcases x with ⟨r, s'⟩
  have hstep := protocol_step_reply_le_aux outLen e.secParam C (localROProto outLen e.secParam C)
    (fun t : Unit × List (List Bool × List Bool) =>
      ∀ entry ∈ t.2, entry.2.length ≤ outLen e.secParam)
    (fun i x t ht r0 t0 hr0 => by
      rcases t with ⟨⟨⟩, cache⟩
      rcases t0 with ⟨⟨⟩, cache0⟩
      have hIn := localROProto_handle_inl outLen e.secParam C i x ((), cache)
      have hInS := congrArg (fun p => (Machine.closeEval p).support) hIn
      have hr0' : (r0, ((), cache0)) ∈ (Machine.closeEval ((fun r => (some r.1, ((), r.2))) <$>
          ProbOracleComp.sample (memoize (fun _ => BitString.uniformBits (outLen e.secParam))
            x cache))).support := hInS ▸ hr0
      rw [Machine.closeEval_map, Machine.closeEval_sample, PMF.mem_support_map_iff] at hr0'
      obtain ⟨p, hp, hEq⟩ := hr0'
      obtain ⟨rfl, hp2⟩ := Prod.mk.inj hEq
      obtain ⟨_, rfl⟩ := Prod.mk.inj hp2
      let cache' : List (List Bool × List Bool) := cache
      have hp0 : p ∈ (memoize (fun _ => BitString.uniformBits (outLen e.secParam)) x
          cache').eval.support := hp
      rw [ProbComp.eval_memoize] at hp0
      have hp' := RandomOracle.memoize_invariant
        (fun _ : List Bool => BitString.uniformList (outLen e.secParam))
        (fun _ v => v.length ≤ outLen e.secParam) x cache' ht
        (fun _ hv => (BitString.length_of_mem_support_uniformList hv).le) p
        (by simpa only [BitString.eval_uniformBits] using hp0)
      exact ⟨length_roPartyReply_le hp'.1, hp'.2⟩)
    (fun u t ht r0 t0 hr0 => by
      rcases t with ⟨⟨⟩, cache⟩
      rcases t0 with ⟨⟨⟩, cache0⟩
      have hOut := localROProto_handle_inr outLen e.secParam C u ((), cache)
      have hr0' : (r0, ((), cache0)) ∈ (PMF.pure ((), ((), cache))).support := by
        have := congrArg (fun p => (Machine.closeEval p).support) hOut
        simpa only [Machine.closeEval_pure] using (this ▸ hr0)
      obtain ⟨_, hEq⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr0')
      exact hEq ▸ ht)
    q s hs (mem_closeEval_of_mem_lowerWith_empty hx)
  exact ⟨hstep.1.trans (Nat.add_le_add_right (hcd e.secParam) 3), hstep.2⟩

/-- Unconditional `Computational.ProtocolCap` for `(indepROFunc outLen).toProtocol` whenever
`PolynomiallyBounded outLen`. -/
theorem protocolCap_indepROFunc_of_length {outLen : ℕ → ℕ}
    (hout : PolynomiallyBounded outLen) {Q R : Type}
    (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) Q R) :
    Computational.ProtocolCap localROPartyPort roUnitNetPort
      (indepROFunc outLen).toProtocol A C Z :=
  (protocolCap_localROProto_iff_indepROFunc outLen A C Z).mp
    (protocolCap_localROProto_of_length hout A C Z)

/-- Unconditional `Computational.ProtocolCap` for `localUncachedROProto outLen` whenever
`PolynomiallyBounded outLen`. -/
theorem protocolCap_localUncachedROProto_of_length {outLen : ℕ → ℕ}
    (hout : PolynomiallyBounded outLen) {Q R : Type}
    (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) Q R) :
    Computational.ProtocolCap localROPartyPort roUnitNetPort
      (localUncachedROProto outLen) A C Z := by
  obtain ⟨c, d, -, -, hcd⟩ := ControlTime.exists_le_gluePoly hout
  refine ⟨fun e => c * (e.secParam + 1) ^ d + 3, by realize_ppt,
    fun e _ o sO s0 _ => ?_⟩
  refine RepliesFitOn.of_inv (corruptRouter C (localUncachedROProto outLen e.secParam C))
    WordInterface.empty
    (WordInterface.protocol localROPartyPort (WordPort.sum localROPartyPort roUnitNetPort))
    e.replyBound (c * (e.secParam + 1) ^ d + 3) (fun _ : Unit × Unit => True)
    (fun q s x _ hx => ?_) o _ s0 trivial sO
  rcases x with ⟨r, s'⟩
  have hstep := protocol_step_reply_le_aux outLen e.secParam C
    (localUncachedROProto outLen e.secParam C) (fun _ : Unit × Unit => True)
    (fun i x t _ r0 t0 hr0 => by
      rcases t with ⟨⟨⟩, ⟨⟩⟩
      rcases t0 with ⟨⟨⟩, ⟨⟩⟩
      have hr0' : (r0, ((), ())) ∈ (Machine.closeEval ((fun v => (some v, ((), ()))) <$>
          ProbOracleComp.sample (BitString.uniformBits (outLen e.secParam)))).support := by
        rw [← localUncachedROProto_handle_inl outLen e.secParam C i x ((), ())]
        exact hr0
      rw [Machine.closeEval_map, Machine.closeEval_sample, PMF.mem_support_map_iff] at hr0'
      obtain ⟨v, hv, hEq⟩ := hr0'
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      have hvl := (BitString.length_of_mem_support_uniformList
        (by simpa [BitString.eval_uniformBits] using hv)).le
      exact ⟨length_roPartyReply_le hvl, trivial⟩)
    (fun _ _ _ _ _ _ => trivial) q s trivial (mem_closeEval_of_mem_lowerWith_empty hx)
  exact ⟨hstep.1.trans (Nat.add_le_add_right (hcd e.secParam) 3), trivial⟩

/-- `Computational.ExecCap` for `localROProto outLen` requiring only `PolynomiallyBounded outLen`,
`A.IsPPT`, and `HasPolyRequestCost` (no `ComputableInPolyTime outLen`,
`AdversaryRequestCostBounded`, `Z.IsPPT`, or `SteadyAdversaryAdmissible`). -/
theorem execCap_localROProto_of_cost {outLen : ℕ → ℕ} (hout : PolynomiallyBounded outLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : A.IsPPT (WordPort.sum localROPartyPort roUnitNetPort) control)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) Q R)
    (hZ : HasPolyRequestCost localROPartyPort control Z) :
    Computational.ExecCap localROPartyPort roUnitNetPort control (localROProto outLen) A C Z :=
  ⟨(hA.liftAdversary (party := localROPartyPort)).replyCapOn_of_cost C Z hZ,
    protocolCap_localROProto_of_length hout A C Z⟩

/-- `Computational.ExecCap` for `(indepROFunc outLen).toProtocol` requiring only
`PolynomiallyBounded outLen`, `A.IsPPT`, and `HasPolyRequestCost` (no
`ComputableInPolyTime outLen`, `AdversaryRequestCostBounded`, `Z.IsPPT`, or
`SteadyAdversaryAdmissible`). -/
theorem execCap_indepROFunc_of_cost {outLen : ℕ → ℕ} (hout : PolynomiallyBounded outLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : A.IsPPT (WordPort.sum localROPartyPort roUnitNetPort) control)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) Q R)
    (hZ : HasPolyRequestCost localROPartyPort control Z) :
    Computational.ExecCap localROPartyPort roUnitNetPort control
      (indepROFunc outLen).toProtocol A C Z :=
  (execCap_localROProto_iff_indepROFunc outLen control A C Z).mp
    (execCap_localROProto_of_cost hout control hA C Z hZ)

/-- Every strict-PPT `HasPolyRequestCost` environment is admitted by `localROExecCutSource`
whenever `PolynomiallyBounded outLen`. -/
theorem localROExecCutSource_tests_of_cost {outLen : ℕ → ℕ} (hout : PolynomiallyBounded outLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : A.IsPPT (WordPort.sum localROPartyPort roUnitNetPort) control)
    (C : Finset (Fin 1)) {Z : Environment 1 (List Bool) (List Bool) Q R}
    (hZ : Z.IsPPT localROPartyPort control)
    (hZCost : HasPolyRequestCost localROPartyPort control Z) :
    (localROExecCutSource outLen control).Tests localROPartyPort control A C Z :=
  ⟨hZ, execCap_localROProto_of_cost hout control hA C Z hZCost⟩

/-! ### Zero-error `Profile.execCut` concrete and asymptotic emulation -/

/-- Zero-error `PPTEnvBudget`-indexed `Computational.ConcreteWitness` for `localROProto outLen`
emulating `(indepROFunc outLen).toProtocol` with identity simulator `A` (arbitrary `outLen`,
arbitrary control port, arbitrary reply-cap floor `minCap`). -/
theorem localROProto_execCut_pptBudget_witness (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : (localROExecCutSource outLen control).Eligible control A) :
    Computational.ConcreteWitness
      (localROExecCutPPTBudgetSource outLen control minCap)
      (indepROExecCutPPTBudgetTarget outLen control minCap)
      (localROProto outLen) (indepROFunc outLen).toProtocol A A (fun _ r => r) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq hA
    (fun _ _ C Z _ h =>
      ⟨(execCap_localROProto_iff_indepROFunc outLen control A C Z).mp h.1, h.2.1, h.2.2⟩)
    (eval_exec_localROProto outLen A)

/-- Zero-error `PPTEnvBudget`-indexed `Computational.ConcreteEmulates` from
`localROExecCutPPTBudgetSource` into `indepROExecCutPPTBudgetTarget` for arbitrary `outLen`. -/
theorem localROProto_execCut_concreteEmulates_indepROFunc (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (localROExecCutPPTBudgetSource outLen control minCap)
      (indepROExecCutPPTBudgetTarget outLen control minCap)
      (localROProto outLen) (indepROFunc outLen).toProtocol (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, localROProto_execCut_pptBudget_witness outLen control minCap hA⟩

/-- Zero-error `RuntimeBudget`-indexed `Computational.ConcreteWitness` for `localROProto outLen`
emulating `(indepROFunc outLen).toProtocol` with identity simulator `A` (arbitrary `outLen`). -/
theorem localROProto_execCut_runtime_witness (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : (localROExecCutSource outLen control).Eligible control A) :
    Computational.ConcreteWitness
      (localROExecCutRuntimeSource outLen control minCap)
      (indepROExecCutRuntimeTarget outLen control minCap)
      (localROProto outLen) (indepROFunc outLen).toProtocol A A (fun _ r => r) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq hA
    (fun _ _ C Z _ h =>
      ⟨(execCap_localROProto_iff_indepROFunc outLen control A C Z).mp h.1, h.2.1, h.2.2⟩)
    (eval_exec_localROProto outLen A)

/-- Zero-error `RuntimeBudget`-indexed `Computational.ConcreteEmulates` from
`localROExecCutRuntimeSource` into `indepROExecCutRuntimeTarget` for arbitrary `outLen`. -/
theorem localROProto_execCut_concreteEmulates_indepROFunc_runtime (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (localROExecCutRuntimeSource outLen control minCap)
      (indepROExecCutRuntimeTarget outLen control minCap)
      (localROProto outLen) (indepROFunc outLen).toProtocol (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, localROProto_execCut_runtime_witness outLen control minCap hA⟩

/-- Asymptotic `Profile.execCut`-hardened witness pairing any eligible adversary `A` with itself
for arbitrary `outLen`. -/
theorem localROProto_execCut_witness_indepROFunc (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : (localROExecCutSource outLen control).Eligible control A) :
    Computational.Witness localROPartyPort control
      (localROExecCutSource outLen control) (indepROExecCutTarget outLen control)
      (localROProto outLen) (indepROFunc outLen).toProtocol A A where
  eligible := hA
  carry C Z hZ := ⟨hZ.1, (execCap_localROProto_iff_indepROFunc outLen control A C Z).mp hZ.2⟩
  close C Z _ := Computational.Close.of_eval_eq (eval_exec_localROProto outLen A C Z)

/-- Asymptotic `Profile.execCut`-hardened `Computational.EmulatesOn` of
`(indepROFunc outLen).toProtocol` by `localROProto outLen` for arbitrary `outLen` and control port
`control`. -/
theorem localROProto_execCut_emulatesOn_indepROFunc (outLen : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn localROPartyPort control
      (localROExecCutSource outLen control) (indepROExecCutTarget outLen control)
      (localROProto outLen) (indepROFunc outLen).toProtocol :=
  fun _ hA => ⟨_, localROProto_execCut_witness_indepROFunc outLen control hA⟩

/-! ### Closed untruncated execution strict-PPT output laws (`IsPPT encBool`) -/

/-- Closed untruncated real-execution strict-PPT output law under `localROExecCutSource`. -/
theorem isPPT_real_exec_localROProto_execCut {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : (localROExecCutSource outLen control).Eligible control A) (C : Finset (Fin 1))
    {Z : Environment 1 (List Bool) (List Bool) Q R}
    (hZ : (localROExecCutSource outLen control).Tests localROPartyPort control A C Z) :
    IsPPT encBool fun κ z => exec (localROProto outLen) A C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex roBitsPort) (localROProto_isPPT hout)
    hA.1 hZ.1 C hZ.2.1 hZ.2.2

/-- Closed untruncated real-execution strict-PPT output law for `localROProto outLen` requiring
only `ComputableInPolyTime outLen encUnary encUnary`, `A.IsPPT`, `Z.IsPPT`, and
`HasPolyRequestCost` (no `AdversaryRequestCostBounded` or `SteadyAdversaryAdmissible`). -/
theorem isPPT_real_exec_localROProto_of_cost {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hA : A.IsPPT (WordPort.sum localROPartyPort roUnitNetPort) control) (C : Finset (Fin 1))
    {Z : Environment 1 (List Bool) (List Bool) Q R}
    (hZ : Z.IsPPT localROPartyPort control)
    (hZCost : HasPolyRequestCost localROPartyPort control Z) :
    IsPPT encBool fun κ z => exec (localROProto outLen) A C Z κ z :=
  isPPT_real_exec_localROProto_execCut hout control ⟨hA, trivial⟩ C
    (localROExecCutSource_tests_of_cost hout.polynomiallyBounded control hA C hZ hZCost)

/-- Closed untruncated ideal-execution strict-PPT output law under `indepROExecCutTarget`. -/
theorem isPPT_ideal_exec_indepROFunc_execCut {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hS : (indepROExecCutTarget outLen control).Eligible control S) (C : Finset (Fin 1))
    {Z : Environment 1 (List Bool) (List Bool) Q R}
    (hZ : (indepROExecCutTarget outLen control).Tests localROPartyPort control S C Z) :
    IsPPT encBool fun κ z => exec (indepROFunc outLen).toProtocol S C Z κ z :=
  (isPPT_real_exec_localROProto_execCut hout control hS C
    ⟨hZ.1, (execCap_localROProto_iff_indepROFunc outLen control S C Z).mpr hZ.2⟩).congr
    fun κ z => eval_exec_localROProto outLen S C Z κ z

/-- Closed untruncated ideal-execution strict-PPT output law for `(indepROFunc outLen).toProtocol`
requiring only `ComputableInPolyTime outLen encUnary encUnary`, `S.IsPPT`, `Z.IsPPT`, and
`HasPolyRequestCost` (no `AdversaryRequestCostBounded` or `SteadyAdversaryAdmissible`). -/
theorem isPPT_ideal_exec_indepROFunc_of_cost {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 1 (List Bool) (List Bool) Unit Unit Q R}
    (hS : S.IsPPT (WordPort.sum localROPartyPort roUnitNetPort) control) (C : Finset (Fin 1))
    {Z : Environment 1 (List Bool) (List Bool) Q R}
    (hZ : Z.IsPPT localROPartyPort control)
    (hZCost : HasPolyRequestCost localROPartyPort control Z) :
    IsPPT encBool fun κ z => exec (indepROFunc outLen).toProtocol S C Z κ z :=
  (isPPT_real_exec_localROProto_of_cost hout control hS C hZ hZCost).congr
    fun κ z => eval_exec_localROProto outLen S C Z κ z

/-! ### Non-vacuity separation: `localROProto` vs. `localUncachedROProto` under `execCut` -/

/-- `2`-query environment querying party `0` twice on `[]` and comparing the two replies,
separating memoized `localROProto` from stateless `localUncachedROProto`. -/
@[expose] def roSameKeyEnv :
    Environment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit) :=
  fun _ _ => do
    let v₁ ← queryParty (Out := List Bool) (0 : Fin 1) []
    let v₂ ← queryParty (Out := List Bool) (0 : Fin 1) []
    return decide (v₁ = v₂)

/-- `roSameKeyEnv` is uniform strict PPT on
`(localROPartyPort, WordPort.sum localROPartyPort roUnitNetPort)`.
-/
theorem roSameKeyEnv_isPPT :
    roSameKeyEnv.IsPPT localROPartyPort (WordPort.sum localROPartyPort roUnitNetPort) := by
  let iE := WordInterface.exec localROPartyPort (WordPort.sum localROPartyPort roUnitNetPort)
  have hcall : IsOraclePPTOn (Operation := iE.Channel) encEnvParam
      (encSilentOption encBits) (fun e => ProbOracleComp.lowerWith iE e.replyBound
        (queryParty (Out := List Bool) (AdvQ := RoutedNetQ 1 (List Bool) Unit)
          (AdvR := RoutedNetR (List Bool) Unit) (0 : Fin 1) [])) :=
    ((iE.isOraclePPTOn_lowerWith_query
      (query := fun _ : EnvParam => (Sum.inl ((0 : Fin 1), ([] : List Bool)) :
        (Fin 1 × List Bool) ⊕ RoutedNetQ 1 (List Bool) Unit)) (limit := EnvParam.replyBound)
      (.const (Sum.inl ())) (.const (localROPartyPort.query (0, [])))
      (by
        unfold encEnvParam
        realize_ppt)).map
      localROPartyPort.replyDecoder.computableInPolyTime).congr fun _ _ o t => by
        simp only [queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
          WordInterface.lowerQuery, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        exact congrArg (fun prog => ProbOracleComp.runWith o prog t) <|
          congrArg (ProbOracleComp.query _ >>= ·) <| funext fun _ => by
            simp only [localROPartyPort.replyDecoder.decode_enc]
            rfl
  exact (IsOraclePPTOn.bind_with
    (second := fun (e : EnvParam) (v₁ : Option (List Bool)) =>
      (fun v₂ => (v₁, v₂)) <$> ProbOracleComp.lowerWith iE e.replyBound
        (queryParty (Out := List Bool) (AdvQ := RoutedNetQ 1 (List Bool) Unit)
          (AdvR := RoutedNetR (List Bool) Unit) (0 : Fin 1) [])) hcall
    ((hcall.preprocess (.fst _ _)).map_with (f := fun p v₂ => (p.2, v₂)) (by realize_ppt))
    |>.map (f := fun p => decide (p.1 = p.2)) (by realize_ppt)).congr fun _ _ _ _ => by
      simp only [roSameKeyEnv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      rfl

/-- `roSameKeyEnv` satisfies `HasPolyRequestCost` (two constant-length party queries). -/
theorem roSameKeyEnv_hasPolyRequestCost :
    HasPolyRequestCost localROPartyPort (WordPort.sum localROPartyPort roUnitNetPort)
      roSameKeyEnv := by
  let iE := WordInterface.exec localROPartyPort (WordPort.sum localROPartyPort roUnitNetPort)
  let c0 := (localROPartyPort.query (0, [])).length + 1
  refine ⟨fun _ => c0 + c0, .const _, fun _ _ => ?_⟩
  exact (OracleComp.IsCostBounded.query (cost := iE.requestCost)
    (.inr (.inl (0, [])))).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := iE.requestCost) (.inr (.inl (0, []))))

private theorem eval_exec_localRO_roSameKeyEnv (outLen : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec (localROProto outLen) (dummyAdversary 1 _ _) ∅ roSameKeyEnv κ z).eval =
      ((gRO outLen κ).run (sameKeyCheckProg [])).eval := by
  have hG : ((gRO outLen κ).run (sameKeyCheckProg [])).eval = PMF.pure true := by
    rw [gRO_eval_run, sameKeyCheckProg, gRO_runFrom_query_bind_query]
    uc_norm [decide_true]
    exact PMF.bind_const _ _
  let st0 : (corruptRouter ∅ (localROProto outLen κ ∅)).State := ((), [])
  have hinit : (corruptRouter ∅ (localROProto outLen κ ∅)).init.eval = PMF.pure st0 := by
    uc_norm [corruptRouter, localROProto, HybridFunctionality.close,
      HybridFunctionality.toMachine, Machine.comp, gRO, st0]
  have hR (cache : List (List Bool × List Bool)) :
      ((corruptRouter ∅ (localROProto outLen κ ∅)).handle (.inl (0, []))).run ((), cache) =
      (fun r => (some r.1, (((), r.2) : (corruptRouter ∅ (localROProto outLen κ ∅)).State))) <$>
        ProbOracleComp.sample (memoize (fun _ => BitString.uniformBits (outLen κ)) [] cache) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (by decide)]
    exact localROProto_handle_inl outLen κ ∅ 0 [] ((), cache)
  rw [hG, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind,
    roSameKeyEnv, queryParty, Machine.runFrom_bind, Machine.runFrom_query, hR []]
  uc_norm [memoize_nil, ProbComp.eval_memoize, BitString.eval_uniformBits]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_).trans (PMF.bind_const _ _)
  rw [hR [([], v)]]
  uc_norm [memoize_of_some _ _ _ v (by simp [List.lookup] :
    ([(([] : List Bool), v)] : List (List Bool × List Bool)).lookup [] = some v),
    ProbComp.eval_memoize, BitString.eval_uniformBits]

private theorem eval_exec_localUncachedRO_roSameKeyEnv (outLen : ℕ → ℕ)
    (S : ExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)) (κ : ℕ) (z : List Bool) :
    (exec (localUncachedROProto outLen) S ∅ roSameKeyEnv κ z).eval =
      ((uncachedROSetup outLen κ).run (sameKeyCheckProg [])).eval := by
  let pairS : (liftAdversary (S κ ∅)).State →
      (execMachine (localUncachedROProto outLen) S κ ∅).State := fun sS => (sS, ((), ()))
  have hbody (sS : (liftAdversary (S κ ∅)).State) :
      (Machine.closeEval ((execMachine (localUncachedROProto outLen) S κ ∅).runFrom
        (roSameKeyEnv κ z) (pairS sS))).map Prod.fst =
      (BitString.uniformList (outLen κ)).bind fun r₁ =>
        (BitString.uniformList (outLen κ)).map fun r₂ => decide (r₁ = r₂) := by
    have hstep : ((execMachine (localUncachedROProto outLen) S κ ∅).handle
        (.inl (0, []))).run (pairS sS) = (fun v => (some v, pairS sS)) <$>
          ProbOracleComp.sample (BitString.uniformBits (outLen κ)) := by
      rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide)]
      have hU := localUncachedROProto_handle_inl outLen κ ∅ 0 [] ((), ())
      change (fun p => (p.1, (sS, p.2))) <$>
        ((localUncachedROProto outLen κ ∅).handle (.inl (0, []))).run ((), ()) = _
      exact (congrArg (Functor.map (fun p : Option (List Bool) × (Unit × Unit) =>
        (p.1, (sS, p.2)))) hU).trans (by
          simp only [Functor.map_map]
          rfl)
    rw [roSameKeyEnv, queryParty, Machine.runFrom_bind, Machine.runFrom_query, hstep]
    uc_norm [BitString.eval_uniformBits]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [hstep]
    uc_norm [BitString.eval_uniformBits, Option.some.injEq]
  have hU0 : ((uncachedROSetup outLen κ).run (sameKeyCheckProg [])).eval =
      (BitString.uniformList (outLen κ)).bind fun r₁ =>
        (BitString.uniformList (outLen κ)).map fun r₂ => decide (r₁ = r₂) := by
    rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [uncachedROSetup, sameKeyCheckProg, StateT.run, BitString.eval_uniformBits]
  rw [hU0, exec, Machine.eval_run_eq_bind_closeEval,
    show (execMachine (localUncachedROProto outLen) S κ ∅).init.eval =
        ((liftAdversary (S κ ∅)).init.eval).map pairS by
      uc_norm [execMachine, Machine.comp, corruptRouter, localUncachedROProto,
        HybridFunctionality.close, HybridFunctionality.toMachine, uncachedROSetup, pairS],
    PMF.bind_map]
  simp only [Function.comp_def, hbody, PMF.bind_const]

/-- Exact advantage `1 - (2⁻¹) ^ outLen κ` achieved by `roSameKeyEnv` separating memoized
`localROProto outLen` (under `dummyAdversary`) from stateless `localUncachedROProto outLen`
against every (unbounded) simulator `S`. -/
theorem advantage_localRO_uncachedRO_roSameKeyEnv_eq (outLen : ℕ → ℕ)
    (S : ExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)) (κ : ℕ) (z : List Bool) :
    advantage (localROProto outLen) (localUncachedROProto outLen)
      (dummyAdversary 1 _ _) S ∅ roSameKeyEnv κ z = 1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
  rw [advantage, eval_exec_localRO_roSameKeyEnv, eval_exec_localUncachedRO_roSameKeyEnv,
    gRO_advantage_uncached_twoQueries_eq]

/-- Non-vacuity separation under `Profile.execCut`: whenever `PolynomiallyBounded outLen` and
`∃ᶠ κ in Filter.atTop, 1 ≤ outLen κ`, memoized `localROProto outLen` does not emulate stateless
`localUncachedROProto outLen` between their matched `Profile.execCut` profiles (the `2`-query
strict-PPT `HasPolyRequestCost` environment `roSameKeyEnv` achieves advantage
`1 - (2⁻¹) ^ outLen κ ≥ 1 / 2` against every simulator `S`). -/
theorem not_emulatesOn_execCut_localRO_uncachedRO {outLen : ℕ → ℕ}
    (hout : PolynomiallyBounded outLen) (hpos : ∃ᶠ κ in Filter.atTop, 1 ≤ outLen κ) :
    let ctl := WordPort.sum localROPartyPort roUnitNetPort
    ¬ Computational.EmulatesOn localROPartyPort ctl
      (localROExecCutSource outLen ctl)
      (Computational.Profile.execCut localROPartyPort roUnitNetPort ctl
        (localUncachedROProto outLen))
      (localROProto outLen) (localUncachedROProto outLen) := by
  intro ctl hEm
  obtain ⟨S, w⟩ := hEm (dummyAdversary 1 _ _) ⟨Adversary.isPPT_dummyAdversary 1 ctl, trivial⟩
  have hneg := w.close ∅ roSameKeyEnv
    (localROExecCutSource_tests_of_cost hout ctl (Adversary.isPPT_dummyAdversary 1 ctl) ∅
      roSameKeyEnv_isPPT roSameKeyEnv_hasPolyRequestCost)
    (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn
  obtain ⟨κ₀, hκ₀⟩ := (negligible_iff _).mp hneg 0 (1 / 2 : ℝ≥0) (by norm_num)
  obtain ⟨κ, hκge, hκpos⟩ := Filter.frequently_atTop.mp hpos κ₀
  have hlt := hκ₀ κ hκge
  rw [pow_zero, one_mul] at hlt
  have hpow : (2⁻¹ : ℝ≥0) ^ outLen κ ≤ 1 / 2 := by
    simpa only [pow_one, one_div] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num) hκpos
  have hge : (1 / 2 : ℝ≥0) ≤ 1 - (2⁻¹ : ℝ≥0) ^ outLen κ :=
    (eq_tsub_of_add_eq (by norm_num) : (1 / 2 : ℝ≥0) = 1 - 1 / 2).trans_le
      (tsub_le_tsub_left hpow 1)
  have heq : Game.advantage
      (Computational.sampled (exec (localROProto outLen) (dummyAdversary 1 _ _) ∅ roSameKeyEnv)
        (fun _ => pure []) κ)
      (Computational.sampled (exec (localUncachedROProto outLen) S ∅ roSameKeyEnv)
        (fun _ => pure []) κ) = 1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact advantage_localRO_uncachedRO_roSameKeyEnv_eq outLen S κ []
  exact not_lt_of_ge hge (heq ▸ hlt)

end Cslib.Crypto.Protocols.UC
