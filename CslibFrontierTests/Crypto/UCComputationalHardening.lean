/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHComAndExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfBC
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfHCom2ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfDolevStrongBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Tests for computational UC execution hardening and profile cuts

Strict private `module` client (0 public declarations) exercising:

1. **Concrete echo-doubling separation witness:** `echoIdeal` is `Protocol.IsPPT`,
   `echoDoublingSim` is `Adversary.IsPPT` with `PUnit` state and globally bounded `Unit` replies,
   `singlePingEnv` is `Environment.IsPPT`, and `AdversaryCap` holds globally—so `echoDoublingSim`
   passes unconstrained `Profile.all` (and even `(Profile.all _).withAdversaryCap`). Yet
   `not_protocolCap_echoDoublingSim` and `not_execCut_echoDoublingSim` prove that no computable
   `ProtocolCap` (hence no `Profile.execCut`) admits `echoDoublingSim` against `echoIdeal`,
   because its `κ + 1` doubling loop reaches reply length `2 ^ (κ + 1) + 1`. By contrast, the
   benign `constPingSim` satisfies `ExecCap`, targeting `Profile.execCut` and certifying that the
   output law of untruncated `exec echoIdeal constPingSim ∅ singlePingEnv` is realized by one
   strict-PPT machine via `Witness.isPPT_ideal_exec`.
2. **Non-degenerate relaying witness (`Profile.execCut` & `ReplyCap.of_global`):**
   against globally reply-bounded `bitEchoProto` and non-constant environment `auxBitEnv` (which
   relays `z.headD false` through the adversary to party `0`, producing `[true] ↦ true` and
   `[false] ↦ false`), distinct simulator `loggingBoolSim ≠ idBoolAdv` targets `Profile.execCut`
   via `ReplyCap.of_global` and certifies `IsPPT encBool` via `Witness.isPPT_ideal_exec`.
3. **Profile monotonicity, asymmetric transitivity, and dummy lifting:** exercises `Profile.all`,
   `.andTester`, `.withAdversaryCap`, `.execCut`, `EmulatesOn.mono` / `Witness.mono`, and
   `Witness.of_dummy`.
4. **Execution-capped malicious GMW (`MaliciousGMWWordOfHCom2ExecCut`):** for Boolean circuits with
   `n = 2` and `n = 3` parties, emulation of `fsfe` into `maliciousGMWAuthExecCutTarget`, and an
   interactive environment at `n = 3` whose untruncated ideal and real executions have strict-PPT
   output laws for every corruption set. The control-word doubling adversary `doublingAdv` with
   `feedbackEnv` separates the uncapped `maliciousGMWAuthTarget` from the execution-capped target.
5. **Two-party committed multiplication and authenticated GMW over bit OT alone
   (`HComMulWordOfBitOT` and `AuthGMW2WordOfBitOT`):** exercises strict-PPT certificates, steady
   simulators, concrete and asymptotic emulation (for both word-state and abstract functionalities),
   error negligibility, non-trivial `(0, 1)` error witnesses, call-budget separation at `C = {1}`,
   and exact/call-free bounds across all four static corruption sets `∅`, `{0}`, `{1}`, `{0, 1}`.
6. **Execution-capped two-party authenticated GMW over bit OT alone
   (`AuthGMW2WordOfBitOTExecCut`):** positive non-vacuity across all four static corruption sets
   `C ∈ {∅, {0}, {1}, {0, 1}}` at `cap κ = κ + 2` with an interactive poly-cost environment,
   polymorphic control-port `EmulatesOn` at both `cap κ = κ + 2` and `cap = fun _ => 0` (plus
   explicit `C = {1}` closure at `cap = fun _ => 0`), unconstrained super-polynomial
   `cap κ = 2 ^ (2 ^ κ)` checks for the re-exported cap-independent ideal bounds, minimal-hypothesis
   real-side `ExecCap` and ideal/real closed `IsPPT encBool` checks without
   `SteadyAdversaryAdmissible` (both parametric and on a concrete reply-stashing non-steady
   adversary `stashAdv`), and negative echo-doubling separation reusing `doublingAdv` and
   `feedbackEnv` (`¬ AdversaryCap`, `¬ ExecCap`, and `¬ Nonempty (Witness ...)` into
   `authGMWExecCutTarget` vs. uncapped `authGMW2Target`).
7. **Explicit-broadcast `n`-party malicious GMW (`MaliciousGMWWordOfBC`):** positive non-vacuity
   across `n = 1` (single-party exactness and identically zero concrete error) and `n = 3` (on
   `andOrCircuit₃` with slot-`0` `fMultiBCWord` and `.recv` activations) for arbitrary static
   corruption sets `Cset`, `n = 0` / `Cset = ∅` / `Cset = Finset.univ` sharp boundary checks and
   strictly positive `n = 2` error, polymorphic control-port concrete and asymptotic `EmulatesOn`
   for arbitrary `(n, wIn, wOut, C)`, a genuinely `(κ, z)`-scaling environment `bcScalingMsgEnv`
   (proved unbounded by any constant request cost in either `κ` or `z`) paired with the non-steady
   reply-stashing adversary `stashAdv` exercising real-side `ExecCap` and closed ideal/real `IsPPT`
   laws without `SteadyAdversaryAdmissible`, and `#10521` echo-doubling separation at `n = 3` and
   `n = 1`.
8. **Execution-capped two-party authenticated GMW over `(fHComAndWord, fMulOTWord)`
   (`AuthGMW2WordOfHComAndExecCut`):** positive non-vacuity across all four static corruption sets
   `C ∈ {∅, {0}, {1}, {0, 1}}` at `cap κ = κ + 2`, polymorphic control-port `EmulatesOn` at both
   `cap κ = κ + 2` and `cap = fun _ => 0` (plus exact equality at `∅` and `{0, 1}` and concrete
   `(0, 1)` error witness), super-polynomial `2 ^ κ` and doubly exponential `2 ^ (2 ^ κ)` checks
   (with non-negligibility of the statistical error at `2 ^ κ`), a genuinely `(κ, z)`-scaling
   environment paired with non-steady `stashAdv` exercising real-side `ExecCap` and closed ideal
   and real `IsPPT` laws without `SteadyAdversaryAdmissible`, and `#10521` echo-doubling separation
   (plus positive pairing of `doublingAdv` with the scaling poly-cost environment).
9. **Execution-capped passive-OT two-party GMW (`GMW2PC.{Ports,Certificates,ExecCut}`):** exercises
   all 40 new public declarations on concrete AND (`andCircuit`), 4-gate De Morgan XOR
   (`gmwXorCircuit₂`), and 0-gate wire-only (`gmwIdCircuit₂`, `WordPort.multiNet 0`) circuits
   across all four static corruption sets `∅`, `{0}`, `{1}`, `{0, 1}`, including binary port
   round-trips and linear reply bounds, a `(κ, z)`-scaling honest AND evaluation environment
   (`gmwHonestAndEnv`, proved unbounded in both `κ` and `z.length`), zero-error `RuntimeBudget`
   concrete emulation with `bitOTUnaryDraw`, a non-steady adversary `gmwStateLoopAdv` (violating
   `AdversaryRequestCostBounded` and hence `SteadyAdversaryAdmissible` via `sends`) paired with
   `bcScalingMsgEnv 2` under an arbitrary non-computably-presented `PolyBounded` request-cost bound,
   `#10521` echo-doubling separation (reusing `doublingAdv` and `feedbackEnv`), and active-OT
   refutations of `EmulatesOn`, `ConcreteEmulates` (for `ε < 1`), and `BoundedEmulation` for
   `gmwFotProtocol andCircuit` at `C = {0}` via `maliciousAndEnv`.
10. **Multi-round reactive SFE functionality, layout, and `fAuthGMWWord`-hybrid protocol
    (`ReactiveSFE.{Functionality,Layout,Hybrid}`):** exercises all 79 public declarations (plus the
    8 shared helpers extracted into `AuthGMW.PolyTime` and `PPT.SteadyComposition`) across a
    stateful 2-party AND-latch (`rsfeLatchCircuit`), a `κ`-growing output-width family
    (`wOut κ = κ + 1`, `maxRounds κ = κ + 2`), an exponential round-count schedule
    (`maxRounds κ = 2 ^ κ`, strictly outside `PolynomiallyBounded`), a stateless `wState = 0`
    circuit, and `n = 0` / `maxRounds = 0` boundaries. Includes separations for hidden-state carry
    across rounds, unreachable invalid-state mismatch, corruption-gated abort (`∅` vs. `{0}` with
    delivered-output persistence and out-of-range `none`), prefix gating and write-once
    non-locking rejection, hidden next-state wire non-opening, malformed raw `CircuitCode`
    self-reference, `wState = 0` cross-round `ReactiveWireDeps` chaining, `reactiveSFEHybrid`
    composition over `authGMW2WordProtocolOfBitOT`, `#10521` echo-doubling rejection vs. positive
    `ExecCap` and closed `IsPPT encBool` execution, global-vs-reachable `fReactiveSFE` reply bounds,
    and `¬ Machine.IsReplyBounded` for `reactiveSFEHybrid` at `wOut κ = 2 ^ κ`. Also includes
    focused boundary, non-vacuity, and separation witnesses for `ReactiveSFE.{Simulator,SimPPT,
    Coupling,CouplingBackdoor,SimStep,Simulation,Realize,OfBitOT}`: lazy-sync dummy-input and
    malformed-state normalization, `reactiveSFESim` global reply bound at `wOut κ = 2 ^ κ`, 2-round
    `ReactiveSFEInv` state carryover and wrong-transition sharpness, `Cset = {0}` zero-barrier
    extraction / corrupt-vs-honest partial opening / abort gating, `maxRounds κ = 2 ^ κ` closed
    `IsPPT` execution, `n = 0` / `n = 1` / `maxRounds = 0` / `wState = 0` / `Finset.univ` / `{0}`
    vs. `{1}` call-budget boundaries, and `#10521` echo-doubling separations for both composed
    simulators.
    Also covers `ReactiveSFE.OfDolevStrongBitOT`: `rsfeGrowFamily` + `rsfeProbeEnv` across all
    three profiles (`Source`, `CallSource`, `ExecCutSource`) with call-budget sharpness, `n = 3,
    t = 1` non-downward-closed `{1}` vs. above-threshold `{0, 1}` rejection, concrete `(0, 1)` error
    witness, `n = 0` / `n = 1` exact boundaries, broken-protocol refutation against `fReactiveSFE`,
    and `#10521` downward-closed `Source` vs. `ExecCutSource` echo-doubling separation.
-/

set_option linter.privateModule false

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

namespace CslibFrontierTests.Crypto.UCComputationalHardening

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
  Cslib.Probability Turing.MultiTapeTM

/-! ### Shared word ports -/

private def msgPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def unitPort : WordPort Unit Unit :=
  ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def boolPort : WordPort Bool Bool :=
  ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def echoPartyPort : WordPort (Fin 2 × List Bool) (Option (List Bool)) :=
  WordPort.party msgPort

private def echoNetPort :
    WordPort (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)) :=
  WordPort.sum echoPartyPort msgPort

private def bitPartyPort : WordPort (Fin 2 × Bool) (Option Bool) :=
  WordPort.party boolPort

private def bitNetPort : WordPort (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort unitPort

/-! ### 1. Concrete echo-doubling separation witness vs. `ExecCap` / `Profile.execCut` -/

/-- Minimal echoing protocol abstracting unbounded-echo functionalities: party inputs echo
`some w` and network queries echo `w`. -/
private def echoIdeal : Protocol 2 (List Bool) (List Bool) (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl (_, w), _ => pure (some w, PUnit.unit)
      | .inr w, _ => pure (w, PUnit.unit) }

private theorem echoIdeal_isPPT : echoIdeal.IsPPT echoPartyPort msgPort := by
  let iP := WordInterface.protocol echoPartyPort msgPort
  let EIn := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
  have hw : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.2) EIn encBits := by
    unfold EIn encHandlerCall; fun_prop
  have hrepL : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
        echoPartyPort.reply (some (echoPartyPort.queryDecoder.decode x.2.1.2).2)) EIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encOption encBits) (encOut := encBits)
      (f := echoPartyPort.reply) (fun _ => rfl)).comp
      ((ComputableInPolyTime.optionSome encBits).comp
        (((ComputableInPolyTime.snd (encFinEnum (Fin 2)) encBits).comp
          echoPartyPort.queryDecoder.computableInPolyTime).comp hw))
  have htag : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.1)
      EIn (encFinite iP.Channel) := by unfold EIn encHandlerCall; fun_prop
  let branch : iP.Channel → PPTParam 2 × (iP.Channel × List Bool) × List Bool →
      FunctionOracleComp WordInterface.empty.Channel (List Bool × List Bool)
    | .inl (), x => pure (echoPartyPort.reply (some (echoPartyPort.queryDecoder.decode x.2.1.2).2),
        [])
    | .inr (), x => pure (x.2.1.2, [])
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (IsOraclePPTOn.finite_cases (branch := branch) htag fun
      | .inl () => (hrepL.prod (ComputableInPolyTime.const [])).isPPTOn.isOraclePPTOn
      | .inr () => (hw.prod (ComputableInPolyTime.const [])).isPPTOn.isOraclePPTOn).congr
        fun x _ _ _ => by
          rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, sw⟩ <;>
            simp only [branch, wordHandle, echoIdeal, punitWordCodec, WordInterface.protocol,
              WordInterface.sum, WordInterface.net, msgPort, Decoder.bits, encBits_apply,
              StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, map_pure] <;> rfl
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

/-- Extract a network-channel echo payload from a routed reply. -/
private def extractNetEcho : RoutedNetR (List Bool) (List Bool) → List Bool
  | .inr w => w
  | .inl _ => []

private theorem extractNetEcho_decode (u : List Bool) :
    extractNetEcho (echoNetPort.replyDecoder.decode u) = if u.headD false then u.tail else [] := by
  cases u with
  | nil => rfl
  | cons b t => cases b <;> rfl

/-- Zero-state (`PUnit`), constant-reply (`Unit`) simulator that executes `κ + 1` sequential
echo-doubling rounds `w ↦ w ++ w` against the ideal network port. -/
private def echoDoublingSim :
    ExecAdversary 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
  fun κ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ _ := do
        let _ ← OracleComp.iterate (κ + 1)
          (fun w => extractNetEcho <$>
            ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (List Bool) (List Bool))
              (RoutedNetR (List Bool) (List Bool))) (.inr (w ++ w))) [true]
        return ((), PUnit.unit) }

private theorem echoDoublingSim_step_ppt :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits) encBits
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        (fun u : List Bool => if u.headD false then u.tail else []) <$>
          (List.take pair.1.1.replyBound <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), true :: (pair.2 ++ pair.2)))) := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        pair.1.1.replyBound) (encProd EArg encBits) encUnary := by
    unfold EArg encHandlerCall; fun_prop
  have hq : ComputableInPolyTime
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        true :: (pair.2 ++ pair.2)) (encProd EArg encBits) encBits :=
    ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.snd _ _))
  have hpost : ComputableInPolyTime (fun u : List Bool => if u.headD false then u.tail else [])
      encBits encBits :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)
      ComputableInPolyTime.bitsTail (ComputableInPolyTime.const [])
  exact (IsOraclePPTOn.query_take () hq hlim).map hpost

private theorem echoDoublingSim_isPPT : echoDoublingSim.IsPPT echoNetPort unitPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hcnt : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.secParam + 1) EArg encUnary := by unfold EArg encHandlerCall; fun_prop
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.replyBound) EArg encUnary := by unfold EArg encHandlerCall; fun_prop
  let stepFn (a : PPTParam 2 × (Unit × List Bool) × List Bool) (w : List Bool) :
      FunctionOracleComp Unit (List Bool) :=
    (fun u : List Bool => if u.headD false then u.tail else []) <$>
      (List.take a.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), true :: (w ++ w)))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (input := EArg)
    (stateEncoding := encBits) (step := stepFn) hcnt (ComputableInPolyTime.const [true])
    echoDoublingSim_step_ppt
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun a _ next hnext => by
      dsimp only [stepFn] at hnext
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
      have htk := List.length_take_le a.1.replyBound w
      simp only [encBits_apply]; split_ifs
      · simp only [List.length_tail]; omega
      · simp only [List.length_nil]; omega)
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (hloop.map (ComputableInPolyTime.const (unitPort.reply (), []))).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        dsimp only [wordHandle, echoDoublingSim, punitWordCodec, StateT.run,
          ProbOracleComp.lowerWith]
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_bind, map_pure,
          map_eq_bind_pure_comp, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
          OracleComp.interpret_iterate]
        refine congrArg (fun p => p >>= _)
          (congrArg (fun step => OracleComp.iterate (x.1.secParam + 1) step [true])
            (funext fun w => ?_))
        dsimp only [stepFn]
        rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
          ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Functor.map_map]
        dsimp only [WordInterface.lowerQuery, WordInterface.net]
        rw [Functor.map_map]
        refine congrArg (fun f => f <$> _)
          (funext fun u => (extractNetEcho_decode (List.take x.1.replyBound u)).symm))
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

private theorem echoDoublingSim_isReplyBounded :
    Machine.IsReplyBounded echoDoublingSim (WordInterface.net echoNetPort)
      (WordInterface.net unitPort) :=
  ⟨fun _ => (unitPort.reply ()).length, PolyBounded.const _, fun _ _ _ _ _ => le_rfl⟩

/-- Single-query environment that pings the adversary once on `unitPort` and outputs `true`. -/
private def singlePingEnv : Environment 2 (List Bool) (List Bool) Unit Unit :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool) Unit Unit)
      (Sum.inr ())
    return true

private theorem singlePingEnv_isPPT : singlePingEnv.IsPPT echoPartyPort unitPort := by
  let iE := WordInterface.exec echoPartyPort unitPort
  have hq := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
    (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits) (unitPort.query ()))
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
  refine (hq.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true)).congr
    fun e _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      rw [Functor.map_map, map_eq_bind_pure_comp]
      simp only [singlePingEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inr, Sum.elim_inr,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rfl)

private theorem singlePingEnv_adversaryCap :
    AdversaryCap echoPartyPort echoNetPort unitPort echoDoublingSim ∅ singlePingEnv :=
  ReplyCap.of_global singlePingEnv ∅
    (echoDoublingSim_isReplyBounded.liftRight (iL := WordInterface.net echoPartyPort))

private theorem iter_double_length (k : ℕ) (w : List Bool) :
    (Nat.iterate (fun u => u ++ u) k w).length = 2 ^ k * w.length := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih (w ++ w), List.length_append, pow_succ]; ring

private theorem repliesFitOn_query_inv {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle (ProbOracleComp.query q >>= cont) s0 s) :
    (∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
      (iE.reply q x.1.1).length ≤ L) ∧
    (∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
      RepliesFitOn m iI iE b L oracle (cont x.1.1) x.1.2 x.2) := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at h
  cases h with
  | pure _ _ _ => cases hp
  | coin _ => cases hp
  | query fits next =>
    cases hp
    exact ⟨fits, next⟩

private theorem repliesFitOn_echoIter (κ L k : ℕ) (w : List Bool)
    {α : Type} (cont : List Bool → ProbOracleComp
      (execSpec 2 (List Bool) (List Bool) (RoutedNetQ 2 (List Bool) (List Bool))
        (RoutedNetR (List Bool) (List Bool))) α)
    (hfit : RepliesFitOn (corruptRouter ∅ (echoIdeal κ ∅)) WordInterface.empty
      (WordInterface.exec echoPartyPort echoNetPort) 0 L (fun q => q.1.elim)
      (OracleComp.iterate k (fun u => extractNetEcho <$>
        ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool)
          (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)))
          (Sum.inr (Sum.inr (u ++ u)))) w >>= cont) PUnit.unit PUnit.unit) :
    (0 < k → 2 ^ k * w.length + 1 ≤ L) ∧
      RepliesFitOn (corruptRouter ∅ (echoIdeal κ ∅)) WordInterface.empty
        (WordInterface.exec echoPartyPort echoNetPort) 0 L (fun q => q.1.elim)
        (cont (Nat.iterate (fun u => u ++ u) k w)) PUnit.unit PUnit.unit := by
  induction k generalizing cont with
  | zero =>
    rw [OracleComp.iterate_zero, pure_bind] at hfit
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), hfit⟩
  | succ k ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    have hstep := (ih (fun u => (extractNetEcho <$> ProbOracleComp.query
      (spec := execSpec 2 (List Bool) (List Bool) (RoutedNetQ 2 (List Bool) (List Bool))
        (RoutedNetR (List Bool) (List Bool))) (Sum.inr (Sum.inr (u ++ u)))) >>= cont) hfit).2
    rw [bind_map_left] at hstep
    let wₖ := Nat.iterate (fun u => u ++ u) k w
    obtain ⟨fits, next⟩ := repliesFitOn_query_inv hstep
    have hmem : ((Sum.inr (wₖ ++ wₖ), PUnit.unit), PUnit.unit) ∈
        (ProbOracleComp.runWith (fun q => q.1.elim)
          (ProbOracleComp.lowerWith WordInterface.empty 0
            (((corruptRouter ∅ (echoIdeal κ ∅)).handle (Sum.inr (Sum.inr (wₖ ++ wₖ)))).run
              PUnit.unit)) PUnit.unit).support := by
      rw [runWith_lowerWith_empty]
      have hEq : (((corruptRouter ∅ (echoIdeal κ ∅)).handle (Sum.inr (Sum.inr (wₖ ++ wₖ)))).run
          PUnit.unit) = pure (Sum.inr (wₖ ++ wₖ), PUnit.unit) := rfl
      rw [hEq]
      exact (PMF.mem_support_map_iff _ _ _).mpr
        ⟨(Sum.inr (wₖ ++ wₖ), PUnit.unit), Machine.mem_support_closeEval_pure.mpr rfl, rfl⟩
    have hlen := fits _ hmem
    change (true :: (wₖ ++ wₖ)).length ≤ L at hlen
    simp only [List.length_cons, List.length_append, wₖ, iter_double_length] at hlen
    refine ⟨fun _ => ?_, ?_⟩
    · have h2 : 2 ^ (k + 1) * w.length = 2 ^ k * w.length + 2 ^ k * w.length := by ring
      omega
    · simpa only [extractNetEcho, Function.iterate_succ_apply'] using next _ hmem

/-- Untruncated-execution separation witness: even though `echoIdeal` is `Protocol.IsPPT`,
`echoDoublingSim` is `Adversary.IsPPT` with `PUnit` state and globally bounded `Unit` replies,
`singlePingEnv` is `Environment.IsPPT`, and `AdversaryCap` holds globally, no polynomial-time
computable `ProtocolCap` exists for `(echoIdeal, echoDoublingSim, singlePingEnv)`. -/
private theorem not_protocolCap_echoDoublingSim :
    ¬ ProtocolCap echoPartyPort msgPort echoIdeal echoDoublingSim ∅ singlePingEnv := by
  rintro ⟨cap, hcap, hreach⟩
  obtain ⟨c, d, hcd⟩ := hcap.polyBounded_length.exists_le
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits :=
      ComputableInPolyTime.const []
    fun_prop
  obtain ⟨cp, dp, hcp⟩ := hp.polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow ((c * (cp + 1 + 1) ^ d : ℕ) : ℝ) (dp * d)
      (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) < 2 ^ κ := by
    exact_mod_cast hκR κ le_rfl
  let e : EnvParam := ⟨κ, 0, []⟩
  have hcap_le : cap e ≤ c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) := by
    have h1 : (encEnvParam e).length ≤ cp * (κ + 1) ^ dp := by
      simpa only [encUnary_apply, List.length_replicate] using hcp κ
    have h2 : (encEnvParam e).length + 1 ≤ (cp + 1 + 1) * (κ + 1) ^ dp := by
      have hpow := Nat.one_le_pow dp (κ + 1) (Nat.succ_pos κ)
      calc (encEnvParam e).length + 1 ≤ cp * (κ + 1) ^ dp + (κ + 1) ^ dp :=
          Nat.add_le_add h1 hpow
        _ ≤ (cp + 1 + 1) * (κ + 1) ^ dp := by simp only [Nat.add_mul, one_mul]; omega
    have h3 : cap e ≤ c * ((encEnvParam e).length + 1) ^ d := by
      simpa only [encUnary_apply, List.length_replicate] using hcd e
    calc cap e ≤ c * ((cp + 1 + 1) * (κ + 1) ^ dp) ^ d :=
        h3.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d))
      _ = c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hfit := hreach e PUnit (fun q => q.1.elim) PUnit.unit PUnit.unit
    ((PMF.mem_support_pure_iff (PUnit.unit : ((corruptRouter ∅ (echoIdeal κ ∅)).State))
      PUnit.unit).mpr rfl)
  have habs : absorbAdversary ∅ echoDoublingSim singlePingEnv κ [] =
      OracleComp.iterate (κ + 1) (fun u => extractNetEcho <$>
        ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool)
          (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)))
          (Sum.inr (Sum.inr (u ++ u)))) [true] >>= fun _ => pure true := by
    simp only [absorbAdversary, Machine.link, singlePingEnv, echoDoublingSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_bind,
      map_bind, map_pure, bind_assoc]
    rw [Machine.liftRightProgram, OracleComp.interpret_iterate]
    refine congrArg (fun p => p >>= _)
      (congrArg (fun step => OracleComp.iterate (κ + 1) step [true]) (funext fun u => ?_))
    rw [OracleComp.interpret_map, ← Machine.liftRightProgram, Machine.liftRightProgram_query]
  rw [habs] at hfit
  have hpow := (repliesFitOn_echoIter κ (cap e) (κ + 1) [true] (fun _ => pure true) hfit).1
    (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hpow
  omega

/-- Hardened `Profile.execCut` rejects `echoDoublingSim` on `singlePingEnv`. -/
private theorem not_execCut_echoDoublingSim :
    ¬ (Profile.execCut echoPartyPort msgPort unitPort echoIdeal).Tests echoPartyPort unitPort
      echoDoublingSim ∅ singlePingEnv :=
  fun h => not_protocolCap_echoDoublingSim
    ((Profile.tests_execCut_iff echoPartyPort msgPort unitPort echoIdeal echoDoublingSim ∅
      singlePingEnv).mp h).2.2

/-- Unconstrained `Profile.all` (even with `withAdversaryCap`) admits `echoDoublingSim`, whereas
hardened `Profile.execCut` rejects it. -/
example :
    ((Profile.all echoNetPort).withAdversaryCap echoPartyPort unitPort).Eligible unitPort
      echoDoublingSim ∧
    ((Profile.all echoNetPort).withAdversaryCap echoPartyPort unitPort).Tests echoPartyPort
      unitPort echoDoublingSim ∅ singlePingEnv ∧
    ¬ (Profile.execCut echoPartyPort msgPort unitPort echoIdeal).Tests echoPartyPort unitPort
      echoDoublingSim ∅ singlePingEnv :=
  ⟨(Profile.eligible_all_iff echoNetPort unitPort echoDoublingSim).mpr echoDoublingSim_isPPT,
   ⟨singlePingEnv_isPPT, trivial, singlePingEnv_adversaryCap⟩,
   not_execCut_echoDoublingSim⟩

/-- Benign single-query simulator sending `[]` once on `echoNetPort` (contrast with
`echoDoublingSim`). -/
private def constPingSim :
    ExecAdversary 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ _ := do
        let _ ← ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (List Bool) (List Bool))
          (RoutedNetR (List Bool) (List Bool))) (.inr [])
        return ((), PUnit.unit) }

private theorem constPingSim_isPPT : constPingSim.IsPPT echoNetPort unitPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) EArg encUnary := by
    unfold EArg encHandlerCall; fun_prop
  have hq := IsOraclePPTOn.query_take (input := EArg) ()
    (ComputableInPolyTime.const (echoNetPort.query (.inr []))) hlim
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (hq.map (ComputableInPolyTime.const (unitPort.reply (), []))).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        rw [Functor.map_map, map_eq_bind_pure_comp]
        simp only [wordHandle, constPingSim, punitWordCodec, WordInterface.net, StateT.run,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        exact ((map_bind (m := FunctionOracleComp Unit) _ _ _).trans
          (bind_congr fun _ => map_pure (f := FunctionOracleComp Unit) _ _)).symm)
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

private theorem constPingSim_execCap :
    ExecCap echoPartyPort msgPort unitPort echoIdeal constPingSim ∅ singlePingEnv := by
  refine ⟨ReplyCap.of_global singlePingEnv ∅
      (Machine.IsReplyBounded.liftRight (iL := WordInterface.net echoPartyPort)
        ⟨fun _ => (unitPort.reply ()).length, PolyBounded.const _, fun _ _ _ _ _ => le_rfl⟩),
    fun _ => 1, ComputableInPolyTime.const 1, fun e _ o sO s0 _ => ?_⟩
  have habs : absorbAdversary ∅ constPingSim singlePingEnv e.secParam e.aux =
      ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool)
        (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)))
        (Sum.inr (Sum.inr [])) >>= fun _ => pure true := by
    simp only [absorbAdversary, Machine.link, singlePingEnv, constPingSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, Machine.liftRightProgram_pure, map_bind, map_pure,
      bind_assoc]
  rw [habs]
  refine RepliesFitOn.query_of_run_eq_pure (Sum.inr (Sum.inr [])) s0 PUnit.unit rfl ?_
    (.pure _ _ _)
  change (true :: ([] : List Bool)).length ≤ 1
  simp only [List.length_cons, List.length_nil, le_refl]

/-- Positive `Profile.execCut` + `Witness.isPPT_ideal_exec`: a witness for `constPingSim`
targeting `Profile.execCut` certifies that the output law of untruncated
`exec echoIdeal constPingSim ∅ singlePingEnv` is realized by one strict-PPT machine. -/
example :
    IsPPT encBool (fun κ z => exec echoIdeal constPingSim ∅ singlePingEnv κ z) := by
  let p := (Profile.all echoNetPort).andTester (fun _ C Z => C = ∅ ∧ Z = singlePingEnv)
  have hw : Witness echoPartyPort unitPort p
      (Profile.execCut echoPartyPort msgPort unitPort echoIdeal) echoIdeal echoIdeal
      constPingSim constPingSim :=
    ⟨(Profile.eligible_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim).mpr
        constPingSim_isPPT,
     fun C Z hz => by
       obtain ⟨rfl, rfl⟩ := hz.2.2
       exact (Profile.tests_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim ∅
         singlePingEnv).mpr ⟨hz.1, constPingSim_execCap⟩,
     fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  exact hw.isPPT_ideal_exec rfl (fun hT => hT.2)
    (WordPort.computable_partyIndex msgPort) echoIdeal_isPPT
    ⟨singlePingEnv_isPPT, trivial, rfl, rfl⟩

/-! ### 2. Non-degenerate relaying witness (`Profile.execCut` & `ReplyCap.of_global`) -/

/-- Globally reply-bounded protocol echoing one bit per party input. -/
private def bitEchoProto : Protocol 2 Bool Bool Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl (_, b), _ => pure (some b, PUnit.unit)
      | .inr (), _ => pure ((), PUnit.unit) }

private theorem bitEchoProto_isPPT : bitEchoProto.IsPPT bitPartyPort unitPort := by
  let iP := WordInterface.protocol bitPartyPort unitPort
  let EIn := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
  have hw : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.2) EIn encBits := by
    unfold EIn encHandlerCall; fun_prop
  have hrepL : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
        bitPartyPort.reply (some (bitPartyPort.queryDecoder.decode x.2.1.2).2)) EIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encOption encBool) (encOut := encBits)
      (f := bitPartyPort.reply) (fun _ => rfl)).comp
      ((ComputableInPolyTime.optionSome encBool).comp
        (((ComputableInPolyTime.snd (encFinEnum (Fin 2)) encBool).comp
          bitPartyPort.queryDecoder.computableInPolyTime).comp hw))
  have htag : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.1)
      EIn (encFinite iP.Channel) := by unfold EIn encHandlerCall; fun_prop
  let branch : iP.Channel → PPTParam 2 × (iP.Channel × List Bool) × List Bool →
      FunctionOracleComp WordInterface.empty.Channel (List Bool × List Bool)
    | .inl (), x => pure (bitPartyPort.reply (some (bitPartyPort.queryDecoder.decode x.2.1.2).2),
        [])
    | .inr (), _ => pure (unitPort.reply (), [])
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (IsOraclePPTOn.finite_cases (branch := branch) htag fun
      | .inl () => (hrepL.prod (ComputableInPolyTime.const [])).isPPTOn.isOraclePPTOn
      | .inr () => (ComputableInPolyTime.const (unitPort.reply (), [])).isPPTOn.isOraclePPTOn
      ).congr fun x _ _ _ => by
        rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, sw⟩ <;>
          simp only [branch, wordHandle, bitEchoProto, punitWordCodec, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith,
            ProbOracleComp.simulate_pure, map_pure] <;> rfl
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

private theorem bitEchoProto_isReplyBounded :
    Machine.IsReplyBounded bitEchoProto WordInterface.empty
      (WordInterface.protocol bitPartyPort unitPort) :=
  ⟨fun _ => 2, PolyBounded.const 2, fun _ q _ x hx => by
    rcases q with ⟨_, b⟩ | ⟨⟩
    · simp only [bitEchoProto, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      change (bitPartyPort.reply (some b)).length ≤ 2
      dsimp only [bitPartyPort, WordPort.party, boolPort]
      cases b <;> decide
    · simp only [bitEchoProto, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      change (unitPort.reply ()).length ≤ 2
      dsimp only [unitPort]; decide⟩

/-- Passive bit-relaying adversary (always returns `b`, keeping state `false`). -/
private def idBoolAdv : ExecAdversary 2 Bool Bool Unit Unit Bool Bool := fun _ _ =>
  { State := Bool, init := pure false, handle b s := pure (b, s) }

/-- Distinct bit-relaying simulator: returns `b` on its first activation (matching `idBoolAdv`
on single-query `auxBitEnv`), flips subsequent calls (`if s then !b else b`), and latches state
to `true`. -/
private def loggingBoolSim : ExecAdversary 2 Bool Bool Unit Unit Bool Bool := fun _ _ =>
  { State := Bool, init := pure false, handle b s := pure (if s then !b else b, true) }

private theorem loggingBoolSim_ne_idBoolAdv : loggingBoolSim ≠ idBoolAdv := by
  let Z₂ : Environment 2 Bool Bool Bool Bool := fun _ _ => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool) (Sum.inr true)
    ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool) (Sum.inr true)
  have hlog : exec bitEchoProto loggingBoolSim ∅ Z₂ 0 [] = pure false := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary]
    simp only [absorbAdversary, Machine.run, Machine.link, Z₂, loggingBoolSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_pure,
      map_pure, ↓reduceIte, Bool.not_true, Machine.closeProgram_pure,
      corruptRouter, bitEchoProto]
  have hid : exec bitEchoProto idBoolAdv ∅ Z₂ 0 [] = pure true := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary]
    simp only [absorbAdversary, Machine.run, Machine.link, Z₂, idBoolAdv, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_pure,
      map_pure, Machine.closeProgram_pure, corruptRouter, bitEchoProto]
  intro h
  have h1 := congrArg (fun A => (exec bitEchoProto A ∅ Z₂ 0 []).eval true) h
  rw [hlog, hid] at h1
  simp only [ProbComp.eval_pure, PMF.pure_apply_self, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte, zero_ne_one] at h1

private theorem loggingBoolSim_isPPT : loggingBoolSim.IsPPT bitNetPort boolPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hb : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      Decoder.bool.decode x.2.1.2) EArg encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold EArg encHandlerCall; fun_prop)
  have hs : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      Decoder.bool.decode x.2.2) EArg encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold EArg encHandlerCall; fun_prop)
  have hrep : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      boolPort.reply (if Decoder.bool.decode x.2.2 then !(Decoder.bool.decode x.2.1.2)
        else Decoder.bool.decode x.2.1.2)) EArg encBits :=
    (ComputableInPolyTime.ite hs (ComputableInPolyTime.bool_not.comp hb) hb).encoding_comp
  have hnext : ComputableInPolyTime (fun _ : PPTParam 2 × (Unit × List Bool) × List Bool =>
      encBool true) EArg encBits :=
    ComputableInPolyTime.const (encBool true)
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    handle := (hrep.prod hnext).isPPTOn.isOraclePPTOn.congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [wordHandle, loggingBoolSim, WordInterface.net, boolPort, StateT.run,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.sample_pure]
        exact (map_pure _ _).symm)
    normalize := (Decoder.bool.computableInPolyTime.comp
      (ComputableInPolyTime.snd _ _)).encoding_comp
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl _ }⟩

private theorem loggingBoolSim_isReplyBounded :
    Machine.IsReplyBounded loggingBoolSim (WordInterface.net bitNetPort)
      (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ b s x hx => by
    let s' : Bool := s
    simp only [loggingBoolSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    change (boolPort.reply (if s' then !b else b)).length ≤ 1
    dsimp only [boolPort]; cases s' <;> cases b <;> decide⟩

/-- Non-constant environment relaying `z.headD false` through the adversary to party `0`. -/
private def auxBitEnv : Environment 2 Bool Bool Bool Bool := fun _ z => do
  let b ← ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool)
    (Sum.inr (z.headD false))
  let out ← ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool)
    (Sum.inl ((0 : Fin 2), b))
  return out.getD false

private theorem auxBitEnv_isPPT : auxBitEnv.IsPPT bitPartyPort boolPort := by
  let iE := WordInterface.exec bitPartyPort boolPort
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hq1 := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
    (((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (by fun_prop : ComputableInPolyTime EnvParam.aux encEnvParam encBits)).encoding_comp) hlim
  have hdec1 : ComputableInPolyTime
      (fun pair : EnvParam × List Bool =>
        bitPartyPort.query ((0 : Fin 2), Decoder.bool.decode pair.2))
      (encProd encEnvParam encBits) encBits :=
    ((ComputableInPolyTime.const (encIn := encProd encEnvParam encBits)
        (encOut := encFinEnum (Fin 2)) (0 : Fin 2)).prod
      (Decoder.bool.computableInPolyTime.comp (ComputableInPolyTime.snd _ _))).encoding_comp
  have hq2 := IsOraclePPTOn.query_take (op := (Sum.inl () : iE.Channel)) hdec1
    (hlim.comp (ComputableInPolyTime.fst encEnvParam encBits))
  have hpost : ComputableInPolyTime (fun w : List Bool =>
      (bitPartyPort.replyDecoder.decode w).getD false) encBits encBool :=
    (ComputableInPolyTime.optionGetD encBool).comp
      (bitPartyPort.replyDecoder.computableInPolyTime.prod (ComputableInPolyTime.const false))
  refine (hq1.bind_with (second := fun e w =>
      (fun u => (bitPartyPort.replyDecoder.decode u).getD false) <$>
        (List.take e.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (Sum.inl (), bitPartyPort.query ((0 : Fin 2), Decoder.bool.decode w))))
      (hq2.map hpost)).congr fun e _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
    refine (bind_map_left (m := FunctionOracleComp iE.Channel) _ _ _).trans ?_
    simp only [auxBitEnv, iE, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      WordInterface.exec, WordInterface.sum, WordInterface.net, boolPort,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr (m := FunctionOracleComp (Unit ⊕ Unit)) fun w => ?_
    exact (Functor.map_map (f := FunctionOracleComp (Unit ⊕ Unit)) _ _ _).trans
      (map_eq_bind_pure_comp (m := FunctionOracleComp (Unit ⊕ Unit)) _ _))

/-- Non-degenerate global-cap witness (`Profile.execCut` + `ReplyCap.of_global` +
`Witness.isPPT_ideal_exec`): distinct `loggingBoolSim ≠ idBoolAdv` reproduces the non-constant
output `z.headD false` on `auxBitEnv` across all `C` and certifies `IsPPT encBool`. -/
example :
    loggingBoolSim ≠ idBoolAdv ∧
    (exec bitEchoProto loggingBoolSim ∅ auxBitEnv 0 [true]).eval true = 1 ∧
    (exec bitEchoProto loggingBoolSim ∅ auxBitEnv 0 [false]).eval false = 1 ∧
    IsPPT encBool (fun κ z => exec bitEchoProto loggingBoolSim ∅ auxBitEnv κ z) := by
  have habs_id (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
      absorbAdversary C idBoolAdv auxBitEnv κ z =
        ProbOracleComp.query (spec := execSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
          (RoutedNetR Bool Unit)) (Sum.inl ((0 : Fin 2), z.headD false)) >>= fun out =>
          pure (out.getD false) := by
    simp only [absorbAdversary, Machine.link, auxBitEnv, idBoolAdv, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, StateT.lift,
      Machine.liftRightProgram_pure, map_bind, map_pure, bind_assoc]
  have habs_log (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
      absorbAdversary C loggingBoolSim auxBitEnv κ z =
        ProbOracleComp.query (spec := execSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
          (RoutedNetR Bool Unit)) (Sum.inl ((0 : Fin 2), z.headD false)) >>= fun out =>
          pure (out.getD false) := by
    simp only [absorbAdversary, Machine.link, auxBitEnv, loggingBoolSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, StateT.lift,
      Machine.liftRightProgram_pure, map_bind, map_pure, bind_assoc]
    rfl
  have heval_log (z : List Bool) :
      exec bitEchoProto loggingBoolSim ∅ auxBitEnv 0 z = pure (z.headD false) := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary, habs_log]
    simp only [Machine.run, Machine.link, corruptRouter, bitEchoProto,
      Finset.notMem_empty, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      map_pure, Option.getD_some, Machine.closeProgram_pure]
  let p := (Profile.all bitNetPort).andTester (fun _ _ Z => Z = auxBitEnv)
  have hw : Witness bitPartyPort boolPort p
      (Profile.execCut bitPartyPort unitPort boolPort bitEchoProto) bitEchoProto bitEchoProto
      idBoolAdv loggingBoolSim :=
    ⟨(Profile.eligible_execCut_iff bitPartyPort unitPort boolPort bitEchoProto loggingBoolSim).mpr
        loggingBoolSim_isPPT,
     fun C Z hz =>
       (Profile.tests_execCut_iff bitPartyPort unitPort boolPort bitEchoProto loggingBoolSim
         C Z).mpr
         ⟨hz.1,
          ⟨ReplyCap.of_global Z C
             (loggingBoolSim_isReplyBounded.liftRight (iL := WordInterface.net bitPartyPort)),
           ReplyCap.of_global (absorbAdversary C loggingBoolSim Z) C
             bitEchoProto_isReplyBounded.routeCorrupt⟩⟩,
     fun C Z hz => by
       obtain rfl := hz.2.2
       exact Close.of_eval_eq fun κ z => by
         rw [exec_eq_exec_dummy bitEchoProto idBoolAdv,
           exec_eq_exec_dummy bitEchoProto loggingBoolSim]
         exact congrArg (fun E => (exec bitEchoProto (dummyAdversary 2 _ _) C E κ z).eval)
           (funext fun κ' => funext fun z' => (habs_id C κ' z').trans (habs_log C κ' z').symm)⟩
  exact ⟨loggingBoolSim_ne_idBoolAdv,
    by rw [heval_log]; simp [ProbComp.eval_pure],
    by rw [heval_log]; simp [ProbComp.eval_pure],
    hw.isPPT_ideal_exec rfl (fun hT => hT.2) (WordPort.computable_partyIndex boolPort)
      bitEchoProto_isPPT ⟨auxBitEnv_isPPT, trivial, rfl⟩⟩

/-! ### 3. Profile monotonicity (`EmulatesOn.mono`) and dummy lifting -/

/-- Asymmetric intermediate profiles `t₁` (carrying `Profile.execCut`) and `t₂` (`Profile.all`)
chain cleanly through `EmulatesOn.mono` and `EmulatesOn.trans`. -/
example :
    let p : Profile 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
      { network := echoNetPort
        adversary := fun A => A = constPingSim
        tester := fun _ C Z => C = ∅ ∧ Z = singlePingEnv }
    let t₂ := Profile.all echoNetPort
    EmulatesOn echoPartyPort unitPort p t₂ echoIdeal echoIdeal := by
  intro p t₂
  let t₁ := Profile.execCut echoPartyPort msgPort unitPort echoIdeal
  have h1 : EmulatesOn echoPartyPort unitPort p t₁ echoIdeal echoIdeal := by
    intro A hA
    obtain ⟨_, rfl⟩ := hA
    exact ⟨constPingSim,
      ⟨(Profile.eligible_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim).mpr
          constPingSim_isPPT,
       fun C Z hz => by
         obtain ⟨rfl, rfl⟩ := hz.2
         exact (Profile.tests_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim
           ∅ singlePingEnv).mpr ⟨singlePingEnv_isPPT, constPingSim_execCap⟩,
       fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩⟩
  have h2 : EmulatesOn echoPartyPort unitPort t₂ t₂ echoIdeal echoIdeal :=
    fun A hA => ⟨A, hA, fun _ _ hz => hz, fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  exact (h1.mono (fun _ ha => ha)
    (fun S hS => (Profile.eligible_all_iff echoNetPort unitPort S).mpr hS.1)
    (fun _ _ _ _ hz => hz)
    (fun _ S _ _ C Z _ ht => (Profile.tests_all_iff echoNetPort echoPartyPort unitPort S C Z).mpr
      ht.1)).trans h2

/-- `Witness.of_dummy` lifts the dummy witness for `echoIdeal` across `constPingSim`. -/
example :
    let p : Profile 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
      { network := echoNetPort, adversary := fun A => A = constPingSim,
        tester := fun _ _ _ => True }
    EmulatesOn echoPartyPort unitPort p (Profile.all echoNetPort) echoIdeal echoIdeal := by
  intro p
  let pDum : Profile 2 (List Bool) (List Bool) (List Bool) (List Bool)
      (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)) :=
    (Profile.all echoNetPort).andTester (fun _ _ _ => True)
  have hDum : Witness echoPartyPort echoNetPort pDum (Profile.all echoNetPort) echoIdeal echoIdeal
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) :=
    ⟨(Profile.eligible_all_iff echoNetPort echoNetPort _).mpr
        (Adversary.isPPT_dummyAdversary 2 echoNetPort),
     fun _ _ hz => (Profile.tests_all_iff echoNetPort echoPartyPort echoNetPort _ _ _).mpr hz.1,
     fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  intro A hA
  obtain ⟨_, rfl⟩ := hA
  exact ⟨_, hDum.of_dummy
    ((Profile.eligible_all_iff echoNetPort unitPort _).mpr
      (constPingSim_isPPT.comp_of_replyBounded_subsingleton
        (Adversary.isPPT_dummyAdversary 2 echoNetPort)
        (Machine.isReplyBounded_id (WordInterface.net echoNetPort))
        (fun _ _ => inferInstanceAs (Subsingleton PUnit))))
    (fun C Z hz =>
      ⟨hz.1.absorbAdversary constPingSim_isPPT
        ⟨fun _ => (unitPort.reply ()).length, PolyBounded.const _, fun _ _ _ _ _ => le_rfl⟩ C,
       trivial, trivial⟩)
    (fun _ _ hz _ => (Profile.tests_all_iff echoNetPort echoPartyPort unitPort _ _ _).mpr hz.1)⟩

/-! ### 4. Execution-capped malicious GMW over `(fHCom2Word, fHComMulWord)` -/

section MaliciousGMWWordOfHCom2ExecCut

open Cslib.Crypto.Protocols

/-- Two-party, one-bit-per-party circuit giving both parties the conjunction of the inputs. -/
private def andCircuit₂ : Circuits.Circuit Circuits.Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := .gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩
  outputs _ := .gate 0

/-- Three-party, one-bit-per-party circuit with outputs `x₀ ∧ x₁`, `(x₀ ∧ x₁) ∨ x₂`, and `x₂`. -/
private def andOrCircuit₃ : Circuits.Circuit Circuits.Boolean.signature (3 * 1) (3 * 1) where
  size := 2
  program := .gate (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
    ⟨.or, fun | 0 => .gate 0 | 1 => .input 2⟩
  outputs := fun | 0 => .gate 0 | 1 => .gate 1 | 2 => .input 2

/-- Commitment request of party `1` to the first pairwise `fHCom2Word` session at `n = 3`. -/
private def hcomSessionQuery :
    RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealQ 3) :=
  .inr (.inr (.inr (.sub 0 (.inr (.sub ⟨0, by decide⟩ (.inl (1, .commit 2 true)))))))

/-- Interactive environment that inputs its auxiliary bit through party `2`, sends an input for
party `0` and `hcomSessionQuery` through the adversary, and polls the output of party `2`. -/
private def sfePollEnv : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealQ 3))
    (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealR 3)) := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inl ((2 : Fin 3), .input fun _ => z.headD false))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inr (.inl ((0 : Fin 3), .input fun _ => true)))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr hcomSessionQuery)
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl ((2 : Fin 3), .query))
  pure (o.isSome || z.headD false)

private theorem computable_sfeInput_query {α : Type} {enc : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b enc encBool) (i : Fin 3) :
    ComputableInPolyTime (fun a => (sfePartyPort 3 1 1).query (i, .input fun _ => b a))
      enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((sfePartyPort 3 1 1).query (i, .input fun _ => true)))
    (.const ((sfePartyPort 3 1 1).query (i, .input fun _ => false))) using 2 with a
  cases b a <;> rfl

private theorem sfePollEnv_isPPT :
    sfePollEnv.IsPPT (sfePartyPort 3 1 1) (maliciousGMWWordOfHCom2RealNetPort 3 1 1) := by
  let port := maliciousGMWWordOfHCom2RealNetPort 3 1 1
  let iE := WordInterface.exec (sfePartyPort 3 1 1) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query hb 2) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (.inl ((0 : Fin 3), .input fun _ => true)))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query hcomSessionQuery)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 3 1 1).query ((2 : Fin 3), .query))) hlim
  have _ := (sfePartyPort 3 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 3 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((sfePartyPort 3 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [sfePollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem sfePollEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 3 1 1)
          (maliciousGMWWordOfHCom2RealNetPort 3 1 1)).requestCost
        (sfePollEnv κ z) (B (κ, z)) := by
  let port := maliciousGMWWordOfHCom2RealNetPort 3 1 1
  have _ := computable_sfeInput_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 2
  exact ⟨fun p =>
      ((sfePartyPort 3 1 1).query ((2 : Fin 3), .input fun _ => p.2.headD false)).length + 1 +
      (((port.query (.inl ((0 : Fin 3), .input fun _ => true))).length + 1) +
      (((port.query hcomSessionQuery).length + 1) +
      ((((sfePartyPort 3 1 1).query ((2 : Fin 3), .query)).length + 1) + 0))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Positive check at `n = 3` on `andOrCircuit₃`, for every corruption set `Cset` (all honest,
partial, and all corrupt): the dummy adversary and `sfePollEnv` are admitted by
`maliciousGMWWordOfHCom2ExecCutSource`, the dummy and composed simulators satisfy the
execution-capped target, the untruncated ideal executions with both simulators and the untruncated
real execution have strict-PPT output laws, and the sampled advantage for the growing sampler
`1 ^ κ` is negligible. -/
private example (Cset : Finset (Fin 3)) :
    let D : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfHCom2RealQ 3) (Unit ⊕ AuthGMWOfHCom2RealR 3) _ _ := dummyAdversary 3 _ _
    let port := maliciousGMWWordOfHCom2RealNetPort 3 1 1
    let π := maliciousGMWWordProtocolOfHCom2 3 1 1 andOrCircuit₃
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol
    let S := maliciousGMWWordDummySimOfHCom2 3 1 1 andOrCircuit₃
    let draw : Sampler := fun κ => pure (encUnary κ)
    (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 port).Eligible port D ∧
    (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 port).Tests (sfePartyPort 3 1 1) port D Cset
      sfePollEnv ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ port).Tests (sfePartyPort 3 1 1) port S
      Cset sfePollEnv ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ port).Tests (sfePartyPort 3 1 1) port
      (compSim S D) Cset sfePollEnv ∧
    IsPPT encBool (fun κ z => exec F S Cset sfePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec F (compSim S D) Cset sfePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec π D Cset sfePollEnv κ z) ∧
    Crypto.Negligible (fun κ => Crypto.Game.advantage
      (sampled (exec π D Cset sfePollEnv) draw κ) (sampled (exec F S Cset sfePollEnv) draw κ)) := by
  intro D port π F S draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have hD : (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 port).Eligible port D :=
    maliciousGMWWordOfHCom2Source_eligible_dummy 3 1 1
  have hZ : (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 port).Tests (sfePartyPort 3 1 1) port D
      Cset sfePollEnv := ⟨sfePollEnv_isPPT, sfePollEnv_cost⟩
  have hdummy := maliciousGMWWordOfHCom2_execCut_dummy_witness_of_syncBarrier 3 1 1 andOrCircuit₃
  exact ⟨hD, hZ, hdummy.carry Cset sfePollEnv hZ,
    (maliciousGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier 3 1 1 andOrCircuit₃ port
      hD).carry Cset sfePollEnv hZ,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite 3 1 1 andOrCircuit₃).toProtocol hZ,
    isPPT_ideal_exec_maliciousGMWWordOfHCom2_execCut 3 1 1 andOrCircuit₃ port hD Cset hZ,
    isPPT_real_exec_maliciousGMWWordOfHCom2_execCut 3 1 1 andOrCircuit₃ port hD Cset hZ,
    hdummy.close Cset sfePollEnv hZ draw hdraw⟩

/-- Emulation into the execution-capped target over an arbitrary control port at `n = 2` for
`andCircuit₂` and at `n = 3` for `andOrCircuit₃`. -/
private example {Q R : Type} (control : WordPort Q R) :
    EmulatesOn (sfePartyPort 2 1 1) control (maliciousGMWWordOfHCom2ExecCutSource 2 1 1 control)
      (maliciousGMWAuthExecCutTarget 2 1 1 andCircuit₂ control)
      (maliciousGMWWordProtocolOfHCom2 2 1 1 andCircuit₂)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit₂)).toProtocol ∧
    EmulatesOn (sfePartyPort 3 1 1) control (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 control)
      (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ control)
      (maliciousGMWWordProtocolOfHCom2 3 1 1 andOrCircuit₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol :=
  ⟨maliciousGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier 2 1 1 _ control,
    maliciousGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier 3 1 1 _ control⟩

/-! #### Separation from the uncapped target `maliciousGMWAuthTarget` -/

/-- Stateless adversary that never uses the network and answers a control word `w` by `w ++ w`. -/
private def doublingAdv {n : ℕ} {NQ NR : Type} : Adversary n (List Bool) (List Bool) NQ NR :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT {n : ℕ} {NQ NR : Type} {net : WordPort NQ NR} :
    (doublingAdv (n := n) (NQ := NQ) (NR := NR)).IsPPT net msgPort := by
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
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady {n : ℕ} {NQ NR : Type} {net : WordPort NQ NR} :
    SteadyAdversaryAdmissible net msgPort (doublingAdv (n := n) (NQ := NQ) (NR := NR)) where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT (n := n) (net := net)
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment that feeds each control reply back as the next control request for `κ + 1`
rounds, starting from a one-bit word. -/
private def feedbackEnv {n : ℕ} {In Out : Type} :
    Environment n In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
    [true]
  pure true

private theorem feedbackEnv_isPPT {n : ℕ} {In Out : Type}
    {party : WordPort (Fin n × In) (Option Out)} :
    (feedbackEnv (n := n) (In := In) (Out := Out)).IsPPT party msgPort := by
  let iE := WordInterface.exec party msgPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := fun e => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun e _ next hnext => by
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

/-- `k` feedback rounds against a machine that doubles every control word need a reply cap of at
least `2 ^ k` times the length of the initial word. -/
private theorem two_pow_mul_le_of_repliesFitOn {n : ℕ} {In Out ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {party : WordPort (Fin n × In) (Option Out)}
    {M : Machine I (execSpec n In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec n In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party msgPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool))
      (.inr w) >>= _) = prog at hfit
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

/-- No simulator that answers every control word `w` by `w ++ w` satisfies `AdversaryCap` with
`feedbackEnv`. -/
private theorem not_adversaryCap_feedbackEnv {n : ℕ} {In Out NQ NR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NQ NR}
    {S : Adversary n (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ AdversaryCap party net msgPort S Cset feedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Separation (#10521) at `n = 3` on `andOrCircuit₃`, for every corruption set `Cset`: for the
`SteadyAdversaryAdmissible` adversary `doublingAdv`, the uncapped emulation theorem supplies the
strict-PPT simulator `S := compSim (maliciousGMWWordDummySimOfHCom2 3 1 1 andOrCircuit₃)
doublingAdv`, and the uncapped source and target admit `feedbackEnv`. The execution-capped target
rejects `S` with `feedbackEnv`, so `maliciousGMWWordOfHCom2ExecCutSource` must reject `feedbackEnv`
although it accepts `doublingAdv`. -/
private example (Cset : Finset (Fin 3)) :
    let S := compSim (maliciousGMWWordDummySimOfHCom2 3 1 1 andOrCircuit₃) doublingAdv
    (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 msgPort).Eligible msgPort doublingAdv ∧
    (maliciousGMWWordOfHCom2Source 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort doublingAdv
      Cset feedbackEnv ∧
    Witness (sfePartyPort 3 1 1) msgPort (maliciousGMWWordOfHCom2Source 3 1 1 msgPort)
      (maliciousGMWAuthTarget 3 1 1 (List Bool) (List Bool))
      (maliciousGMWWordProtocolOfHCom2 3 1 1 andOrCircuit₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol doublingAdv S ∧
    S.IsPPT (gmwAuthIdealNetPort 3 1 1) msgPort ∧
    (maliciousGMWAuthTarget 3 1 1 (List Bool) (List Bool)).Tests (sfePartyPort 3 1 1) msgPort S
      Cset feedbackEnv ∧
    ¬ (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ msgPort).Tests (sfePartyPort 3 1 1)
      msgPort S Cset feedbackEnv ∧
    ¬ (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort
      doublingAdv Cset feedbackEnv := by
  intro S
  have hA : (maliciousGMWWordOfHCom2ExecCutSource 3 1 1 msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hrej : ¬ (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ msgPort).Tests
      (sfePartyPort 3 1 1) msgPort S Cset feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv Cset (fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1
  exact ⟨hA, ⟨feedbackEnv_isPPT, trivial⟩,
    maliciousGMWWordOfHCom2Witness_of_syncBarrier 3 1 1 andOrCircuit₃ msgPort hA,
    isPPT_compSim_maliciousGMWWordSimOfHCom2_of_fixedFinite 3 1 1 andOrCircuit₃ hA.2,
    ⟨feedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ((maliciousGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier 3 1 1
      andOrCircuit₃ msgPort hA).carry Cset feedbackEnv h)⟩

end MaliciousGMWWordOfHCom2ExecCut

section AuthGMW2WordOfBitOT

open Cslib.Crypto
open scoped NNReal

private def bitOTLinCap (κ : ℕ) : ℕ := κ + 2

private theorem computable_bitOTLinCap : ComputableInPolyTime bitOTLinCap encUnary encUnary := by
  unfold bitOTLinCap
  realize_ppt

private def bitOTMulEnv :
    Environment 2 HComMulInput HComMulOutput HComMulOfBitOTRealQ HComMulOfBitOTRealR :=
  fun _ bs => (fun _ => bs.headD false) <$> ProbOracleComp.query (.inl (0, .queryCommit 0))

private theorem bitOTMulEnv_isPPT :
    bitOTMulEnv.IsPPT hcomMulPartyPort hComMulOfBitOTRealNetPort := by
  let iE := WordInterface.exec hcomMulPartyPort hComMulOfBitOTRealNetPort
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ => .inl (0, .queryCommit 0)) (limit := fun e => e.replyBound)
    (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
  exact (hq.map_with (f := fun e _ => e.aux.headD false) (by realize_ppt)).of_eq fun _ => by
    dsimp only [bitOTMulEnv]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]

private def bitOTUnaryDraw : Computational.Sampler := fun k => pure (encUnary k)

private theorem bitOTUnaryDraw_isPPT : IsPPTOn encUnary encBits bitOTUnaryDraw :=
  (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn

-- External `module`-mode check for `HComMulWordOfBitOT` at `cap κ = κ + 2`: strict-PPT and steady
-- certificates, error negligibility, and asymptotic emulation of `fHComMul` across all four static
-- corruption sets `∅`, `{0}`, `{1}`, `{0, 1}` with an interactive one-query environment.
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR
    let port := hComMulOfBitOTRealNetPort
    (hComMulWordProtocolOfBitOT bitOTLinCap).IsPPT hcomMulPartyPort hComMulOfBitOTCompNetPort ∧
      SteadyAdversaryAdmissible hCom2IdealNetPort hCom2BitOTRoutedNetPort
        (hCom2BitOTSimWord bitOTLinCap) ∧
      SteadyAdversaryAdmissible hcomMulIdealNetPort port (hComMulWordSimOfBitOT bitOTLinCap) ∧
      (hComMulWordSimOfBitOT bitOTLinCap).IsPPT hcomMulIdealNetPort port ∧
      (compSim (hComMulWordSimOfBitOT bitOTLinCap) D).IsPPT hcomMulIdealNetPort port ∧
      Negligible (fun k => hComMulOfBitOTTotalErr bitOTLinCap k (k + 1)) ∧
      ∃ S, (hComMulTarget HComMulOfBitOTRealQ HComMulOfBitOTRealR).Eligible port S ∧
        Negligible fun k => Game.advantage
          (Computational.sampled
            (exec (hComMulWordProtocolOfBitOT bitOTLinCap) D C bitOTMulEnv) bitOTUnaryDraw k)
          (Computational.sampled
            (exec (fHComMul bitOTLinCap).toProtocol S C bitOTMulEnv) bitOTUnaryDraw k) := by
  intro D port
  have hq (κ : ℕ) (z : List Bool) :
      OracleComp.IsQueryBounded (absorbAdversary C D bitOTMulEnv κ z) 1 := by
    rw [absorbAdversary_dummy]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  obtain ⟨S, w⟩ := hComMulWordOfBitOT_emulatesOn_admissible computable_bitOTLinCap port D
    hComMulOfBitOTSource_eligible_dummy
  exact ⟨hComMulWordProtocolOfBitOT_isPPT computable_bitOTLinCap,
    steadyAdversaryAdmissible_hCom2BitOTSimWord computable_bitOTLinCap,
    steadyAdversaryAdmissible_hComMulWordSimOfBitOT computable_bitOTLinCap,
    hComMulWordSimOfBitOT_isPPT computable_bitOTLinCap,
    isPPT_compSim_hComMulWordSimOfBitOT computable_bitOTLinCap
      hComMulOfBitOTSource_eligible_dummy.2,
    negligible_hComMulOfBitOTTotalErr computable_bitOTLinCap.polynomiallyBounded (by fun_prop),
    S, w.eligible, w.close C bitOTMulEnv ⟨bitOTMulEnv_isPPT, .inr ⟨1, fun κ z => by
      simpa only [Polynomial.eval_one] using hq κ z⟩⟩ bitOTUnaryDraw bitOTUnaryDraw_isPPT⟩

-- Call-budget separation for `HComMulWordOfBitOT` on `bitOTMulEnv` (1 query): rejected at `q = 0`
-- for `C = {1}`, accepted at `q = 0` for `∅`, `{0}`, `{0, 1}`, and bounded by
-- `hComMulOfBitOTTotalErr bitOTLinCap 60 1` at `κ = 60, q = 1`.
private example :
    let D := dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR
    let port := hComMulOfBitOTRealNetPort
    ¬ (hComMulOfBitOTCallSource port).tester 60 0 D {1} bitOTMulEnv bitOTUnaryDraw ∧
      (hComMulOfBitOTCallSource port).tester 60 0 D ∅ bitOTMulEnv bitOTUnaryDraw ∧
      (hComMulOfBitOTCallSource port).tester 60 0 D {0} bitOTMulEnv bitOTUnaryDraw ∧
      (hComMulOfBitOTCallSource port).tester 60 0 D {0, 1} bitOTMulEnv bitOTUnaryDraw := by
  intro D port
  refine ⟨?_, .inl (by decide), .inl (by decide), .inl (by decide)⟩
  rintro (h | h)
  · revert h; decide
  · have h0 := h (encUnary 60) (by simp [bitOTUnaryDraw])
    rw [absorbAdversary_dummy] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)).1 (by decide)

private example :
    0 < hComMulOfBitOTTotalErr bitOTLinCap 60 1 ∧
      hComMulOfBitOTTotalErr bitOTLinCap 60 1 < 1 := by
  norm_num [hComMulOfBitOTTotalErr, hComMulOfBitOTErr, hComMulBitOTOTErr,
    hComMulBitOTSlotSimBudget, hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls,
    ucAbsorbBound, bitOTLinCap, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]

private example :
    Game.advantage
      (Computational.sampled (exec (hComMulWordProtocolOfBitOT bitOTLinCap)
        (dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR) {1} bitOTMulEnv)
        bitOTUnaryDraw 60)
      (Computational.sampled (exec (fHComMulWord bitOTLinCap).toProtocol
        (compSim (hComMulWordSimOfBitOT bitOTLinCap)
          (dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR)) {1} bitOTMulEnv)
        bitOTUnaryDraw 60) ≤
      hComMulOfBitOTTotalErr bitOTLinCap 60 1 := by
  have hq (z : List Bool) :
      OracleComp.IsQueryBounded (absorbAdversary {1}
        (dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR) bitOTMulEnv 60 z) 1 := by
    rw [absorbAdversary_dummy]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  exact (hComMulWordOfBitOT_concreteWitness computable_bitOTLinCap hComMulOfBitOTRealNetPort
    hComMulOfBitOTSource_eligible_dummy).bound 60 1 {1} bitOTMulEnv bitOTUnaryDraw
    (.inr fun z _ => hq z)

-- Call-free corruption-set specialization for `HComMulWordOfBitOT` across `∅`, `{0}`, and `{0, 1}`,
-- plus the `cap = 0` boundary: at `∅` and `{0, 1}` the advantage vanishes identically, while at
-- `{0}` only the bit-OT commitment setup term remains and stays strictly positive at `κ = 1`.
private example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R)
    (Z : Environment 2 HComMulInput HComMulOutput Q R) (κ : ℕ) (z : List Bool) :
    Computational.ConcreteEmulates (hComMulOfBitOTCallSource control) (hComMulCallTarget control)
        (hComMulWordProtocolOfBitOT bitOTLinCap) (fHComMulWord bitOTLinCap).toProtocol
        (fun _ q => q) (hComMulOfBitOTTotalErr bitOTLinCap) ∧
      advantage (hComMulWordProtocolOfBitOT bitOTLinCap) (fHComMulWord bitOTLinCap).toProtocol A
        (compSim (hComMulWordSimOfBitOT bitOTLinCap) A) {0} Z κ z ≤
        hComMulOfBitOTErr bitOTLinCap κ ∧
      advantage (hComMulWordProtocolOfBitOT fun _ => 0) (fHComMulWord fun _ => 0).toProtocol A
        (compSim (hComMulWordSimOfBitOT fun _ => 0) A) ∅ Z κ z = 0 ∧
      advantage (hComMulWordProtocolOfBitOT fun _ => 0) (fHComMulWord fun _ => 0).toProtocol A
        (compSim (hComMulWordSimOfBitOT fun _ => 0) A) {0, 1} Z κ z = 0 ∧
      0 < hComMulOfBitOTErr (fun _ => 0) 1 := by
  refine ⟨hComMulWordOfBitOT_concreteEmulates computable_bitOTLinCap control,
    advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact bitOTLinCap A (by decide) Z κ z,
    nonpos_iff_eq_zero.mp ((advantage_hComMulWordProtocolOfBitOT_compSim_le_of_iff _ A
      (by decide) Z κ z).trans_eq (by simp [mulExtCap])),
    nonpos_iff_eq_zero.mp ((advantage_hComMulWordProtocolOfBitOT_compSim_le_of_iff _ A
      (by decide) Z κ z).trans_eq (by simp [mulExtCap])),
    ?_⟩
  norm_num [hComMulOfBitOTErr, hComMulOfHCom2Err, mulExtCap]

private def bitOTAGMWEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR) :=
  fun _ bs => (fun _ => bs.headD false) <$> ProbOracleComp.query (.inl (0, .queryOpen 0))

private theorem bitOTAGMWEnv_isPPT :
    bitOTAGMWEnv.IsPPT (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort := by
  let iE := WordInterface.exec (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ => .inl (0, .queryOpen 0)) (limit := fun e => e.replyBound)
    (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
  exact (hq.map_with (f := fun e _ => e.aux.headD false) (by realize_ppt)).of_eq fun _ => by
    dsimp only [bitOTAGMWEnv]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]

-- External `module`-mode check for `AuthGMW2WordOfBitOT` at `cap κ = κ + 2`: strict-PPT
-- certificates, negligibility, and asymptotic emulation of `fAuthGMW 2` across all four static
-- corruption sets (preserving `_of_syncBarrier`) with an interactive one-query environment.
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)
    let port := authGMW2OfBitOTRealNetPort
    (authGMW2WordProtocolOfBitOT bitOTLinCap).IsPPT (authGMWPartyPort 2)
        authGMW2OfBitOTCompNetPort ∧
      (authGMW2WordSimOfBitOT bitOTLinCap).IsPPT (authGMWIdealNetPort 2) port ∧
      (compSim (authGMW2WordSimOfBitOT bitOTLinCap) D).IsPPT (authGMWIdealNetPort 2) port ∧
      Negligible (fun k => authGMW2OfBitOTTotalErr bitOTLinCap k (k + 1)) ∧
      ∃ S, (authGMW2Target _ _).Eligible port S ∧
        Negligible fun k => Game.advantage
          (Computational.sampled
            (exec (authGMW2WordProtocolOfBitOT bitOTLinCap) D C bitOTAGMWEnv) bitOTUnaryDraw k)
          (Computational.sampled
            (exec (fAuthGMW 2 bitOTLinCap).toProtocol S C bitOTAGMWEnv) bitOTUnaryDraw k) := by
  intro D port
  have hq (κ : ℕ) (z : List Bool) :
      OracleComp.IsQueryBounded (absorbAdversary C D bitOTAGMWEnv κ z) 1 := by
    rw [absorbAdversary_dummy]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  obtain ⟨S, w⟩ := authGMW2OfBitOT_emulatesOn_of_syncBarrier computable_bitOTLinCap port D
    authGMW2OfBitOTSource_eligible_dummy
  exact ⟨authGMW2WordProtocolOfBitOT_isPPT computable_bitOTLinCap,
    authGMW2WordSimOfBitOT_isPPT computable_bitOTLinCap,
    isPPT_compSim_authGMW2WordSimOfBitOT computable_bitOTLinCap
      authGMW2OfBitOTSource_eligible_dummy.2,
    negligible_authGMW2OfBitOTTotalErr computable_bitOTLinCap.polynomiallyBounded (by fun_prop),
    S, w.eligible, w.close C bitOTAGMWEnv ⟨bitOTAGMWEnv_isPPT, .inr ⟨1, fun κ z => by
      simpa only [Polynomial.eval_one] using hq κ z⟩⟩ bitOTUnaryDraw bitOTUnaryDraw_isPPT⟩

-- Call-budget separation and concrete `(0, 1)` error witness for `AuthGMW2WordOfBitOT` at
-- `κ = 60, q = 1`, plus positivity of the committed-AND error even at `cap = fun _ => 0`.
private example :
    let D := dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)
    let port := authGMW2OfBitOTRealNetPort
    ¬ (authGMW2OfBitOTCallSource port).tester 60 0 D {1} bitOTAGMWEnv bitOTUnaryDraw ∧
      (authGMW2OfBitOTCallSource port).tester 60 0 D ∅ bitOTAGMWEnv bitOTUnaryDraw ∧
      (authGMW2OfBitOTCallSource port).tester 60 0 D {0} bitOTAGMWEnv bitOTUnaryDraw ∧
      (authGMW2OfBitOTCallSource port).tester 60 0 D {0, 1} bitOTAGMWEnv bitOTUnaryDraw := by
  intro D port
  refine ⟨?_, .inl (by decide), .inl (by decide), .inl (by decide)⟩
  rintro (h | h)
  · revert h; decide
  · have h0 := h (encUnary 60) (by simp [bitOTUnaryDraw])
    rw [absorbAdversary_dummy] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)).1 (by decide)

private example :
    0 < authGMW2OfBitOTTotalErr bitOTLinCap 60 1 ∧
      authGMW2OfBitOTTotalErr bitOTLinCap 60 1 < 1 ∧
      0 < (mulExtCap (authGMW2MulCap fun _ => 0) 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60 := by
  norm_num [authGMW2OfBitOTTotalErr, authGMW2OfBitOTErr, authGMW2OfBitOTOTErr,
    hComMulOfBitOTErr, hComMulBitOTOTErr, hComMulBitOTSlotSimBudget, hComMulOfHCom2Err,
    hComMulOTErr, hComMulOTCalls, ucAbsorbBound, bitOTLinCap, authGMW2MulCap, mulExtCap,
    mulSlotStride, mulCheckReps, mulOTLen]

private example :
    Game.advantage
      (Computational.sampled (exec (authGMW2WordProtocolOfBitOT bitOTLinCap)
        (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
          (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)) {1} bitOTAGMWEnv)
        bitOTUnaryDraw 60)
      (Computational.sampled (exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (compSim (authGMW2WordSimOfBitOT bitOTLinCap)
          (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
            (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR))) {1} bitOTAGMWEnv)
        bitOTUnaryDraw 60) ≤
      authGMW2OfBitOTTotalErr bitOTLinCap 60 1 := by
  have hq (z : List Bool) :
      OracleComp.IsQueryBounded (absorbAdversary {1}
        (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
          (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)) bitOTAGMWEnv 60 z) 1 := by
    rw [absorbAdversary_dummy]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  exact (authGMW2OfBitOT_concreteWitness_of_syncBarrier computable_bitOTLinCap
    authGMW2OfBitOTRealNetPort authGMW2OfBitOTSource_eligible_dummy).bound 60 1 {1}
    bitOTAGMWEnv bitOTUnaryDraw (.inr fun z _ => hq z)

-- Polymorphic control-port emulation, dummy witnesses, and pointwise bounds for
-- `HComMulWordOfBitOT` and `AuthGMW2WordOfBitOT` (covering `fHComMulWord`, `fAuthGMWWord`, and
-- tight `_of_iff` / `_of_exact` / `_dummy_le` bounds across all corruption sets).
private example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (ZM : Environment 2 HComMulInput HComMulOutput HComMulOfBitOTRealQ HComMulOfBitOTRealR)
    (ZA : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR))
    (κ q : ℕ) (z : List Bool)
    (hqM : OracleComp.IsQueryBounded (ZM κ z) q) (hqA : OracleComp.IsQueryBounded (ZA κ z) q) :
    SteadyAdversaryAdmissible hComMulOfHCom2OTRealNetPort hComMulOfBitOTRealNetPort
        (hComMulWordSlotSimOfBitOT bitOTLinCap) ∧
      Computational.EmulatesOn hcomMulPartyPort control (hComMulOfBitOTSource control)
        (hComMulTarget Q R) (hComMulWordProtocolOfBitOT bitOTLinCap)
        (fHComMulWord bitOTLinCap).toProtocol ∧
      Computational.Witness hcomMulPartyPort hComMulOfBitOTRealNetPort
        (hComMulOfBitOTSource hComMulOfBitOTRealNetPort)
        (hComMulTarget HComMulOfBitOTRealQ HComMulOfBitOTRealR)
        (hComMulWordProtocolOfBitOT bitOTLinCap) (fHComMulWord bitOTLinCap).toProtocol
        (dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR)
        (hComMulWordSimOfBitOT bitOTLinCap) ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfBitOTSource control)
        (authGMW2Target Q R) (authGMW2WordProtocolOfBitOT bitOTLinCap)
        (fAuthGMWWord 2 bitOTLinCap).toProtocol ∧
      Computational.Witness (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort
        (authGMW2OfBitOTSource authGMW2OfBitOTRealNetPort) (authGMW2Target _ _)
        (authGMW2WordProtocolOfBitOT bitOTLinCap) (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2WordSimOfBitOT bitOTLinCap) ∧
      Computational.ConcreteEmulates (authGMW2OfBitOTCallSource control)
        (authGMW2CallTarget control) (authGMW2WordProtocolOfBitOT bitOTLinCap)
        (fAuthGMWWord 2 bitOTLinCap).toProtocol (fun _ q => q)
        (authGMW2OfBitOTTotalErr bitOTLinCap) ∧
      advantage (hComMulWordProtocolOfBitOT bitOTLinCap) (fHComMulWord bitOTLinCap).toProtocol
        (dummyAdversary 2 _ _) (hComMulWordSimOfBitOT bitOTLinCap) {1} ZM κ z ≤
        hComMulOfBitOTTotalErr bitOTLinCap κ q ∧
      advantage (authGMW2WordProtocolOfBitOT bitOTLinCap) (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2WordSimOfBitOT bitOTLinCap) {1} ZA κ z ≤
        authGMW2OfBitOTTotalErr bitOTLinCap κ q ∧
      advantage (authGMW2WordProtocolOfBitOT bitOTLinCap) (fAuthGMWWord 2 bitOTLinCap).toProtocol A
        (compSim (authGMW2WordSimOfBitOT bitOTLinCap) A) ∅ Z κ z ≤
        (mulExtCap (authGMW2MulCap bitOTLinCap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      advantage (authGMW2WordProtocolOfBitOT bitOTLinCap) (fAuthGMWWord 2 bitOTLinCap).toProtocol A
        (compSim (authGMW2WordSimOfBitOT bitOTLinCap) A) {0, 1} Z κ z ≤
        (mulExtCap (authGMW2MulCap bitOTLinCap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      advantage (authGMW2WordProtocolOfBitOT bitOTLinCap) (fAuthGMWWord 2 bitOTLinCap).toProtocol A
        (compSim (authGMW2WordSimOfBitOT bitOTLinCap) A) {0} Z κ z ≤
        authGMW2OfBitOTErr bitOTLinCap κ :=
  ⟨steadyAdversaryAdmissible_hComMulWordSlotSimOfBitOT computable_bitOTLinCap,
    hComMulWordOfBitOT_emulatesOn_fHComMulWord_admissible computable_bitOTLinCap control,
    hComMulWordOfBitOTDummyWitness computable_bitOTLinCap,
    authGMW2OfBitOT_emulatesOn_fAuthGMWWord_of_syncBarrier computable_bitOTLinCap control,
    authGMW2OfBitOTDummyWitness_of_syncBarrier computable_bitOTLinCap,
    authGMW2OfBitOT_concreteEmulates_of_syncBarrier computable_bitOTLinCap control,
    advantage_hComMulWordProtocolOfBitOT_dummy_le bitOTLinCap {1} ZM κ q z hqM,
    advantage_authGMW2WordProtocolOfBitOT_dummy_le bitOTLinCap {1} ZA κ q z hqA,
    advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff bitOTLinCap A (by decide) Z κ z,
    advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff bitOTLinCap A (by decide) Z κ z,
    advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact bitOTLinCap A (by decide) Z κ z⟩

end AuthGMW2WordOfBitOT

/-! ### 6. Execution-capped two-party authenticated GMW over bit OT alone -/

section AuthGMW2WordOfBitOTExecCut

open Cslib.Crypto

/-- Interactive environment for two-party `fAuthGMWWord 2` over bit OT that commits its auxiliary
input bit on wire `0`, sends a fixed control query `q` through the adversary, and polls opening
wire `0`, returning `o.isSome || z.headD false`. -/
private def bitOTAGMWExecCutEnvOn {Q R : Type} (q : Q) :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .commitInput 0 0 (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr q)
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .queryOpen 0))
  pure (o.isSome || z.headD false)

/-- `bitOTAGMWExecCutEnvOn` instantiated at a wire-start activation on
`authGMW2OfBitOTRealNetPort`. -/
private abbrev bitOTAGMWExecCutEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR) :=
  bitOTAGMWExecCutEnvOn (.inr (.inl (.startWire 0 0 (.input 0))))

private theorem computable_authGMW2Commit_query {α : Type} {enc : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => (authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 (b a)))
      enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 true)))
    (.const ((authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 false))) using 2 with a
  cases b a <;> rfl

private theorem bitOTAGMWExecCutEnvOn_isPPT {Q R : Type} (control : WordPort Q R) (q : Q) :
    (bitOTAGMWExecCutEnvOn (R := R) q).IsPPT (authGMWPartyPort 2) control := by
  let iE := WordInterface.exec (authGMWPartyPort 2) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_authGMW2Commit_query hb) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0))) hlim
  have _ := (authGMWPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort 2).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e u => pure (((authGMWPartyPort 2).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bitOTAGMWExecCutEnvOn, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem bitOTAGMWExecCutEnvOn_cost {Q R : Type} (control : WordPort Q R) (q : Q) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost
        (bitOTAGMWExecCutEnvOn (R := R) q κ z) (B (κ, z)) := by
  have _ := computable_authGMW2Commit_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt)
  exact ⟨fun p =>
      ((authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 (p.2.headD false))).length + 1 +
      (((control.query q).length + 1) +
      ((((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0)).length + 1) + 0)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem bitOTAGMWExecCutEnv_isPPT :
    bitOTAGMWExecCutEnv.IsPPT (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort :=
  bitOTAGMWExecCutEnvOn_isPPT authGMW2OfBitOTRealNetPort _

private theorem bitOTAGMWExecCutEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort).requestCost
        (bitOTAGMWExecCutEnv κ z) (B (κ, z)) :=
  bitOTAGMWExecCutEnvOn_cost authGMW2OfBitOTRealNetPort _

-- Positive non-vacuity across all four static corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}` at
-- `bitOTLinCap κ = κ + 2`: interactive poly-cost environment admission, `authGMWExecCutTarget`
-- target admission for both dummy and composed simulators, real-side `ExecCap`, closed strict-PPT
-- output laws (`IsPPT encBool`) for untruncated ideal and real executions, and negligible sampled
-- advantage under `bitOTUnaryDraw`.
private example (C : Finset (Fin 2)) :
    (authGMW2WordOfBitOTExecCutSource authGMW2OfBitOTRealNetPort).Eligible
      authGMW2OfBitOTRealNetPort (dummyAdversary 2 _ _) ∧
    (authGMW2WordOfBitOTExecCutSource authGMW2OfBitOTRealNetPort).Tests (authGMWPartyPort 2)
      authGMW2OfBitOTRealNetPort (dummyAdversary 2 _ _) C bitOTAGMWExecCutEnv ∧
    (authGMWExecCutTarget 2 bitOTLinCap authGMW2OfBitOTRealNetPort).Tests (authGMWPartyPort 2)
      authGMW2OfBitOTRealNetPort (authGMW2WordSimOfBitOT bitOTLinCap) C bitOTAGMWExecCutEnv ∧
    (authGMWExecCutTarget 2 bitOTLinCap authGMW2OfBitOTRealNetPort).Tests (authGMWPartyPort 2)
      authGMW2OfBitOTRealNetPort
      (compSim (authGMW2WordSimOfBitOT bitOTLinCap) (dummyAdversary 2 _ _)) C bitOTAGMWExecCutEnv ∧
    ExecCap (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort authGMW2OfBitOTRealNetPort
      (authGMW2WordProtocolOfBitOT bitOTLinCap) (dummyAdversary 2 _ _) C bitOTAGMWExecCutEnv ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
      (authGMW2WordSimOfBitOT bitOTLinCap) C bitOTAGMWExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
      (compSim (authGMW2WordSimOfBitOT bitOTLinCap) (dummyAdversary 2 _ _)) C
      bitOTAGMWExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfBitOT bitOTLinCap)
      (dummyAdversary 2 _ _) C bitOTAGMWExecCutEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (sampled (exec (authGMW2WordProtocolOfBitOT bitOTLinCap) (dummyAdversary 2 _ _) C
        bitOTAGMWExecCutEnv) bitOTUnaryDraw κ)
      (sampled (exec (fAuthGMWWord 2 bitOTLinCap).toProtocol (authGMW2WordSimOfBitOT bitOTLinCap)
        C bitOTAGMWExecCutEnv) bitOTUnaryDraw κ)) ∧
    Negligible (fun κ => Game.advantage
      (sampled (exec (authGMW2WordProtocolOfBitOT bitOTLinCap) (dummyAdversary 2 _ _) C
        bitOTAGMWExecCutEnv) bitOTUnaryDraw κ)
      (sampled (exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (compSim (authGMW2WordSimOfBitOT bitOTLinCap) (dummyAdversary 2 _ _)) C
        bitOTAGMWExecCutEnv) bitOTUnaryDraw κ)) := by
  have hD : (authGMW2WordOfBitOTExecCutSource authGMW2OfBitOTRealNetPort).Eligible
      authGMW2OfBitOTRealNetPort (dummyAdversary 2 _ _) :=
    authGMW2OfBitOTSource_eligible_dummy
  have hZ : (authGMW2WordOfBitOTExecCutSource authGMW2OfBitOTRealNetPort).Tests
      (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort (dummyAdversary 2 _ _) C
      bitOTAGMWExecCutEnv := ⟨bitOTAGMWExecCutEnv_isPPT, bitOTAGMWExecCutEnv_cost⟩
  have hdummy := authGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier computable_bitOTLinCap
  have hadm := authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier computable_bitOTLinCap
    authGMW2OfBitOTRealNetPort hD
  exact ⟨hD, hZ, hdummy.carry C bitOTAGMWExecCutEnv hZ, hadm.carry C bitOTAGMWExecCutEnv hZ,
    execCap_authGMW2WordProtocolOfBitOT_of_cost computable_bitOTLinCap hD.1 hD.2.requestCostBounded
      C bitOTAGMWExecCutEnv hZ.2,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (authGMWInputPort 2))
      (fAuthGMWWord_isPPT 2 (ComputableInPolyTime.unary_to_binary.comp
        computable_bitOTLinCap)).toProtocol hZ,
    isPPT_ideal_exec_authGMW2WordOfBitOT_execCut computable_bitOTLinCap authGMW2OfBitOTRealNetPort
      hD.1 hD.2.requestCostBounded C hZ.1 hZ.2,
    isPPT_real_exec_authGMW2WordOfBitOT_execCut computable_bitOTLinCap authGMW2OfBitOTRealNetPort
      hD.1 hD.2.requestCostBounded C hZ.1 hZ.2,
    hdummy.close C bitOTAGMWExecCutEnv hZ bitOTUnaryDraw bitOTUnaryDraw_isPPT,
    hadm.close C bitOTAGMWExecCutEnv hZ bitOTUnaryDraw bitOTUnaryDraw_isPPT⟩

-- Polymorphic control-port emulation at `bitOTLinCap` and the `cap = fun _ => 0` boundary, plus
-- explicit `C = {1}` closure at `cap = fun _ => 0`.
private example {Q R : Type} (control : WordPort Q R) :
    EmulatesOn (authGMWPartyPort 2) control (authGMW2WordOfBitOTExecCutSource control)
        (authGMWExecCutTarget 2 bitOTLinCap control)
        (authGMW2WordProtocolOfBitOT bitOTLinCap) (fAuthGMWWord 2 bitOTLinCap).toProtocol ∧
      EmulatesOn (authGMWPartyPort 2) control (authGMW2WordOfBitOTExecCutSource control)
        (authGMWExecCutTarget 2 (fun _ => 0) control)
        (authGMW2WordProtocolOfBitOT fun _ => 0) (fAuthGMWWord 2 fun _ => 0).toProtocol ∧
      Negligible (fun κ => Game.advantage
        (sampled (exec (authGMW2WordProtocolOfBitOT fun _ => 0) (dummyAdversary 2 _ _) {1}
          bitOTAGMWExecCutEnv) bitOTUnaryDraw κ)
        (sampled (exec (fAuthGMWWord 2 fun _ => 0).toProtocol
          (authGMW2WordSimOfBitOT fun _ => 0) {1} bitOTAGMWExecCutEnv) bitOTUnaryDraw κ)) := by
  have hzero : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encUnary := .const 0
  have hZ : (authGMW2WordOfBitOTExecCutSource authGMW2OfBitOTRealNetPort).Tests
      (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort (dummyAdversary 2 _ _) {1}
      bitOTAGMWExecCutEnv := ⟨bitOTAGMWExecCutEnv_isPPT, bitOTAGMWExecCutEnv_cost⟩
  exact ⟨authGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier computable_bitOTLinCap
      control,
    authGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier hzero control,
    (authGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier hzero).close {1} bitOTAGMWExecCutEnv
      hZ bitOTUnaryDraw bitOTUnaryDraw_isPPT⟩

-- Re-exported cap-independent ideal-side theorems hold for arbitrary (including doubly
-- exponential) schedules such as `cap κ = 2 ^ (2 ^ κ)` with no computability or growth premise.
private example (C : Finset (Fin 2)) :
    let towerCap : ℕ → ℕ := fun κ => 2 ^ (2 ^ κ)
    let port := authGMW2OfBitOTRealNetPort
    let S := authGMW2WordSimOfBitOT bitOTLinCap
    ProtocolCap (authGMWPartyPort 2) (authGMWBackPort 2)
        (fAuthGMWWord 2 towerCap).toProtocol S C bitOTAGMWExecCutEnv ∧
      ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) port
        (fAuthGMWWord 2 towerCap).toProtocol S C bitOTAGMWExecCutEnv ∧
      ((authGMWExecCutTarget 2 towerCap port).Tests (authGMWPartyPort 2) port S C
          bitOTAGMWExecCutEnv ↔
        bitOTAGMWExecCutEnv.IsPPT (authGMWPartyPort 2) port ∧
          AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) port S C
            bitOTAGMWExecCutEnv) :=
  ⟨protocolCap_fAuthGMWWord 2 _ _ C _,
    execCap_fAuthGMWWord_of_cost 2 _ (authGMW2WordSimOfBitOT_isPPT computable_bitOTLinCap) C
      bitOTAGMWExecCutEnv bitOTAGMWExecCutEnv_cost,
    tests_authGMWExecCutTarget_iff 2 _ _ _ C _⟩

-- Minimal-hypothesis check: `execCap_authGMW2WordProtocolOfBitOT_of_cost`,
-- `isPPT_ideal_exec_authGMW2WordOfBitOT_execCut`, and `isPPT_real_exec_authGMW2WordOfBitOT_execCut`
-- require only `A.IsPPT` and `AdversaryRequestCostBounded` (not `SteadyAdversaryAdmissible`).
private example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    ExecCap (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort control
        (authGMW2WordProtocolOfBitOT bitOTLinCap) A C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (compSim (authGMW2WordSimOfBitOT bitOTLinCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfBitOT bitOTLinCap) A C Z κ z) :=
  ⟨execCap_authGMW2WordProtocolOfBitOT_of_cost computable_bitOTLinCap hA hAcost C Z hcost,
    isPPT_ideal_exec_authGMW2WordOfBitOT_execCut computable_bitOTLinCap control hA hAcost C hZ
      hcost,
    isPPT_real_exec_authGMW2WordOfBitOT_execCut computable_bitOTLinCap control hA hAcost C hZ hcost⟩

/-- Stateful adversary that returns its previously stored word and retains the encoded network reply
to a fixed query `q` across activations. -/
private def stashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem stashAdv_isPPT {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    (stashAdv (n := n) net q).IsPPT net msgPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite (WordInterface.net msgPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := n)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun x => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
            preserve := fun p req s y hy => ?_ }⟩
  · dsimp only [wordHandle, stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, stashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem stashAdv_cost {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net msgPort (stashAdv (n := n) net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_stashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) {r : ℕ → R}
    (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net msgPort (stashAdv (n := n) net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (stashAdv (n := n) net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (stashAdv (n := n) net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net msgPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun a b h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (stashAdv (n := n) net q) (WordInterface.net net) (WordInterface.net msgPort)
        cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

-- Concrete non-steady adversary witness across every static corruption set: `stashAdv` polling the
-- inner `fHComMul` commitment-receipt port fails `SteadyAdversaryAdmissible` (hence is ineligible
-- for `authGMW2WordOfBitOTExecCutSource`), yet is accepted by the real-side `ExecCap` and both
-- untruncated ideal and real closed `IsPPT encBool` theorems.
private example (C : Finset (Fin 2)) :
    let port := authGMW2OfBitOTRealNetPort
    let A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
        AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR (List Bool) (List Bool) :=
      stashAdv port (.inr (.inr (.inl ((0 : Fin 2), .queryCommit 0))))
    let Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool) :=
      bitOTAGMWExecCutEnvOn [true]
    ¬ SteadyAdversaryAdmissible port msgPort A ∧
      ¬ (authGMW2WordOfBitOTExecCutSource msgPort).Eligible msgPort A ∧
      ExecCap (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort msgPort
        (authGMW2WordProtocolOfBitOT bitOTLinCap) A C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (compSim (authGMW2WordSimOfBitOT bitOTLinCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfBitOT bitOTLinCap) A C Z κ z) := by
  intro port A Z
  have hnot : ¬ SteadyAdversaryAdmissible port msgPort A :=
    not_steady_stashAdv port _
      (r := fun k => .inr (.inr (.inl (some (.committed k))))) fun _ _ h =>
        HComMulOutput.committed.inj (Option.some.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
  have hA : A.IsPPT port msgPort := stashAdv_isPPT port _
  have hAcost : AdversaryRequestCostBounded port msgPort A := stashAdv_cost port _
  have hZ := bitOTAGMWExecCutEnvOn_isPPT msgPort [true]
  have hcost := bitOTAGMWExecCutEnvOn_cost msgPort [true]
  exact ⟨hnot, fun h => hnot h.2,
    execCap_authGMW2WordProtocolOfBitOT_of_cost computable_bitOTLinCap hA hAcost C Z hcost,
    isPPT_ideal_exec_authGMW2WordOfBitOT_execCut computable_bitOTLinCap msgPort hA hAcost C hZ
      hcost,
    isPPT_real_exec_authGMW2WordOfBitOT_execCut computable_bitOTLinCap msgPort hA hAcost C hZ hcost⟩

/-! #### Negative echo-doubling separation from uncapped `authGMW2Target` -/

private theorem feedbackEnv_absorb_queryBounded {n : ℕ} {In Out NQ NR : Type}
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (absorbAdversary C (doublingAdv (n := n) (NQ := NQ) (NR := NR))
        (feedbackEnv (n := n) (In := In) (Out := Out)) κ z) 0 := by
  let M := liftAdversary (n := n) (In := In) (Out := Out)
    (doublingAdv (n := n) (NQ := NQ) (NR := NR) κ C)
  let s₀ : M.State := PUnit.unit
  have hrun : ∀ k w, M.runFrom
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u)) w >>=
        fun _ => pure true) s₀ = pure (true, s₀) := by
    intro k
    induction k with
    | zero =>
      intro w
      rfl
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ_bind, bind_assoc, Machine.runFrom_bind, Machine.runFrom_query]
      have hstep : (M.handle (.inr w)).run s₀ = pure (w ++ w, s₀) := by
        simp only [M, liftAdversary, Machine.liftRight, doublingAdv, StateT.run,
          Machine.liftRightProgram_pure, s₀]
      rw [hstep, pure_bind]
      exact ih (w ++ w)
  rw [absorbAdversary, Machine.link]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  change OracleComp.IsQueryBounded (M.runFrom (feedbackEnv κ z) s₀) 0
  rw [feedbackEnv, hrun]
  exact OracleComp.IsCostBounded.pure (true, s₀) 0

-- Negative echo-doubling separation across every static corruption set `C ∈ {∅, {0}, {1}, {0, 1}}`:
-- `doublingAdv` is eligible and `feedbackEnv` is admitted by uncapped `authGMW2OfBitOTSource` and
-- `authGMW2Target` (`Profile.all`) with an uncapped `Witness` for
-- `S := compSim (authGMW2WordSimOfBitOT bitOTLinCap) doublingAdv`, yet `S` fails `AdversaryCap`,
-- `ExecCap`, and `authGMWExecCutTarget.Tests`, `authGMW2WordOfBitOTExecCutSource` rejects
-- `feedbackEnv`, and no `Witness` from uncapped `authGMW2OfBitOTSource` into
-- `authGMWExecCutTarget` exists for `(doublingAdv, S)`.
private example (C : Finset (Fin 2)) :
    let S := compSim (authGMW2WordSimOfBitOT bitOTLinCap) doublingAdv
    (authGMW2WordOfBitOTExecCutSource msgPort).Eligible msgPort doublingAdv ∧
    (authGMW2OfBitOTSource msgPort).Tests (authGMWPartyPort 2) msgPort doublingAdv C feedbackEnv ∧
    Witness (authGMWPartyPort 2) msgPort (authGMW2OfBitOTSource msgPort)
      (authGMW2Target (List Bool) (List Bool)) (authGMW2WordProtocolOfBitOT bitOTLinCap)
      (fAuthGMWWord 2 bitOTLinCap).toProtocol doublingAdv S ∧
    S.IsPPT (authGMWIdealNetPort 2) msgPort ∧
    (authGMW2Target (List Bool) (List Bool)).Tests (authGMWPartyPort 2) msgPort S C feedbackEnv ∧
    ¬ AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) msgPort S C feedbackEnv ∧
    ¬ ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) msgPort
      (fAuthGMWWord 2 bitOTLinCap).toProtocol S C feedbackEnv ∧
    ¬ (authGMWExecCutTarget 2 bitOTLinCap msgPort).Tests (authGMWPartyPort 2) msgPort S C
      feedbackEnv ∧
    ¬ (authGMW2WordOfBitOTExecCutSource msgPort).Tests (authGMWPartyPort 2) msgPort doublingAdv
      C feedbackEnv ∧
    ¬ Nonempty (Witness (authGMWPartyPort 2) msgPort (authGMW2OfBitOTSource msgPort)
      (authGMWExecCutTarget 2 bitOTLinCap msgPort) (authGMW2WordProtocolOfBitOT bitOTLinCap)
      (fAuthGMWWord 2 bitOTLinCap).toProtocol doublingAdv S) := by
  intro S
  have hA : (authGMW2WordOfBitOTExecCutSource msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hUncappedZ : (authGMW2OfBitOTSource msgPort).Tests (authGMWPartyPort 2) msgPort
      doublingAdv C feedbackEnv :=
    ⟨feedbackEnv_isPPT, .inr ⟨0, fun κ z => by
      simpa only [Polynomial.eval_zero] using feedbackEnv_absorb_queryBounded C κ z⟩⟩
  have hnoCap : ¬ AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) msgPort S C
      feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrej : ¬ (authGMWExecCutTarget 2 bitOTLinCap msgPort).Tests (authGMWPartyPort 2) msgPort S
      C feedbackEnv := fun h => hnoCap h.2.1
  exact ⟨hA, hUncappedZ,
    authGMW2OfBitOTWitness_of_syncBarrier computable_bitOTLinCap msgPort hA,
    isPPT_compSim_authGMW2WordSimOfBitOT computable_bitOTLinCap hA.2,
    ⟨feedbackEnv_isPPT, trivial⟩, hnoCap, fun h => hnoCap h.1, hrej,
    fun h => hrej ((authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier
      computable_bitOTLinCap msgPort hA).carry C feedbackEnv h),
    fun ⟨w⟩ => hrej (w.carry C feedbackEnv hUncappedZ)⟩

end AuthGMW2WordOfBitOTExecCut

/-! ### 7. Explicit-broadcast `n`-party malicious GMW (`MaliciousGMWWordOfBC`) -/

section MaliciousGMWWordOfBC

open Cslib.Crypto.Protocols

/-- One-party, one-bit circuit computing `x₀ ∧ x₀ = x₀` with one gate (`n = 1` boundary). -/
private def idAndCircuit₁ : Circuits.Circuit Circuits.Boolean.signature (1 * 1) (1 * 1) where
  size := 1
  program := .gate .empty ⟨.and, fun _ => .input 0⟩
  outputs _ := .gate 0

/-- Slot-`0` `fMultiBCWord` broadcast query of party `0` at `n = 3`. -/
private def bcSlot0BroadcastQuery₃ :
    RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWBCRealQ 3) :=
  .inr (.inr (.inr (.sub 0 (.inl ((0 : Fin 3), (⟨0, 0⟩, .broadcast [true]))))))

/-- Outer scheduling `.recv` query activating party `1` to poll `openReady 0 0 1` at `n = 3`. -/
private def bcRecvQuery₃ :
    RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWBCRealQ 3) :=
  .inr (.inr (.inr (.outer (.recv (1 : Fin 3) (.openReady 0 0 1)))))

/-- Outer scheduling `.recv` query at `n = 1` polling `openReady 0 0 0`. -/
private def bcRecvQuery₁ :
    RoutedNetQ 1 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWBCRealQ 1) :=
  .inr (.inr (.inr (.outer (.recv (0 : Fin 1) (.openReady 0 0 0)))))

private theorem computable_sfeInput_queryOn (n : ℕ) [NeZero n] {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) (i : Fin n) :
    ComputableInPolyTime (fun a => (sfePartyPort n 1 1).query (i, .input fun _ => b a))
      enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((sfePartyPort n 1 1).query (i, .input fun _ => true)))
    (.const ((sfePartyPort n 1 1).query (i, .input fun _ => false))) using 2 with a
  cases b a <;> rfl

/-- Interactive environment over `maliciousGMWWordOfBCRealNetPort 3 1 1` that inputs its auxiliary
bit through party `2`, triggers slot-`0` `fMultiBCWord` broadcast and outer `.recv` activations
through the adversary, and polls party `2`'s output. -/
private def bcNetPollEnv₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWBCRealQ 3))
    (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWBCRealR 3)) := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inl ((2 : Fin 3), .input fun _ => z.headD false))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr bcSlot0BroadcastQuery₃)
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr bcRecvQuery₃)
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl ((2 : Fin 3), .query))
  pure (o.isSome || z.headD false)

private theorem bcNetPollEnv₃_isPPT :
    bcNetPollEnv₃.IsPPT (sfePartyPort 3 1 1) (maliciousGMWWordOfBCRealNetPort 3 1 1) := by
  let port := maliciousGMWWordOfBCRealNetPort 3 1 1
  let iE := WordInterface.exec (sfePartyPort 3 1 1) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_queryOn 3 hb 2) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query bcSlot0BroadcastQuery₃)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query bcRecvQuery₃)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 3 1 1).query ((2 : Fin 3), .query))) hlim
  have _ := (sfePartyPort 3 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 3 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((sfePartyPort 3 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bcNetPollEnv₃, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem bcNetPollEnv₃_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 3 1 1)
          (maliciousGMWWordOfBCRealNetPort 3 1 1)).requestCost
        (bcNetPollEnv₃ κ z) (B (κ, z)) := by
  let port := maliciousGMWWordOfBCRealNetPort 3 1 1
  have _ := computable_sfeInput_queryOn 3 (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 2
  exact ⟨fun p =>
      ((sfePartyPort 3 1 1).query ((2 : Fin 3), .input fun _ => p.2.headD false)).length + 1 +
      (((port.query bcSlot0BroadcastQuery₃).length + 1) +
      (((port.query bcRecvQuery₃).length + 1) +
      ((((sfePartyPort 3 1 1).query ((2 : Fin 3), .query)).length + 1) + 0))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Genuinely `(κ, z)`-scaling environment over `msgPort` for any `n ≥ 1`: inputs `z.headD false`
to party `0`, sends the `(κ + z.length)`-bit control word `encUnary κ ++ z`, and polls party `0`.
-/
private def bcScalingMsgEnv (n : ℕ) [NeZero n] :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _)
      (.inl ((0 : Fin n), .input fun _ => z.headD false))
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inr (encUnary κ ++ z))
    let o ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl ((0 : Fin n), .query))
    pure (o.isSome || z.headD false)

private theorem bcScalingMsgEnv_isPPT (n : ℕ) [NeZero n] :
    (bcScalingMsgEnv n).IsPPT (sfePartyPort n 1 1) msgPort := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) msgPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hsec : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam) encEnvParam encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).comp (by fun_prop)
  have hmsg : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam ++ e.aux)
      encEnvParam encBits :=
    hsec.bitsAppend (by fun_prop)
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_queryOn n hb 0) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hmsg hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort n 1 1).query ((0 : Fin n), .query))) hlim
  have _ := (sfePartyPort n 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort n 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e u => pure (((sfePartyPort n 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bcScalingMsgEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem bcScalingMsgEnv_cost (n : ℕ) [NeZero n] :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) msgPort).requestCost
        (bcScalingMsgEnv n κ z) (B (κ, z)) := by
  have _ := computable_sfeInput_queryOn n (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 0
  refine ⟨fun p =>
      ((sfePartyPort n 1 1).query ((0 : Fin n), .input fun _ => p.2.headD false)).length + 1 +
      (((msgPort.query (encUnary p.1 ++ p.2)).length + 1) +
      ((((sfePartyPort n 1 1).query ((0 : Fin n), .query)).length + 1) + 0)),
    ?_, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hlen (p : ℕ × List Bool) :
      (msgPort.query (encUnary p.1 ++ p.2)).length = p.1 + p.2.length := by
    simp only [msgPort, encBits, Function.Embedding.coeFn_mk, id_eq, List.length_append,
      encUnary_apply, List.length_replicate]
  simp only [hlen]
  realize_ppt

private theorem not_const_cost_bcScalingMsgEnv (n : ℕ) [NeZero n] (M : ℕ) :
    (¬ ∀ κ, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) msgPort).requestCost
        (bcScalingMsgEnv n κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) msgPort).requestCost
        (bcScalingMsgEnv n 0 z) M) := by
  have step (κ : ℕ) (z : List Bool)
      (h : OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort n 1 1) msgPort).requestCost
        (bcScalingMsgEnv n κ z) M) : κ + z.length + 1 ≤ M := by
    have h₁ := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 none
    have h₂ := (OracleComp.IsCostBounded.liftBind_iff.mp h₁).1
    simp only [WordInterface.exec, WordInterface.requestCost, WordInterface.sum, WordInterface.net,
      Sum.elim_inr, msgPort, encBits, Function.Embedding.coeFn_mk, id_eq, List.length_append,
      encUnary_apply, List.length_replicate] at h₂
    omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hM := step M [] (h M)
    simp only [List.length_nil] at hM
    omega
  · have hM := step 0 (List.replicate M true) (h (List.replicate M true))
    simp only [List.length_replicate] at hM
    omega

-- Positive non-vacuity at `n = 1` across arbitrary `Cset : Finset (Fin 1)` and arbitrary circuit
-- `C`: strict-PPT protocol and simulator certificates, unconditional single-party exactness
-- (`eval_exec_maliciousGMWWordOfBC_one_eq`), identically zero concrete error
-- `authGMWWordErr 1 (gmwCap 1 1 1 C) κ = 0`, and both uncapped and `Profile.execCut` concrete and
-- asymptotic witnesses on `idAndCircuit₁` and `C`.
private example (C : Circuits.Circuit Circuits.Boolean.signature (1 * 1) (1 * 1))
    (Cset : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    let port := maliciousGMWWordOfBCRealNetPort 1 1 1
    let π := maliciousGMWWordProtocolOfBC 1 1 1 C
    let F := (fsfe (MPC.circuitFunctionality 1 1 1 C)).toProtocol
    let S := maliciousGMWWordSimOfBC 1 1 1 C
    let D := dummyAdversary 1 (RoutedNetQ 1 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWBCRealQ 1))
      (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWBCRealR 1))
    let Z₁ : Environment 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _ := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 1 _ _ _ _) (.inr bcRecvQuery₁)
      pure true
    π.IsPPT (sfePartyPort 1 1 1) (maliciousGMWWordOfBCNetPort 1) ∧
    S.IsPPT (gmwAuthIdealNetPort 1 1 1) port ∧
    (maliciousGMWWordOfBCSource 1 1 1 port).Eligible port D ∧
    (exec π D Cset Z₁ κ z).eval = (exec F (compSim S D) Cset Z₁ κ z).eval ∧
    authGMWWordErr 1 (gmwCap 1 1 1 C) κ = 0 ∧
    (maliciousGMWWordOfBCExecCutSource 1 1 1 msgPort).Tests (sfePartyPort 1 1 1) msgPort
      (doublingAdv (n := 1)) Cset (bcScalingMsgEnv 1) ∧
    (maliciousGMWAuthExecCutTarget 1 1 1 idAndCircuit₁ msgPort).Tests (sfePartyPort 1 1 1) msgPort
      (compSim (maliciousGMWWordSimOfBC 1 1 1 idAndCircuit₁) (doublingAdv (n := 1))) Cset
      (bcScalingMsgEnv 1) := by
  intro port π F S D Z₁
  have hD : (maliciousGMWWordOfBCSource 1 1 1 port).Eligible port D :=
    maliciousGMWWordOfBCSource_eligible_dummy 1 1 1
  have hA : (maliciousGMWWordOfBCExecCutSource 1 1 1 msgPort).Eligible msgPort
      (doublingAdv (n := 1)) := ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hZ : (maliciousGMWWordOfBCExecCutSource 1 1 1 msgPort).Tests (sfePartyPort 1 1 1) msgPort
      (doublingAdv (n := 1)) Cset (bcScalingMsgEnv 1) :=
    ⟨bcScalingMsgEnv_isPPT 1, bcScalingMsgEnv_cost 1⟩
  refine ⟨maliciousGMWWordProtocolOfBC_isPPT_of_fixedFinite 1 1 1 C,
    maliciousGMWWordSimOfBC_isPPT_of_fixedFinite 1 1 1 C, hD,
    eval_exec_maliciousGMWWordOfBC_one_eq 1 1 C D Cset Z₁ κ z,
    by simp [authGMWWordErr], hZ, ?_⟩
  exact (maliciousGMWWordOfBC_execCut_admissible_witness_of_syncBarrier 1 1 1 idAndCircuit₁
    msgPort hA).carry Cset (bcScalingMsgEnv 1) hZ

-- Sharp `n = 0`, `Cset = ∅`, `Cset = Finset.univ`, and `n = 2` boundary checks:
-- pointwise bounds vanish at `n = 0` (where no `[NeZero n]` port exists), exact distributional
-- equality holds for `Cset = ∅` and `Cset = Finset.univ` at arbitrary `(n, wIn, wOut, C)`, while
-- `authGMWWordErr 2 (gmwCap 2 1 1 C) κ > 0` for `n = 2`.
private example (n wIn wOut : ℕ)
    (C : Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * wOut))
    (C₀ : Circuits.Circuit Circuits.Boolean.signature (0 * 1) (0 * 1))
    (C₂ : Circuits.Circuit Circuits.Boolean.signature (2 * 1) (2 * 1))
    {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (Z₀ : Environment 0 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (RoutedNetQ 0 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWBCRealQ 0))
      (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWBCRealR 0)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfBC 0 1 1 C₀)
        (fsfe (MPC.circuitFunctionality 0 1 1 C₀)).toProtocol
        (dummyAdversary 0 _ _) (maliciousGMWWordSimOfBC 0 1 1 C₀) ∅ Z₀ κ z = 0 ∧
    advantage (maliciousGMWWordProtocolOfBC n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) ∅ Z κ z ≤ 0 ∧
    (exec (maliciousGMWWordProtocolOfBC n wIn wOut C) A ∅ Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) ∅ Z κ z).eval ∧
    (exec (maliciousGMWWordProtocolOfBC n wIn wOut C) A Finset.univ Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) Finset.univ Z κ z).eval ∧
    0 < authGMWWordErr 2 (gmwCap 2 1 1 C₂) κ := by
  refine ⟨le_antisymm ?_ zero_le, ?_,
    eval_exec_maliciousGMWWordOfBC_eq_of_empty_or_univ n wIn wOut C A (.inl rfl) Z κ z,
    eval_exec_maliciousGMWWordOfBC_eq_of_empty_or_univ n wIn wOut C A (.inr rfl) Z κ z, ?_⟩
  · simpa using advantage_maliciousGMWWordOfBC_dummy_le 0 1 1 C₀ ∅ Z₀ κ z
  · simpa using advantage_maliciousGMWWordOfBC_compSim_le n wIn wOut C A ∅ Z κ z
  · have hcap : 0 < gmwCapVal 2 1 1 C₂ := by
      rw [gmwCapVal_eq]
      omega
    have hpow : (0 : NNReal) < (2 : NNReal)⁻¹ ^ (κ + 1) := by positivity
    have hmid : (0 : NNReal) < ((2 * (2 - 1) * (κ + 5) : ℕ) : NNReal) := by
      exact_mod_cast Nat.mul_pos (by decide : 0 < 2 * (2 - 1)) (Nat.succ_pos _)
    exact mul_pos (mul_pos (by exact_mod_cast hcap) hmid) hpow

-- End-to-end positive non-vacuity at `n = 3` on `andOrCircuit₃` for every `Cset : Finset (Fin 3)`
-- over `maliciousGMWWordOfBCRealNetPort 3 1 1` with interactive broadcast/recv environment
-- `bcNetPollEnv₃`: covers concrete and asymptotic uncapped and `Profile.execCut` witnesses,
-- real-side `ExecCap`, closed ideal and real `IsPPT encBool` laws, and negligible sampled
-- advantage under `draw κ := pure (encUnary κ)`.
private example (Cset : Finset (Fin 3)) :
    let port := maliciousGMWWordOfBCRealNetPort 3 1 1
    let D := dummyAdversary 3 (RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWBCRealQ 3))
      (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWBCRealR 3))
    let π := maliciousGMWWordProtocolOfBC 3 1 1 andOrCircuit₃
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol
    let S := maliciousGMWWordSimOfBC 3 1 1 andOrCircuit₃
    let draw : Sampler := fun κ => pure (encUnary κ)
    (maliciousGMWWordOfBCSource 3 1 1 port).Eligible port D ∧
    (maliciousGMWWordOfBCExecCutSource 3 1 1 port).Tests (sfePartyPort 3 1 1) port D Cset
      bcNetPollEnv₃ ∧
    (maliciousGMWAuthTarget 3 1 1 _ _).Tests (sfePartyPort 3 1 1) port S Cset bcNetPollEnv₃ ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ port).Tests (sfePartyPort 3 1 1) port S
      Cset bcNetPollEnv₃ ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ port).Tests (sfePartyPort 3 1 1) port
      (compSim S D) Cset bcNetPollEnv₃ ∧
    (ConcreteWitness (maliciousGMWWordOfBCRuntimeSource 3 1 1 port)
      (ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) port
        (maliciousGMWAuthTarget 3 1 1 _ _) (fun _ => 0))
      π F D (compSim S D) (fun _ b => b)
      (fun κ _ => authGMWWordErr 3 (gmwCap 3 1 1 andOrCircuit₃) κ)) ∧
    (ConcreteWitness (maliciousGMWWordOfBCExecCutRuntimeSource 3 1 1 port)
      (ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) port
        (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ port) (fun _ => 0))
      π F D (compSim S D) (fun _ b => b)
      (fun κ _ => authGMWWordErr 3 (gmwCap 3 1 1 andOrCircuit₃) κ)) ∧
    ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfBCNetPort 3) port π D Cset bcNetPollEnv₃ ∧
    IsPPT encBool (fun κ z => exec F S Cset bcNetPollEnv₃ κ z) ∧
    IsPPT encBool (fun κ z => exec F (compSim S D) Cset bcNetPollEnv₃ κ z) ∧
    IsPPT encBool (fun κ z => exec π D Cset bcNetPollEnv₃ κ z) ∧
    Crypto.Negligible (fun κ => Crypto.Game.advantage
      (sampled (exec π D Cset bcNetPollEnv₃) draw κ)
      (sampled (exec F S Cset bcNetPollEnv₃) draw κ)) ∧
    Crypto.Negligible (fun κ => Crypto.Game.advantage
      (sampled (exec π D Cset bcNetPollEnv₃) draw κ)
      (sampled (exec F (compSim S D) Cset bcNetPollEnv₃) draw κ)) := by
  intro port D π F S draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have hD : (maliciousGMWWordOfBCExecCutSource 3 1 1 port).Eligible port D :=
    maliciousGMWWordOfBCSource_eligible_dummy 3 1 1
  have hZ : (maliciousGMWWordOfBCExecCutSource 3 1 1 port).Tests (sfePartyPort 3 1 1) port D
      Cset bcNetPollEnv₃ := ⟨bcNetPollEnv₃_isPPT, bcNetPollEnv₃_cost⟩
  have hdummyUncapped := maliciousGMWWordOfBCDummyWitness_of_syncBarrier 3 1 1 andOrCircuit₃
  have hdummy := maliciousGMWWordOfBC_execCut_dummy_witness_of_syncBarrier 3 1 1 andOrCircuit₃
  have hadm := maliciousGMWWordOfBC_execCut_admissible_witness_of_syncBarrier 3 1 1 andOrCircuit₃
    port hD
  exact ⟨hD, hZ, hdummyUncapped.carry Cset bcNetPollEnv₃ ⟨bcNetPollEnv₃_isPPT, trivial⟩,
    hdummy.carry Cset bcNetPollEnv₃ hZ, hadm.carry Cset bcNetPollEnv₃ hZ,
    maliciousGMWWordOfBC_concreteWitness_of_syncBarrier 3 1 1 andOrCircuit₃ port hD,
    maliciousGMWWordOfBC_execCut_concreteWitness_of_syncBarrier 3 1 1 andOrCircuit₃ port hD,
    execCap_maliciousGMWWordProtocolOfBC_of_cost 3 1 1 andOrCircuit₃ hD.1 hD.2.requestCostBounded
      Cset bcNetPollEnv₃ hZ.2,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite 3 1 1 andOrCircuit₃).toProtocol hZ,
    isPPT_ideal_exec_maliciousGMWWordOfBC_of_cost 3 1 1 andOrCircuit₃ hD.1 hD.2.requestCostBounded
      Cset hZ.1 hZ.2,
    isPPT_real_exec_maliciousGMWWordOfBC_of_cost 3 1 1 andOrCircuit₃ hD.1 hD.2.requestCostBounded
      Cset hZ.1 hZ.2,
    hdummy.close Cset bcNetPollEnv₃ hZ draw hdraw,
    hadm.close Cset bcNetPollEnv₃ hZ draw hdraw⟩

-- Polymorphic concrete `RuntimeBudget` and asymptotic `EmulatesOn` (both uncapped and
-- `Profile.execCut`) for arbitrary `n ≥ 1`, `wIn`, `wOut`, `C`, and arbitrary `control`.
private example (n wIn wOut : ℕ) [NeZero n]
    (C : Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    ConcreteEmulates (maliciousGMWWordOfBCRuntimeSource n wIn wOut control)
      (ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) ∧
    EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBCSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol ∧
    ConcreteEmulates (maliciousGMWWordOfBCExecCutRuntimeSource n wIn wOut control)
      (ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) ∧
    EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBCExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  ⟨maliciousGMWWordOfBC_concreteEmulates_of_syncBarrier n wIn wOut C control,
    maliciousGMWWordOfBC_emulatesOn_admissible_of_syncBarrier n wIn wOut C control,
    maliciousGMWWordOfBC_execCut_concreteEmulates_of_syncBarrier n wIn wOut C control,
    maliciousGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier n wIn wOut C control⟩

-- Non-steady adversary (`stashAdv`) + genuinely `(κ, z)`-scaling environment (`bcScalingMsgEnv 3`):
-- `stashAdv` polling slot-`0` `fMultiBCWord` fails `SteadyAdversaryAdmissible` (hence is ineligible
-- for `maliciousGMWWordOfBCExecCutSource`), `bcScalingMsgEnv 3` has no constant request-cost bound
-- in either `κ` or `z`, yet `execCap_maliciousGMWWordProtocolOfBC_of_cost`,
-- `isPPT_ideal_exec_maliciousGMWWordOfBC_of_cost`, and
-- `isPPT_real_exec_maliciousGMWWordOfBC_of_cost` all hold across every static corruption set.
private example (Cset : Finset (Fin 3)) (M : ℕ) :
    let port := maliciousGMWWordOfBCRealNetPort 3 1 1
    let A : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (Unit ⊕ AuthGMWBCRealQ 3) (Unit ⊕ AuthGMWBCRealR 3) (List Bool) (List Bool) :=
      stashAdv port bcSlot0BroadcastQuery₃
    ¬ SteadyAdversaryAdmissible port msgPort A ∧
    ¬ (maliciousGMWWordOfBCExecCutSource 3 1 1 msgPort).Eligible msgPort A ∧
    (¬ ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 3 1 1) msgPort).requestCost
      (bcScalingMsgEnv 3 κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 3 1 1) msgPort).requestCost
      (bcScalingMsgEnv 3 0 z) M) ∧
    ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfBCNetPort 3) msgPort
      (maliciousGMWWordProtocolOfBC 3 1 1 andOrCircuit₃) A Cset (bcScalingMsgEnv 3) ∧
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol
      (compSim (maliciousGMWWordSimOfBC 3 1 1 andOrCircuit₃) A) Cset (bcScalingMsgEnv 3) κ z) ∧
    IsPPT encBool (fun κ z => exec (maliciousGMWWordProtocolOfBC 3 1 1 andOrCircuit₃) A Cset
      (bcScalingMsgEnv 3) κ z) := by
  intro port A
  have hnot : ¬ SteadyAdversaryAdmissible port msgPort A :=
    not_steady_stashAdv port _
      (r := fun k => .inr (.inr (.inr (.inr ⟨(0 : Fin (pairCount 3 + 2)),
        .inl (some (.delivered (some (List.replicate k true))))⟩))))
      fun _ _ h => by
        have h₁ := eq_of_heq
          (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2
        have h₂ := BroadcastOutput.delivered.inj (Option.some.inj (Sum.inl.inj h₁))
        have h₃ := congrArg List.length (Option.some.inj h₂)
        simpa using h₃
  have hA : A.IsPPT port msgPort := stashAdv_isPPT port _
  have hAcost : AdversaryRequestCostBounded port msgPort A := stashAdv_cost port _
  have hZ := bcScalingMsgEnv_isPPT 3
  have hcost := bcScalingMsgEnv_cost 3
  have hscale := not_const_cost_bcScalingMsgEnv 3 M
  exact ⟨hnot, fun h => hnot h.2, hscale.1, hscale.2,
    execCap_maliciousGMWWordProtocolOfBC_of_cost 3 1 1 andOrCircuit₃ hA hAcost Cset
      (bcScalingMsgEnv 3) hcost,
    isPPT_ideal_exec_maliciousGMWWordOfBC_of_cost 3 1 1 andOrCircuit₃ hA hAcost Cset hZ hcost,
    isPPT_real_exec_maliciousGMWWordOfBC_of_cost 3 1 1 andOrCircuit₃ hA hAcost Cset hZ hcost⟩

-- Negative `#10521` echo-doubling separation at `n = 3` (`andOrCircuit₃`) for every `Cset`:
-- `doublingAdv` + `feedbackEnv` is admitted by uncapped `maliciousGMWWordOfBCSource` and
-- `maliciousGMWAuthTarget` with an uncapped `Witness`, yet `S := compSim ... doublingAdv` fails
-- `AdversaryCap`, `ExecCap`, and `maliciousGMWAuthExecCutTarget.Tests`,
-- `maliciousGMWWordOfBCExecCutSource` rejects `feedbackEnv`, and no `Witness` from uncapped
-- `maliciousGMWWordOfBCSource` into `maliciousGMWAuthExecCutTarget` exists for `(doublingAdv, S)`.
private example (Cset : Finset (Fin 3)) :
    let S := compSim (maliciousGMWWordSimOfBC 3 1 1 andOrCircuit₃) doublingAdv
    (maliciousGMWWordOfBCExecCutSource 3 1 1 msgPort).Eligible msgPort doublingAdv ∧
    (maliciousGMWWordOfBCSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort doublingAdv
      Cset feedbackEnv ∧
    Witness (sfePartyPort 3 1 1) msgPort (maliciousGMWWordOfBCSource 3 1 1 msgPort)
      (maliciousGMWAuthTarget 3 1 1 (List Bool) (List Bool))
      (maliciousGMWWordProtocolOfBC 3 1 1 andOrCircuit₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol doublingAdv S ∧
    S.IsPPT (gmwAuthIdealNetPort 3 1 1) msgPort ∧
    (maliciousGMWAuthTarget 3 1 1 (List Bool) (List Bool)).Tests (sfePartyPort 3 1 1) msgPort S
      Cset feedbackEnv ∧
    ¬ AdversaryCap (sfePartyPort 3 1 1) (gmwAuthIdealNetPort 3 1 1) msgPort S Cset feedbackEnv ∧
    ¬ ExecCap (sfePartyPort 3 1 1) (sfeBackPort 3) msgPort
      (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol S Cset feedbackEnv ∧
    ¬ (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ msgPort).Tests (sfePartyPort 3 1 1)
      msgPort S Cset feedbackEnv ∧
    ¬ (maliciousGMWWordOfBCExecCutSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort
      doublingAdv Cset feedbackEnv ∧
    ¬ Nonempty (Witness (sfePartyPort 3 1 1) msgPort (maliciousGMWWordOfBCSource 3 1 1 msgPort)
      (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ msgPort)
      (maliciousGMWWordProtocolOfBC 3 1 1 andOrCircuit₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit₃)).toProtocol doublingAdv S) := by
  intro S
  have hA : (maliciousGMWWordOfBCExecCutSource 3 1 1 msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hUncappedZ : (maliciousGMWWordOfBCSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort
      doublingAdv Cset feedbackEnv := ⟨feedbackEnv_isPPT, trivial⟩
  have hnoCap : ¬ AdversaryCap (sfePartyPort 3 1 1) (gmwAuthIdealNetPort 3 1 1) msgPort S Cset
      feedbackEnv :=
    not_adversaryCap_feedbackEnv Cset fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrej : ¬ (maliciousGMWAuthExecCutTarget 3 1 1 andOrCircuit₃ msgPort).Tests
      (sfePartyPort 3 1 1) msgPort S Cset feedbackEnv := fun h => hnoCap h.2.1
  exact ⟨hA, hUncappedZ,
    maliciousGMWWordOfBCWitness_of_syncBarrier 3 1 1 andOrCircuit₃ msgPort hA,
    isPPT_compSim_maliciousGMWWordSimOfBC_of_fixedFinite 3 1 1 andOrCircuit₃ hA.2,
    ⟨feedbackEnv_isPPT, trivial⟩, hnoCap, fun h => hnoCap h.1, hrej,
    fun h => hrej ((maliciousGMWWordOfBC_execCut_admissible_witness_of_syncBarrier 3 1 1
      andOrCircuit₃ msgPort hA).carry Cset feedbackEnv h),
    fun ⟨w⟩ => hrej (w.carry Cset feedbackEnv hUncappedZ)⟩

-- Single-party (`n = 1`) echo-doubling separation: even where `authGMWWordErr 1 = 0`,
-- `Profile.execCut` rejects `compSim (maliciousGMWWordSimOfBC 1 1 1 idAndCircuit₁) doublingAdv`
-- against `feedbackEnv` across every `Cset : Finset (Fin 1)`.
private example (Cset : Finset (Fin 1)) :
    let S := compSim (maliciousGMWWordSimOfBC 1 1 1 idAndCircuit₁) doublingAdv
    (maliciousGMWWordOfBCSource 1 1 1 msgPort).Tests (sfePartyPort 1 1 1) msgPort doublingAdv
      Cset feedbackEnv ∧
    ¬ (maliciousGMWAuthExecCutTarget 1 1 1 idAndCircuit₁ msgPort).Tests (sfePartyPort 1 1 1)
      msgPort S Cset feedbackEnv ∧
    ¬ (maliciousGMWWordOfBCExecCutSource 1 1 1 msgPort).Tests (sfePartyPort 1 1 1) msgPort
      doublingAdv Cset feedbackEnv := by
  intro S
  have hA : (maliciousGMWWordOfBCExecCutSource 1 1 1 msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hrej : ¬ (maliciousGMWAuthExecCutTarget 1 1 1 idAndCircuit₁ msgPort).Tests
      (sfePartyPort 1 1 1) msgPort S Cset feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv Cset (fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1
  exact ⟨⟨feedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ((maliciousGMWWordOfBC_execCut_admissible_witness_of_syncBarrier 1 1 1
      idAndCircuit₁ msgPort hA).carry Cset feedbackEnv h)⟩

end MaliciousGMWWordOfBC

/-! ### 8. Execution-capped two-party authenticated GMW over `(fHComAndWord, fMulOTWord)` -/

section AuthGMW2WordOfHComAndExecCut

open Cslib.Crypto
open scoped NNReal

/-- `bitOTAGMWExecCutEnvOn` instantiated at a wire-start activation on
`authGMW2OfHComAndRealNetPort`. -/
private abbrev hcomAndAGMWExecCutEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR) :=
  bitOTAGMWExecCutEnvOn (.inr (.inl (.startWire 0 0 (.input 0))))

/-- Genuinely `(κ, z)`-scaling environment over `msgPort` for two-party `fAuthGMWWord 2`: commits
`z.headD false` on wire `0`, sends the `(κ + z.length)`-bit control word `encUnary κ ++ z` through
the adversary, and polls opening wire `0`. -/
private def hcomAndScalingMsgEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool) := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .commitInput 0 0 (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (encUnary κ ++ z))
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .queryOpen 0))
  pure (o.isSome || z.headD false)

private theorem hcomAndScalingMsgEnv_isPPT :
    hcomAndScalingMsgEnv.IsPPT (authGMWPartyPort 2) msgPort := by
  let iE := WordInterface.exec (authGMWPartyPort 2) msgPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hsec : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam) encEnvParam encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).comp (by fun_prop)
  have hmsg : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam ++ e.aux)
      encEnvParam encBits := hsec.bitsAppend (by fun_prop)
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_authGMW2Commit_query hb) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hmsg hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0))) hlim
  have _ := (authGMWPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort 2).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e u => pure (((authGMWPartyPort 2).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [hcomAndScalingMsgEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem hcomAndScalingMsgEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) msgPort).requestCost
        (hcomAndScalingMsgEnv κ z) (B (κ, z)) := by
  have _ := computable_authGMW2Commit_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt)
  refine ⟨fun p =>
      ((authGMWPartyPort 2).query ((0 : Fin 2), .commitInput 0 0 (p.2.headD false))).length + 1 +
      (((msgPort.query (encUnary p.1 ++ p.2)).length + 1) +
      ((((authGMWPartyPort 2).query ((0 : Fin 2), .queryOpen 0)).length + 1) + 0)),
    ?_, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hlen (p : ℕ × List Bool) :
      (msgPort.query (encUnary p.1 ++ p.2)).length = p.1 + p.2.length := by
    simp only [msgPort, encBits, Function.Embedding.coeFn_mk, id_eq, List.length_append,
      encUnary_apply, List.length_replicate]
  simp only [hlen]
  realize_ppt

private theorem not_const_cost_hcomAndScalingMsgEnv (M : ℕ) :
    (¬ ∀ κ, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) msgPort).requestCost
        (hcomAndScalingMsgEnv κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) msgPort).requestCost
        (hcomAndScalingMsgEnv 0 z) M) := by
  have step (κ : ℕ) (z : List Bool)
      (h : OracleComp.IsCostBounded (WordInterface.exec (authGMWPartyPort 2) msgPort).requestCost
        (hcomAndScalingMsgEnv κ z) M) : κ + z.length + 1 ≤ M := by
    have h₁ := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 none
    have h₂ := (OracleComp.IsCostBounded.liftBind_iff.mp h₁).1
    simp only [WordInterface.exec, WordInterface.requestCost, WordInterface.sum, WordInterface.net,
      Sum.elim_inr, msgPort, encBits, Function.Embedding.coeFn_mk, id_eq, List.length_append,
      encUnary_apply, List.length_replicate] at h₂
    omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hM := step M [] (h M)
    simp only [List.length_nil] at hM
    omega
  · have hM := step 0 (List.replicate M true) (h (List.replicate M true))
    simp only [List.length_replicate] at hM
    omega

-- Positive non-vacuity across all four static corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}` at
-- `bitOTLinCap κ = κ + 2`: interactive poly-cost environment admission, `authGMWExecCutTarget`
-- target admission for both dummy and composed simulators, real-side `ExecCap`, closed strict-PPT
-- output laws (`IsPPT encBool`) for untruncated ideal and real executions, and negligible sampled
-- advantage under `bitOTUnaryDraw`.
private example (C : Finset (Fin 2)) :
    let port := authGMW2OfHComAndRealNetPort
    let D := dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR)
    (authGMW2WordOfHComAndExecCutSource port).Eligible port D ∧
    (authGMW2WordOfHComAndExecCutSource port).Tests (authGMWPartyPort 2) port D C
      hcomAndAGMWExecCutEnv ∧
    (authGMWExecCutTarget 2 bitOTLinCap port).Tests (authGMWPartyPort 2) port
      (authGMW2WordSimOfHComAnd bitOTLinCap) C hcomAndAGMWExecCutEnv ∧
    (authGMWExecCutTarget 2 bitOTLinCap port).Tests (authGMWPartyPort 2) port
      (compSim (authGMW2WordSimOfHComAnd bitOTLinCap) D) C hcomAndAGMWExecCutEnv ∧
    ExecCap (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort port
      (authGMW2WordProtocolOfHComAnd bitOTLinCap) D C hcomAndAGMWExecCutEnv ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
      (authGMW2WordSimOfHComAnd bitOTLinCap) C hcomAndAGMWExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
      (compSim (authGMW2WordSimOfHComAnd bitOTLinCap) D) C hcomAndAGMWExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHComAnd bitOTLinCap)
      D C hcomAndAGMWExecCutEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (sampled (exec (authGMW2WordProtocolOfHComAnd bitOTLinCap) D C hcomAndAGMWExecCutEnv)
        bitOTUnaryDraw κ)
      (sampled (exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (authGMW2WordSimOfHComAnd bitOTLinCap) C hcomAndAGMWExecCutEnv) bitOTUnaryDraw κ)) ∧
    Negligible (fun κ => Game.advantage
      (sampled (exec (authGMW2WordProtocolOfHComAnd bitOTLinCap) D C hcomAndAGMWExecCutEnv)
        bitOTUnaryDraw κ)
      (sampled (exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
        (compSim (authGMW2WordSimOfHComAnd bitOTLinCap) D) C hcomAndAGMWExecCutEnv)
        bitOTUnaryDraw κ)) := by
  intro port D
  have hcapBin : ComputableInPolyTime bitOTLinCap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp computable_bitOTLinCap
  have hcapPoly : PolynomiallyBounded bitOTLinCap := computable_bitOTLinCap.polynomiallyBounded
  have hD : (authGMW2WordOfHComAndExecCutSource port).Eligible port D :=
    authGMW2OfHComAndSource_eligible_dummy
  have hZ : (authGMW2WordOfHComAndExecCutSource port).Tests (authGMWPartyPort 2) port D C
      hcomAndAGMWExecCutEnv :=
    ⟨bitOTAGMWExecCutEnvOn_isPPT port _, bitOTAGMWExecCutEnvOn_cost port _⟩
  have hdummy := authGMW2WordOfHComAnd_execCut_dummy_witness_of_syncBarrier hcapBin hcapPoly
  have hadm := authGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier hcapBin hcapPoly
    port hD
  exact ⟨hD, hZ, hdummy.carry C hcomAndAGMWExecCutEnv hZ, hadm.carry C hcomAndAGMWExecCutEnv hZ,
    execCap_authGMW2WordProtocolOfHComAnd_of_cost hcapBin hD.1 hD.2.requestCostBounded C
      hcomAndAGMWExecCutEnv hZ.2,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (authGMWInputPort 2))
      (fAuthGMWWord_isPPT 2 hcapBin).toProtocol hZ,
    isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut hcapBin hD.1 hD.2.requestCostBounded C hZ.1 hZ.2,
    isPPT_real_exec_authGMW2WordOfHComAnd_execCut hcapBin hD.1 hD.2.requestCostBounded C hZ.1 hZ.2,
    hdummy.close C hcomAndAGMWExecCutEnv hZ bitOTUnaryDraw bitOTUnaryDraw_isPPT,
    hadm.close C hcomAndAGMWExecCutEnv hZ bitOTUnaryDraw bitOTUnaryDraw_isPPT⟩

-- Polymorphic control-port emulation at `bitOTLinCap` and the `cap = fun _ => 0` boundary, exact
-- distributional equality at `∅` and `{0, 1}`, and a nontrivial `(0, 1)` error witness at `κ = 10`.
private example {Q R : Type} (control : WordPort Q R) (κ : ℕ) (z : List Bool) :
    EmulatesOn (authGMWPartyPort 2) control (authGMW2WordOfHComAndExecCutSource control)
        (authGMWExecCutTarget 2 bitOTLinCap control)
        (authGMW2WordProtocolOfHComAnd bitOTLinCap) (fAuthGMWWord 2 bitOTLinCap).toProtocol ∧
      EmulatesOn (authGMWPartyPort 2) control (authGMW2WordOfHComAndExecCutSource control)
        (authGMWExecCutTarget 2 (fun _ => 0) control)
        (authGMW2WordProtocolOfHComAnd fun _ => 0) (fAuthGMWWord 2 fun _ => 0).toProtocol ∧
      (exec (authGMW2WordProtocolOfHComAnd fun _ => 0) (dummyAdversary 2 _ _) ∅
        hcomAndAGMWExecCutEnv κ z).eval =
        (exec (fAuthGMWWord 2 fun _ => 0).toProtocol (authGMW2WordSimOfHComAnd fun _ => 0) ∅
          hcomAndAGMWExecCutEnv κ z).eval ∧
      (exec (authGMW2WordProtocolOfHComAnd bitOTLinCap) (dummyAdversary 2 _ _) {0, 1}
        hcomAndAGMWExecCutEnv κ z).eval =
        (exec (fAuthGMWWord 2 bitOTLinCap).toProtocol (authGMW2WordSimOfHComAnd bitOTLinCap)
          {0, 1} hcomAndAGMWExecCutEnv κ z).eval ∧
      0 < (authGMW2MulCap bitOTLinCap 10 : ℝ≥0) * ((10 + 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (10 + 1) ∧
      (authGMW2MulCap bitOTLinCap 10 : ℝ≥0) * ((10 + 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (10 + 1) < 1 := by
  have hcapBin : ComputableInPolyTime bitOTLinCap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp computable_bitOTLinCap
  have hzero : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encNat := .const 0
  refine ⟨authGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier hcapBin
      computable_bitOTLinCap.polynomiallyBounded control,
    authGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier hzero
      (by fun_prop) control,
    eval_exec_authGMW2WordProtocolOfHComAnd_eq (fun _ => 0) (by decide) _ κ z,
    eval_exec_authGMW2WordProtocolOfHComAnd_eq bitOTLinCap (by decide) _ κ z, ?_, ?_⟩ <;>
    norm_num [authGMW2MulCap, bitOTLinCap]

-- Super-polynomial (`2 ^ κ`) and doubly exponential (`2 ^ (2 ^ κ)`) schedule checks: ideal caps
-- hold unconditionally at `2 ^ (2 ^ κ)`; real-side `ExecCap` and closed ideal/real `IsPPT` laws
-- hold at `2 ^ κ` without `PolynomiallyBounded cap`; and the statistical error bound at `2 ^ κ`
-- is not negligible (showing `PolynomiallyBounded cap` is required for asymptotic emulation).
private example (C : Finset (Fin 2)) :
    let towerCap : ℕ → ℕ := fun κ => 2 ^ (2 ^ κ)
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let port := authGMW2OfHComAndRealNetPort
    let D := dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR)
    let S := authGMW2WordSimOfHComAnd expCap
    ProtocolCap (authGMWPartyPort 2) (authGMWBackPort 2)
        (fAuthGMWWord 2 towerCap).toProtocol S C hcomAndAGMWExecCutEnv ∧
      ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) port
        (fAuthGMWWord 2 towerCap).toProtocol S C hcomAndAGMWExecCutEnv ∧
      ((authGMWExecCutTarget 2 towerCap port).Tests (authGMWPartyPort 2) port S C
          hcomAndAGMWExecCutEnv ↔
        hcomAndAGMWExecCutEnv.IsPPT (authGMWPartyPort 2) port ∧
          AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) port S C
            hcomAndAGMWExecCutEnv) ∧
      ExecCap (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort port
        (authGMW2WordProtocolOfHComAnd expCap) D C hcomAndAGMWExecCutEnv ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 expCap).toProtocol (compSim S D) C
        hcomAndAGMWExecCutEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHComAnd expCap) D C
        hcomAndAGMWExecCutEnv κ z) ∧
      ¬ Negligible (fun κ => (authGMW2MulCap expCap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro towerCap expCap port D S
  have hexp : ComputableInPolyTime expCap encUnary encNat := .binary_two_pow
  have hD := authGMW2OfHComAndSource_eligible_dummy
  have hZ : hcomAndAGMWExecCutEnv.IsPPT (authGMWPartyPort 2) port :=
    bitOTAGMWExecCutEnvOn_isPPT port _
  have hcost := bitOTAGMWExecCutEnvOn_cost port (.inr (.inl (.startWire 0 0 (.input 0))))
  refine ⟨protocolCap_fAuthGMWWord 2 _ S C _,
    execCap_fAuthGMWWord_of_cost 2 _ (authGMW2WordSimOfHComAnd_isPPT hexp) C _ hcost,
    tests_authGMWExecCutTarget_iff 2 _ _ _ C _,
    execCap_authGMW2WordProtocolOfHComAnd_of_cost hexp hD.1 hD.2.requestCostBounded C _ hcost,
    isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut hexp hD.1 hD.2.requestCostBounded C hZ hcost,
    isPPT_real_exec_authGMW2WordOfHComAnd_execCut hexp hD.1 hD.2.requestCostBounded C hZ hcost,
    fun hneg => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hneg 0) (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1)))
  have hlt := hN N le_rfl
  simp only [Set.mem_Iio, pow_zero, one_mul] at hlt
  have hpow : (2 : ℝ≥0) ^ N * (2 : ℝ≥0)⁻¹ ^ (N + 1) = (2 : ℝ≥0)⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  have hge : (1 : ℝ≥0) ≤ (authGMW2MulCap expCap N : ℝ≥0) * ((N + 2 : ℕ) : ℝ≥0) *
      (2 : ℝ≥0)⁻¹ ^ (N + 1) := by
    calc (1 : ℝ≥0) ≤ (6 * (2 : ℝ≥0) ^ N) * (1 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (N + 1) := by
          rw [mul_one, mul_assoc, hpow]
          norm_num
      _ ≤ (6 * (2 : ℝ≥0) ^ N + 1) * ((N + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (N + 1) := by
          gcongr
          · exact le_self_add
          · exact_mod_cast (by omega : 1 ≤ N + 2)
      _ = _ := by
          simp only [authGMW2MulCap, expCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat, Nat.cast_one]
  exact not_lt_of_ge hge hlt

-- Non-steady adversary (`stashAdv`) + genuinely `(κ, z)`-scaling environment
-- (`hcomAndScalingMsgEnv`): `stashAdv` polling slot-`0` `fHComAndWord` fails
-- `SteadyAdversaryAdmissible` (hence is ineligible for `authGMW2WordOfHComAndExecCutSource`),
-- `hcomAndScalingMsgEnv` exceeds every constant request-cost bound `M` in both `κ` and `z`, yet
-- real-side `ExecCap`, ideal composed `ExecCap`, and both untruncated closed `IsPPT encBool` laws
-- hold across all four static corruption sets at both linear `bitOTLinCap` and super-polynomial
-- `2 ^ κ`.
private example (C : Finset (Fin 2)) (M : ℕ) :
    let port := authGMW2OfHComAndRealNetPort
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
        AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR (List Bool) (List Bool) :=
      stashAdv port (.inr (.inr (.inr (.sub 0 (.inl ((0 : Fin 2), .queryCommit 0))))))
    ¬ SteadyAdversaryAdmissible port msgPort A ∧
    ¬ (authGMW2WordOfHComAndExecCutSource msgPort).Eligible msgPort A ∧
    (¬ ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort 2) msgPort).requestCost
      (hcomAndScalingMsgEnv κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort 2) msgPort).requestCost
      (hcomAndScalingMsgEnv 0 z) M) ∧
    ExecCap (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort msgPort
      (authGMW2WordProtocolOfHComAnd bitOTLinCap) A C hcomAndScalingMsgEnv ∧
    ExecCap (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort msgPort
      (authGMW2WordProtocolOfHComAnd expCap) A C hcomAndScalingMsgEnv ∧
    ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) msgPort
      (fAuthGMWWord 2 expCap).toProtocol
      (compSim (authGMW2WordSimOfHComAnd expCap) A) C hcomAndScalingMsgEnv ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol
      (compSim (authGMW2WordSimOfHComAnd bitOTLinCap) A) C hcomAndScalingMsgEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHComAnd bitOTLinCap)
      A C hcomAndScalingMsgEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 expCap).toProtocol
      (compSim (authGMW2WordSimOfHComAnd expCap) A) C hcomAndScalingMsgEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHComAnd expCap)
      A C hcomAndScalingMsgEnv κ z) := by
  intro port expCap A
  have hcapBin : ComputableInPolyTime bitOTLinCap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp computable_bitOTLinCap
  have hexp : ComputableInPolyTime expCap encUnary encNat := .binary_two_pow
  have hnot : ¬ SteadyAdversaryAdmissible port msgPort A :=
    not_steady_stashAdv port _
      (r := fun k => .inr (.inr (.inr (.inr ⟨(0 : Fin 2), .inl (some (.committed k))⟩))))
      fun _ _ h => by
        have h₁ := eq_of_heq
          (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2
        exact HComAndOutput.committed.inj (Option.some.inj (Sum.inl.inj h₁))
  have hA : A.IsPPT port msgPort := stashAdv_isPPT port _
  have hAcost : AdversaryRequestCostBounded port msgPort A := stashAdv_cost port _
  have hscale := not_const_cost_hcomAndScalingMsgEnv M
  exact ⟨hnot, fun h => hnot h.2, hscale.1, hscale.2,
    execCap_authGMW2WordProtocolOfHComAnd_of_cost hcapBin hA hAcost C _ hcomAndScalingMsgEnv_cost,
    execCap_authGMW2WordProtocolOfHComAnd_of_cost hexp hA hAcost C _ hcomAndScalingMsgEnv_cost,
    execCap_fAuthGMWWord_compSim_of_cost 2 expCap (authGMW2WordSimOfHComAnd_isPPT hexp) hA hAcost
      C _ hcomAndScalingMsgEnv_cost,
    isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut hcapBin hA hAcost C hcomAndScalingMsgEnv_isPPT
      hcomAndScalingMsgEnv_cost,
    isPPT_real_exec_authGMW2WordOfHComAnd_execCut hcapBin hA hAcost C hcomAndScalingMsgEnv_isPPT
      hcomAndScalingMsgEnv_cost,
    isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut hexp hA hAcost C hcomAndScalingMsgEnv_isPPT
      hcomAndScalingMsgEnv_cost,
    isPPT_real_exec_authGMW2WordOfHComAnd_execCut hexp hA hAcost C hcomAndScalingMsgEnv_isPPT
      hcomAndScalingMsgEnv_cost⟩

-- Negative `#10521` echo-doubling separation across every static corruption set `C`, plus positive
-- pairing of the same `doublingAdv` with the genuinely `(κ, z)`-scaling `hcomAndScalingMsgEnv`.
private example (C : Finset (Fin 2)) :
    let S := compSim (authGMW2WordSimOfHComAnd bitOTLinCap) doublingAdv
    (authGMW2WordOfHComAndExecCutSource msgPort).Eligible msgPort doublingAdv ∧
    (authGMW2OfHComAndSource msgPort).Tests (authGMWPartyPort 2) msgPort doublingAdv C feedbackEnv ∧
    Witness (authGMWPartyPort 2) msgPort (authGMW2OfHComAndSource msgPort)
      (authGMW2Target (List Bool) (List Bool)) (authGMW2WordProtocolOfHComAnd bitOTLinCap)
      (fAuthGMWWord 2 bitOTLinCap).toProtocol doublingAdv S ∧
    S.IsPPT (authGMWIdealNetPort 2) msgPort ∧
    (authGMW2Target (List Bool) (List Bool)).Tests (authGMWPartyPort 2) msgPort S C feedbackEnv ∧
    ¬ AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) msgPort S C feedbackEnv ∧
    ¬ AdversaryCap (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort msgPort doublingAdv C
      feedbackEnv ∧
    ¬ ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) msgPort
      (fAuthGMWWord 2 bitOTLinCap).toProtocol S C feedbackEnv ∧
    ¬ ExecCap (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort msgPort
      (authGMW2WordProtocolOfHComAnd bitOTLinCap) doublingAdv C feedbackEnv ∧
    ¬ (authGMWExecCutTarget 2 bitOTLinCap msgPort).Tests (authGMWPartyPort 2) msgPort S C
      feedbackEnv ∧
    ¬ (authGMW2WordOfHComAndExecCutSource msgPort).Tests (authGMWPartyPort 2) msgPort doublingAdv
      C feedbackEnv ∧
    ¬ Nonempty (Witness (authGMWPartyPort 2) msgPort (authGMW2OfHComAndSource msgPort)
      (authGMWExecCutTarget 2 bitOTLinCap msgPort) (authGMW2WordProtocolOfHComAnd bitOTLinCap)
      (fAuthGMWWord 2 bitOTLinCap).toProtocol doublingAdv S) ∧
    (authGMWExecCutTarget 2 bitOTLinCap msgPort).Tests (authGMWPartyPort 2) msgPort S C
      hcomAndScalingMsgEnv ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 bitOTLinCap).toProtocol S C
      hcomAndScalingMsgEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHComAnd bitOTLinCap) doublingAdv C
      hcomAndScalingMsgEnv κ z) := by
  intro S
  have hcapBin : ComputableInPolyTime bitOTLinCap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp computable_bitOTLinCap
  have hcapPoly : PolynomiallyBounded bitOTLinCap := computable_bitOTLinCap.polynomiallyBounded
  have hA : (authGMW2WordOfHComAndExecCutSource msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hUncappedZ : (authGMW2OfHComAndSource msgPort).Tests (authGMWPartyPort 2) msgPort
      doublingAdv C feedbackEnv := ⟨feedbackEnv_isPPT, trivial⟩
  have hnoCap : ¬ AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) msgPort S C
      feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hnoRealCap : ¬ AdversaryCap (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort msgPort
      doublingAdv C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
  have hrej : ¬ (authGMWExecCutTarget 2 bitOTLinCap msgPort).Tests (authGMWPartyPort 2) msgPort S
      C feedbackEnv := fun h => hnoCap h.2.1
  have hadm := authGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier hcapBin hcapPoly
    msgPort hA
  exact ⟨hA, hUncappedZ,
    (authGMW2OfHComAnd_concreteWitness_of_syncBarrier hcapBin msgPort hA).toWitness_runtime
      (.const 0) fun _ _ => negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded
        hcapPoly),
    isPPT_compSim_authGMW2WordSimOfHComAnd hcapBin hA.2, ⟨feedbackEnv_isPPT, trivial⟩,
    hnoCap, hnoRealCap, fun h => hnoCap h.1, fun h => hnoRealCap h.1, hrej,
    fun h => hrej (hadm.carry C feedbackEnv h),
    fun ⟨w⟩ => hrej (w.carry C feedbackEnv hUncappedZ),
    hadm.carry C hcomAndScalingMsgEnv ⟨hcomAndScalingMsgEnv_isPPT, hcomAndScalingMsgEnv_cost⟩,
    isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut hcapBin hA.1 hA.2.requestCostBounded C
      hcomAndScalingMsgEnv_isPPT hcomAndScalingMsgEnv_cost,
    isPPT_real_exec_authGMW2WordOfHComAnd_execCut hcapBin hA.1 hA.2.requestCostBounded C
      hcomAndScalingMsgEnv_isPPT hcomAndScalingMsgEnv_cost⟩

end AuthGMW2WordOfHComAndExecCut

/-! ### 9. Execution-capped passive-OT two-party GMW (`GMW2PC.{Ports,Certificates,ExecCut}`) -/

section GMW2PCExecCut

open Cslib.Circuits Cslib.Crypto.Protocols.UC.GMW2PC
open Cslib.Crypto (Game not_negligible_const)
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)
open scoped NNReal

/-- 4-gate De Morgan XOR circuit `(a ∨ b) ∧ ¬(a ∧ b)` delivering `xor a b` to both parties. -/
private def gmwXorCircuit₂ : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 4
  program :=
    let w0 : Wire (2 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let p1 : Program Boolean.signature (2 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.or, fun j => if j = 0 then w0 else w1⟩
    let p2 : Program Boolean.signature (2 * 1) 2 :=
      p1.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0.castSucc else w1.castSucc⟩
    let p3 : Program Boolean.signature (2 * 1) 3 :=
      p2.gate ⟨Boolean.Op.not, fun _ => .gate 1⟩
    p3.gate ⟨Boolean.Op.and, fun j => if j = 0 then .gate 0 else .gate 2⟩
  outputs := fun _ => .gate 3

/-- 0-gate wire-only identity circuit (`size = 0`), exercising the `WordPort.multiNet 0` branch. -/
private def gmwIdCircuit₂ : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 0
  program := Program.empty
  outputs := .input

/-- All four static corruption sets of two-party GMW. -/
private def gmwAllCorruptions : List (Finset (Fin 2)) := [∅, {0}, {1}, {0, 1}]

-- Concrete circuit semantics (AND, XOR, and 0-gate identity) and all 13 `GMW2PC.Ports` exports:
-- binary port round-trips (including populated `Party0View` / `Party1View` and `gCount = 0`
-- decoding), explicit linear reply-length bounds, and finiteness witnesses.
private example (a b : Bool) (i : Fin 2) :
    let x : Fin 2 → BitString 1 := fun p _ => if p = 0 then a else b
    let v0 : Party0View 1 1 1 :=
      { input := some (fun _ => a), ownMask := some (fun _ => b), peerInShare := some (fun _ => !a),
        gateMasks := fun _ => some ⟨a, b⟩, wireShares := fun _ => some (a && b),
        otSent := fun _ => some ⟨⟨a, !b⟩, ⟨b, !a⟩⟩, peerOutShare := some (fun _ => true) }
    let v1 : Party1View 1 1 1 :=
      { input := some (fun _ => b), ownMask := some (fun _ => a), peerInShare := none,
        wireShares := fun _ => some false, otChoices := fun _ => some ⟨b, a⟩,
        otReceived := fun _ => some ⟨!a, b⟩, peerOutShare := some (fun _ => false) }
    let qSub : GMWPassiveCompNetQ 1 := .sub (slot andGate0 false) (.inr .deliver)
    let rComp : GMWPassiveCompNetR 1 1 1 := .inl (.view (some (.party0 v0)))
    let rReal : GMWPassiveNetR 1 1 4 := .inr (.inl .ack)
    circuitFunctionality 2 1 1 andCircuit x i 0 = (a && b) ∧
    circuitFunctionality 2 1 1 gmwXorCircuit₂ x i 0 = xor a b ∧
    circuitFunctionality 2 1 1 gmwIdCircuit₂ x i 0 = (if i = 0 then a else b) ∧
    (gmwOuterNetPort 1 1 1).queryDecoder.decode ((gmwOuterNetPort 1 1 1).query (.readView i)) =
      .readView i ∧
    (gmwOuterNetPort 1 1 1).replyDecoder.decode
      ((gmwOuterNetPort 1 1 1).reply (.view (some (.party1 v1)))) = .view (some (.party1 v1)) ∧
    (gmwPassiveCompNetPort 1 1 1).queryDecoder.decode
      ((gmwPassiveCompNetPort 1 1 1).query qSub) = qSub ∧
    (gmwPassiveCompNetPort 1 1 0).queryDecoder.decode
      (true :: (gmwOuterNetPort 1 1 0).query .abort) = .outer .abort ∧
    (gmwPassiveRealNetPort 1 1 4).replyDecoder.decode
      ((gmwPassiveRealNetPort 1 1 4).reply rReal) = rReal ∧
    ((gmwOuterNetPort 1 1 0).reply .ack).length ≤ 23 ∧
    ((gmwPassiveCompNetPort 1 1 1).reply rComp).length ≤ 114 ∧
    ((gmwPassiveRealNetPort 1 1 4).reply rReal).length ≤ 385 ∧
    Finite BitPair ∧ Finite OTPair ∧ Finite GMWNetQ ∧
    Finite (GMWPassiveCompNetQ 0) ∧ Finite (GMWPassiveCompNetQ 4) ∧
    Finite (GMWPassiveNetR 1 1 0) ∧ Finite (GMWPassiveNetR 1 1 4) := by
  intro x v0 v1 qSub rComp rReal
  refine ⟨by cases a <;> cases b <;> fin_cases i <;> rfl,
    by cases a <;> cases b <;> fin_cases i <;> rfl,
    by cases a <;> cases b <;> fin_cases i <;> rfl,
    (gmwOuterNetPort 1 1 1).queryDecoder.decode_enc _,
    (gmwOuterNetPort 1 1 1).replyDecoder.decode_enc _,
    (gmwPassiveCompNetPort 1 1 1).queryDecoder.decode_enc qSub, ?_,
    (gmwPassiveRealNetPort 1 1 4).replyDecoder.decode_enc rReal,
    length_gmwOuterNetPort_reply_le 1 1 0 .ack,
    length_gmwPassiveCompNetPort_reply_le 1 1 1 rComp,
    length_gmwPassiveRealNetPort_reply_le 1 1 4 rReal,
    finite_bitPair, finite_otPair, finite_gmwNetQ,
    finite_gmwPassiveCompNetQ 0, finite_gmwPassiveCompNetQ 4,
    finite_gmwPassiveNetR 1 1 0, finite_gmwPassiveNetR 1 1 4⟩
  rw [WordPort.multiNet_decode]
  simp only [List.headD_cons, ↓reduceIte, Nat.mul_zero, Nat.lt_irrefl, ↓reduceDIte, List.tail_cons,
    (gmwOuterNetPort 1 1 0).queryDecoder.decode_enc]

/-- Repeat a fixed oracle query `q` exactly `m` times, discarding every reply. -/
private def gmwRepeatQuery {ι : Type} {spec : ι → Type} (q : ι) (m : ℕ) :
    ProbOracleComp spec Unit :=
  OracleComp.iterate m (fun _ => ProbOracleComp.query (spec := spec) q >>= fun _ => pure ()) ()

private theorem gmwRepeatQuery_isOraclePPTOn {ι α : Type} {E : ι → Type}
    (iE : WordInterface E) {ea : α ↪ List Bool} (q : ι) {count lim : α → ℕ}
    (hcount : ComputableInPolyTime count ea encUnary)
    (hlim : ComputableInPolyTime lim ea encUnary) :
    IsOraclePPTOn (Operation := iE.Channel) ea encUnit
      (fun a => ProbOracleComp.lowerWith iE (lim a) (gmwRepeatQuery q (count a))) := by
  let step (a : α) (_ : Unit) : FunctionOracleComp iE.Channel Unit :=
    ProbOracleComp.lowerWith iE (lim a)
      (ProbOracleComp.query (spec := E) q >>= fun _ => pure ())
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd ea encUnit) encUnit
      (fun p => step p.1 p.2) :=
    iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => q) (.const _) (.const _)
      (hlim.comp (.fst ea encUnit)) (iE.isOraclePPTOn_lowerWith_pure (.const ()))
  refine (IsOraclePPTOn.iterateWith_of_bounded_growth (step := step) hcount (.const ()) hstep
    (PolyBounded.const 0) fun _ _ next _ => by
      cases next
      exact Nat.zero_le _).of_eq fun a => ?_
  dsimp only [step, gmwRepeatQuery, ProbOracleComp.lowerWith, ProbOracleComp.simulate]
  rw [OracleComp.substitute_eq_interpret, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_iterate]

private theorem gmwRepeatQuery_cost_le {ι α : Type} {spec : ι → Type}
    {cost : ℕ ⊕ ι → ℕ} {q : ι} (r₀ : spec q) (hq : 1 ≤ cost (.inr q))
    {cont : Unit → ProbOracleComp spec α} :
    ∀ {m M : ℕ}, OracleComp.IsCostBounded cost (gmwRepeatQuery q m >>= cont) M → m ≤ M
  | 0, _, _ => Nat.zero_le _
  | m + 1, M, h => by
    dsimp only [gmwRepeatQuery] at h
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_assoc] at h
    obtain ⟨h1, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have h3 := h2 r₀
    simp only [pure_bind] at h3
    have ih := gmwRepeatQuery_cost_le r₀ hq h3
    omega

private theorem gmwExecIgnore {ι α γ : Type} {E : ι → Type}
    (iE : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary) (q : ι) {k : α → ProbOracleComp E γ}
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith iE (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith iE (lim a) (ProbOracleComp.query q >>= fun _ => k a) :=
  iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => q) (.const _) (.const _) hlim hk

private theorem gmwExecQueryRead {ι α γ : Type} {E : ι → Type}
    (iE : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary) (q : ι)
    {k : α → E q → ProbOracleComp E γ}
    (hk : IsOraclePPTOn (encProd ea encBits) ec fun p =>
      ProbOracleComp.lowerWith iE (lim p.1) (k p.1 (iE.decodeReply q p.2))) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith iE (lim a) (ProbOracleComp.query q >>= k a) :=
  (iE.isOraclePPTOn_lowerWith_queryBind (q := fun _ => q)
    (k := fun a w => k a (iE.decodeReply q w)) (.const _) (.const _) hlim hk).of_eq fun _ => by
      simp only [iE.decodeReply_reply]

private theorem gmwSfeOutCheck_computable (target : Bool) :
    ComputableInPolyTime (fun w : List Bool =>
      decide ((sfePartyPort 2 1 1).replyDecoder.decode w = some (.output fun _ => target)))
      encBits encBool :=
  let _ := finite_sfeOutput 1
  (ComputableInPolyTime.of_finite fun o : Option (SFEOutput (BitString 1)) =>
    decide (o = some (.output fun _ => target))).comp
    (sfePartyPort 2 1 1).replyDecoder.computableInPolyTime

/-- Genuinely `(κ, z)`-scaling honest evaluation environment for `andCircuit`: performs
`κ + z.length` initial non-consuming `queryParty 0 .query` polls, feeds `a = z.headD false` and
`b = z.tail.headD false` to parties `0` and `1`, schedules the full GMW AND execution (including
both `fot Bool` deliveries and both output deliveries), and checks whether both parties receive
`some (.output fun _ => target)`. -/
private def gmwHonestAndEnv (target : Bool) :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (GMWPassiveNetQ 1 andCircuit.size) (GMWPassiveNetR 1 1 andCircuit.size) :=
  fun κ z => do
    let _ ← gmwRepeatQuery
      (spec := execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _)
      (.inl (0, .query)) (κ + z.length)
    let _ ← queryParty 0 (.input fun _ => z.headD false)
    let _ ← queryParty 1 (.input fun _ => z.tail.headD false)
    let _ ← queryAdv (.inr (.outer (.shareInput 0)))
    let _ ← queryAdv (.inr (.outer (.shareInput 1)))
    let _ ← queryAdv (.inr (.outer .prepMulGate))
    let _ ← queryAdv (.inr (.sub (slot andGate0 false) (.inr .deliver)))
    let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inr .deliver)))
    let _ ← queryAdv (.inr (.outer .finishMulGate))
    let _ ← queryAdv (.inr (.outer (.deliverOutput 0)))
    let _ ← queryAdv (.inr (.outer (.deliverOutput 1)))
    let out0 ← queryParty 0 .query
    let out1 ← queryParty 1 .query
    pure (decide (out0 = some (.output fun _ => target)) &&
      decide (out1 = some (.output fun _ => target)))

private theorem gmwHonestAndEnv_isPPT (target : Bool) :
    (gmwHonestAndEnv target).IsPPT (sfePartyPort 2 1 1)
      (gmwPassiveRealNetPort 1 1 andCircuit.size) := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) (gmwPassiveRealNetPort 1 1 andCircuit.size)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hlim₁ : ComputableInPolyTime (fun p : EnvParam × Unit => p.1.replyBound)
      (encProd encEnvParam encUnit) encUnary := hlim.comp (.fst _ _)
  have hloop := gmwRepeatQuery_isOraclePPTOn iE (.inl (0, .query))
    (count := fun e : EnvParam => e.secParam + e.aux.length) (by realize_ppt) hlim
  refine iE.isOraclePPTOn_lowerWith_bind hloop ?_
  refine iE.isOraclePPTOn_lowerWith_queryIgnore _
    (ComputableInPolyTime.const (Sum.inl () : iE.Channel))
    (computable_sfeInput_queryOn 2 (b := fun p : EnvParam × Unit => p.1.aux.headD false)
      (by realize_ppt) 0) hlim₁ ?_
  refine iE.isOraclePPTOn_lowerWith_queryIgnore _
    (ComputableInPolyTime.const (Sum.inl () : iE.Channel))
    (computable_sfeInput_queryOn 2 (b := fun p : EnvParam × Unit => p.1.aux.tail.headD false)
      (by realize_ppt) 1) hlim₁ ?_
  iterate 8 refine gmwExecIgnore iE hlim₁ _ ?_
  refine gmwExecQueryRead iE hlim₁ (.inl (0, .query)) ?_
  refine gmwExecQueryRead iE (hlim₁.comp (.fst _ _)) (.inl (1, .query)) ?_
  have _ := gmwSfeOutCheck_computable target
  refine iE.isOraclePPTOn_lowerWith_pure ?_
  dsimp only [iE, WordInterface.exec, WordInterface.sum, WordInterface.net]
  realize_ppt

private theorem not_const_cost_gmwHonestAndEnv (target : Bool) (M : ℕ) :
    let iE := WordInterface.exec (sfePartyPort 2 1 1) (gmwPassiveRealNetPort 1 1 andCircuit.size)
    (¬ ∀ κ, OracleComp.IsCostBounded iE.requestCost (gmwHonestAndEnv target κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded iE.requestCost (gmwHonestAndEnv target 0 z) M) := by
  intro iE
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := gmwRepeatQuery_cost_le (q := Sum.inl ((0 : Fin 2), SFEInput.query))
      none (Nat.succ_pos _) (h (M + 1))
    simp only [List.length_nil] at hm
    omega
  · have hm := gmwRepeatQuery_cost_le (q := Sum.inl ((0 : Fin 2), SFEInput.query))
      none (Nat.succ_pos _) (h (List.replicate (M + 1) true))
    simp only [List.length_replicate] at hm
    omega

/-- `idealNetOracle` for `fsfe (circuitFunctionality 2 n k C_circ)` at `C = ∅`, exposed over the
concrete `SFEState` so `simp` stays type-correct at implicit transparency. -/
private noncomputable def gmwIdealOracle {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (u : RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
    (sF : SFEState 2 (BitString n)) :
    PMF (netSpec _ (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)) u ×
      SFEState 2 (BitString n)) :=
  idealNetOracle (fsfe (circuitFunctionality 2 n k C_circ)) ∅ u sF

/-- Ideal-world `closeEval` continuation for `gmwPassiveSim C_circ κ ∅` over concrete states. -/
private noncomputable def gmwIdealEval {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ)
    (p : ProbOracleComp (execSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)) Bool)
    (sS : GMWPassiveSimState n k C_circ.size) (sF : SFEState 2 (BitString n)) :
    PMF (Bool × (execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) κ ∅).State) :=
  Machine.closeEval ((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
    (gmwPassiveSim C_circ) κ ∅).runFrom p (sS, sF))

/-- Single-step `gmwIdealEval` rules for `gmwPassiveSim C_circ κ ∅` on outer and OT-delivery
adversary queries. -/
private theorem gmwIdealEval_adv_steps {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) :
    (∀ (gq : GMWNetQ) sS sF cont,
      gmwIdealEval C_circ κ (queryAdv (.inr (.outer gq)) >>= cont) sS sF =
        (ProbOracleComp.runWith (gmwIdealOracle C_circ) (simHandleOuter C_circ ∅ gq sS) sF).bind
          fun p => gmwIdealEval C_circ κ (cont (.inr p.1.1)) p.1.2 p.2) ∧
    (∀ (j : Fin (2 * C_circ.size)) sS sF cont,
      gmwIdealEval C_circ κ (queryAdv (.inr (.sub j (.inr .deliver))) >>= cont) sS sF =
        gmwIdealEval C_circ κ (cont (.inr (.inr (.inr (stepOTStatus .deliver (sS.ot j)).1))))
          { sS with ot := Function.update sS.ot j (stepOTStatus .deliver (sS.ot j)).2 } sF) := by
  let F := fsfe (circuitFunctionality 2 n k C_circ)
  let M := execMachine F.toProtocol (gmwPassiveSim C_circ) κ ∅
  have hadv (q : GMWPassiveNetQ n C_circ.size) (sS sF cont) :
      gmwIdealEval C_circ κ (queryAdv q >>= cont) sS sF =
        (ProbOracleComp.runWith (gmwIdealOracle C_circ)
          (((gmwPassiveSim C_circ κ ∅).handle q).run sS) sF).bind
          fun p => gmwIdealEval C_circ κ (cont p.1.1) p.1.2 p.2 :=
    (Machine.closeEval_runFrom_query_bind M (.inr q) cont (sS, sF)).trans
      ((congrArg (PMF.bind · _)
        (closeEval_execMachine_ideal_inr F (gmwPassiveSim C_circ) κ ∅ q sS sF)).trans
        (PMF.bind_map _ _ _))
  refine ⟨fun gq sS sF cont => ?_,
    fun j sS sF cont => (hadv _ sS sF cont).trans (PMF.pure_bind _ _)⟩
  refine (hadv _ sS sF cont).trans ?_
  change (ProbOracleComp.runWith (gmwIdealOracle C_circ)
    ((fun p => ((Sum.inr p.1 : GMWPassiveNetR n k _), p.2)) <$>
      simHandleOuter C_circ ∅ gq sS) sF).bind
      (fun p => gmwIdealEval C_circ κ (cont p.1.1) p.1.2 p.2) = _
  rw [ProbOracleComp.runWith_map, PMF.bind_map]
  rfl

private theorem eval_exec_gmwHonestAndEnv (target : Bool) (κ : ℕ) (z : List Bool) :
    (exec (gmwPassiveProtocol andCircuit) (dummyAdversary 2 _ _) ∅
      (gmwHonestAndEnv target) κ z).eval =
      PMF.pure (decide ((z.headD false && z.tail.headD false) = target)) := by
  rw [exec_gmwPassiveProtocol_eq]
  let f := circuitFunctionality 2 1 1 andCircuit
  let M := execMachine (fsfe f).toProtocol (gmwPassiveSim andCircuit) κ ∅
  let mkS (sS : GMWPassiveSimState 1 1 andCircuit.size) (sF : SFEState 2 (BitString 1)) :
      M.State := (sS, sF)
  obtain ⟨hOut, hSub⟩ := gmwIdealEval_adv_steps andCircuit κ
  have hparty (i : Fin 2) (x : SFEInput (BitString 1)) (sS sF k) :
      gmwIdealEval andCircuit κ (queryParty i x >>= k) sS sF =
        gmwIdealEval andCircuit κ (k (SFEState.input f i x sF).1) sS
          (SFEState.input f i x sF).2 :=
    (closeEval_execMachine_ideal_queryParty (fsfe f) (gmwPassiveSim andCircuit) κ
      (Finset.notMem_empty i) x k sS sF).trans (PMF.pure_bind _ _)
  have ho (bq : SFEBackdoor 2) (sF : SFEState 2 (BitString 1)) :
      gmwIdealOracle andCircuit (.inr bq) sF =
        PMF.pure (.inr (SFEState.backdoor bq sF).1, (SFEState.backdoor bq sF).2) :=
    (idealNetOracle_inr (fsfe f) ∅ bq sF).trans (PMF.pure_map _ _)
  have hloop (m : ℕ) (k) :
      gmwIdealEval andCircuit κ (gmwRepeatQuery (.inl (0, .query)) m >>= k) {} {} =
        gmwIdealEval andCircuit κ (k ()) {} {} := by
    induction m with
    | zero => simp only [gmwRepeatQuery, OracleComp.iterate_zero, pure_bind]
    | succ m ih =>
      rw [gmwRepeatQuery, OracleComp.iterate_succ_bind, bind_assoc, bind_assoc]
      exact (hparty 0 .query {} {} _).trans ih
  have hpure (b : Bool) (sS sF) :
      gmwIdealEval andCircuit κ (pure b) sS sF = PMF.pure (b, mkS sS sF) :=
    (congrArg Machine.closeEval (Machine.runFrom_pure M b (mkS sS sF))).trans
      (Machine.closeEval_pure _)
  have hinit : M.init.eval = PMF.pure (mkS {} {}) := by
    dsimp only [M, mkS, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fsfe, gmwPassiveSim]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hbw : binaryWires (andCircuit.program.lines andGate0) =
      some (.and, .input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 0))) := rfl
  have hslot : slot andGate0 false ≠ slot andGate0 true := by decide
  have hf (x : Fin 2 → BitString 1) (i : Fin 2) : f x i = fun _ => (x 0 0 && x 1 0) :=
    funext fun j => by fin_cases i <;> fin_cases j <;> rfl
  have hupd (a b : BitString 1) : Function.update (Function.update (fun _ : Fin 2 => none) 0
      (some a)) 1 (some b) = fun i => some (if i = 0 then a else b) :=
    funext fun i => by fin_cases i <;> rfl
  change Machine.closeEval (M.link (gmwHonestAndEnv target κ z)) = _
  rw [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, hinit, PMF.pure_bind,
    Machine.closeEval_map]
  change PMF.map Prod.fst (gmwIdealEval andCircuit κ (gmwHonestAndEnv target κ z) {} {}) = _
  simp [-bind_pure_comp, gmwHonestAndEnv, hloop, hparty, hOut, hSub, ho, hpure, simHandleOuter,
    simStepPrepMulGate, simStepFinishMulGate, simStepDeliverOutput, stepOTStatus,
    GMWPassiveSimState.canStepGate, GMWPassiveSimState.canFinishMul, GMWPassiveSimState.canDeliver,
    GMWPassiveSimState.inputsShared, SFEState.input, SFEState.backdoor, SFEState.status,
    SFEState.allSubmitted, SFEState.partyOutput, SFEState.eval?,
    show (0 : ℕ) < andCircuit.size from Nat.zero_lt_one,
    show ((1 : ℕ) = andCircuit.size) ↔ True from iff_of_true rfl trivial,
    show (⟨0, Nat.zero_lt_one⟩ : Fin andCircuit.size) = andGate0 from rfl,
    hbw, hslot, hslot.symm, hf, hupd, funext_iff]

/-- Stateful strict-PPT adversary that issues `s.length` network queries `q` per activation and
appends one bit to its state. Because `GMWPassiveNetR` is finite (`not_steady_stashAdv` does not
apply), this witnesses `¬ SteadyAdversaryAdmissible` via `AdversaryRequestCostBounded` (`sends`).
-/
private def gmwStateLoopAdv {NQ NR : Type} (q : NQ) :
    Adversary 2 (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s =>
      gmwRepeatQuery (spec := netSpec NQ NR) q s.length >>= fun _ => pure (s, true :: s) }

private theorem gmwStateLoopAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) (q : NQ) :
    (gmwStateLoopAdv q).IsPPT net msgPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net msgPort).Channel) encBits
  have hloop := gmwRepeatQuery_isOraclePPTOn iN (ea := EArg) q
    (count := fun x => x.2.2.length) (lim := fun x => x.1.replyBound)
    (by realize_ppt [EArg, encHandlerCall]) (by realize_ppt [EArg, encHandlerCall])
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hloop.map_with (f := fun x _ => (x.2.2, true :: x.2.2))
              (by realize_ppt [EArg, encHandlerCall])).of_eq fun x => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun _ _ => 1
            growth_poly := PolyBounded.const 1
            preserve := fun _ _ s y hy => ?_ }⟩
  · dsimp only [wordHandle, gmwStateLoopAdv, StateT.run, WordCodec.ofDecoder, Decoder.bits]
    rw [ProbOracleComp.lowerWith_bind, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
    simp only [ProbOracleComp.lowerWith_pure, pure_bind, Function.comp_def]
    rfl
  · dsimp only [wordHandle, gmwStateLoopAdv, StateT.run, WordCodec.ofDecoder, Decoder.bits] at hy
    rw [ProbOracleComp.lowerWith_bind] at hy
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨_, _, hv'⟩ := OracleComp.mem_supportWith_bind_iff.mp hv
    rw [ProbOracleComp.lowerWith_pure] at hv'
    cases OracleComp.eq_of_mem_supportWith_pure hv'
    exact le_rfl

private theorem not_costBounded_gmwStateLoopAdv {NQ NR : Type} (net : WordPort NQ NR)
    (q : NQ) (r₀ : NR) :
    ¬ AdversaryRequestCostBounded net msgPort (gmwStateLoopAdv q) := by
  rintro ⟨budget, _, hsends⟩
  let M := budget ⟨0, 0, ∅⟩ []
  have h := gmwRepeatQuery_cost_le (q := q) r₀ (Nat.succ_pos _)
    (hsends ⟨0, 0, ∅⟩ [] (List.replicate (M + 1) true))
  simp only [List.length_replicate] at h
  omega

/-- Lift `bcScalingMsgEnv_cost 2` to a `PolyBounded` bound perturbed by an arbitrary (not assumed
decidable or computable) predicate `P`, demonstrating that `ComputableInPolyTime` on `B` is not
required by the `_of_cost` theorems. -/
private theorem gmwBcScaling_polyCost (P : ℕ × List Bool → Prop) :
    ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 1 1) msgPort).requestCost
        (bcScalingMsgEnv 2 κ z) (B (κ, z)) := by
  classical
  obtain ⟨B₀, hB₀, hcost⟩ := bcScalingMsgEnv_cost 2
  obtain ⟨c, d, hle⟩ := hB₀.polyBounded_length.exists_le
  refine ⟨fun p => B₀ p + if P p then 1 else 0,
    ⟨fun m => c * (2 * m + 2) ^ d + 1,
      ((PolynomiallyBounded.const c).mul
        ((((PolynomiallyBounded.const 2).mul .id).add (.const 2)).pow d)).add (.const 1),
      fun p => ?_⟩,
    fun κ z => (hcost κ z).mono (Nat.le_add_right _ _)⟩
  have hp := hle p
  simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hp
  have hmul : c * (2 * p.1 + 1 + p.2.length + 1) ^ d ≤ c * (2 * (p.1 + p.2.length) + 2) ^ d :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  dsimp only
  split_ifs <;> omega

-- Honest `(κ, z)`-scaling AND evaluation: exact outputs on all 4 input pairs (both parties receive
-- `some (.output fun _ => a && b)`), non-constancy, and agreement with `gmwFotProtocol` at `C = ∅`.
private example (κ : ℕ) (a b : Bool) :
    let D := dummyAdversary 2 (GMWPassiveNetQ 1 andCircuit.size)
      (GMWPassiveNetR 1 1 andCircuit.size)
    (exec (gmwPassiveProtocol andCircuit) D ∅ (gmwHonestAndEnv (a && b)) κ [a, b]).eval =
      PMF.pure true ∧
    (exec (gmwPassiveProtocol andCircuit) D ∅ (gmwHonestAndEnv true) κ [true, true]).eval =
      PMF.pure true ∧
    (exec (gmwPassiveProtocol andCircuit) D ∅ (gmwHonestAndEnv true) κ [true, false]).eval =
      PMF.pure false ∧
    (exec (gmwFotProtocol andCircuit) D ∅ (gmwHonestAndEnv (a && b)) κ [a, b]).eval =
      PMF.pure true := by
  intro D
  have h1 : (exec (gmwPassiveProtocol andCircuit) D ∅ (gmwHonestAndEnv (a && b)) κ [a, b]).eval =
      PMF.pure true := (eval_exec_gmwHonestAndEnv (a && b) κ [a, b]).trans (by simp)
  exact ⟨h1, (eval_exec_gmwHonestAndEnv true κ [true, true]).trans (by simp),
    (eval_exec_gmwHonestAndEnv true κ [true, false]).trans (by simp),
    (exec_gmwFotProtocol_empty_eq andCircuit _ κ [a, b]).trans
      ((exec_gmwPassiveProtocol_eq andCircuit ∅ _ κ [a, b]).symm.trans h1)⟩

-- Unbounded `(κ, z)`-scaling cost, dummy-adversary `Profile.execCut` admission, zero-error
-- `RuntimeBudget` concrete emulation, and closed PPT laws across all four static corruption sets
-- `∅`, `{0}`, `{1}`, `{0, 1}`.
private example (M : ℕ) :
    let port := gmwPassiveRealNetPort 1 1 andCircuit.size
    let D := dummyAdversary 2 (GMWPassiveNetQ 1 andCircuit.size)
      (GMWPassiveNetR 1 1 andCircuit.size)
    let F := (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
    (¬ ∀ k, OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort 2 1 1) port).requestCost
      (gmwHonestAndEnv true k []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort 2 1 1) port).requestCost
      (gmwHonestAndEnv true 0 z) M) ∧
    (∀ C ∈ gmwAllCorruptions,
      (gmwPassiveExecCutTarget andCircuit port).Tests (sfePartyPort 2 1 1) port
        (gmwPassiveSim andCircuit) C (gmwHonestAndEnv true) ∧
      ExecCap (sfePartyPort 2 1 1) (gmwPassiveCompNetPort 1 1 andCircuit.size) port
        (gmwPassiveProtocol andCircuit) D C (gmwHonestAndEnv true) ∧
      ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) port F
        (gmwPassiveSim andCircuit) C (gmwHonestAndEnv true) ∧
      IsPPT encBool (fun k z => exec F (compSim (gmwPassiveSim andCircuit) D) C
        (gmwHonestAndEnv true) k z) ∧
      IsPPT encBool (fun k z => exec (gmwPassiveProtocol andCircuit) D C
        (gmwHonestAndEnv true) k z)) ∧
    ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧
      ∀ C ∈ gmwAllCorruptions, ∀ k,
        (gmwPassiveExecCutRuntimeTarget andCircuit port).tester k (budget k)
          (compSim (gmwPassiveSim andCircuit) D) C (gmwHonestAndEnv true) bitOTUnaryDraw ∧
        Game.advantage (sampled (exec (gmwPassiveProtocol andCircuit) D C (gmwHonestAndEnv true))
            bitOTUnaryDraw k)
          (sampled (exec F (compSim (gmwPassiveSim andCircuit) D) C (gmwHonestAndEnv true))
            bitOTUnaryDraw k) = 0 := by
  intro port D F
  let _ := finite_gmwPassiveNetR 1 1 andCircuit.size
  have hZ := gmwHonestAndEnv_isPPT true
  have hD := gmwPassiveExecCutSource_eligible_dummy 1 1 andCircuit.size
  have hscale := not_const_cost_gmwHonestAndEnv true M
  have hcw := gmwPassive_execCut_concreteWitness andCircuit port hD
  obtain ⟨budget, hpoly, hcap, hrt⟩ :=
    exists_polyRuntimeSchedule hZ bitOTUnaryDraw_isPPT (fun _ => 0) (.const 0)
  refine ⟨hscale.1, hscale.2, fun C _ => ?_, budget, hpoly, fun C _ k => ?_⟩
  · have ht := gmwPassiveExecCutSource_tests_dummy 1 1 andCircuit.size C hZ
    exact ⟨(gmwPassive_execCut_dummy_witness andCircuit).carry C _ ht,
      execCap_gmwPassiveProtocol_of_finiteControl andCircuit port D C _,
      execCap_fsfe_of_finiteControl andCircuit port (gmwPassiveSim andCircuit) C _,
      isPPT_ideal_exec_gmwPassive_execCut andCircuit port hD C ht,
      isPPT_real_exec_gmwPassive_execCut andCircuit port hD C ht⟩
  · have ht := gmwPassiveExecCutSource_tests_dummy 1 1 andCircuit.size C hZ
    have hsrc : (gmwPassiveExecCutRuntimeSource 1 1 andCircuit.size port).tester k (budget k)
        D C (gmwHonestAndEnv true) bitOTUnaryDraw := ⟨ht.2, hcap k, hrt k⟩
    exact ⟨hcw.carry k (budget k) C _ bitOTUnaryDraw hsrc,
      le_antisymm (hcw.bound k (budget k) C _ bitOTUnaryDraw hsrc) zero_le⟩

-- Certificates, reply bounds, unconditional `ProtocolCap`, `ConcreteEmulates`, `EmulatesOn`,
-- `BoundedEmulation`, `maliciousGMWAuthExecCutTarget` agreement, and non-steady `gmwStateLoopAdv`
-- paired with `bcScalingMsgEnv 2` under an arbitrary non-computably-presented `PolyBounded` bound
-- across `andCircuit`, `gmwXorCircuit₂`, and `gmwIdCircuit₂` and all 4 corruption sets.
private example (P : ℕ × List Bool → Prop) (M : ℕ)
    (C_circ : Circuit Boolean.signature (2 * 1) (2 * 1))
    (_hcirc : C_circ ∈ [andCircuit, gmwXorCircuit₂, gmwIdCircuit₂])
    (Zany : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (List Bool) (List Bool))
    {Bany : ℕ × List Bool → ℕ}
    (hBany : PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) Bany)
    (hZany : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 1 1) msgPort).requestCost (Zany κ z) (Bany (κ, z))) :
    let rport := gmwPassiveRealNetPort 1 1 C_circ.size
    let cport := gmwPassiveCompNetPort 1 1 C_circ.size
    let iport := WordPort.sum (sfePartyPort 2 1 1) (sfeBackPort 2)
    let F := (fsfe (circuitFunctionality 2 1 1 C_circ)).toProtocol
    let A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR 1 1 C_circ.size)
        (List Bool) (List Bool) :=
      gmwStateLoopAdv (.inr (.outer .abort))
    let S := compSim (gmwPassiveSim C_circ) A
    gmwPassiveExecCutTarget C_circ msgPort = maliciousGMWAuthExecCutTarget 2 1 1 C_circ msgPort ∧
    (gmwPassiveProtocol C_circ).IsPPT (sfePartyPort 2 1 1) cport ∧
    (gmwPassiveSim C_circ).IsPPT iport rport ∧
    Machine.IsReplyBounded (gmwPassiveProtocol C_circ) WordInterface.empty
      (WordInterface.protocol (sfePartyPort 2 1 1) cport) ∧
    Machine.IsReplyBounded (gmwPassiveSim C_circ) (WordInterface.net iport)
      (WordInterface.net rport) ∧
    ¬ AdversaryRequestCostBounded rport msgPort A ∧
    ¬ SteadyAdversaryAdmissible rport msgPort A ∧
    S.IsPPT iport msgPort ∧
    ConcreteEmulates (gmwPassiveExecCutRuntimeSource 1 1 C_circ.size msgPort)
      (gmwPassiveExecCutRuntimeTarget C_circ msgPort) (gmwPassiveProtocol C_circ) F
      (fun _ b => b) (fun _ _ => 0) ∧
    EmulatesOn (sfePartyPort 2 1 1) msgPort (gmwPassiveExecCutSource 1 1 C_circ.size msgPort)
      (gmwPassiveExecCutTarget C_circ msgPort) (gmwPassiveProtocol C_circ) F ∧
    BoundedEmulation (sfePartyPort 2 1 1) msgPort cport (sfeBackPort 2)
      (gmwPassiveProtocol C_circ) F ∧
    (¬ ∀ κ, OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort 2 1 1) msgPort).requestCost
      (bcScalingMsgEnv 2 κ []) M) ∧
    (∀ C ∈ gmwAllCorruptions,
      ProtocolCap (sfePartyPort 2 1 1) cport (gmwPassiveProtocol C_circ) A C Zany ∧
      ProtocolCap (sfePartyPort 2 1 1) (sfeBackPort 2) F S C Zany ∧
      ExecCap (sfePartyPort 2 1 1) cport msgPort (gmwPassiveProtocol C_circ) A C Zany ∧
      ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) msgPort F S C Zany ∧
      ExecCap (sfePartyPort 2 1 1) cport msgPort (gmwPassiveProtocol C_circ) A C
        (bcScalingMsgEnv 2) ∧
      ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) msgPort F S C (bcScalingMsgEnv 2) ∧
      (gmwPassiveExecCutTarget C_circ msgPort).Tests (sfePartyPort 2 1 1) msgPort S C
        (bcScalingMsgEnv 2) ∧
      IsPPT encBool (fun κ z => exec F S C (bcScalingMsgEnv 2) κ z) ∧
      IsPPT encBool (fun κ z => exec (gmwPassiveProtocol C_circ) A C (bcScalingMsgEnv 2) κ z) ∧
      ∃ S', IsPPT encBool (fun κ z => exec (gmwPassiveProtocol C_circ) A C
          (bcScalingMsgEnv 2) κ z) ∧
        IsPPT encBool (fun κ z => exec F S' C (bcScalingMsgEnv 2) κ z)) := by
  intro rport cport iport F A S
  have hA : A.IsPPT rport msgPort := gmwStateLoopAdv_isPPT rport _
  have hS : S.IsPPT iport msgPort := isPPT_compSim_gmwPassiveSim_of_fixedFinite C_circ msgPort hA
  have hnotCost := not_costBounded_gmwStateLoopAdv rport (.inr (.outer .abort)) (.inl none)
  obtain ⟨B, hB, hcost⟩ := gmwBcScaling_polyCost P
  have hZ := bcScalingMsgEnv_isPPT 2
  have hbe := gmwPassive_boundedEmulation_of_fixedFinite C_circ msgPort
  obtain ⟨S', _, heff⟩ := hbe.exists_efficient_exec A hA
  have hw := gmwPassive_execCut_witness C_circ msgPort (A := A) ⟨hA, trivial⟩
  refine ⟨rfl, gmwPassiveProtocol_isPPT_of_fixedFinite C_circ,
    gmwPassiveSim_isPPT_of_fixedFinite C_circ,
    gmwPassiveProtocol_isReplyBounded C_circ, gmwPassiveSim_isReplyBounded C_circ,
    hnotCost, fun h => hnotCost h.requestCostBounded, hS,
    gmwPassive_execCut_concreteEmulates C_circ msgPort,
    gmwPassive_execCut_emulatesOn C_circ msgPort, hbe,
    (not_const_cost_bcScalingMsgEnv 2 M).1, fun C _ => ?_⟩
  have hcapR := execCap_gmwPassiveProtocol_of_cost C_circ msgPort hA C hB hcost
  exact ⟨protocolCap_gmwPassiveProtocol C_circ A C Zany,
    protocolCap_fsfe C_circ S C Zany,
    execCap_gmwPassiveProtocol_of_cost C_circ msgPort hA C hBany hZany,
    execCap_fsfe_of_cost C_circ msgPort hS C hBany hZany,
    hcapR, execCap_fsfe_of_cost C_circ msgPort hS C hB hcost,
    hw.carry C (bcScalingMsgEnv 2) ⟨hZ, trivial, hcapR.1⟩,
    isPPT_ideal_exec_gmwPassive_of_cost C_circ msgPort hA C hZ hB hcost,
    isPPT_real_exec_gmwPassive_of_cost C_circ msgPort hA C hZ hB hcost,
    S', heff C (bcScalingMsgEnv 2) ⟨hZ, hcapR⟩⟩

-- Negative `#10521` echo-doubling separation (reusing `doublingAdv`, `feedbackEnv`, and
-- `not_adversaryCap_feedbackEnv`) for every circuit and every static corruption set `C`, plus
-- positive admission of the same `doublingAdv` paired with `bcScalingMsgEnv 2`.
private example (C_circ : Circuit Boolean.signature (2 * 1) (2 * 1)) (C : Finset (Fin 2)) :
    let rport := gmwPassiveRealNetPort 1 1 C_circ.size
    let iport := WordPort.sum (sfePartyPort 2 1 1) (sfeBackPort 2)
    let F := (fsfe (circuitFunctionality 2 1 1 C_circ)).toProtocol
    let S := compSim (gmwPassiveSim C_circ) doublingAdv
    (gmwPassiveExecCutSource 1 1 C_circ.size msgPort).Eligible msgPort doublingAdv ∧
    (Profile.all rport).Tests (sfePartyPort 2 1 1) msgPort doublingAdv C feedbackEnv ∧
    (maliciousGMWAuthTarget 2 1 1 (List Bool) (List Bool)).Tests (sfePartyPort 2 1 1) msgPort S C
      feedbackEnv ∧
    ¬ AdversaryCap (sfePartyPort 2 1 1) iport msgPort S C feedbackEnv ∧
    ¬ AdversaryCap (sfePartyPort 2 1 1) rport msgPort doublingAdv C feedbackEnv ∧
    ¬ ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) msgPort F S C feedbackEnv ∧
    ¬ ExecCap (sfePartyPort 2 1 1) (gmwPassiveCompNetPort 1 1 C_circ.size) msgPort
      (gmwPassiveProtocol C_circ) doublingAdv C feedbackEnv ∧
    ¬ (gmwPassiveExecCutTarget C_circ msgPort).Tests (sfePartyPort 2 1 1) msgPort S C feedbackEnv ∧
    ¬ (gmwPassiveExecCutSource 1 1 C_circ.size msgPort).Tests (sfePartyPort 2 1 1) msgPort
      doublingAdv C feedbackEnv ∧
    ¬ Nonempty (Witness (sfePartyPort 2 1 1) msgPort (Profile.all rport)
      (gmwPassiveExecCutTarget C_circ msgPort) (gmwPassiveProtocol C_circ) F doublingAdv S) ∧
    (gmwPassiveExecCutTarget C_circ msgPort).Tests (sfePartyPort 2 1 1) msgPort S C
      (bcScalingMsgEnv 2) ∧
    IsPPT encBool (fun κ z => exec F S C (bcScalingMsgEnv 2) κ z) ∧
    IsPPT encBool (fun κ z => exec (gmwPassiveProtocol C_circ) doublingAdv C
      (bcScalingMsgEnv 2) κ z) := by
  intro rport iport F S
  have hA : (gmwPassiveExecCutSource 1 1 C_circ.size msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, trivial⟩
  have hUnc : (Profile.all rport).Tests (sfePartyPort 2 1 1) msgPort doublingAdv C feedbackEnv :=
    ⟨feedbackEnv_isPPT, trivial⟩
  have hnoS : ¬ AdversaryCap (sfePartyPort 2 1 1) iport msgPort S C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hnoA : ¬ AdversaryCap (sfePartyPort 2 1 1) rport msgPort doublingAdv C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
  have hrej : ¬ (gmwPassiveExecCutTarget C_circ msgPort).Tests (sfePartyPort 2 1 1) msgPort S C
      feedbackEnv := fun h => hnoS h.2.1
  obtain ⟨B, hB, hcost⟩ := gmwBcScaling_polyCost (fun _ => False)
  have hcap := execCap_gmwPassiveProtocol_of_cost C_circ msgPort hA.1 C hB hcost
  have hw := gmwPassive_execCut_witness C_circ msgPort hA
  exact ⟨hA, hUnc, ⟨feedbackEnv_isPPT, trivial⟩, hnoS, hnoA, fun h => hnoS h.1, fun h => hnoA h.1,
    hrej, fun h => hnoA h.2.2, fun ⟨w⟩ => hrej (w.carry C feedbackEnv hUnc),
    hw.carry C _ ⟨bcScalingMsgEnv_isPPT 2, trivial, hcap.1⟩,
    isPPT_ideal_exec_gmwPassive_of_cost C_circ msgPort hA.1 C (bcScalingMsgEnv_isPPT 2) hB hcost,
    isPPT_real_exec_gmwPassive_of_cost C_circ msgPort hA.1 C (bcScalingMsgEnv_isPPT 2) hB hcost⟩

private theorem gmwMaliciousAndEnv_isPPT :
    maliciousAndEnv.IsPPT (sfePartyPort 2 1 1) (gmwPassiveRealNetPort 1 1 andCircuit.size) := by
  let rport := gmwPassiveRealNetPort 1 1 andCircuit.size
  let iE := WordInterface.exec (sfePartyPort 2 1 1) rport
  let _ : Finite ActiveNetR := finite_gmwPassiveNetR 1 1 andCircuit.size
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hextract : ComputableInPolyTime
      (fun p : EnvParam × List Bool => extractAttackPair (rport.replyDecoder.decode p.2))
      (encProd encEnvParam encBits) (encProd encBool encBool) :=
    (ComputableInPolyTime.of_finite extractAttackPair).comp
      (rport.replyDecoder.computableInPolyTime.comp (.snd encEnvParam encBits))
  refine gmwExecIgnore iE hlim _ (iE.isOraclePPTOn_lowerWith_bind (eb := encUnit) ?_ ?_)
  · iterate 4 refine gmwExecIgnore iE hlim _ ?_
    refine gmwExecQueryRead iE hlim (.inr (.inr (.outer (.readView 0)))) ?_
    let branch (ab : Bool × Bool) (p : EnvParam × List Bool) :
        FunctionOracleComp iE.Channel Unit :=
      ProbOracleComp.lowerWith iE p.1.replyBound (do
        let _ ← queryAdv (.inr (.sub (slot andGate0 false)
          (.inl (0, .send ⟨!ab.1, !(xor ab.1 ab.2)⟩))))
        let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inl (0, .send ⟨false, false⟩))))
        let _ ← queryAdv (.inr (.sub (slot andGate0 false) (.inr .deliver)))
        let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inr .deliver)))
        let _ ← queryAdv (.inr (.outer .finishMulGate))
        let _ ← queryAdv (.inr (.outer (.deliverOutput 1)))
        pure ())
    refine (IsOraclePPTOn.finite_cases (tagEncoding := encProd encBool encBool)
      (branch := branch) hextract fun ab => ?_).of_eq fun _ => rfl
    have hlim' := hlim.comp (ComputableInPolyTime.fst encEnvParam encBits)
    iterate 6 refine gmwExecIgnore iE hlim' _ ?_
    exact iE.isOraclePPTOn_lowerWith_pure (.const ())
  · refine gmwExecQueryRead iE (hlim.comp (.fst _ _)) (.inl (1, .query)) ?_
    exact iE.isOraclePPTOn_lowerWith_pure
      ((gmwSfeOutCheck_computable true).comp (.snd _ _))

-- Active-OT separation sanity check (reusing `ActiveSeparation.advantage_gmwFot_andCircuit_eq_one`
-- at `C = {0}`): `gmwFotProtocol andCircuit` fails `EmulatesOn`, `ConcreteEmulates` (for every
-- error surface `ε < 1`), and `BoundedEmulation`, contrasting with `gmwPassiveProtocol andCircuit`.
private example :
    let rport := gmwPassiveRealNetPort 1 1 andCircuit.size
    let cport := gmwPassiveCompNetPort 1 1 andCircuit.size
    let F := (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
    ¬ EmulatesOn (sfePartyPort 2 1 1) rport (gmwPassiveExecCutSource 1 1 andCircuit.size rport)
      (gmwPassiveExecCutTarget andCircuit rport) (gmwFotProtocol andCircuit) F ∧
    (∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
      (∀ κ b, ε κ b < 1) →
      ¬ ConcreteEmulates (gmwPassiveExecCutRuntimeSource 1 1 andCircuit.size rport)
        (gmwPassiveExecCutRuntimeTarget andCircuit rport) (gmwFotProtocol andCircuit) F Φ ε) ∧
    ¬ BoundedEmulation (sfePartyPort 2 1 1) rport cport (sfeBackPort 2)
      (gmwFotProtocol andCircuit) F ∧
    BoundedEmulation (sfePartyPort 2 1 1) rport cport (sfeBackPort 2)
      (gmwPassiveProtocol andCircuit) F := by
  intro rport cport F
  have hD := gmwPassiveExecCutSource_eligible_dummy 1 1 andCircuit.size
  have ht := gmwPassiveExecCutSource_tests_dummy 1 1 andCircuit.size {0} gmwMaliciousAndEnv_isPPT
  have hadv1 (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR) (κ : ℕ) :
      Game.advantage
        (sampled (exec (gmwFotProtocol andCircuit) (dummyAdversary 2 _ _) {0} maliciousAndEnv)
          bitOTUnaryDraw κ)
        (sampled (exec F S {0} maliciousAndEnv) bitOTUnaryDraw κ) = 1 := by
    simp only [sampled, bitOTUnaryDraw, ProbComp.eval_pure, PMF.pure_bind]
    exact advantage_gmwFot_andCircuit_eq_one S κ (encUnary κ)
  have hnotClose (S) :
      ¬ Close (exec (gmwFotProtocol andCircuit) (dummyAdversary 2 _ _) {0} maliciousAndEnv)
        (exec F S {0} maliciousAndEnv) := fun hc => by
    have hneg := hc bitOTUnaryDraw bitOTUnaryDraw_isPPT
    simp only [hadv1 S] at hneg
    exact not_negligible_const one_ne_zero hneg
  refine ⟨fun hem => ?_, fun Φ ε hε hcem => ?_, fun hbe => ?_,
    gmwPassive_boundedEmulation_of_fixedFinite andCircuit rport⟩
  · obtain ⟨S, w⟩ := hem _ hD
    exact hnotClose S (w.close {0} maliciousAndEnv ht)
  · obtain ⟨S, w⟩ := hcem _ hD
    obtain ⟨budget, _, hcap, hrt⟩ := exists_polyRuntimeSchedule gmwMaliciousAndEnv_isPPT
      bitOTUnaryDraw_isPPT (fun _ => 0) (.const 0)
    have hb := w.bound 0 (budget 0) {0} maliciousAndEnv bitOTUnaryDraw ⟨ht.2, hcap 0, hrt 0⟩
    rw [hadv1 S 0] at hb
    exact not_lt_of_ge hb (hε 0 (budget 0))
  · obtain ⟨S, w⟩ := hbe.emulates _ ⟨hD.1, trivial⟩
    have hrb : Machine.IsReplyBounded (gmwFotProtocol andCircuit) WordInterface.empty
        (WordInterface.protocol (sfePartyPort 2 1 1) cport) :=
      ⟨fun _ => 6 * 1 + 1 + 90 * andCircuit.size + 17, PolyBounded.const _, fun _ q _ y _ =>
        match q with
        | .inl _ => (length_sfePartyPort_reply_le 2 1 1 y.1).trans (by
            dsimp only
            omega)
        | .inr _ => length_gmwPassiveCompNetPort_reply_le 1 1 andCircuit.size y.1⟩
    have hpc : ProtocolCap (sfePartyPort 2 1 1) cport (gmwFotProtocol andCircuit)
        (dummyAdversary 2 _ _) {0} maliciousAndEnv :=
      ReplyCap.of_global _ {0} hrb.routeCorrupt
    exact hnotClose S (w.close {0} maliciousAndEnv ⟨gmwMaliciousAndEnv_isPPT, ht.2.2, hpc⟩)

end GMW2PCExecCut

/-! ### 10. Multi-round reactive SFE (`ReactiveSFE.{Functionality,Layout,Hybrid}`, `#1212`) -/

section ReactiveSFE

open Cslib.Circuits
open scoped NNReal

/-- Fixed-width, growing-round 2-party reactive SFE schedule (`maxRounds κ = κ + 2`). -/
private def rsfeLatchCfg : ReactiveSFEParams where
  maxRounds κ := κ + 2
  wState _ := 1
  wIn _ := 1
  wOut _ := 1

/-- Growing-output 2-party reactive SFE schedule (`maxRounds κ = κ + 2`, `wOut κ = κ + 1`). -/
private def rsfeGrowCfg : ReactiveSFEParams where
  maxRounds κ := κ + 2
  wState _ := 1
  wIn _ := 1
  wOut κ := κ + 1

/-- Exponential round-count variant of `rsfeGrowCfg` (`maxRounds κ = 2 ^ κ`). -/
private def rsfeExpRoundsCfg : ReactiveSFEParams :=
  { rsfeGrowCfg with maxRounds := fun κ => 2 ^ κ }

/-- Two-party 1-gate stateful AND-latch: `st' = x₀ && x₁`, `y₀ = st`, `y₁ = x₁`. -/
private def rsfeLatchCircuit : Circuit Boolean.signature (1 + 2 * 1) (1 + 2 * 1) where
  size := 1
  program := .gate .empty ⟨.and, fun | 0 => .input 1 | 1 => .input 2⟩
  outputs := fun | 0 => .gate 0 | 1 => .input 0 | 2 => .input 2

/-- Constant-circuit family wrapping `rsfeLatchCircuit`. -/
private def rsfeLatchFamily : ReactiveSFECircuitFamily 2 rsfeLatchCfg :=
  fun _ => rsfeLatchCircuit

/-- Transition matching `rsfeLatchCircuit` on length-3 words and returning `[true, true, true]` on
any other length (separating unreachable invalid states from `fReactiveSFECircuitFamily`). -/
private def rsfeLatchF (p : ℕ × List Bool) : List Bool :=
  if p.2.length = 3 then
    [p.2.getD 1 false && p.2.getD 2 false, p.2.getD 0 false, p.2.getD 2 false]
  else [true, true, true]

/-- Growing-output 2-party AND-latch family: `st' = x₀ && x₁`, all `2 * (κ + 1)` output bits copy
the incoming hidden state `st`. -/
private def rsfeGrowFamily : ReactiveSFECircuitFamily 2 rsfeGrowCfg := fun κ =>
  ({ size := 1
     program := .gate .empty ⟨.and, fun | 0 => .input 1 | 1 => .input 2⟩
     outputs := fun j => if j.val = 0 then .gate 0 else .input 0 } :
    Circuit Boolean.signature (1 + 2 * 1) (1 + 2 * (κ + 1)))

/-- Stateless (`wState = 0`) 2-party identity circuit for cross-round barrier-chaining checks. -/
private def rsfeStatelessCircuit : Circuit Boolean.signature (0 + 2 * 1) (0 + 2 * 1) where
  size := 0
  program := .empty
  outputs := fun j => .input j

private theorem rsfeLatchCircuit_eval (κ : ℕ) (x : Fin (1 + 2 * 1) → Bool)
    (j : Fin (1 + 2 * 1)) :
    rsfeLatchCircuit.eval Boolean.interpretation x j =
      (rsfeLatchF (κ, List.ofFn x)).getD j.val false := by
  fin_cases j
  · change (Program.empty.gate _).eval Boolean.interpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    simp [Line.eval, Boolean.interpretation, rsfeLatchF]
  · simp [rsfeLatchCircuit, rsfeLatchF, Circuit.eval]
  · simp [rsfeLatchCircuit, rsfeLatchF, Circuit.eval]

private theorem rsfeLatchF_poly :
    ComputableInPolyTime rsfeLatchF (encProd encUnary encBits) encBits := by
  have hu := ComputableInPolyTime.snd encUnary encBits
  have hb (k : ℕ) : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.getD k false)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.listGetD_binary (encA := encBool) false hu (.const k)
  have hlen := (ComputableInPolyTime.length_bits_comp hu).decide_eq' (.const 3)
  have h3 : ComputableInPolyTime (fun p : ℕ × List Bool =>
      [p.2.getD 1 false && p.2.getD 2 false, p.2.getD 0 false, p.2.getD 2 false])
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.bool_and' (hb 1) (hb 2))
      (ComputableInPolyTime.bitsCons (hb 0)
        (ComputableInPolyTime.bitsCons (hb 2) (.const [])))
  exact hlen.ite_decide h3 (.const [true, true, true])

private theorem rsfeGrowFamily_code_poly :
    ComputableInPolyTime (fun κ => (rsfeGrowFamily κ).code) encUnary Boolean.encCode := by
  have hlen : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary := by
    realize_ppt
  have houts := ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encNat) 3)
    (ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const (encOut := encNat) 0))
  refine ((ComputableInPolyTime.const (rsfeGrowFamily 0).code.1).prod houts).of_enc_eq fun κ =>
    congrArg Boolean.encCode (Prod.ext rfl ?_)
  refine List.ext_getElem (by
      simp only [rsfeGrowFamily, rsfeGrowCfg, Circuit.code, List.length_ofFn, List.length_cons,
        List.length_replicate]
      omega) fun j hj _ => ?_
  cases j with
  | zero => simp [rsfeGrowFamily, rsfeGrowCfg, Circuit.code, Wire.toNat_gate]
  | succ k =>
    simp only [rsfeGrowFamily, rsfeGrowCfg, Circuit.code, List.getElem_ofFn, Nat.succ_ne_zero,
      ↓reduceIte, Wire.toNat_input, Fin.val_zero, List.getElem_cons_succ, List.getElem_replicate]

private theorem rsfe_not_polyBounded_two_pow : ¬ PolynomiallyBounded (fun κ : ℕ => 2 ^ κ) := by
  intro h
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp h
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  exact not_lt_of_ge (hcd κ) hκ

/-- Stateful evaluation, hidden-state carry separation, distinct per-party output slicing, width
lemmas, and prefix congruence (`reactiveSFEEvalAt_congr`). -/
private example :
    let F := fun u => rsfeLatchF (0, u)
    let xsT : ℕ → Fin 2 → List Bool := fun r _ => if r = 0 then [true] else [false]
    let xsF : ℕ → Fin 2 → List Bool := fun r i => if r = 0 && i == 1 then [true] else [false]
    let xsT' : ℕ → Fin 2 → List Bool := fun _ _ => [true]
    reactiveSFENextState 1 F [false] (xsT 0) = [true] ∧
    reactiveSFEStateAt 1 F xsT 1 = [true] ∧
    reactiveSFEStateAt 1 F xsF 1 = [false] ∧
    (reactiveSFEStateAt 1 F xsT 3).length = 1 ∧
    (reactiveSFEEvalAt 1 1 F xsT 1 0).length = 1 ∧
    reactiveSFEEvalAt 1 1 F xsT 0 0 = [false] ∧
    reactiveSFEEvalAt 1 1 F xsF 0 0 = [false] ∧
    reactiveSFEEvalAt 1 1 F xsT 0 1 = [true] ∧
    reactiveSFEEvalAt 1 1 F xsT 1 0 = [true] ∧
    reactiveSFEEvalAt 1 1 F xsF 1 0 = [false] ∧
    reactiveSFEEvalAt 1 1 F xsT 1 0 ≠ reactiveSFEEvalAt 1 1 F xsF 1 0 ∧
    reactiveSFEEvalAt 1 1 F xsT 0 0 = reactiveSFEEvalAt 1 1 F xsT' 0 0 := by
  intro F xsT xsF xsT'
  refine ⟨by decide, by decide, by decide, length_reactiveSFEStateAt 1 F xsT 3,
    length_reactiveSFEEvalAt 1 1 F xsT 1 0, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  exact reactiveSFEEvalAt_congr (wIn := 1) (fun _ _ _ _ => rfl)
    (fun t ht => by
      obtain rfl := Nat.eq_zero_of_le_zero ht
      rfl)
    (fun t ht i => by
      obtain rfl := Nat.eq_zero_of_le_zero ht
      rfl) 0

/-- Pipelined submission, round-prefix gating, non-locking wrong-length rejection, write-once
locking, out-of-range status/input rejection, and `ReactiveSFEState.Valid` preservation. -/
private example :
    let s0 : ReactiveSFEState 2 := { secParam := 0, canAbort := false }
    let s1 := (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.input 1 [false]) s0).2
    let s2 := (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 1 (.input 1 [false]) s1).2
    let sBadDel := (ReactiveSFEState.onBackdoor rsfeLatchCfg (.deliver 1 0) s2).2
    let sBadLen := (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.input 0 [true, true]) s2).2
    let sOor := (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.input 2 [true]) s2).2
    let s3 := (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.input 0 [true]) sBadLen).2
    let sDup := (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.input 0 [false]) s3).2
    let s4 := (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 1 (.input 0 [true]) sDup).2
    let s5 := (ReactiveSFEState.onBackdoor rsfeLatchCfg (.deliver 1 0) s4).2
    ReactiveSFEState.prefixSubmitted s2 1 = false ∧
    sBadDel = s2 ∧ sBadLen = s2 ∧ sOor = s2 ∧ sDup = s3 ∧
    ReactiveSFEState.roundInputs s4 0 0 = [true] ∧
    (∀ t ≤ 1, ∀ j : Fin 2, (s4.inputs.lookup (t, j)).isSome = true) ∧
    (ReactiveSFEState.roundStatus s5 2 1).delivered 0 = true ∧
    (ReactiveSFEState.roundStatus s5 2 5).submitted 0 = false ∧
    (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.query 1) s5).1 =
      some (.output [true]) ∧
    ReactiveSFEState.Valid rsfeLatchCfg 0 ∅ s5 := by
  intro s0 s1 s2 sBadDel sBadLen sOor s3 sDup s4 s5
  have hv0 : ReactiveSFEState.Valid rsfeLatchCfg 0 ∅ s0 :=
    ⟨rfl, rfl, fun _ _ _ h => nomatch h⟩
  have hv1 := ReactiveSFEState.Valid.onInput hv0 rsfeLatchF 0 (.input 1 [false])
  have hv2 := ReactiveSFEState.Valid.onInput hv1 rsfeLatchF 1 (.input 1 [false])
  have hvB := ReactiveSFEState.Valid.onInput hv2 rsfeLatchF 0 (.input 0 [true, true])
  have hv3 := ReactiveSFEState.Valid.onInput hvB rsfeLatchF 0 (.input 0 [true])
  have hvD := ReactiveSFEState.Valid.onInput hv3 rsfeLatchF 0 (.input 0 [false])
  have hv4 := ReactiveSFEState.Valid.onInput hvD rsfeLatchF 1 (.input 0 [true])
  have hv5 := ReactiveSFEState.Valid.onBackdoor hv4 (.deliver 1 0)
  have hpre : ReactiveSFEState.prefixSubmitted s4 1 = true := by decide
  have hs5 : s5 = {
      inputs := [((0, 1), [true]), ((0, 0), [true]), ((1, 1), [false]), ((1, 0), [false])]
      delivered := [(1, 0)] } := rfl
  refine ⟨by decide, rfl, rfl, rfl, rfl, by decide,
    (ReactiveSFEState.prefixSubmitted_eq_true s4 1).mp hpre,
    by decide, by decide, ?_, hv5⟩
  rw [hs5]
  rfl

/-- Corruption-gated abort separation (`Cset = ∅` vs. `Cset = {0}`), persistence of
already-delivered outputs after abort, out-of-range `query` returning `none` even after abort, and
unreachable invalid-state separation between `fReactiveSFECircuitFamily` and `fReactiveSFE`. -/
private example :
    let idF := fReactiveSFE 2 rsfeLatchCfg rsfeLatchF
    let idC := fReactiveSFECircuitFamily 2 rsfeLatchCfg rsfeLatchFamily
    let sDel : ReactiveSFEState 2 :=
      { secParam := 0, inputs := [((0, 0), [true]), ((0, 1), [true])],
        delivered := [(0, 0)], aborted := false, canAbort := true }
    let sAb := (ReactiveSFEState.onBackdoor rsfeLatchCfg .abort sDel).2
    let sInv : ReactiveSFEState 2 :=
      { secParam := 0, inputs := [((0, 0), []), ((0, 1), [false])],
        delivered := [(0, 0)], aborted := false, canAbort := false }
    (idF.init 0 ∅ >>= idF.onBackdoor .abort) =
      pure (.ack, { secParam := 0, aborted := false, canAbort := false }) ∧
    (idF.init 0 {0} >>= idF.onBackdoor .abort) =
      pure (.ack, { secParam := 0, aborted := true, canAbort := true }) ∧
    (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.query 0) sAb).1 =
      some (.output [false]) ∧
    (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 1 (.query 0) sAb).1 = some .aborted ∧
    (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 1 (.query 2) sAb).1 = none ∧
    ¬ ReactiveSFEState.Valid rsfeLatchCfg 0 ∅ sInv ∧
    (idC.onInput 0 (.query 0) sInv) ≠ (idF.onInput 0 (.query 0) sInv) := by
  intro idF idC sDel sAb sInv
  refine ⟨by simp [idF, fReactiveSFE, ReactiveSFEState.onBackdoor],
    by simp [idF, fReactiveSFE, ReactiveSFEState.onBackdoor],
    rfl, rfl, rfl,
    fun hv => by simpa [sInv, rsfeLatchCfg] using hv.inputs_length 0 0 [] rfl,
    fun heq => ?_⟩
  have hp : ReactiveSFEState.onInput rsfeLatchCfg
      (fun p => Cslib.Complexity.evalCircuitOutputs (rsfeLatchFamily p.1).code p.2)
      0 (.query 0) sInv = (some (.output [false]), sInv) := rfl
  have hq : ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.query 0) sInv =
      (some (.output [true]), sInv) := rfl
  have heq' : (pure (some (SFEOutput.output [false]), sInv) :
      ProbComp (Option (SFEOutput (List Bool)) × ReactiveSFEState 2)) =
      pure (some (.output [true]), sInv) := by
    have h0 : (pure (ReactiveSFEState.onInput rsfeLatchCfg
        (fun p => Cslib.Complexity.evalCircuitOutputs (rsfeLatchFamily p.1).code p.2)
        0 (.query 0) sInv) : ProbComp _) =
        pure (ReactiveSFEState.onInput rsfeLatchCfg rsfeLatchF 0 (.query 0) sInv) := heq
    rwa [hp, hq] at h0
  have h3 := congrArg (fun c => c.eval (some (.output [false]), sInv)) heq'
  simp [ProbComp.eval_pure, PMF.pure_apply] at h3

/-- Binary word-port and equivalence round-trips. -/
private example (x : ReactiveSFEInput) (b : ReactiveSFEBackdoor 2)
    (iq : ReactiveSFEIdealQ 2) (ir : ReactiveSFEIdealR 2)
    (rq : ReactiveSFERealQ 2) (rr : ReactiveSFERealR 2) :
    reactiveSFEInputEquiv.symm (reactiveSFEInputEquiv x) = x ∧
    (reactiveSFEBackdoorEquiv 2).symm (reactiveSFEBackdoorEquiv 2 b) = b ∧
    reactiveSFEInputPort.queryDecoder.decode (reactiveSFEInputPort.query x) = x ∧
    (reactiveSFEPartyPort 2).queryDecoder.decode ((reactiveSFEPartyPort 2).query (1, x)) = (1, x) ∧
    (reactiveSFEBackPort 2).queryDecoder.decode ((reactiveSFEBackPort 2).query b) = b ∧
    (reactiveSFEIdealNetPort 2).queryDecoder.decode ((reactiveSFEIdealNetPort 2).query iq) = iq ∧
    (reactiveSFEIdealNetPort 2).replyDecoder.decode ((reactiveSFEIdealNetPort 2).reply ir) = ir ∧
    (reactiveSFERealNetPort 2).queryDecoder.decode ((reactiveSFERealNetPort 2).query rq) = rq ∧
    (reactiveSFERealNetPort 2).replyDecoder.decode ((reactiveSFERealNetPort 2).reply rr) = rr :=
  ⟨reactiveSFEInputEquiv.symm_apply_apply x,
    (reactiveSFEBackdoorEquiv 2).symm_apply_apply b,
    reactiveSFEInputPort.queryDecoder.decode_enc x,
    (reactiveSFEPartyPort 2).queryDecoder.decode_enc (1, x),
    (reactiveSFEBackPort 2).queryDecoder.decode_enc b,
    (reactiveSFEIdealNetPort 2).queryDecoder.decode_enc iq,
    (reactiveSFEIdealNetPort 2).replyDecoder.decode_enc ir,
    (reactiveSFERealNetPort 2).queryDecoder.decode_enc rq,
    (reactiveSFERealNetPort 2).replyDecoder.decode_enc rr⟩

/-- Layout structural laws, hidden next-state wire non-opening separation, and malformed raw
`CircuitCode` self-referential boundary (`([(.not, [0])], [])` at `wState = wIn = 0`). -/
private example (r : ℕ) (i : Fin 2) :
    let code := rsfeLatchCircuit.code
    let stride := reactiveSFECodeStride 2 1 1 code
    let bad : Cslib.Complexity.CircuitCode := ([(.not, [0])], [])
    0 < reactiveSFECodeStride 0 0 0 ([], []) ∧
    stride = 14 ∧
    reactiveSFECap 2 rsfeLatchCfg rsfeLatchFamily 0 = 28 ∧
    reactiveSFEShiftGate 14 (.xor 11 7) = .xor 25 21 ∧
    (reactiveSFERoundOpenWires 2 1 1 code r i).length = 2 ∧
    (reactiveSFERoundPartyCmds 2 1 1 code r i [true]).length ≤ stride + 2 * 2 ∧
    ((reactiveSFERoundWireSpec 2 1 1 code r).map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ reactiveSFERoundWireSpec 2 1 1 code r,
      r * stride ≤ p.1 ∧ p.1 < (r + 1) * stride ∧ ∀ u ∈ p.2.deps, u < p.1) ∧
    (∀ w ∈ reactiveSFERoundOpenWires 2 1 1 bad r i,
      r * reactiveSFECodeStride 2 1 1 bad ≤ w ∧ w < (r + 1) * reactiveSFECodeStride 2 1 1 bad) ∧
    (∀ cmd ∈ reactiveSFERoundPartyCmds 2 1 1 code 1 i [true], cmd.wiresLt (2 * stride)) ∧
    (r * stride + 1 + i.val, AuthGMWWireOp.input i) ∈ reactiveSFERoundWireSpec 2 1 1 code r ∧
    r * stride + gmwCodeOutBase 1 3 code ∉ reactiveSFERoundOpenWires 2 1 1 code r i ∧
    (4, AuthGMWWireOp.gate (.not 4)) ∈ reactiveSFERoundWireSpec 1 0 0 bad 0 := by
  intro code stride bad
  have hst : stride = 14 := by
    simpa [stride, code, rsfeLatchCircuit] using reactiveSFECodeStride_eq rsfeLatchCircuit
  have hdiv : (code.2.length - 1) / 2 = 1 := by decide
  refine ⟨reactiveSFECodeStride_pos 0 0 0 ([], []), hst, by decide, rfl,
    (length_reactiveSFERoundOpenWires 2 1 1 code r i).trans (by rw [hdiv]),
    (length_reactiveSFERoundPartyCmds_le 2 1 1 code r i [true]).trans_eq (by rw [hdiv]),
    reactiveSFERoundWireSpec_sorted rsfeLatchCircuit r,
    fun _ hp => reactiveSFERoundWireSpec_bounds rsfeLatchCircuit r hp,
    fun _ hw => reactiveSFERoundOpenWires_bounds bad r i hw,
    fun _ hc => reactiveSFERoundPartyCmds_wiresLt rsfeLatchCircuit (by omega) i [true] hc,
    mem_reactiveSFERoundWireSpec_input_iff.mpr ⟨0, by omega, by simp [stride]⟩,
    fun hmem => ?_, by decide⟩
  rcases (mem_reactiveSFERoundOpenWires_iff (C := rsfeLatchCircuit)).mp hmem with h | ⟨j, _, h⟩
  · have hob : gmwCodeOutBase 1 3 code = 11 := by decide
    have hzb : gmwZeroBarrier 1 3 = 7 := by decide
    change r * stride + gmwCodeOutBase 1 3 code = r * stride + gmwZeroBarrier 1 3 at h
    omega
  · change r * stride + gmwCodeOutBase 1 3 code =
      r * stride + (gmwCodeOutBase 1 3 code + 1 + (i.val * 1 + j)) at h
    omega

/-- Evaluation soundness of the round-strided layout on `rsfeLatchCircuit`, including round-1
hidden-state carry (`evalWireOp_eq_reactiveSFEExpectedVal`) and output-wire separation. -/
private example :
    let xs : ℕ → Fin 2 → List Bool := fun r _ => if r = 0 then [true] else [false]
    let stride := reactiveSFECodeStride 2 1 1 rsfeLatchCircuit.code
    let ob := gmwCodeOutBase 1 3 rsfeLatchCircuit.code
    let zb := gmwZeroBarrier 1 3
    reactiveSFEExpectedVal rsfeLatchCircuit xs (1 * stride + zb) = false ∧
    reactiveSFEExpectedVal rsfeLatchCircuit xs (0 * stride + (ob + 1 + 0)) = false ∧
    reactiveSFEExpectedVal rsfeLatchCircuit xs (1 * stride + (ob + 1 + 0)) = true ∧
    reactiveSFEExpectedVal rsfeLatchCircuit xs (1 * stride + 0) =
      reactiveSFEExpectedVal rsfeLatchCircuit xs (0 * stride + ob) := by
  intro xs stride ob zb
  let a : AuthGMWState 2 :=
    { cap := 2 * stride
      wires := fun u => some (reactiveSFEExpectedVal rsfeLatchCircuit xs u) }
  have hlen : ∀ t (i : Fin 2), (xs t i).length = 1 := fun t _ => by
    dsimp only [xs]
    split_ifs <;> rfl
  have h0 := reactiveSFEExpectedVal_outWire (F := fun u => rsfeLatchF (0, u))
    (rsfeLatchCircuit_eval 0) (xs := xs) (r := 0) (fun t _ => hlen t) 0 (j := 0) (by omega)
  have h1 := reactiveSFEExpectedVal_outWire (F := fun u => rsfeLatchF (0, u))
    (rsfeLatchCircuit_eval 0) (xs := xs) (r := 1) (fun t _ => hlen t) 0 (j := 0) (by omega)
  have hzb0 : reactiveSFEExpectedVal rsfeLatchCircuit xs zb = false := by
    simpa [zb] using reactiveSFEExpectedVal_zeroBarrier rsfeLatchCircuit xs 0
  have hspec : (1 * stride + 0, AuthGMWWireOp.gate (.xor (0 * stride + ob + 0) (0 * stride + zb))) ∈
      reactiveSFERoundWireSpec 2 1 1 rsfeLatchCircuit.code 1 := by decide
  have hev := evalWireOp_eq_reactiveSFEExpectedVal (C := rsfeLatchCircuit) (a := a) (xs := xs)
    (fun t _ => hlen t) (fun _ _ _ _ h => nomatch h) (fun _ _ h => (Option.some.inj h).symm)
    hspec (v := reactiveSFEExpectedVal rsfeLatchCircuit xs (0 * stride + ob))
    (by simp [a, AuthGMWState.evalWireOp, hzb0])
  exact ⟨reactiveSFEExpectedVal_zeroBarrier rsfeLatchCircuit xs 1,
    h0.trans (by decide), h1.trans (by decide), hev.symm⟩

/-- Positive and negative `ReactiveWireDeps` witnesses at `wState = 0`: defining round 1's output
wire forces round 0's zero barrier and every round-0 input bit to be committed even with no hidden
state wires, refuting a state that omits party 0's round-0 input. -/
private example :
    let code := rsfeStatelessCircuit.code
    let stride := reactiveSFECodeStride 2 0 1 code
    let wOut1 := 1 * stride + (gmwCodeOutBase 1 2 code + 0 + 0)
    let aGood : AuthGMWState 2 :=
      { cap := 2 * stride
        wires := fun w => if w < 2 * stride then some false else none
        inputVal := fun _ _ => some false }
    let aBad : AuthGMWState 2 :=
      { cap := 2 * stride
        wires := fun w => if w = wOut1 then some false else none
        inputVal := fun w i => if w = 0 ∧ i = 0 then none else some false }
    ReactiveWireDeps rsfeStatelessCircuit aGood ∧
    (aGood.inputVal 0 0).isSome = true ∧
    ¬ ReactiveWireDeps rsfeStatelessCircuit aBad := by
  intro code stride wOut1 aGood aBad
  have hst : stride = 8 := by decide
  have hopen : wOut1 ∈ reactiveSFERoundOpenWires 2 0 1 code 1 0 := by decide
  have hgood : ReactiveWireDeps rsfeStatelessCircuit aGood := ⟨fun w hw => by
    have hwlt : w < 16 := by
      dsimp only [aGood] at hw
      split_ifs at hw with h
      · omega
      · cases hw
    have hcov : ∀ u : Fin 16, ∃ op ∈ (reactiveSFERoundWireSpec 2 0 1 code (u.val / 8)).map Prod.snd,
        (u.val, op) ∈ reactiveSFERoundWireSpec 2 0 1 code (u.val / 8) ∧
          ∀ d ∈ op.deps, d < 16 := by decide
    obtain ⟨op, _, hmem, hdeps⟩ := hcov ⟨w, hwlt⟩
    refine ⟨op, by simpa [stride, code, hst] using hmem, fun d hd => ?_, fun _ _ => rfl⟩
    simp [aGood, hst, hdeps d hd]⟩
  have hzb1 := ReactiveWireDeps.zeroBarrier_of_openWire hgood hopen (by decide)
  have hzb0 := (ReactiveWireDeps.of_zeroBarrier hgood 1 hzb1).2 0 (by omega)
  have hin0 := (ReactiveWireDeps.of_zeroBarrier hgood 0 hzb0).1 0 0 (by omega)
  refine ⟨hgood, by simpa using hin0, fun hbad => ?_⟩
  have hb1 := ReactiveWireDeps.zeroBarrier_of_openWire hbad hopen (by simp [aBad])
  have hb0 := (ReactiveWireDeps.of_zeroBarrier hbad 1 hb1).2 0 (by omega)
  have hbi := (ReactiveWireDeps.of_zeroBarrier hbad 0 hb0).1 0 0 (by omega)
  simp [aBad] at hbi

/-- Concrete 2-round association-list evaluation of `reactiveSFERoundPartyCmds`,
`reactiveSFERoundWireSpec`, and `reactiveSFERoundOpenWires` on `rsfeLatchCircuit` via
`AuthGMWWireOp.eval` (checking unanimous wire and opening votes from both parties and decoding via
`gmwDecodeOpenReplies`): round-0 `(true, true)` vs. `(false, true)` both return `[false]` to party 0
in round 0, then diverge to `[true]` vs. `[false]` in round 1, while wire `11` (the hidden
next-state wire) receives no `.openTo` vote. -/
private def rsfeStepAuthRound (r : ℕ) (b0 b1 : Bool) (ws : List (ℕ × Bool)) :
    Option (List Bool) × List (ℕ × Bool) :=
  let code := rsfeLatchCircuit.code
  let c0 := reactiveSFERoundPartyCmds 2 1 1 code r 0 [b0]
  let c1 := reactiveSFERoundPartyCmds 2 1 1 code r 1 [b1]
  let hasVote (cs : List (AuthGMWInput 2)) (w : ℕ) : AuthGMWWireOp 2 → Bool
    | .input o => cs.any fun | .commitInput w' o' _ => w' == w && o' == o | _ => false
    | .gate g => cs.contains (.gate w g)
  let inVals : List ((ℕ × Fin 2) × Bool) :=
    (c0.filterMap fun | .commitInput w o b => if o == 0 then some ((w, o), b) else none | _ => none)
    ++ (c1.filterMap fun
      | .commitInput w o b => if o == 1 then some ((w, o), b) else none | _ => none)
  let ws' := (reactiveSFERoundWireSpec 2 1 1 code r).foldl (fun acc p =>
    if hasVote c0 p.1 p.2 && hasVote c1 p.1 p.2 then
      match AuthGMWWireOp.eval (fun u => acc.lookup u)
          (fun u i => inVals.lookup (u, i)) p.1 p.2 with
      | some v => (p.1, v) :: acc
      | none => acc
    else acc) ws
  let openWs := reactiveSFERoundOpenWires 2 1 1 code r 0
  let reps := openWs.map fun w =>
    if c0.contains (.openTo w 0) && c1.contains (.openTo w 0) then (ws'.lookup w).map .opened
    else none
  (match gmwDecodeOpenReplies reps with | some (.output v) => some v | _ => none, ws')

private example :
    let r0T := rsfeStepAuthRound 0 true true []
    let r1T := rsfeStepAuthRound 1 false false r0T.2
    let r0F := rsfeStepAuthRound 0 false true []
    let r1F := rsfeStepAuthRound 1 false false r0F.2
    r0T.1 = some [false] ∧ r1T.1 = some [true] ∧
    r0F.1 = some [false] ∧ r1F.1 = some [false] ∧
    !(reactiveSFERoundPartyCmds 2 1 1 rsfeLatchCircuit.code 0 0 [true]).contains (.openTo 11 0) :=
  by decide

/-- Per-component polynomial-time certificates for the round-strided layout compilers (including
exponential binary round index `2 ^ κ`). -/
private example :
    ComputableInPolyTime (fun κ => reactiveSFECodeStride 2 1 1 (rsfeGrowFamily κ).code)
      encUnary encUnary ∧
    ComputableInPolyTime (fun κ => reactiveSFERoundWireSpec 2 1 1 (rsfeGrowFamily κ).code (2 ^ κ))
      encUnary (encGMWWireSpec 2) ∧
    ComputableInPolyTime
      (fun κ => reactiveSFERoundOpenWires 2 1 1 (rsfeGrowFamily κ).code (2 ^ κ) 0)
      encUnary (encList encNat) ∧
    ComputableInPolyTime
      (fun κ => reactiveSFERoundPartyCmds 2 1 1 (rsfeGrowFamily κ).code (2 ^ κ) 0 [true])
      encUnary (encList (authGMWInputPort 2).query) := by
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  exact ⟨computableInPolyTime_reactiveSFECodeStride 2 h1 h1 rsfeGrowFamily_code_poly,
    computableInPolyTime_reactiveSFERoundWireSpec 2 h1 h1 rsfeGrowFamily_code_poly .binary_two_pow,
    computableInPolyTime_reactiveSFERoundOpenWires 2 h1 h1 rsfeGrowFamily_code_poly .binary_two_pow
      (.const 0),
    computableInPolyTime_reactiveSFERoundPartyCmds 2 h1 h1 rsfeGrowFamily_code_poly .binary_two_pow
      (.const 0) (.const [true])⟩

/-- Direct checks of the shared `AuthGMW.PolyTime` and `PPT.SteadyComposition` helpers. -/
private example (M : ℕ) (hM : 0 < M) (q : (Fin 2 × ReactiveSFEInput) ⊕ (Unit ⊕ Unit))
    (st : List (ℕ × Fin 2)) :
    encAuthGMWGateSum (.inl true) = encAuthGMWGateOp (.const true) ∧
    ComputableInPolyTime (fun b : Bool => AuthGMWGateOp.const b) encBool encAuthGMWGateOp ∧
    ComputableInPolyTime (fun u : ℕ => AuthGMWGateOp.not u) encNat encAuthGMWGateOp ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => AuthGMWGateOp.xor p.1 p.2)
      (encProd encNat encNat) encAuthGMWGateOp ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => AuthGMWGateOp.and p.1 p.2)
      (encProd encNat encNat) encAuthGMWGateOp ∧
    ComputableInPolyTime
      (fun x : ℕ × (ℕ × AuthGMWWireOp 2) => match x.2 with
        | (w, .input o) => AuthGMWInput.commitInput w o
            (if o = 0 ∧ x.1 ≤ w then [true].getD (w - x.1) false else false)
        | (w, .gate g) => .gate w g)
      (encProd encNat (encProd encNat (encAuthGMWWireOp 2))) (authGMWInputPort 2).query ∧
    ((authGMWPartyPort 2).query (0, .queryOpen 0)).length + 1 ≤
      5 * (encNat M).length + 4 * 2 + 10 ∧
    OracleComp.IsCostBounded (WordInterface.protocol (authGMWPartyPort 2) unitPort).requestCost
      (((hybridWrap (NQ := Unit) (NR := Unit)
        (reactiveSFEHybrid 2 rsfeLatchCfg rsfeLatchFamily 0 ∅)).handle q).run st)
      ((2 * reactiveSFECodeStride 2 1 1 rsfeLatchCircuit.code + 2) *
          (5 * (encNat (reactiveSFECap 2 rsfeLatchCfg rsfeLatchFamily 0)).length + 4 * 2 + 10) +
        q.elim (fun _ => 0) fun a => ((WordPort.sum unitPort unitPort).query a).length) :=
  ⟨rfl,
    computable_authGMWGateOp_of_sum (s := Sum.inl) (fun _ => rfl) (by realize_ppt),
    computable_authGMWGateOp_not .id',
    computable_authGMWGateOp_xor (.fst _ _) (.snd _ _),
    computable_authGMWGateOp_and (.fst _ _) (.snd _ _),
    (computable_authGMWInput_wireCmd 2 .id' (.const (0 : Fin 2)) (.const [true])).of_enc_eq
      (fun ⟨_, _, op⟩ => congrArg (authGMWInputPort 2).query (by
        cases op with
        | input o => exact congrArg (AuthGMWInput.commitInput _ o) (if_congr Iff.rfl rfl rfl)
        | gate _ => rfl)),
    length_authGMWPartyPort_query_le_of_wiresLt 0 (cmd := .queryOpen 0) hM,
    isCostBounded_hybridWrap (NQ := Unit) (NR := Unit) unitPort (authGMWPartyPort 2) unitPort
      (reactiveSFEHybrid 2 rsfeLatchCfg rsfeLatchFamily 0 ∅)
      (reactiveSFEHybrid_isCostBounded 2 rsfeLatchCfg rsfeLatchFamily 0) q st⟩

/-- Round-2 `evalWireOp_eq_reactiveSFEExpectedVal` succeeds even when round-0 input `xs 0 0 = []`
has wrong length `0 ≠ 1`, exercising the `t + 1 = r` hypothesis. -/
private example :
    let xs : ℕ → Fin 2 → List Bool := fun r _ => if r = 0 then [] else [false]
    let stride := reactiveSFECodeStride 2 1 1 rsfeLatchCircuit.code
    (xs 0 0).length ≠ 1 ∧
    reactiveSFEExpectedVal rsfeLatchCircuit xs (2 * stride + 0) =
      reactiveSFEExpectedVal rsfeLatchCircuit xs
        (1 * stride + gmwCodeOutBase 1 3 rsfeLatchCircuit.code) := by
  intro xs stride
  let a : AuthGMWState 2 :=
    { cap := 3 * stride, wires := fun u => some (reactiveSFEExpectedVal rsfeLatchCircuit xs u) }
  have hzb1 : reactiveSFEExpectedVal rsfeLatchCircuit xs (stride + gmwZeroBarrier 1 3) = false := by
    simpa [stride] using reactiveSFEExpectedVal_zeroBarrier rsfeLatchCircuit xs 1
  have hspec : (2 * stride + 0, AuthGMWWireOp.gate
      (.xor (1 * stride + gmwCodeOutBase 1 3 rsfeLatchCircuit.code + 0)
        (1 * stride + gmwZeroBarrier 1 3))) ∈
      reactiveSFERoundWireSpec 2 1 1 rsfeLatchCircuit.code 2 := by decide
  refine ⟨by decide, (evalWireOp_eq_reactiveSFEExpectedVal (C := rsfeLatchCircuit) (a := a)
    (xs := xs) (fun t ht _ => by
      obtain rfl : t = 1 := by omega
      rfl)
    (fun _ _ _ _ h => nomatch h) (fun _ _ h => (Option.some.inj h).symm) hspec
    (by simp [a, stride, AuthGMWState.evalWireOp, hzb1])).symm⟩

/-- Uniform strict-PPT, request-cost, and generic subroutine-composition checks on
`rsfeLatchCfg`, growing `rsfeGrowCfg` (`wOut κ = κ + 1`), and exponential `rsfeExpRoundsCfg`
(`maxRounds κ = 2 ^ κ`, strictly non-polynomial), including composing `reactiveSFEHybrid` with
`authGMW2WordProtocolOfBitOT` at the exact `reactiveSFECap`. -/
private example (κ : ℕ) (q : (Fin 2 × ReactiveSFEInput) ⊕ Unit) (st : List (ℕ × Fin 2)) :
    let cap := reactiveSFECap 2 rsfeGrowCfg rsfeGrowFamily
    ¬ PolynomiallyBounded rsfeExpRoundsCfg.maxRounds ∧
    (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol.PolyBounded 0 ∧
    (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).IsPPT
      (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ∧
    (fReactiveSFECircuitFamily 2 rsfeExpRoundsCfg rsfeGrowFamily).IsPPT
      (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ∧
    (reactiveSFEHybrid 2 rsfeExpRoundsCfg rsfeGrowFamily).IsPPT (reactiveSFEPartyPort 2)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWPartyPort 2) ∧
    (reactiveSFEProtocol 2 rsfeExpRoundsCfg rsfeGrowFamily).IsPPT
      (reactiveSFEPartyPort 2) (gmwAuthComposeNetPort 2) ∧
    (compose (reactiveSFEHybrid 2 rsfeGrowCfg rsfeGrowFamily)
      (authGMW2WordProtocolOfBitOT cap)).IsPPT (reactiveSFEPartyPort 2)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (WordPort.sum (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort)) ∧
    OracleComp.IsQueryBounded
      ((reactiveSFEHybridHandle 2 rsfeGrowCfg rsfeGrowFamily κ q).run st)
      (reactiveSFEHybridBudget 2 rsfeGrowCfg rsfeGrowFamily κ) ∧
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun pq => ((authGMWPartyPort 2).query pq).length + 1)
      ((reactiveSFEHybridHandle 2 rsfeGrowCfg rsfeGrowFamily κ q).run st)
      ((2 * reactiveSFECodeStride 2 1 1 (rsfeGrowFamily κ).code + 2) *
        (5 * (encNat (cap κ)).length + 4 * 2 + 10)) := by
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hLinU : ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary := by realize_ppt
  have hLin : ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hLinU
  have hcap : ComputableInPolyTime (reactiveSFECap 2 rsfeGrowCfg rsfeGrowFamily)
      encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hLinU
      (computableInPolyTime_reactiveSFECodeStride 2 h1 h1 rsfeGrowFamily_code_poly)
  exact ⟨rsfe_not_polyBounded_two_pow,
    fReactiveSFE_polyBounded 2 rsfeLatchCfg rsfeLatchF,
    fReactiveSFE_isPPT 2 hLin h1 (.const 1) h1 rsfeLatchF_poly,
    fReactiveSFECircuitFamily_isPPT 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily .binary_two_pow
      h1 (.const 1) rsfeGrowFamily_code_poly,
    reactiveSFEHybrid_isPPT 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily .binary_two_pow h1 h1
      rsfeGrowFamily_code_poly,
    reactiveSFEProtocol_isPPT 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily .binary_two_pow h1 h1
      rsfeGrowFamily_code_poly,
    reactiveSFEHybrid_isPPT_compose 2 rsfeGrowFamily hLin h1 h1 rsfeGrowFamily_code_poly
      (authGMW2WordProtocolOfBitOT_isPPT hcap),
    isQueryBounded_reactiveSFEHybridHandle 2 rsfeGrowCfg rsfeGrowFamily κ q st,
    reactiveSFEHybrid_isCostBounded 2 rsfeGrowCfg rsfeGrowFamily κ q st⟩

/-- Execution-level bridges and degenerate `n = 0` / `maxRounds = 0` / no-op guard boundaries. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR)
    (AR : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ 2) (GMWAuthComposeNetR 2) AdvQ AdvR)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (A0 : ExecAdversary 0 ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ 0) (GMWAuthComposeNetR 0) AdvQ AdvR)
    (Z0 : Environment 0 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let zeroCfg : ReactiveSFEParams := { rsfeLatchCfg with maxRounds := fun _ => 0 }
    let C0 : ReactiveSFECircuitFamily 0 zeroCfg := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    (exec (fReactiveSFECircuitFamily 2 rsfeLatchCfg rsfeLatchFamily).toProtocol A Cset Z κ z).eval =
      (exec (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol A Cset Z κ z).eval ∧
    (exec (reactiveSFEProtocol 2 rsfeLatchCfg rsfeLatchFamily) AR Cset Z κ z).eval =
      (exec (compose (reactiveSFEHybrid 2 rsfeLatchCfg rsfeLatchFamily)
        (fAuthGMW 2 (reactiveSFECap 2 rsfeLatchCfg rsfeLatchFamily)).toProtocol)
        AR Cset Z κ z).eval ∧
    (exec (reactiveSFEProtocol 0 zeroCfg C0) A0 ∅ Z0 κ z).eval =
      (exec (compose (reactiveSFEHybrid 0 zeroCfg C0)
        (fAuthGMW 0 (reactiveSFECap 0 zeroCfg C0)).toProtocol) A0 ∅ Z0 κ z).eval ∧
    reactiveSFEHybridBudget 2 zeroCfg rsfeLatchFamily κ = 0 ∧
    (reactiveSFEHybridHandle 2 rsfeLatchCfg rsfeLatchFamily 0
      (.inl (0, .input 0 [true, false]))).run [] = pure (none, []) ∧
    (reactiveSFEHybridHandle 2 rsfeLatchCfg rsfeLatchFamily 0
      (.inl (0, .input 0 [true]))).run [(0, 0)] = pure (none, [(0, 0)]) ∧
    (reactiveSFEHybridHandle 2 rsfeLatchCfg rsfeLatchFamily 0
      (.inl (0, .query 2))).run [] = pure (none, []) :=
  ⟨eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE κ (rsfeLatchCircuit_eval κ) A Cset Z z,
    eval_exec_reactiveSFEProtocol_eq_fAuthGMW 2 rsfeLatchCfg rsfeLatchFamily AR Cset Z κ z,
    eval_exec_reactiveSFEProtocol_eq_fAuthGMW 0 _ _ A0 ∅ Z0 κ z,
    rfl, rfl, rfl, rfl⟩

/-- Interactive strict-PPT probe environment submitting `[true]` for party `0` in round `0`, polling
party `0`'s round-`0` output, and mixing `o.isSome` with `z.headD false`. -/
private def rsfeProbeEnv {AdvQ AdvR : Type} :
    Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl (0, .input 0 [true]))
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl (0, .query 0))
  pure (o.isSome || z.headD false)

private theorem rsfeProbeEnv_isPPT {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    (rsfeProbeEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT (reactiveSFEPartyPort 2) ctl := by
  let pp := reactiveSFEPartyPort 2
  let iE := WordInterface.exec pp ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const (pp.query (0, .input 0 [true]))) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const (pp.query (0, .query 0))) hlim
  have _ := pp.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (pp.replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.bind_with
    (second := fun e u => pure ((pp.replyDecoder.decode u).isSome || e.aux.headD false))
    hfin.isOraclePPTOn)).congr fun _ _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [rsfeProbeEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.elim_inl]
    rfl

/-- Reply bounds, positive `ExecCap` and closed untruncated `IsPPT encBool` execution for
`dummyAdversary` against concrete `rsfeProbeEnv` (at `maxRounds κ = 2 ^ κ`, `wOut κ = κ + 1`), and
`#10521` echo-doubling separation rejecting `(doublingAdv, feedbackEnv)` from `Profile.execCut`
while `Profile.all` accepts it on both `fReactiveSFE` and `reactiveSFEProtocol`. -/
private example (Cset : Finset (Fin 2)) :
    let idP := (fReactiveSFECircuitFamily 2 rsfeExpRoundsCfg rsfeGrowFamily).toProtocol
    let reP := reactiveSFEProtocol 2 rsfeExpRoundsCfg rsfeGrowFamily
    let pp := reactiveSFEPartyPort 2
    let ip := reactiveSFEIdealNetPort 2
    let rp := reactiveSFERealNetPort 2
    Machine.IsReplyBounded (reactiveSFEHybrid 2 rsfeExpRoundsCfg rsfeGrowFamily)
      (WordInterface.net (authGMWPartyPort 2))
      (WordInterface.protocol pp (WordPort.ofDecoder Decoder.unit Decoder.unit)) ∧
    Machine.IsReplyBounded reP WordInterface.empty
      (WordInterface.protocol pp (gmwAuthComposeNetPort 2)) ∧
    (Profile.execCut pp (reactiveSFEBackPort 2) ip idP).Tests pp ip
      (dummyAdversary 2 _ _) Cset rsfeProbeEnv ∧
    (Profile.execCut pp (gmwAuthComposeNetPort 2) rp reP).Tests pp rp
      (dummyAdversary 2 _ _) Cset rsfeProbeEnv ∧
    IsPPT encBool (fun κ z => exec idP (dummyAdversary 2 _ _) Cset rsfeProbeEnv κ z) ∧
    IsPPT encBool (fun κ z => exec reP (dummyAdversary 2 _ _) Cset rsfeProbeEnv κ z) ∧
    (Profile.all ip).Eligible msgPort doublingAdv ∧
    (Profile.all ip).Tests pp msgPort doublingAdv Cset feedbackEnv ∧
    ¬ (Profile.execCut pp (reactiveSFEBackPort 2) msgPort idP).Tests
      pp msgPort doublingAdv Cset feedbackEnv ∧
    ¬ (Profile.execCut pp (gmwAuthComposeNetPort 2) msgPort reP).Tests
      pp msgPort doublingAdv Cset feedbackEnv := by
  intro idP reP pp ip rp
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hwOut : PolynomiallyBounded rsfeExpRoundsCfg.wOut :=
    (computable_reactiveSFE_wOut_of_code 2 (cfg := rsfeExpRoundsCfg)
      (C := rsfeGrowFamily) h1 rsfeGrowFamily_code_poly).polynomiallyBounded
  have hdCap {Q R : Type} (np : WordPort Q R) :
      AdversaryCap pp np np (dummyAdversary 2 Q R) Cset rsfeProbeEnv :=
    ReplyCap.of_global rsfeProbeEnv Cset (by
      simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id, execSpec, protocolSpec]
        using Machine.isReplyBounded_id (n := 2) (WordInterface.exec pp np))
  have hpI := fReactiveSFE_replyCap 2 rsfeExpRoundsCfg
    (fun p => Cslib.Complexity.evalCircuitOutputs (rsfeGrowFamily p.1).code p.2) hwOut Cset
    (absorbAdversary Cset (dummyAdversary 2 _ _) rsfeProbeEnv)
  have hpR := reactiveSFEProtocol_replyCap 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily hwOut Cset
    (absorbAdversary Cset (dummyAdversary 2 _ _) rsfeProbeEnv)
  have hIdPPT := (fReactiveSFECircuitFamily_isPPT 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily
    .binary_two_pow h1 (.const 1) rsfeGrowFamily_code_poly).toProtocol
  have hRePPT := reactiveSFEProtocol_isPPT 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily
    .binary_two_pow h1 h1 rsfeGrowFamily_code_poly
  have hnoI : ¬ AdversaryCap pp ip msgPort doublingAdv Cset feedbackEnv :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, rfl⟩
  have hnoR : ¬ AdversaryCap pp rp msgPort doublingAdv Cset feedbackEnv :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, rfl⟩
  exact ⟨reactiveSFEHybrid_isReplyBounded 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily hwOut,
    reactiveSFEProtocol_isReplyBounded 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily hwOut,
    ⟨rsfeProbeEnv_isPPT ip, hdCap ip, hpI⟩, ⟨rsfeProbeEnv_isPPT rp, hdCap rp, hpR⟩,
    isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort) hIdPPT
      (Adversary.isPPT_dummyAdversary 2 ip) (rsfeProbeEnv_isPPT ip) Cset (hdCap ip) hpI,
    isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort) hRePPT
      (Adversary.isPPT_dummyAdversary 2 rp) (rsfeProbeEnv_isPPT rp) Cset (hdCap rp) hpR,
    ⟨doublingAdv_isPPT, trivial⟩, ⟨feedbackEnv_isPPT, trivial⟩,
    fun h => hnoI h.2.1, fun h => hnoR h.2.1⟩

/-- Global-vs-reachable reply-bound separation for `fReactiveSFE` at growing `wOut κ = κ + 1`
(contrasting with `fReactiveSFE_replyCap`). -/
private example :
    ¬ Machine.IsReplyBounded (fReactiveSFE 2 rsfeGrowCfg (fun _ => [])).toProtocol
      WordInterface.empty
      (WordInterface.protocol (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let κ := bound p
  let s : ReactiveSFEState 2 :=
    { secParam := κ, inputs := [((0, 0), [false]), ((0, 1), [false])], delivered := [(0, 0)] }
  let out := reactiveSFEEvalAt 1 (κ + 1) (fun _ => []) s.roundInputs 0 0
  have hstep : s.onInput rsfeGrowCfg (fun _ => []) 0 (.query 0) = (some (.output out), s) := by
    simp [ReactiveSFEState.onInput, ReactiveSFEState.prefixSubmitted, rsfeGrowCfg, s, out]
  have hmem : (some (.output out), s) ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (ProbOracleComp.sample (pure (s.onInput rsfeGrowCfg (fun _ => []) 0 (.query 0))))) := by
    rw [hstep, ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure]
    simp [OracleComp.support]
  have hl := hle p (.inl (0, .query 0)) s (some (.output out), s) hmem
  change ((sfeFamilyPartyPort 2).reply (some (.output out))).length ≤ bound p at hl
  simp only [length_sfeFamilyPartyPort_reply, out, length_reactiveSFEEvalAt] at hl
  omega

/-- Necessity of `PolynomiallyBounded cfg.wOut` for `reactiveSFEHybrid_isReplyBounded`: at
`wOut κ = 2 ^ κ`, `reactiveSFEHybrid` is not globally `Machine.IsReplyBounded`. -/
private example :
    let expOutCfg : ReactiveSFEParams :=
      { maxRounds := fun _ => 1, wState := fun _ => 0, wIn := fun _ => 0, wOut := fun κ => 2 ^ κ }
    let expOutC : ReactiveSFECircuitFamily 1 expOutCfg := fun _ =>
      { size := 1, program := .gate .empty ⟨.const false, Fin.elim0⟩, outputs := fun _ => .gate 0 }
    ¬ Machine.IsReplyBounded (reactiveSFEHybrid 1 expOutCfg expOutC)
      (WordInterface.net (authGMWPartyPort 1))
      (WordInterface.protocol (reactiveSFEPartyPort 1)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) := by
  intro expOutCfg expOutC
  rintro ⟨bound, hpoly, hle⟩
  let port := authGMWPartyPort 1
  let r0 : Option AuthGMWOutput := some (.opened false)
  let lim := (port.reply r0).length
  have hmk : ComputableInPolyTime (fun κ : ℕ => (⟨κ, lim, ∅⟩ : PPTParam 1))
      encUnary (encPPTParam 1) := encPPTParam_mk_polyTime 1 .id' (.const lim) (.const ∅)
  obtain ⟨c, d, hcd⟩ := (PolyBounded.comp hpoly hmk.polyBounded_length).exists_le
  have hmap : ∀ ws : List ℕ, List.replicate ws.length r0 ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net port) lim
        (ws.mapM fun w => ProbOracleComp.query
          (spec := partySpec 1 (AuthGMWInput 1) AuthGMWOutput) (0, .queryOpen w))) := by
    intro ws
    induction ws with
    | nil => simp [ProbOracleComp.lowerWith_pure, OracleComp.support]
    | cons w ws ih =>
      simp only [List.mapM_cons, ProbOracleComp.lowerWith_bind, List.length_cons,
        List.replicate_succ, OracleComp.support, OracleComp.mem_supportWith_bind_iff]
      refine ⟨r0, ?_, List.replicate ws.length r0, ih, by simp [ProbOracleComp.lowerWith_pure]⟩
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query, Set.mem_univ,
        true_and]
      exact ⟨port.reply r0, ⟨port.reply r0, List.take_length⟩,
        by simp [WordInterface.net, port.replyDecoder.decode_enc]⟩
  refine rsfe_not_polyBounded_two_pow (polynomiallyBounded_iff_le.mpr ⟨c, d, fun κ => ?_⟩)
  let ws := reactiveSFERoundOpenWires 1 0 0 (expOutC κ).code 0 0
  let out := List.replicate (2 ^ κ) false
  have hws : ws.length = 2 ^ κ + 1 := by
    simp [ws, length_reactiveSFERoundOpenWires, expOutC, expOutCfg, Circuit.code]
  have hmem : (some (.output out), ([] : List (ℕ × Fin 1))) ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net port) lim
        ((reactiveSFEHybridHandle 1 expOutCfg expOutC κ (.inl (0, .query 0))).run [])) := by
    simp only [reactiveSFEHybridHandle, expOutCfg, StateT.run, Nat.zero_lt_one, decide_true,
      ↓reduceIte, ProbOracleComp.lowerWith_bind, OracleComp.support,
      OracleComp.mem_supportWith_bind_iff]
    refine ⟨List.replicate ws.length r0, hmap ws, ?_⟩
    rw [ProbOracleComp.lowerWith_pure, hws]
    simp [gmwDecodeOpenReplies, r0, out, List.replicate_succ]
  have hl := hle ⟨κ, lim, ∅⟩ (.inl (0, .query 0)) [] (some (.output out), []) hmem
  change ((sfeFamilyPartyPort 1).reply (some (.output out))).length ≤ bound ⟨κ, lim, ∅⟩ at hl
  rw [length_sfeFamilyPartyPort_reply] at hl
  have hb : bound ⟨κ, lim, ∅⟩ ≤ c * (κ + 1) ^ d := by simpa [encUnary_apply] using hcd κ
  simp only [out, List.length_replicate] at hl
  omega

/-! #### Simulation, realization, and bit-OT boundary witnesses (`#1212`, `#10521`) -/

private theorem rsfeLinRounds_poly :
    ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary := by realize_ppt

private def rsfeDenseIn (i : Fin 2) (L : List (AuthGMWInput 2)) (s : DenseAuthState 2) :
    DenseAuthState 2 :=
  L.foldl (fun t x => (t.stepInput 28 i x).2) s

private def rsfeDenseBack (L : List (AuthGMWBackQ 2)) (s : DenseAuthState 2) :
    DenseAuthState 2 :=
  L.foldl (fun t q => (t.stepBackdoor 28 q).2) s

private theorem rsfeDenseIn_spec (i : Fin 2) (L : List (AuthGMWInput 2)) {s : DenseAuthState 2}
    (hv : s.Valid 28) :
    (rsfeDenseIn i L s).Valid 28 ∧
      ((rsfeDenseIn i L s).toBoundedAuthState 28).toAuthState =
        L.foldl (fun a x => (a.onInput i x).2) (s.toBoundedAuthState 28).toAuthState := by
  induction L generalizing s with
  | nil => exact ⟨hv, rfl⟩
  | cons x _ ih =>
    have h2 : ((s.stepInput 28 i x).2.toBoundedAuthState 28).toAuthState =
        ((s.toBoundedAuthState 28).toAuthState.onInput i x).2 :=
      congrArg Prod.snd (DenseAuthState.stepInput_toAuthState hv i x)
    obtain ⟨hv', heq⟩ := ih (hv.stepInput i x)
    exact ⟨hv', by simpa only [rsfeDenseIn, List.foldl_cons, h2] using heq⟩

private theorem rsfeInvInit (Cset : Finset (Fin 2)) :
    let s0 : DenseAuthState 2 := DenseAuthState.empty 28 (decide Cset.Nonempty)
    s0.Valid 28 ∧ ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 Cset []
      (s0.toBoundedAuthState 28).toAuthState s0
      { secParam := 0, canAbort := decide Cset.Nonempty } := by
  have heq : ((DenseAuthState.empty (n := 2) 28 (decide Cset.Nonempty)).toBoundedAuthState
      28).toAuthState = { cap := 28, canAbort := decide Cset.Nonempty } := by
    simp [DenseAuthState.toBoundedAuthState_empty, BoundedAuthState.toAuthState]
  refine ⟨DenseAuthState.valid_empty 28 _, ?_⟩
  rw [heq]
  exact ReactiveSFEInv.init rsfeLatchCfg rsfeLatchFamily 0 Cset

private theorem rsfeInvHonest {Cset : Finset (Fin 2)} {st s sS sfe} {i : Fin 2} {r : ℕ}
    {val : List Bool} (hv : s.Valid 28)
    (hI : ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 Cset st
      (s.toBoundedAuthState 28).toAuthState sS sfe)
    (hi : i ∉ Cset) (hr : r < 2) (hlen : val.length = 1) (hnew : st.contains (r, i) = false) :
    let s' := rsfeDenseIn i
      (reactiveSFERoundPartyCmds 2 1 1 rsfeLatchCircuit.code r i val) s
    s'.Valid 28 ∧ ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 Cset ((r, i) :: st)
      (s'.toBoundedAuthState 28).toAuthState sS
      { sfe with inputs := ((r, i), val) :: sfe.inputs } := by
  obtain ⟨hv', heq⟩ := rsfeDenseIn_spec i
    (reactiveSFERoundPartyCmds 2 1 1 rsfeLatchCircuit.code r i val) hv
  refine ⟨hv', ?_⟩
  rw [heq]
  exact hI.onHonestInput hi hr hlen hnew

private theorem rsfeInvBack {Cset : Finset (Fin 2)} (hne : Cset ≠ Finset.univ)
    {st s sS sfe} (hv : s.Valid 28)
    (hI : ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 Cset st
      (s.toBoundedAuthState 28).toAuthState sS sfe)
    (L : List (AuthGMWBackQ 2)) :
    (rsfeDenseBack L s).Valid 28 ∧ ∃ sS' sfe',
      ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 Cset st
        ((rsfeDenseBack L s).toBoundedAuthState 28).toAuthState sS' sfe' := by
  induction L generalizing s sS sfe with
  | nil => exact ⟨hv, sS, sfe, hI⟩
  | cons q _ ih =>
    have h2 : ((s.stepBackdoor 28 q).2.toBoundedAuthState 28).toAuthState =
        ((s.toBoundedAuthState 28).toAuthState.onBackdoor q).2 :=
      congrArg Prod.snd (DenseAuthState.stepBackdoor_toAuthState hv q)
    obtain ⟨_, _, _, _, hI₁⟩ := hI.step_backdoor (F := rsfeLatchF) hne q
    exact ih (hv.stepBackdoor q) (h2.symm ▸ hI₁)

private def rsfeLatchTwoRound (b₀ b₁ : Bool) : DenseAuthState 2 :=
  let code := rsfeLatchCircuit.code
  let s1 := rsfeDenseIn 0 (reactiveSFERoundPartyCmds 2 1 1 code 0 0 [b₀])
    (DenseAuthState.empty 28 false)
  let s2 := rsfeDenseIn 1 (reactiveSFERoundPartyCmds 2 1 1 code 0 1 [b₁]) s1
  let s3 := rsfeDenseIn 0 (reactiveSFERoundPartyCmds 2 1 1 code 1 0 [false]) s2
  let s4 := rsfeDenseIn 1 (reactiveSFERoundPartyCmds 2 1 1 code 1 1 [false]) s3
  let ws := (reactiveSFERoundWireSpec 2 1 1 code 0 ++
    reactiveSFERoundWireSpec 2 1 1 code 1).map fun p => AuthGMWBackQ.deliverWire p.1 p.2
  rsfeDenseBack (ws ++ [.deliverOpen 7 0, .deliverOpen 12 0, .deliverOpen 21 0, .deliverOpen 26 0])
    s4

private def rsfeDenseOpen0 (s : DenseAuthState 2) (r : ℕ) : List (Option AuthGMWOutput) :=
  (reactiveSFERoundOpenWires 2 1 1 rsfeLatchCircuit.code r 0).map fun w =>
    (s.stepInput 28 0 (.queryOpen w)).1

private theorem rsfeLatchTwoRound_inv (b₀ b₁ : Bool) :
    ∃ st sS sfe,
      ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 ∅ st
        ((rsfeLatchTwoRound b₀ b₁).toBoundedAuthState 28).toAuthState sS sfe ∧
      ∀ r < 2, ∀ b, rsfeDenseOpen0 (rsfeLatchTwoRound b₀ b₁) r =
          [some (.opened false), some (.opened b)] →
        (sfe.onInput rsfeLatchCfg rsfeLatchF 0 (.query r)).1 = some (.output [b]) := by
  obtain ⟨v0, h0⟩ := rsfeInvInit ∅
  obtain ⟨v1, h1⟩ := rsfeInvHonest v0 h0 (i := 0) (r := 0) (val := [b₀])
    (by simp) (by omega) rfl rfl
  obtain ⟨v2, h2⟩ := rsfeInvHonest v1 h1 (i := 1) (r := 0) (val := [b₁])
    (by simp) (by omega) rfl (by decide)
  obtain ⟨v3, h3⟩ := rsfeInvHonest v2 h2 (i := 0) (r := 1) (val := [false])
    (by simp) (by omega) rfl (by decide)
  obtain ⟨v4, h4⟩ := rsfeInvHonest v3 h3 (i := 1) (r := 1) (val := [false])
    (by simp) (by omega) rfl (by decide)
  obtain ⟨v5, sS, sfe, h5⟩ := rsfeInvBack (by decide) v4 h4 _
  refine ⟨_, sS, sfe, h5, fun r hr b hb => ?_⟩
  rw [← h5.honestQuery_eq (rsfeLatchCircuit_eval 0) (by simp) hr]
  have hm : (reactiveSFERoundOpenWires 2 1 1 rsfeLatchCircuit.code r 0).map (fun w =>
      (((rsfeLatchTwoRound b₀ b₁).toBoundedAuthState 28).toAuthState.onInput 0
        (.queryOpen w)).1) = rsfeDenseOpen0 (rsfeLatchTwoRound b₀ b₁) r :=
    List.map_congr_left fun w _ =>
      (congrArg Prod.fst (DenseAuthState.stepInput_toAuthState v5 0 (.queryOpen w))).symm
  exact (congrArg gmwDecodeOpenReplies (hm.trans hb)).trans
    (by cases b <;> simp [gmwDecodeOpenReplies])

/-- Simulator boundary witnesses: lazy sync preserves a corrupted party's committed bit while
inserting dummy `false` on an honest input wire, malformed `DenseAuthState.empty 0 false` is
normalized to `Valid 28` without emitting outer `.output`, `Cset = ∅` abort is a pure no-op, and
`reactiveSFESim` stays globally reply-bounded even at `wOut κ = 2 ^ κ` (contrasting with
`reactiveSFEHybrid` immediately above). -/
private example :
    let code := rsfeLatchCircuit.code
    let s0 : DenseAuthState 2 := DenseAuthState.empty 28 true
    let sC := (s0.stepInput 28 0 (.commitInput 1 0 true)).2
    let sSync := reactiveSFESyncWire 28 1 1 code {0} (fun _ => true) 0 2
      (reactiveSFESyncWire 28 1 1 code {0} (fun _ => true) 0 1 sC)
    let expOutCfg : ReactiveSFEParams := { rsfeLatchCfg with wOut := fun κ => 2 ^ κ }
    let expOutC : ReactiveSFECircuitFamily 2 expOutCfg := fun _ =>
      { size := 0, program := .empty, outputs := fun _ => .input ⟨0, Nat.zero_lt_succ 2⟩ }
    reactiveSFEExtractInput 1 1 code sSync 0 0 = [true] ∧
    reactiveSFEExtractInput 1 1 code sSync 0 1 = [false] ∧
    reactiveSFESimBack 28 1 1 code ∅ .abort s0 = pure (.inr (.inr (.inr .ack)), s0) ∧
    (∀ y ∈ OracleComp.support ((reactiveSFESimHandle 2 rsfeLatchCfg rsfeLatchFamily 0 {0}
        (.inr (.inl ()))).run (DenseAuthState.empty 0 false)),
      y.2.Valid 28 ∧ ∀ v, y.1 ≠ .inl (some (.output v))) ∧
    ¬ PolynomiallyBounded expOutCfg.wOut ∧
    Machine.IsReplyBounded (reactiveSFESim 2 expOutCfg expOutC)
      (WordInterface.net (reactiveSFEIdealNetPort 2))
      (WordInterface.net (reactiveSFERealNetPort 2)) :=
  ⟨by decide, by decide, by simp [reactiveSFESimBack, reactiveSFEBackQWire?],
    fun _ hy => allOut_reactiveSFESimHandle 2 rsfeLatchCfg rsfeLatchFamily 0 {0} _ _ hy,
    rsfe_not_polyBounded_two_pow, reactiveSFESim_isReplyBounded 2 _ _⟩

/-- Two-round AND-latch carryover through `ReactiveSFEInv` and wrong-transition sharpness: round 0
outputs `[false]` on both `(true, true)` and `(true, false)`, round 1 diverges to `[true]` vs.
`[false]`, and replacing `rsfeLatchF` with constant-zero `wrongF` breaks round-1 agreement (showing
the circuit-correctness premise is necessary). -/
private example :
    let wrongF : ℕ × List Bool → List Bool := fun _ => [false, false, false]
    (∃ st sS sfe, ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 ∅ st
        ((rsfeLatchTwoRound true true).toBoundedAuthState 28).toAuthState sS sfe ∧
      (sfe.onInput rsfeLatchCfg rsfeLatchF 0 (.query 0)).1 = some (.output [false]) ∧
      (sfe.onInput rsfeLatchCfg rsfeLatchF 0 (.query 1)).1 = some (.output [true]) ∧
      (sfe.onInput rsfeLatchCfg wrongF 0 (.query 1)).1 = some (.output [false])) ∧
    (∃ st sS sfe, ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 ∅ st
        ((rsfeLatchTwoRound true false).toBoundedAuthState 28).toAuthState sS sfe ∧
      (sfe.onInput rsfeLatchCfg rsfeLatchF 0 (.query 0)).1 = some (.output [false]) ∧
      (sfe.onInput rsfeLatchCfg rsfeLatchF 0 (.query 1)).1 = some (.output [false])) := by
  obtain ⟨stT, sT, fT, hT, hqT⟩ := rsfeLatchTwoRound_inv true true
  obtain ⟨stF, sF, fF, hF, hqF⟩ := rsfeLatchTwoRound_inv true false
  have h1T := hqT 1 (by omega) true (by decide +kernel)
  refine ⟨⟨stT, sT, fT, hT, hqT 0 (by omega) false (by decide +kernel), h1T, ?_⟩,
    ⟨stF, sF, fF, hF, hqF 0 (by omega) false (by decide +kernel),
      hqF 1 (by omega) false (by decide +kernel)⟩⟩
  dsimp only [ReactiveSFEState.onInput] at h1T ⊢
  split_ifs at h1T ⊢ <;> simp_all [rsfeLatchCfg, reactiveSFEEvalAt, hT.sfe_valid.secParam_eq]

private theorem rsfeInvCorrupt0 {st s sS sfe} (hv : s.Valid 28)
    (hI : ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 {0} st
      (s.toBoundedAuthState 28).toAuthState sS sfe)
    (L : List (AuthGMWInput 2))
    (hL : L.all (fun | .queryOpen _ => false | _ => true) = true) :
    (rsfeDenseIn 0 L s).Valid 28 ∧ ∃ sS',
      ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 {0} st
        ((rsfeDenseIn 0 L s).toBoundedAuthState 28).toAuthState sS' sfe := by
  induction L generalizing s sS with
  | nil => exact ⟨hv, sS, hI⟩
  | cons x _ ih =>
    obtain ⟨hx, htl⟩ := (Bool.and_eq_true _ _).mp (by simpa only [List.all_cons] using hL)
    have h2 : ((s.stepInput 28 0 x).2.toBoundedAuthState 28).toAuthState =
        ((s.toBoundedAuthState 28).toAuthState.onInput 0 x).2 :=
      congrArg Prod.snd (DenseAuthState.stepInput_toAuthState hv 0 x)
    have hI₁ := (hI.onCorruptInput (c := 0) (by simp) x fun _ he => by
      subst he
      cases hx).2
    exact ih (hv.stepInput 0 x) (h2.symm ▸ hI₁) htl

/-- Corrupted-party `Cset = {0}` boundary witness: delivering round 0's wires flushes party `0`'s
committed `[true]` into `fReactiveSFE`; opening only zero-barrier wire `7` delivers round `0` to
corrupted party `0` immediately while leaving honest party `1` undelivered (wire `13` still closed);
and `.abort` flips `sfe.aborted` to `true` (unlike `Cset = ∅`). -/
private example :
    ∃ st aR sS sfe aR' sS' sfe',
      ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 {0} st aR sS sfe ∧
      sfe.inputs.lookup (0, 0) = some [true] ∧
      sfe.delivered.contains (0, 0) = true ∧
      sfe.delivered.contains (0, 1) = false ∧
      ReactiveSFEInv rsfeLatchCfg rsfeLatchFamily 0 {0} st aR' sS' sfe' ∧
      sfe'.aborted = true := by
  have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  obtain ⟨v0, h0⟩ := rsfeInvInit {0}
  obtain ⟨v1, h1⟩ := rsfeInvHonest v0 h0 (i := 1) (r := 0) (val := [false])
    (by decide) (by omega) rfl rfl
  obtain ⟨v2, _, h2⟩ := rsfeInvCorrupt0 v1 h1
    (reactiveSFERoundPartyCmds 2 1 1 rsfeLatchCircuit.code 0 0 [true]) (by decide)
  let qs := (reactiveSFERoundWireSpec 2 1 1 rsfeLatchCircuit.code 0).map
    (fun p => AuthGMWBackQ.deliverWire p.1 p.2) ++ [.deliverOpen 7 0, .deliverOpen 7 1]
  obtain ⟨v3, sS3, f3, h3⟩ := rsfeInvBack hne v2 h2 qs
  obtain ⟨v4, sS4, f4, h4⟩ := rsfeInvBack hne v3 h3 [.abort]
  have ht3 := DenseAuthState.toAuthState_toBoundedAuthState_of_valid v3
  have ht4 := DenseAuthState.toAuthState_toBoundedAuthState_of_valid v4
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h3.zb_flushed 0 (by decide) (by
    rw [ht3]
    decide +kernel) 0)
  have hvl : v.length = 1 := h3.sfe_valid.inputs_length 0 0 v hv
  have hvb := h3.corrupt_in 0 (by decide) 0 (by simp) v hv 0 (by decide)
  rw [ht3] at hvb
  have hveq : v = [true] := by
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hvl
    exact congrArg (· :: []) (Option.some.inj (hvb.symm.trans (by decide +kernel)))
  refine ⟨_, _, sS3, f3, _, sS4, f4, h3, hveq ▸ hv,
    h3.del_corrupt 7 0 (by simp) (by
      rw [ht3]
      decide +kernel),
    Bool.eq_false_iff.mpr fun hd => ?_, h4, h4.aborted_eq.symm.trans (by
      rw [ht4]
      decide +kernel)⟩
  have hop := (h3.del_honest 0 (by decide) 1 (by decide)).mp hd 13 (by decide)
  rw [ht3] at hop
  exact absurd hop (by decide +kernel)

/-- `Realize` non-vacuity and binary-`maxRounds` boundary: `rsfeLatchF` compiles to a
`BoundedEmulation` over `fAuthGMWWord`, and at `rsfeExpRoundsCfg` (`maxRounds κ = 2 ^ κ`, outside
`PolynomiallyBounded`, growing `wOut κ = κ + 1`), both real and simulated ideal closed executions
against `rsfeProbeEnv` remain `IsPPT encBool`. -/
private example (Cset : Finset (Fin 2)) :
    let pp := reactiveSFEPartyPort 2
    let reE := reactiveSFEProtocol 2 rsfeExpRoundsCfg rsfeGrowFamily
    let idE := (fReactiveSFECircuitFamily 2 rsfeExpRoundsCfg rsfeGrowFamily).toProtocol
    ¬ PolynomiallyBounded rsfeExpRoundsCfg.maxRounds ∧
    (∃ C : ReactiveSFECircuitFamily 2 rsfeLatchCfg,
      BoundedEmulation pp msgPort (gmwAuthComposeNetPort 2) (reactiveSFEBackPort 2)
        (reactiveSFEProtocol 2 rsfeLatchCfg C)
        (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol) ∧
    IsPPT encBool (fun κ z => exec reE (dummyAdversary 2 _ _) Cset rsfeProbeEnv κ z) ∧
    IsPPT encBool (fun κ z => exec idE
      (compSim (reactiveSFESim 2 rsfeExpRoundsCfg rsfeGrowFamily) (dummyAdversary 2 _ _))
      Cset rsfeProbeEnv κ z) := by
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hwO := (computable_reactiveSFE_wOut_of_code 2 (cfg := rsfeExpRoundsCfg)
    (C := rsfeGrowFamily) h1 rsfeGrowFamily_code_poly).polynomiallyBounded
  have hdCap : AdversaryCap (reactiveSFEPartyPort 2) (reactiveSFERealNetPort 2)
      (reactiveSFERealNetPort 2) (dummyAdversary 2 _ _) Cset rsfeProbeEnv :=
    ReplyCap.of_global rsfeProbeEnv Cset (by
      simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id, execSpec, protocolSpec]
        using Machine.isReplyBounded_id (n := 2)
          (WordInterface.exec (reactiveSFEPartyPort 2) (reactiveSFERealNetPort 2)))
  have hZ := And.intro (rsfeProbeEnv_isPPT (reactiveSFERealNetPort 2))
    ((execCap_reactiveSFEProtocol_iff 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily hwO _ Cset
      rsfeProbeEnv).mpr hdCap)
  have hD := And.intro (Adversary.isPPT_dummyAdversary 2 (reactiveSFERealNetPort 2)) trivial
  obtain ⟨C, _, _, hC⟩ := exists_reactiveSFE_boundedEmulation 2 (cfg := rsfeLatchCfg)
    rsfeLinRounds_poly h1 h1 h1 rsfeLatchF_poly
  exact ⟨rsfe_not_polyBounded_two_pow, ⟨C, (hC msgPort).1⟩,
    isPPT_real_exec_reactiveSFE 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily .binary_two_pow h1 h1
      rsfeGrowFamily_code_poly _ hD Cset hZ,
    isPPT_ideal_exec_reactiveSFE 2 (cfg := rsfeExpRoundsCfg) rsfeGrowFamily
      (F := fun p => Complexity.evalCircuitOutputs (rsfeGrowFamily p.1).code p.2)
      .binary_two_pow h1 h1 rsfeGrowFamily_code_poly
      (reactiveSFECircuitFamily_eval_eq (cfg := rsfeExpRoundsCfg) rsfeGrowFamily) _ hD Cset hZ⟩

/-- Non-downward-closed `Cset = {1}` call-budget sharpness for `reactiveSFEOfBitOTCallSource`:
downward-closed `{0}` admits `rsfeProbeEnv` even at `q = 0`, whereas `{1}` admits it at `q = 2` and
rejects it at `q = 1`. -/
private example :
    let np := reactiveSFEOfBitOTRealNetPort 2
    (reactiveSFEOfBitOTCallSource 2 np).tester 0 0 (dummyAdversary 2 _ _) {0} rsfeProbeEnv
      (fun _ => pure []) ∧
    (reactiveSFEOfBitOTCallSource 2 np).tester 0 2 (dummyAdversary 2 _ _) {1} rsfeProbeEnv
      (fun _ => pure []) ∧
    ¬ (reactiveSFEOfBitOTCallSource 2 np).tester 0 1 (dummyAdversary 2 _ _) {1} rsfeProbeEnv
      (fun _ => pure []) := by
  refine ⟨.inl (by decide), .inr fun z _ => ?_, ?_⟩
  · rw [absorbAdversary_dummy]
    exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  · rintro (hdc | hle)
    · exact absurd (hdc 0 1 (by decide) (by simp)) (by decide)
    · have hq := hle [] (by simp)
      rw [absorbAdversary_dummy] at hq
      have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp hq).2 none
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h1).1 (by omega)

/-- `OfBitOT` non-vacuity on growing-output `rsfeGrowFamily` at non-downward-closed `Cset = {1}`
(closed real and ideal `IsPPT` laws against `rsfeProbeEnv`) and end-to-end compilation of
`rsfeLatchF` to bit-OT `EmulatesOn` into `Profile.execCut`. -/
private example :
    let pp := reactiveSFEPartyPort 2
    let re := reactiveSFEProtocolOfBitOT 2 rsfeGrowCfg rsfeGrowFamily
    let idF := (fReactiveSFECircuitFamily 2 rsfeGrowCfg rsfeGrowFamily).toProtocol
    IsPPT encBool (fun κ z => exec re (dummyAdversary 2 _ _) {1} rsfeProbeEnv κ z) ∧
    IsPPT encBool (fun κ z => exec idF (compSim (reactiveSFESimOfBitOT 2 rsfeGrowCfg
      rsfeGrowFamily) (dummyAdversary 2 _ _)) {1} rsfeProbeEnv κ z) ∧
    (∃ C : ReactiveSFECircuitFamily 2 rsfeLatchCfg,
      EmulatesOn pp msgPort (reactiveSFEOfBitOTExecCutSource 2 msgPort)
        (Profile.execCut pp (reactiveSFEBackPort 2) msgPort
          (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol)
        (reactiveSFEProtocolOfBitOT 2 rsfeLatchCfg C)
        (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol) := by
  let np := reactiveSFEOfBitOTRealNetPort 2
  let cost := (WordInterface.exec (reactiveSFEPartyPort 2) np).requestCost
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hD := reactiveSFEOfBitOTExecCutSource_eligible_dummy 2
  have hZ := rsfeProbeEnv_isPPT np
  have hcost : HasPolyRequestCost (reactiveSFEPartyPort 2) np rsfeProbeEnv :=
    ⟨fun _ => (0 + cost (.inr (.inl (0, .query 0)))) + cost (.inr (.inl (0, .input 0 [true]))),
      .const _, fun _ _ => .liftBind _ _ _ fun _ => .liftBind _ _ 0 fun _ => .pure _ 0⟩
  obtain ⟨C, _, _, _, _, hC⟩ := exists_reactiveSFEOfBitOT_emulatesOn_of_syncBarrier 2
    (cfg := rsfeLatchCfg) rsfeLinRounds_poly h1 h1 h1 rsfeLatchF_poly
  exact ⟨isPPT_real_exec_reactiveSFEOfBitOT_of_cost 2 rsfeGrowFamily rsfeLinRounds_poly h1 h1
      rsfeGrowFamily_code_poly hD.1 hD.2.requestCostBounded {1} hZ hcost,
    isPPT_ideal_exec_reactiveSFEOfBitOT_of_cost 2 rsfeGrowFamily rsfeLinRounds_poly h1 h1
      rsfeGrowFamily_code_poly (reactiveSFECircuitFamily_eval_eq _) hD.1 hD.2.requestCostBounded
      {1} hZ hcost, ⟨C, (hC msgPort).1⟩⟩

/-- Edge-case boundaries: `n = 0` with `maxRounds = 0` (statistical realization, compilation,
bit-OT advantage bound, and negligibility), `n = 1` and `n = 2` with
`wState = 0`, and `n = 2` full-corruption `Finset.univ` leaving the ideal state untouched. -/
private example (κ : ℕ) (z : List Bool) :
    let zCfg : ReactiveSFEParams := { rsfeLatchCfg with maxRounds := fun _ => 0 }
    let C0 : ReactiveSFECircuitFamily 0 zCfg := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    let slCfg : ReactiveSFEParams := { rsfeLatchCfg with wState := fun _ => 0 }
    let C1 : ReactiveSFECircuitFamily 1 slCfg := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    let C2 : ReactiveSFECircuitFamily 2 slCfg := fun _ => rsfeStatelessCircuit
    let s2 : DenseAuthState 2 := DenseAuthState.empty 28 true
    let f2 : ReactiveSFEState 2 := { secParam := 0, canAbort := true }
    Crypto.Protocols.UC.Realizes (reactiveSFEProtocol 0 zCfg C0)
      (fReactiveSFECircuitFamily 0 zCfg C0) ∧
    Crypto.Protocols.UC.Realizes (reactiveSFEProtocol 1 slCfg C1)
      (fReactiveSFECircuitFamily 1 slCfg C1) ∧
    Crypto.Protocols.UC.Realizes (reactiveSFEProtocol 2 slCfg C2)
      (fReactiveSFECircuitFamily 2 slCfg C2) ∧
    (∃ C : ReactiveSFECircuitFamily 0 zCfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) ∧
    advantage (reactiveSFEProtocolOfBitOT 0 zCfg C0)
      (fReactiveSFECircuitFamily 0 zCfg C0).toProtocol (dummyAdversary 0 _ _)
      (reactiveSFESimOfBitOT 0 zCfg C0) ∅ (fun _ _ => pure true) κ z ≤
      reactiveSFEOfBitOTErr 0 zCfg C0 κ 0 ∧
    Crypto.Negligible (fun κ => reactiveSFEOfBitOTErr 0 zCfg C0 κ (κ + 1)) ∧
    (∃ rep sS', ((reactiveSFEIdealMachine 2 rsfeLatchCfg rsfeLatchFamily rsfeLatchF 0
        Finset.univ).handle (.inr (.inr (.inr (.inr .abort))))).run (s2, f2) =
        pure (rep, (sS', f2)) ∧ sS'.Valid 28) := by
  intro zCfg C0 slCfg C1 C2 s2 f2
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  obtain ⟨C, hC, _⟩ := exists_reactiveSFECircuitFamily 0 (cfg := zCfg) h1 h1 h1 (.const [])
  obtain ⟨rep, _, sS', _, hId, hv⟩ := reactiveSFE_step_univ rsfeLatchCfg rsfeLatchFamily rsfeLatchF
    0 (.inr (.inr (.inr (.inr .abort)))) [] s2 f2 (DenseAuthState.valid_empty 28 true)
  exact ⟨reactiveSFE_realizes 0 zCfg C0 (reactiveSFECircuitFamily_eval_eq C0),
    reactiveSFE_realizes 1 slCfg C1 (reactiveSFECircuitFamily_eval_eq C1),
    reactiveSFE_realizes 2 slCfg C2 (reactiveSFECircuitFamily_eval_eq C2), ⟨C, hC⟩,
    advantage_reactiveSFEOfBitOT_dummy_le 0 zCfg C0 κ 0 (reactiveSFECircuitFamily_eval_eq C0 κ)
      ∅ _ z (.pure _ 0),
    negligible_reactiveSFEOfBitOTErr 0 C0
      ((PolynomiallyBounded.const 0).mono_of_le fun _ => by simp [reactiveSFECap, zCfg])
      (PolynomiallyBounded.id.add (.const 1)), ⟨rep, sS', hId, hv⟩⟩

/-- `#10521` echo-doubling separation (hybrid): `Profile.all` admits `(doublingAdv, feedbackEnv)`
and `compSim reactiveSFESim doublingAdv` is strict PPT, yet `Profile.execCut` rejects it and no
`Witness` maps `Profile.all` into `Profile.execCut` for `(doublingAdv, S)`. -/
private example (Cset : Finset (Fin 2)) :
    let pp := reactiveSFEPartyPort 2
    let rp := reactiveSFERealNetPort 2
    let S := compSim (reactiveSFESim 2 rsfeLatchCfg rsfeLatchFamily) doublingAdv
    let idL := (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol
    S.IsPPT (reactiveSFEIdealNetPort 2) msgPort ∧
    ¬ (Profile.execCut pp (reactiveSFEBackPort 2) msgPort idL).Tests pp msgPort S Cset feedbackEnv ∧
    ¬ HasPolyRequestCost pp msgPort (feedbackEnv (n := 2)) ∧
    ¬ Nonempty (Witness pp msgPort (Profile.all rp)
      (Profile.execCut pp (reactiveSFEBackPort 2) msgPort idL)
      (reactiveSFEProtocol 2 rsfeLatchCfg rsfeLatchFamily) idL doublingAdv S) := by
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hS := isPPT_compSim_reactiveSFESim 2 rsfeLatchFamily rsfeLinRounds_poly h1 h1
    (.const rsfeLatchCircuit.code) msgPort doublingAdv_isPPT
  have hnoS : ¬ AdversaryCap (reactiveSFEPartyPort 2) (reactiveSFEIdealNetPort 2) msgPort
      (compSim (reactiveSFESim 2 rsfeLatchCfg rsfeLatchFamily) doublingAdv) Cset feedbackEnv :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  exact ⟨hS, fun h => hnoS h.2.1,
    fun hc => hnoS (execCap_fReactiveSFE_of_cost 2 rsfeLatchCfg rsfeLatchF (.const 1)
      hS Cset hc).1,
    fun ⟨w⟩ => hnoS (w.carry Cset feedbackEnv ⟨feedbackEnv_isPPT, trivial⟩).2.1⟩

/-- `#10521` echo-doubling separation (bit OT): `doublingAdv` is eligible and `feedbackEnv` is
admitted by call-indexed `reactiveSFEOfBitOTCallSource` (at `q = 0`) and uncapped
`reactiveSFECallTarget` with a `ConcreteWitness`, yet `compSim reactiveSFESimOfBitOT doublingAdv`
fails `Profile.execCut` and `reactiveSFEOfBitOTExecCutSource` rejects `feedbackEnv`. -/
private example (Cset : Finset (Fin 2)) :
    let pp := reactiveSFEPartyPort 2
    let S := compSim (reactiveSFESimOfBitOT 2 rsfeLatchCfg rsfeLatchFamily) doublingAdv
    let idL := (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol
    (reactiveSFEOfBitOTExecCutSource 2 msgPort).Eligible msgPort doublingAdv ∧
    (reactiveSFEOfBitOTCallSource 2 msgPort).tester 0 0 doublingAdv Cset feedbackEnv
      (fun _ => pure []) ∧
    ConcreteWitness (reactiveSFEOfBitOTCallSource 2 msgPort) (reactiveSFECallTarget 2 msgPort)
      (reactiveSFEProtocolOfBitOT 2 rsfeLatchCfg rsfeLatchFamily) idL doublingAdv S
      (fun _ q => q) (reactiveSFEOfBitOTErr 2 rsfeLatchCfg rsfeLatchFamily) ∧
    ¬ (Profile.execCut pp (reactiveSFEBackPort 2) msgPort idL).Tests pp msgPort S Cset feedbackEnv ∧
    ¬ (reactiveSFEOfBitOTExecCutSource 2 msgPort).Tests
      pp msgPort doublingAdv Cset feedbackEnv := by
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hA : (reactiveSFEOfBitOTExecCutSource 2 msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hnoS : ¬ AdversaryCap (reactiveSFEPartyPort 2) (reactiveSFEIdealNetPort 2) msgPort
      (compSim (reactiveSFESimOfBitOT 2 rsfeLatchCfg rsfeLatchFamily) doublingAdv) Cset
      feedbackEnv :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hw := reactiveSFEOfBitOT_execCut_admissible_witness_of_syncBarrier 2 rsfeLatchFamily
    rsfeLinRounds_poly h1 h1 (.const rsfeLatchCircuit.code) rsfeLatchCircuit_eval msgPort hA
  exact ⟨hA, .inr fun z _ => feedbackEnv_absorb_queryBounded Cset 0 z,
    reactiveSFEOfBitOT_concreteWitness_of_syncBarrier 2 rsfeLatchFamily rsfeLinRounds_poly h1 h1
      (.const rsfeLatchCircuit.code) rsfeLatchCircuit_eval msgPort hA,
    fun h => hnoS h.2.1, fun h => hnoS (hw.carry Cset feedbackEnv h).2.1⟩

/-! #### Broadcast-free reactive SFE over Dolev-Strong and bit OT (`OfDolevStrongBitOT`) -/

private theorem rsfeProbeEnv_ds_cost :
    HasPolyRequestCost (reactiveSFEPartyPort 2) (reactiveSFEOfDolevStrongBitOTRealNetPort 2)
      rsfeProbeEnv := by
  let cost := (WordInterface.exec (reactiveSFEPartyPort 2)
    (reactiveSFEOfDolevStrongBitOTRealNetPort 2)).requestCost
  exact ⟨fun _ => (0 + cost (.inr (.inl (0, .query 0)))) + cost (.inr (.inl (0, .input 0 [true]))),
    .const _, fun _ _ => .liftBind _ _ _ fun _ => .liftBind _ _ 0 fun _ => .pure _ 0⟩

private def rsfeGrowF (p : ℕ × List Bool) : List Bool :=
  Complexity.evalCircuitOutputs (rsfeGrowFamily p.1).code p.2

/-- Querying environment `rsfeProbeEnv` across growing `rsfeGrowFamily` at `n = 2, t = 1` and
non-downward-closed `Cset = {1}` across all three profiles (`Source`, `CallSource`,
`ExecCutSource`): `Source` admits `rsfeProbeEnv`, `CallSource` separates `q = 2` from `q = 1`
(while downward-closed `{0}` passes at `q = 0`), and `ExecCutSource` accepts `rsfeProbeEnv`. -/
private example :
    let np := reactiveSFEOfDolevStrongBitOTRealNetPort 2
    let D : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)
      _ _ := dummyAdversary 2 _ _
    (reactiveSFEOfDolevStrongBitOTSource 2 1 np).Tests (reactiveSFEPartyPort 2) np D {1}
      rsfeProbeEnv ∧
    (reactiveSFEOfDolevStrongBitOTCallSource 2 1 np).tester 0 0 D {0} rsfeProbeEnv
      (fun _ => pure []) ∧
    (reactiveSFEOfDolevStrongBitOTCallSource 2 1 np).tester 60 2 D {1} rsfeProbeEnv
      bitOTUnaryDraw ∧
    ¬ (reactiveSFEOfDolevStrongBitOTCallSource 2 1 np).tester 60 1 D {1} rsfeProbeEnv
      bitOTUnaryDraw ∧
    (reactiveSFEOfDolevStrongBitOTExecCutSource 2 1 np).Tests (reactiveSFEPartyPort 2) np D {1}
      rsfeProbeEnv := by
  intro np D
  have hZ := rsfeProbeEnv_isPPT np
  have hq2 (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary {1} D rsfeProbeEnv κ z) 2 := by
    rw [absorbAdversary_dummy]
    exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  have hsrc : (reactiveSFEOfDolevStrongBitOTSource 2 1 np).Tests (reactiveSFEPartyPort 2) np D {1}
      rsfeProbeEnv := ⟨hZ, .inl (by decide), .inr ⟨2, fun κ z => by
    simpa only [Polynomial.eval_ofNat] using hq2 κ z⟩⟩
  have hnot1 : ¬ (reactiveSFEOfDolevStrongBitOTCallSource 2 1 np).tester 60 1 D {1} rsfeProbeEnv
      bitOTUnaryDraw := by
    rintro ⟨_, hdc | hle⟩
    · exact absurd (hdc 0 1 (by decide) (by simp)) (by decide)
    · have hq := hle (encUnary 60) (by simp [bitOTUnaryDraw])
      rw [absorbAdversary_dummy] at hq
      have ht := (OracleComp.IsCostBounded.liftBind_iff.mp hq).2 none
      have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp ht).1
      simp only [Sum.elim_inr] at h1
      omega
  exact ⟨hsrc, ⟨.inl (by decide), .inl (by decide)⟩,
    ⟨.inl (by decide), .inr fun z _ => hq2 60 z⟩, hnot1,
    ⟨hZ, rsfeProbeEnv_ds_cost, .inl (by decide)⟩⟩

/-- Asymptotic `Close` check for `rsfeGrowFamily` + `rsfeProbeEnv` on `bitOTUnaryDraw` at
`n = 2, t = 1, Cset = {1}`. -/
private example :
    Crypto.Negligible (fun κ => Crypto.Game.advantage
      (sampled (exec (reactiveSFEProtocolOfDolevStrongBitOT 2 1 rsfeGrowCfg rsfeGrowFamily)
        (dummyAdversary 2 (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
          (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)))
        {1} rsfeProbeEnv) bitOTUnaryDraw κ)
      (sampled (exec (fReactiveSFE 2 rsfeGrowCfg rsfeGrowF).toProtocol
        (reactiveSFESimOfDolevStrongBitOT 2 1 rsfeGrowCfg rsfeGrowFamily) {1} rsfeProbeEnv)
        bitOTUnaryDraw κ)) := by
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hq2 (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary {1}
        (dummyAdversary 2 (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
          (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)))
        rsfeProbeEnv κ z) 2 := by
    rw [absorbAdversary_dummy]
    exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  have hsrc : (reactiveSFEOfDolevStrongBitOTSource 2 1
      (reactiveSFEOfDolevStrongBitOTRealNetPort 2)).Tests (reactiveSFEPartyPort 2)
      (reactiveSFEOfDolevStrongBitOTRealNetPort 2)
      (dummyAdversary 2 (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
        (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)))
      {1} rsfeProbeEnv :=
    ⟨rsfeProbeEnv_isPPT _, .inl (by decide), .inr ⟨2, fun κ z => by
      simpa only [Polynomial.eval_ofNat] using hq2 κ z⟩⟩
  exact (reactiveSFEOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le 2 1
    rsfeGrowFamily (F := rsfeGrowF) rsfeLinRounds_poly h1 h1 rsfeGrowFamily_code_poly
    (reactiveSFECircuitFamily_eval_eq _)).close {1} rsfeProbeEnv hsrc bitOTUnaryDraw
    bitOTUnaryDraw_isPPT

/-- Concrete call-indexed advantage bound for `rsfeGrowFamily` + `rsfeProbeEnv` at
`n = 2, t = 1, Cset = {1}, κ = 60, q = 2`. -/
private example :
    Crypto.Game.advantage
      (sampled (exec (reactiveSFEProtocolOfDolevStrongBitOT 2 1 rsfeGrowCfg rsfeGrowFamily)
        (dummyAdversary 2 (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
          (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)))
        {1} rsfeProbeEnv) bitOTUnaryDraw 60)
      (sampled (exec (fReactiveSFE 2 rsfeGrowCfg rsfeGrowF).toProtocol
        (compSim (reactiveSFESimOfDolevStrongBitOT 2 1 rsfeGrowCfg rsfeGrowFamily)
          (dummyAdversary 2
            (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
            (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2))))
        {1} rsfeProbeEnv) bitOTUnaryDraw 60) ≤
      reactiveSFEOfDolevStrongBitOTErr 2 rsfeGrowCfg rsfeGrowFamily 60 2 := by
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hD := reactiveSFEOfDolevStrongBitOTExecCutSource_eligible_dummy 2 1
  have hq2 (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary {1}
        (dummyAdversary 2 (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
          (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)))
        rsfeProbeEnv 60 z) 2 := by
    rw [absorbAdversary_dummy]
    exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  exact (reactiveSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le 2 1
    rsfeGrowFamily (F := rsfeGrowF) rsfeLinRounds_poly h1 h1 rsfeGrowFamily_code_poly
    (reactiveSFECircuitFamily_eval_eq _) (reactiveSFEOfDolevStrongBitOTRealNetPort 2) hD).bound
    60 2 {1} rsfeProbeEnv bitOTUnaryDraw ⟨.inl (by decide), .inr fun z _ => hq2 z⟩

/-- Untruncated closed strict-PPT real and ideal output laws for `rsfeGrowFamily` + `rsfeProbeEnv`
at non-downward-closed `Cset = {1}`. -/
private example :
    let D : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)
      _ _ := dummyAdversary 2 _ _
    let re := reactiveSFEProtocolOfDolevStrongBitOT 2 1 rsfeGrowCfg rsfeGrowFamily
    let F : ℕ × List Bool → List Bool :=
      fun p => Complexity.evalCircuitOutputs (rsfeGrowFamily p.1).code p.2
    let idF := (fReactiveSFE 2 rsfeGrowCfg F).toProtocol
    let S := reactiveSFESimOfDolevStrongBitOT 2 1 rsfeGrowCfg rsfeGrowFamily
    IsPPT encBool (fun κ z => exec re D {1} rsfeProbeEnv κ z) ∧
    IsPPT encBool (fun κ z => exec idF (compSim S D) {1} rsfeProbeEnv κ z) := by
  intro D re F idF S
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hD := reactiveSFEOfDolevStrongBitOTExecCutSource_eligible_dummy 2 1
  have hZ := rsfeProbeEnv_isPPT (reactiveSFEOfDolevStrongBitOTRealNetPort 2)
  exact ⟨isPPT_real_exec_reactiveSFEOfDolevStrongBitOT_of_cost 2 1 rsfeGrowFamily
      rsfeLinRounds_poly h1 h1 rsfeGrowFamily_code_poly hD.1 hD.2.requestCostBounded {1} hZ
      rsfeProbeEnv_ds_cost,
    isPPT_ideal_exec_reactiveSFEOfDolevStrongBitOT_of_cost 2 1 rsfeGrowFamily (F := F)
      rsfeLinRounds_poly h1 h1 rsfeGrowFamily_code_poly (reactiveSFECircuitFamily_eval_eq _) hD.1
      hD.2.requestCostBounded {1} hZ rsfeProbeEnv_ds_cost⟩

/-- Non-vacuity at `n = 3, t = 1` (`Cset = {1}` non-downward-closed inside threshold vs.
above-threshold `{0, 1}` rejected in all three profiles), concrete `0 < err < 1` check on
`rsfeGrowFamily` at `κ = 100, q = 2`, and closed `n = 0` / `n = 1` exactness boundaries. -/
private example :
    let cfg3 : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let F3 : ℕ × List Bool → List Bool := fun p => p.2
    let np3 := reactiveSFEOfDolevStrongBitOTRealNetPort 3
    let D3 := dummyAdversary 3 _ _
    let Z3 : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    let Cbad : Finset (Fin 3) := {0, 1}
    let zCfg : ReactiveSFEParams := { rsfeLatchCfg with maxRounds := fun _ => 0 }
    let C0 : ReactiveSFECircuitFamily 0 zCfg := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    let C1 : ReactiveSFECircuitFamily 1 rsfeLatchCfg := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    (reactiveSFEOfDolevStrongBitOTExecCutSource 3 1 np3).Tests (reactiveSFEPartyPort 3) np3 D3 {1}
      Z3 ∧
    ¬ (reactiveSFEOfDolevStrongBitOTSource 3 1 np3).Tests (reactiveSFEPartyPort 3) np3 D3 Cbad Z3 ∧
    ¬ (reactiveSFEOfDolevStrongBitOTCallSource 3 1 np3).tester 0 0 D3 Cbad Z3 (fun _ => pure []) ∧
    ¬ (reactiveSFEOfDolevStrongBitOTExecCutSource 3 1 np3).Tests (reactiveSFEPartyPort 3) np3 D3
      Cbad Z3 ∧
    (∃ C : ReactiveSFECircuitFamily 3 cfg3,
      EmulatesOn (reactiveSFEPartyPort 3) np3 (reactiveSFEOfDolevStrongBitOTExecCutSource 3 1 np3)
        (Profile.execCut (reactiveSFEPartyPort 3) (reactiveSFEBackPort 3) np3
          (fReactiveSFE 3 cfg3 F3).toProtocol)
        (reactiveSFEProtocolOfDolevStrongBitOT 3 1 cfg3 C)
        (fReactiveSFE 3 cfg3 F3).toProtocol) ∧
    0 < reactiveSFEOfDolevStrongBitOTErr 2 rsfeGrowCfg rsfeGrowFamily 100 2 ∧
    reactiveSFEOfDolevStrongBitOTErr 2 rsfeGrowCfg rsfeGrowFamily 100 2 < 1 ∧
    (exec (reactiveSFEProtocolOfDolevStrongBitOT 0 0 zCfg C0) (dummyAdversary 0 _ _) ∅
      (fun _ _ => pure true) 0 []).eval =
      (exec (fReactiveSFECircuitFamily 0 zCfg C0).toProtocol
        (compSim (reactiveSFESimOfDolevStrongBitOT 0 0 zCfg C0) (dummyAdversary 0 _ _)) ∅
        (fun _ _ => pure true) 0 []).eval ∧
    Crypto.Negligible (fun k => reactiveSFEOfDolevStrongBitOTErr 0 zCfg C0 k 0) ∧
    (exec (reactiveSFEProtocolOfDolevStrongBitOT 1 0 rsfeLatchCfg C1) (dummyAdversary 1 _ _) {0}
      (fun _ _ => pure true) 0 []).eval =
      (exec (fReactiveSFECircuitFamily 1 rsfeLatchCfg C1).toProtocol
        (compSim (reactiveSFESimOfDolevStrongBitOT 1 0 rsfeLatchCfg C1) (dummyAdversary 1 _ _)) {0}
        (fun _ _ => pure true) 0 []).eval := by
  intro cfg3 F3 np3 D3 Z3 Cbad zCfg C0 C1
  obtain ⟨C, -, -, -, -, -, hrest⟩ :=
    exists_reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le 3 1 (cfg := cfg3)
      (F := F3) (.const 2) (.const 1) (.const 1) (.const 1) (.snd encUnary encBits)
  have hbad : ¬ (Cbad.card ≤ 1 ∨ Cbad = Finset.univ) := by decide
  have hcap100 : reactiveSFECap 2 rsfeGrowCfg rsfeGrowFamily 100 = 21828 := by
    rw [reactiveSFECap, reactiveSFECodeStride_eq (rsfeGrowFamily 100)]
    simp [rsfeGrowCfg, rsfeGrowFamily]
  have hbud100 : reactiveSFEHybridBudget 2 rsfeGrowCfg rsfeGrowFamily 100 = 418 := by
    rw [reactiveSFEHybridBudget, reactiveSFECodeStride_eq (rsfeGrowFamily 100)]
    simp [rsfeGrowCfg, rsfeGrowFamily]
  have hpair2 : pairCount 2 = 1 := by decide
  have herr : 0 < reactiveSFEOfDolevStrongBitOTErr 2 rsfeGrowCfg rsfeGrowFamily 100 2 ∧
      reactiveSFEOfDolevStrongBitOTErr 2 rsfeGrowCfg rsfeGrowFamily 100 2 < 1 := by
    dsimp only [reactiveSFEOfDolevStrongBitOTErr]
    rw [hbud100]
    norm_num [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, authGMWWordErr, authGMWBCHybridBudget, authGMWHybridBudget,
      authGMWMultiCap, authGMWPairCap, mpGMWMultiStride, mpGMWPairStride, hComMulOfHCom2Err,
      hComMulBitOTOTErr, hComMulBitOTSlotSimBudget, hComMulOTErr, hComMulOTCalls, ucAbsorbBound,
      mulExtCap, mulSlotStride, mulCheckReps, mulOTLen, hpair2, hcap100]
  exact ⟨⟨WordInterface.isOraclePPTOn_lowerWith_pure _ (.const true),
      ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩, .inl (by decide)⟩,
    fun h => hbad h.2.1, fun h => hbad h.1, fun h => hbad h.2.2, ⟨C, (hrest np3).1⟩,
    herr.1, herr.2,
    eval_exec_reactiveSFEOfDolevStrongBitOT_eq_of_le_one (Nat.zero_le 1) 0 zCfg C0 0
      (reactiveSFECircuitFamily_eval_eq C0 0) (dummyAdversary 0 _ _) ∅ _ [],
    negligible_reactiveSFEOfDolevStrongBitOTErr 0 C0
      ((PolynomiallyBounded.const 0).mono_of_le fun _ => by simp [reactiveSFECap, zCfg]) (.const 0),
    eval_exec_reactiveSFEOfDolevStrongBitOT_eq_of_le_one le_rfl 0 rsfeLatchCfg C1 0
      (reactiveSFECircuitFamily_eval_eq C1 0) (dummyAdversary 1 _ _) {0} _ []⟩

/-- Broken protocol that always outputs `[true]` on every party query, ignoring inputs and
delivery. -/
private def rsfeBrokenProto :
    Protocol 2 ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle
        | .inl _, _ => pure (some (.output [true]), PUnit.unit)
        | .inr _, _ => pure (.inl (), PUnit.unit) }

/-- Refutation against `fReactiveSFE`: at `Cset = ∅` on `rsfeProbeEnv` (with `z = []`),
`rsfeBrokenProto` outputs `true` with probability `1`, whereas `fReactiveSFE 2 rsfeLatchCfg
rsfeLatchF` outputs `false` with probability `1` for every simulator `S`; hence `rsfeBrokenProto`
fails `EmulatesOn` on both `Source` and `ExecCutSource`, and `ConcreteEmulates` at error `1 / 2`. -/
private example :
    let np := reactiveSFEOfDolevStrongBitOTRealNetPort 2
    let idF := (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol
    ¬ EmulatesOn (reactiveSFEPartyPort 2) np (reactiveSFEOfDolevStrongBitOTSource 2 1 np)
        (Profile.all (reactiveSFEIdealNetPort 2)) rsfeBrokenProto idF ∧
    ¬ EmulatesOn (reactiveSFEPartyPort 2) np (reactiveSFEOfDolevStrongBitOTExecCutSource 2 1 np)
        (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) np idF)
        rsfeBrokenProto idF ∧
    ¬ ConcreteEmulates (reactiveSFEOfDolevStrongBitOTCallSource 2 1 np) (reactiveSFECallTarget 2 np)
        rsfeBrokenProto idF (fun _ q => q) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro np idF
  let D : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)
    _ _ := dummyAdversary 2 _ _
  let draw : Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hD := reactiveSFEOfDolevStrongBitOTExecCutSource_eligible_dummy 2 1
  have hreal (κ : ℕ) : (exec rsfeBrokenProto D ∅ rsfeProbeEnv κ []).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    simp only [Machine.run, Machine.link, rsfeProbeEnv, rsfeBrokenProto, corruptRouter,
      ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, StateT.run]
    rfl
  have hideal (S : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor 2) (SFEBackdoorReply 2)
      (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2))) (κ : ℕ) :
      (exec idF S ∅ rsfeProbeEnv κ []).eval = PMF.pure false := by
    let st0 : (corruptRouter ∅ (idF κ ∅)).State :=
      ({ secParam := κ, canAbort := false } : ReactiveSFEState 2)
    let st1 : (corruptRouter ∅ (idF κ ∅)).State :=
      ({ secParam := κ, inputs := [((0, 0), [true])] } : ReactiveSFEState 2)
    have h1 : ((idF κ ∅).handle (.inl (0, .input 0 [true]))).run st0 = pure (none, st1) := by
      simp [idF, IdealFunctionality.toProtocol, fReactiveSFE, ReactiveSFEState.onInput,
        rsfeLatchCfg, StateT.run, st0, st1]
      rfl
    have h2 : ((idF κ ∅).handle (.inl (0, .query 0))).run st1 = pure (none, st1) := by
      simp [idF, IdealFunctionality.toProtocol, fReactiveSFE, ReactiveSFEState.onInput,
        ReactiveSFEState.prefixSubmitted, rsfeLatchCfg, StateT.run, st1]
      rfl
    have hrun (s : (execMachine idF S κ ∅).State) (hs : s.2 = st0) :
        (execMachine idF S κ ∅).runFrom (rsfeProbeEnv κ []) s =
        pure (false, ((s.1, st1) : (execMachine idF S κ ∅).State)) := by
      have hstep₁ : ((execMachine idF S κ ∅).handle (.inl (0, .input 0 [true]))).run s =
          pure (none, ((s.1, st1) : (execMachine idF S κ ∅).State)) :=
        (execMachine_handle_inl_of_notMem idF S κ ∅ (Finset.notMem_empty 0) (.input 0 [true])
          s).trans (by rw [hs, h1]; rfl)
      have hprog : rsfeProbeEnv (AdvQ := RoutedNetQ 2 ReactiveSFEInput
            (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
          (AdvR := RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2))
          κ [] =
        ProbOracleComp.query (.inl (0, .input 0 [true])) >>= fun _ =>
          ProbOracleComp.query (.inl (0, .query 0)) >>= fun o =>
            pure (o.isSome || false) := rfl
      have hrun₂ (s' : (execMachine idF S κ ∅).State) (hs' : s'.2 = st1) :
          (execMachine idF S κ ∅).runFrom
            (ProbOracleComp.query (spec := execSpec 2 ReactiveSFEInput (SFEOutput (List Bool))
              (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
              (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2)))
              (.inl (0, .query 0)) >>= fun o => pure (o.isSome || false)) s' =
          pure (false, s') := by
        have hs2 : ((execMachine idF S κ ∅).handle (.inl (0, .query 0))).run s' =
            pure (none, s') :=
          (execMachine_handle_inl_of_notMem idF S κ ∅ (Finset.notMem_empty 0) (.query 0)
            s').trans (by rw [hs', h2, ← hs']; rfl)
        rw [Machine.runFrom_bind, Machine.runFrom_query, hs2]
        rfl
      rw [hprog, Machine.runFrom_bind, Machine.runFrom_query, hstep₁]
      exact (pure_bind _ _).trans (hrun₂ _ rfl)
    have hi : ∀ s ∈ (execMachine idF S κ ∅).init.eval.support, s.2 = st0 := by
      rintro ⟨sS, sF⟩ hs
      dsimp only [execMachine, Machine.comp, corruptRouter, idF, IdealFunctionality.toProtocol,
        fReactiveSFE] at hs
      simp only [Finset.not_nonempty_empty, decide_false, ProbComp.eval_bind,
        ProbComp.eval_pure] at hs
      obtain ⟨_, ha, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      obtain ⟨_, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      rw [PMF.mem_support_pure_iff] at ha hs
      rw [(Prod.mk.inj hs).2, ha]
    rw [exec, Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
      ProbComp.eval_bind]
    have hconst : ∀ s ∈ (execMachine idF S κ ∅).init.eval.support,
        (Machine.closeProgram
          (Prod.fst <$> (execMachine idF S κ ∅).runFrom (rsfeProbeEnv κ []) s)).eval =
          PMF.pure false := by
      intro s hs
      rw [hrun s (hi s hs)]
      rfl
    refine PMF.ext fun b => ?_
    rw [PMF.bind_apply]
    calc ∑' s, (execMachine idF S κ ∅).init.eval s *
            (Machine.closeProgram
              (Prod.fst <$> (execMachine idF S κ ∅).runFrom (rsfeProbeEnv κ []) s)).eval b
        = ∑' s, (execMachine idF S κ ∅).init.eval s * PMF.pure false b := tsum_congr fun s => by
            by_cases hs : s ∈ (execMachine idF S κ ∅).init.eval.support
            · rw [hconst s hs]
            · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr hs)]
      _ = ((execMachine idF S κ ∅).init.eval.bind fun _ => PMF.pure false) b :=
          (PMF.bind_apply _ _ _).symm
      _ = PMF.pure false b := by rw [PMF.bind_const]
  have hadv (S : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor 2) (SFEBackdoorReply 2)
      (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2))) (κ : ℕ) :
      Crypto.Game.advantage (sampled (exec rsfeBrokenProto D ∅ rsfeProbeEnv) draw κ)
        (sampled (exec idF S ∅ rsfeProbeEnv) draw κ) = 1 := by
    simp [sampled, draw, hreal κ, hideal S κ, Crypto.Game.advantage, Crypto.Game.succProbability]
  have hneg (S : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor 2) (SFEBackdoorReply 2)
      (RoutedNetQ 2 ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 2))) :
      ¬ Crypto.Negligible fun κ =>
      Crypto.Game.advantage (sampled (exec rsfeBrokenProto D ∅ rsfeProbeEnv) draw κ)
        (sampled (exec idF S ∅ rsfeProbeEnv) draw κ) := by
    intro h
    rw [show (fun κ => Crypto.Game.advantage
        (sampled (exec rsfeBrokenProto D ∅ rsfeProbeEnv) draw κ)
        (sampled (exec idF S ∅ rsfeProbeEnv) draw κ)) = fun _ => (1 : ℝ≥0) from
      funext (hadv S)] at h
    exact Crypto.not_negligible_const one_ne_zero h
  refine ⟨fun he => ?_, fun he => ?_, fun hc => ?_⟩
  · obtain ⟨S, w⟩ := he D hD
    exact hneg S (w.close ∅ rsfeProbeEnv ⟨rsfeProbeEnv_isPPT np, .inl (by decide), .inl (by decide)⟩
      draw hdraw)
  · obtain ⟨S, w⟩ := he D hD
    exact hneg S (w.close ∅ rsfeProbeEnv ⟨rsfeProbeEnv_isPPT np, rsfeProbeEnv_ds_cost,
      .inl (by decide)⟩ draw hdraw)
  · obtain ⟨S, w⟩ := hc D hD
    have h1 := w.bound 0 0 ∅ rsfeProbeEnv draw ⟨.inl (by decide), .inl (by decide)⟩
    have ha : Crypto.Game.advantage (sampled (exec rsfeBrokenProto D ∅ rsfeProbeEnv) draw 0)
        (sampled (exec idF S ∅ rsfeProbeEnv) draw 0) = 1 := hadv S 0
    rw [ha] at h1
    have h1R : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast h1
    norm_num at h1R

/-- `#10521` echo-doubling separation for `OfDolevStrongBitOT` at `n = 2, t = 1` and
downward-closed `Cset = {0}`: `doublingAdv` is eligible and `feedbackEnv` is admitted by `Source`
(and `CallSource` at `q = 0`), yielding a `Witness` into uncapped `Profile.all`, whereas
`compSim reactiveSFESimOfDolevStrongBitOT doublingAdv` fails `Profile.execCut` and `ExecCutSource`
rejects `feedbackEnv`. -/
private example :
    let idL := (fReactiveSFE 2 rsfeLatchCfg rsfeLatchF).toProtocol
    let re := reactiveSFEProtocolOfDolevStrongBitOT 2 1 rsfeLatchCfg rsfeLatchFamily
    let S := compSim (reactiveSFESimOfDolevStrongBitOT 2 1 rsfeLatchCfg rsfeLatchFamily) doublingAdv
    (reactiveSFEOfDolevStrongBitOTExecCutSource 2 1 msgPort).Eligible msgPort doublingAdv ∧
    (reactiveSFEOfDolevStrongBitOTSource 2 1 msgPort).Tests (reactiveSFEPartyPort 2) msgPort
      doublingAdv {0} feedbackEnv ∧
    (reactiveSFEOfDolevStrongBitOTCallSource 2 1 msgPort).tester 0 0 doublingAdv {0} feedbackEnv
      (fun _ => pure []) ∧
    Witness (reactiveSFEPartyPort 2) msgPort (reactiveSFEOfDolevStrongBitOTSource 2 1 msgPort)
      (Profile.all (reactiveSFEIdealNetPort 2)) re idL doublingAdv S ∧
    ¬ (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) msgPort idL).Tests
      (reactiveSFEPartyPort 2) msgPort S {0} feedbackEnv ∧
    ¬ (reactiveSFEOfDolevStrongBitOTExecCutSource 2 1 msgPort).Tests
      (reactiveSFEPartyPort 2) msgPort doublingAdv {0} feedbackEnv := by
  intro idL re S
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hA : (reactiveSFEOfDolevStrongBitOTExecCutSource 2 1 msgPort).Eligible msgPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hnoS : ¬ AdversaryCap (reactiveSFEPartyPort 2) (reactiveSFEIdealNetPort 2) msgPort S {0}
      feedbackEnv :=
    not_adversaryCap_feedbackEnv {0} fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hw := reactiveSFEOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le 2 1
    rsfeLatchFamily rsfeLinRounds_poly h1 h1 (.const rsfeLatchCircuit.code) rsfeLatchCircuit_eval
    msgPort hA
  exact ⟨hA, ⟨feedbackEnv_isPPT, .inl (by decide), .inl (by decide)⟩,
    ⟨.inl (by decide), .inl (by decide)⟩,
    reactiveSFEOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le 2 1 rsfeLatchFamily
      rsfeLinRounds_poly h1 h1 (.const rsfeLatchCircuit.code) rsfeLatchCircuit_eval msgPort hA,
    fun h => hnoS h.2.1, fun h => hnoS (hw.carry {0} feedbackEnv h).2.1⟩

end ReactiveSFE

end CslibFrontierTests.Crypto.UCComputationalHardening
