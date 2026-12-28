/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Realize
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.PolyTime

/-!
# Execution-Capped Target Hardening for Blum Coin Tossing

Advancing `#10521` (and still subject to the pull-based word-port model over ideal `fcom` and
static corruption `C : Finset (Fin 2)`; see the model boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/CoinTossing/Certificates.lean`, the
commitment-hybrid coin-tossing protocol `coinTossProtocol` realizes the ideal coin-tossing
functionality `fcoin.toProtocol` from `coinTossSource Q R` into the uncapped ideal target
`coinTossTarget Q R := Computational.Profile.all coinTossIdealNetPort`. Because `coinTossTarget`
enforces no `Computational.ExecCap` (`Computational.AdversaryCap` or
`Computational.ProtocolCap`) on untruncated `exec`, it accepts simulators and adversaries whose
control-port replies blow up exponentially under environment–adversary echo-doubling loops and
does not supply `Computational.Witness.isPPT_ideal_exec` or `Computational.BoundedEmulation`
(`#10521`).

Because every network and party reply type of `coinTossProtocol`, `fcoin`, and `coinTossSim` is
finite, this module shows:

* **Unconditional protocol reply caps:** both `coinTossProtocol` and `fcoin.toProtocol` are
  globally `Machine.IsReplyBounded`, so `Computational.ProtocolCap` holds unconditionally for
  every control port, adversary/simulator, corruption set `C`, and environment `Z` (no
  `SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded` hypothesis is needed anywhere).
* **Control-side caps and minimal source profile:** on arbitrary unbounded control ports `ctl`,
  `Computational.ExecCap` reduces to `Computational.AdversaryCap`, yielding the protocol- and
  simulator-independent source profile `Cslib.Crypto.Protocols.UC.coinTossExecCutSource`
  (`(coinTossSource Q R).withAdversaryCap coinTossPartyPort ctl`), whose `Eligible` predicate is
  `Adversary.IsPPT` and whose `Tests` predicate enforces `Computational.AdversaryCap`. For any
  finite-reply control port (`[Finite R]`, including `coinTossRealNetPort`),
  `Computational.ExecCap` holds unconditionally across all adversaries/simulators, `C`, and `Z`.
* **Full `Computational.BoundedEmulation`, concrete zero-error witnesses, and closed PPT laws:**
  `coinTossSim_isReplyBounded` transports `Computational.AdversaryCap` through
  `compSim coinTossSim A` with zero extra adversary or environment hypotheses, giving
  `Computational.BoundedEmulation`, zero-error `RuntimeBudget` `ConcreteWitness` /
  `ConcreteEmulates`, asymptotic `Witness` / `EmulatesOn`, and uniform closed strict-PPT output
  laws (`IsPPT encBool`) for both untruncated ideal and real executions.

## Scope and model boundary

Every statement holds in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model over the ideal `fcom`
commitment hybrid with selective delivery/abort and zero computational hardness assumptions.
No equivalence with interactive Turing machine UC [Canetti2020] is claimed, and
`Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossExecCutTarget`: `Computational.Profile.execCut` target
  over `fcoin.toProtocol` at `(coinTossPartyPort, coinTossBackPort)`.
* `Cslib.Crypto.Protocols.UC.coinTossExecCutSource`: domain- and simulator-independent
  source profile dropping `SteadyAdversaryAdmissible` and `AdversaryRequestCostBounded`.
* `Cslib.Crypto.Protocols.UC.coinTossExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.coinTossExecCutRuntimeTarget`: `Computational.RuntimeBudget`
  concrete profile wrappers.

## Main results

* `Cslib.Crypto.Protocols.UC.coinTossExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.coinTossExecCutSource_tests_dummy`: dummy-adversary eligibility and
  unconditional strict-PPT test admission under `coinTossExecCutSource coinTossRealNetPort`.
* `Cslib.Crypto.Protocols.UC.fcoin_isPPT`: uniform strict-PPT certificate for `fcoin`.
* `Cslib.Crypto.Protocols.UC.coinTossProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.fcoin_isReplyBounded`: global constant reply bounds for real and
  ideal coin tossing.
* `Cslib.Crypto.Protocols.UC.protocolCap_coinTossProtocol`,
  `Cslib.Crypto.Protocols.UC.protocolCap_fcoin`: unconditional `Computational.ProtocolCap` for
  real and ideal coin tossing.
* `Cslib.Crypto.Protocols.UC.execCap_coinTossProtocol_of_finiteControl`,
  `Cslib.Crypto.Protocols.UC.execCap_fcoin_of_finiteControl`: unconditional `Computational.ExecCap`
  over any finite-reply control port.
* `Cslib.Crypto.Protocols.UC.coinToss_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.coinToss_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.coinToss_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.coinToss_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.coinToss_execCut_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.coinToss_boundedEmulation`: zero-error concrete and asymptotic
  execution-capped witnesses, emulation, and full `Computational.BoundedEmulation`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_coinToss_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_coinToss_execCut`: closed strict-PPT output laws.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source, ideal target, and concrete runtime profiles -/

/-- `Computational.Profile.execCut`-hardened ideal target profile for `fcoin.toProtocol` over
control port `ctl : WordPort Q R` (`#10521`). Enforces full ideal-side `Computational.ExecCap`
on every admitted test and supplies the premise of `Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def coinTossExecCutTarget {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 CoinTossInput CoinTossOutput
      CoinTossBackdoor (Option CoinTossStatus) Q R :=
  Computational.Profile.execCut coinTossPartyPort coinTossBackPort ctl fcoin.toProtocol

/-- Domain- and simulator-independent execution-capped source profile over `ctl : WordPort Q R`
(`#10521`). Adversaries satisfy plain `Adversary.IsPPT` (no `SteadyAdversaryAdmissible` or
`AdversaryRequestCostBounded`), and tests carry `Computational.AdversaryCap`. -/
@[expose] def coinTossExecCutSource {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R :=
  (coinTossSource Q R).withAdversaryCap coinTossPartyPort ctl

/-- Concrete `Computational.RuntimeBudget` source profile wrapping `coinTossExecCutSource`. -/
@[expose] def coinTossExecCutRuntimeSource {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 CoinTossInput CoinTossOutput
      CoinTossFullNetQ CoinTossFullNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime coinTossPartyPort ctl
    (coinTossExecCutSource ctl) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget` ideal target profile wrapping
`coinTossExecCutTarget`. -/
@[expose] def coinTossExecCutRuntimeTarget {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 CoinTossInput CoinTossOutput
      CoinTossBackdoor (Option CoinTossStatus) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime coinTossPartyPort ctl
    (coinTossExecCutTarget ctl) (fun _ => 0)

/-- The dummy adversary is eligible under `coinTossExecCutSource coinTossRealNetPort`. -/
theorem coinTossExecCutSource_eligible_dummy :
    (coinTossExecCutSource coinTossRealNetPort).Eligible coinTossRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
        (RoutedNetR CoinTossOutput CoinTossFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 coinTossRealNetPort, trivial⟩

/-- Every strict-PPT environment is admitted by `coinTossExecCutSource coinTossRealNetPort`
against the dummy adversary across every static corruption set `C : Finset (Fin 2)`. -/
theorem coinTossExecCutSource_tests_dummy (C : Finset (Fin 2))
    {Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR)}
    (hZ : Z.IsPPT coinTossPartyPort coinTossRealNetPort) :
    (coinTossExecCutSource coinTossRealNetPort).Tests coinTossPartyPort coinTossRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
        (RoutedNetR CoinTossOutput CoinTossFullNetR)) C Z := by
  refine ⟨hZ, trivial, Computational.ReplyCap.of_global Z C ?_⟩
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id, coinTossSource,
    Computational.Profile.all, execSpec, protocolSpec] using
    Machine.isReplyBounded_id (n := 2)
      (WordInterface.exec coinTossPartyPort coinTossRealNetPort)

/-! ### Uniform strict-PPT certificate for `fcoin` -/

private theorem finite_coinTossState : Finite CoinTossState :=
  Finite.of_injective
    (fun s => ((s.started0, s.started1, s.corrupt0, s.corrupt1),
      (s.aborted0, s.aborted1, s.deliv0, s.deliv1), s.coin)) (by
      rintro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h
      cases h
      rfl)

private def fcoinStepBool (p : (Fin 2 × CoinTossInput) × CoinTossState) (c : Bool) :
    Option CoinTossOutput × CoinTossState :=
  let (i, x) := p.1
  let s := p.2
  if i = 0 then match x with
    | .toss =>
      if s.started0 then (none, s)
      else if s.started1 && s.coin.isNone then (none, { s with started0 := true, coin := some c })
      else (none, { s with started0 := true })
    | .query => (if !s.started0 then none else if s.aborted0 then some .abort
        else if s.deliv0 then s.coin.map .coin else none, s)
  else match x with
    | .toss =>
      if s.started1 then (none, s)
      else if s.started0 && s.coin.isNone then (none, { s with started1 := true, coin := some c })
      else (none, { s with started1 := true })
    | .query => (if !s.started1 then none else if s.aborted1 then some .abort
        else if s.deliv1 then s.coin.map .coin else none, s)

private theorem eval_fcoin_onInput_eq_uniform_map
    (p : (Fin 2 × CoinTossInput) × CoinTossState) :
    ProbComp.eval ((fcoin.onInput p.1.1 p.1.2).run p.2) =
      ProbComp.eval ((fun c => fcoinStepBool p c) <$> ProbComp.uniform Bool) := by
  have hu : unifBool.eval = (ProbComp.uniform Bool).eval := by
    rw [eval_unifBool, ProbComp.eval_uniform]
  have hc {α : Type} (x : α) :
      PMF.pure x = PMF.map (fun _ : Bool => x) (PMF.uniformOfFintype Bool) := by
    ext y
    by_cases hy : y = x
    · subst hy
      simp only [PMF.pure_apply, ↓reduceIte, PMF.map_apply, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool]
      norm_num [ENNReal.inv_two_add_inv_two]
    · simp [hy, PMF.map_apply]
  rcases p with ⟨⟨i, x⟩, s⟩
  fin_cases i <;> cases x <;> dsimp only [fcoin, fcoinStepBool, StateT.run] <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, ↓reduceIte] <;>
    split_ifs <;>
    simp only [bind_pure_comp, ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform, hu]
  all_goals exact hc _

private theorem finite_coinTossBackdoor : Finite CoinTossBackdoor :=
  Finite.of_injective (fun b : CoinTossBackdoor => match b with
    | .query => (0 : Fin 5)
    | .deliver0 => 1
    | .deliver1 => 2
    | .abort0 => 3
    | .abort1 => 4) (by
      intro a b h
      cases a <;> cases b <;> simp_all)

private def fcoinBackdoorFn (p : CoinTossBackdoor × CoinTossState) :
    Option CoinTossStatus × CoinTossState :=
  let (q, s) := p
  match q with
  | .query => (some ⟨s.started0, s.started1,
      if s.corrupt0 || s.deliv0 then s.coin else none⟩, s)
  | .deliver0 => (none,
      if s.started0 && s.started1 && !s.aborted0 then { s with deliv0 := true } else s)
  | .deliver1 => (none,
      if !s.aborted1 && ((s.corrupt0 && s.started0) || (!s.corrupt0 && s.deliv0))
      then { s with deliv1 := true } else s)
  | .abort0 => (none, if s.corrupt1 && !s.deliv0 then { s with aborted0 := true } else s)
  | .abort1 => (none, if s.corrupt0 && !s.deliv1 then { s with aborted1 := true } else s)

/-- `fcoin` is uniform strict PPT over `(coinTossPartyPort, coinTossBackPort)` in the two-party
pull-based word-port model (`#10521`). -/
theorem fcoin_isPPT : fcoin.IsPPT coinTossPartyPort coinTossBackPort := by
  let _ : Finite CoinTossInput := finite_coinTossInput
  let _ : Finite CoinTossState := finite_coinTossState
  let _ : Nonempty CoinTossState := ⟨{}⟩
  let _ : Finite CoinTossBackdoor := finite_coinTossBackdoor
  let decS : Decoder (encFinite CoinTossState) := Decoder.finite CoinTossState
  let codec : WordCodec CoinTossState := WordCodec.ofDecoder decS
  have _ := coinTossPartyPort.queryDecoder.computableInPolyTime
  have _ := decS.computableInPolyTime
  have hdec : ComputableInPolyTime (fun p : (List Bool × List Bool) × Bool =>
      ((coinTossPartyPort.queryDecoder.decode p.1.1, decS.decode p.1.2), p.2))
      (encProd (encProd encBits encBits) encBool)
      (encProd (encProd coinTossPartyPort.query (encFinite CoinTossState)) encBool) := by
    polytime
  have hStep : ComputableInPolyTime (fun p : (List Bool × List Bool) × Bool =>
      let r := fcoinStepBool
        (coinTossPartyPort.queryDecoder.decode p.1.1, codec.decode p.1.2) p.2
      (coinTossPartyPort.reply r.1, codec.enc r.2))
      (encProd (encProd encBits encBits) encBool) (encProd encBits encBits) :=
    ((ComputableInPolyTime.of_finite fun q : ((Fin 2 × CoinTossInput) × CoinTossState) × Bool =>
      let r := fcoinStepBool q.1 q.2
      (coinTossPartyPort.reply r.1, codec.enc r.2)).comp hdec).of_enc_eq fun _ => rfl
  have hInit : IsPPTOn (encProd encUnary (encFinite (Finset (Fin 2)))) encBits
      (fun p => codec.enc <$> fcoin.init p.1 p.2) :=
    ((ComputableInPolyTime.of_finite fun C : Finset (Fin 2) => codec.enc
      ({ corrupt0 := decide ((0 : Fin 2) ∈ C),
         corrupt1 := decide ((1 : Fin 2) ∈ C) } : CoinTossState)).comp
      (.snd _ _)).isPPTOn.congr fun p => by simp [fcoin, map_pure]
  have hOnIn : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep coinTossPartyPort codec fun q => fcoin.onInput q.1 q.2) :=
    ((isPPTOn_uniform_bool (encProd encBits encBits)).map_with
      (f := fun p c =>
        let r := fcoinStepBool (coinTossPartyPort.queryDecoder.decode p.1, codec.decode p.2) c
        (coinTossPartyPort.reply r.1, codec.enc r.2)) hStep).congr fun p => by
      have hev := eval_fcoin_onInput_eq_uniform_map
        (coinTossPartyPort.queryDecoder.decode p.1, codec.decode p.2)
      rw [ProbComp.eval_map] at hev
      dsimp only [IdealFunctionality.wordStep]
      rw [ProbComp.eval_map, ProbComp.eval_map]
      exact (PMF.map_comp ..).symm.trans
        (congrArg (PMF.map fun r : Option CoinTossOutput × CoinTossState =>
          (coinTossPartyPort.reply r.1, codec.enc r.2)) hev.symm)
  refine ⟨{
    stateCodec := codec
    init := hInit
    onInput := hOnIn
    onBackdoor := IdealFunctionality.wordStep_isPPTOn decS fcoinBackdoorFn fcoin.onBackdoor
      (fun b s => by cases b <;> rfl) (ComputableInPolyTime.of_finite _)
    normalize := decS.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card CoinTossState
    growth_poly := PolyBounded.const (Nat.card CoinTossState)
    preserve_onInput := fun _ _ res _ =>
      (Nat.le_of_lt (@length_encFinite_lt CoinTossState _ res.2)).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ res _ =>
      (Nat.le_of_lt (@length_encFinite_lt CoinTossState _ res.2)).trans (Nat.le_add_left _ _) }⟩

/-! ### Global reply bounds, unconditional `ProtocolCap`, and finite-control `ExecCap` -/

private theorem machine_isReplyBounded_of_finite {n : ℕ} {ιI : Type} {I : ιI → Type}
    {In Out NQ NR : Type} [Finite Out] [Finite NR]
    (M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NQ NR))
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) :
    Machine.IsReplyBounded M iI (WordInterface.protocol party net) := by
  let _ := Fintype.ofFinite (Option Out)
  let _ := Fintype.ofFinite NR
  let b1 : ℕ := Finset.univ.sup fun x : Option Out => (party.reply x).length
  let b2 : ℕ := Finset.univ.sup fun x : NR => (net.reply x).length
  refine ⟨fun _ => max b1 b2, PolyBounded.const (max b1 b2), fun _ q _ x _ => ?_⟩
  rcases q with ⟨⟩ | ⟨⟩
  · exact (Finset.le_sup (f := fun y : Option Out => (party.reply y).length)
      (Finset.mem_univ x.1)).trans (le_max_left b1 b2)
  · exact (Finset.le_sup (f := fun y : NR => (net.reply y).length)
      (Finset.mem_univ x.1)).trans (le_max_right b1 b2)

private theorem finite_coinTossFullNetR : Finite CoinTossFullNetR := by
  let _ : Finite CoinTossNetR := finite_coinTossNetR
  let _ : Finite CommitmentOutput := finite_commitmentOutput
  infer_instance

/-- Every activation of `coinTossProtocol` emits a reply word of bounded constant length on both
the party port and `coinTossProtocolNetPort`. -/
theorem coinTossProtocol_isReplyBounded :
    Machine.IsReplyBounded coinTossProtocol WordInterface.empty
      (WordInterface.protocol coinTossPartyPort coinTossProtocolNetPort) := by
  let _ : Finite CoinTossOutput := finite_coinTossOutput
  let _ : Finite CoinTossFullNetR := finite_coinTossFullNetR
  exact machine_isReplyBounded_of_finite coinTossProtocol WordInterface.empty
    coinTossPartyPort coinTossProtocolNetPort

/-- Every activation of `fcoin.toProtocol` emits a reply word of bounded constant length on both
the party port and `coinTossBackPort`. -/
theorem fcoin_isReplyBounded :
    Machine.IsReplyBounded fcoin.toProtocol WordInterface.empty
      (WordInterface.protocol coinTossPartyPort coinTossBackPort) := by
  let _ : Finite CoinTossOutput := finite_coinTossOutput
  let _ : Finite CoinTossStatus := finite_coinTossStatus
  exact machine_isReplyBounded_of_finite fcoin.toProtocol WordInterface.empty
    coinTossPartyPort coinTossBackPort

/-- `coinTossProtocol` satisfies `Computational.ProtocolCap` unconditionally across all control
ports, adversaries, static corruption sets `C`, and environments `Z`. -/
theorem protocolCap_coinTossProtocol {Q R : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R) :
    Computational.ProtocolCap coinTossPartyPort coinTossProtocolNetPort coinTossProtocol A C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C A Z) C
    coinTossProtocol_isReplyBounded.routeCorrupt

/-- `fcoin.toProtocol` satisfies `Computational.ProtocolCap` unconditionally across all control
ports, simulators, static corruption sets `C`, and environments `Z`. -/
theorem protocolCap_fcoin {Q R : Type}
    (S : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R) :
    Computational.ProtocolCap coinTossPartyPort coinTossBackPort fcoin.toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C fcoin_isReplyBounded.routeCorrupt

/-- Over any finite-reply control port (`Finite R`, including `coinTossRealNetPort`),
`coinTossProtocol` satisfies `Computational.ExecCap` unconditionally across all `A`, `C`, `Z`. -/
theorem execCap_coinTossProtocol_of_finiteControl {Q R : Type} [Finite R] (ctl : WordPort Q R)
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R) :
    Computational.ExecCap coinTossPartyPort coinTossProtocolNetPort ctl coinTossProtocol A C Z :=
  let _ : Finite CoinTossOutput := finite_coinTossOutput
  ⟨Computational.ReplyCap.of_global Z C <|
    machine_isReplyBounded_of_finite _ _ coinTossPartyPort ctl,
    protocolCap_coinTossProtocol A C Z⟩

/-- Over any finite-reply control port (`Finite R`), `fcoin.toProtocol` satisfies
`Computational.ExecCap` unconditionally across all `S`, `C`, `Z`. -/
theorem execCap_fcoin_of_finiteControl {Q R : Type} [Finite R] (ctl : WordPort Q R)
    (S : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R) :
    Computational.ExecCap coinTossPartyPort coinTossBackPort ctl fcoin.toProtocol S C Z :=
  let _ : Finite CoinTossOutput := finite_coinTossOutput
  ⟨Computational.ReplyCap.of_global Z C <|
    machine_isReplyBounded_of_finite _ _ coinTossPartyPort ctl,
    protocolCap_fcoin S C Z⟩

/-! ### `Profile.execCut` concrete witnesses, asymptotic emulation, and `BoundedEmulation` -/

/-- Zero-error `Computational.RuntimeBudget` witness for `coinTossProtocol` into
`coinTossExecCutRuntimeTarget` from `coinTossExecCutRuntimeSource`, pairing any strict-PPT
adversary `A` with `compSim coinTossSim A` across arbitrary control ports `ctl` (`#10521`). -/
theorem coinToss_execCut_concreteWitness {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossExecCutSource ctl).Eligible ctl A) :
    Computational.ConcreteWitness (coinTossExecCutRuntimeSource ctl)
      (coinTossExecCutRuntimeTarget ctl) coinTossProtocol fcoin.toProtocol
      A (compSim coinTossSim A) (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_compSim_coinTossSim ctl hA.1, trivial⟩
    (fun _ _ _ _ _ h =>
      ⟨⟨Computational.adversaryCap_compSim coinTossSim_isReplyBounded h.1.2,
        protocolCap_fcoin _ _ _⟩, h.2⟩)
    (eval_exec_coinToss_compSim_eq A)

/-- Zero-error `Computational.RuntimeBudget` concrete emulation of `fcoin.toProtocol` by
`coinTossProtocol` from `coinTossExecCutRuntimeSource` into `coinTossExecCutRuntimeTarget`
across arbitrary control ports `ctl` (`#10521`). -/
theorem coinToss_execCut_concreteEmulates {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteEmulates (coinTossExecCutRuntimeSource ctl)
      (coinTossExecCutRuntimeTarget ctl) coinTossProtocol fcoin.toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, coinToss_execCut_concreteWitness ctl hA⟩

/-- `Computational.Profile.execCut`-hardened dummy-adversary witness pairing `dummyAdversary`
directly with `coinTossSim` across every static corruption set `C : Finset (Fin 2)` and every
strict-PPT environment on `coinTossRealNetPort` (`#10521`). -/
theorem coinToss_execCut_dummy_witness :
    Computational.Witness coinTossPartyPort coinTossRealNetPort
      (coinTossExecCutSource coinTossRealNetPort) (coinTossExecCutTarget coinTossRealNetPort)
      coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim where
  eligible := ⟨⟨coinTossSimCertificate⟩, trivial⟩
  carry C Z hZ :=
    let _ : Finite CoinTossOutput := finite_coinTossOutput
    let _ : Finite CoinTossFullNetR := finite_coinTossFullNetR
    ⟨hZ.1, execCap_fcoin_of_finiteControl coinTossRealNetPort coinTossSim C Z⟩
  close C Z _ := Computational.Close.of_eval_eq (eval_exec_coinToss_eq C Z)

/-- `Computational.Profile.execCut`-hardened witness pairing any strict-PPT adversary `A` with
`compSim coinTossSim A` across arbitrary control ports `ctl` (`#10521`). -/
theorem coinToss_execCut_witness {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossExecCutSource ctl).Eligible ctl A) :
    Computational.Witness coinTossPartyPort ctl
      (coinTossExecCutSource ctl) (coinTossExecCutTarget ctl)
      coinTossProtocol fcoin.toProtocol A (compSim coinTossSim A) :=
  (coinToss_execCut_concreteWitness ctl hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- `Computational.Profile.execCut`-hardened asymptotic UC emulation of `fcoin.toProtocol` by
`coinTossProtocol` from `coinTossExecCutSource ctl` into `coinTossExecCutTarget ctl`
(`#10521`). -/
theorem coinToss_execCut_emulatesOn {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn coinTossPartyPort ctl
      (coinTossExecCutSource ctl) (coinTossExecCutTarget ctl)
      coinTossProtocol fcoin.toProtocol :=
  (coinToss_execCut_concreteEmulates ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_zero

/-- Full `Computational.BoundedEmulation` of `fcoin.toProtocol` by `coinTossProtocol` over an
arbitrary control port `ctl : WordPort Q R` (`#10521`, static corruption `C : Finset (Fin 2)` in
the pull-based word-port model over ideal `fcom`, zero computational hardness assumptions). -/
theorem coinToss_boundedEmulation {Q R : Type} (ctl : WordPort Q R) :
    Computational.BoundedEmulation coinTossPartyPort ctl
      coinTossProtocolNetPort coinTossBackPort coinTossProtocol fcoin.toProtocol where
  routing := WordPort.computable_partyIndex
    (.ofEquiv CoinTossInput.equivBool .bool CoinTossOutput.equivOptionBool (.option .bool))
  real := coinTossProtocol_isPPT
  ideal := fcoin_isPPT.toProtocol
  emulates := (coinToss_execCut_emulatesOn ctl).mono (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ h => ⟨h.1, trivial, h.2.1⟩) (fun _ _ _ _ _ _ _ h => h)

/-! ### Closed uniform strict-PPT execution laws (`IsPPT encBool`) -/

/-- Under `coinTossExecCutSource ctl` and arbitrary static corruption set `C : Finset (Fin 2)`,
one uniform closed strict-PPT machine realizes the untruncated ideal execution output law of
`fcoin.toProtocol` with `compSim coinTossSim A` (`#10521`). -/
theorem isPPT_ideal_exec_coinToss_execCut {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 CoinTossInput CoinTossOutput Q R}
    (hZ : (coinTossExecCutSource ctl).Tests coinTossPartyPort ctl A C Z) :
    IsPPT encBool fun κ z => exec fcoin.toProtocol (compSim coinTossSim A) C Z κ z :=
  (coinToss_execCut_witness ctl hA).isPPT_ideal_exec rfl
    (fun ht =>
      (Computational.Profile.tests_execCut_iff coinTossPartyPort coinTossBackPort ctl
        fcoin.toProtocol _ C Z).mp ht |>.2)
    (WordPort.computable_partyIndex
      (.ofEquiv CoinTossInput.equivBool .bool CoinTossOutput.equivOptionBool (.option .bool)))
    fcoin_isPPT.toProtocol hZ

/-- Under `coinTossExecCutSource ctl` and arbitrary static corruption set `C : Finset (Fin 2)`,
one uniform closed strict-PPT machine realizes the untruncated real execution output law of
`coinTossProtocol` with `A` (`#10521`). -/
theorem isPPT_real_exec_coinToss_execCut {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 CoinTossInput CoinTossOutput Q R}
    (hZ : (coinTossExecCutSource ctl).Tests coinTossPartyPort ctl A C Z) :
    IsPPT encBool fun κ z => exec coinTossProtocol A C Z κ z :=
  (isPPT_ideal_exec_coinToss_execCut ctl hA C hZ).congr fun κ z =>
    (eval_exec_coinToss_compSim_eq A C Z κ z).symm

end Cslib.Crypto.Protocols.UC

end
