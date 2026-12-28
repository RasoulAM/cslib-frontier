/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.ExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Behavioral, invariant, simulation, and codec tests for `UCAuthChannel`

Strict `module`-mode client exercising `UCAuthChannel` (`Defs.lean`, `Handlers.lean`, `Ports.lean`,
`Invariant.lean`, `Security.lean`) on the bounded-length domain
`fun κ w => decide (w.length ≤ κ)`:
* full honest (`C = ∅`) end-to-end delivery through `authChanSend`, `authChanStep`,
  `AuthChanState.clean`, and `AuthChanState.output`, plus rejection/no-op boundary cases (duplicate
  send, out-of-domain send, pre-release delivery, forged signature rejection, post-accept delivery);
* corrupted receiver (`C = {1}`), corrupted sender (`C = {0}` with adversary key registration via
  `fauth D.key` and `authChanFlush`), and both-corrupted (`C = {0, 1}`) transitions;
* pure simulator steps (`authChanObserve`, `authChanFlush`, `authIdealNet`) matching the protocol
  trace;
* concrete `authReal` simulation correspondence and `authIdealNet` `fauth` flush behavior across
  honest delivery, corrupted-sender forgery, and out-of-domain state normalization;
* concrete end-to-end UC execution equivalence (`eval_exec_authChannel_eq`) on explicit
  adversary-scheduling environments for both honest delivery (probability `1` of outputting `true`)
  and unsigned forgery rejection (probability `1` of outputting `false`);
* concrete wire-port encoding/decoding round-trips and non-codeword recovery (`authWirePort`,
  `authChanRawPort`, `authChanSubPort`, `authChannelRealNetPort`) plus state codec layout, total
  non-codeword decoding, and length (`encAuthChanState`, `authChanStateDecoder`,
  `authChanSimStateDecoder`);
* concrete UC security bounds (`authChannel_realizesWithin`,
  `authChannel_compose_indistinguishableWithin`), `D.sig`/`D.key` domain boundaries, and
  sender-corruption unforgeability separations (`authHonestDeliverEnv`, `authForgeEnv`);
* uniform strict-PPT domain-efficiency witnesses and boundary failures
  (`AuthChanDomains.Efficient`) and computational UC emulation
  (`authChannel_emulatesOn_admissible`, `authChannelWitness`, `authChannelDummyWitness`,
  `authChannelSource_eligible_dummy`, backed transitively by `isPPT_authChannelSim` and
  `isPPT_compSim_authChannelSim`) across all four static corruption sets `∅`, `{0}`, `{1}`, and
  `{0, 1}`;
* `Computational.Profile.execCut` target hardening (`UCAuthChannel/ExecCut.lean` and
  `Functionality/Channel/ExecCut.lean`, `#10521`): every public profile, request-cost bound,
  `ProtocolCap`/`ExecCap` theorem (including minimal `D.msg`-only and unbounded-length-domain
  calls), closed `IsPPT` ideal/real output laws (including on a non-steady stateful
  `AdversaryRequestCostBounded` adversary `saveWireAdv` separated from
  `SteadyAdversaryAdmissible`), asymptotic and concrete (`PPTEnvBudget` and `RuntimeBudget`) dummy
  and admissible witnesses into `authChannelExecCutTarget`, and the echo-doubling separation between
  uncapped `authChannelSource`/`authChannelTarget` and hardened
  `authChannelExecCutSource`/`authChannelExecCutTarget`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAuthChannel

open Cslib Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-! ### Protocol and simulator traces at `κ = 1` -/

/-- No corruption: full delivery from the sender's input through key registration, signing, wire
delivery, and `fsig` verification to the receiver's output. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let sent := authChanSend D 1 (.send [true])
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let accepted := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)] onWire
    sent =
        ({ reg := { secParam := 1 }, pending := some [true] },
         { signerCorrupt := false, keyGenPending := true }) ∧
      onWire =
        ({ reg := { secParam := 1, slot := { msg := some [true] } }, pending := some [true],
           keyed := true, wire := some ([true], [false]) },
         { signerCorrupt := false, vk := some [true], sigOut := some [false],
           signedPairs := [([false], [true])] }) ∧
      (authChanStep D 1 ∅ (.inl (.inr .read)) onWire).1 =
        .inl (.inr (some ([true], [false]))) ∧
      accepted =
        ({ reg := { secParam := 1, slot := { msg := some [true], released := true } },
           pending := some [true], keyed := true, wire := some ([true], [false]),
           latched := some [true] },
         { signerCorrupt := false, vk := some [true], sigOut := some [false],
           verifyOut := some true, signedPairs := [([false], [true])] }) ∧
      (onWire.1.clean D 1).output .recv = none ∧
      (accepted.1.clean D 1).output .recv = some [true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No corruption rejection cases: duplicate send, out-of-domain send, pre-registration and
pre-release delivery, forged message with adversary `deliverVerify true`, and post-accept
delivery. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let sent := authChanSend D 1 (.send [true]) init
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let accepted := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)] onWire
    let forged := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [false] [false])),
      .inr (.inr (.deliverVerify true)), .inl (.inr .tickReceiver)] onWire
    authChanSend D 1 (.send [false]) sent = sent ∧
      authChanSend D 1 (.send [true, true]) init = init ∧
      run [.inl (.inr (.deliver [true] [false]))] init = init ∧
      run [.inl (.inr (.deliver [true] [false]))] onWire = onWire ∧
      (forged.1.latched, forged.1.candidate, forged.2.verifyOut) = (none, none, some false) ∧
      run [.inl (.inr (.deliver [false] [false])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)] accepted = accepted :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Corrupted receiver (`C = {1}`): the sender still reaches the wire while receiver steps are
ignored even after key release. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (C : Finset (Fin 2))
        (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 C a s).2) s
    let sent := authChanSend D 1 (.send [true])
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let toWire : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)]
    let released := run {1} (toWire ++ [.inl (.inl (.inr .release))]) sent
    run {1} toWire sent = run ∅ toWire sent ∧
      run {1} [.inl (.inr (.deliver [true] [false])), .inl (.inr .tickReceiver)] released =
        released :=
  ⟨rfl, rfl⟩

/-- Corrupted sender (`C = {0}`): adversary registers `[true]` on `fauth D.key`, releases it, and
delivers `([false], [true])`; the honest receiver outputs `[false]` and `authChanFlush` submits and
releases `[false]`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let s := List.foldl (fun s a => (authChanStep D 1 {0} a s).2)
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
      [.inl (.inl (.inl (0, .send [true]))), .inl (.inl (.inr .release)),
        .inl (.inr (.deliver [false] [true])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)]
    (s.1.clean D 1).output .recv = some [false] ∧
      authChanFlush {0} s = [.inl (0, .send [false]), .inr .release] :=
  ⟨rfl, rfl⟩

/-- Both parties corrupted (`C = {0, 1}`): wire queries leave the protocol, `fsig`, and ideal
`fauth` states unchanged. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
    let f0 : AuthState := { secParam := 1 }
    List.foldl (fun st a => (authChanStep D 1 {0, 1} a st).2) init
        [.inl (.inr .tickSender), .inl (.inr (.deliver [true] [false])),
          .inl (.inr .tickReceiver)] = init ∧
      authIdealNet D 1 {0, 1} (.inl (.inr .tickSender)) (init, f0) =
        (.inl (.inr none), (init, f0)) :=
  ⟨rfl, rfl⟩

/-- Simulator pure helpers (`authChanObserve`, `authChanFlush`) and `authIdealNet` on an honest
run: `authIdealNet` releases `fauth` once the receiver's copy latches the message. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let corrupt : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
    let sent := authChanSend D 1 (.send [true]) init
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let preTick := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false))] onWire
    let idealAfter := (authIdealNet D 1 ∅ (.inl (.inr .tickReceiver))
      (preTick, { secParam := 1, slot := { msg := some [true] } })).2
    authChanObserve D 1 ∅ (some [true]) init = sent ∧
      authChanObserve D 1 ∅ none sent = sent ∧
      authChanObserve D 1 {0} (some [true]) corrupt = corrupt ∧
      authChanFlush ∅ onWire = [] ∧
      authChanFlush ∅ idealAfter.1 = [.inr .release] ∧
      idealAfter.2 = { secParam := 1, slot := { msg := some [true], released := true } } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Normal form `AuthChanState.clean` normalizes `secParam` and drops out-of-domain fields. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let bad : AuthChanState :=
      { reg := { secParam := 7, slot := { msg := some [true, true] } },
        pending := some [true, false], keyed := true, wire := some ([true], [true, true]),
        candidate := some [true, false], latched := some [false] }
    bad.clean D 1 = { reg := { secParam := 1 }, keyed := true, latched := some [false] } :=
  rfl

/-! ### Word-port and state-codec round-trips -/

/-- `authWirePort` query/reply bit layouts, exact round-trips on all constructors, and total
decoding on concrete non-codeword bitstrings. -/
example :
    authWirePort.query .read = [false] ∧
      authWirePort.query (.deliver [true] [false]) = [true, false, true, true, false, false] ∧
      authWirePort.query .tickSender = [true, true, false] ∧
      authWirePort.query .tickReceiver = [true, true, true] ∧
      authWirePort.queryDecoder.decode [false] = .read ∧
      authWirePort.queryDecoder.decode [true, false, true, true, false, false] =
        .deliver [true] [false] ∧
      authWirePort.queryDecoder.decode [true, true, false] = .tickSender ∧
      authWirePort.queryDecoder.decode [true, true, true] = .tickReceiver ∧
      authWirePort.queryDecoder.decode [] = .read ∧
      authWirePort.queryDecoder.decode [true] = .deliver [] [] ∧
      authWirePort.queryDecoder.decode [true, true] = .tickSender ∧
      authWirePort.reply none = [] ∧
      authWirePort.reply (some ([true], [false])) = [true, true, true, false, false] ∧
      authWirePort.replyDecoder.decode [] = none ∧
      authWirePort.replyDecoder.decode [true, true, true, false, false] =
        some ([true], [false]) ∧
      authWirePort.replyDecoder.decode [false] = some ([], []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Composite word ports (`authChanRawPort`, `authChanSubPort`, `authChannelRealNetPort`) preserve
exact bit layouts and total decoding on routed codewords and truncated non-codewords. -/
example :
    authChanRawPort.query (.inr .tickSender) = [true, true, true, false] ∧
      authChanRawPort.queryDecoder.decode [true, true, true, false] = .inr .tickSender ∧
      authChanRawPort.queryDecoder.decode [] = .inl (.inl (0, .recv)) ∧
      authChanSubPort.query (.inl (.inr .tickSender)) = [false, true, true, true, false] ∧
      authChanSubPort.queryDecoder.decode [false, true, true, true, false] =
        .inl (.inr .tickSender) ∧
      authChanSubPort.queryDecoder.decode [true] = .inr (.inl (0, .keyGen)) ∧
      authChannelRealNetPort.query (.inr (.inl (.inr .tickSender))) =
        [true, false, true, true, true, false] ∧
      authChannelRealNetPort.queryDecoder.decode [true, false, true, true, true, false] =
        .inr (.inl (.inr .tickSender)) ∧
      authChannelRealNetPort.reply (.inr (.inl (.inr (some ([true], [false]))))) =
        [true, false, true, true, true, true, false, false] ∧
      authChannelRealNetPort.replyDecoder.decode
          [true, false, true, true, true, true, false, false] =
        .inr (.inl (.inr (some ([true], [false])))) ∧
      authChannelRealNetPort.replyDecoder.decode [false, false] = .inl (some []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `encAuthChanState` literal codeword, total non-codeword decoding, exact encoded length `49`,
and `AuthChanState` decoding round-trip on a non-empty state. -/
example :
    let s0 : AuthChanState := { reg := { secParam := 0 } }
    let bits0 : List Bool :=
      [true, false, true, false, true, false, false, false, true, false, false, false, false]
    let st : AuthChanState :=
      { reg := { secParam := 2, slot := { msg := some [true], released := true } },
        pending := some [true], keyed := true, wire := some ([true], [false]),
        candidate := some [false], latched := some [true] }
    encAuthChanState s0 = bits0 ∧
      authChanStateDecoder.decode bits0 = s0 ∧
      authChanStateDecoder.decode [] = s0 ∧
      authChanStateDecoder.decode [true] = s0 ∧
      authChanStateDecoder.decode [false, true, false, false] =
        { reg := { secParam := 0 }, pending := some [] } ∧
      authChanStateDecoder.decode (encAuthChanState st) = st ∧
      (encAuthChanState st).length = 49 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `authChanSimStateDecoder` decodes truncated non-codeword bitstrings to the default simulator
state. -/
example :
    let expected : AuthChanSimState := ({ reg := { secParam := 0 } }, { signerCorrupt := false })
    authChanSimStateDecoder.decode [] = expected ∧
      authChanSimStateDecoder.decode [true] = expected := by
  simp only [authChanSimStateDecoder, sigStateDecoder, Decoder.pair, Decoder.map, Decoder.list,
    frames_nil, Cslib.Encoding.undelimit_nil, Cslib.Encoding.undelimit_true_nil,
    Cslib.Encoding.dropDelimited_nil, Cslib.Encoding.dropDelimited_true_nil]
  exact ⟨rfl, rfl⟩

/-! ### Simulation invariant, domain closure, and end-to-end UC execution equivalence -/

/-- Replay ideal-execution invariant preservation and `authReal` correspondence across a list of
adversary network queries. -/
private theorem authIdealNet_foldl_spec (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (l : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
    (x : AuthChanSimState × AuthState) (hx : AuthChanInv D κ C x) :
    AuthChanInv D κ C (l.foldl (fun s a => (authIdealNet D κ C a s).2) x) ∧
      authReal D κ C (l.foldl (fun s a => (authIdealNet D κ C a s).2) x) =
        l.foldl (fun s a => (authChanStep D κ C a s).2) (authReal D κ C x) := by
  induction l generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons a rest ih =>
    obtain ⟨hinv, hstep⟩ := authIdealNet_spec a hx
    obtain ⟨hinv', hreal'⟩ := ih _ hinv
    exact ⟨hinv', hreal'.trans
      (congrArg (List.foldl (fun s b => (authChanStep D κ C b s).2) · rest)
        (congrArg Prod.snd hstep.symm))⟩

/-- Honest-execution `authReal` correspondence and domain normalization: starting from
`authChanInv_init`, submitting `[true]` at `fauth` and advancing `authIdealNet` through key
generation, signing, release, verification, and receiver tick matches the protocol trace at
`authReal` (`some [true]`), flushes release to `fauth` on `tickReceiver`, and normalizes malformed
out-of-domain words via `authChanObserve` to `{ reg := { secParam := 1 } }`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let x₀ : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1 } }, { signerCorrupt := false }), { secParam := 1 })
    let x₁ : AuthChanSimState × AuthState := (x₀.1, (AuthState.input D.msg 0 (.send [true]) x₀.2).2)
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender),
        .inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
        .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)]
    let xFinal := qs.foldl (fun x a => (authIdealNet D 1 ∅ a x).2) x₁
    let xPreAccept : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1, slot := { msg := some [true], released := true } },
          pending := some [true], keyed := true, wire := some ([true], [false]),
          candidate := some [true] },
        { signerCorrupt := false, vk := some [true], sigOut := some [false],
          verifyOut := some true, signedPairs := [([false], [true])] }),
       { secParam := 1, slot := { msg := some [true] } })
    let bad : AuthChanState :=
      { reg := { secParam := 0, slot := { msg := some [true, false] } },
        pending := some [true, false], candidate := some [true, false] }
    (authReal D 1 ∅ xFinal).1.output .recv = some [true] ∧
      (authIdealNet D 1 ∅ (.inl (.inr .tickReceiver)) xPreAccept).2.2.slot.read = some [true] ∧
      (authChanObserve D 1 ∅ none (bad, { signerCorrupt := false })).1 =
        { reg := { secParam := 1 } } := by
  intro lenDom D x₀ x₁ qs xFinal xPreAccept bad
  have hx₀ : AuthChanInv D 1 ∅ x₀ := authChanInv_init
  have hx₁ : AuthChanInv D 1 ∅ x₁ := (authReal_sender (by decide) hx₀ (.send [true])).2.1
  obtain ⟨-, hreal⟩ := authIdealNet_foldl_spec D 1 ∅ qs x₁ hx₁
  exact ⟨(congrArg (fun s => s.1.output .recv) hreal).trans rfl, rfl, rfl⟩

/-- Corrupted-sender (`C = {0}`) ideal-run `authReal` correspondence: the adversary registers
`[true]`, releases it, and delivers forged message `[false]`; `authReal` agrees with the honest
receiver output `[false]`, and `authIdealNet` flushes the forged word and release to `fauth` on
`tickReceiver`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let x₀ : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1 } }, { signerCorrupt := true }), { secParam := 1 })
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inl (.inl (.inl (0, .send [true]))), .inl (.inl (.inr .release)),
        .inl (.inr (.deliver [false] [true])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)]
    let xFinal := qs.foldl (fun x a => (authIdealNet D 1 {0} a x).2) x₀
    let xPreAccept : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1, slot := { msg := some [true], released := true } },
          candidate := some [false] },
        { signerCorrupt := true, verifyOut := some true }),
       { secParam := 1 })
    (authReal D 1 {0} xFinal).1.output .recv = some [false] ∧
      (authIdealNet D 1 {0} (.inl (.inr .tickReceiver)) xPreAccept).2.2.slot.read =
        some [false] := by
  intro lenDom D x₀ qs xFinal xPreAccept
  obtain ⟨-, hreal⟩ := authIdealNet_foldl_spec D 1 {0} qs x₀ authChanInv_init
  exact ⟨(congrArg (fun s => s.1.output .recv) hreal).trans rfl, rfl⟩

/-- Replay a finite list of adversary-scheduled network queries in a UC execution environment. -/
private def runAuthNetActs :
    List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) →
      ProbOracleComp (execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) Unit
  | [] => pure ()
  | a :: rest => do
    let _ ← queryAdv (.inr a)
    runAuthNetActs rest

/-- Closed evaluation of `runAuthNetActs` against `authRealMachine` folds `authChanStep`. -/
private theorem closeEval_runAuthNetActs (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (acts : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)) (st : AuthChanState × SigState) :
    Machine.closeEval ((authRealMachine D κ C).runFrom (runAuthNetActs acts) st) =
      PMF.pure ((), acts.foldl (fun s a => (authChanStep D κ C a s).2) st) := by
  induction acts generalizing st with
  | nil =>
    dsimp only [runAuthNetActs, List.foldl]
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  | cons a rest ih =>
    dsimp only [runAuthNetActs, List.foldl, queryAdv]
    have hstep : ((authRealMachine D κ C).handle (.inr (.inr a))).run st =
        pure ((Sum.inr (authChanStep D κ C a st).1 : AuthChanRealR),
          (authChanStep D κ C a st).2) := by
      rcases st with ⟨p, e⟩
      exact authRealMachine_handle_net D κ C a p e
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hstep,
      Machine.closeEval_pure, PMF.pure_bind]
    exact ih _

/-- A concrete UC environment: party `0` sends `z`, the adversary executes `acts`, party `1` is
polled via `.recv`, and the environment outputs whether party `1` returned `some z`. -/
private def authTestEnv (acts : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)) :
    Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR := fun _ z => do
  let _ ← queryParty 0 (.send z)
  runAuthNetActs acts
  let o ← queryParty 1 .recv
  return o == some z

/-- Exact closed output distribution of `authTestEnv acts` against `authRealMachine` for honest
parties `0` and `1`. -/
private theorem eval_exec_authTestEnv (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (acts : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)) (z : List Bool) :
    (exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) C
        (authTestEnv acts) κ z).eval =
      PMF.pure (((acts.foldl (fun s a => (authChanStep D κ C a s).2)
        (authChanSend D κ (.send z)
          ({ reg := { secParam := κ } }, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }))).1.clean
            D κ).output .recv == some z) := by
  rw [exec_dummyAdversary]
  change Machine.closeEval ((authRealMachine D κ C).link (authTestEnv acts κ z)) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  erw [authRealMachine_init, PMF.pure_bind]
  dsimp only [authTestEnv, queryParty]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    authRealMachine_handle_sender D κ C h0, Machine.closeEval_pure, PMF.pure_bind,
    Machine.runFrom_bind, Machine.closeEval_bind, closeEval_runAuthNetActs, PMF.pure_bind]
  set s₁ := acts.foldl (fun s a => (authChanStep D κ C a s).2)
    (authChanSend D κ (.send z)
      ({ reg := { secParam := κ } }, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }))
  have hrecv : ((authRealMachine D κ C).handle (.inl (1, .recv))).run s₁ =
      pure ((s₁.1.clean D κ).output .recv, (s₁.1.clean D κ, s₁.2)) := by
    rcases s₁ with ⟨p₁, e₁⟩
    exact authRealMachine_handle_receiver D κ C h1 .recv p₁ e₁
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hrecv,
    Machine.closeEval_pure, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]

/-- End-to-end UC execution equivalence (`eval_exec_authChannel_eq`):
1. Under the honest delivery schedule, both the real protocol and `(fauth D.msg, authChannelSim D)`
   output `true` with probability `1` when party `0` sends `[true]`.
2. When the adversary delivers an unsigned forgery `[false]` and proposes `deliverVerify true`,
   both the real and ideal executions reject it and output `false` with probability `1`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let honestActs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender),
        .inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
        .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)]
    let forgedActs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender),
        .inl (.inl (.inr .release)), .inl (.inr (.deliver [false] [false])),
        .inr (.inr (.deliverVerify true)), .inl (.inr .tickReceiver)]
    ((exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
        (authTestEnv honestActs) 1 [true]).eval = PMF.pure true ∧
      (exec (fauth D.msg).toProtocol (authChannelSim D) ∅
        (authTestEnv honestActs) 1 [true]).eval = PMF.pure true) ∧
      ((exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
          (authTestEnv forgedActs) 1 [true]).eval = PMF.pure false ∧
        (exec (fauth D.msg).toProtocol (authChannelSim D) ∅
          (authTestEnv forgedActs) 1 [true]).eval = PMF.pure false) := by
  intro lenDom D honestActs forgedActs
  have h1 : (exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
      (authTestEnv honestActs) 1 [true]).eval = PMF.pure true :=
    (eval_exec_authTestEnv D 1 ∅ (by decide) (by decide) honestActs [true]).trans rfl
  have h2 : (exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
      (authTestEnv forgedActs) 1 [true]).eval = PMF.pure false :=
    (eval_exec_authTestEnv D 1 ∅ (by decide) (by decide) forgedActs [true]).trans rfl
  exact ⟨⟨h1, (eval_exec_authChannel_eq D ∅ _ 1 [true]).symm.trans h1⟩,
    ⟨h2, (eval_exec_authChannel_eq D ∅ _ 1 [true]).symm.trans h2⟩⟩

section ConcreteBounds

open Cslib.Crypto
open scoped NNReal

-- Realization and polynomial simulator call overhead check (`pS.eval 1 ≤ 11`, advantage `0`).
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let A := dummyAdversary 2 AuthChanRealQ AuthChanRealR
    let env := authHonestDeliverEnv [true] [false] [true] false
    ∃ S pS, S.PolyBounded pS ∧ pS.eval 1 ≤ 11 ∧
      advantage (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        A S ∅ env 1 [] = 0 := by
  intro lenDom D A env
  obtain ⟨S, pS, hSB, hSP, hAdv⟩ := authChannel_realizesWithin D _ _ A 1
    (dummyAdversary_polyBounded 2 AuthChanRealQ AuthChanRealR)
  have hZ : env.PolyBounded (Polynomial.C 10) := fun κ z => by
    simpa [env, ucWithinCalls] using
      authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false κ z
  have hP1 : pS.eval 1 ≤ 11 := by
    have h := hSP 1
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat] using h
  exact ⟨S, pS, hSB, hP1, nonpos_iff_eq_zero.mp (hAdv ∅ env (Polynomial.C 10) hZ 1 [])⟩

-- Budget arithmetic and modular composition check for `authChannel_compose_indistinguishableWithin`
-- instantiated on self-realizing `fsig.toProtocol` (`ucCompSimBound 3 2 = 11`,
-- `ucAbsorbBound 10 2 = 43`, `43 / 100 < 1`).
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let S_Sig := dummyAdversary 2 (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)
    let εSig : ℕ → ℕ → ℝ≥0 := fun _ q => (q : ℝ≥0) / 100
    ucCompSimBound 3 2 = 11 ∧
      ucAbsorbBound 10 2 = 43 ∧
      εSig 1 (ucAbsorbBound 10 2) < 1 ∧
      (compSim (authChannelSim D) (hybridSim S_Sig) 1 ∅).IsBounded 11 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true] false
              aux := [] } 1).advantage
          (ucGame (fauth D.msg).toProtocol (compSim (authChannelSim D) (hybridSim S_Sig))
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true] false
              aux := [] } 1) ≤
        εSig 1 (ucAbsorbBound 10 2) := by
  intro lenDom D S_Sig εSig
  have hSSig : ∀ (κ : ℕ) (C : Finset (Fin 2)), (S_Sig κ C).IsBounded ((fun _ => 1) κ) :=
    fun κ C => by
      simpa [S_Sig] using dummyAdversary_polyBounded 2
        (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR) κ C
  have hSig :
      Game.IndistinguishableWithin (ucDummyGame fsig.toProtocol)
        (ucGame fsig.toProtocol S_Sig) ucWithinCalls εSig := by
    intro κ qZ test _
    change (ucDummyGame fsig.toProtocol test κ).advantage
        (ucDummyGame fsig.toProtocol test κ) ≤ εSig κ qZ
    rw [Game.advantage_self]
    exact zero_le
  obtain ⟨hCompB, hCompInd⟩ := authChannel_compose_indistinguishableWithin D fsig.toProtocol S_Sig
    hSSig hSig ucWithinCalls (fun _ q => q) (fun _ _ _ h => h)
  refine ⟨rfl, rfl, ?_, hCompB 1 ∅, ?_⟩
  · simp [εSig, ucAbsorbBound]
    norm_num
  · exact hCompInd 1 10
      { corrupted := ∅
        env := authHonestDeliverEnv [true] [false] [true] false
        aux := [] }
      (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false 1 [])

-- Honest completeness holds even when `D.sig 1 σ = false` (`σ = [true, false]`), while an
-- out-of-domain key (`pk = [true, false]`) or rejected ideal domain (`dom'`) gives `0` and breaks
-- `IndistinguishableWithin` at `3 / 4 < 1`.
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let dom' : ℕ → List Bool → Bool := fun _ w => decide (w.length = 0)
    let ε : ℕ → ℕ → ℝ≥0 := fun _ q => if q ≤ 10 then (3 : ℝ≥0) / 4 else 1
    D.sig 1 [true, false] = false ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := ∅
          env := authHonestDeliverEnv [true] [false] [true, false] false
          aux := [] } 1).succProbability = 1 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := {(0 : Fin 2)}
          env := authHonestDeliverEnv [true] [true, false] [true, false] false
          aux := [] } 1).succProbability = 0 ∧
      (ucGame (fauth dom').toProtocol (authChannelSim D)
        { corrupted := {(0 : Fin 2)}
          env := authHonestDeliverEnv [true] [false] [true] false
          aux := [] } 1).succProbability = 0 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true, false] false
              aux := [] } 1).advantage
          (ucGame (fauth dom').toProtocol (authChannelSim D)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true, false] false
              aux := [] } 1) = 1 ∧
      ε 1 10 < 1 ∧
      ¬Game.IndistinguishableWithin
          (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
          (ucGame (fauth dom').toProtocol (authChannelSim D)) ucWithinCalls ε := by
  intro lenDom D dom' ε
  have hOk := succProbability_authChannel_honestDeliver_eq_one D 1 ∅ (by decide) (by decide)
    [true] [false] [true, false] false (by decide) (by decide) []
  have hBadKey := succProbability_authChannel_honestDeliver_invalidKey_eq_zero D 1 {(0 : Fin 2)}
    [true] [true, false] [true, false] false (by decide) []
  have hIdeal := succProbability_fauth_honestDeliver_eq_zero dom' 1 {(0 : Fin 2)}
    (authChannelSim D) [true] [false] [true] false (by decide) []
  have hAdv := advantage_authChannel_domainMismatch_eq_one D dom' 1 ∅ (by decide) (by decide)
    (authChannelSim D) [true] [false] [true, false] false (by decide) (by decide) (by decide) []
  have hEps : ε 1 10 < 1 := by
    simp [ε]
    norm_num
  have hNot : ¬Game.IndistinguishableWithin
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
      (ucGame (fauth dom').toProtocol (authChannelSim D)) ucWithinCalls ε := by
    refine Game.IndistinguishableWithin.not_of_lt 1 10
      ⟨∅, authHonestDeliverEnv [true] [false] [true, false] false, []⟩
      (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true, false] false 1 []) ?_
    simpa [hAdv] using hEps
  exact ⟨rfl, hOk, hBadKey, hIdeal, hAdv, hEps, hNot⟩

-- Corruption boundary separation via `authForgeEnv`: honest sender `0 ∉ C` gives `0` even for
-- out-of-domain `(m₀, m, pk)`, while corrupted sender `0 ∈ C` (`C = {0}`) with valid `(m, pk)`
-- gives `succProbability = 1`.
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    ucWithinCalls 1 9
      { corrupted := ∅
        env := authForgeEnv [true, false] [true, false] [true, false] [true]
        aux := [] } ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := ∅
          env := authForgeEnv [true, false] [true, false] [true, false] [true]
          aux := [] } 1).succProbability = 0 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := {(0 : Fin 2)}
          env := authForgeEnv [true] [false] [false] [true]
          aux := [] } 1).succProbability = 1 := by
  intro lenDom D
  have hCalls := authForgeEnv_withinCalls ∅ [true, false] [true, false] [true, false] [true] 1 []
  have hHonest := succProbability_authChannel_forge_honestSender_eq_zero D 1 ∅
    (by decide) (by decide) [true, false] [true, false] [true, false] [true] []
  have hCorrupt := succProbability_authChannel_forge_corruptSender_eq_one D 1 {(0 : Fin 2)}
    (by decide) (by decide) [true] [false] [false] [true] (by decide) (by decide) []
  exact ⟨hCalls, hHonest, hCorrupt⟩

end ConcreteBounds

section ComputationalEmulation

open Cslib.Crypto Cslib.Probability

-- Boundary failure: unrestricted accept-all domain violates `AuthChanDomains.Efficient` because
-- `dom_length` rejects arbitrarily long words at `κ = 0`.
example :
    ¬ ({ msg := fun _ _ => true, key := fun _ _ => true, sig := fun _ _ => true } :
        AuthChanDomains).Efficient := by
  rintro ⟨_, _, _, ⟨ℓ, hℓ⟩⟩
  have h := hℓ 0 (List.replicate (ℓ.eval 0 + 1) false) (.inl rfl)
  simp only [List.length_replicate] at h
  omega

-- Passing `AuthChanDomains.Efficient` witness (`lenDom κ w := decide (w.length ≤ κ)`) and
-- `module`-mode usability of `authChannel_emulatesOn_admissible`, `authChannelWitness`,
-- `authChannelDummyWitness`, and `authChannelSource_eligible_dummy`.
example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let Z₀ : Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR :=
      fun _ _ => pure true
    D.Efficient ∧
      Computational.EmulatesOn authPartyPort control (authChannelSource control)
          (authChannelTarget Q R) (compose (authChannelProtocol D) fsig.toProtocol)
          (fauth D.msg).toProtocol ∧
        (authChannelTarget AuthChanRealQ AuthChanRealR).Eligible authChannelRealNetPort
            (authChannelSim D) ∧
          (authChannelTarget AuthChanRealQ AuthChanRealR).Eligible authChannelRealNetPort
            (compSim (authChannelSim D) (dummyAdversary 2 AuthChanRealQ AuthChanRealR)) ∧
          (authChannelTarget AuthChanRealQ AuthChanRealR).Tests authPartyPort
            authChannelRealNetPort (authChannelSim D) C Z₀ ∧
          Game.Indistinguishable
            (Computational.sampled
              (exec (compose (authChannelProtocol D) fsig.toProtocol)
                (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z₀))
            (Computational.sampled
              (exec (fauth D.msg).toProtocol (authChannelSim D) C Z₀))
            (IsPPTOn encUnary encBits) ∧
          Game.Indistinguishable
            (Computational.sampled
              (exec (compose (authChannelProtocol D) fsig.toProtocol)
                (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z₀))
            (Computational.sampled
              (exec (fauth D.msg).toProtocol
                (compSim (authChannelSim D)
                  (dummyAdversary 2 AuthChanRealQ AuthChanRealR)) C Z₀))
            (IsPPTOn encUnary encBits) := by
  intro lenDom D Z₀
  have hDom : ComputableInPolyTime (fun x : ℕ × List Bool => lenDom x.1 x.2)
      (encProd encUnary encBits) encBool := by
    realize_ppt [lenDom]
  have hD : D.Efficient :=
    ⟨hDom, hDom, hDom, ⟨Polynomial.X, fun κ w hw => by
      rcases hw with h | h | h <;> simp only [D, lenDom, decide_eq_true_eq] at h <;>
        simpa only [Polynomial.eval_X] using h⟩⟩
  have hZ₀ : Z₀.IsPPT authPartyPort authChannelRealNetPort :=
    (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool)
      true).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have wA := authChannelWitness D hD authChannelRealNetPort
    (dummyAdversary 2 AuthChanRealQ AuthChanRealR) authChannelSource_eligible_dummy
  have wD := authChannelDummyWitness D hD
  have hDummy : (authChannelSource authChannelRealNetPort).Tests authPartyPort
      authChannelRealNetPort (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z₀ :=
    ⟨hZ₀, trivial⟩
  exact ⟨hD, authChannel_emulatesOn_admissible D hD control, wD.eligible, wA.eligible,
    wD.carry C Z₀ hDummy, wD.close C Z₀ hDummy, wA.close C Z₀ hDummy⟩

end ComputationalEmulation

section ExecCut

open Cslib.Crypto Cslib.Probability
open scoped NNReal

private abbrev bitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder .bits .bits

private abbrev authIdealQ : Type := RoutedNetQ 2 AuthInput AuthBackdoor
private abbrev authIdealR : Type := RoutedNetR (List Bool) (Option (List Bool))

/-- Stateless, zero-network-query adversary doubling every incoming bit string `w ↦ w ++ w`. -/
private def doubleAdv (NQ NR : Type) : Adversary 2 (List Bool) (List Bool) NQ NR :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun w _ => pure (w ++ w, ()) }

private theorem doubleAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    (doubleAdv NQ NR).IsPPT net bitsPort := by
  let codec : WordCodec Unit := WordCodec.ofDecoder Decoder.unit
  let iE := WordInterface.net bitsPort
  have hbody : IsOraclePPTOn (Operation := (WordInterface.net net).Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
        pure (x.2.1.2 ++ x.2.1.2, [])) :=
    (show ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool => (x.2.1.2 ++ x.2.1.2, []))
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) by
      unfold encHandlerCall
      realize_ppt).isOraclePPTOn
  refine ⟨{
    codec := fun _ _ => codec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (codec.enc ())).isPPTOn
    handle := hbody.of_eq fun x => by
      dsimp only [wordHandle, doubleAdv, StateT.run, codec, WordCodec.ofDecoder,
        bitsPort, WordPort.ofDecoder]
      rw [ProbOracleComp.lowerWith_pure, map_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
    growth := fun _ _ => 0
    growth_poly := .const 0
    preserve := fun _ _ _ _ hres => by
      dsimp only [wordHandle] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact Nat.le_add_right _ _ }⟩

private theorem doubleAdv_steady {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net bitsPort (doubleAdv NQ NR) where
  steady := by
    obtain ⟨c⟩ := doubleAdv_isPPT net
    exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton Unit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩

/-- Strict-PPT environment iterating `κ + 1` sequential `queryAdv` calls starting from `[true]`. -/
private def iterEchoEnv :
    Environment 2 AuthInput (List Bool) (List Bool) (List Bool) :=
  fun κ _ => (fun _ => true) <$>
    OracleComp.iterate (κ + 1) (fun w => ProbOracleComp.query
      (spec := execSpec 2 AuthInput (List Bool) (List Bool) (List Bool)) (Sum.inr w)) [true]

private theorem iterEchoEnv_isPPT : iterEchoEnv.IsPPT authPartyPort bitsPort := by
  let iE := WordInterface.exec authPartyPort bitsPort
  have hrc : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + 1) encEnvParam encUnary := by
    realize_ppt
  have hq0 := iE.isOraclePPTOn_lowerWith_query
    (query := fun pair : EnvParam × List Bool => Sum.inr pair.2)
    (limit := fun pair => pair.1.replyBound)
    (.const (Sum.inr () : iE.Channel))
    (.snd encEnvParam encBits)
    (hrc.comp (.fst encEnvParam encBits))
  have hloop : IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
      OracleComp.iterate (e.secParam + 1)
        (fun w => ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := execSpec 2 AuthInput (List Bool) (List Bool) (List Bool))
            (Sum.inr w))) [true] := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth hcnt (.const [true])
      (hq0.of_eq fun _ => rfl)
      (by simpa only [encUnary_apply, List.length_replicate] using hrc.polyBounded_length)
      fun e _ _ hnext => ?_
    obtain ⟨u, hu, rfl⟩ := iE.exists_word_of_mem_support_lowerWith_query e.replyBound _ hnext
    exact hu.trans (Nat.le_add_left _ _)
  refine (hloop.map (.const true)).of_eq fun e => ?_
  rw [iterEchoEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  rfl

private theorem repliesFitOn_query_inv {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle (ProbOracleComp.query q >>= cont) s0 s) :
    ∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
      (iE.reply q x.1.1).length ≤ L ∧
        RepliesFitOn m iI iE b L oracle (cont x.1.1) x.1.2 x.2 := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at h
  cases h with
  | pure _ _ _ => cases hp
  | coin _ => cases hp
  | query fits next =>
    cases hp
    exact fun x hx => ⟨fits x hx, next x hx⟩

private theorem repliesFitOn_double_iter {NQ NR α : Type}
    (net : WordPort NQ NR) (M : Machine (netSpec NQ NR) (netSpec (List Bool) (List Bool)))
    (s : M.State) (hstep : ∀ w, (M.handle w).run s = pure (w ++ w, s))
    (L k : ℕ) (w : List Bool)
    (cont : List Bool → ProbOracleComp (execSpec 2 AuthInput (List Bool)
      (List Bool) (List Bool)) α)
    (hfit : RepliesFitOn (liftAdversary M)
      (WordInterface.exec authPartyPort net) (WordInterface.exec authPartyPort bitsPort) 0 L
      (fun _ _ => PMF.pure ([], ()))
      (OracleComp.iterate k (fun u => ProbOracleComp.query (Sum.inr u)) w >>= cont) s ()) :
    (0 < k → 2 ^ k * w.length ≤ L) ∧
      RepliesFitOn (liftAdversary M)
        (WordInterface.exec authPartyPort net) (WordInterface.exec authPartyPort bitsPort) 0 L
        (fun _ _ => PMF.pure ([], ()))
        (cont (Nat.iterate (fun u => u ++ u) k w)) s () := by
  induction k generalizing cont with
  | zero =>
    rw [OracleComp.iterate_zero, pure_bind] at hfit
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), hfit⟩
  | succ k ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    have hnext := (ih (fun u => ProbOracleComp.query (Sum.inr u) >>= cont) hfit).2
    let wₖ := Nat.iterate (fun u => u ++ u) k w
    let iI := WordInterface.exec authPartyPort net
    let o : iI.Channel × List Bool → StateT Unit PMF (List Bool) := fun _ _ => PMF.pure ([], ())
    have heval : ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0
        (((liftAdversary (n := 2) (In := AuthInput) (Out := List Bool) M).handle
          (Sum.inr wₖ)).run s)) () = PMF.pure ((wₖ ++ wₖ, s), ()) := by
      rw [liftAdversary_handle_inr, hstep, Machine.liftRightProgram_pure]
      change ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0 (pure (wₖ ++ wₖ, s))) () = _
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    have hmem : ((wₖ ++ wₖ, s), ()) ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0
        (((liftAdversary (n := 2) (In := AuthInput) (Out := List Bool) M).handle
          (Sum.inr wₖ)).run s)) ()).support :=
      heval.symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
    obtain ⟨hlen, hrest⟩ := repliesFitOn_query_inv hnext _ hmem
    have hlen' : (wₖ ++ wₖ).length ≤ L := hlen
    have hwk : ∀ j (u : List Bool), (Nat.iterate (fun v => v ++ v) j u).length = 2 ^ j * u.length :=
      fun j => by
        induction j with
        | zero =>
          intro u
          simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
        | succ j ihj =>
          intro u
          rw [Function.iterate_succ_apply, ihj, List.length_append, mul_add, pow_succ, mul_two,
            add_mul]
    refine ⟨fun _ => ?_, by simpa only [wₖ, Function.iterate_succ_apply'] using hrest⟩
    rw [List.length_append, hwk k w] at hlen'
    rw [pow_succ, mul_two, add_mul]
    omega

private theorem not_adversaryCap_of_double {NQ NR : Type} (net : WordPort NQ NR)
    (Adv : Adversary 2 (List Bool) (List Bool) NQ NR) (C : Finset (Fin 2))
    (hAdv : ∀ κ, ∃ s : (Adv κ C).State, s ∈ (Adv κ C).init.eval.support ∧
      ∀ w, ((Adv κ C).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap authPartyPort net bitsPort Adv C iterEchoEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)).comp
    (Filter.tendsto_add_atTop_nat 1)).const_mul (c : ℝ)
  rw [mul_zero] at ht
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos one_pos)))
  have hκ0 : (c : ℝ) * (((κ + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (κ + 1)) < 1 / 2 := hκR κ le_rfl
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ κ := pow_pos two_pos κ
    rw [pow_succ, mul_div_assoc', div_lt_div_iff₀ (mul_pos hpos two_pos) two_pos, one_mul] at hκ0
    exact_mod_cast (mul_lt_mul_iff_left₀ two_pos).mp hκ0
  have hcapLe : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s, hs, hstep⟩ := hAdv κ
  have hfit := hreach ⟨κ, 0, []⟩ Unit (fun _ _ => PMF.pure ([], ())) () s hs
  rw [iterEchoEnv, map_eq_bind_pure_comp] at hfit
  have hge := (repliesFitOn_double_iter net (Adv κ C) s hstep
    (cap ⟨κ, 0, []⟩) (κ + 1) [true] _ hfit).1 (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hge
  omega

/-- Strict-PPT, constant-request-cost adversary that reads the wire, returns its previously saved
encoded reply, and saves the newly received encoded reply (not `SteadyAdversaryAdmissible`). -/
private def saveWireAdv :
    ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) (List Bool) (List Bool) :=
  fun _ _ =>
    { State := List Bool
      init := pure []
      handle := fun _ s => do
        let r ← ProbOracleComp.query (spec := netSpec AuthChanRealQ AuthChanRealR)
          (.inr (.inl (.inr .read)))
        pure (s, authChannelRealNetPort.reply r) }

private theorem saveWireAdv_isPPT : saveWireAdv.IsPPT authChannelRealNetPort bitsPort := by
  let iN := WordInterface.net authChannelRealNetPort
  let iE := WordInterface.net bitsPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let q0 : AuthChanRealQ := .inr (.inl (.inr .read))
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0)) (by
      unfold EArg encHandlerCall
      fun_prop)
  have hmap : IsOraclePPTOn EArg (encProd encBits encBits) fun x =>
      (fun w => (x.2.2, w)) <$> (iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0)) :=
    hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      ([] : List Bool)).isPPTOn.congr fun _ => by
        dsimp only [saveWireAdv]
        simp only [map_pure]
        rfl
    handle := hmap.of_eq fun x => by
      dsimp only [wordHandle, saveWireAdv, StateT.run, iN]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
    preserve := fun p _ _ y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [saveWireAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  subst hyz
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem saveWireAdv_costBounded :
    AdversaryRequestCostBounded authChannelRealNetPort bitsPort saveWireAdv :=
  ⟨fun _ _ => (authChannelRealNetPort.query (.inr (.inl (.inr .read)))).length + 1,
    .const _, fun _ _ _ =>
      ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net authChannelRealNetPort).requestCost)
        (Sum.inr (.inr (.inl (.inr .read))))).bind
        fun _ => .pure _ 0).mono (le_of_eq (by
          simp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, Nat.add_zero]))⟩

private theorem not_steady_saveWireAdv :
    ¬ SteadyAdversaryAdmissible authChannelRealNetPort bitsPort saveWireAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s0 : (saveWireAdv 0 ∅).State := []
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let m := 2 * L + 1
  let wireR (f : Fin m → Bool) : AuthChanRealR := .inr (.inl (.inr (some (List.ofFn f, []))))
  let replyOf (f : Fin m → Bool) : List Bool := authChannelRealNetPort.reply (wireR f)
  let cap := (Finset.univ : Finset (Fin m → Bool)).sup fun f => (replyOf f).length
  have hlen : ∀ f : Fin m → Bool, ((cert.codec 0 ∅).enc (replyOf f)).length ≤ L := fun f => by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf f)) ∈ OracleComp.support
        (wordHandle saveWireAdv (WordInterface.net authChannelRealNetPort)
          (WordInterface.net bitsPort) cert.codec ⟨0, cap, ∅⟩ ((), [])
          ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [saveWireAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf f),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨wireR f,
          (WordInterface.net authChannelRealNetPort).mem_support_lowerWith_query
            (.inr (.inl (.inr .read))) (wireR f) cap
            (Finset.le_sup (f := fun g => (replyOf g).length) (Finset.mem_univ f)), ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ ((), []) s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ : (Fin m → Bool) → Fin (L + 1) × (Fin L → Bool) := fun f =>
    let w := (cert.codec 0 ∅).enc (replyOf f)
    (⟨w.length, Nat.lt_succ_of_le (hlen f)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun f₁ f₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf f₁)).length =
        ((cert.codec 0 ∅).enc (replyOf f₂)).length := congrArg (fun x => x.1.val) h
    have hw : (cert.codec 0 ∅).enc (replyOf f₁) = (cert.codec 0 ∅).enc (replyOf f₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen f₁)⟩
        simpa only [φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (hlenEq ▸ hi), Option.getD_some] using hbit
    have hrep := authChannelRealNetPort.reply.injective ((cert.codec 0 ∅).enc.injective hw)
    exact List.ofFn_injective (Prod.mk.inj (Option.some.inj
      (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj hrep))))).1
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin] at hcard
  have hlt : L + 1 < 2 ^ (L + 1) := Nat.lt_pow_self (by decide)
  have hmul : (L + 1) * 2 ^ L < 2 ^ m := by
    have hm : 2 ^ m = 2 ^ (L + 1) * 2 ^ L := by
      have he : m = (L + 1) + L := by omega
      rw [he, pow_add]
    rw [hm]
    exact Nat.mul_lt_mul_of_pos_right hlt (pow_pos (show 0 < 2 by decide) L)
  omega

private def lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)

private theorem lenDom_poly :
    ComputableInPolyTime (fun x : ℕ × List Bool => lenDom x.1 x.2)
      (encProd encUnary encBits) encBool := by
  realize_ppt [lenDom]

private def testDomains : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }

private theorem testDomains_efficient : testDomains.Efficient :=
  ⟨lenDom_poly, lenDom_poly, lenDom_poly, ⟨Polynomial.X, fun κ w hw => by
    rcases hw with h | h | h <;> simp only [testDomains, lenDom, decide_eq_true_eq] at h <;>
      simpa only [Polynomial.eval_X] using h⟩⟩

private def onePingEnv : Environment 2 AuthInput (List Bool) (List Bool) (List Bool) :=
  fun _ z => (fun _ => true) <$> queryAdv z

private theorem onePingEnv_isPPT : onePingEnv.IsPPT authPartyPort bitsPort := by
  let iE := WordInterface.exec authPartyPort bitsPort
  exact (iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => (Sum.inr e.aux : (Fin 2 × AuthInput) ⊕ List Bool))
    (.const (Sum.inr () : iE.Channel))
    (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by realize_ppt)
    (show ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary by realize_ppt)
    (iE.isOraclePPTOn_lowerWith_pure (.const (encOut := encBool) true))).of_eq fun _ => by
      simp only [iE, onePingEnv, queryAdv, map_eq_bind_pure_comp, Function.comp_def]

private theorem onePingEnv_cost : HasPolyRequestCost authPartyPort bitsPort onePingEnv :=
  let iE := WordInterface.exec authPartyPort bitsPort
  ⟨fun p => p.2.length + 1, by realize_ppt, fun _ z =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := iE.requestCost) (Sum.inr (Sum.inr z)))⟩

/-- Positive exercise of every asymptotic and concrete (`PPTEnvBudget` and `RuntimeBudget`)
`Profile.execCut` emulation theorem and witness across all `C : Finset (Fin 2)`,
plus closed `IsPPT` dummy output law. -/
example {Q R : Type} (control : WordPort Q R) (minCap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let D := testDomains
    let Z₀ : Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR :=
      fun _ _ => pure true
    (authChannelExecCutSource authChannelRealNetPort).Eligible authChannelRealNetPort
        (dummyAdversary 2 AuthChanRealQ AuthChanRealR) ∧
      Computational.EmulatesOn authPartyPort control
        (authChannelExecCutSource control) (authChannelExecCutTarget D control)
        (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol ∧
      Computational.ConcreteEmulates
        (Computational.ConcreteProfile.ofPPTBudget authPartyPort control
          (authChannelExecCutSource control) minCap)
        (Computational.ConcreteProfile.ofPPTBudget authPartyPort control
          (authChannelExecCutTarget D control) minCap)
        (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        (fun _ r => r) (fun _ _ => 0) ∧
      Computational.ConcreteEmulates
        (Computational.ConcreteProfile.ofRuntime authPartyPort control
          (authChannelExecCutSource control) minCap)
        (Computational.ConcreteProfile.ofRuntime authPartyPort control
          (authChannelExecCutTarget D control) minCap)
        (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        (fun _ r => r) (fun _ _ => 0) ∧
      (authChannelExecCutTarget D authChannelRealNetPort).Tests authPartyPort
        authChannelRealNetPort (authChannelSim D) C Z₀ ∧
      (authChannelExecCutTarget D bitsPort).Tests authPartyPort bitsPort
        (compSim (authChannelSim D) (doubleAdv AuthChanRealQ AuthChanRealR)) C onePingEnv ∧
      Computational.ExecCap authPartyPort authBack authChannelRealNetPort
        (fauth D.msg).toProtocol (authChannelSim D) C Z₀ ∧
      IsPPT encBool (fun κ z => exec (fauth D.msg).toProtocol (authChannelSim D) C Z₀ κ z) ∧
      Computational.ConcreteWitness
        (Computational.ConcreteProfile.ofPPTBudget authPartyPort authChannelRealNetPort
          (authChannelExecCutSource authChannelRealNetPort) minCap)
        (Computational.ConcreteProfile.ofPPTBudget authPartyPort authChannelRealNetPort
          (authChannelExecCutTarget D authChannelRealNetPort) minCap)
        (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        (dummyAdversary 2 AuthChanRealQ AuthChanRealR) (authChannelSim D)
        (fun _ r => r) (fun _ _ => 0) ∧
      Computational.ConcreteWitness
        (Computational.ConcreteProfile.ofPPTBudget authPartyPort bitsPort
          (authChannelExecCutSource bitsPort) minCap)
        (Computational.ConcreteProfile.ofPPTBudget authPartyPort bitsPort
          (authChannelExecCutTarget D bitsPort) minCap)
        (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        (doubleAdv AuthChanRealQ AuthChanRealR)
        (compSim (authChannelSim D) (doubleAdv AuthChanRealQ AuthChanRealR))
        (fun _ r => r) (fun _ _ => 0) ∧
      Computational.ConcreteWitness
        (Computational.ConcreteProfile.ofRuntime authPartyPort authChannelRealNetPort
          (authChannelExecCutSource authChannelRealNetPort) minCap)
        (Computational.ConcreteProfile.ofRuntime authPartyPort authChannelRealNetPort
          (authChannelExecCutTarget D authChannelRealNetPort) minCap)
        (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        (dummyAdversary 2 AuthChanRealQ AuthChanRealR) (authChannelSim D)
        (fun _ r => r) (fun _ _ => 0) ∧
      Computational.ConcreteWitness
        (Computational.ConcreteProfile.ofRuntime authPartyPort bitsPort
          (authChannelExecCutSource bitsPort) minCap)
        (Computational.ConcreteProfile.ofRuntime authPartyPort bitsPort
          (authChannelExecCutTarget D bitsPort) minCap)
        (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        (doubleAdv AuthChanRealQ AuthChanRealR)
        (compSim (authChannelSim D) (doubleAdv AuthChanRealQ AuthChanRealR))
        (fun _ r => r) (fun _ _ => 0) := by
  intro D Z₀
  have hD := testDomains_efficient
  have hZ₀ : (authChannelExecCutSource authChannelRealNetPort).Tests authPartyPort
      authChannelRealNetPort (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z₀ :=
    ⟨(ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool)
        true).isOraclePPTOn.congr fun _ _ _ _ => rfl,
      fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have hDbl : (authChannelExecCutSource bitsPort).Eligible bitsPort
      (doubleAdv AuthChanRealQ AuthChanRealR) := ⟨doubleAdv_isPPT _, doubleAdv_steady _⟩
  exact ⟨authChannelExecCutSource_eligible_dummy,
    authChannel_emulatesOn_execCut_admissible D hD control,
    authChannel_concreteEmulates_execCut_pptBudget D hD control minCap,
    authChannel_concreteEmulates_execCut_runtime D hD control minCap,
    (authChannelExecCutDummyWitness D hD).carry C Z₀ hZ₀,
    (authChannelExecCutWitness D hD bitsPort hDbl).carry C onePingEnv
      ⟨onePingEnv_isPPT, onePingEnv_cost⟩,
    ((authChannelExecCutDummyWitness D hD).carry C Z₀ hZ₀).2,
    isPPT_ideal_exec_authChannel_dummy_execCut D hD C hZ₀,
    authChannelExecCutPPTBudgetDummyWitness D hD minCap,
    authChannelExecCutPPTBudgetWitness D hD bitsPort minCap hDbl,
    authChannelExecCutRuntimeDummyWitness D hD minCap,
    authChannelExecCutRuntimeWitness D hD bitsPort minCap hDbl⟩

/-- Minimal-hypothesis exercise: `D.msg`-only `AdversaryRequestCostBounded` (with unbounded `key`
and `sig`), unconditional `protocolCap_fauth_of_length` (against `iterEchoEnv` lacking
`HasPolyRequestCost`), arbitrary-`dom` `protocolCap_fauth_of_cost`/`execCap_fauth_of_cost` (with
arbitrary `dom : ℕ → List Bool → Bool`), arbitrary-domain `protocolCap_authChannel_of_cost` and
`execCap_authChannel_of_cost` (with arbitrary `D_arb : AuthChanDomains`), and non-steady
`saveWireAdv` (rejected by `authChannelExecCutSource` yet accepted by `ExecCap` and closed
`IsPPT` ideal/real output laws). -/
example (C : Finset (Fin 2)) (dom : ℕ → List Bool → Bool) (D_arb : AuthChanDomains) :
    let DmsgOnly : AuthChanDomains :=
      { msg := lenDom, key := fun _ _ => true, sig := fun _ _ => true }
    let D := testDomains
    let allDom : ℕ → List Bool → Bool := fun _ _ => true
    AdversaryRequestCostBounded authIdealNetPort authChannelRealNetPort
        (authChannelSim DmsgOnly) ∧
      AdversaryRequestCostBounded authIdealNetPort bitsPort
        (compSim (authChannelSim DmsgOnly) saveWireAdv) ∧
      Computational.ProtocolCap authPartyPort authBack (fauth lenDom).toProtocol
        (doubleAdv authIdealQ authIdealR) C iterEchoEnv ∧
      Computational.ProtocolCap authPartyPort authBack (fauth dom).toProtocol
        (doubleAdv authIdealQ authIdealR) C onePingEnv ∧
      Computational.ExecCap authPartyPort authBack bitsPort (fauth dom).toProtocol
        (doubleAdv authIdealQ authIdealR) C onePingEnv ∧
      IsPPT encBool (fun κ z =>
        exec (fauth allDom).toProtocol (doubleAdv authIdealQ authIdealR) C onePingEnv κ z) ∧
      ¬ (authChannelExecCutSource bitsPort).Eligible bitsPort saveWireAdv ∧
      Computational.ProtocolCap authPartyPort authChanSubPort
        (compose (authChannelProtocol D_arb) fsig.toProtocol) saveWireAdv C onePingEnv ∧
      Computational.ExecCap authPartyPort authChanSubPort bitsPort
        (compose (authChannelProtocol D_arb) fsig.toProtocol) saveWireAdv C onePingEnv ∧
      Computational.ExecCap authPartyPort authBack bitsPort (fauth D.msg).toProtocol
        (compSim (authChannelSim D) saveWireAdv) C onePingEnv ∧
      IsPPT encBool (fun κ z => exec (fauth D.msg).toProtocol
        (compSim (authChannelSim D) saveWireAdv) C onePingEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (compose (authChannelProtocol D) fsig.toProtocol)
        saveWireAdv C onePingEnv κ z) := by
  intro DmsgOnly D allDom
  have hD := testDomains_efficient
  have hmsg : ∃ ℓ : Polynomial ℕ, ∀ κ w, lenDom κ w → w.length ≤ ℓ.eval κ :=
    ⟨Polynomial.X, fun _ _ hw => by
      simpa only [lenDom, decide_eq_true_eq, Polynomial.eval_X] using hw⟩
  have hall : ComputableInPolyTime (fun x : ℕ × List Bool => allDom x.1 x.2)
      (encProd encUnary encBits) encBool := .const true
  have hTest : (authChannelExecCutSource bitsPort).Tests authPartyPort bitsPort
      saveWireAdv C onePingEnv := ⟨onePingEnv_isPPT, onePingEnv_cost⟩
  exact ⟨adversaryRequestCostBounded_authChannelSim DmsgOnly hmsg,
    (adversaryRequestCostBounded_authChannelSim DmsgOnly hmsg).compSim saveWireAdv_costBounded,
    protocolCap_fauth_of_length hmsg (doubleAdv authIdealQ authIdealR) C iterEchoEnv,
    protocolCap_fauth_of_cost dom bitsPort (doubleAdv_steady _).requestCostBounded C onePingEnv
      onePingEnv_cost,
    execCap_fauth_of_cost dom bitsPort (doubleAdv_isPPT _) (doubleAdv_steady _).requestCostBounded
      C onePingEnv onePingEnv_cost,
    isPPT_exec_fauth_of_cost hall bitsPort (doubleAdv_isPPT _)
      (doubleAdv_steady _).requestCostBounded C onePingEnv onePingEnv_isPPT onePingEnv_cost,
    fun h => not_steady_saveWireAdv h.2,
    protocolCap_authChannel_of_cost D_arb bitsPort saveWireAdv_costBounded C onePingEnv
      onePingEnv_cost,
    execCap_authChannel_of_cost D_arb bitsPort saveWireAdv_isPPT saveWireAdv_costBounded
      C onePingEnv onePingEnv_cost,
    ⟨Computational.adversaryCap_compSim_of_cost authPartyPort authChannelRealNetPort
        authIdealNetPort bitsPort (isPPT_authChannelSim D hD) saveWireAdv_isPPT
        saveWireAdv_costBounded C onePingEnv onePingEnv_cost,
      protocolCap_fauth_of_cost D.msg bitsPort
        ((adversaryRequestCostBounded_authChannelSim D
          (hD.dom_length.imp fun _ h κ w hw => h κ w (.inl hw))).compSim saveWireAdv_costBounded)
        C onePingEnv onePingEnv_cost⟩,
    isPPT_ideal_exec_authChannel_execCut D hD bitsPort saveWireAdv_isPPT saveWireAdv_costBounded
      C hTest,
    isPPT_real_exec_authChannel_execCut D hD bitsPort saveWireAdv_isPPT saveWireAdv_costBounded
      C hTest⟩

/-- Echo-doubling separation (`#10521`) across every static corruption set `C : Finset (Fin 2)`:
uncapped `authChannelSource` and `authChannelTarget` accept `iterEchoEnv` with `doubleAdv` and
`compSim (authChannelSim D) doubleAdv`, whereas hardened `authChannelExecCutSource` and
`authChannelExecCutTarget` reject all three via `¬ Computational.AdversaryCap`. -/
example (C : Finset (Fin 2)) :
    let D := testDomains
    let doubleReal := doubleAdv AuthChanRealQ AuthChanRealR
    let doubleSim := doubleAdv authIdealQ authIdealR
    let comp := compSim (authChannelSim D) doubleReal
    (authChannelSource bitsPort).Tests authPartyPort bitsPort doubleReal C iterEchoEnv ∧
      (authChannelTarget (List Bool) (List Bool)).Tests authPartyPort bitsPort
        doubleSim C iterEchoEnv ∧
      (authChannelTarget (List Bool) (List Bool)).Tests authPartyPort bitsPort
        comp C iterEchoEnv ∧
      ¬ Computational.AdversaryCap authPartyPort authChannelRealNetPort bitsPort
        doubleReal C iterEchoEnv ∧
      ¬ Computational.AdversaryCap authPartyPort authIdealNetPort bitsPort
        doubleSim C iterEchoEnv ∧
      ¬ Computational.AdversaryCap authPartyPort authIdealNetPort bitsPort comp C iterEchoEnv ∧
      ¬ (authChannelExecCutSource bitsPort).Tests authPartyPort bitsPort doubleReal C iterEchoEnv ∧
      ¬ (authChannelExecCutTarget D bitsPort).Tests authPartyPort bitsPort doubleSim C iterEchoEnv ∧
      ¬ (authChannelExecCutTarget D bitsPort).Tests authPartyPort bitsPort comp C iterEchoEnv := by
  intro D doubleReal doubleSim comp
  have hNoReal := not_adversaryCap_of_double authChannelRealNetPort doubleReal C
    fun _ => ⟨(), (PMF.mem_support_pure_iff () ()).mpr rfl, fun _ => rfl⟩
  have hNoSim := not_adversaryCap_of_double authIdealNetPort doubleSim C
    fun _ => ⟨(), (PMF.mem_support_pure_iff () ()).mpr rfl, fun _ => rfl⟩
  have hNoComp := not_adversaryCap_of_double authIdealNetPort comp C fun κ => by
    obtain ⟨sSim, hsSim⟩ := (authChannelSim D κ C).init.eval.support_nonempty
    refine ⟨((), sSim), ?_, fun _ => rfl⟩
    simp only [comp, compSim, Machine.comp, doubleReal, doubleAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    exact (PMF.mem_support_bind_iff _ _ ((), sSim)).mpr
      ⟨sSim, hsSim, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  exact ⟨⟨iterEchoEnv_isPPT, trivial⟩, ⟨iterEchoEnv_isPPT, trivial⟩, ⟨iterEchoEnv_isPPT, trivial⟩,
    hNoReal, hNoSim, hNoComp,
    fun h => hNoReal (execCap_authChannel_of_cost D bitsPort
      (doubleAdv_isPPT _) (doubleAdv_steady _).requestCostBounded C iterEchoEnv h.2).1,
    fun h => hNoSim h.2.1,
    fun h => hNoComp h.2.1⟩

/-- Direct `authRouted_slot_msg_cases` exercise: a domain-rejected `.send` never populates an
initially empty `slot.msg`. -/
example (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) (i : Fin 2) (w : List Bool)
    (hreject : dom 0 w = false)
    (hmsg : (authRouted dom C (.inl (i, .send w)) { secParam := 0 }).2.slot.msg = some w) :
    False := by
  rcases authRouted_slot_msg_cases dom C (.inl (i, .send w)) { secParam := 0 } w hmsg with
    h | ⟨_, _, hd⟩
  · cases h
  · exact absurd (hreject.symm.trans hd) Bool.false_ne_true

end ExecCut

end CslibFrontierTests.Crypto.UCAuthChannel
