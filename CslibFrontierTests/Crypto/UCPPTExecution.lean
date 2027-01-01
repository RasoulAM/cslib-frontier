/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCutBridge
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Completeness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.UCPPTLink
import Mathlib.Data.Set.Finite.List

/-!
# UC PPT wrappers and execution tests
-/

set_option linter.privateModule false

/-!
## Tests for `UC.PPT.Wrappers`

Non-degenerate witnesses for `CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers`:

1. Length-changing `PortMap` witness (`prependFalseMap`): a strict-PPT adapter with `replyMap`
   growing words by `1` bit (`w ↦ false :: w`) and distinct `r = 2` vs `capIn = 3`. Against an
   overlong `[true, true, true]` reply, the adapted computation evaluates to `[false, true, true]`,
   sensitive to taking the `r = 2` outer prefix before translation (`≠ [false, true]` and
   `≠ [false, true, true, true]`).
2. `corruptRouter` over the shared `coinStore` protocol from `UCPPT`: blocked environment inputs
   at corrupted party `1` drop without mutating state, adversary-routed inputs to party `1` and
   honest party-`0` inputs reach `coinStore`, an adversary poll returns `Sum.inl (some s)`, and
   `Protocol.IsPPT.corruptRouter` certifies the routed protocol via
   `WordPort.computable_partyIndex`.
3. `logAdv` and `liftAdversary`: a stateful unary-counter adversary forwarding `List Bool` queries
   is certified via `WordInterface.isOraclePPTOn_lowerWith_decodeQuery`, lifted via
   `Adversary.IsPPT.liftAdversary`, and evaluated on an off-image state word `[false]` to confirm
   left-channel forwarding and state-word normalization.
-/
namespace CslibFrontierTests.Crypto.UCPPTWrappers

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT

/-- Unary `WordCodec` for `ℕ`, shared by counter-bearing test fixtures. -/
def unaryCodec : WordCodec ℕ where
  enc := encUnary
  decode := Decoder.unary.decode
  decode_enc := Decoder.unary.decode_enc

/-- Shared `normalize` witness for `unaryCodec`. -/
theorem computable_normalize_unary (n : ℕ) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => unaryCodec.enc (unaryCodec.decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) (fun _ => rfl)).comp
    (Decoder.unary.computableInPolyTime.comp (ComputableInPolyTime.snd _ _))

/-- Shared handler step for unary-counter forwarding machines (`logAdvCert`, `relayHybridCert`):
forwards the decoded request word on channel `cN` of `iN` and increments the unary state word. -/
theorem isOraclePPTOn_forwardAndIncUnary {n : ℕ} {ι : Type} {I : ι → Type}
    {chOut : Type} [Finite chOut] (iN : WordInterface I) (cN : iN.Channel) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite chOut) encBits)
      (encProd encBits encBits)
      (fun x : PPTParam n × (chOut × List Bool) × List Bool =>
        (fun r => (r, encUnary (Decoder.unary.decode x.2.2 + 1))) <$>
          (iN.reply (iN.decodeQuery cN x.2.1.2) <$>
            ProbOracleComp.lowerWith iN x.1.replyBound
              (ProbOracleComp.query (iN.decodeQuery cN x.2.1.2)))) := by
  let EIn := encHandlerCall (encPPTParam n) (encFinite chOut) encBits
  have hq : IsOraclePPTOn EIn encBits
      (fun x : PPTParam n × (chOut × List Bool) × List Bool =>
        iN.reply (iN.decodeQuery cN x.2.1.2) <$>
          ProbOracleComp.lowerWith iN x.1.replyBound
            (ProbOracleComp.query (iN.decodeQuery cN x.2.1.2))) :=
    iN.isOraclePPTOn_lowerWith_decodeQuery (ComputableInPolyTime.const cN)
      (by unfold EIn encHandlerCall; fun_prop) (by unfold EIn encHandlerCall; fun_prop)
  have hsucc : ComputableInPolyTime
      (fun pair : (PPTParam n × (chOut × List Bool) × List Bool) × List Bool =>
        (pair.2, encUnary (Decoder.unary.decode pair.1.2.2 + 1)))
      (encProd EIn encBits) (encProd encBits encBits) := by
    have hsw : ComputableInPolyTime
        (fun pair : (PPTParam n × (chOut × List Bool) × List Bool) × List Bool =>
          Decoder.unary.decode pair.1.2.2)
        (encProd EIn encBits) encUnary := by
      refine Decoder.unary.computableInPolyTime.comp ?_
      unfold EIn encHandlerCall; fun_prop
    have hinc := (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits)
      (fun _ => rfl)).comp
      (ComputableInPolyTime.unary_add.comp (hsw.prod (ComputableInPolyTime.const 1)))
    exact (ComputableInPolyTime.snd EIn encBits).prod hinc
  exact (hq.keep_input.map hsucc).congr fun x State oracle s => by
    simp only [ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def, Prod.map, id_eq]

/-! ### 1. Length-changing `PortMap` adapter witness -/

section LengthChangingAdapterWitness

private def prependFalseMap :
    WordInterface.PortMap (WordInterface.net msgPort) (WordInterface.net msgPort) where
  queryMap := id
  replyBack _ r := false :: r
  channelMap := id
  wordMap _ w := w
  replyMap _ w := false :: w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := ComputableInPolyTime.snd (encFinite (WordInterface.net msgPort).Channel) encBits
  replyMap_poly := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
    (ComputableInPolyTime.snd (encFinite (WordInterface.net msgPort).Channel) encBits)

private noncomputable def tripleOracle :
    (WordInterface.net msgPort).Channel × List Bool → StateT Unit PMF (List Bool)
  | _, s => PMF.pure ([true, true, true], s)

/-- `WordInterface.isOraclePPTOn_lowerWith_adapt` certifies `prependFalseMap.adapt` at `r = 2`
from an inner certificate at `capIn = 3` (`r ≠ capIn`). -/
theorem prependFalseMap_adapt_isOraclePPTOn :
    IsOraclePPTOn encUnit encBits (fun _ : Unit =>
      ProbOracleComp.lowerWith (WordInterface.net msgPort) 2
        (prependFalseMap.adapt
          (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) []))) := by
  have hinner : IsOraclePPTOn encUnit encBits (fun _ : Unit =>
      ProbOracleComp.lowerWith (WordInterface.net msgPort) 3
        (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) [])) := by
    have hq := (WordInterface.net msgPort).isOraclePPTOn_lowerWith_query
      (input := encUnit) (query := fun _ : Unit => ([] : List Bool)) (limit := fun _ => 3)
      (ComputableInPolyTime.const ()) (ComputableInPolyTime.const []) (ComputableInPolyTime.const 3)
    exact hq.congr fun _ State oracle s => rfl
  refine WordInterface.isOraclePPTOn_lowerWith_adapt prependFalseMap hinner
    (ComputableInPolyTime.const 2) fun _ _ w => ?_
  simp only [prependFalseMap, List.length_cons]
  have hlen : (List.take 2 w).length ≤ 2 := List.length_take_le 2 w
  omega

/-- Against an overlong `[true, true, true]` oracle reply, adapting at outer prefix `r = 2`
returns `[false, true, true]`: taking the `2`-bit prefix before translation differs from
truncating after translation (`[false, true]`) and from using `capIn = 3`
(`[false, true, true, true]`). -/
theorem prependFalseMap_adapt_prefix_before_translate :
    ProbOracleComp.runWith tripleOracle
        (ProbOracleComp.lowerWith (WordInterface.net msgPort) 2
          (prependFalseMap.adapt
            (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) []))) () =
      PMF.pure ([false, true, true], ()) ∧
    ([false, true, true] ≠ [false, true] ∧ [false, true, true] ≠ [false, true, true, true]) := by
  refine ⟨?_, by decide, by decide⟩
  simp only [prependFalseMap, WordInterface.PortMap.adapt, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, tripleOracle, PMF.pure_map]
  rfl

end LengthChangingAdapterWitness

/-! ### 2. `corruptRouter` branches and certificate witness on `coinStore` -/

section CorruptRouterWitness

/-- Under `corruptRouter {1} (coinStore.toProtocol κ {1})`, environment inputs to corrupted party
`1` return `none` without changing state, adversary-routed inputs to party `1` forward to
`coinStore`, and environment inputs to honest party `0` reach `coinStore`. -/
theorem coinStore_corruptRouter_branches (κ : ℕ) (b : Bool) :
    (corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
        (Sum.inl ((1 : Fin 2), b)) = pure none ∧
    (corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
        (Sum.inr (.inl ((1 : Fin 2), b))) =
      Sum.inl <$> (coinStore.toProtocol κ {1}).handle (Sum.inl ((1 : Fin 2), b)) ∧
    (corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
        (Sum.inl ((0 : Fin 2), b)) =
      (coinStore.toProtocol κ {1}).handle (Sum.inl ((0 : Fin 2), b)) := by
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [corruptRouter, h1]; rfl
  · simp [corruptRouter, h1]
  · simp [corruptRouter, h0]

/-- Concrete routed poll evaluation on `corruptRouter {1} (coinStore.toProtocol κ {1})`: an
adversary-routed poll at corrupted party `1` returns `Sum.inl (some s)` without modifying state. -/
theorem coinStore_corruptRouter_adv_poll_eval (κ : ℕ) (b : Bool) (s : List Bool) :
    ProbOracleComp.runWith emptyFunctionOracle
        (ProbOracleComp.lowerWith WordInterface.empty 0
          (((corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
            (Sum.inr (.inl ((1 : Fin 2), b)))).run s)) () =
      PMF.pure (((Sum.inl (some s) : RoutedNetR (List Bool) Unit), s), ()) := by
  rw [(coinStore_corruptRouter_branches κ b).2.1]
  let s' : coinStore.State := s
  have hev : ((coinStore.onInput (1 : Fin 2) b).run s').eval =
      PMF.pure ((some s : Option (List Bool)), s') :=
    coinStore_onInput_one_eval b s
  change ProbOracleComp.runWith emptyFunctionOracle
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (Prod.map Sum.inl id <$>
          ProbOracleComp.sample ((coinStore.onInput (1 : Fin 2) b).run s'))) () = _
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, hev, PMF.pure_map, PMF.pure_map]
  rfl

/-- Static-corruption routing around `coinStore.toProtocol` preserves `Protocol.IsPPT`, using
`WordPort.computable_partyIndex` to extract the party index from `coinPartyPort`. -/
theorem coinStore_corruptRouter_isPPT :
    Protocol.IsPPT (fun κ C => corruptRouter C (coinStore.toProtocol κ C))
      coinPartyPort (WordPort.sum coinPartyPort unitPort) :=
  coinStore_toProtocol_isPPT.corruptRouter (WordPort.computable_partyIndex coinInputPort)

end CorruptRouterWitness

/-! ### 3. Logging adversary and `liftAdversary` witness -/

section LiftAdversaryWitness

/-- Stateful adversary keeping a unary call counter, forwarding every `List Bool` query to the
network port and incrementing its counter by `1` on each activation. -/
private def logAdv : Adversary 2 (List Bool) (List Bool) (List Bool) (List Bool) :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun q c => do
        let r ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
        pure (r, c + 1) }

private theorem logAdv_wordHandle_eq (p : PPTParam 2) (w sw : List Bool) :
    wordHandle logAdv (WordInterface.net msgPort) (WordInterface.net msgPort)
        (fun _ _ => unaryCodec) p ((), w) sw =
      (fun r => (r, encUnary (Decoder.unary.decode sw + 1))) <$>
        ProbOracleComp.lowerWith (WordInterface.net msgPort) p.replyBound
          (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) w) := by
  simp only [wordHandle, logAdv, unaryCodec, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
  rfl

private def logAdvCert :
    PPTCertificate logAdv (WordInterface.net msgPort) (WordInterface.net msgPort) where
  codec _ _ := unaryCodec
  init := by
    change IsPPTOn (encPPTParam 2) encBits (fun _ => pure (encUnary 0))
    exact (ComputableInPolyTime.const (encUnary 0)).isPPTOn
  handle := by
    refine (isOraclePPTOn_forwardAndIncUnary (n := 2)
        (chOut := (WordInterface.net msgPort).Channel) (WordInterface.net msgPort) ()).congr
      fun x State oracle s => ?_
    rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
    rw [logAdv_wordHandle_eq]
    rfl
  normalize := computable_normalize_unary 2
  growth _ _ := 1
  growth_poly := PolyBounded.const 1
  preserve p req s result hr := by
    rcases req with ⟨⟨⟩, w⟩
    rw [logAdv_wordHandle_eq] at hr
    simp only [OracleComp.mem_supportWith_map_iff] at hr
    rcases hr with ⟨_, _, rfl⟩
    let s' : ℕ := s
    have hdec : Decoder.unary.decode (encUnary s') = s' := Decoder.unary.decode_enc s'
    change (encUnary (Decoder.unary.decode (encUnary s') + 1)).length ≤ (encUnary s').length + 1
    rw [hdec]
    simp only [encUnary_apply, List.length_replicate]
    omega

/-- `logAdv` is strict PPT. -/
theorem logAdv_isPPT : logAdv.IsPPT msgPort msgPort :=
  ⟨logAdvCert⟩

/-- Lifting `logAdv` past the party port yields a strict-PPT machine family over
`WordInterface.exec coinPartyPort msgPort`. -/
theorem logAdv_liftAdversary_isPPT :
    Machine.IsPPTFamily (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
      (WordInterface.protocol coinPartyPort msgPort)
      (WordInterface.exec coinPartyPort msgPort) :=
  logAdv_isPPT.liftAdversary

/-- On `liftAdversary (logAdv κ C)`, a party-channel word activation forwards on the left channel
and re-encodes even an off-image state word `[false]` into `Set.range encUnary` (`≠ [false]`). -/
theorem logAdv_liftAdversary_forwards_party_and_normalizes (p : PPTParam 2) (w : List Bool) :
    let cert := logAdvCert.liftAdversary coinPartyPort
    let iIn := WordInterface.protocol coinPartyPort msgPort
    let iOut := WordInterface.exec coinPartyPort msgPort
    let noneOracle : iIn.Channel × List Bool → StateT Unit PMF (List Bool) :=
      fun _ _ => PMF.pure (coinPartyPort.reply none, ())
    (∀ sw : List Bool,
      wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          iIn iOut cert.codec p (.inl (), w) sw =
        (fun r => (coinPartyPort.reply r, encUnary (Decoder.unary.decode sw))) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (ProbOracleComp.query
              (spec := protocolSpec 2 Bool (List Bool) (List Bool) (List Bool))
              (.inl (coinPartyPort.queryDecoder.decode w)))) ∧
    (encUnary (Decoder.unary.decode [false]) ≠ [false] ∧
      ProbOracleComp.runWith noneOracle
        (wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          iIn iOut cert.codec ⟨p.secParam, 1, p.corrupted⟩ (.inl (), w) [false]) () =
      PMF.pure ((coinPartyPort.reply none, encUnary (Decoder.unary.decode [false])), ())) := by
  have hfwd : ∀ (q : PPTParam 2) (sw : List Bool),
      wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          (WordInterface.protocol coinPartyPort msgPort)
          (WordInterface.exec coinPartyPort msgPort)
          (logAdvCert.liftAdversary coinPartyPort).codec q (.inl (), w) sw =
        (fun r => (coinPartyPort.reply r, encUnary (Decoder.unary.decode sw))) <$>
          ProbOracleComp.lowerWith (WordInterface.protocol coinPartyPort msgPort) q.replyBound
            (ProbOracleComp.query
              (spec := protocolSpec 2 Bool (List Bool) (List Bool) (List Bool))
              (.inl (coinPartyPort.queryDecoder.decode w))) := by
    intro q sw
    simp only [wordHandle, liftAdversary, Machine.liftRight, PPTCertificate.liftAdversary,
      PPTCertificate.liftRight, logAdvCert, StateT.run, ProbOracleComp.lowerWith]
    rfl
  refine ⟨hfwd p, ?_, ?_⟩
  · intro h
    have hmem : false ∈ ([false] : List Bool) := by simp
    rw [← h, encUnary_apply] at hmem
    simp at hmem
  · have hfwd2 := hfwd ⟨p.secParam, 1, p.corrupted⟩ [false]
    dsimp only at hfwd2
    change ProbOracleComp.runWith _
        (wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          (WordInterface.protocol coinPartyPort msgPort)
          (WordInterface.exec coinPartyPort msgPort)
          (logAdvCert.liftAdversary coinPartyPort).codec ⟨p.secParam, 1, p.corrupted⟩
          (.inl (), w) [false]) () = _
    rw [hfwd2, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    rfl

end LiftAdversaryWitness

end CslibFrontierTests.Crypto.UCPPTWrappers

/-!
## Tests for `UC.PPT.Execution`

End-to-end execution witnesses for `CslibFrontier.Crypto.Protocols.UC.PPT.Execution`:

1. `windowEnv` writes `(0, true)` and polls `(1, false)`, outputting `decide (polled ≠ some [])`.
   `windowExec_isPPT` instantiates `isPPT_exec`, `Environment.IsPPT.isPPT_run`, and
   `Machine.isReplyBounded_id`; `windowExec_eval` checks that the output law is
   `PMF.pure (decide (0 < κ))`.
2. `relayHybrid`, `relayEnv`, `relayEnv_absorbHybrid_isPPT`, and `relayCompose_window_exec_isPPT`:
   a counter-bearing forwarding hybrid protocol `relayHybrid` (reusing `unaryCodec`,
   `computable_normalize_unary`, and `isOraclePPTOn_forwardAndIncUnary` from `UCPPTWrappers`)
   is certified for `HybridProtocol.IsPPT`, `Machine.IsReplyBounded`, `hybridWrap` transfers,
   `absorbHybrid`, and dummy-adversary execution `compose relayHybrid windowProtocol` with
   `κ`-dependent output `PMF.pure (decide (0 < κ))` (`relayCompose_window_exec_eval`).
-/
namespace CslibFrontierTests.Crypto.UCPPTExecution

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT CslibFrontierTests.Crypto.UCPPTLink
open CslibFrontierTests.Crypto.UCPPTWrappers

/-! ### 1. Shared write-then-poll environment and `windowProtocol` execution -/

/-- Environment writing `(0, true)` and polling `(1, false)`, returning
`decide (polled ≠ some [])`. -/
private def writePollEnv {AdvQ AdvR : Type} : Environment 2 Bool (List Bool) AdvQ AdvR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), true))
    let polled ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), false))
    return decide (polled ≠ some [])

/-- `writePollEnv` is uniform strict oracle PPT (`Environment.IsPPT`) for any adversary port. -/
private theorem writePollEnv_isPPT {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (writePollEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT coinPartyPort adv := by
  let iE := WordInterface.exec coinPartyPort adv
  let sp := execSpec 2 Bool (List Bool) AdvQ AdvR
  have hq (q : (Fin 2 × Bool) ⊕ AdvQ) :
      IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
        iE.reply q <$> ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := sp) q) :=
    iE.isOraclePPTOn_lowerWith_query (query := fun _ => q) (limit := EnvParam.replyBound)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun w : List Bool => decide (coinPartyPort.replyDecoder.decode w ≠ some []))
      encBits encBool := by
    have hpos : ComputableInPolyTime (fun k : ℕ => decide (0 < k)) encUnary encBool := by fun_prop
    have hlist : ComputableInPolyTime
        (fun w : List Bool => (coinPartyPort.replyDecoder.decode w).getD [true]) encBits encBits :=
      (ComputableInPolyTime.optionGetD encBits).comp
        (coinPartyPort.replyDecoder.computableInPolyTime.prod (ComputableInPolyTime.const [true]))
    have heq : ((fun k : ℕ => decide (0 < k)) ∘ (fun l : List Bool => (encBits l).length) ∘
        fun w : List Bool => (coinPartyPort.replyDecoder.decode w).getD [true]) =
        fun w : List Bool => decide (coinPartyPort.replyDecoder.decode w ≠ some []) := by
      funext w; simp only [Function.comp_apply, encBits_apply, decide_eq_decide]
      rcases coinPartyPort.replyDecoder.decode w with _ | ⟨_ | ⟨_, _⟩⟩ <;> simp
    exact heq ▸ hpos.comp ((ComputableInPolyTime.encoding_length encBits).comp hlist)
  let qPoll : (Fin 2 × Bool) ⊕ AdvQ := Sum.inl ((1 : Fin 2), false)
  have h12 := (hq (Sum.inl ((0 : Fin 2), true))).bind_with
    (second := fun e _ => iE.reply qPoll <$> ProbOracleComp.lowerWith iE e.replyBound
      (ProbOracleComp.query qPoll))
    ((hq qPoll).preprocess (ComputableInPolyTime.fst encEnvParam encBits))
  have hdec (r : Option (List Bool)) :
      coinPartyPort.replyDecoder.decode (iE.reply (Sum.inl ((1 : Fin 2), false)) r) = r :=
    coinPartyPort.replyDecoder.decode_enc r
  refine (h12.map hpost).congr fun e State oracle s => ?_
  simp only [writePollEnv, iE, qPoll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hdec]

/-- Environment writing `(0, true)` and polling `(1, false)`, returning
`decide (polled ≠ some [])`. -/
private def windowEnv :
    Environment 2 Bool (List Bool) (RoutedNetQ 2 Bool Unit) (RoutedNetR (List Bool) Unit) :=
  writePollEnv

/-- `windowEnv` is uniform strict oracle PPT (`Environment.IsPPT`). -/
theorem windowEnv_isPPT :
    windowEnv.IsPPT coinPartyPort (WordPort.sum coinPartyPort unitPort) :=
  writePollEnv_isPPT _

/-- End-to-end execution of `windowProtocol`, `dummyAdversary`, and `windowEnv` is `IsPPT`. -/
theorem windowExec_isPPT :
    Cslib.Probability.IsPPT encBool
      (fun κ z => exec windowProtocol (dummyAdversary 2 _ _) ∅ windowEnv κ z) :=
  isPPT_exec (WordPort.computable_partyIndex coinInputPort) windowProtocol_isPPT
    windowProtocol_isReplyBounded (Adversary.isPPT_dummyAdversary 2 _)
    (Machine.isReplyBounded_id _) windowEnv_isPPT ∅

/-- Observable, `κ`-dependent execution output: party `0` stores `[true ^^ c]` and party `1` polls
`take κ [true ^^ c]`, which is non-empty iff `0 < κ`. -/
theorem windowExec_eval (κ : ℕ) (z : List Bool) :
    ProbComp.eval (exec windowProtocol (dummyAdversary 2 _ _) ∅ windowEnv κ z) =
      PMF.pure (decide (0 < κ)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, windowEnv, writePollEnv, corruptRouter, windowProtocol,
    ProbOracleComp.sample_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    StateT.run, Finset.notMem_empty, ↓reduceIte, h10, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  have htake (c : Bool) : decide (some (List.take κ [true ^^ c]) ≠ some []) = decide (0 < κ) := by
    cases κ <;> rfl
  simp only [htake, PMF.bind_const]

/-! ### 2. Hybrid protocol and subroutine absorption (`relayHybrid`, `relayEnv`) -/

/-- Counter-bearing forwarding hybrid protocol relaying every party call to the subroutine's party
port and answering network queries trivially. -/
private def relayHybrid : HybridProtocol 2 Bool (List Bool) Unit Unit Bool (List Bool) :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun
        | Sum.inl (i, b), c => do
          let r ← ProbOracleComp.query (spec := netSpec (Fin 2 × Bool) (Option (List Bool))) (i, b)
          pure (r, c + 1)
        | Sum.inr (), c => pure ((), c) }

private theorem relayHybrid_wordHandle_inl (p : PPTParam 2) (w sw : List Bool) :
    wordHandle relayHybrid (WordInterface.net coinPartyPort)
        (WordInterface.protocol coinPartyPort unitPort) (fun _ _ => unaryCodec) p (.inl (), w) sw =
      (fun r => (r, encUnary (Decoder.unary.decode sw + 1))) <$>
        ((WordInterface.net coinPartyPort).reply
            ((WordInterface.net coinPartyPort).decodeQuery () w) <$>
          ProbOracleComp.lowerWith (WordInterface.net coinPartyPort) p.replyBound
            (ProbOracleComp.query ((WordInterface.net coinPartyPort).decodeQuery () w))) := by
  simp only [wordHandle, relayHybrid, unaryCodec, WordInterface.protocol, WordInterface.sum,
    WordInterface.net, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure]
  rfl

private def relayHybridCert :
    PPTCertificate relayHybrid (WordInterface.net coinPartyPort)
      (WordInterface.protocol coinPartyPort unitPort) where
  codec _ _ := unaryCodec
  init := by
    change IsPPTOn (encPPTParam 2) encBits (fun _ => pure (encUnary 0))
    exact (ComputableInPolyTime.const (encUnary 0)).isPPTOn
  handle := by
    let iP := WordInterface.protocol coinPartyPort unitPort
    let EIn := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
    have htag : ComputableInPolyTime
        (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.1)
        EIn (encFinite iP.Channel) := by
      unfold EIn encHandlerCall; fun_prop
    have hparty : IsOraclePPTOn (Operation := (WordInterface.net coinPartyPort).Channel)
        EIn (encProd encBits encBits)
        (fun x => wordHandle relayHybrid (WordInterface.net coinPartyPort) iP
          (fun _ _ => unaryCodec) x.1 (.inl (), x.2.1.2) x.2.2) := by
      refine (isOraclePPTOn_forwardAndIncUnary (n := 2) (chOut := iP.Channel)
        (WordInterface.net coinPartyPort) ()).congr fun x State oracle s => ?_
      rcases x with ⟨p, ⟨_, w⟩, sw⟩
      rw [relayHybrid_wordHandle_inl]
    have hnet : IsOraclePPTOn (Operation := (WordInterface.net coinPartyPort).Channel)
        EIn (encProd encBits encBits)
        (fun x => wordHandle relayHybrid (WordInterface.net coinPartyPort) iP
          (fun _ _ => unaryCodec) x.1 (.inr (), x.2.1.2) x.2.2) := by
      have hpair : ComputableInPolyTime
          (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => (x.1, x.2.2))
          EIn (encProd (encPPTParam 2) encBits) := by
        unfold EIn encHandlerCall; fun_prop
      refine ((ComputableInPolyTime.const (unitPort.reply ())).prod
        ((computable_normalize_unary 2).comp hpair)).isPPTOn.isOraclePPTOn.congr
        fun x State oracle s => ?_
      rcases x with ⟨p, ⟨_, w⟩, sw⟩
      simp only [wordHandle, relayHybrid, iP, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      rfl
    let branch : iP.Channel → PPTParam 2 × (iP.Channel × List Bool) × List Bool →
        FunctionOracleComp (WordInterface.net coinPartyPort).Channel (List Bool × List Bool) :=
      fun ch x => wordHandle relayHybrid (WordInterface.net coinPartyPort) iP
        (fun _ _ => unaryCodec) x.1 (ch, x.2.1.2) x.2.2
    refine (IsOraclePPTOn.finite_cases (branch := branch) htag ?_).congr
      fun x State oracle s => ?_
    · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      · exact hparty
      · exact hnet
    · rfl
  normalize := computable_normalize_unary 2
  growth _ _ := 1
  growth_poly := PolyBounded.const 1
  preserve p req s out hout := by
    let s' : ℕ := s
    rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
    · rw [relayHybrid_wordHandle_inl] at hout
      simp only [OracleComp.mem_supportWith_map_iff] at hout
      rcases hout with ⟨_, _, rfl⟩
      change (encUnary (Decoder.unary.decode (encUnary s') + 1)).length ≤ (encUnary s').length + 1
      rw [Decoder.unary.decode_enc s']
      simp only [encUnary_apply, List.length_replicate, le_refl]
    · simp only [wordHandle, relayHybrid, unaryCodec, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
        OracleComp.support] at hout
      rcases OracleComp.mem_supportWith_map_iff.mp hout with ⟨y, hy, rfl⟩
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      change (encUnary (Decoder.unary.decode (encUnary s'))).length ≤ (encUnary s').length + 1
      rw [Decoder.unary.decode_enc s']
      exact Nat.le_add_right _ _

/-- `relayHybrid` is strict PPT (`HybridProtocol.IsPPT`). -/
theorem relayHybrid_isPPT : relayHybrid.IsPPT coinPartyPort unitPort coinPartyPort :=
  ⟨relayHybridCert⟩

/-- `relayHybrid` is `Machine.IsReplyBounded`, reusing `exists_polyBounded_reply_take`. -/
theorem relayHybrid_isReplyBounded :
    Machine.IsReplyBounded relayHybrid (WordInterface.net coinPartyPort)
      (WordInterface.protocol coinPartyPort unitPort) := by
  obtain ⟨bound, hpoly, hle⟩ :=
    (WordInterface.net coinPartyPort).exists_polyBounded_reply_take (n := 2)
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  let s' : ℕ := s
  rcases q with qp | ⟨⟩
  · change x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net coinPartyPort)
      p.replyBound ((fun r => (r, s' + 1)) <$> ProbOracleComp.query qp)) at hx
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hx
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    simp only [ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query, Set.mem_univ,
      true_and] at hy
    obtain ⟨w, ⟨a, rfl⟩, rfl⟩ := hy
    simpa only [WordInterface.protocol, WordInterface.sum, WordInterface.net] using hle p qp a
  · simp only [relayHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
      OracleComp.support] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, unitPort,
      encUnit_apply, List.length_nil, Nat.zero_le]

/-- `hybridWrap` preserves `IsPPTFamily` for `relayHybrid`. -/
theorem relayHybrid_hybridWrap_isPPT :
    Machine.IsPPTFamily (fun κ C => hybridWrap (NQ := Unit) (NR := Unit) (relayHybrid κ C))
      (WordInterface.protocol coinPartyPort unitPort)
      (WordInterface.protocol coinPartyPort (WordPort.sum unitPort unitPort)) :=
  relayHybrid_isPPT.hybridWrap (nq := unitPort)

/-- `hybridWrap` preserves `Machine.IsReplyBounded` for `relayHybrid`. -/
theorem relayHybrid_hybridWrap_isReplyBounded :
    Machine.IsReplyBounded (fun κ C => hybridWrap (NQ := Unit) (NR := Unit) (relayHybrid κ C))
      (WordInterface.protocol coinPartyPort unitPort)
      (WordInterface.protocol coinPartyPort (WordPort.sum unitPort unitPort)) :=
  relayHybrid_isReplyBounded.hybridWrap (nq := unitPort)

/-- Environment for `compose relayHybrid windowProtocol` writing `(0, true)` and polling
`(1, false)`. -/
private def relayEnv :
    Environment 2 Bool (List Bool)
      (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 Bool Unit))
      (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit)) :=
  writePollEnv

/-- `relayEnv` is uniform strict oracle PPT (`Environment.IsPPT`). -/
theorem relayEnv_isPPT :
    relayEnv.IsPPT coinPartyPort
      (WordPort.sum coinPartyPort (WordPort.sum unitPort (WordPort.sum coinPartyPort unitPort))) :=
  writePollEnv_isPPT _

/-- Absorbing `relayHybrid` into `relayEnv` preserves `Environment.IsPPT`. -/
theorem relayEnv_absorbHybrid_isPPT :
    (absorbHybrid {1} relayHybrid relayEnv).IsPPT coinPartyPort
      (WordPort.sum coinPartyPort unitPort) :=
  relayEnv_isPPT.absorbHybrid (WordPort.computable_partyIndex coinInputPort)
    relayHybrid_isPPT relayHybrid_isReplyBounded {1}

/-- End-to-end execution of `compose relayHybrid windowProtocol` with `dummyAdversary` and
`relayEnv` is `IsPPT`, without `Machine.comp` closure. -/
theorem relayCompose_window_exec_isPPT :
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (compose relayHybrid windowProtocol) (dummyAdversary 2 _ _) ∅ relayEnv κ z) :=
  (isPPT_exec (WordPort.computable_partyIndex coinInputPort) windowProtocol_isPPT
    windowProtocol_isReplyBounded (Adversary.isPPT_dummyAdversary 2 _)
    (Machine.isReplyBounded_id _)
    (relayEnv_isPPT.absorbHybrid (WordPort.computable_partyIndex coinInputPort)
      relayHybrid_isPPT relayHybrid_isReplyBounded ∅) ∅).congr
    fun κ z => by rw [exec_compose_dummy]

/-- Observable, `κ`-dependent output of `compose relayHybrid windowProtocol` against `relayEnv`:
party `0` writes `[true ^^ c]` through `relayHybrid` to `windowProtocol`, and party `1` polls
`take κ [true ^^ c]`. -/
theorem relayCompose_window_exec_eval (κ : ℕ) (z : List Bool) :
    ProbComp.eval
        (exec (compose relayHybrid windowProtocol) (dummyAdversary 2 _ _) ∅ relayEnv κ z) =
      PMF.pure (decide (0 < κ)) := by
  rw [exec_compose_dummy]
  have hlink : absorbHybrid ∅ relayHybrid relayEnv = windowEnv := by
    funext κ' z'
    simp only [absorbHybrid, Machine.link, routeCorrupt, hybridWrap, liftParty,
      relayEnv, writePollEnv, relayHybrid, windowEnv, ProbOracleComp.sample_pure, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      Finset.notMem_empty, ↓reduceIte, OracleComp.interpret_bind,
      ProbOracleComp.interpret_query, OracleComp.interpret_pure, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_apply]
  rw [hlink]
  exact windowExec_eval κ z

end CslibFrontierTests.Crypto.UCPPTExecution

/-!
## Tests for `MaliciousGMW.CircuitFamily.Simulator` and `CircuitFamily.SimPPT`

External `module`-mode witnesses for `maliciousGMWCircuitFamilySim` and its uniform strict-PPT
certificates across growing `κ`-indexed De Morgan circuit families (`κ = 1, 2, 3` and arbitrary
`κ : ℕ`), party counts `n = 0, 1, 2, 3`, zero-width circuits, wrong-length inputs, unreachable
oversized pre-states, and empty / partial / full static corruption sets:

1. Growing `n`-party bitwise-NOT family (`wIn κ = wOut κ = κ + 1`, `size = n * (κ + 1)`), growing
   2-party bitwise-AND family (`wIn κ = wOut κ = κ + 1`, `size = κ + 1`), and zero-width
   `Circuit.wiring` boundary family, with explicit `ComputableInPolyTime` code witnesses.
2. Concrete simulator component traces: `gmwFamilyExtractInput` (row-major indexing, exact length,
   default `false`, and `gmwFamilyExtractInput_eq_ofFn`), `gmwFamilyPollSubmitted` (status vs.
   non-status reply), `gmwFamilyFlushCorrupt`, `gmwFamilyCorruptOpenReply` (zero barrier, output-bit
   readout `(w - outBase) % wOut` including short-reply fallback and non-output fallback, unopened
   `aborted` vs. `none`), `maliciousGMWCircuitFamilySimHandle_inl` (wrong-length & valid-length
   outer-port queries normalizing an oversized unreachable `DenseAuthState`, and strict no-op on
   valid states), full-corruption `Finset.univ`, partial-corruption `{1}` (honest-party `0` ignored,
   abort propagation, `deliverOpen` flush/extraction/delivery), and `∅` (abort is a no-op).
3. Exact Hop 4 evaluations at `κ = 1, 2, 3` (and arbitrary `κ`): honest-run `PMF.pure true` after
   wrong-length probes via `eval_exec_maliciousGMWCircuitFamilySim_eq_typed`,
   `exec_maliciousGMWAuth_eq`, and `eval_exec_maliciousGMWAuthHonestEnv`; abort separation across
   `∅`, `{0}`, `{1}`, and `Finset.univ`; `eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed`
   with a non-dummy stateful counter adversary; `absorbAdversary_maliciousGMWCircuitFamilySim`; and
   the `n = 0` boundary.
4. Uniform strict-PPT and bound instantiations: `DenseAuthState.computableInPolyTime_*`,
   `computableInPolyTime_gmwFamilyExtractInput`, `maliciousGMWCircuitFamilySim_boundedState`
   (including oversized unreachable states for arbitrary `κ` at `n = 2`, and `n = 0`),
   `polyBounded_maliciousGMWCircuitFamilySim_stateBound`,
   `maliciousGMWCircuitFamilySimCert_boundedState`, `length_reply_maliciousGMWCircuitFamilySim_le`,
   `maliciousGMWCircuitFamilySim_isReplyBounded` (including on a super-polynomial-`wOut` family with
   no `PolynomiallyBounded` hypothesis), `queriesSatisfy_maliciousGMWCircuitFamilySimHandle`,
   `isQueryBounded_maliciousGMWCircuitFamilySimHandle`, `maliciousGMWCircuitFamilySim_polyBounded`,
   `maliciousGMWCircuitFamilySim_isPPT`, unrestricted `isPPT_compSim_maliciousGMWCircuitFamilySim`
   for `n = 1, 2, 3` on `dummyAdversary`, a non-dummy stateful counter adversary (reusing
   `UCPPTWrappers.unaryCodec` and `isOraclePPTOn_forwardAndIncUnary`), and an arbitrary strict-PPT
   adversary, plus `IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) R)`.
-/
namespace CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilySimTests

open Cslib Cslib.Circuits Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPTWrappers

/-! ### 1. Growing uniform circuit families and stateful counter adversary -/

private def simNotProg (m : ℕ) : (k : ℕ) → k ≤ m → Program Boolean.signature m k
  | 0, _ => .empty
  | k + 1, hk =>
    (simNotProg m k (Nat.le_of_succ_le hk)).gate ⟨.not, fun _ => .input ⟨k, hk⟩⟩

private theorem code_simNotProg (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (simNotProg m k hk).code = (List.range k).map fun j => (Boolean.Op.not, [j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [simNotProg, Program.code_gate, code_simNotProg m k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

/-- Growing `n`-party bitwise-NOT family (`wIn κ = wOut κ = κ + 1`, `size = n * (κ + 1)`). -/
private def simNotFamily (n κ : ℕ) :
    Circuit Boolean.signature (n * (κ + 1)) (n * (κ + 1)) where
  size := n * (κ + 1)
  program := simNotProg (n * (κ + 1)) (n * (κ + 1)) le_rfl
  outputs u := .gate u

private def simAndProg (w : ℕ) : (k : ℕ) → k ≤ w → Program Boolean.signature (2 * w) k
  | 0, _ => .empty
  | k + 1, hk =>
    (simAndProg w k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private theorem code_simAndProg (w : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ w),
      (simAndProg w k hk).code = (List.range k).map fun j => (Boolean.Op.and, [j, w + j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [simAndProg, Program.code_gate, code_simAndProg w k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

/-- Growing 2-party bitwise-AND family (`wIn κ = wOut κ = κ + 1`, `size = κ + 1`): both parties
receive the bitwise AND of their `(κ + 1)`-bit inputs. -/
private def simAndFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * (κ + 1)) (2 * (κ + 1)) where
  size := κ + 1
  program := simAndProg (κ + 1) (κ + 1) le_rfl
  outputs u := .gate ⟨u.val % (κ + 1), Nat.mod_lt _ (Nat.succ_pos κ)⟩

/-- Zero-width `n`-party boundary circuit family (`wIn κ = wOut κ = 0`, `size = 0`). -/
private def simZeroFamily (n _ : ℕ) : Circuit Boolean.signature (n * 0) (n * 0) :=
  Circuit.wiring Boolean.signature _root_.id

/-- Exponential-output-width wiring family witnessing that `maliciousGMWCircuitFamilySim`'s global
reply bound needs no `PolynomiallyBounded wOut` hypothesis. -/
private def simExpOutFamily (κ : ℕ) : Circuit Boolean.signature (2 * 1) (2 * 2 ^ κ) :=
  Circuit.wiring Boolean.signature fun _ => ⟨0, by omega⟩

private theorem computable_succWidth :
    ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 1)

private theorem computable_simNotFamily_code (n : ℕ) :
    ComputableInPolyTime (fun κ => (simNotFamily n κ).code) encUnary Boolean.encCode := by
  have hm := ComputableInPolyTime.unary_mul' (.const n) computable_succWidth
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun j => (Boolean.Op.not, [j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hm
      ((ComputableInPolyTime.const Boolean.Op.not).prod
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)) (.const [])))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun u => n * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine (hgates.prod houts).of_enc_eq fun κ => congrArg Boolean.encCode (Prod.ext ?_ ?_)
  · exact code_simNotProg (n * (κ + 1)) (n * (κ + 1)) le_rfl
  · refine List.ext_getElem (by simp [simNotFamily, Circuit.code]) fun u _ _ => ?_
    simp [simNotFamily, Circuit.code, Wire.toNat_gate]

private theorem computable_simAndFamily_code :
    ComputableInPolyTime (fun κ => (simAndFamily κ).code) encUnary Boolean.encCode := by
  have hw := computable_succWidth
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (κ + 1)).map fun j => (Boolean.Op.and, [j, κ + 1 + j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hw
      ((ComputableInPolyTime.const Boolean.Op.and).prod
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.unary_add' (hw.comp (.fst _ _)) (.snd _ _))) (.const []))))
  have hhalf : ComputableInPolyTime
      (fun κ : ℕ => (List.range (κ + 1)).map fun j => 2 * (κ + 1) + j)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hw
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2) (hw.comp (.fst _ _))) (.snd _ _)))
  refine (hgates.prod (ComputableInPolyTime.listAppend' hhalf hhalf)).of_enc_eq fun κ =>
    congrArg Boolean.encCode (Prod.ext (code_simAndProg (κ + 1) (κ + 1) le_rfl) ?_)
  refine List.ext_getElem (by simp [simAndFamily, Circuit.code, Nat.two_mul, Nat.add_assoc])
    fun u hu _ => ?_
  have hu' : u < 2 * (κ + 1) := by
    simpa only [simAndFamily, Circuit.code, List.length_ofFn] using hu
  simp only [simAndFamily, Circuit.code, List.getElem_ofFn, Wire.toNat_gate]
  by_cases hlt : u < κ + 1
  · rw [List.getElem_append_left (by simpa using hlt)]
    simp [Nat.mod_eq_of_lt hlt]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]

private theorem computable_simZeroFamily_code (n : ℕ) :
    ComputableInPolyTime (fun κ => (simZeroFamily n κ).code) encUnary Boolean.encCode :=
  ComputableInPolyTime.const (simZeroFamily n 0).code

/-- Stateful non-dummy adversary forwarding every query on `Q`/`R` while incrementing a unary
activation counter (not `dummyAdversary`). -/
private def countForwardAdv (n : ℕ) (Q R : Type) : Adversary n Q R Q R :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun q c => do
        let r ← ProbOracleComp.query (spec := netSpec Q R) q
        pure (r, c + 1) }

private theorem countForwardAdv_wordHandle_eq {n : ℕ} {Q R : Type} (port : WordPort Q R)
    (p : PPTParam n) (w sw : List Bool) :
    wordHandle (countForwardAdv n Q R) (WordInterface.net port) (WordInterface.net port)
        (fun _ _ => unaryCodec) p ((), w) sw =
      (fun r => (r, encUnary (Decoder.unary.decode sw + 1))) <$>
        (port.reply <$> ProbOracleComp.lowerWith (WordInterface.net port) p.replyBound
          (ProbOracleComp.query (spec := netSpec Q R) (port.queryDecoder.decode w))) := by
  simp only [wordHandle, countForwardAdv, unaryCodec, WordInterface.net, StateT.run,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
  rfl

private theorem countForwardAdv_isPPT (n : ℕ) {Q R : Type} (port : WordPort Q R) :
    (countForwardAdv n Q R).IsPPT port port := by
  refine ⟨{
    codec := fun _ _ => unaryCodec
    init := by
      change IsPPTOn (encPPTParam n) encBits (fun _ => pure (encUnary 0))
      exact (ComputableInPolyTime.const (encUnary 0)).isPPTOn
    handle := by
      refine (isOraclePPTOn_forwardAndIncUnary (n := n)
          (chOut := (WordInterface.net port).Channel) (WordInterface.net port) ()).congr
        fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ _ _ _ => ?_
      rw [countForwardAdv_wordHandle_eq]
      rfl
    normalize := computable_normalize_unary n
    growth := fun _ _ => 1
    growth_poly := PolyBounded.const 1
    preserve := fun p ⟨⟨⟩, w⟩ s result hr => by
      rw [countForwardAdv_wordHandle_eq] at hr
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      let s' : ℕ := s
      change (encUnary (Decoder.unary.decode (encUnary s') + 1)).length ≤ (encUnary s').length + 1
      rw [Decoder.unary.decode_enc s']
      simp only [encUnary_apply, List.length_replicate, le_refl]
  }⟩

/-! ### 2. Concrete simulator component and multi-size (`κ = 1, 2, 3`) trace tests -/

/-- Pure deterministic oracle runner recording issued ideal-network queries in execution order,
returning `none` if any private coin-sampling query were ever issued. -/
private def traceIdeal {n : ℕ} {α : Type}
    (reply : GMWCircuitFamilyIdealQ n → GMWCircuitFamilyIdealR n)
    (prog : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :
    Option (α × List (GMWCircuitFamilyIdealQ n)) :=
  ((OracleComp.interpret (m := StateT (List (GMWCircuitFamilyIdealQ n)) Option)
    (fun q => match q with
      | .inl _ => fun _ => none
      | .inr iq => fun rev => some (reply iq, iq :: rev)) prog).run []).map
    fun (a, rev) => (a, rev.reverse)

/-- `gmwFamilyExtractInput` reads row-major committed bits across `wIn = 0, 2, 3, 4` (corresponding
to `κ = 1, 2, 3` and zero-width), defaults uncommitted/out-of-range slots to `false`, and satisfies
`length_gmwFamilyExtractInput` and `gmwFamilyExtractInput_eq_ofFn`. -/
private example :
    let s : DenseAuthState 2 :=
      ((DenseAuthState.empty 10 true).stepInput 10 1 (.commitInput 3 1 true)).2
    let s' := (s.stepInput 10 1 (.commitInput 5 1 true)).2
    gmwFamilyExtractInput 3 s' 1 = [true, false, true] ∧
    gmwFamilyExtractInput 3 s' 0 = [false, false, false] ∧
    gmwFamilyExtractInput 0 s' 1 = [] ∧
    (gmwFamilyExtractInput 4 s' 1).length = 4 ∧
    gmwFamilyExtractInput 3 s' 1 =
      List.ofFn (fun k : Fin 3 =>
        ((s'.toBoundedAuthState 10).toAuthState.inputVal (gmwInputWire 2 3 1 k) 1).getD false) := by
  have hv : (((DenseAuthState.empty (n := 2) 10 true).stepInput 10 1
      (.commitInput 3 1 true)).2.stepInput 10 1 (.commitInput 5 1 true)).2.Valid 10 :=
    ((DenseAuthState.valid_empty 10 true).stepInput 1 _).stepInput 1 _
  exact ⟨by decide, by decide, by decide, length_gmwFamilyExtractInput 4 _ 1,
    gmwFamilyExtractInput_eq_ofFn 3 hv 1⟩

/-- `gmwFamilyPollSubmitted` extracts `st.submitted` on `.inr (.status st)` and defaults to all
`false` on `.inr .ack` or `.inl none`; `gmwFamilyFlushCorrupt` queries only corrupted parties in
`List.finRange n` order with exact-length extracted inputs. -/
private example :
    let st : SFEStatus 2 :=
      { submitted := ![true, false], delivered := ![false, false], aborted := false }
    let s := ((DenseAuthState.empty (n := 2) 8 true).stepInput 8 1 (.commitInput 2 1 true)).2
    (traceIdeal (fun _ => .inr (.status st)) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 0) =
      some true ∧
    (traceIdeal (fun _ => .inr (.status st)) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 1) =
      some false ∧
    (traceIdeal (fun _ => .inr .ack) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 0) =
      some false ∧
    (traceIdeal (fun _ => .inl none) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 0) =
      some false ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyFlushCorrupt 2 ({1} : Finset (Fin 2)) s) =
      some ((), [.inl (1, .input [true, false])]) ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyFlushCorrupt 2 (∅ : Finset (Fin 2)) s) =
      some ((), []) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `gmwFamilyCorruptOpenReply` trace at `κ = 1` (`wIn = wOut = 2`): zero barrier returns
`some (.opened false)` with zero queries; output wire reads `(w - outBase) % wOut` from
`.inl (some (.output y))`, defaults to `false` on a short reply, and falls back to `s.wires` on a
non-output reply; non-output opened wire reads `s.wires`; unopened wire returns `some .aborted` or
`none`. -/
private example :
    let code := (simAndFamily 1).code
    let M := gmwCodeCap 2 2 code
    let ob := gmwCodeOutBase 2 2 code
    let zb := gmwZeroBarrier 2 2
    let sOpen : DenseAuthState 2 :=
      { DenseAuthState.empty M true with
        wires := List.replicate M (some true)
        opened := List.replicate M (fun _ => true) }
    let sClosed := DenseAuthState.empty (n := 2) M true
    traceIdeal (fun _ => .inl none) (gmwFamilyCorruptOpenReply 2 code sOpen 1 zb) =
      some (some (.opened false), []) ∧
    traceIdeal (fun _ => .inl (some (.output [false, true])))
      (gmwFamilyCorruptOpenReply 2 code sOpen 1 (ob + 3)) =
      some (some (.opened true), [.inl (1, .query)]) ∧
    traceIdeal (fun _ => .inl (some (.output [true])))
      (gmwFamilyCorruptOpenReply 2 code sOpen 1 (ob + 1)) =
      some (some (.opened false), [.inl (1, .query)]) ∧
    traceIdeal (fun _ => .inl none)
      (gmwFamilyCorruptOpenReply 2 code sOpen 1 (ob + 1)) =
      some (some (.opened true), [.inl (1, .query)]) ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyCorruptOpenReply 2 code sOpen 1 0) =
      some (some (.opened true), []) ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyCorruptOpenReply 2 code sClosed 1 0) =
      some (none, []) ∧
    traceIdeal (fun _ => .inl none)
      (gmwFamilyCorruptOpenReply 2 code { sClosed with aborted := true } 1 0) =
      some (some .aborted, []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Outer-port queries (wrong-length and valid-length) normalize an oversized unreachable
`DenseAuthState` to `Valid M` with zero oracle calls for arbitrary `κ : ℕ` at `n = 2`, and act as
a strict no-op on already-valid states. -/
private example (κ : ℕ) (Cset : Finset (Fin 2)) (payload : List Bool) :
    let w := fun k => k + 1
    let M := gmwCircuitFamilyCap 2 w w simAndFamily κ
    let bogus : DenseAuthState 2 :=
      { wires := List.replicate (M + 50) (some true)
        wireCmd := List.replicate (M + 50) (fun _ => some (.gate (.not (M + 999)))) }
    let sValid := DenseAuthState.empty (n := 2) M (decide Cset.Nonempty)
    (maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset (.inl (1, .input payload))).run
        bogus = pure (.inl none, bogus.normalizeCap M) ∧
    (bogus.normalizeCap M).Valid M ∧
    (encDenseAuthState 2 (bogus.normalizeCap M)).length ≤ denseAuthStateBound 2 M ∧
    (maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset (.inl (1, .input payload))).run
        sValid = pure (.inl none, sValid) := by
  intro w M bogus sValid
  have hrun := maliciousGMWCircuitFamilySimHandle_inl 2 w w simAndFamily κ Cset 1 (.input payload)
    bogus
  have hmem : (Sum.inl none, bogus.normalizeCap M) ∈ OracleComp.support
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset
        (.inl (1, .input payload))).run bogus) := by
    rw [hrun]
    simp [OracleComp.support, M]
  exact ⟨hrun,
    (allOut_maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset _ bogus _ hmem).1,
    maliciousGMWCircuitFamilySim_boundedState 2 w w simAndFamily κ Cset _ bogus hmem,
    maliciousGMWCircuitFamilySimHandle_inl_of_valid 2 w w simAndFamily κ Cset 1 (.input payload)
      (DenseAuthState.valid_empty M _)⟩

/-- Concrete handler traces at `κ = 1`: full-corruption `Finset.univ` steps locally with zero
ideal queries; partial-corruption `{1}` ignores honest-party `0`, propagates `.abort`, and on a
newly opened `deliverOpen` flushes party `1`'s extracted input and sends `.deliver 1`; `∅` treats
`.abort` as a non-aborting no-op (only polling status). -/
private example :
    let w := fun k => k + 1
    let M1 := gmwCodeCap 2 2 (simAndFamily 1).code
    let s0 := DenseAuthState.empty (n := 2) M1 true
    let stNone : GMWCircuitFamilyIdealR 2 :=
      .inr (.status
        { submitted := ![false, false], delivered := ![false, false], aborted := false })
    let sReady : DenseAuthState 2 :=
      { (s0.stepInput M1 1 (.commitInput 2 1 true)).2 with
        wires := List.replicate M1 (some false)
        openVote := List.replicate M1 (fun _ _ => true) }
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 Finset.univ
        (.inr (.inr (.inr .abort)))).run s0)).map (fun p => (p.1.2.aborted, p.2)) =
      some (true, []) ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 {1}
        (.inr (.inr (.inl (0, .commitInput 0 0 true))))).run s0)).map Prod.snd =
      some [] ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 {1}
        (.inr (.inr (.inr .abort)))).run s0)).map (fun p => (p.1.2.aborted, p.2)) =
      some (true, [.inr .query, .inr .abort]) ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 ∅
        (.inr (.inr (.inr .abort)))).run (DenseAuthState.empty M1 false))).map
        (fun p => (p.1.2.aborted, p.2)) =
      some (false, [.inr .query]) ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 {1}
        (.inr (.inr (.inr (.deliverOpen 0 1))))).run sReady)).map Prod.snd =
      some [.inr .query, .inl (1, .input [true, false]), .inr (.deliver 1)] := by
  have h1u : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h0u : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h1ne : ({1} : Finset (Fin 2)).Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have h0n1 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  dsimp only [maliciousGMWCircuitFamilySimHandle, StateT.run]
  simp only [↓reduceIte, h1u, h0u, h1ne, h0n1, Finset.not_nonempty_empty,
    DenseAuthState.normalizeCap_eq, DenseAuthState.syncHonest_eq]
  exact ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- Strictly growing wire capacities across `κ = 1, 2, 3` (non-degenerate growing-circuit check). -/
private example :
    let w := fun k => k + 1
    gmwCircuitFamilyCap 2 w w simAndFamily 1 < gmwCircuitFamilyCap 2 w w simAndFamily 2 ∧
    gmwCircuitFamilyCap 2 w w simAndFamily 2 < gmwCircuitFamilyCap 2 w w simAndFamily 3 := by
  simp only [gmwCircuitFamilyCap_eq_code]
  decide

/-! ### 3. Concrete Hop 4 execution bridges (`κ = 1, 2, 3`, abort separation, `compSim`) -/

private def simSfeOutputToBitString (w : ℕ) : SFEOutput (List Bool) → SFEOutput (BitString w)
  | .output v => .output (BitString.ofList w v)
  | .aborted => .aborted

/-- Wrap `maliciousGMWAuthHonestEnv` into a `List Bool` circuit-family environment preceded by a
wrong-length empty-input probe on both the honest party port and the routed adversary port. -/
private def simProbedHonestEnv (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) := fun κ z => do
  let _ ← queryParty target (.input [])
  let _ ← queryAdv (.inl (target, .input []))
  ProbOracleComp.simulate (fun q => match q with
    | .inl (i, xi) =>
      Option.map (simSfeOutputToBitString (wOut κ)) <$>
        ProbOracleComp.query (Sum.inl (i, sfeInputOfBitString xi))
    | .inr (.inl (i, xi)) =>
      Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id <$>
        ProbOracleComp.query (Sum.inr (.inl (i, sfeInputOfBitString xi)))
    | .inr (.inr cq) =>
      Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id <$>
        ProbOracleComp.query (Sum.inr (.inr cq)))
    (maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z)

private theorem eval_exec_sim_probedHonestEnv {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n)
    (κ : ℕ) (hpos : wIn κ ≠ 0) (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (maliciousGMWCircuitFamilySim n wIn wOut C) ∅
        (simProbedHonestEnv n wIn wOut C x target) κ z).eval = PMF.pure true := by
  rw [eval_exec_maliciousGMWCircuitFamilySim_eq_typed, ← exec_maliciousGMWAuth_eq]
  have hin : ∀ xi : SFEInput (BitString (wIn κ)),
      sfeInputToBitString? (wIn κ) (sfeInputOfBitString xi) = some xi := fun xi => by
    cases xi <;> simp [sfeInputOfBitString, sfeInputToBitString?, BitString.ofList_ofFn]
  have hopt : ∀ o : Option (SFEOutput (BitString (wOut κ))),
      (o.map sfeOutputOfBitString).map (simSfeOutputToBitString (wOut κ)) = o := fun o => by
    rcases o with _ | (_ | _) <;>
      simp [sfeOutputOfBitString, simSfeOutputToBitString, BitString.ofList_ofFn]
  have hsum : ∀ r : GMWAuthRealR n (wOut κ),
      Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id
        (Sum.map (Option.map sfeOutputOfBitString) _root_.id r) = r := fun r => by
    cases r <;> simp [hopt]
  have henv : gmwToTypedRealEnv (wIn κ) (wOut κ) (simProbedHonestEnv n wIn wOut C x target) κ z =
      maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z := by
    have hnil : sfeInputToBitString? (wIn κ) (.input []) = none := by
      simp [sfeInputToBitString?, hpos.symm]
    dsimp only [gmwToTypedRealEnv, simProbedHonestEnv]
    simp only [ProbOracleComp.simulate_bind, queryParty, queryAdv, ProbOracleComp.simulate_query,
      hnil, pure_bind, ProbOracleComp.simulate_simulate]
    refine Eq.trans (congrArg (ProbOracleComp.simulate · _) (funext fun q => ?_))
      (ProbOracleComp.simulate_query_self _)
    rcases q with ⟨_, _⟩ | (⟨_, _⟩ | _) <;>
      simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, hin, Functor.map_map,
        hopt, hsum]
  rw [exec_dummyAdversary, henv, ← exec_dummyAdversary]
  exact eval_exec_maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z

/-- Concrete Hop 4 multi-size evaluations at `κ = 1, 2, 3` on `simAndFamily` (2-party) and
`simNotFamily 3` (3-party), returning `PMF.pure true` after wrong-length probes. -/
private example (z : List Bool) :
    let w := fun k => k + 1
    let x2 : (κ : ℕ) → Fin 2 → BitString (κ + 1) := fun _ i j => i.val == 0 || j.val % 2 == 1
    let x3 : (κ : ℕ) → Fin 3 → BitString (κ + 1) := fun _ i j => (i.val + j.val) % 2 == 0
    (∀ κ ∈ ([1, 2, 3] : List ℕ),
      (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol
        (maliciousGMWCircuitFamilySim 2 w w simAndFamily) ∅
        (simProbedHonestEnv 2 w w simAndFamily x2 0) κ z).eval = PMF.pure true) ∧
    (∀ κ ∈ ([1, 2, 3] : List ℕ),
      (exec (fsfeCircuitFamily 3 w w (simNotFamily 3)).toProtocol
        (maliciousGMWCircuitFamilySim 3 w w (simNotFamily 3)) ∅
        (simProbedHonestEnv 3 w w (simNotFamily 3) x3 2) κ z).eval = PMF.pure true) :=
  ⟨fun κ _ => eval_exec_sim_probedHonestEnv _ _ _ _ 0 κ (Nat.succ_ne_zero κ) z,
   fun κ _ => eval_exec_sim_probedHonestEnv _ _ _ _ 2 κ (Nat.succ_ne_zero κ) z⟩

private def simAbortEnv (target : Fin 2) (expected : Option (SFEOutput (List Bool))) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2) := fun _ _ => do
  let _ ← queryAdv (.inl (0, .input []))
  let _ ← queryAdv (.inr (.inr (.inr .abort)))
  let out ← queryParty target .query
  return decide (out = expected)

/-- `compSim` Hop 4 with `countForwardAdv`, direct `absorbAdversary_maliciousGMWCircuitFamilySim`,
and `n = 0` boundary checks. -/
private example (κ : ℕ) (z : List Bool) :
    let w := fun k => k + 1
    let A := countForwardAdv 2 (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2)
    let S := maliciousGMWCircuitFamilySim 2 w w simAndFamily
    let Z := simAbortEnv 1 (some .aborted)
    (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol (compSim S A) {0} Z κ z).eval =
      (exec (fsfe (Cslib.Crypto.Protocols.MPC.circuitFunctionality
          2 (w κ) (w κ) (simAndFamily κ))).toProtocol
        (compSim (maliciousGMWAuthSim 2 (w κ) (w κ) (simAndFamily κ))
          (gmwToTypedAdv 2 (w κ) (w κ) A))
        {0} (sfePartyToTypedEnv (w κ) (w κ) Z) κ z).eval ∧
    absorbAdversary {1} (maliciousGMWAuthSim 2 (w κ) (w κ) (simAndFamily κ))
        (gmwToTypedRealEnv (w κ) (w κ) Z) κ z =
      sfeToTypedEnv (w κ) (w κ) (absorbAdversary {1} S Z) κ z ∧
    (exec (fsfeCircuitFamily 0 w w (simNotFamily 0)).toProtocol
        (maliciousGMWCircuitFamilySim 0 w w (simNotFamily 0)) ∅
        (fun _ _ => pure true) κ z).eval =
      (exec (fsfe (Cslib.Crypto.Protocols.MPC.circuitFunctionality
          0 (w κ) (w κ) (simNotFamily 0 κ))).toProtocol
        (maliciousGMWAuthSim 0 (w κ) (w κ) (simNotFamily 0 κ)) ∅
        (gmwToTypedRealEnv (w κ) (w κ) (fun _ _ => pure true)) κ z).eval :=
  ⟨eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed 2 _ _ simAndFamily _ {0} _ κ z,
   absorbAdversary_maliciousGMWCircuitFamilySim 2 _ _ simAndFamily {1} _ κ z,
   eval_exec_maliciousGMWCircuitFamilySim_eq_typed 0 _ _ (simNotFamily 0) ∅ _ κ z⟩

private theorem eval_exec_simAbortEnv (Cset : Finset (Fin 2)) (target : Fin 2) (κ : ℕ)
    (z : List Bool) :
    let w := fun k => k + 1
    let expected : Option (SFEOutput (List Bool)) :=
      if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none
    (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol
        (maliciousGMWCircuitFamilySim 2 w w simAndFamily) Cset
        (simAbortEnv target expected) κ z).eval = PMF.pure true := by
  intro w expected
  rw [eval_exec_maliciousGMWCircuitFamilySim_eq_typed, ← exec_maliciousGMWAuth_eq,
    exec_dummyAdversary]
  let a₀ : AuthGMWState 2 :=
    { cap := gmwCapVal 2 (w κ) (w κ) (simAndFamily κ), canAbort := decide Cset.Nonempty }
  let a₁ : AuthGMWState 2 := (a₀.onBackdoor .abort).2
  have ha₁ : a₁ = { a₀ with aborted := decide Cset.Nonempty } := by
    dsimp only [a₁, a₀, AuthGMWState.onBackdoor]
    cases decide Cset.Nonempty <;> simp
  have hbad : ([] : List Bool).length ≠ κ + 1 := by simp
  have hab := gmwRealMachine_handle_inr_inr_inr_inr (simAndFamily κ) κ Cset .abort
    (fun _ => false) a₀
  have hq : ((gmwRealMachine 2 (κ + 1) (κ + 1) (simAndFamily κ) κ Cset).handle
        (.inl (target, .query))).run (gmwRealState (simAndFamily κ) κ Cset (fun _ => false) a₁) =
      pure (if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none,
        gmwRealState (simAndFamily κ) κ Cset (fun _ => false) a₁) := by
    by_cases ht : target ∈ Cset
    · rw [ite_eq_left ht]
      exact gmwRealMachine_handle_inl_mem (simAndFamily κ) κ Cset ht .query (fun _ => false) a₁
    · rw [ite_eq_right ht, gmwRealMachine_handle_inl_notMem_query (simAndFamily κ) κ Cset ht _ a₁
        (by simp [ha₁, a₀, w]) (fun _ _ h => by simp [ha₁, a₀] at h),
        gmwDecodedOpenOut_of_not_all fun h => by
          have := h (gmwZeroBarrier 2 (κ + 1)) (mem_gmwPartyOpenWires_iff.mpr (.inl rfl))
          simp [ha₁, a₀] at this]
      simp [ha₁]
  dsimp only [a₁] at hq
  dsimp only [Machine.run, Machine.link, gmwToTypedRealEnv, simAbortEnv, queryAdv, queryParty, w]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, sfeInputToBitString?, hbad, ↓reduceIte, pure_bind,
    show (corruptRouter Cset
        (maliciousGMWAuthProtocol 2 (κ + 1) (κ + 1) (simAndFamily κ) κ Cset)).init =
      pure (gmwRealState (simAndFamily κ) κ Cset (fun _ => false) a₀) from
      gmwRealMachine_init (simAndFamily κ) κ Cset,
    ProbOracleComp.sample_pure, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
    Machine.runFrom_pure, hab, map_pure, Prod.map_apply, id_eq, hq]
  have hdec : decide (Option.map (@sfeOutputOfBitString (κ + 1))
      (if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none) =
      expected) = true := by
    dsimp only [expected]
    by_cases ht : target ∈ Cset <;> by_cases hne : Cset.Nonempty <;>
      simp [ht, hne, sfeOutputOfBitString]
  change (Machine.closeProgram (pure _)).eval = PMF.pure true
  rw [hdec]
  simp

/-- Abort separation across `∅`, `{0}`, `{1}`, and `Finset.univ` for every `κ : ℕ` in the ideal
world with `maliciousGMWCircuitFamilySim`. -/
private example (κ : ℕ) (z : List Bool) :
    let w := fun k => k + 1
    let run (Cset : Finset (Fin 2)) (t : Fin 2) (e : Option (SFEOutput (List Bool))) :=
      (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol
        (maliciousGMWCircuitFamilySim 2 w w simAndFamily) Cset (simAbortEnv t e) κ z).eval
    run ∅ 1 none = PMF.pure true ∧
    run {0} 1 (some .aborted) = PMF.pure true ∧
    run {1} 0 (some .aborted) = PMF.pure true ∧
    run {1} 1 none = PMF.pure true ∧
    run Finset.univ 1 none = PMF.pure true :=
  ⟨by simpa using eval_exec_simAbortEnv ∅ 1 κ z,
   by simpa using eval_exec_simAbortEnv {0} 1 κ z,
   by simpa using eval_exec_simAbortEnv {1} 0 κ z,
   by simpa using eval_exec_simAbortEnv {1} 1 κ z,
   by simpa using eval_exec_simAbortEnv Finset.univ 1 κ z⟩

/-! ### 4. Uniform `IsPPT`, `boundedState`, `IsReplyBounded`, and unrestricted `compSim` -/

/-- `Adversary.IsPPT`, global `Machine.IsReplyBounded` (including exponential `wOut`),
`PolyBounded`, and unrestricted `isPPT_compSim` for `n = 1, 2, 3`, zero-width, `dummyAdversary`
(at `n = 2`), and non-dummy stateful `countForwardAdv` (at `n = 1, 2, 3`). -/
private example :
    let w := fun k => k + 1
    let z0 := fun _ : ℕ => 0
    (maliciousGMWCircuitFamilySim 1 w w (simNotFamily 1)).IsPPT
      (sfeFamilyIdealNetPort 1) (gmwCircuitFamilyRealNetPort 1) ∧
    (maliciousGMWCircuitFamilySim 2 w w simAndFamily).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    (maliciousGMWCircuitFamilySim 3 w w (simNotFamily 3)).IsPPT
      (sfeFamilyIdealNetPort 3) (gmwCircuitFamilyRealNetPort 3) ∧
    (maliciousGMWCircuitFamilySim 2 z0 z0 (simZeroFamily 2)).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    Machine.IsReplyBounded (maliciousGMWCircuitFamilySim 2 (fun _ => 1) (fun κ => 2 ^ κ)
        simExpOutFamily)
      (WordInterface.net (sfeFamilyIdealNetPort 2))
      (WordInterface.net (gmwCircuitFamilyRealNetPort 2)) ∧
    (maliciousGMWCircuitFamilySim 2 w w simAndFamily).PolyBounded (Polynomial.C 4) ∧
    (compSim (maliciousGMWCircuitFamilySim 2 w w simAndFamily)
        (dummyAdversary 2 _ _)).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    (compSim (maliciousGMWCircuitFamilySim 1 w w (simNotFamily 1))
        (countForwardAdv 1 _ _)).IsPPT
      (sfeFamilyIdealNetPort 1) (gmwCircuitFamilyRealNetPort 1) ∧
    (compSim (maliciousGMWCircuitFamilySim 2 w w simAndFamily)
        (countForwardAdv 2 _ _)).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    (compSim (maliciousGMWCircuitFamilySim 3 w w (simNotFamily 3))
        (countForwardAdv 3 _ _)).IsPPT
      (sfeFamilyIdealNetPort 3) (gmwCircuitFamilyRealNetPort 3) :=
  ⟨maliciousGMWCircuitFamilySim_isPPT 1 (simNotFamily 1) computable_succWidth
      (computable_simNotFamily_code 1),
   maliciousGMWCircuitFamilySim_isPPT 2 simAndFamily computable_succWidth
      computable_simAndFamily_code,
   maliciousGMWCircuitFamilySim_isPPT 3 (simNotFamily 3) computable_succWidth
      (computable_simNotFamily_code 3),
   maliciousGMWCircuitFamilySim_isPPT 2 (simZeroFamily 2) (.const 0)
      (computable_simZeroFamily_code 2),
   maliciousGMWCircuitFamilySim_isReplyBounded 2 _ _ simExpOutFamily,
   maliciousGMWCircuitFamilySim_polyBounded 2 _ _ simAndFamily,
   isPPT_compSim_maliciousGMWCircuitFamilySim 2 simAndFamily computable_succWidth
      computable_simAndFamily_code _ (Adversary.isPPT_dummyAdversary 2 _),
   isPPT_compSim_maliciousGMWCircuitFamilySim 1 (simNotFamily 1) computable_succWidth
      (computable_simNotFamily_code 1) _ (countForwardAdv_isPPT 1 _),
   isPPT_compSim_maliciousGMWCircuitFamilySim 2 simAndFamily computable_succWidth
      computable_simAndFamily_code _ (countForwardAdv_isPPT 2 _),
   isPPT_compSim_maliciousGMWCircuitFamilySim 3 (simNotFamily 3) computable_succWidth
      (computable_simNotFamily_code 3) _ (countForwardAdv_isPPT 3 _)⟩

/-- Direct checks for `maliciousGMWCircuitFamilySimCert_boundedState`,
`polyBounded_maliciousGMWCircuitFamilySim_stateBound`,
`length_reply_maliciousGMWCircuitFamilySim_le`, `queriesSatisfy`, `isQueryBounded`, and `n = 0`
`boundedState` and `WordPort` emptiness. -/
private example (p : PPTParam 2) (q : GMWCircuitFamilyRealQ 2) (s : DenseAuthState 2)
    (s0 : DenseAuthState 0) (q0 : GMWCircuitFamilyRealQ 0) :
    let w := fun k => k + 1
    let cert := maliciousGMWCircuitFamilySimCert 2 simAndFamily computable_succWidth
      computable_simAndFamily_code
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => denseAuthStateBound 2 (gmwCircuitFamilyCap 2 w w simAndFamily p.secParam)) ∧
    (∀ y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort 2)) p.replyBound
          (((maliciousGMWCircuitFamilySim 2 w w simAndFamily p.secParam p.corrupted).handle q).run
            s)),
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        denseAuthStateBound 2 (gmwCircuitFamilyCap 2 w w simAndFamily p.secParam)) ∧
    (∀ y ∈ OracleComp.support
        ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily p.secParam p.corrupted q).run s),
      ((gmwCircuitFamilyRealNetPort 2).reply y.1).length ≤ 20) ∧
    (∀ y ∈ OracleComp.support
        ((maliciousGMWCircuitFamilySimHandle 0 w w (simNotFamily 0) p.secParam ∅ q0).run s0),
      (encDenseAuthState 0 y.2).length ≤
        denseAuthStateBound 0 (gmwCircuitFamilyCap 0 w w (simNotFamily 0) p.secParam)) ∧
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily p.secParam p.corrupted q).run s) ∧
    OracleComp.IsQueryBounded
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily p.secParam p.corrupted q).run s) 4 ∧
    (∀ R : Type, IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) R)) :=
  ⟨polyBounded_maliciousGMWCircuitFamilySim_stateBound 2 simAndFamily
      (computableInPolyTime_gmwCircuitFamilyCap_unary 2 computable_succWidth
        computable_simAndFamily_code).polynomiallyBounded,
   fun _ hy => maliciousGMWCircuitFamilySimCert_boundedState 2 simAndFamily computable_succWidth
      computable_simAndFamily_code p q s hy,
   fun _ hy => length_reply_maliciousGMWCircuitFamilySim_le 2 _ _ simAndFamily p.secParam
      p.corrupted q s hy,
   fun _ hy => maliciousGMWCircuitFamilySim_boundedState 0 _ _ (simNotFamily 0) p.secParam ∅ q0 s0
      hy,
   queriesSatisfy_maliciousGMWCircuitFamilySimHandle 2 _ _ simAndFamily p.secParam p.corrupted q s,
   isQueryBounded_maliciousGMWCircuitFamilySimHandle 2 _ _ simAndFamily p.secParam p.corrupted q s,
   fun _ => ⟨fun wp => (wp.queryDecoder.decode []).1.elim0⟩⟩

/-- Direct checks for the `DenseAuthState` and `gmwFamilyExtractInput` polynomial-time certificates
(including `n = 0` for `evalWireOp` and `syncHonest`, exponential binary-encoded `wIn κ = 2 ^ κ` for
`syncHonest` at `n = 2`, and `polyBounded_maliciousGMWCircuitFamilySim_stateBound` under a pure
`PolynomiallyBounded` capacity premise with no computability hypothesis, including an arbitrary
non-uniform `b : ℕ → Bool` growing wiring family). -/
private example (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C)) (b : ℕ → Bool) :
    let w := fun κ : ℕ => κ + 1
    let Cnonunif : (κ : ℕ) → Circuit Boolean.signature (2 * w κ) (2 * w κ) := fun κ =>
      Circuit.wiring Boolean.signature fun u =>
        if b κ then u else ⟨0, Nat.mul_pos (by decide) (Nat.succ_pos κ)⟩
    ComputableInPolyTime
      (fun s : DenseAuthState 0 => s.evalWireOp 0 (.gate (.const true)))
      (encDenseAuthState 0) (encSilentOption encBool) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 2 => s.stepInput 8 0 (.queryWire 0))
      (encDenseAuthState 2) (encProd (authGMWPartyPort 2).reply (encDenseAuthState 2)) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 2 => s.stepBackdoor 8 .abort)
      (encDenseAuthState 2) (encProd (authGMWBackPort 2).reply (encDenseAuthState 2)) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 0 => s.syncHonest 2 0 [] Fin.elim0 ∅ Fin.elim0)
      (encDenseAuthState 0) (encDenseAuthState 0) ∧
    ComputableInPolyTime
      (fun p : ℕ × DenseAuthState 2 =>
        p.2.syncHonest (p.1 + 1) (2 ^ p.1) [] (fun _ => []) {1} (fun _ => true))
      (encProd encUnary (encDenseAuthState 2)) (encDenseAuthState 2) ∧
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam)) ∧
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => denseAuthStateBound 2 (gmwCircuitFamilyCap 2 w w Cnonunif p.secParam)) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 2 => gmwFamilyExtractInput 3 s 1)
      (encDenseAuthState 2) encBits :=
  ⟨DenseAuthState.computableInPolyTime_evalWireOp 0 .id' (.const 0) (.const _),
   DenseAuthState.computableInPolyTime_stepInput 2 (.const 8) (.const 0) (.const _) .id',
   DenseAuthState.computableInPolyTime_stepBackdoor 2 (.const 8) (.const _) .id',
   DenseAuthState.computableInPolyTime_syncHonest 0 (.const 2) (.const 0) (.const [])
      (.const Fin.elim0) (.const ∅) (.const Fin.elim0) .id',
   DenseAuthState.computableInPolyTime_syncHonest 2
      (computable_succWidth.comp (.fst _ _))
      (ComputableInPolyTime.binary_two_pow.comp (.fst _ _))
      (.const []) (.const fun _ => []) (.const {1}) (.const fun _ => true) (.snd _ _),
   polyBounded_maliciousGMWCircuitFamilySim_stateBound n C hcap,
   polyBounded_maliciousGMWCircuitFamilySim_stateBound 2 _
      (polynomiallyBounded_iff_le.mpr ⟨8, 1, fun κ => by
        simp only [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
          Circuit.code, Circuit.wiring, Program.code, List.length_nil, List.length_ofFn, pow_one]
        omega⟩),
   computableInPolyTime_gmwFamilyExtractInput 2 (.const 3) .id' (.const 1)⟩

end CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilySimTests

/-!
## Tests for `MaliciousGMW.CircuitFamily.Realize`

External `module`-mode witnesses for the four-hop zero-error execution equality, call-bounded
statistical realization, concrete `RuntimeBudget` and asymptotic strict-PPT emulation,
`Computational.Realizes`, `Computational.BoundedEmulation`, closed strict-PPT execution laws, and
negative separations of `CircuitFamily/Realize.lean`:

1. Growing 2-party bitwise AND/OR family (`realizeAndOrFamily`, `wIn κ = wOut κ = κ + 1`,
   `size = 2 * (κ + 1)`, exercising the 3-wire `OR` expansion (`(a ⊕ b) ⊕ (a ∧ b)`) and distinct
   per-party outputs), unbounded gate-count growth, failure of global `Machine.IsReplyBounded` on
   `fsfeCircuitFamily`, and an exponential-input-width non-uniform wiring family
   (`realizeExpInConstOutFamily`, `wIn κ = 2 ^ κ`, `wOut κ = 1`).
2. Concrete `decide` / `decide +kernel` evaluation traces at `κ = 0, 1, 2`: non-locking rejection
   of short and long wrong-length inputs (and duplicate-input ignoring), end-to-end `DenseAuthState`
   and `SFEFamilyState` agreement with `circuitFamilyEval`, and selective abort preserving party
   `0`'s already-delivered output while aborting undelivered party `1` (vs. no-op abort when
   `canAbort = false`).
3. Four-hop real-world `eval_exec` checks (honest-run completeness after wrong-length probes, abort
   separation across `∅`, `{0}`, `{1}`, and full corruption, `n = 3` dishonest-majority `{0, 1}` and
   `{1, 2}`, stateful `countForwardAdv`, and `n = 0`), plus `RealizesWithin` and `Realizes` on
   uniform, exponential-output, and non-uniform families.
4. Non-vacuous concrete and asymptotic strict-PPT instantiations of every public declaration across
   `n = 1, 2, 3` and zero-width `simZeroFamily`, including `dummyAdversary`, globally reply-bounded
   stateful `countForwardAdv`, a non-globally-reply-bounded echoing adversary `echoBitsAdv` with an
   auxiliary-input-reading `HasPolyRequestCost` environment and growing unary sampler, extracted
   `RuntimeBudget.IsPolynomial` schedules, and `BoundedEmulation.exists_efficient_exec`.
5. Negative separation witnesses with exact advantage `1` against every (even unbounded,
   randomized, activated) simulator `S`: `brokenEagerOutputProtocol` (refuting `EmulatesOn`,
   `Computational.Realizes`, `ConcreteEmulates` for every bound `< 1`, `Profile.execCut`
   `EmulatesOn`, `BoundedEmulation`, and `UC.Realizes`, across empty and partial corruptions) and
   wrong-circuit separation (`realizeAndOrFamily` vs. `simAndFamily` at `κ = 0, 1, 2`, and growing
   identity vs. swap wiring for every `κ : ℕ`).
-/
namespace CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilyRealizeTests

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT
open CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilySimTests
open scoped NNReal

/-! ### 1. Growing AND/OR family and exponential-input non-uniform boundary family -/

private def appendOrProg (w : ℕ) (base : Program Boolean.signature (2 * w) w) :
    (k : ℕ) → k ≤ w → Program Boolean.signature (2 * w) (w + k)
  | 0, _ => base
  | k + 1, hk =>
    (appendOrProg w base k (Nat.le_of_succ_le hk)).gate
      ⟨.or, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private theorem code_appendOrProg (w : ℕ) (base : Program Boolean.signature (2 * w) w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      (appendOrProg w base k hk).code =
        base.code ++ (List.range k).map fun j => (Boolean.Op.or, [j, w + j])
  | 0, _ => by simp [appendOrProg]
  | k + 1, hk => by
    rw [appendOrProg, Program.code_gate, code_appendOrProg w base k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

/-- Growing 2-party bitwise AND/OR family (`wIn κ = wOut κ = κ + 1`, `size = 2 * (κ + 1)`): party
`0` receives `x₀ && x₁` and party `1` receives `x₀ || x₁` (exercising the 3-wire `OR` expansion). -/
private def realizeAndOrFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * (κ + 1)) (2 * (κ + 1)) where
  size := (κ + 1) + (κ + 1)
  program := appendOrProg (κ + 1) (simAndProg (κ + 1) (κ + 1) le_rfl) (κ + 1) le_rfl
  outputs u := .gate ⟨u.val, by omega⟩

private theorem computable_realizeAndOrFamily_code :
    ComputableInPolyTime (fun κ => (realizeAndOrFamily κ).code) encUnary Boolean.encCode := by
  have hw := computable_succWidth
  have h2w := ComputableInPolyTime.unary_mul' (.const 2) hw
  have hmk (op : Boolean.Op) : ComputableInPolyTime
      (fun κ : ℕ => (List.range (κ + 1)).map fun j => (op, [j, κ + 1 + j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hw
      ((ComputableInPolyTime.const op).prod
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.unary_add' (hw.comp (.fst _ _)) (.snd _ _))) (.const []))))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (2 * (κ + 1))).map fun u => 2 * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate h2w
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (h2w.comp (.fst _ _)) (.snd _ _)))
  refine ((ComputableInPolyTime.listAppend' (hmk .and) (hmk .or)).prod houts).of_enc_eq fun κ =>
    congrArg Boolean.encCode (Prod.ext ?_ ?_)
  · change (appendOrProg (κ + 1) (simAndProg (κ + 1) (κ + 1) le_rfl) (κ + 1) le_rfl).code = _
    rw [code_appendOrProg, code_simAndProg]
  · refine List.ext_getElem ?_ fun u _ _ => ?_
    · simp only [realizeAndOrFamily, Circuit.code, List.length_ofFn, List.length_map,
        List.length_range]
    · simp only [realizeAndOrFamily, Circuit.code, List.getElem_ofFn, List.getElem_map,
        List.getElem_range, Wire.toNat_gate]

/-- Exponential-input-width (`wIn κ = 2 ^ κ`), constant-output-width (`wOut κ = 1`), arbitrarily
non-uniform 2-party wiring family testing pure `PolynomiallyBounded wOut` premises. -/
private def realizeExpInConstOutFamily (b : ℕ → Bool) (κ : ℕ) :
    Circuit Boolean.signature (2 * 2 ^ κ) (2 * 1) :=
  Circuit.wiring Boolean.signature fun _ =>
    if b κ then ⟨0, by positivity⟩
    else ⟨2 ^ κ, by
      have := Nat.two_pow_pos κ
      omega⟩

/-- Genuinely growing, unbounded gate count and wire capacity of `realizeAndOrFamily`, and failure
of global `Machine.IsReplyBounded` on `fsfeCircuitFamily` (so reachable `ReplyCap` is essential). -/
private example :
    let w := fun κ : ℕ => κ + 1
    (∀ κ, (realizeAndOrFamily κ).size < (realizeAndOrFamily (κ + 1)).size) ∧
    (∀ B, ∃ κ, B < (realizeAndOrFamily κ).size) ∧
    gmwCircuitFamilyCap 2 w w realizeAndOrFamily 0 <
      gmwCircuitFamilyCap 2 w w realizeAndOrFamily 1 ∧
    gmwCircuitFamilyCap 2 w w realizeAndOrFamily 1 <
      gmwCircuitFamilyCap 2 w w realizeAndOrFamily 2 ∧
    ¬ Machine.IsReplyBounded (fsfeCircuitFamily 2 w w realizeAndOrFamily).toProtocol
      WordInterface.empty (WordInterface.protocol (sfeFamilyPartyPort 2) (sfeBackPort 2)) := by
  refine ⟨fun κ => ?_, fun B => ⟨B, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [realizeAndOrFamily]
    omega
  · dsimp only [realizeAndOrFamily]
    omega
  · simp only [gmwCircuitFamilyCap_eq_code]
    decide
  · simp only [gmwCircuitFamilyCap_eq_code]
    decide
  · rw [fsfeCircuitFamily_isReplyBounded_iff]
    rintro ⟨B, hB⟩
    have := hB B
    omega

/-! ### 2. Concrete `decide` evaluation, wrong-length, and selective-abort traces (`κ = 0, 1, 2`) -/

/-- Injective projection into `Option (Option (List Bool))` so kernel `decide` reduces concrete
`SFEOutput` traces without unfolding the unexposed derived `SFEOutput` `DecidableEq` instance. -/
private def sfeOutToOpt : Option (SFEOutput (List Bool)) → Option (Option (List Bool))
  | none => none
  | some .aborted => some none
  | some (.output v) => some (some v)

private theorem sfeOutToOpt_injective : Function.Injective sfeOutToOpt := by
  rintro (_ | (_ | _)) (_ | (_ | _)) h <;> simp_all [sfeOutToOpt]

private def traceToOpt
    (t : Option (SFEOutput (List Bool)) × Option (SFEOutput (List Bool)) × Bool) :
    Option (Option (List Bool)) × Option (Option (List Bool)) × Bool :=
  (sfeOutToOpt t.1, sfeOutToOpt t.2.1, t.2.2)

private theorem trace_eq_of_opt
    {t₁ t₂ : Option (SFEOutput (List Bool)) × Option (SFEOutput (List Bool)) × Bool}
    (h : traceToOpt t₁ = traceToOpt t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  simp only [traceToOpt, Prod.mk.injEq] at h ⊢
  exact ⟨sfeOutToOpt_injective h.1, sfeOutToOpt_injective h.2.1, h.2.2⟩

private def runDenseGMW2 (wIn : ℕ) (code : Cslib.Complexity.CircuitCode) (canAbort : Bool)
    (x0 x1 : List Bool) (deliver : List (Fin 2)) (doAbort : Bool) :
    Option (SFEOutput (List Bool)) × Option (SFEOutput (List Bool)) × Bool :=
  let M := gmwCodeCap 2 wIn code
  let s0 := DenseAuthState.empty (n := 2) M canAbort
  let s1 := (gmwCodePartyCmds 2 wIn code 0 x0).foldl (fun s c => (s.stepInput M 0 c).2) s0
  let s2 := (gmwCodePartyCmds 2 wIn code 1 x1).foldl (fun s c => (s.stepInput M 1 c).2) s1
  let s3 := (gmwCodeWireSpec 2 wIn code).foldl
    (fun s p => (s.stepBackdoor M (.deliverWire p.1 p.2)).2) s2
  let s4 := deliver.foldl (fun s r =>
    (gmwCodePartyOpenWires 2 wIn code r).foldl
      (fun t w => (t.stepBackdoor M (.deliverOpen w r)).2) s) s3
  let s5 := if doAbort then (s4.stepBackdoor M .abort).2 else s4
  let poll (i : Fin 2) :=
    gmwDecodeOpenReplies
      ((gmwCodePartyOpenWires 2 wIn code i).map fun w => (s5.stepInput M i (.queryOpen w)).1)
  (poll 0, poll 1, s5.aborted)

private def runSFEFamily2 (κ : ℕ) (x0 x1 : List Bool) (deliver : List (Fin 2)) (doAbort : Bool) :
    Option (SFEOutput (List Bool)) × Option (SFEOutput (List Bool)) × Bool :=
  let w := fun k : ℕ => k + 1
  let stepI := SFEFamilyState.input w w realizeAndOrFamily
  let s0 : SFEFamilyState 2 := { secParam := κ }
  let s1 := (stepI 0 (.input []) s0).2
  let s2 := (stepI 0 (.input (List.replicate (κ + 2) true)) s1).2
  let s3 := (stepI 0 (.input x0) s2).2
  let s4 := (stepI 0 (.input (List.replicate (κ + 1) false)) s3).2
  let s5 := (stepI 1 (.input x1) s4).2
  let s6 := deliver.foldl (fun s r => (SFEFamilyState.backdoor (.deliver r) s).2) s5
  let s7 := if doAbort then (SFEFamilyState.backdoor .abort s6).2 else s6
  ((stepI 0 .query s7).1, (stepI 1 .query s7).1, s7.sfe.aborted)

private def countHybridQueries {α : Type}
    (prog : ProbOracleComp (partySpec 2 (AuthGMWInput 2) AuthGMWOutput) α) : Option (α × ℕ) :=
  (OracleComp.interpret (m := StateT ℕ Option)
    (fun q => match q with
      | .inl _ => fun _ => none
      | .inr _ => fun c => some (none, c + 1)) prog).run 0

/-- Concrete `decide` traces on `realizeAndOrFamily` at `κ = 0, 1, 2`: wrong-length short/long
inputs are non-locking zero-query no-ops, duplicate valid inputs are ignored, and `SFEFamilyState`
matches `circuitFamilyEval` with selective abort preserving already-delivered party `0` output. -/
private example :
    let w := fun k : ℕ => k + 1
    let h := maliciousGMWCircuitFamilyHybridHandle 2 w w realizeAndOrFamily
    let st0 : Fin 2 → Bool := fun _ => false
    (countHybridQueries ((h 1 (.inl (0, .input []))).run st0)).map
      (fun p => (p.1.1, p.1.2 0, p.2)) = some (none, false, 0) ∧
    (countHybridQueries ((h 1 (.inl (0, .input [true, true, true]))).run st0)).map
      (fun p => (p.1.1, p.1.2 0, p.2)) = some (none, false, 0) ∧
    (countHybridQueries ((h 1 (.inl (0, .input [true, false]))).run st0)).map
      (fun p => (p.1.1, p.1.2 0, decide (0 < p.2))) = some (none, true, true) ∧
    (countHybridQueries ((h 1 (.inl (0, .input [false, false]))).run
      (Function.update st0 0 true))).map (fun p => (p.1.1, p.1.2 0, p.2)) =
      some (none, true, 0) ∧
    runSFEFamily2 0 [true] [false] [0, 1] false =
      (some (.output [false]), some (.output [true]), false) ∧
    runSFEFamily2 1 [true, false] [true, true] [0, 1] false =
      (some (.output [true, false]), some (.output [true, true]), false) ∧
    runSFEFamily2 2 [true, false, true] [true, true, false] [0, 1] false =
      (some (.output [true, false, false]), some (.output [true, true, true]), false) ∧
    runSFEFamily2 2 [true, false, true] [true, true, false] [0] true =
      (some (.output [true, false, false]), some .aborted, true) := by
  refine ⟨by decide, by decide, by decide, by decide,
    trace_eq_of_opt (by decide), trace_eq_of_opt (by decide),
    trace_eq_of_opt (by decide), trace_eq_of_opt (by decide)⟩

/-- End-to-end `DenseAuthState` `decide +kernel` traces on `realizeAndOrFamily` at `κ = 0, 1, 2`,
verifying exact agreement with `circuitFamilyEval` (including 3-wire `OR` gates) and selective
abort (with `canAbort = true` vs. `canAbort = false`). -/
private example :
    runDenseGMW2 1 (realizeAndOrFamily 0).code false [true] [false] [0, 1] false =
      (some (.output (circuitFamilyEval 2 1 1 (realizeAndOrFamily 0) ![[true], [false]] 0)),
       some (.output (circuitFamilyEval 2 1 1 (realizeAndOrFamily 0) ![[true], [false]] 1)),
       false) ∧
    runDenseGMW2 2 (realizeAndOrFamily 1).code true [true, false] [true, true] [0] true =
      (some (.output [true, false]), some .aborted, true) ∧
    runDenseGMW2 2 (realizeAndOrFamily 1).code false [true, false] [true, true] [0] true =
      (some (.output [true, false]), none, false) ∧
    runDenseGMW2 3 (realizeAndOrFamily 2).code false
        [true, false, true] [true, true, false] [0, 1] false =
      (some (.output [true, false, false]), some (.output [true, true, true]), false) := by
  refine ⟨trace_eq_of_opt (by decide +kernel), trace_eq_of_opt (by decide +kernel),
    trace_eq_of_opt (by decide +kernel), trace_eq_of_opt (by decide +kernel)⟩

/-! ### 3. Four-hop `eval_exec`, corruption boundaries, and call-bounded realization -/

/-- Real-world `maliciousGMWCircuitFamilyProtocol` honest-run completeness after wrong-length probes
for every `κ : ℕ` (including `κ = 0, 1, 2, 3`) across `n = 1, 2, 3`, and real-world abort separation
across `∅`, `{0}`, `{1}`, and `Finset.univ`, via `eval_exec_maliciousGMWCircuitFamily_eq`. -/
private example (κ : ℕ) (z : List Bool) :
    let w := fun k : ℕ => k + 1
    let x1 : (k : ℕ) → Fin 1 → BitString (k + 1) := fun _ _ j => j.val % 2 == 0
    let x2 : (k : ℕ) → Fin 2 → BitString (k + 1) := fun _ i j => i.val == 0 || j.val % 2 == 1
    let x3 : (k : ℕ) → Fin 3 → BitString (k + 1) := fun _ i j => (i.val + j.val) % 2 == 0
    let runAbort (Cset : Finset (Fin 2)) (t : Fin 2) (e : Option (SFEOutput (List Bool))) :=
      (exec (maliciousGMWCircuitFamilyProtocol 2 w w simAndFamily)
        (dummyAdversary 2 _ _) Cset (simAbortEnv t e) κ z).eval
    (exec (maliciousGMWCircuitFamilyProtocol 1 w w (simNotFamily 1)) (dummyAdversary 1 _ _) ∅
      (simProbedHonestEnv 1 w w (simNotFamily 1) x1 0) κ z).eval = PMF.pure true ∧
    (∀ t : Fin 2, (exec (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (dummyAdversary 2 _ _) ∅ (simProbedHonestEnv 2 w w realizeAndOrFamily x2 t) κ z).eval =
      PMF.pure true) ∧
    (exec (maliciousGMWCircuitFamilyProtocol 3 w w (simNotFamily 3)) (dummyAdversary 3 _ _) ∅
      (simProbedHonestEnv 3 w w (simNotFamily 3) x3 2) κ z).eval = PMF.pure true ∧
    runAbort ∅ 1 none = PMF.pure true ∧
    runAbort {0} 1 (some .aborted) = PMF.pure true ∧
    runAbort {1} 0 (some .aborted) = PMF.pure true ∧
    runAbort Finset.univ 1 none = PMF.pure true := by
  have hhon : ∀ {n : ℕ} (C : (k : ℕ) → Circuit Boolean.signature (n * (k + 1)) (n * (k + 1)))
      (x : (k : ℕ) → Fin n → BitString (k + 1)) (t : Fin n),
      (exec (maliciousGMWCircuitFamilyProtocol n (· + 1) (· + 1) C) (dummyAdversary n _ _) ∅
        (simProbedHonestEnv n (· + 1) (· + 1) C x t) κ z).eval = PMF.pure true :=
    fun C x t => (eval_exec_maliciousGMWCircuitFamily_eq _ _ _ C ∅ _ κ z).trans
      (eval_exec_sim_probedHonestEnv _ _ C x t κ (Nat.succ_ne_zero κ) z)
  have hab : ∀ (Cset : Finset (Fin 2)) (t : Fin 2),
      (exec (maliciousGMWCircuitFamilyProtocol 2 (· + 1) (· + 1) simAndFamily)
        (dummyAdversary 2 _ _) Cset
        (simAbortEnv t (if t ∈ Cset then none else if Cset.Nonempty then some .aborted else none))
        κ z).eval = PMF.pure true :=
    fun Cset t => (eval_exec_maliciousGMWCircuitFamily_eq 2 _ _ simAndFamily Cset _ κ z).trans
      (eval_exec_simAbortEnv Cset t κ z)
  exact ⟨hhon (simNotFamily 1) _ 0, fun t => hhon realizeAndOrFamily _ t,
    hhon (simNotFamily 3) _ 2,
    by simpa using hab ∅ 1, by simpa using hab {0} 1,
    by simpa using hab {1} 0, by simpa using hab Finset.univ 1⟩

/-- General-adversary four-hop `eval_exec` (with stateful `countForwardAdv`) across `n = 0` and
`n = 3` empty, singleton, dishonest-majority (`{0, 1}`, `{1, 2}`), and full corruptions, plus
`RealizesWithin` and `Realizes` with no uniformity premise (including exponential-output and
non-uniform exponential-input families). -/
private example (b : ℕ → Bool) (κ : ℕ) (z : List Bool)
    (Z3 : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ 3) (GMWCircuitFamilyRealR 3)) :
    let w := fun k : ℕ => k + 1
    let A3 := countForwardAdv 3 (GMWCircuitFamilyRealQ 3) (GMWCircuitFamilyRealR 3)
    (∀ Cset ∈ ([∅, {0}, {0, 1}, {1, 2}, Finset.univ] : List (Finset (Fin 3))),
      (exec (maliciousGMWCircuitFamilyProtocol 3 w w (simNotFamily 3)) A3 Cset Z3 κ z).eval =
        (exec (fsfeCircuitFamily 3 w w (simNotFamily 3)).toProtocol
          (compSim (maliciousGMWCircuitFamilySim 3 w w (simNotFamily 3)) A3) Cset Z3 κ z).eval) ∧
    (exec (maliciousGMWCircuitFamilyProtocol 0 w w (simNotFamily 0)) (dummyAdversary 0 _ _) ∅
      (fun _ _ => pure true) κ z).eval =
      (exec (fsfeCircuitFamily 0 w w (simNotFamily 0)).toProtocol
        (maliciousGMWCircuitFamilySim 0 w w (simNotFamily 0)) ∅
        (fun _ _ => pure true) κ z).eval ∧
    RealizesWithin (maliciousGMWCircuitFamilyProtocol 0 w w (simNotFamily 0))
      (fsfeCircuitFamily 0 w w (simNotFamily 0))
      (Polynomial.X * Polynomial.C 3 + Polynomial.C 2) (fun _ _ _ => 0) ∧
    RealizesWithin (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (fsfeCircuitFamily 2 w w realizeAndOrFamily)
      (Polynomial.X * Polynomial.C 5 + Polynomial.C 4) (fun _ _ _ => 0) ∧
    Realizes (maliciousGMWCircuitFamilyProtocol 2 (fun _ => 1) (fun k => 2 ^ k) simExpOutFamily)
      (fsfeCircuitFamily 2 (fun _ => 1) (fun k => 2 ^ k) simExpOutFamily) ∧
    Realizes (maliciousGMWCircuitFamilyProtocol 2 (fun k => 2 ^ k) (fun _ => 1)
        (realizeExpInConstOutFamily b))
      (fsfeCircuitFamily 2 (fun k => 2 ^ k) (fun _ => 1) (realizeExpInConstOutFamily b)) :=
  ⟨fun Cset _ =>
     eval_exec_maliciousGMWCircuitFamily_compSim_eq 3 _ _ (simNotFamily 3) _ Cset Z3 κ z,
   eval_exec_maliciousGMWCircuitFamily_eq 0 _ _ (simNotFamily 0) ∅ _ κ z,
   maliciousGMWCircuitFamily_realizesWithin 0 _ _ (simNotFamily 0),
   maliciousGMWCircuitFamily_realizesWithin 2 _ _ realizeAndOrFamily,
   maliciousGMWCircuitFamily_realizes 2 _ _ simExpOutFamily,
   maliciousGMWCircuitFamily_realizes 2 _ _ (realizeExpInConstOutFamily b)⟩

/-! ### 4. Admitted strict-PPT adversaries, environments, and realization witnesses -/

private theorem countForwardAdv_isReplyBounded (n : ℕ) {Q R : Type} (port : WordPort Q R) :
    Machine.IsReplyBounded (countForwardAdv n Q R)
      (WordInterface.net port) (WordInterface.net port) := by
  obtain ⟨bound, hpoly, hle⟩ := (WordInterface.net port).exists_polyBounded_reply_take (n := n)
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  let s' : ℕ := s
  obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure
    (WordInterface.net port) p.replyBound q (s' + 1) hx
  exact hw ▸ hle p q w

/-- Stateless strict-PPT adversary echoing arbitrary-length `List Bool` control requests unchanged;
fails global `Machine.IsReplyBounded`, yet is admitted by `maliciousGMWCircuitFamilyExecCutSource`
on `HasPolyRequestCost` environments. -/
private def echoBitsAdv (n : ℕ) (NetQ NetR : Type) :
    Adversary n (List Bool) (List Bool) NetQ NetR :=
  fun _ _ => { State := Unit, init := pure (), handle := fun q _ => pure (q, ()) }

/-- Stateless adversary answering each control word `q` by `f q`. -/
private def bitsMapAdv (n : ℕ) (NetQ NetR : Type) (f : List Bool → List Bool) :
    Adversary n (List Bool) (List Bool) NetQ NetR :=
  fun _ _ => { State := Unit, init := pure (), handle := fun q _ => pure (f q, ()) }

private theorem bitsMapAdv_isPPT (n : ℕ) {NetQ NetR : Type} (net : WordPort NetQ NetR)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    (bitsMapAdv n NetQ NetR f).IsPPT net msgPort := by
  let EIn := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => (f x.2.1.2, ([] : List Bool)))
      EIn (encProd encBits encBits) :=
    (hf.comp (((ComputableInPolyTime.snd (encPPTParam n) _).fst').snd')).prod (.const [])
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.unit
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hreq.isOraclePPTOn.congr fun ⟨_, ⟨⟨⟩, _⟩, _⟩ _ _ _ => by
      simp only [wordHandle, bitsMapAdv, StateT.run, ProbOracleComp.lowerWith_pure, map_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ ⟨⟨⟩, _⟩ _ _ hr => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact Nat.zero_le _
  }⟩

private theorem echoBitsAdv_isPPT (n : ℕ) {NetQ NetR : Type} (net : WordPort NetQ NetR) :
    (echoBitsAdv n NetQ NetR).IsPPT net msgPort :=
  bitsMapAdv_isPPT n net .id'

private theorem not_echoBitsAdv_isReplyBounded (n : ℕ) {NetQ NetR : Type}
    (net : WordPort NetQ NetR) :
    ¬ Machine.IsReplyBounded (echoBitsAdv n NetQ NetR)
      (WordInterface.net net) (WordInterface.net msgPort) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let q := List.replicate (bound p + 1) true
  have hmem : (q, ()) ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net)
      p.replyBound (((echoBitsAdv n NetQ NetR p.secParam p.corrupted).handle q).run ())) := by
    simp only [echoBitsAdv, StateT.run, ProbOracleComp.lowerWith_pure, OracleComp.support,
      OracleComp.supportWith_pure]
    exact Set.mem_singleton_self _
  have h := hle p q () (q, ()) hmem
  change q.length ≤ bound p at h
  simp only [q, List.length_replicate] at h
  omega

/-- Growing uniform strict-PPT auxiliary-input sampler emitting `1^κ`. -/
private def unarySampler : Computational.Sampler := fun κ => pure (List.replicate κ true)

private theorem unarySampler_isPPTOn : IsPPTOn encUnary encBits unarySampler :=
  (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl).isPPTOn

/-- Auxiliary-input-reading environment sending `z` to a `List Bool`-controlled adversary and
returning `decide (0 < r.length)`. -/
private def auxEchoEnv (n : ℕ) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun _ z => do
    let r ← queryAdv z
    return decide (0 < r.length)

private theorem auxEchoEnv_isPPT (n : ℕ) [NeZero n] :
    (auxEchoEnv n).IsPPT (sfeFamilyPartyPort n) msgPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) msgPort
  have haux : ComputableInPolyTime (fun e : EnvParam => iE.request (Sum.inr e.aux))
      encEnvParam encBits := by
    change ComputableInPolyTime EnvParam.aux encEnvParam encBits
    fun_prop
  have hq : IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
      iE.reply (Sum.inr e.aux) <$> ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query (Sum.inr e.aux)) :=
    iE.isOraclePPTOn_lowerWith_query (query := fun e : EnvParam => Sum.inr e.aux)
      (limit := EnvParam.replyBound) (.const (Sum.inr ())) haux (by fun_prop)
  have hpost : ComputableInPolyTime (fun w : List Bool => decide (0 < w.length)) encBits encBool :=
    (show ComputableInPolyTime (fun k : ℕ => decide (0 < k)) encUnary encBool by fun_prop).comp
      (ComputableInPolyTime.encoding_length encBits)
  refine (hq.map hpost).congr fun e _ _ _ => ?_
  simp only [auxEchoEnv, queryAdv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

private theorem auxEchoEnv_hasPolyRequestCost (n : ℕ) [NeZero n] :
    HasPolyRequestCost (sfeFamilyPartyPort n) msgPort (auxEchoEnv n) := by
  refine ⟨fun p => p.2.length + 1,
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.encoding_length encBits).comp (.snd _ _)) (.const 1),
    fun κ z => ?_⟩
  exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr z))).bind fun _ => .pure _ 0).mono
    (by simp [WordInterface.requestCost, WordInterface.exec, WordInterface.sum, WordInterface.net,
      msgPort])

private def isSFEOutput : Option (SFEOutput (List Bool)) → Bool
  | some (.output _) => true
  | _ => false

/-- Two-query environment that first activates the adversary with `ping` (giving any simulator a
full turn to query `fsfeCircuitFamily`) and then polls party `target`, outputting `true` iff
`target` returns `some (.output _)`. -/
private def advThenPollOutputEnv {n : ℕ} {AdvQ AdvR : Type} (ping : AdvQ) (target : Fin n) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR :=
  fun _ _ => do
    let _ ← queryAdv ping
    let out ← queryParty target .query
    return isSFEOutput out

private theorem advThenPollOutputEnv_isPPT {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) (ping : AdvQ) (target : Fin n) :
    (advThenPollOutputEnv ping target).IsPPT (sfeFamilyPartyPort n) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  have hq (q : (Fin n × SFEInput (List Bool)) ⊕ AdvQ) :
      IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
        iE.reply q <$> ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query q) :=
    iE.isOraclePPTOn_lowerWith_query (query := fun _ => q) (limit := EnvParam.replyBound)
      (.const _) (.const _) (by fun_prop)
  let qPoll : (Fin n × SFEInput (List Bool)) ⊕ AdvQ := Sum.inl (target, .query)
  have h12 := (hq (.inr ping)).bind_with
    (second := fun e _ => iE.reply qPoll <$>
      ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query qPoll))
    ((hq qPoll).preprocess (.fst encEnvParam encBits))
  have hpost : ComputableInPolyTime (fun w : List Bool => decide (2 ≤ w.length)) encBits encBool :=
    (show ComputableInPolyTime (fun k : ℕ => decide (2 ≤ k)) encUnary encBool by fun_prop).comp
      (ComputableInPolyTime.encoding_length encBits)
  have hlen (r : Option (SFEOutput (List Bool))) :
      decide (2 ≤ ((WordInterface.exec (sfeFamilyPartyPort n) ctl).reply
        (Sum.inl (target, .query)) r).length) = isSFEOutput r := by
    change decide (2 ≤ ((sfeFamilyPartyPort n).reply r).length) = isSFEOutput r
    rw [length_sfeFamilyPartyPort_reply]
    rcases r with _ | (_ | _) <;> simp [isSFEOutput]
  refine (h12.map hpost).congr fun e _ _ _ => ?_
  simp only [advThenPollOutputEnv, queryAdv, queryParty, iE, qPoll, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hlen]

/-- Concrete & asymptotic `ConcreteEmulates`, `EmulatesOn`, `Computational.Realizes`, `ExecCut`,
and `BoundedEmulation` instantiations across growing families (`n = 1, 2, 3`) and zero-width
`simZeroFamily 2`, over an arbitrary control port `ctl`. -/
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    let w := fun k : ℕ => k + 1
    let z0 := fun _ : ℕ => 0
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyRuntimeSource 2 ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
      (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (fsfeCircuitFamily 2 w w realizeAndOrFamily).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
        (maliciousGMWCircuitFamilyExecCutSource 2 w w realizeAndOrFamily ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
        (maliciousGMWCircuitFamilyExecCutTarget 2 w w realizeAndOrFamily ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (fsfeCircuitFamily 2 w w realizeAndOrFamily).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
      (maliciousGMWCircuitFamilySource 2 AdvQ AdvR)
      (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (fsfeCircuitFamily 2 w w realizeAndOrFamily).toProtocol ∧
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
      (maliciousGMWCircuitFamilyExecCutSource 2 w w realizeAndOrFamily ctl)
      (maliciousGMWCircuitFamilyExecCutTarget 2 w w realizeAndOrFamily ctl)
      (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (fsfeCircuitFamily 2 w w realizeAndOrFamily).toProtocol ∧
    Computational.Realizes (maliciousGMWCircuitFamilyProtocol 1 w w (simNotFamily 1))
      (fsfeCircuitFamily 1 w w (simNotFamily 1)) (sfeFamilyPartyPort 1) ctl
      (gmwAuthComposeNetPort 1) (sfeBackPort 1) ∧
    Computational.Realizes (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (fsfeCircuitFamily 2 w w realizeAndOrFamily) (sfeFamilyPartyPort 2) ctl
      (gmwAuthComposeNetPort 2) (sfeBackPort 2) ∧
    Computational.Realizes (maliciousGMWCircuitFamilyProtocol 3 w w (simNotFamily 3))
      (fsfeCircuitFamily 3 w w (simNotFamily 3)) (sfeFamilyPartyPort 3) ctl
      (gmwAuthComposeNetPort 3) (sfeBackPort 3) ∧
    Computational.BoundedEmulation (sfeFamilyPartyPort 2) ctl
      (gmwAuthComposeNetPort 2) (sfeBackPort 2)
      (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
      (fsfeCircuitFamily 2 w w realizeAndOrFamily).toProtocol ∧
    Computational.BoundedEmulation (sfeFamilyPartyPort 2) ctl
      (gmwAuthComposeNetPort 2) (sfeBackPort 2)
      (maliciousGMWCircuitFamilyProtocol 2 w w simAndFamily)
      (fsfeCircuitFamily 2 w w simAndFamily).toProtocol ∧
    Computational.BoundedEmulation (sfeFamilyPartyPort 2) ctl
      (gmwAuthComposeNetPort 2) (sfeBackPort 2)
      (maliciousGMWCircuitFamilyProtocol 2 z0 z0 (simZeroFamily 2))
      (fsfeCircuitFamily 2 z0 z0 (simZeroFamily 2)).toProtocol ∧
    Computational.BoundedEmulation (sfeFamilyPartyPort 3) ctl
      (gmwAuthComposeNetPort 3) (sfeBackPort 3)
      (maliciousGMWCircuitFamilyProtocol 3 w w (simNotFamily 3))
      (fsfeCircuitFamily 3 w w (simNotFamily 3)).toProtocol :=
  ⟨maliciousGMWCircuitFamily_concreteEmulates 2 realizeAndOrFamily computable_succWidth
      computable_realizeAndOrFamily_code ctl,
   maliciousGMWCircuitFamily_execCut_concreteEmulates 2 realizeAndOrFamily computable_succWidth
      computable_realizeAndOrFamily_code ctl,
   maliciousGMWCircuitFamily_emulatesOn 2 realizeAndOrFamily computable_succWidth
      computable_realizeAndOrFamily_code ctl,
   maliciousGMWCircuitFamily_emulatesOn_execCut 2 realizeAndOrFamily computable_succWidth
      computable_realizeAndOrFamily_code ctl,
   maliciousGMWCircuitFamily_computationallyRealizes 1 (simNotFamily 1) computable_succWidth
      (computable_simNotFamily_code 1) ctl,
   maliciousGMWCircuitFamily_computationallyRealizes 2 realizeAndOrFamily computable_succWidth
      computable_realizeAndOrFamily_code ctl,
   maliciousGMWCircuitFamily_computationallyRealizes 3 (simNotFamily 3) computable_succWidth
      (computable_simNotFamily_code 3) ctl,
   maliciousGMWCircuitFamily_boundedEmulation 2 realizeAndOrFamily computable_succWidth
      computable_realizeAndOrFamily_code ctl,
   maliciousGMWCircuitFamily_boundedEmulation 2 simAndFamily computable_succWidth
      computable_simAndFamily_code ctl,
   maliciousGMWCircuitFamily_boundedEmulation 2 (simZeroFamily 2) (.const 0)
      (computable_simZeroFamily_code 2) ctl,
   maliciousGMWCircuitFamily_boundedEmulation 3 (simNotFamily 3) computable_succWidth
      (computable_simNotFamily_code 3) ctl⟩

/-- Non-vacuous designated witnesses, `RuntimeBudget.IsPolynomial` schedule admission,
pre-environment `S` extraction (`BoundedEmulation.exists_efficient_exec`), closed strict-PPT real
and ideal executions (for `dummyAdversary`, stateful `countForwardAdv`, and
non-globally-reply-bounded `echoBitsAdv` with `auxEchoEnv`), and pure-`PolynomiallyBounded`
`ExecCap` lemmas on `realizeExpInConstOutFamily`. -/
private example (b : ℕ → Bool) (Cset : Finset (Fin 2)) :
    let w := fun k : ℕ => k + 1
    let net := gmwCircuitFamilyRealNetPort 2
    let π := maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily
    let F := (fsfeCircuitFamily 2 w w realizeAndOrFamily).toProtocol
    let S := maliciousGMWCircuitFamilySim 2 w w realizeAndOrFamily
    let A := countForwardAdv 2 (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2)
    let E := echoBitsAdv 2 (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2)
    let Z := advThenPollOutputEnv (n := 2) (AdvR := GMWCircuitFamilyRealR 2) (.inr (.inl ())) 0
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (maliciousGMWCircuitFamilyRuntimeSource 2 net).tester κ (budget κ) A Cset Z
          unarySampler ∧
        Game.advantage (Computational.sampled (exec π A Cset Z) unarySampler κ)
          (Computational.sampled (exec F (compSim S A) Cset Z) unarySampler κ) = 0 ∧
        Game.advantage (Computational.sampled (exec π (dummyAdversary 2 _ _) Cset Z)
            unarySampler κ)
          (Computational.sampled (exec F S Cset Z) unarySampler κ) = 0) ∧
    (∃ S', ∀ C' ∈ ([∅, {0}, {1}, Finset.univ] : List (Finset (Fin 2))),
      IsPPT encBool (fun κ z => exec π A C' Z κ z) ∧
      IsPPT encBool (fun κ z => exec F S' C' Z κ z)) ∧
    IsPPT encBool (fun κ z => exec F (compSim S A) Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec F S Cset Z κ z) ∧
    Computational.Close (exec π A Cset Z) (exec F (compSim S A) Cset Z) ∧
    Computational.Close (exec π (dummyAdversary 2 _ _) Cset Z) (exec F S Cset Z) ∧
    ¬ Machine.IsReplyBounded E (WordInterface.net net) (WordInterface.net msgPort) ∧
    IsPPT encBool (fun κ z => exec F (compSim S E) Cset (auxEchoEnv 2) κ z) ∧
    IsPPT encBool (fun κ z => exec π E Cset (auxEchoEnv 2) κ z) ∧
    Computational.Close (exec π E Cset (auxEchoEnv 2))
      (exec F (compSim S E) Cset (auxEchoEnv 2)) ∧
    (maliciousGMWCircuitFamilyRuntimeTarget 2 net).adversary (compSim S A) ∧
    Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) msgPort
      (fsfeCircuitFamily 2 (fun k => 2 ^ k) (fun _ => 1) (realizeExpInConstOutFamily b)).toProtocol
      (compSim (maliciousGMWCircuitFamilySim 2 (fun k => 2 ^ k) (fun _ => 1)
        (realizeExpInConstOutFamily b)) E) Cset (auxEchoEnv 2) ∧
    Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) msgPort
      (fsfeCircuitFamily 2 (fun k => 2 ^ k) (fun _ => 1) (realizeExpInConstOutFamily b)).toProtocol
      (echoBitsAdv 2 _ _) Cset (auxEchoEnv 2) := by
  intro w net π F S A E Z
  have hw := computable_succWidth
  have hC := computable_realizeAndOrFamily_code
  have hwP : PolynomiallyBounded w := hw.polynomiallyBounded
  have hA : A.IsPPT net net := countForwardAdv_isPPT 2 net
  have hAR := countForwardAdv_isReplyBounded 2 net
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) net := advThenPollOutputEnv_isPPT net _ 0
  have hZcap (C' : Finset (Fin 2)) :=
    execCap_maliciousGMWCircuitFamilyProtocol_of_replyBounded 2 realizeAndOrFamily hwP hAR C' Z
  have hE : E.IsPPT net msgPort := echoBitsAdv_isPPT 2 net
  have hZE : (auxEchoEnv 2).IsPPT (sfeFamilyPartyPort 2) msgPort := auxEchoEnv_isPPT 2
  have hZEcost := auxEchoEnv_hasPolyRequestCost 2
  have hEcap := execCap_maliciousGMWCircuitFamilyProtocol_of_cost 2 realizeAndOrFamily hwP hE Cset
    hZEcost
  have hcw := maliciousGMWCircuitFamily_execCut_concreteWitness 2 realizeAndOrFamily hw hC net
    ⟨hA, trivial⟩
  have hdw := maliciousGMWCircuitFamily_dummy_concreteWitness 2 realizeAndOrFamily hw hC
  have hduExec := maliciousGMWCircuitFamily_execCut_dummy_witness 2 realizeAndOrFamily hw hC
  obtain ⟨budget, hbp, hble, hbrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ unarySampler_isPPTOn (fun _ => 0) (.const 0)
  obtain ⟨S', _, heff⟩ :=
    (maliciousGMWCircuitFamily_boundedEmulation 2 realizeAndOrFamily hw hC
      net).exists_efficient_exec A hA
  have hExpCap := execCap_maliciousGMWCircuitFamilyProtocol_of_cost 2
    (realizeExpInConstOutFamily b) (.const 1) hE Cset hZEcost
  refine ⟨⟨budget, hbp, fun κ => ⟨⟨trivial, hble κ, hbrun κ⟩,
      le_antisymm (hcw.bound κ (budget κ) Cset Z unarySampler ⟨hZcap Cset, hble κ, hbrun κ⟩)
        zero_le,
      le_antisymm (hdw.bound κ (budget κ) Cset Z unarySampler ⟨trivial, hble κ, hbrun κ⟩)
        zero_le⟩⟩,
    ⟨S', fun C' _ => heff C' Z ⟨hZ, hZcap C'⟩⟩,
    isPPT_ideal_exec_maliciousGMWCircuitFamily 2 realizeAndOrFamily hw hC net ⟨hA, trivial⟩ Cset
      ⟨hZ, hZcap Cset⟩,
    isPPT_real_exec_maliciousGMWCircuitFamily 2 realizeAndOrFamily hw hC net ⟨hA, trivial⟩ Cset
      ⟨hZ, hZcap Cset⟩,
    hduExec.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex sfeFamilyInputPort)
      (fsfeCircuitFamily_isPPT 2 realizeAndOrFamily
        (ComputableInPolyTime.unary_to_binary.comp hw) hC).toProtocol ⟨hZ, trivial⟩,
    (maliciousGMWCircuitFamily_witness 2 realizeAndOrFamily hw hC net ⟨hA, trivial⟩).close
      Cset Z ⟨hZ, trivial⟩,
    (maliciousGMWCircuitFamily_dummy_witness 2 realizeAndOrFamily hw hC).close
      Cset Z ⟨hZ, trivial⟩,
    not_echoBitsAdv_isReplyBounded 2 net,
    isPPT_ideal_exec_maliciousGMWCircuitFamily 2 realizeAndOrFamily hw hC msgPort ⟨hE, trivial⟩ Cset
      ⟨hZE, hEcap⟩,
    isPPT_real_exec_maliciousGMWCircuitFamily 2 realizeAndOrFamily hw hC msgPort ⟨hE, trivial⟩ Cset
      ⟨hZE, hEcap⟩,
    (maliciousGMWCircuitFamily_execCut_witness 2 realizeAndOrFamily hw hC msgPort
      ⟨hE, trivial⟩).close Cset (auxEchoEnv 2) ⟨hZE, hEcap⟩,
    (maliciousGMWCircuitFamily_concreteWitness 2 realizeAndOrFamily hw hC net
      ⟨hA, trivial⟩).eligible,
    execCap_fsfeCircuitFamily_compSim 2 (realizeExpInConstOutFamily b) (.const 1)
      ((execCap_maliciousGMWCircuitFamilyProtocol_iff 2 (realizeExpInConstOutFamily b) (.const 1)
        E Cset (auxEchoEnv 2)).mp hExpCap),
    execCap_fsfeCircuitFamily_of_cost 2 (realizeExpInConstOutFamily b) (.const 1)
      (echoBitsAdv_isPPT 2 (sfeFamilyIdealNetPort 2)) Cset hZEcost⟩

/-- `auxEchoEnv` genuinely reads `z` (and `unarySampler` scales with `κ`): against `echoBitsAdv`,
the real execution returns `PMF.pure (decide (0 < z.length))`, separating `κ = 0` from `κ = 1`. -/
private example (Cset : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let w := fun k : ℕ => k + 1
    let π := maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily
    let E := echoBitsAdv 2 (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2)
    (exec π E Cset (auxEchoEnv 2) κ z).eval = PMF.pure (decide (0 < z.length)) := by
  intro w π E
  let E' : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ 2) (GMWAuthComposeNetR 2) (List Bool) (List Bool) := E
  change (exec π E' Cset (auxEchoEnv 2) κ z).eval = _
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hstep : ∀ s : (execMachine π E' κ Cset).State,
      (Machine.closeEval ((execMachine π E' κ Cset).runFrom (auxEchoEnv 2 κ z) s)).map Prod.fst =
        PMF.pure (decide (0 < z.length)) := fun s => by
    dsimp only [auxEchoEnv, queryAdv]
    have hE : ((execMachine π E' κ Cset).handle (.inr z)).run s = pure (z, s) :=
      (execMachine_handle_inr π E' κ Cset z s).trans (map_pure _ ((z, s.1), s.2))
    rw [Machine.runFrom_bind, Machine.runFrom_query, hE, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
  simp only [hstep, PMF.bind_const]

/-! ### 5. Negative separation witnesses (advantage `1` against every simulator `S`) -/

/-- Broken protocol that immediately emits `some (.output (List.replicate (wOut κ) true))` on any
party `.query` before any inputs are submitted or delivered. -/
private def brokenEagerOutputProtocol (n : ℕ) (wOut : ℕ → ℕ) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) :=
  fun κ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (_, .input _), _ => pure (none, ())
        | .inl (_, .query), _ => pure (some (.output (List.replicate (wOut κ) true)), ())
        | .inr _, _ => pure (.inl (), ()) }

private theorem brokenEagerOutputProtocol_isReplyBounded (n : ℕ) [NeZero n] {wOut : ℕ → ℕ}
    (hwOut : PolynomiallyBounded wOut) :
    Machine.IsReplyBounded (brokenEagerOutputProtocol n wOut) WordInterface.empty
      (WordInterface.protocol (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n)) := by
  have hκ := (encPPTParam_secParam_polyTime n .id').polyBounded
  refine ⟨fun p => wOut p.secParam + 2,
    ((PolyBounded.of_polynomiallyBounded _root_.id hwOut).comp hκ).add (PolyBounded.const 2),
    fun p q _ x hx => ?_⟩
  rcases q with ⟨_, _ | _⟩ | _ <;>
    (dsimp only [brokenEagerOutputProtocol, StateT.run] at hx
     rw [ProbOracleComp.lowerWith_pure] at hx
     obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx)
  · simp [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      length_sfeFamilyPartyPort_reply]
  · simp [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      length_sfeFamilyPartyPort_reply]
  · change (encSum encUnit (authGMWIdealNetPort n).reply (.inl ())).length ≤ _
    simp

private theorem eval_exec_brokenEager_advThenPollOutput {n : ℕ} (wOut : ℕ → ℕ)
    {Cset : Finset (Fin n)} {target : Fin n} (ht : target ∉ Cset) (κ : ℕ) (z : List Bool) :
    (exec (brokenEagerOutputProtocol n wOut) (dummyAdversary n _ _) Cset
      (advThenPollOutputEnv (.inr (.inl ())) target) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, advThenPollOutputEnv, queryAdv, queryParty, corruptRouter,
    routeNet, brokenEagerOutputProtocol, ht, StateT.run, Machine.runFrom_bind,
    Machine.runFrom_query, isSFEOutput, PMF.map, Function.comp_def, PMF.bind_const]

private theorem fsfeFamily_runFrom_liftNet_preserves_none {n : ℕ} {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} {target : Fin n} (ht : target ∉ Cset) {α : Type}
    (prog : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :
    ∀ (s : (corruptRouter Cset ((fsfeCircuitFamily n wIn wOut C).toProtocol κ Cset)).State),
      (s : SFEFamilyState n).sfe.inputs target = none →
      ∀ y ∈ (Machine.closeEval
        ((corruptRouter Cset ((fsfeCircuitFamily n wIn wOut C).toProtocol κ Cset)).runFrom
          (liftNet prog) s)).support,
        (y.2 : SFEFamilyState n).sfe.inputs target = none := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro s hs y hy
    rw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.mem_support_pure_iff] at hy
    exact hy ▸ hs
  | sample_bind m k ih =>
    intro s hs y hy
    rw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.closeEval_bind,
      Machine.closeEval_sample, PMF.mem_support_bind_iff] at hy
    obtain ⟨u, _, hy'⟩ := hy
    exact ih u s hs y hy'
  | query_bind q k ih =>
    intro s hs y hy
    let M := corruptRouter Cset ((fsfeCircuitFamily n wIn wOut C).toProtocol κ Cset)
    let s0 : SFEFamilyState n := s
    have hstep : ∃ (r : GMWCircuitFamilyIdealR n) (s' : M.State),
        (M.handle (.inr q)).run s = pure (r, s') ∧
          (s' : SFEFamilyState n).sfe.inputs target = none := by
      rcases q with ⟨i, x⟩ | bq
      · by_cases hi : i ∈ Cset
        · refine ⟨.inl (SFEFamilyState.input wIn wOut C i x s0).1,
            (SFEFamilyState.input wIn wOut C i x s0).2, ?_, ?_⟩
          · rw [corruptRouter_handle_inr_inl_of_mem Cset _ hi]
            rfl
          · have hne : target ≠ i := fun h => ht (h ▸ hi)
            cases x with
            | query => exact hs
            | input v =>
              dsimp only [SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.input]
              split_ifs <;> simp [hne, s0, hs]
        · refine ⟨.inl none, s, ?_, hs⟩
          rw [corruptRouter_handle_inr_inl_of_notMem Cset _ hi]
          rfl
      · refine ⟨.inr (SFEFamilyState.backdoor bq s0).1,
          (SFEFamilyState.backdoor bq s0).2, ?_, ?_⟩
        · rw [corruptRouter_handle_inr_inr]
          rfl
        · cases bq with
          | query => exact hs
          | abort => exact hs
          | deliver _ =>
            dsimp only [SFEFamilyState.backdoor, SFEState.backdoor]
            split_ifs <;> exact hs
    obtain ⟨r, s', hrun, hs'⟩ := hstep
    rw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_bind, Machine.runFrom_query, hrun, pure_bind] at hy
    exact ih r s' hs' y hy

private theorem eval_exec_fsfeFamily_advThenPollOutput {n : ℕ} {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type} (ping : AdvQ)
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    {Cset : Finset (Fin n)} {target : Fin n} (ht : target ∉ Cset) (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol S Cset
      (advThenPollOutputEnv ping target) κ z).eval = PMF.pure false := by
  let F := (fsfeCircuitFamily n wIn wOut C).toProtocol
  let mkSt (sS : (S κ Cset).State) : (execMachine F S κ Cset).State :=
    (sS, ({ secParam := κ } : SFEFamilyState n))
  change (exec F S Cset (advThenPollOutputEnv ping target) κ z).eval = PMF.pure false
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : (execMachine F S κ Cset).init.eval = (S κ Cset).init.eval.map mkSt := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, F,
      IdealFunctionality.toProtocol, fsfeCircuitFamily, mkSt]
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind _) (funext fun sS => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, advThenPollOutputEnv, queryAdv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inr, bind_map_left,
    Machine.closeEval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) ?_).trans (PMF.bind_const _ _)
  rintro ⟨⟨_, sA⟩, sP⟩ hy
  have hnone : (sP : SFEFamilyState n).sfe.inputs target = none :=
    fsfeFamily_runFrom_liftNet_preserves_none C κ ht _ (mkSt sS).2 rfl _ hy
  have hnotOut : isSFEOutput (SFEFamilyState.input wIn wOut C target .query sP).1 = false := by
    have hna : ¬ ∀ k : Fin n, ((sP : SFEFamilyState n).sfe.inputs k).isSome := fun h => by
      have ht' := h target
      rw [hnone] at ht'
      cases ht'
    dsimp only [SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.partyOutput,
      SFEState.eval?]
    simp only [hna, ↓reduceDIte, Option.map_none]
    split_ifs <;> rfl
  let sNext : (execMachine F S κ Cset).State := (sA, sP)
  let res : Option (SFEOutput (List Bool)) × (F κ Cset).State :=
    SFEFamilyState.input wIn wOut C target .query sP
  change (Machine.closeEval ((execMachine F S κ Cset).runFrom
    (ProbOracleComp.query (Sum.inl (target, .query)) >>= fun out => pure (isSFEOutput out))
    sNext)).map Prod.fst = PMF.pure false
  rw [Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inl_of_notMem F S κ Cset ht]
  have hq : ((F κ Cset).handle (.inl (target, .query))).run sNext.2 = pure res := rfl
  rw [hq, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  exact congrArg PMF.pure hnotOut

private theorem advantage_brokenEager_eq_one {n : ℕ} {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
    {Cset : Finset (Fin n)} {target : Fin n} (ht : target ∉ Cset) (κ : ℕ) (z : List Bool) :
    advantage (brokenEagerOutputProtocol n wOut) (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) S Cset (advThenPollOutputEnv (.inr (.inl ())) target) κ z = 1 := by
  rw [advantage, eval_exec_brokenEager_advThenPollOutput wOut ht κ z,
    eval_exec_fsfeFamily_advThenPollOutput C _ S ht κ z]
  simp [Game.advantage_pure_false, Game.succProbability]

/-- Full negative separation for `brokenEagerOutputProtocol`: exact advantage `1` against every
(even unbounded, activated) simulator `S` on `∅`, `{0}`, `{1}` (`n = 2`) and dishonest-majority
`{0, 1}`, `{1, 2}` (`n = 3`), refuting `ConcreteEmulates` (for every bound `< 1` at the extracted
polynomial schedule), `EmulatesOn` (both unrestricted and `Profile.execCut`),
`Computational.Realizes`, `BoundedEmulation`, and call-bounded `UC.Realizes`. -/
private example :
    let w := fun k : ℕ => k + 1
    let net := gmwCircuitFamilyRealNetPort 2
    let bad := brokenEagerOutputProtocol 2 w
    let F := fsfeCircuitFamily 2 w w realizeAndOrFamily
    let Z2 := advThenPollOutputEnv (n := 2) (AdvQ := GMWCircuitFamilyRealQ 2)
      (AdvR := GMWCircuitFamilyRealR 2) (.inr (.inl ()))
    let Z3 := advThenPollOutputEnv (n := 3) (AdvQ := GMWCircuitFamilyRealQ 3)
      (AdvR := GMWCircuitFamilyRealR 3) (.inr (.inl ()))
    (∀ S κ z,
      advantage bad F.toProtocol (dummyAdversary 2 _ _) S ∅ (Z2 0) κ z = 1 ∧
      advantage bad F.toProtocol (dummyAdversary 2 _ _) S {0} (Z2 1) κ z = 1 ∧
      advantage bad F.toProtocol (dummyAdversary 2 _ _) S {1} (Z2 0) κ z = 1) ∧
    (∀ S3 κ z,
      advantage (brokenEagerOutputProtocol 3 w)
        (fsfeCircuitFamily 3 w w (simNotFamily 3)).toProtocol
        (dummyAdversary 3 _ _) S3 {0, 1} (Z3 2) κ z = 1 ∧
      advantage (brokenEagerOutputProtocol 3 w)
        (fsfeCircuitFamily 3 w w (simNotFamily 3)).toProtocol
        (dummyAdversary 3 _ _) S3 {1, 2} (Z3 0) κ z = 1) ∧
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
        (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ), ε κ (budget κ) < 1 →
        ¬ Computational.ConcreteEmulates
          (maliciousGMWCircuitFamilyRuntimeSource 2 net)
          (maliciousGMWCircuitFamilyRuntimeTarget 2 net) bad F.toProtocol Φ ε) ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) net
      (maliciousGMWCircuitFamilySource 2 _ _) (maliciousGMWCircuitFamilyTarget 2 _ _)
      bad F.toProtocol ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) net
      (Computational.Profile.execCut (sfeFamilyPartyPort 2) (gmwAuthComposeNetPort 2) net bad)
      (maliciousGMWCircuitFamilyExecCutTarget 2 w w realizeAndOrFamily net) bad F.toProtocol ∧
    ¬ Computational.Realizes bad F (sfeFamilyPartyPort 2) net
      (gmwAuthComposeNetPort 2) (sfeBackPort 2) ∧
    ¬ Computational.BoundedEmulation (sfeFamilyPartyPort 2) net
      (gmwAuthComposeNetPort 2) (sfeBackPort 2) bad F.toProtocol ∧
    ¬ Realizes bad F := by
  intro w net bad F Z2 Z3
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  have hZ : (Z2 0).IsPPT (sfeFamilyPartyPort 2) net := advThenPollOutputEnv_isPPT net _ 0
  have hD : (dummyAdversary 2 (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2)).IsPPT net net :=
    Adversary.isPPT_dummyAdversary 2 net
  have hsamp : ∀ S κ,
      Game.advantage (Computational.sampled (exec bad (dummyAdversary 2 _ _) ∅ (Z2 0))
          unarySampler κ)
        (Computational.sampled (exec F.toProtocol S ∅ (Z2 0)) unarySampler κ) = 1 := fun S κ => by
    simp only [Computational.sampled, unarySampler, ProbComp.eval_pure, PMF.pure_bind]
    exact advantage_brokenEager_eq_one realizeAndOrFamily S h0 κ _
  have hnoClose : ∀ S, ¬ Computational.Close
      (exec bad (dummyAdversary 2 _ _) ∅ (Z2 0)) (exec F.toProtocol S ∅ (Z2 0)) := fun S hc => by
    have hneg := hc unarySampler unarySampler_isPPTOn
    simp only [hsamp S] at hneg
    exact not_negligible_const one_ne_zero hneg
  obtain ⟨budget, hbp, hble, hbrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ unarySampler_isPPTOn (fun _ => 0) (.const 0)
  have hnoEm : ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) net
      (maliciousGMWCircuitFamilySource 2 _ _) (maliciousGMWCircuitFamilyTarget 2 _ _)
      bad F.toProtocol := fun h => by
    obtain ⟨S, hw⟩ := h (dummyAdversary 2 _ _) ⟨hD, trivial⟩
    exact hnoClose S (hw.close ∅ (Z2 0) ⟨hZ, trivial⟩)
  have hnoCut : ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) net
      (Computational.Profile.execCut (sfeFamilyPartyPort 2) (gmwAuthComposeNetPort 2) net bad)
      (maliciousGMWCircuitFamilyExecCutTarget 2 w w realizeAndOrFamily net) bad F.toProtocol :=
    fun h => by
      obtain ⟨S, hw⟩ := h (dummyAdversary 2 _ _) ⟨hD, trivial⟩
      have hcapA := Computational.ReplyCap.of_global (Z2 0) ∅
        ((Machine.isReplyBounded_id (WordInterface.net net)).liftRight
          (iL := WordInterface.net (sfeFamilyPartyPort 2)))
      have hcapP := Computational.ReplyCap.of_global
        (absorbAdversary ∅ (dummyAdversary 2 _ _) (Z2 0)) ∅
        (brokenEagerOutputProtocol_isReplyBounded 2
          computable_succWidth.polynomiallyBounded).routeCorrupt
      exact hnoClose S (hw.close ∅ (Z2 0) ⟨hZ, hcapA, hcapP⟩)
  refine ⟨fun S κ z => ⟨advantage_brokenEager_eq_one _ S h0 κ z,
      advantage_brokenEager_eq_one _ S (by decide) κ z,
      advantage_brokenEager_eq_one _ S (by decide) κ z⟩,
    fun S3 κ z => ⟨advantage_brokenEager_eq_one _ S3 (by decide) κ z,
      advantage_brokenEager_eq_one _ S3 (by decide) κ z⟩,
    ⟨budget, hbp, fun Φ ε κ hlt hce => by
      obtain ⟨S, hw⟩ := hce (dummyAdversary 2 _ _) ⟨hD, trivial⟩
      exact Computational.ConcreteWitness.not_of_lt
        (p := maliciousGMWCircuitFamilyRuntimeSource 2 net) κ (budget κ) ∅ (Z2 0) unarySampler
        ⟨trivial, hble κ, hbrun κ⟩ (by rwa [hsamp S κ]) hw⟩,
    hnoEm, hnoCut,
    fun hr => hnoEm (Computational.Realizes.iff_emulatesOn.mp hr).2,
    fun hbe => hnoCut hbe.emulates,
    fun hr => by
      obtain ⟨S, _, _, hadv⟩ := (emulates_iff_emulatesDummy _ _).mp hr
      obtain ⟨ν, hν, hbd⟩ := hadv (Polynomial.C 2)
      have hZpb : (Z2 0).PolyBounded (Polynomial.C 2) := fun _ _ => by
        rw [Polynomial.eval_C]
        exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
      exact not_negligible_const one_ne_zero (negligible_of_eventually_le hν
        (Filter.Eventually.of_forall fun κ =>
          (advantage_brokenEager_eq_one realizeAndOrFamily S h0 κ []).symm.le.trans
            (hbd ∅ (Z2 0) hZpb κ [])))⟩

/-- Lift `maliciousGMWAuthHonestEnv` to the `List Bool` circuit-family interface (without leading
probes) to test wrong-circuit separation against arbitrary simulators. -/
private def liftHonestEnv (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) := fun κ z =>
  ProbOracleComp.simulate (fun q => match q with
    | .inl (i, xi) =>
      Option.map (simSfeOutputToBitString (wOut κ)) <$>
        ProbOracleComp.query (Sum.inl (i, sfeInputOfBitString xi))
    | .inr rq =>
      Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id <$>
        ProbOracleComp.query (Sum.inr (Sum.map (Prod.map _root_.id sfeInputOfBitString)
          _root_.id rq)))
    (maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z)

private theorem sfeInputToBitString?_ofBitString {w : ℕ} (xi : SFEInput (BitString w)) :
    sfeInputToBitString? w (sfeInputOfBitString xi) = some xi := by
  cases xi <;> simp [sfeInputOfBitString, sfeInputToBitString?, BitString.ofList_ofFn]

private theorem simSfeOutputToBitString_ofBitString {w : ℕ} (y : SFEOutput (BitString w)) :
    simSfeOutputToBitString w (sfeOutputOfBitString y) = y := by
  cases y <;> simp [sfeOutputOfBitString, simSfeOutputToBitString, BitString.ofList_ofFn]

private theorem sfeOutputOpt_roundtrip {w : ℕ} (o : Option (SFEOutput (BitString w))) :
    (o.map sfeOutputOfBitString).map (simSfeOutputToBitString w) = o := by
  cases o <;> simp [simSfeOutputToBitString_ofBitString]

private def toTypedIdealSim {n : ℕ} (wI wO : ℕ)
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n)) :
    ExecAdversary n (SFEInput (BitString wI)) (SFEOutput (BitString wO))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wI) (GMWAuthRealR n wO) :=
  fun k Cset =>
    { State := (S k Cset).State
      init := (S k Cset).init
      handle := fun q s =>
        Prod.map (Sum.map (Option.map (simSfeOutputToBitString wO)) _root_.id) _root_.id <$>
          ProbOracleComp.simulate (fun iq => match iq with
            | .inl (i, xi) => match sfeInputToBitString? wI xi with
              | some xi' =>
                Sum.map (Option.map sfeOutputOfBitString) _root_.id <$> queryNet (.inl (i, xi'))
              | none => pure (.inl none)
            | .inr bq =>
              Sum.map (Option.map sfeOutputOfBitString) _root_.id <$> queryNet (.inr bq))
            (((S k Cset).handle
              (Sum.map (Prod.map _root_.id sfeInputOfBitString) _root_.id q)).run s) }

private theorem eval_exec_liftHonestEnv_real {n : ℕ} {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n) (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) (dummyAdversary n _ _) ∅
      (liftHonestEnv n wIn wOut C x target) κ z).eval = PMF.pure true := by
  rw [eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed,
    exec_eq_exec_dummy (maliciousGMWAuthProtocol _ _ _ _), absorbAdversary_gmwToTypedAdv,
    absorbAdversary_dummy, exec_dummyAdversary]
  have he : gmwToTypedRealEnv (wIn κ) (wOut κ) (liftHonestEnv n wIn wOut C x target) κ z =
      maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z := by
    dsimp only [gmwToTypedRealEnv, liftHonestEnv]
    rw [ProbOracleComp.simulate_simulate]
    refine Eq.trans (congrArg (ProbOracleComp.simulate · _) (funext fun q => ?_))
      (ProbOracleComp.simulate_query_self _)
    have hsum : ∀ r : GMWAuthRealR n (wOut κ),
        (Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id ∘
          Sum.map (Option.map sfeOutputOfBitString) _root_.id) r = r
      | .inl o => congrArg Sum.inl (sfeOutputOpt_roundtrip o)
      | .inr _ => rfl
    rcases q with ⟨_, _⟩ | (⟨_, _⟩ | _) <;>
      simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Sum.map_inl,
        Sum.map_inr, Prod.map_apply, id_eq, sfeInputToBitString?_ofBitString, queryParty,
        queryAdv, Functor.map_map]
    · exact (congrArg (· <$> _) (funext sfeOutputOpt_roundtrip)).trans (id_map _)
    · exact (congrArg (· <$> _) (funext hsum)).trans (id_map _)
    · exact (congrArg (· <$> _) (funext hsum)).trans (id_map _)
  rw [he, ← exec_dummyAdversary]
  exact eval_exec_maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z

private theorem advantage_wrongCircuitFamily_eq_one {n : ℕ} {wIn wOut : ℕ → ℕ}
    (C₁ C₂ : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n) (κ : ℕ) (z : List Bool)
    (hne : Cslib.Crypto.Protocols.MPC.circuitFunctionality n (wIn κ) (wOut κ) (C₂ κ) (x κ) target ≠
      Cslib.Crypto.Protocols.MPC.circuitFunctionality n (wIn κ) (wOut κ) (C₁ κ) (x κ) target) :
    advantage (maliciousGMWCircuitFamilyProtocol n wIn wOut C₁)
      (fsfeCircuitFamily n wIn wOut C₂).toProtocol (dummyAdversary n _ _) S ∅
      (liftHonestEnv n wIn wOut C₁ x target) κ z = 1 := by
  let St := toTypedIdealSim (wIn κ) (wOut κ) S
  have habs : absorbAdversary ∅ St
        (maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C₁ κ) (x κ) target) κ z =
      sfeToTypedEnv (wIn κ) (wOut κ)
        (absorbAdversary ∅ S (liftHonestEnv n wIn wOut C₁ x target)) κ z := by
    dsimp only [absorbAdversary, sfeToTypedEnv, liftHonestEnv, Machine.link]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_map]
    refine bind_congr fun s => ?_
    refine congrArg (Functor.map Prod.fst) ?_
    conv_lhs => rw [← ProbOracleComp.simulate_query_self
      (maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C₁ κ) (x κ) target κ z)]
    conv_rhs => rw [← id_map (ProbOracleComp.simulate _ _), ← Prod.map_id]
    let M₁ := liftAdversary (n := n) (In := SFEInput (BitString (wIn κ)))
      (Out := SFEOutput (BitString (wOut κ))) (St κ ∅)
    let M₂ := liftAdversary (n := n) (In := SFEInput (List Bool))
      (Out := SFEOutput (List Bool)) (S κ ∅)
    let φ : M₂.State → M₁.State := fun t => t
    refine Machine.runFrom_simulate M₁ M₂ φ ProbOracleComp.query _ _ (fun q s' => ?_) _ s
    rcases q with ⟨i, xi⟩ | rq
    · dsimp only
      rw [Machine.runFrom_query, Machine.runFrom_map, Machine.runFrom_query,
        ProbOracleComp.simulate_map, Functor.map_map]
      simp only [M₁, M₂, liftAdversary, Machine.liftRight, StateT.run, StateT.lift,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        sfeInputToBitString?_ofBitString, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact bind_congr fun o => congrArg (fun r => pure (r, φ s')) (sfeOutputOpt_roundtrip o).symm
    · dsimp only
      rw [Machine.runFrom_query, Machine.runFrom_map, Machine.runFrom_query,
        ProbOracleComp.simulate_map, Functor.map_map]
      let p := ((S κ ∅).handle
        (Sum.map (Prod.map _root_.id sfeInputOfBitString) _root_.id rq)).run (s' : (S κ ∅).State)
      let f : GMWCircuitFamilyRealR n × (S κ ∅).State →
          GMWAuthRealR n (wOut κ) × (S κ ∅).State :=
        Prod.map (Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id) _root_.id
      change Machine.liftRightProgram
          (partySpec n (SFEInput (BitString (wIn κ))) (SFEOutput (BitString (wOut κ))))
          (f <$> ProbOracleComp.simulate _ p) =
        f <$> ProbOracleComp.simulate _
          (Machine.liftRightProgram (partySpec n (SFEInput (List Bool)) (SFEOutput (List Bool))) p)
      rw [Machine.liftRightProgram_eq_simulate, Machine.liftRightProgram_eq_simulate,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_simulate,
        ProbOracleComp.simulate_simulate]
      refine congrArg (Functor.map f) (congrArg (ProbOracleComp.simulate · p) (funext fun iq =>
        ?_))
      rcases iq with ⟨_, xi⟩ | _
      · cases hxi : sfeInputToBitString? (wIn κ) xi <;>
          simp [queryNet, hxi, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
            ProbOracleComp.simulate_pure]
      · simp [queryNet, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  have hideal : (exec (fsfeCircuitFamily n wIn wOut C₂).toProtocol S ∅
      (liftHonestEnv n wIn wOut C₁ x target) κ z).eval = PMF.pure false := by
    rw [exec_eq_exec_dummy, eval_exec_fsfeCircuitFamily_eq_fsfe, exec_dummyAdversary, ← habs,
      ← exec_dummyAdversary, ← exec_eq_exec_dummy]
    exact eval_exec_fsfe_maliciousGMWAuthHonestEnv_ne (C₁ κ) _ St (x κ) target hne κ z
  rw [advantage, eval_exec_liftHonestEnv_real C₁ x target κ z, hideal]
  simp [Game.advantage_pure_false, Game.succProbability]

/-- Wrong-circuit separation on `maliciousGMWCircuitFamilyProtocol` itself: evaluating
`realizeAndOrFamily` against `fsfeCircuitFamily` of `simAndFamily` (at `κ = 0, 1, 2`, party `1`
receives `OR` vs. `AND`) and evaluating a growing identity-wiring family against a growing
swap-wiring family (for every `κ : ℕ`) both give exact advantage `1` against every simulator `S`. -/
private example (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2))
    (κ : ℕ) (z : List Bool) :
    let w := fun k : ℕ => k + 1
    let x : (k : ℕ) → Fin 2 → BitString (k + 1) := fun _ i _ => i.val == 0
    let idFam : (k : ℕ) → Circuit Boolean.signature (2 * w k) (2 * w k) :=
      fun _ => Circuit.wiring Boolean.signature _root_.id
    let swapFam : (k : ℕ) → Circuit Boolean.signature (2 * w k) (2 * w k) :=
      fun k => Circuit.wiring Boolean.signature fun u =>
        ⟨(u.val + (k + 1)) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩
    (∀ k ∈ ([0, 1, 2] : List ℕ),
      advantage (maliciousGMWCircuitFamilyProtocol 2 w w realizeAndOrFamily)
        (fsfeCircuitFamily 2 w w simAndFamily).toProtocol (dummyAdversary 2 _ _) S ∅
        (liftHonestEnv 2 w w realizeAndOrFamily x 1) k z = 1) ∧
    advantage (maliciousGMWCircuitFamilyProtocol 2 w w idFam)
      (fsfeCircuitFamily 2 w w swapFam).toProtocol (dummyAdversary 2 _ _) S ∅
      (liftHonestEnv 2 w w idFam x 0) κ z = 1 := by
  intro w x idFam swapFam
  refine ⟨fun k hk => advantage_wrongCircuitFamily_eq_one _ _ S x 1 k z ?_,
    advantage_wrongCircuitFamily_eq_one _ _ S x 0 κ z ?_⟩
  · intro heq
    have hl := congrArg List.ofFn heq
    rw [← circuitFamilyEval_ofFn, ← circuitFamilyEval_ofFn] at hl
    rcases List.mem_cons.mp hk with rfl | hk
    · exact absurd hl (by decide)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact absurd hl (by decide)
      · obtain rfl := List.mem_singleton.mp hk
        exact absurd hl (by decide)
  · intro heq
    have h0 := congrArg (fun f : BitString (κ + 1) => f ⟨0, Nat.succ_pos κ⟩) heq
    have hmod : (κ + 1) % (2 * (κ + 1)) = κ + 1 := Nat.mod_eq_of_lt (by omega)
    simp [Cslib.Crypto.Protocols.MPC.circuitFunctionality, idFam, swapFam, x,
      BitString.blocksEquiv, finProdFinEquiv, hmod] at h0

end CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilyRealizeTests

/-!
## Tests for `AuthGMWMultiParty.MaliciousGMWWordOfHCom2OT`

External `module`-mode witnesses for `maliciousGMWWordProtocolOfHCom2OT`:

1. Two circuits with binary gates (`realizeAndOrFamily 0` at `n = 2`, `mixCircuit₃` at `n = 3`), an
   interactive environment `probeEnv` that reads `(κ, z)`, and the growing sampler `unarySampler`.
2. Error values strictly between `0` and `1`, the call-index boundary at the corruption sets `{1}`
   and `{1, 2}` (not downward closed), the bound without a call index at downward-closed sets, and
   for every corruption set the execution-capped target, both strict-PPT output laws, and negligible
   advantage.
3. `eagerProtocol` answers a party query before any input was submitted. It refutes the uncapped,
   the execution-capped, and the concrete emulation statements.
4. `doublingAdv` with `feedbackEnv` separates `maliciousGMWAuthTarget` from
   `maliciousGMWAuthExecCutTarget`.
5. `stashAdv` stores network replies of unbounded length. It is not `SteadyAdversaryAdmissible`, yet
   `execCap_maliciousGMWWordProtocolOfHCom2OT_of_cost` accepts it.
-/
namespace CslibFrontierTests.Crypto.MaliciousGMWWordOfHCom2OTTests

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT
open CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilyRealizeTests
open scoped NNReal

private abbrev BitEnv (n : ℕ) (Q R : Type) : Type :=
  Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R

private abbrev NetQ (n : ℕ) : Type := Unit ⊕ AuthGMWOfHCom2OTRealQ n

private abbrev NetR (n : ℕ) : Type := Unit ⊕ AuthGMWOfHCom2OTRealR n

private abbrev RealQ (n : ℕ) : Type := RoutedNetQ n (SFEInput (BitString 1)) (NetQ n)

private abbrev RealR (n : ℕ) : Type := RoutedNetR (SFEOutput (BitString 1)) (NetR n)

/-! ### 1. Circuits and interactive environment -/

/-- Three-party circuit with outputs `(x₀ ∧ x₁) ∨ x₂`, `¬(x₀ ∧ x₁)`, and `x₂`. -/
private def mixCircuit₃ : Circuit Boolean.signature (3 * 1) (3 * 1) where
  size := 3
  program := .gate (.gate (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
    ⟨.or, fun | 0 => .gate 0 | 1 => .input 2⟩) ⟨.not, fun _ => .gate 0⟩
  outputs := fun | 0 => .gate 1 | 1 => .gate 2 | 2 => .input 2

/-- Environment that submits the bit `|z| ≤ κ` as the input of party `i`, sends `ping` to the
adversary, and polls party `target`. -/
private def probeEnv {n : ℕ} {Q R : Type} (ping : Q) (i target : Fin n) : BitEnv n Q R :=
  fun κ z => do
    let _ ← queryParty i (.input fun _ => decide (z.length ≤ κ))
    let _ ← queryAdv ping
    let out ← queryParty target .query
    return out.isSome && decide (z.length ≤ κ)

private theorem probeEnv_isPPT {n : ℕ} [NeZero n] {Q R : Type} (ctl : WordPort Q R) (ping : Q)
    (i target : Fin n) : (probeEnv ping i target).IsPPT (sfePartyPort n 1 1) ctl := by
  let P := sfePartyPort n 1 1
  let iE := WordInterface.exec P ctl
  have hb : ComputableInPolyTime (fun e : EnvParam => decide (e.aux.length ≤ e.secParam))
      encEnvParam encBool := by
    have : ComputableInPolyTime (fun e : EnvParam => e.aux.length) encEnvParam encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp (by fun_prop)
    fun_prop
  have hin : ComputableInPolyTime (fun e : EnvParam =>
      P.query (i, .input fun _ => decide (e.aux.length ≤ e.secParam))) encEnvParam encBits := by
    convert ComputableInPolyTime.ite hb (.const (P.query (i, .input fun _ => true)))
      (.const (P.query (i, .input fun _ => false))) using 2 with e
    cases decide (e.aux.length ≤ e.secParam) <;> rfl
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (P.replyDecoder.decode p.2).isSome && decide (p.1.aux.length ≤ p.1.secParam))
      (encProd encEnvParam encBits) encBool := by
    have _ := P.replyDecoder.computableInPolyTime
    realize_ppt
  have hpoll := iE.isOraclePPTOn_lowerWith_queryBind (lim := EnvParam.replyBound)
    (q := fun _ : EnvParam => (.inl (target, .query) : (Fin n × SFEInput (BitString 1)) ⊕ Q))
    (k := fun e w => pure ((P.replyDecoder.decode w).isSome && decide (e.aux.length ≤ e.secParam)))
    (.const _) (.const _) (by fun_prop) (hfin.isOraclePPTOn.of_eq fun _ => by
      rw [ProbOracleComp.lowerWith_pure])
  refine (iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun e => .inl (i, .input fun _ => decide (e.aux.length ≤ e.secParam)))
    (.const (.inl () : iE.Channel)) hin (by fun_prop) (iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun _ => .inr ping) (.const _) (.const _) (by fun_prop) hpoll)).of_eq fun e => ?_
  refine congrArg (ProbOracleComp.lowerWith iE e.replyBound) ?_
  refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
    congrArg (_ >>= ·) (funext fun r => ?_)))
  exact congrArg (fun o : Option (SFEOutput (BitString 1)) =>
    pure (o.isSome && decide (e.aux.length ≤ e.secParam))) (P.replyDecoder.decode_enc r)

private theorem probeEnv_cost {n : ℕ} [NeZero n] {Q R : Type} (ctl : WordPort Q R) (ping : Q)
    (i target : Fin n) : HasPolyRequestCost (sfePartyPort n 1 1) ctl (probeEnv ping i target) := by
  let P := sfePartyPort n 1 1
  refine ⟨fun _ => ((P.query (i, .input fun _ => true)).length +
      (P.query (i, .input fun _ => false)).length + 1) + (((ctl.query ping).length + 1) +
      (((P.query (target, .query)).length + 1) + 0)), .const _, fun κ z =>
    ((OracleComp.IsCostBounded.query _).mono ?_).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  change (P.query (i, .input fun _ => decide (z.length ≤ κ))).length + 1 ≤ _
  cases decide (z.length ≤ κ) <;> omega

private theorem probeEnv_calls {n : ℕ} {Q R : Type} (ping : Q) (i target : Fin n) (κ : ℕ)
    (z : List Bool) : OracleComp.IsQueryBounded (probeEnv (R := R) ping i target κ z) 3 :=
  ((OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-! ### 2. Error values, call-index boundary, and negligible advantage -/

private theorem gmwCap_realizeAndOr : gmwCap 2 1 1 (realizeAndOrFamily 0) = fun _ => 14 := by
  funext _
  rw [gmwCap, gmwCapVal_eq, gmwOutBase_eq]
  rfl

private theorem gmwCap_mixCircuit₃ : gmwCap 3 1 1 mixCircuit₃ = fun _ => 20 := by
  funext _
  rw [gmwCap, gmwCapVal_eq, gmwOutBase_eq]
  rfl

private theorem gmwHybridBudget_realizeAndOr :
    gmwHybridBudget 2 1 1 (realizeAndOrFamily 0) = 16 := by
  rw [gmwHybridBudget_eq, gmwWireSpec_eq, gmwOutBase_eq]
  rfl

private theorem gmwHybridBudget_mixCircuit₃ : gmwHybridBudget 3 1 1 mixCircuit₃ = 22 := by
  rw [gmwHybridBudget_eq, gmwWireSpec_eq, gmwOutBase_eq]
  rfl

/-- The call-indexed error at `κ = 100` for the three calls of `probeEnv` lies strictly between `0`
and `1`. -/
private theorem err_realizeAndOr :
    0 < maliciousGMWWordOfHCom2OTErr 2 1 1 (realizeAndOrFamily 0) 100 3 ∧
      maliciousGMWWordOfHCom2OTErr 2 1 1 (realizeAndOrFamily 0) 100 3 < 1 := by
  rw [maliciousGMWWordOfHCom2OTErr, gmwCap_realizeAndOr, gmwHybridBudget_realizeAndOr]
  norm_num [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr,
    authGMWOfHCom2OTCalls, show pairCount 2 = 1 by decide, hComMulOfHCom2Err, hComMulOTErr,
    hComMulOTCalls, authGMWWordErr, authGMWPairCap, authGMWMultiCap, mpGMWPairStride,
    mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound, mulExtCap, mulSlotStride, mulCheckReps,
    mulOTLen]

private theorem err_mixCircuit₃ :
    0 < maliciousGMWWordOfHCom2OTErr 3 1 1 mixCircuit₃ 100 3 ∧
      maliciousGMWWordOfHCom2OTErr 3 1 1 mixCircuit₃ 100 3 < 1 := by
  rw [maliciousGMWWordOfHCom2OTErr, gmwCap_mixCircuit₃, gmwHybridBudget_mixCircuit₃]
  norm_num [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr,
    authGMWOfHCom2OTCalls, show pairCount 3 = 3 by decide, hComMulOfHCom2Err, hComMulOTErr,
    hComMulOTCalls, authGMWWordErr, authGMWPairCap, authGMWMultiCap, mpGMWPairStride,
    mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound, mulExtCap, mulSlotStride, mulCheckReps,
    mulOTLen]

private noncomputable abbrev port₃ : WordPort (RealQ 3) (RealR 3) :=
  maliciousGMWWordOfHCom2OTRealNetPort 3 1 1

private abbrev dummy₃ : Adversary 3 (RealQ 3) (RealR 3) (RealQ 3) (RealR 3) := dummyAdversary 3 _ _

/-- `probeEnv` at `n = 3` submitting an input of party `1`, sending an input of party `0` through
the adversary, and polling party `2`. -/
private abbrev probe₃ : BitEnv 3 (RealQ 3) (RealR 3) :=
  probeEnv (.inl (0, .input fun _ => true)) 1 2

private theorem probe₃_calls (Cset : Finset (Fin 3)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (absorbAdversary Cset dummy₃ probe₃ κ z) 3 := by
  rw [absorbAdversary_dummy]
  exact probeEnv_calls _ _ _ κ z

private theorem probe₃_tests (Cset : Finset (Fin 3)) :
    (maliciousGMWWordOfHCom2OTExecCutSource 3 1 1 port₃).Tests (sfePartyPort 3 1 1) port₃ dummy₃
      Cset probe₃ :=
  ⟨probeEnv_isPPT port₃ _ _ _, .inr ⟨Polynomial.C 3, fun κ z => by
    rw [Polynomial.eval_C]
    exact probe₃_calls Cset κ z⟩, probeEnv_cost port₃ _ _ _⟩

/-- Positive check at `n = 3` on `mixCircuit₃` for every corruption set `Cset`, with the dummy
adversary and `probe₃` admitted by the execution-capped source: the simulator keeps the untruncated
ideal execution within `ExecCap`, and both untruncated executions have strict-PPT output laws. -/
private example (Cset : Finset (Fin 3)) :
    let S := maliciousGMWWordSimOfHCom2OT 3 1 1 mixCircuit₃
    (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ port₃).Tests (sfePartyPort 3 1 1) port₃ S
      Cset probe₃ ∧
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol
      (compSim S dummy₃) Cset probe₃ κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWWordProtocolOfHCom2OT 3 1 1 mixCircuit₃) dummy₃ Cset probe₃ κ z) :=
  have hD := maliciousGMWWordOfHCom2OTSource_eligible_dummy 3 1 1
  have hZ := probe₃_tests Cset
  ⟨(maliciousGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier 3 1 1 mixCircuit₃).carry Cset
      probe₃ hZ,
    isPPT_ideal_exec_maliciousGMWWordOfHCom2OT_of_cost 3 1 1 mixCircuit₃ hD.2 Cset hZ.1 hZ.2.2,
    isPPT_real_exec_maliciousGMWWordOfHCom2OT_of_cost 3 1 1 mixCircuit₃ hD.1
      hD.2.requestCostBounded Cset hZ.1 hZ.2.2⟩

/-- Advantage of the environment `Z` with the dummy adversary, for the circuit `C`, the corruption
set `Cset`, and the auxiliary input `1 ^ κ`. -/
private noncomputable def dummyAdvantage {n : ℕ} (C : Circuit Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) (Z : BitEnv n (RealQ n) (RealR n)) (κ : ℕ) : ℝ≥0 :=
  Game.advantage
    (Computational.sampled (exec (maliciousGMWWordProtocolOfHCom2OT n 1 1 C) (dummyAdversary n _ _)
      Cset Z) unarySampler κ)
    (Computational.sampled (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
      (maliciousGMWWordSimOfHCom2OT n 1 1 C) Cset Z) unarySampler κ)

private theorem dummyAdvantage_le_and_negligible {n : ℕ} [NeZero n]
    (C : Circuit Boolean.signature (n * 1) (n * 1)) (Cset : Finset (Fin n))
    {Z : BitEnv n (RealQ n) (RealR n)}
    (hZ : Z.IsPPT (sfePartyPort n 1 1) (maliciousGMWWordOfHCom2OTRealNetPort n 1 1)) {q : ℕ}
    (hq : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) q) :
    (∀ κ, dummyAdvantage C Cset Z κ ≤ maliciousGMWWordOfHCom2OTErr n 1 1 C κ q) ∧
      Negligible (dummyAdvantage C Cset Z) := by
  have hD := maliciousGMWWordOfHCom2OTSource_eligible_dummy n 1 1
  refine ⟨fun κ => ?_, (maliciousGMWWordOfHCom2OTDummyWitness_of_syncBarrier n 1 1 C).close Cset Z
    ⟨hZ, .inr ⟨Polynomial.C q, fun κ z => ?_⟩⟩ unarySampler unarySampler_isPPTOn⟩
  · have h := (maliciousGMWWordOfHCom2OT_concreteWitness_of_syncBarrier n 1 1 C _ hD).bound κ q
      Cset Z unarySampler (.inr fun z _ => by
        rw [absorbAdversary_dummy]
        exact hq κ z)
    have hS : exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
        (compSim (maliciousGMWWordSimOfHCom2OT n 1 1 C) (dummyAdversary n _ _)) Cset Z =
        exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
          (maliciousGMWWordSimOfHCom2OT n 1 1 C) Cset Z := by
      funext κ z
      rw [exec_compSim, absorbAdversary_dummy]
    rwa [hS] at h
  · rw [absorbAdversary_dummy, Polynomial.eval_C]
    exact hq κ z

/-- For both circuits and every corruption set, the advantage of `probeEnv` is below `1` at
`κ = 100` and negligible in `κ`. -/
private example (C₂ : Finset (Fin 2)) (C₃ : Finset (Fin 3)) :
    let Z₂ : BitEnv 2 (RealQ 2) (RealR 2) := probeEnv (.inl (0, .input fun _ => true)) 1 0
    (dummyAdvantage (n := 2) (realizeAndOrFamily 0) C₂ Z₂ 100 < 1 ∧
      Negligible (dummyAdvantage (n := 2) (realizeAndOrFamily 0) C₂ Z₂)) ∧
    dummyAdvantage mixCircuit₃ C₃ probe₃ 100 < 1 ∧
      Negligible (dummyAdvantage mixCircuit₃ C₃ probe₃) := by
  intro Z₂
  have h₂ := dummyAdvantage_le_and_negligible (n := 2) (realizeAndOrFamily 0) C₂ (Z := Z₂)
    (probeEnv_isPPT _ _ _ _) (probeEnv_calls _ _ _)
  have h₃ := dummyAdvantage_le_and_negligible mixCircuit₃ C₃ (Z := probe₃)
    (probeEnv_isPPT _ _ _ _) (probeEnv_calls _ _ _)
  exact ⟨⟨(h₂.1 100).trans_lt err_realizeAndOr.2, h₂.2⟩, (h₃.1 100).trans_lt err_mixCircuit₃.2,
    h₃.2⟩

/-- Call-index boundary: with zero admitted calls the concrete source rejects `probe₃` at `{1}`
and `{1, 2}`, accepts it there with three calls, and accepts it at the downward-closed sets `∅`,
`{0}`, `{0, 1}`, and `Finset.univ` without a call bound. -/
private example :
    let src := maliciousGMWWordOfHCom2OTCallSource 3 1 1 port₃
    (∀ Cset ∈ ([{1}, {1, 2}] : List (Finset (Fin 3))), ∀ κ,
      ¬ src.tester κ 0 dummy₃ Cset probe₃ unarySampler ∧
        src.tester κ 3 dummy₃ Cset probe₃ unarySampler) ∧
    ∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))), ∀ κ,
      src.tester κ 0 dummy₃ Cset probe₃ unarySampler := by
  intro src
  refine ⟨fun Cset hC κ => ⟨fun h => h.elim (fun hdown => ?_) fun hq => ?_,
    .inr fun z _ => probe₃_calls Cset κ z⟩, fun Cset hC κ => .inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> revert hdown <;> decide
  · have h0 := hq (List.replicate κ true) (by simp [unarySampler, ProbComp.eval_pure])
    rw [absorbAdversary_dummy] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide

/-- Bounds for arbitrary, possibly unbounded, adversaries and environments at `n = 0` (no error) and
at `n = 2` for the downward-closed corruption set `{0}` (no call bound). -/
private example {Q R : Type} (C₀ : Circuit Boolean.signature (0 * 1) (0 * 1))
    (A₀ : ExecAdversary 0 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (NetQ 0) (NetR 0) Q R)
    (Z₀ : BitEnv 0 Q R)
    (A₂ : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (NetQ 2) (NetR 2) Q R)
    (Z₂ : BitEnv 2 Q R) (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfHCom2OT 0 1 1 C₀)
        (fsfe (MPC.circuitFunctionality 0 1 1 C₀)).toProtocol A₀
        (compSim (maliciousGMWWordSimOfHCom2OT 0 1 1 C₀) A₀) ∅ Z₀ κ z = 0 ∧
    advantage (maliciousGMWWordProtocolOfHCom2OT 2 1 1 (realizeAndOrFamily 0))
        (fsfe (MPC.circuitFunctionality 2 1 1 (realizeAndOrFamily 0))).toProtocol A₂
        (compSim (maliciousGMWWordSimOfHCom2OT 2 1 1 (realizeAndOrFamily 0)) A₂) {0} Z₂ κ z ≤
      authGMWOfHCom2OTBaseErr 2 (fun _ => 14) κ := by
  refine ⟨le_antisymm ((advantage_maliciousGMWWordOfHCom2OT_compSim_le_of_exact 0 1 1 C₀ A₀
    (fun i => i.elim0) Z₀ κ z).trans_eq ?_) zero_le, ?_⟩
  · simp [authGMWOfHCom2OTBaseErr, authGMWWordErr, show pairCount 0 = 0 from rfl]
  · rw [← gmwCap_realizeAndOr]
    exact advantage_maliciousGMWWordOfHCom2OT_compSim_le_of_exact 2 1 1 _ A₂ (by decide) Z₂ κ z

/-! ### 3. A protocol that outputs before any input refutes emulation -/

/-- Broken protocol that answers every party query with the output `1`, before any input. -/
private def eagerProtocol (n : ℕ) {SQ SR : Type} :
    Protocol n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (Unit ⊕ SQ) (Unit ⊕ SR) :=
  fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl (_, .input _), _ => pure (none, ())
      | .inl (_, .query), _ => pure (some (.output fun _ => true), ())
      | .inr _, _ => pure (.inl (), ()) }

/-- One-query environment that polls party `target` and tests for the output `1`. -/
private def pollEnv {n : ℕ} {Q R : Type} (target : Fin n) : BitEnv n Q R := fun _ _ =>
  (fun out => decide (out = some (.output fun _ => true))) <$> queryParty target .query

private theorem pollEnv_isPPT {n : ℕ} [NeZero n] {Q R : Type} (ctl : WordPort Q R)
    (target : Fin n) : (pollEnv target).IsPPT (sfePartyPort n 1 1) ctl := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) ctl
  let one : List Bool := (sfePartyPort n 1 1).reply (some (.output fun _ => true))
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ => .inl (target, .query)) (limit := EnvParam.replyBound)
    (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by fun_prop)
  refine (hq.map_with (f := fun _ w => decide (w = one)) (by realize_ppt)).of_eq fun e => ?_
  dsimp only [pollEnv, queryParty]
  rw [ProbOracleComp.lowerWith_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r =>
    decide_eq_decide.mpr (sfePartyPort n 1 1).reply.injective.eq_iff)

private theorem pollEnv_cost {n : ℕ} [NeZero n] {Q R : Type} (ctl : WordPort Q R)
    (target : Fin n) : HasPolyRequestCost (sfePartyPort n 1 1) ctl (pollEnv target) :=
  ⟨fun _ => ((sfePartyPort n 1 1).query (target, .query)).length + 1, .const _, fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem advantage_eager_eq_one {n : ℕ} {SQ SR : Type}
    (C : Circuit Boolean.signature (n * 1) (n * 1))
    (S : ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (BitString 1)) (Unit ⊕ SQ))
      (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ SR)))
    {Cset : Finset (Fin n)} {target : Fin n} (ht : target ∉ Cset) (κ : ℕ) (z : List Bool) :
    advantage (eagerProtocol n) (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
      (dummyAdversary n _ _) S Cset (pollEnv target) κ z = 1 := by
  have hreal : (exec (eagerProtocol n (SQ := SQ) (SR := SR)) (dummyAdversary n _ _) Cset
      (pollEnv target) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    simp [Machine.run, Machine.link, pollEnv, queryParty, corruptRouter, eagerProtocol, ht,
      StateT.run, Machine.runFrom_map, Machine.runFrom_query]
  have hideal : (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol S Cset (pollEnv target)
      κ z).eval = PMF.pure false := by
    let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
    let mk (s : (S κ Cset).State) : (execMachine F S κ Cset).State :=
      (s, ({} : SFEState n (BitString 1)))
    change (exec F S Cset (pollEnv target) κ z).eval = _
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hinit : (execMachine F S κ Cset).init.eval = (S κ Cset).init.eval.map mk := by
      simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, F,
        IdealFunctionality.toProtocol, fsfe, mk]
    rw [hinit, PMF.bind_map]
    refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_apply, pollEnv, queryParty]
    rw [Machine.runFrom_map, Machine.runFrom_query, execMachine_handle_inl_of_notMem F S κ Cset ht]
    have hend : PMF.map Prod.fst (Machine.closeEval
        (pure ((false, mk s) : Bool × (execMachine F S κ Cset).State))) = PMF.pure false := by
      rw [Machine.closeEval_pure, PMF.pure_map]
    exact hend
  rw [advantage, hreal, hideal]
  simp [Game.advantage_pure_false, Game.succProbability]

/-- `eagerProtocol 3` emulates `fsfe` for `mixCircuit₃` neither into the uncapped nor into the
execution-capped target, and no concrete emulation holds with the error
`maliciousGMWWordOfHCom2OTErr`, because `pollEnv` has advantage `1` against every simulator. -/
private example :
    let port := maliciousGMWWordOfHCom2OTRealNetPort 3 1 1
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) port
      (maliciousGMWWordOfHCom2OTSource 3 1 1 port) (maliciousGMWAuthTarget 3 1 1 _ _)
      (eagerProtocol 3) F ∧
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) port
      (maliciousGMWWordOfHCom2OTExecCutSource 3 1 1 port)
      (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ port) (eagerProtocol 3) F ∧
    ¬ Computational.ConcreteEmulates (maliciousGMWWordOfHCom2OTCallSource 3 1 1 port)
      (maliciousGMWWordCallTarget 3 1 1 port) (eagerProtocol 3) F (fun _ q => q)
      (maliciousGMWWordOfHCom2OTErr 3 1 1 mixCircuit₃) := by
  intro port F
  let D := dummy₃
  let Z : BitEnv 3 (RealQ 3) (RealR 3) := pollEnv 2
  have hD : (maliciousGMWWordOfHCom2OTSource 3 1 1 port).Eligible port D :=
    maliciousGMWWordOfHCom2OTSource_eligible_dummy 3 1 1
  have h01 : ∀ i j : Fin 3, i < j → j ∈ ({0, 1} : Finset (Fin 3)) → i ∈ ({0, 1} : Finset _) := by
    decide
  have hZ : Z.IsPPT (sfePartyPort 3 1 1) port := pollEnv_isPPT port 2
  have hadv (S) (κ : ℕ) : Game.advantage
      (Computational.sampled (exec (eagerProtocol 3) D {0, 1} Z) unarySampler κ)
      (Computational.sampled (exec F S {0, 1} Z) unarySampler κ) = 1 := by
    simp only [Computational.sampled, unarySampler, ProbComp.eval_pure, PMF.pure_bind]
    exact advantage_eager_eq_one mixCircuit₃ S (by decide) κ _
  have hfar (S) : ¬ Computational.Close (exec (eagerProtocol 3) D {0, 1} Z)
      (exec F S {0, 1} Z) := fun hc => by
    have h := hc unarySampler unarySampler_isPPTOn
    simp only [hadv S] at h
    exact not_negligible_const one_ne_zero h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨S, w⟩ := h D hD
  · exact hfar S (w.close {0, 1} Z ⟨hZ, .inl h01⟩)
  · exact hfar S (w.close {0, 1} Z ⟨hZ, .inl h01, pollEnv_cost port 2⟩)
  · exact absurd (w.bound 100 3 {0, 1} Z unarySampler (.inl h01))
      (by
        rw [hadv S]
        exact not_le.mpr err_mixCircuit₃.2)

/-! ### 4. Separation of the uncapped from the execution-capped target (#10521) -/

/-- Echo-doubling adversary: it never uses the network and answers a control word `w` by
`w ++ w`. -/
private def doublingAdv (n : ℕ) : Adversary n (List Bool) (List Bool) (RealQ n) (RealR n) :=
  bitsMapAdv n (RealQ n) (RealR n) fun w => w ++ w

private theorem bitsDoubleAdv_isPPT_steady (n : ℕ) {Q R : Type} (net : WordPort Q R) :
    let A := bitsMapAdv n Q R fun w => w ++ w
    A.IsPPT net msgPort ∧ SteadyAdversaryAdmissible net msgPort A := by
  have hppt := bitsMapAdv_isPPT n net (ComputableInPolyTime.id'.bitsAppend .id')
  refine ⟨hppt, ?_, fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩
  obtain ⟨cert⟩ := hppt
  exact cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton Unit)

private theorem doublingAdv_eligible (n : ℕ) [NeZero n] :
    (maliciousGMWWordOfHCom2OTExecCutSource n 1 1 msgPort).Eligible msgPort (doublingAdv n) :=
  bitsDoubleAdv_isPPT_steady n (maliciousGMWWordOfHCom2OTRealNetPort n 1 1)

/-- Environment that feeds each control reply back as the next control request for `κ + 1`
rounds, starting from a one-bit word. -/
private def feedbackEnv (n : ℕ) {In Out : Type} :
    Environment n In Out (List Bool) (List Bool) := fun κ _ =>
  (fun _ => true) <$> OracleComp.iterate (κ + 1) (fun w => queryAdv w) [true]

private theorem feedbackEnv_isPPT (n : ℕ) {In Out : Type}
    {party : WordPort (Fin n × In) (Option Out)} :
    (feedbackEnv n (In := In) (Out := Out)).IsPPT party msgPort := by
  let iE := WordInterface.exec party msgPort
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := fun e => e.secParam + 1)
    (step := fun (e : EnvParam) (w : List Bool) => List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w))
    (by fun_prop) (ComputableInPolyTime.const [true])
    (IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop))
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    fun e _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _)
  refine (hloop.map (ComputableInPolyTime.const true)).of_eq fun e => ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun f => (fun _ => true) <$> OracleComp.iterate (e.secParam + 1) f [true])
    (funext fun w => ?_)
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem feedbackEnv_calls (n κ : ℕ) {In Out : Type} (z : List Bool) :
    OracleComp.IsQueryBounded (feedbackEnv n (In := In) (Out := Out) κ z) (κ + 1) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  generalize κ + 1 = k
  generalize [true] = w
  induction k generalizing w with
  | zero => exact .pure _ 0
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, Nat.add_comm]
    exact (OracleComp.IsCostBounded.query _).bind fun u => ih u

/-- `k + 1` feedback rounds against a machine that doubles every control word need a reply cap of
at least `2 ^ (k + 1)` times the length of the initial word. -/
private theorem two_pow_mul_le_of_repliesFitOn {n L : ℕ} {In Out ιI : Type} {I : ιI → Type}
    {party : WordPort (Fin n × In) (Option Out)} {iI : WordInterface I}
    {M : Machine I (execSpec n In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) (k : ℕ) (w : List Bool)
    (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party msgPort) 0 L
      (fun _ => (pure [] : StateT Unit PMF (List Bool)))
      ((fun _ => true) <$> OracleComp.iterate (k + 1) (fun u => queryAdv u) w) s ()) :
    2 ^ (k + 1) * w.length ≤ L := by
  induction k generalizing w s with
  | zero =>
    rw [OracleComp.iterate_succ_bind, map_bind] at hfit
    cases hfit with
    | query fits _ =>
      obtain ⟨s', hs'⟩ := hM w s
      have h := fits ((w ++ w, s'), ()) (by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)
      change (w ++ w).length ≤ L at h
      simpa [two_mul] using h
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, map_bind] at hfit
    cases hfit with
    | query _ next =>
      obtain ⟨s', hs'⟩ := hM w s
      have h := ih (w ++ w) s' (next ((w ++ w, s'), ()) (by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl))
      rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
      exact h

/-- No simulator that answers every control word `w` by `w ++ w` satisfies `AdversaryCap` with
`feedbackEnv`. -/
private theorem not_adversaryCap_feedbackEnv {n : ℕ} {In Out Q R : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort Q R}
    {S : Adversary n (List Bool) (List Bool) Q R} (Cset : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net msgPort S Cset (feedbackEnv n) := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle := hcd κ
  simp only [Function.comp_def, encUnary_apply, List.length_replicate] at hle
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure]) κ [true] s₀
    (hreach ⟨κ, 0, []⟩ Unit (fun _ => pure []) () s₀ hs₀)
  rw [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Separation at `n = 3` for every corruption set `Cset`: for the `SteadyAdversaryAdmissible`
adversary `doublingAdv`, the uncapped emulation supplies a strict-PPT simulator `S`, and the
uncapped source (whose call bound `feedbackEnv` meets) and target admit `feedbackEnv`. The
execution-capped target rejects `S` with `feedbackEnv`, so the execution-capped source must reject
`feedbackEnv`, which has no request-cost bound, although it accepts `doublingAdv`. -/
private example (Cset : Finset (Fin 3)) :
    let A := doublingAdv 3
    let S := compSim (maliciousGMWWordSimOfHCom2OT 3 1 1 mixCircuit₃) A
    (maliciousGMWWordOfHCom2OTExecCutSource 3 1 1 msgPort).Eligible msgPort A ∧
    (maliciousGMWWordOfHCom2OTSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort A Cset
      (feedbackEnv 3) ∧
    Computational.Witness (sfePartyPort 3 1 1) msgPort
      (maliciousGMWWordOfHCom2OTSource 3 1 1 msgPort) (maliciousGMWAuthTarget 3 1 1 _ _)
      (maliciousGMWWordProtocolOfHCom2OT 3 1 1 mixCircuit₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol A S ∧
    ¬ (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ msgPort).Tests (sfePartyPort 3 1 1) msgPort
      S Cset (feedbackEnv 3) ∧
    ¬ HasPolyRequestCost (sfePartyPort 3 1 1) msgPort (feedbackEnv 3) := by
  intro A S
  have hA : (maliciousGMWWordOfHCom2OTExecCutSource 3 1 1 msgPort).Eligible msgPort A :=
    doublingAdv_eligible 3
  have hrej : ¬ (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ msgPort).Tests
      (sfePartyPort 3 1 1) msgPort S Cset (feedbackEnv 3) := fun h =>
    not_adversaryCap_feedbackEnv Cset (fun κ w s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, bitsMapAdv, StateT.run,
        Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1
  have hcalls : ∃ pZ, (absorbAdversary Cset A (feedbackEnv 3
      (In := SFEInput (BitString 1)) (Out := SFEOutput (BitString 1)))).PolyBounded pZ :=
    ⟨_, absorbAdversary_polyBounded Cset (pA := 0) (pZ := Polynomial.X + 1)
      (fun _ _ => ⟨.pure _ _, fun _ _ => .pure _ _⟩) fun κ z => by
        simpa using feedbackEnv_calls 3 κ z⟩
  exact ⟨hA, ⟨feedbackEnv_isPPT 3, .inr hcalls⟩,
    maliciousGMWWordOfHCom2OTWitness_of_syncBarrier 3 1 1 mixCircuit₃ msgPort hA, hrej,
    fun hcost => hrej ((maliciousGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier 3 1 1
      mixCircuit₃ msgPort hA).carry Cset (feedbackEnv 3)
        ⟨feedbackEnv_isPPT 3, .inr hcalls, hcost⟩)⟩

/-! ### 5. The real-side execution cap accepts a non-steady adversary -/

/-- Adversary that answers a control request with its state and then stores the reply of the network
to `q`. -/
private def stashAdv (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem stashAdv_isPPT (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    (stashAdv n net q).IsPPT net msgPort := by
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

private theorem stashAdv_cost (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net msgPort (stashAdv n net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

/-- If the network has infinitely many replies, the state growth of `stashAdv` cannot be bounded
independently of the reply bound: a steady certificate would encode them all in bounded length. -/
private theorem not_steady_stashAdv (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) {r : ℕ → R}
    (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net msgPort (stashAdv n net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (stashAdv n net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (stashAdv n net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net msgPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun a b h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (stashAdv n net q) (WordInterface.net net) (WordInterface.net msgPort)
        cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

/-- `stashAdv`, polling the commitment receipts of the first subroutine session, is strict PPT and
`AdversaryRequestCostBounded` but not `SteadyAdversaryAdmissible`. The real-side execution cap and
strict-PPT output law hold for it with `probeEnv` at the corruption set `{1}`, which is not downward
closed, without any call bound. -/
private example :
    let port := maliciousGMWWordOfHCom2OTRealNetPort 3 1 1
    let A : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (NetQ 3) (NetR 3)
      (List Bool) (List Bool) :=
      stashAdv 3 port (.inr (.inr (.inr (.sub 0 (.inl (1, .queryCommit 0 0))))))
    let Z : BitEnv 3 (List Bool) (List Bool) := probeEnv [true] 0 2
    let π := maliciousGMWWordProtocolOfHCom2OT 3 1 1 mixCircuit₃
    ¬ SteadyAdversaryAdmissible port msgPort A ∧
    Computational.ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfHCom2OTNetPort 3) msgPort π A {1}
      Z ∧
    IsPPT encBool (fun κ z => exec π A {1} Z κ z) := by
  intro port A Z π
  have hA : A.IsPPT port msgPort := stashAdv_isPPT 3 port _
  have hcostA := stashAdv_cost 3 port (.inr (.inr (.inr (.sub 0 (.inl (1, .queryCommit 0 0))))))
  have hcost := probeEnv_cost msgPort [true] (0 : Fin 3) 2
  refine ⟨not_steady_stashAdv 3 port _
      (r := fun k => .inr (.inr (.inr (.inr ⟨0, .inl (some (.committed 0 k))⟩)))) fun a b h => ?_,
    execCap_maliciousGMWWordProtocolOfHCom2OT_of_cost 3 1 1 mixCircuit₃ hA hcostA {1} Z hcost,
    isPPT_real_exec_maliciousGMWWordOfHCom2OT_of_cost 3 1 1 mixCircuit₃ hA hcostA {1}
      (probeEnv_isPPT msgPort [true] 0 2) hcost⟩
  exact (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj
    (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2)))).2

end CslibFrontierTests.Crypto.MaliciousGMWWordOfHCom2OTTests

/-!
## Tests for `AuthGMWMultiParty.MaliciousGMWWordOfBitOT`

External `module`-mode witnesses for `maliciousGMWWordProtocolOfBitOT` (reusing the circuits,
interactive `probeEnv`, `pollEnv`, `eagerProtocol`, `feedbackEnv`, and `stashAdv` fixtures from
`MaliciousGMWWordOfHCom2OTTests`, `MaliciousGMWCircuitFamilySimTests`, and
`MaliciousGMWCircuitFamilyRealizeTests`):

1. Concrete error bounds strictly between `0` and `1` at `n = 1` (`simNotFamily 1 0`, where
   `authGMWBitOTComErr` vanishes while the base bound stays positive), `n = 2`
   (`realizeAndOrFamily 0`), and `n = 3` (`mixCircuit₃`), plus strict-PPT certificates and
   arbitrary-control-port concrete, uncapped, and execution-capped emulation (including zero-width
   `simZeroFamily 2 0`).
2. Multi-`n` (`n = 1, 2, 3`) and full static corruption-set coverage with the `(κ, z)`-reading
   `probeEnv` and growing `unarySampler`, covering `dummyAdversary` and the non-dummy steady
   `bitOTDoublingAdv`, execution-capped witnesses, both closed strict-PPT output laws, negligible
   sampled advantage, and the call-index boundary across all eight corruption sets of `Fin 3` and
   `{1}` of `Fin 2`.
3. `n = 0` boundary (vanishing base and call-indexed errors, zero advantage for arbitrary unbounded
   adversaries and environments, `advantage_maliciousGMWWordOfBitOT_compSim_le`, negligibility, and
   emptiness of the `n = 0` party `WordPort`), plus call-bound-free pointwise bounds for
   downward-closed corruption sets at `n = 1, 2, 3`.
4. Forged-output refutation (`eagerProtocol 3`) of uncapped `EmulatesOn`, execution-capped
   `EmulatesOn`, and call-indexed `ConcreteEmulates`, checked at both downward-closed `{0, 1}` and
   non-downward-closed `{1, 2}`.
5. `#10521` target-hardening separation (`bitOTDoublingAdv` with `feedbackEnv 3`) for every
   corruption set of `Fin 3`, plus a request-cost-`0` private-coin witness showing
   `HasPolyRequestCost` alone does not imply `Environment.PolyBounded`.
6. Minimal-hypothesis non-steady adversary witness (`stashAdv`): strict PPT and
   `AdversaryRequestCostBounded` yet not `SteadyAdversaryAdmissible` (rejected by source
   eligibility), accepted by `execCap_maliciousGMWWordProtocolOfBitOT_of_cost` and *both*
   `isPPT_ideal_exec_maliciousGMWWordOfBitOT_of_cost` and
   `isPPT_real_exec_maliciousGMWWordOfBitOT_of_cost` for every corruption set of `Fin 3`.
-/
namespace CslibFrontierTests.Crypto.MaliciousGMWWordOfBitOTTests

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT
open CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilySimTests
open CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilyRealizeTests
open CslibFrontierTests.Crypto.MaliciousGMWWordOfHCom2OTTests
open scoped NNReal

private abbrev BitOTNetQ (n : ℕ) : Type := Unit ⊕ AuthGMWOfBitOTRealQ n

private abbrev BitOTNetR (n : ℕ) : Type := Unit ⊕ AuthGMWOfBitOTRealR n

private abbrev BitOTRealQ (n : ℕ) : Type := RoutedNetQ n (SFEInput (BitString 1)) (BitOTNetQ n)

private abbrev BitOTRealR (n : ℕ) : Type := RoutedNetR (SFEOutput (BitString 1)) (BitOTNetR n)

private noncomputable abbrev bitOTPort₃ : WordPort (BitOTRealQ 3) (BitOTRealR 3) :=
  maliciousGMWWordOfBitOTRealNetPort 3 1 1

private abbrev bitOTDummy₃ : Adversary 3 (BitOTRealQ 3) (BitOTRealR 3)
    (BitOTRealQ 3) (BitOTRealR 3) :=
  dummyAdversary 3 _ _

/-- `probeEnv` at `n = 3` submitting party `0`'s `(κ, z)`-dependent input, probing session `0`'s
commitment receipt port on the bit-OT network, and polling party `2`. -/
private abbrev bitOTProbe₃ : BitEnv 3 (BitOTRealQ 3) (BitOTRealR 3) :=
  probeEnv (.inr (.inr (.inr (.sub 0 (.inl (1, .queryCommit 0 0)))))) 0 2

/-- Echo-doubling adversary on the bit-OT real network port. -/
private def bitOTDoublingAdv (n : ℕ) :
    Adversary n (List Bool) (List Bool) (BitOTRealQ n) (BitOTRealR n) :=
  bitsMapAdv n (BitOTRealQ n) (BitOTRealR n) fun w => w ++ w

private theorem bitOTDoublingAdv_eligible (n : ℕ) [NeZero n] :
    (maliciousGMWWordOfBitOTExecCutSource n 1 1 msgPort).Eligible msgPort (bitOTDoublingAdv n) :=
  bitsDoubleAdv_isPPT_steady n (maliciousGMWWordOfBitOTRealNetPort n 1 1)

/-! ### 1. Concrete error bounds, strict-PPT certificates, and arbitrary-port emulation -/

private theorem gmwCap_simNot₁ : gmwCap 1 1 1 (simNotFamily 1 0) = fun _ => 8 := by
  funext _
  rw [gmwCap, gmwCapVal_eq, gmwOutBase_eq]
  rfl

private theorem bitOTErr_simNot₁ :
    0 < maliciousGMWWordOfBitOTErr 1 1 1 (simNotFamily 1 0) 100 3 ∧
      maliciousGMWWordOfBitOTErr 1 1 1 (simNotFamily 1 0) 100 3 < 1 := by
  rw [maliciousGMWWordOfBitOTErr, gmwCap_simNot₁]
  norm_num [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr,
    show pairCount 1 = 0 by decide, authGMWWordErr, authGMWMultiCap, mpGMWMultiStride]

private theorem bitOTErr_realizeAndOr :
    0 < maliciousGMWWordOfBitOTErr 2 1 1 (realizeAndOrFamily 0) 100 3 ∧
      maliciousGMWWordOfBitOTErr 2 1 1 (realizeAndOrFamily 0) 100 3 < 1 := by
  rw [maliciousGMWWordOfBitOTErr, gmwCap_realizeAndOr, gmwHybridBudget_realizeAndOr]
  norm_num [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWBitOTSlotSimBudget,
    authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls,
    show pairCount 2 = 1 by decide, hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls,
    authGMWWordErr, authGMWPairCap, authGMWMultiCap, mpGMWPairStride, mpGMWMultiStride,
    authGMWHybridBudget, ucAbsorbBound, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]

private theorem bitOTErr_mixCircuit₃ :
    0 < maliciousGMWWordOfBitOTErr 3 1 1 mixCircuit₃ 100 3 ∧
      maliciousGMWWordOfBitOTErr 3 1 1 mixCircuit₃ 100 3 < 1 := by
  rw [maliciousGMWWordOfBitOTErr, gmwCap_mixCircuit₃, gmwHybridBudget_mixCircuit₃]
  norm_num [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWBitOTSlotSimBudget,
    authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls,
    show pairCount 3 = 3 by decide, hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls,
    authGMWWordErr, authGMWPairCap, authGMWMultiCap, mpGMWPairStride, mpGMWMultiStride,
    authGMWHybridBudget, ucAbsorbBound, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]

/-- At `n = 1` the pairwise bit-OT commitment and string-OT terms vanish, leaving the strictly
positive session-`0` base error. At `n = 3` the base error and `authGMWBitOTComErr` are strictly
positive, and `maliciousGMWWordOfBitOTErr` is negligible along `κ ↦ κ + 1`. -/
private example (κ q : ℕ) :
    authGMWBitOTComErr 1 κ = 0 ∧
    maliciousGMWWordOfBitOTErr 1 1 1 (simNotFamily 1 0) κ q =
      authGMWOfBitOTBaseErr 1 (gmwCap 1 1 1 (simNotFamily 1 0)) κ ∧
    0 < authGMWOfBitOTBaseErr 1 (gmwCap 1 1 1 (simNotFamily 1 0)) 100 ∧
    0 < authGMWBitOTComErr 3 κ ∧
    Negligible (fun k => maliciousGMWWordOfBitOTErr 3 1 1 mixCircuit₃ k (k + 1)) := by
  have h1 : ∀ k r, maliciousGMWWordOfBitOTErr 1 1 1 (simNotFamily 1 0) k r =
      authGMWOfBitOTBaseErr 1 (gmwCap 1 1 1 (simNotFamily 1 0)) k := fun k r => by
    simp [maliciousGMWWordOfBitOTErr, authGMWOfBitOTErr, authGMWOfBitOTBaseErr,
      authGMWOfHCom2OTErr, show pairCount 1 = 0 by decide]
  refine ⟨by simp [authGMWBitOTComErr, show pairCount 1 = 0 by decide], h1 κ q,
    h1 100 3 ▸ bitOTErr_simNot₁.1, ?_,
    negligible_maliciousGMWWordOfBitOTErr 3 1 1 mixCircuit₃ (by fun_prop)⟩
  simp only [authGMWBitOTComErr, show pairCount 3 = 3 by decide]
  positivity

/-- Strict-PPT certificates and arbitrary-control-port concrete, uncapped, and execution-capped
emulation across `n = 1, 2, 3` and the zero-width boundary `simZeroFamily 2 0`. -/
private theorem bitOT_surface_ok (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (ctl : WordPort Q R) :
    let π := maliciousGMWWordProtocolOfBitOT n wIn wOut C
    let S := maliciousGMWWordSimOfBitOT n wIn wOut C
    let F := (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
    π.IsPPT (sfePartyPort n wIn wOut) (maliciousGMWWordOfBitOTNetPort n) ∧
    S.IsPPT (gmwAuthIdealNetPort n wIn wOut) (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) ∧
    (compSim S (dummyAdversary n _ _)).IsPPT (gmwAuthIdealNetPort n wIn wOut)
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) ∧
    Computational.ConcreteEmulates (maliciousGMWWordOfBitOTCallSource n wIn wOut ctl)
      (maliciousGMWWordCallTarget n wIn wOut ctl) π F (fun _ q => q)
      (maliciousGMWWordOfBitOTErr n wIn wOut C) ∧
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWWordOfBitOTSource n wIn wOut ctl) (maliciousGMWAuthTarget n wIn wOut Q R) π F ∧
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWWordOfBitOTExecCutSource n wIn wOut ctl)
      (maliciousGMWAuthExecCutTarget n wIn wOut C ctl) π F :=
  ⟨maliciousGMWWordProtocolOfBitOT_isPPT_of_fixedFinite n wIn wOut C,
    maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite n wIn wOut C,
    isPPT_compSim_maliciousGMWWordSimOfBitOT_of_fixedFinite n wIn wOut C
      (maliciousGMWWordOfBitOTSource_eligible_dummy n wIn wOut).2,
    maliciousGMWWordOfBitOT_concreteEmulates_of_syncBarrier n wIn wOut C ctl,
    maliciousGMWWordOfBitOT_emulatesOn_admissible_of_syncBarrier n wIn wOut C ctl,
    maliciousGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier n wIn wOut C ctl⟩

private example {Q R : Type} (ctl : WordPort Q R) :
    (maliciousGMWWordProtocolOfBitOT 1 1 1 (simNotFamily 1 0)).IsPPT
        (sfePartyPort 1 1 1) (maliciousGMWWordOfBitOTNetPort 1) ∧
    (maliciousGMWWordProtocolOfBitOT 2 1 1 (realizeAndOrFamily 0)).IsPPT
        (sfePartyPort 2 1 1) (maliciousGMWWordOfBitOTNetPort 2) ∧
    (maliciousGMWWordProtocolOfBitOT 3 1 1 mixCircuit₃).IsPPT
        (sfePartyPort 3 1 1) (maliciousGMWWordOfBitOTNetPort 3) ∧
    Computational.EmulatesOn (sfePartyPort 2 0 0) ctl
      (maliciousGMWWordOfBitOTExecCutSource 2 0 0 ctl)
      (maliciousGMWAuthExecCutTarget 2 0 0 (simZeroFamily 2 0) ctl)
      (maliciousGMWWordProtocolOfBitOT 2 0 0 (simZeroFamily 2 0))
      (fsfe (MPC.circuitFunctionality 2 0 0 (simZeroFamily 2 0))).toProtocol := by
  obtain ⟨-, -, -, -, -, hexec₀⟩ := bitOT_surface_ok 2 0 0 (simZeroFamily 2 0) ctl
  exact ⟨(bitOT_surface_ok 1 1 1 (simNotFamily 1 0) ctl).1,
    (bitOT_surface_ok 2 1 1 (realizeAndOrFamily 0) ctl).1,
    (bitOT_surface_ok 3 1 1 mixCircuit₃ ctl).1, hexec₀⟩

/-! ### 2. Multi-`n` and corruption-set coverage, output laws, and call-index boundary -/

private theorem bitOTProbe_calls {n : ℕ} (ping : BitOTRealQ n) (i target : Fin n)
    (Cset : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (absorbAdversary Cset (dummyAdversary n (BitOTRealQ n) (BitOTRealR n))
        (probeEnv ping i target) κ z) 3 := by
  rw [absorbAdversary_dummy]
  exact probeEnv_calls ping i target κ z

private theorem bitOTProbe_tests {n : ℕ} [NeZero n] (ping : BitOTRealQ n) (i target : Fin n)
    (Cset : Finset (Fin n)) :
    let port := maliciousGMWWordOfBitOTRealNetPort n 1 1
    (maliciousGMWWordOfBitOTExecCutSource n 1 1 port).Tests (sfePartyPort n 1 1) port
      (dummyAdversary n _ _) Cset (probeEnv ping i target) :=
  ⟨probeEnv_isPPT _ _ _ _, .inr ⟨Polynomial.C 3, fun κ z => by
    rw [Polynomial.eval_C]
    exact bitOTProbe_calls ping i target Cset κ z⟩, probeEnv_cost _ _ _ _⟩

/-- Sampled distinguishing advantage of `Z` with `dummyAdversary` against
`maliciousGMWWordSimOfBitOT` under the growing unary sampler `1 ^ κ`. -/
private noncomputable def bitOTDummyAdvantage {n : ℕ}
    (C : Circuit Boolean.signature (n * 1) (n * 1)) (Cset : Finset (Fin n))
    (Z : BitEnv n (BitOTRealQ n) (BitOTRealR n)) (κ : ℕ) : ℝ≥0 :=
  Game.advantage
    (Computational.sampled (exec (maliciousGMWWordProtocolOfBitOT n 1 1 C) (dummyAdversary n _ _)
      Cset Z) unarySampler κ)
    (Computational.sampled (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
      (maliciousGMWWordSimOfBitOT n 1 1 C) Cset Z) unarySampler κ)

private theorem bitOT_probe_execCut_ok {n : ℕ} [NeZero n]
    (C : Circuit Boolean.signature (n * 1) (n * 1)) (ping : BitOTRealQ n) (i target : Fin n)
    (Cset : Finset (Fin n)) :
    let port := maliciousGMWWordOfBitOTRealNetPort n 1 1
    let D := dummyAdversary n (BitOTRealQ n) (BitOTRealR n)
    let Z : BitEnv n (BitOTRealQ n) (BitOTRealR n) := probeEnv ping i target
    let π := maliciousGMWWordProtocolOfBitOT n 1 1 C
    let S := maliciousGMWWordSimOfBitOT n 1 1 C
    let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
    (maliciousGMWWordOfBitOTExecCutSource n 1 1 port).Eligible port D ∧
    (maliciousGMWAuthExecCutTarget n 1 1 C port).Tests (sfePartyPort n 1 1) port S Cset Z ∧
    Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordOfBitOTNetPort n) port π D Cset Z ∧
    (∀ κ, bitOTDummyAdvantage C Cset Z κ ≤ maliciousGMWWordOfBitOTErr n 1 1 C κ 3) ∧
    Negligible (bitOTDummyAdvantage C Cset Z) ∧
    IsPPT encBool (fun κ z => exec F S Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec π D Cset Z κ z) := by
  intro port D Z π S F
  have hD : (maliciousGMWWordOfBitOTExecCutSource n 1 1 port).Eligible port D :=
    maliciousGMWWordOfBitOTSource_eligible_dummy n 1 1
  have hZ := bitOTProbe_tests ping i target Cset
  have wDummy := maliciousGMWWordOfBitOTDummyWitness_of_syncBarrier n 1 1 C
  have wExec := maliciousGMWWordOfBitOT_execCut_dummy_witness_of_syncBarrier n 1 1 C
  have hS : exec F (compSim S D) Cset Z = exec F S Cset Z := by
    funext κ z
    rw [exec_compSim, absorbAdversary_dummy]
  refine ⟨hD, wExec.carry Cset Z hZ,
    execCap_maliciousGMWWordProtocolOfBitOT_of_cost n 1 1 C hD.1 hD.2.requestCostBounded Cset Z
      hZ.2.2,
    fun κ => ?_,
    wDummy.close Cset Z ⟨hZ.1, hZ.2.1⟩ unarySampler unarySampler_isPPTOn,
    (isPPT_ideal_exec_maliciousGMWWordOfBitOT_of_cost n 1 1 C hD.1 hD.2.requestCostBounded Cset
      hZ.1 hZ.2.2).congr fun κ z => congrArg ProbComp.eval (congrFun (congrFun hS κ) z),
    isPPT_real_exec_maliciousGMWWordOfBitOT_of_cost n 1 1 C hD.1 hD.2.requestCostBounded Cset
      hZ.1 hZ.2.2⟩
  have hb := (maliciousGMWWordOfBitOT_concreteWitness_of_syncBarrier n 1 1 C port hD).bound κ 3
    Cset Z unarySampler (.inr fun z _ => bitOTProbe_calls ping i target Cset κ z)
  rwa [hS] at hb

/-- Positive instantiation across `n = 1, 2, 3` and every static corruption set (including
non-downward-closed `{1}` at `n = 2` and `{1}`, `{2}`, `{0, 2}`, `{1, 2}` at `n = 3`): sampled
advantage of `probeEnv` is strictly below `1` at `κ = 100` and negligible in `κ`, the ideal
execution enters `maliciousGMWAuthExecCutTarget`, and both closed output laws are strict PPT. -/
private example (C₁ : Finset (Fin 1)) (C₂ : Finset (Fin 2)) (C₃ : Finset (Fin 3)) :
    let Z₁ : BitEnv 1 (BitOTRealQ 1) (BitOTRealR 1) := probeEnv (.inl (0, .input fun _ => true)) 0 0
    let Z₂ : BitEnv 2 (BitOTRealQ 2) (BitOTRealR 2) := probeEnv (.inl (0, .input fun _ => true)) 1 0
    (bitOTDummyAdvantage (n := 1) (simNotFamily 1 0) C₁ Z₁ 100 < 1 ∧
      Negligible (bitOTDummyAdvantage (n := 1) (simNotFamily 1 0) C₁ Z₁)) ∧
    (bitOTDummyAdvantage (n := 2) (realizeAndOrFamily 0) C₂ Z₂ 100 < 1 ∧
      Negligible (bitOTDummyAdvantage (n := 2) (realizeAndOrFamily 0) C₂ Z₂)) ∧
    (bitOTDummyAdvantage mixCircuit₃ C₃ bitOTProbe₃ 100 < 1 ∧
      Negligible (bitOTDummyAdvantage mixCircuit₃ C₃ bitOTProbe₃) ∧
      (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ bitOTPort₃).Tests (sfePartyPort 3 1 1)
        bitOTPort₃ (maliciousGMWWordSimOfBitOT 3 1 1 mixCircuit₃) C₃ bitOTProbe₃ ∧
      IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol
        (maliciousGMWWordSimOfBitOT 3 1 1 mixCircuit₃) C₃ bitOTProbe₃ κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (maliciousGMWWordProtocolOfBitOT 3 1 1 mixCircuit₃) bitOTDummy₃ C₃
          bitOTProbe₃ κ z)) := by
  obtain ⟨-, -, -, hle₁, hneg₁, -, -⟩ := bitOT_probe_execCut_ok (n := 1) (simNotFamily 1 0)
    (.inl (0, .input fun _ => true)) 0 0 C₁
  obtain ⟨-, -, -, hle₂, hneg₂, -, -⟩ := bitOT_probe_execCut_ok (n := 2) (realizeAndOrFamily 0)
    (.inl (0, .input fun _ => true)) 1 0 C₂
  obtain ⟨-, htgt₃, -, hle₃, hneg₃, hideal₃, hreal₃⟩ := bitOT_probe_execCut_ok mixCircuit₃
    (.inr (.inr (.inr (.sub 0 (.inl (1, .queryCommit 0 0)))))) 0 2 C₃
  exact ⟨⟨(hle₁ 100).trans_lt bitOTErr_simNot₁.2, hneg₁⟩,
    ⟨(hle₂ 100).trans_lt bitOTErr_realizeAndOr.2, hneg₂⟩,
    (hle₃ 100).trans_lt bitOTErr_mixCircuit₃.2, hneg₃, htgt₃, hideal₃, hreal₃⟩

/-- Non-dummy steady adversary `bitOTDoublingAdv 3` paired with the fixed-cost `probeEnv [true] 0 2`
is accepted by `maliciousGMWWordOfBitOTExecCutSource` for every corruption set of `Fin 3`, giving
both target `ExecCap`, `Computational.Close`, and both closed strict-PPT output laws. -/
private example (Cset : Finset (Fin 3)) :
    let A := bitOTDoublingAdv 3
    let S := compSim (maliciousGMWWordSimOfBitOT 3 1 1 mixCircuit₃) A
    let Z : BitEnv 3 (List Bool) (List Bool) := probeEnv [true] 0 2
    let π := maliciousGMWWordProtocolOfBitOT 3 1 1 mixCircuit₃
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol
    (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ msgPort).Tests (sfePartyPort 3 1 1) msgPort S
      Cset Z ∧
    Computational.Close (exec π A Cset Z) (exec F S Cset Z) ∧
    IsPPT encBool (fun κ z => exec F S Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec π A Cset Z κ z) := by
  intro A S Z π F
  have hA := bitOTDoublingAdv_eligible 3
  have hcalls : ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ :=
    ⟨_, absorbAdversary_polyBounded Cset (pA := 0) (pZ := Polynomial.C 3)
      (fun _ _ => ⟨.pure _ _, fun _ _ => .pure _ _⟩) fun κ z => by
        rw [Polynomial.eval_C]
        exact probeEnv_calls [true] 0 2 κ z⟩
  have hZ : (maliciousGMWWordOfBitOTExecCutSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort
      A Cset Z := ⟨probeEnv_isPPT msgPort [true] 0 2, .inr hcalls, probeEnv_cost msgPort [true] 0 2⟩
  have w := maliciousGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier 3 1 1 mixCircuit₃
    msgPort hA
  exact ⟨w.carry Cset Z hZ, w.close Cset Z hZ,
    isPPT_ideal_exec_maliciousGMWWordOfBitOT_of_cost 3 1 1 mixCircuit₃ hA.1 hA.2.requestCostBounded
      Cset hZ.1 hZ.2.2,
    isPPT_real_exec_maliciousGMWWordOfBitOT_of_cost 3 1 1 mixCircuit₃ hA.1 hA.2.requestCostBounded
      Cset hZ.1 hZ.2.2⟩

/-- Call-index boundary across all eight corruption sets of `Fin 3` and `{1}` of `Fin 2`: with `0`
allowed calls the concrete source rejects `probeEnv` on every non-downward-closed set and accepts it
with `3` calls, while every downward-closed set is accepted even at `0` calls. -/
private example :
    let src₂ := maliciousGMWWordOfBitOTCallSource 2 1 1 (maliciousGMWWordOfBitOTRealNetPort 2 1 1)
    let Z₂ : BitEnv 2 (BitOTRealQ 2) (BitOTRealR 2) := probeEnv (.inl (0, .input fun _ => true)) 1 0
    let src₃ := maliciousGMWWordOfBitOTCallSource 3 1 1 bitOTPort₃
    (∀ κ, ¬ src₂.tester κ 0 (dummyAdversary 2 _ _) {1} Z₂ unarySampler ∧
      src₂.tester κ 3 (dummyAdversary 2 _ _) {1} Z₂ unarySampler) ∧
    (∀ Cset ∈ ([{1}, {2}, {0, 2}, {1, 2}] : List (Finset (Fin 3))), ∀ κ,
      ¬ src₃.tester κ 0 bitOTDummy₃ Cset bitOTProbe₃ unarySampler ∧
        src₃.tester κ 3 bitOTDummy₃ Cset bitOTProbe₃ unarySampler) ∧
    ∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))), ∀ κ,
      src₃.tester κ 0 bitOTDummy₃ Cset bitOTProbe₃ unarySampler := by
  intro src₂ Z₂ src₃
  have hno0 : ∀ {n : ℕ} (ping : BitOTRealQ n) (i t : Fin n) (Cset : Finset (Fin n)) (κ : ℕ),
      ¬ (∀ z ∈ (unarySampler κ).eval.support,
        OracleComp.IsQueryBounded (absorbAdversary Cset
          (dummyAdversary n (BitOTRealQ n) (BitOTRealR n))
          (probeEnv ping i t) κ z) 0) := fun ping i t Cset κ hq => by
    have h0 := hq (List.replicate κ true) (by simp [unarySampler, ProbComp.eval_pure])
    rw [absorbAdversary_dummy] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)
  refine ⟨fun κ => ⟨fun h => h.elim (by decide) (hno0 _ _ _ _ κ),
      .inr fun z _ => bitOTProbe_calls _ _ _ {1} κ z⟩,
    fun Cset hC κ => ⟨fun h => h.elim (fun hdown => ?_) (hno0 _ _ _ _ κ),
      .inr fun z _ => bitOTProbe_calls _ _ _ Cset κ z⟩,
    fun Cset hC _ => .inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> revert hdown <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide

/-! ### 3. `n = 0` boundary and unbounded-adversary pointwise bounds -/

/-- `n = 0` boundary (zero error, zero advantage for arbitrary unbounded adversaries and
environments, call-indexed bound, negligibility, and emptiness of the `n = 0` party `WordPort`),
together with call-bound-free pointwise bounds at downward-closed corruption sets for `n = 1, 2, 3`
and the direct call-indexed bound at `n = 3`, `{1, 2}`. -/
private example {Q R : Type} (C₀ : Circuit Boolean.signature (0 * 1) (0 * 1))
    (A₀ : ExecAdversary 0 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (BitOTNetQ 0) (BitOTNetR 0) Q R) (Z₀ : BitEnv 0 Q R)
    (A₁ : ExecAdversary 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (BitOTNetQ 1) (BitOTNetR 1) Q R) (Z₁ : BitEnv 1 Q R) (C₁ : Finset (Fin 1))
    (A₂ : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (BitOTNetQ 2) (BitOTNetR 2) Q R) (Z₂ : BitEnv 2 Q R)
    (A₃ : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (BitOTNetQ 3) (BitOTNetR 3) Q R) (Z₃ : BitEnv 3 Q R) (κ q : ℕ) (z : List Bool) :
    authGMWOfBitOTBaseErr 0 (gmwCap 0 1 1 C₀) κ = 0 ∧
    maliciousGMWWordOfBitOTErr 0 1 1 C₀ κ q = 0 ∧
    advantage (maliciousGMWWordProtocolOfBitOT 0 1 1 C₀)
        (fsfe (MPC.circuitFunctionality 0 1 1 C₀)).toProtocol A₀
        (compSim (maliciousGMWWordSimOfBitOT 0 1 1 C₀) A₀) ∅ Z₀ κ z = 0 ∧
    advantage (maliciousGMWWordProtocolOfBitOT 0 1 1 C₀)
        (fsfe (MPC.circuitFunctionality 0 1 1 C₀)).toProtocol (dummyAdversary 0 _ _)
        (compSim (maliciousGMWWordSimOfBitOT 0 1 1 C₀) (dummyAdversary 0 _ _)) ∅
        (fun _ _ => pure true) κ z ≤ maliciousGMWWordOfBitOTErr 0 1 1 C₀ κ 0 ∧
    Negligible (fun k => maliciousGMWWordOfBitOTErr 0 1 1 C₀ k (k + 1)) ∧
    IsEmpty (WordPort (Fin 0 × SFEInput (BitString 1)) R) ∧
    advantage (maliciousGMWWordProtocolOfBitOT 1 1 1 (simNotFamily 1 0))
        (fsfe (MPC.circuitFunctionality 1 1 1 (simNotFamily 1 0))).toProtocol A₁
        (compSim (maliciousGMWWordSimOfBitOT 1 1 1 (simNotFamily 1 0)) A₁) C₁ Z₁ κ z ≤
      authGMWOfBitOTBaseErr 1 (fun _ => 8) κ ∧
    advantage (maliciousGMWWordProtocolOfBitOT 2 1 1 (realizeAndOrFamily 0))
        (fsfe (MPC.circuitFunctionality 2 1 1 (realizeAndOrFamily 0))).toProtocol A₂
        (compSim (maliciousGMWWordSimOfBitOT 2 1 1 (realizeAndOrFamily 0)) A₂) {0} Z₂ κ z ≤
      authGMWOfBitOTBaseErr 2 (fun _ => 14) κ ∧
    advantage (maliciousGMWWordProtocolOfBitOT 3 1 1 mixCircuit₃)
        (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol A₃
        (compSim (maliciousGMWWordSimOfBitOT 3 1 1 mixCircuit₃) A₃) {0, 1} Z₃ κ z ≤
      authGMWOfBitOTBaseErr 3 (fun _ => 20) κ ∧
    advantage (maliciousGMWWordProtocolOfBitOT 3 1 1 mixCircuit₃)
        (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol bitOTDummy₃
        (compSim (maliciousGMWWordSimOfBitOT 3 1 1 mixCircuit₃) bitOTDummy₃) {1, 2} bitOTProbe₃
        κ z ≤ maliciousGMWWordOfBitOTErr 3 1 1 mixCircuit₃ κ 3 := by
  have hbase0 : authGMWOfBitOTBaseErr 0 (gmwCap 0 1 1 C₀) κ = 0 := by
    simp [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr,
      show pairCount 0 = 0 from rfl]
  have herr0 : maliciousGMWWordOfBitOTErr 0 1 1 C₀ κ q = 0 := by
    simp [maliciousGMWWordOfBitOTErr, authGMWOfBitOTErr, authGMWBitOTComErr, authGMWOfHCom2OTErr,
      authGMWOfHCom2OTBaseErr, authGMWWordErr, show pairCount 0 = 0 from rfl]
  refine ⟨hbase0, herr0,
    le_antisymm ((advantage_maliciousGMWWordOfBitOT_compSim_le_of_exact 0 1 1 C₀ A₀
      (fun i => i.elim0) Z₀ κ z).trans_eq hbase0) zero_le,
    advantage_maliciousGMWWordOfBitOT_compSim_le 0 1 1 C₀ (dummyAdversary 0 _ _) ∅
      (fun _ _ => pure true) κ 0 z (by
        rw [absorbAdversary_dummy]
        exact .pure true 0),
    negligible_maliciousGMWWordOfBitOTErr 0 1 1 C₀ (by fun_prop),
    ⟨fun wp => (wp.queryDecoder.decode []).1.elim0⟩, ?_, ?_, ?_,
    advantage_maliciousGMWWordOfBitOT_compSim_le 3 1 1 mixCircuit₃ bitOTDummy₃ {1, 2} bitOTProbe₃
      κ 3 z (bitOTProbe_calls _ _ _ {1, 2} κ z)⟩
  · rw [← gmwCap_simNot₁]
    exact advantage_maliciousGMWWordOfBitOT_compSim_le_of_exact 1 1 1 _ A₁
      (fun i j hij => absurd hij (by omega)) Z₁ κ z
  · rw [← gmwCap_realizeAndOr]
    exact advantage_maliciousGMWWordOfBitOT_compSim_le_of_exact 2 1 1 _ A₂ (by decide) Z₂ κ z
  · rw [← gmwCap_mixCircuit₃]
    exact advantage_maliciousGMWWordOfBitOT_compSim_le_of_exact 3 1 1 _ A₃ (by decide) Z₃ κ z

/-! ### 4. Forged-output refutation witness -/

private theorem pollEnv_calls {n : ℕ} {Q R : Type} (target : Fin n) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pollEnv (Q := Q) (R := R) target κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- `eagerProtocol 3` (which forges output `1` before any input is submitted) refutes uncapped
`EmulatesOn`, execution-capped `EmulatesOn`, and call-indexed `ConcreteEmulates` (at error
`maliciousGMWWordOfBitOTErr`), witnessed by `pollEnv` at both downward-closed `{0, 1}` (honest
party `2`) and non-downward-closed `{1, 2}` (honest party `0`). -/
private example :
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol
    let E : Protocol 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (BitOTNetQ 3) (BitOTNetR 3) := eagerProtocol 3
    (∀ (S : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (SFEBackdoor 3) (SFEBackdoorReply 3) (BitOTRealQ 3) (BitOTRealR 3)) (κ : ℕ) (z : List Bool),
      advantage E F bitOTDummy₃ S {0, 1} (pollEnv 2) κ z = 1 ∧
      advantage E F bitOTDummy₃ S {1, 2} (pollEnv 0) κ z = 1) ∧
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) bitOTPort₃
      (maliciousGMWWordOfBitOTSource 3 1 1 bitOTPort₃) (maliciousGMWAuthTarget 3 1 1 _ _) E F ∧
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) bitOTPort₃
      (maliciousGMWWordOfBitOTExecCutSource 3 1 1 bitOTPort₃)
      (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ bitOTPort₃) E F ∧
    ¬ Computational.ConcreteEmulates (maliciousGMWWordOfBitOTCallSource 3 1 1 bitOTPort₃)
      (maliciousGMWWordCallTarget 3 1 1 bitOTPort₃) E F (fun _ q => q)
      (maliciousGMWWordOfBitOTErr 3 1 1 mixCircuit₃) := by
  intro F E
  let Z : BitEnv 3 (BitOTRealQ 3) (BitOTRealR 3) := pollEnv 0
  have hD := maliciousGMWWordOfBitOTSource_eligible_dummy 3 1 1
  have hZ : Z.IsPPT (sfePartyPort 3 1 1) bitOTPort₃ := pollEnv_isPPT bitOTPort₃ 0
  have hq : ∀ κ z, OracleComp.IsQueryBounded (absorbAdversary {1, 2} bitOTDummy₃ Z κ z) 3 :=
    fun κ z => by
      rw [absorbAdversary_dummy]
      exact (pollEnv_calls 0 κ z).mono (by omega)
  have hpoly : ∃ pZ, (absorbAdversary {1, 2} bitOTDummy₃ Z).PolyBounded pZ :=
    ⟨Polynomial.C 3, fun κ z => by
      rw [Polynomial.eval_C]
      exact hq κ z⟩
  have hadv (S) (κ : ℕ) : Game.advantage
      (Computational.sampled (exec E bitOTDummy₃ {1, 2} Z) unarySampler κ)
      (Computational.sampled (exec F S {1, 2} Z) unarySampler κ) = 1 := by
    simp only [Computational.sampled, unarySampler, ProbComp.eval_pure, PMF.pure_bind]
    exact advantage_eager_eq_one mixCircuit₃ S (by decide) κ _
  have hfar (S) : ¬ Computational.Close (exec E bitOTDummy₃ {1, 2} Z) (exec F S {1, 2} Z) :=
    fun hc => by
      have h := hc unarySampler unarySampler_isPPTOn
      simp only [hadv S] at h
      exact not_negligible_const one_ne_zero h
  refine ⟨fun S κ z => ⟨advantage_eager_eq_one mixCircuit₃ S (by decide) κ z,
      advantage_eager_eq_one mixCircuit₃ S (by decide) κ z⟩,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h bitOTDummy₃ hD
    exact hfar S (w.close {1, 2} Z ⟨hZ, .inr hpoly⟩)
  · obtain ⟨S, w⟩ := h bitOTDummy₃ hD
    exact hfar S (w.close {1, 2} Z ⟨hZ, .inr hpoly, pollEnv_cost bitOTPort₃ 0⟩)
  · obtain ⟨S, w⟩ := h bitOTDummy₃ hD
    exact absurd (w.bound 100 3 {1, 2} Z unarySampler (.inr fun z _ => hq 100 z)) (by
      rw [hadv S]
      exact not_le.mpr bitOTErr_mixCircuit₃.2)

/-! ### 5. `#10521` target-hardening separation and request-cost vs. call-bound witness -/

/-- Separation at `n = 3` for every corruption set `Cset`: `bitOTDoublingAdv 3` is eligible in both
source profiles, the uncapped source and target accept `feedbackEnv 3` with an explicit uncapped
`Computational.Witness`, yet the composed simulator violates `Computational.AdversaryCap`, so both
`maliciousGMWAuthExecCutTarget` and `maliciousGMWWordOfBitOTExecCutSource` reject `feedbackEnv 3`,
and `feedbackEnv 3` fails `HasPolyRequestCost`. -/
private example (Cset : Finset (Fin 3)) :
    let A := bitOTDoublingAdv 3
    let S := compSim (maliciousGMWWordSimOfBitOT 3 1 1 mixCircuit₃) A
    (maliciousGMWWordOfBitOTExecCutSource 3 1 1 msgPort).Eligible msgPort A ∧
    (maliciousGMWWordOfBitOTSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort A Cset
      (feedbackEnv 3) ∧
    Computational.Witness (sfePartyPort 3 1 1) msgPort
      (maliciousGMWWordOfBitOTSource 3 1 1 msgPort) (maliciousGMWAuthTarget 3 1 1 _ _)
      (maliciousGMWWordProtocolOfBitOT 3 1 1 mixCircuit₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol A S ∧
    (maliciousGMWAuthTarget 3 1 1 _ _).Tests (sfePartyPort 3 1 1) msgPort S Cset (feedbackEnv 3) ∧
    ¬ Computational.AdversaryCap (sfePartyPort 3 1 1) (gmwAuthIdealNetPort 3 1 1) msgPort S Cset
      (feedbackEnv 3) ∧
    ¬ (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ msgPort).Tests (sfePartyPort 3 1 1) msgPort
      S Cset (feedbackEnv 3) ∧
    ¬ (maliciousGMWWordOfBitOTExecCutSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1) msgPort A
      Cset (feedbackEnv 3) ∧
    ¬ HasPolyRequestCost (sfePartyPort 3 1 1) msgPort (feedbackEnv 3) := by
  intro A S
  have hA := bitOTDoublingAdv_eligible 3
  have hcap : ¬ Computational.AdversaryCap (sfePartyPort 3 1 1) (gmwAuthIdealNetPort 3 1 1) msgPort
      S Cset (feedbackEnv 3) :=
    not_adversaryCap_feedbackEnv Cset fun κ w s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, bitOTDoublingAdv, bitsMapAdv, StateT.run,
        Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrej : ¬ (maliciousGMWAuthExecCutTarget 3 1 1 mixCircuit₃ msgPort).Tests
      (sfePartyPort 3 1 1) msgPort S Cset (feedbackEnv 3) := fun h => hcap h.2.1
  have hcalls : ∃ pZ, (absorbAdversary Cset A (feedbackEnv 3
      (In := SFEInput (BitString 1)) (Out := SFEOutput (BitString 1)))).PolyBounded pZ :=
    ⟨_, absorbAdversary_polyBounded Cset (pA := 0) (pZ := Polynomial.X + 1)
      (fun _ _ => ⟨.pure _ _, fun _ _ => .pure _ _⟩) fun κ z => by
        simpa using feedbackEnv_calls 3 κ z⟩
  have hsrc : ¬ (maliciousGMWWordOfBitOTExecCutSource 3 1 1 msgPort).Tests (sfePartyPort 3 1 1)
      msgPort A Cset (feedbackEnv 3) := fun h =>
    hrej ((maliciousGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier 3 1 1 mixCircuit₃
      msgPort hA).carry Cset (feedbackEnv 3) h)
  exact ⟨hA, ⟨feedbackEnv_isPPT 3, .inr hcalls⟩,
    maliciousGMWWordOfBitOTWitness_of_syncBarrier 3 1 1 mixCircuit₃ msgPort hA,
    ⟨feedbackEnv_isPPT 3, trivial⟩, hcap, hrej, hsrc,
    fun hcost => hsrc ⟨feedbackEnv_isPPT 3, .inr hcalls, hcost⟩⟩

/-- Draw `k` private samples and issue no external oracle query. -/
private def sampleCoins : ℕ → ProbOracleComp
    (execSpec 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (BitOTRealQ 3) (BitOTRealR 3)) Bool
  | 0 => pure true
  | k + 1 => ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun _ => sampleCoins k

private theorem le_of_isQueryBounded_sampleCoins {k q : ℕ}
    (h : OracleComp.IsQueryBounded (sampleCoins k) q) : k ≤ q := by
  induction k generalizing q with
  | zero => exact Nat.zero_le q
  | succ k ih =>
    obtain ⟨hq, h⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have := ih (h 0)
    omega

/-- Drawing `2 ^ κ` private samples has request cost `0` yet no polynomial `OracleComp` call bound,
showing `HasPolyRequestCost` alone does not imply `Environment.PolyBounded`. -/
private example :
    let Z : BitEnv 3 (BitOTRealQ 3) (BitOTRealR 3) := fun κ _ => sampleCoins (2 ^ κ)
    HasPolyRequestCost (sfePartyPort 3 1 1) bitOTPort₃ Z ∧
      ¬ ∃ p, (absorbAdversary {1} bitOTDummy₃ Z).PolyBounded p := by
  intro Z
  refine ⟨⟨fun _ => 0, .const 0, fun κ _ => ?_⟩, fun ⟨p, hp⟩ => ?_⟩
  · change OracleComp.IsCostBounded _ (sampleCoins (2 ^ κ)) 0
    induction 2 ^ κ with
    | zero => exact OracleComp.IsCostBounded.pure true 0
    | succ k ih => exact (ProbOracleComp.isCostBounded_sample _ _).bind (m := 0) fun _ => ih
  · rw [absorbAdversary_dummy] at hp
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
    obtain ⟨κ, hκ⟩ := Filter.eventually_atTop.mp
      (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
    have h₁ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκ κ le_rfl
    exact absurd ((le_of_isQueryBounded_sampleCoins (hp κ [])).trans (hcd κ)) h₁.not_ge

/-! ### 6. Minimal-hypothesis non-steady adversary witness -/

/-- `stashAdv` polling session `0`'s commitment receipts on `bitOTPort₃` is strict PPT and
`AdversaryRequestCostBounded`, yet not `SteadyAdversaryAdmissible` (hence ineligible for
`maliciousGMWWordOfBitOTExecCutSource`). Nevertheless, for every corruption set `Cset` of `Fin 3`
(including non-downward-closed ones) and with no call bound, the real-side `ExecCap` and *both* the
ideal-world and real-world closed strict-PPT output laws apply to it. -/
private example (Cset : Finset (Fin 3)) :
    let q : BitOTRealQ 3 := .inr (.inr (.inr (.sub 0 (.inl (1, .queryCommit 0 0)))))
    let A : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (BitOTNetQ 3) (BitOTNetR 3) (List Bool) (List Bool) := stashAdv 3 bitOTPort₃ q
    let Z : BitEnv 3 (List Bool) (List Bool) := probeEnv [true] 0 2
    let π := maliciousGMWWordProtocolOfBitOT 3 1 1 mixCircuit₃
    let S := maliciousGMWWordSimOfBitOT 3 1 1 mixCircuit₃
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 mixCircuit₃)).toProtocol
    A.IsPPT bitOTPort₃ msgPort ∧
    AdversaryRequestCostBounded bitOTPort₃ msgPort A ∧
    ¬ SteadyAdversaryAdmissible bitOTPort₃ msgPort A ∧
    ¬ (maliciousGMWWordOfBitOTExecCutSource 3 1 1 msgPort).Eligible msgPort A ∧
    Computational.ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfBitOTNetPort 3) msgPort π A Cset
      Z ∧
    IsPPT encBool (fun κ z => exec F (compSim S A) Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec π A Cset Z κ z) := by
  intro q A Z π S F
  have hA : A.IsPPT bitOTPort₃ msgPort := stashAdv_isPPT 3 bitOTPort₃ q
  have hcostA : AdversaryRequestCostBounded bitOTPort₃ msgPort A := stashAdv_cost 3 bitOTPort₃ q
  have hnot : ¬ SteadyAdversaryAdmissible bitOTPort₃ msgPort A :=
    not_steady_stashAdv 3 bitOTPort₃ q
      (r := fun k => .inr (.inr (.inr (.inr ⟨0, .inl (some (.committed 0 k))⟩)))) fun _ _ h =>
        (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj
          (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2)))).2
  have hZ := probeEnv_isPPT msgPort [true] (0 : Fin 3) 2
  have hcost := probeEnv_cost msgPort [true] (0 : Fin 3) 2
  exact ⟨hA, hcostA, hnot, fun helig => hnot helig.2,
    execCap_maliciousGMWWordProtocolOfBitOT_of_cost 3 1 1 mixCircuit₃ hA hcostA Cset Z hcost,
    isPPT_ideal_exec_maliciousGMWWordOfBitOT_of_cost 3 1 1 mixCircuit₃ hA hcostA Cset hZ hcost,
    isPPT_real_exec_maliciousGMWWordOfBitOT_of_cost 3 1 1 mixCircuit₃ hA hcostA Cset hZ hcost⟩

end CslibFrontierTests.Crypto.MaliciousGMWWordOfBitOTTests

/-!
## External `module`-mode tests for `HComMulWordExecCut` (`#1212`, `#10521`)

Covers every public declaration of `AuthGMWFromHComAnd.HComMulWordExecCut` together with the
re-exported `hComMulExecCutTarget` and `execCap_fHComMulWord_of_cost`:

1. `(κ, z)`-scaling interactive environment `mulScaleEnv` proved unbounded in `κ` (at `z = []`) and
   in `z` (at `κ = 0`), with positive non-vacuity across all four static corruption sets
   `C : Finset (Fin 2)` using growing `unarySampler`.
2. `Computational.RuntimeBudget` concrete emulation (`hComMulExecCutRuntimeSource`,
   `hComMulExecCutRuntimeTarget`, `hComMulWord_execCut_concreteWitness`,
   `hComMulWord_execCut_concreteEmulates`), explicit polynomial schedule with positive `env.states`
   and sampled advantage `< 1 / 2` at `κ = 7`, zero-state `RuntimeBudget` negative witnesses,
   polymorphic `hComMulWord_emulatesOn_execCut_admissible` at `linCap` and `cap = 0`,
   super-polynomial `2 ^ κ` (for concrete emulation, real `ExecCap`, and both closed `IsPPT` laws),
   and doubly exponential `2 ^ (2 ^ κ)` (for re-exported ideal `execCap_fHComMulWord_of_cost`).
3. Concrete stateful non-steady adversary `stashAdv` proved to fail `SteadyAdversaryAdmissible` and
   `hComMulExecCutSource.Eligible`, yet accepted by `execCap_hComMulWordProtocol_of_cost`,
   `isPPT_ideal_exec_hComMulWord_execCut`, and `isPPT_real_exec_hComMulWord_execCut` across every
   `C : Finset (Fin 2)` at both `linCap` and `2 ^ κ`.
4. `#10521` echo-doubling separation (`mulDoublingAdv` + `feedbackEnv 2`) showing uncapped
   `hComMulSource` / `hComMulTarget` admit the interaction while `hComMulExecCutTarget` /
   `hComMulExecCutSource` reject it (`¬ AdversaryCap`, `¬ ExecCap`, `¬ Tests`, no `Witness` from
   `hComMulSource` to `hComMulExecCutTarget`), alongside positive poly-cost pairing of
   `mulDoublingAdv` with `mulScaleEnv`.
-/
namespace CslibFrontierTests.Crypto.HComMulWordExecCutTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HComMulSimWord
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT
open CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilyRealizeTests
  (bitsMapAdv unarySampler unarySampler_isPPTOn)
open CslibFrontierTests.Crypto.MaliciousGMWWordOfHCom2OTTests
  (bitsDoubleAdv_isPPT_steady feedbackEnv feedbackEnv_isPPT not_adversaryCap_feedbackEnv
    stashAdv stashAdv_isPPT stashAdv_cost not_steady_stashAdv)
open scoped NNReal

private def linCap (κ : ℕ) : ℕ := κ + 2

private theorem computable_linCap : ComputableInPolyTime linCap encUnary encNat := by
  unfold linCap
  realize_ppt

private theorem polyBounded_linCap : PolynomiallyBounded linCap := by
  unfold linCap
  fun_prop

/-! ### 1. `(κ, z)`-scaling interactive environment -/

private theorem computable_mulCommit {α : Type} {enc : α ↪ List Bool}
    {id : α → ℕ} {b : α → Bool} (hid : ComputableInPolyTime id enc encNat)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => hcomMulPartyPort.query ((0 : Fin 2), .commit (id a) (b a)))
      enc encBits :=
  have hq : ComputableInPolyTime (fun a => HComMulInput.commit (id a) (b a)) enc encHComMulInput :=
    (ComputableInPolyTime.bitsCons (.const false) (hid.prod hb).encoding_comp).of_enc_eq fun _ => by
      rw [encHComMulInput_apply]
      rfl
  ((ComputableInPolyTime.const (0 : Fin 2)).prod hq).encoding_comp

private theorem computable_mulQueryCommit {α : Type} {enc : α ↪ List Bool} {id : α → ℕ}
    (hid : ComputableInPolyTime id enc encNat) :
    ComputableInPolyTime (fun a => hcomMulPartyPort.query ((1 : Fin 2), .queryCommit (id a)))
      enc encBits :=
  have hq : ComputableInPolyTime (fun a => HComMulInput.queryCommit (id a)) enc encHComMulInput :=
    (ComputableInPolyTime.bitsAppend (.const [true, true, false]) hid.encoding_comp).of_enc_eq
      fun _ => by
        rw [encHComMulInput_apply]
        rfl
  ((ComputableInPolyTime.const (1 : Fin 2)).prod hq).encoding_comp

/-- Interactive environment querying `.commit κ (z.headD false)` at party `0`, a fixed control query
`q`, and `.queryCommit z.length` at party `1`, scaling in both `κ` and `z.length`. -/
private def mulScaleEnv {Q R : Type} (q : Q) :
    Environment 2 HComMulInput HComMulOutput Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .commit κ (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr q)
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), .queryCommit z.length))
  pure (o.isSome ^^ z.headD false)

private theorem mulScaleEnv_isPPT {Q R : Type} (control : WordPort Q R) (q : Q) :
    (mulScaleEnv (R := R) q).IsPPT hcomMulPartyPort control := by
  let iE := WordInterface.exec hcomMulPartyPort control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hk : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hz : ComputableInPolyTime (fun e : EnvParam => e.aux.length) encEnvParam encNat := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_mulCommit hk hb) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_mulQueryCommit hz) hlim
  have _ := hcomMulPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (hcomMulPartyPort.replyDecoder.decode p.2).isSome ^^ p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e u => pure ((hcomMulPartyPort.replyDecoder.decode u).isSome ^^
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [mulScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem mulScaleEnv_cost {Q R : Type} (control : WordPort Q R) (q : Q) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost
        (mulScaleEnv (R := R) q κ z) (B (κ, z)) := by
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have hz : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
      (encProd encUnary encBits) encNat := by realize_ppt
  have _ := computable_mulCommit hk hb
  have _ := computable_mulQueryCommit hz
  exact ⟨fun p =>
      (hcomMulPartyPort.query ((0 : Fin 2), .commit p.1 (p.2.headD false))).length + 1 +
      (((control.query q).length + 1) +
      ((hcomMulPartyPort.query ((1 : Fin 2), .queryCommit p.2.length)).length + 1 + 0)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- `mulScaleEnv` has genuinely `(κ, z)`-scaling request cost: it is unbounded in `κ` even at
`z = []` (exceeding every `z`-only bound `B z` at `κ = 2 ^ B []`), and unbounded in `z` even at
`κ = 0` (exceeding every `κ`-only bound `B κ` at `z = List.replicate (2 ^ B 0) true`). -/
private example {Q R : Type} (control : WordPort Q R) (q : Q) :
    (¬ ∃ B : List Bool → ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec hcomMulPartyPort control).requestCost
      (mulScaleEnv (R := R) q κ z) (B z)) ∧
    (¬ ∃ B : ℕ → ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec hcomMulPartyPort control).requestCost
      (mulScaleEnv (R := R) q κ z) (B κ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (2 ^ B []) [])).1
    have hlen : (encNat (2 ^ B [])).length ≤
        (hcomMulPartyPort.query ((0 : Fin 2), .commit (2 ^ B []) false)).length := by
      change (encNat (2 ^ B [])).length ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]
    have hpow : (encNat (2 ^ B [])).length = B [] + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
    change (hcomMulPartyPort.query ((0 : Fin 2), .commit (2 ^ B []) false)).length + 1 ≤ B [] at h1
    omega
  · rintro ⟨B, hB⟩
    let z := List.replicate (2 ^ B 0) true
    have hstep1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB 0 z)).2 none
    have hstep2 := (OracleComp.IsCostBounded.liftBind_iff.mp hstep1).2
      (control.replyDecoder.decode [])
    have h3 := (OracleComp.IsCostBounded.liftBind_iff.mp hstep2).1
    have hlen : (encNat z.length).length ≤
        (hcomMulPartyPort.query ((1 : Fin 2), .queryCommit z.length)).length := by
      change (encNat z.length).length ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]
    have hpow : (encNat z.length).length = B 0 + 1 := by
      simp only [z, List.length_replicate, encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
    have hle : (hcomMulPartyPort.query ((1 : Fin 2), .queryCommit z.length)).length + 1 ≤ B 0 :=
      h3.trans (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
    omega

/-! ### 2. Positive non-vacuity, `RuntimeBudget` concrete emulation, and scaling schedules -/

/-- Positive non-vacuity across all four static corruption sets `C : Finset (Fin 2)` using the
`(κ, z)`-scaling environment `mulScaleEnv` and growing `unarySampler`: dummy eligibility, source and
target test admission, real-side `ExecCap`, dummy and admissible witnesses, direct ideal-execution
strict PPT of `hComMulSimWord`, both closed strict-PPT output laws, and negligible sampled
advantage. -/
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
    let SD := hComMulSimWord linCap
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR) :=
      mulScaleEnv (.inl ((0 : Fin 2), .commit 0 true))
    (hComMulExecCutSource hcomMulRealNetPort).Eligible hcomMulRealNetPort D ∧
    (hComMulExecCutSource hcomMulRealNetPort).Tests hcomMulPartyPort hcomMulRealNetPort D C Z ∧
    (hComMulExecCutTarget linCap hcomMulRealNetPort).Tests hcomMulPartyPort hcomMulRealNetPort
      SD C Z ∧
    (hComMulExecCutTarget linCap hcomMulRealNetPort).Tests hcomMulPartyPort hcomMulRealNetPort
      (compSim SD D) C Z ∧
    (hComMulExecCutCallTarget linCap hcomMulRealNetPort).adversary SD ∧
    (hComMulExecCutCallTarget linCap hcomMulRealNetPort).tester 0 0 SD C Z unarySampler ∧
    Computational.ExecCap hcomMulPartyPort hcomMulCompNetPort hcomMulRealNetPort
      (hComMulWordProtocol linCap) D C Z ∧
    IsPPT encBool (fun κ z => exec (fHComMulWord linCap).toProtocol SD C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (fHComMulWord linCap).toProtocol (compSim SD D) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (hComMulWordProtocol linCap) D C Z κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComMulWordProtocol linCap) D C Z) unarySampler κ)
      (Computational.sampled (exec (fHComMulWord linCap).toProtocol SD C Z) unarySampler κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComMulWordProtocol linCap) D C Z) unarySampler κ)
      (Computational.sampled (exec (fHComMulWord linCap).toProtocol (compSim SD D) C Z)
        unarySampler κ)) := by
  intro D SD Z
  have hD : (hComMulExecCutSource hcomMulRealNetPort).Eligible hcomMulRealNetPort D :=
    hComMulSource_eligible_dummy
  have hZ : (hComMulExecCutSource hcomMulRealNetPort).Tests hcomMulPartyPort hcomMulRealNetPort
      D C Z := ⟨mulScaleEnv_isPPT hcomMulRealNetPort _, mulScaleEnv_cost hcomMulRealNetPort _⟩
  have hdw := hComMulWord_execCut_dummy_witness computable_linCap polyBounded_linCap
  have haw := hComMulWord_execCut_admissible_witness computable_linCap polyBounded_linCap
    hcomMulRealNetPort hD
  exact ⟨hD, hZ, hdw.carry C Z hZ, haw.carry C Z hZ, hdw.eligible, hdw.carry C Z hZ,
    execCap_hComMulWordProtocol_of_cost linCap hD.1 hD.2.requestCostBounded C Z hZ.2,
    hdw.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex hcomMulIn)
      (fHComMulWord_isPPT computable_linCap).toProtocol hZ,
    isPPT_ideal_exec_hComMulWord_execCut computable_linCap hD.1 hD.2.requestCostBounded C hZ.1 hZ.2,
    isPPT_real_exec_hComMulWord_execCut computable_linCap hD.1 hD.2.requestCostBounded C hZ.1 hZ.2,
    hdw.close C Z hZ unarySampler unarySampler_isPPTOn,
    haw.close C Z hZ unarySampler unarySampler_isPPTOn⟩

/-- Concrete `RuntimeBudget` schedules and polymorphic emulation across all four static corruption
sets `C : Finset (Fin 2)` and arbitrary control ports `control`: explicit polynomial schedule with
positive `env.states`, target admission into `hComMulExecCutRuntimeTarget`, sampled advantage
`< 1 / 2` at `κ = 7`, zero-state `RuntimeBudget` rejections on both concrete profiles, polymorphic
`ConcreteEmulates` (at `linCap` and super-polynomial `2 ^ κ`), and polymorphic
`EmulatesOn` (at `linCap` and `cap = 0`). -/
private example (C : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR) :=
      mulScaleEnv (.inl ((0 : Fin 2), .commit 0 true))
    (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, 0 < (budget κ).env.states ∧
          (hComMulExecCutRuntimeSource hcomMulRealNetPort).tester κ (budget κ) D C Z unarySampler ∧
          (hComMulExecCutRuntimeTarget linCap hcomMulRealNetPort).tester κ (budget κ)
            (compSim (hComMulSimWord linCap) D) C Z unarySampler) ∧
        Game.advantage
          (Computational.sampled (exec (hComMulWordProtocol linCap) D C Z) unarySampler 7)
          (Computational.sampled (exec (fHComMulWord linCap).toProtocol
            (compSim (hComMulSimWord linCap) D) C Z) unarySampler 7) < (2 : ℝ≥0)⁻¹) ∧
      ¬ (hComMulExecCutRuntimeSource hcomMulRealNetPort).tester 0
          ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z unarySampler ∧
      ¬ (hComMulExecCutRuntimeTarget linCap hcomMulRealNetPort).tester 0
          ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ (hComMulSimWord linCap) C Z unarySampler ∧
      Computational.ConcreteEmulates (hComMulExecCutRuntimeSource control)
        (hComMulExecCutRuntimeTarget linCap control) (hComMulWordProtocol linCap)
        (fHComMulWord linCap).toProtocol (fun _ b => b)
        (fun κ _ => (linCap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.ConcreteEmulates (hComMulExecCutRuntimeSource control)
        (hComMulExecCutRuntimeTarget (fun κ => 2 ^ κ) control)
        (hComMulWordProtocol fun κ => 2 ^ κ) (fHComMulWord fun κ => 2 ^ κ).toProtocol
        (fun _ b => b)
        (fun κ _ => ((2 ^ κ : ℕ) : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.EmulatesOn hcomMulPartyPort control (hComMulExecCutSource control)
        (hComMulExecCutTarget linCap control) (hComMulWordProtocol linCap)
        (fHComMulWord linCap).toProtocol ∧
      Computational.EmulatesOn hcomMulPartyPort control (hComMulExecCutSource control)
        (hComMulExecCutTarget (fun _ => 0) control) (hComMulWordProtocol fun _ => 0)
        (fHComMulWord fun _ => 0).toProtocol := by
  intro D Z
  have hZ := mulScaleEnv_isPPT hcomMulRealNetPort (.inl ((0 : Fin 2), .commit 0 true))
  have hcost := mulScaleEnv_cost hcomMulRealNetPort (.inl ((0 : Fin 2), .commit 0 true))
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ unarySampler_isPPTOn (fun _ => 0) (.const 0)
  have hcw := hComMulWord_execCut_concreteWitness computable_linCap hcomMulRealNetPort
    hComMulSource_eligible_dummy
  have hstep (κ : ℕ) : 0 < (budget κ).env.states ∧
      (hComMulExecCutRuntimeSource hcomMulRealNetPort).tester κ (budget κ) D C Z unarySampler ∧
      (hComMulExecCutRuntimeTarget linCap hcomMulRealNetPort).tester κ (budget κ)
        (compSim (hComMulSimWord linCap) D) C Z unarySampler := by
    have ht : (hComMulExecCutRuntimeSource hcomMulRealNetPort).tester κ (budget κ) D C Z
        unarySampler := ⟨hcost, Nat.zero_le _, hrun κ⟩
    have hpos : 0 < (budget κ).env.states := by
      have henv := (hrun κ).1
      cases hst : (budget κ).env with
      | mk tapes states steps =>
        rw [hst] at henv
        cases states with
        | zero => exact absurd henv Computational.not_withinEnvControlTime_zero_states
        | succ m => exact Nat.succ_pos m
    exact ⟨hpos, ht, hcw.carry κ (budget κ) C Z unarySampler ht⟩
  have hzero : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encNat := .const 0
  have hzeroP : PolynomiallyBounded (fun _ : ℕ => 0) := .const 0
  exact ⟨⟨budget, hpoly, hstep, (hcw.bound 7 (budget 7) C Z unarySampler (hstep 7).2.1).trans_lt
      (by norm_num [linCap])⟩,
    fun ⟨_, _, h0, _⟩ => Computational.not_withinEnvControlTime_zero_states h0,
    fun ⟨_, _, h0, _⟩ => Computational.not_withinEnvControlTime_zero_states h0,
    hComMulWord_execCut_concreteEmulates computable_linCap control,
    hComMulWord_execCut_concreteEmulates ComputableInPolyTime.binary_two_pow control,
    hComMulWord_emulatesOn_execCut_admissible computable_linCap polyBounded_linCap control,
    hComMulWord_emulatesOn_execCut_admissible hzero hzeroP control⟩

/-- Scaling schedules and arbitrary `cap : ℕ → ℕ`: both `execCap_fHComMulWord_of_cost` and
`execCap_hComMulWordProtocol_of_cost` (together with the underlying `cap`-independent bridge lemma
`repliesFitOn_of_hComMulWordProtocol_empty`) hold for
arbitrary `cap : ℕ → ℕ` and doubly exponential `2 ^ (2 ^ κ)` even against non-steady `stashAdv`,
while both closed `IsPPT` output laws hold at super-polynomial `2 ^ κ` without
`PolynomiallyBounded cap`. -/
private example (cap : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let towerCap : ℕ → ℕ := fun κ => 2 ^ (2 ^ κ)
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let D := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
    let S : ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
        (List Bool) (List Bool) :=
      stashAdv 2 hcomMulIdealNetPort (.inl ((0 : Fin 2), .queryCommit 0))
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR) :=
      mulScaleEnv (.inl ((0 : Fin 2), .commit 0 true))
    ¬ SteadyAdversaryAdmissible hcomMulIdealNetPort msgPort S ∧
      Computational.ExecCap hcomMulPartyPort hcomMulBackPort msgPort
        (fHComMulWord towerCap).toProtocol S C (mulScaleEnv [true]) ∧
      Computational.ExecCap hcomMulPartyPort hcomMulBackPort msgPort
        (fHComMulWord cap).toProtocol S C (mulScaleEnv [true]) ∧
      Computational.ExecCap hcomMulPartyPort hcomMulCompNetPort hcomMulRealNetPort
        (hComMulWordProtocol towerCap) D C Z ∧
      Computational.ExecCap hcomMulPartyPort hcomMulCompNetPort hcomMulRealNetPort
        (hComMulWordProtocol cap) D C Z ∧
      (∃ B, ∀ s₀ ∈ (corruptRouter C (hComMulWordProtocol cap κ C)).init.eval.support,
        RepliesFitOn (corruptRouter C (hComMulWordProtocol cap κ C)) WordInterface.empty
          (WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort)
          0 (256 * B + 4 * κ + 1024) (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (Z κ z) s₀ PUnit.unit) ∧
      IsPPT encBool (fun κ z => exec (fHComMulWord expCap).toProtocol
        (compSim (hComMulSimWord expCap) D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (hComMulWordProtocol expCap) D C Z κ z) := by
  intro towerCap expCap D S Z
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hD := hComMulSource_eligible_dummy
  have hnotS : ¬ SteadyAdversaryAdmissible hcomMulIdealNetPort msgPort S :=
    not_steady_stashAdv 2 hcomMulIdealNetPort _
      (r := fun k => Sum.inl (some (.committed k))) fun _ _ h =>
        HComMulOutput.committed.inj (Option.some.inj (Sum.inl.inj h))
  obtain ⟨B, _, hB⟩ := mulScaleEnv_cost hcomMulRealNetPort (.inl ((0 : Fin 2), .commit 0 true))
  exact ⟨hnotS,
    execCap_fHComMulWord_of_cost towerCap (stashAdv_isPPT 2 hcomMulIdealNetPort _)
      (stashAdv_cost 2 hcomMulIdealNetPort _) C _ (mulScaleEnv_cost msgPort [true]),
    execCap_fHComMulWord_of_cost cap (stashAdv_isPPT 2 hcomMulIdealNetPort _)
      (stashAdv_cost 2 hcomMulIdealNetPort _) C _ (mulScaleEnv_cost msgPort [true]),
    execCap_hComMulWordProtocol_of_cost towerCap hD.1 hD.2.requestCostBounded C Z
      (mulScaleEnv_cost hcomMulRealNetPort _),
    execCap_hComMulWordProtocol_of_cost cap hD.1 hD.2.requestCostBounded C Z
      (mulScaleEnv_cost hcomMulRealNetPort _),
    ⟨B (κ, z), fun s₀ hs₀ =>
      repliesFitOn_of_hComMulWordProtocol_empty (Z κ z) hs₀ (hB κ z) PUnit.unit⟩,
    isPPT_ideal_exec_hComMulWord_execCut hexp hD.1 hD.2.requestCostBounded C
      (mulScaleEnv_isPPT hcomMulRealNetPort _) (mulScaleEnv_cost hcomMulRealNetPort _),
    isPPT_real_exec_hComMulWord_execCut hexp hD.1 hD.2.requestCostBounded C
      (mulScaleEnv_isPPT hcomMulRealNetPort _) (mulScaleEnv_cost hcomMulRealNetPort _)⟩

/-! ### 3. Concrete non-steady adversary witness (`stashAdv`) -/

/-- `stashAdv` polling party `0`'s commitment receipts on `hcomMulRealNetPort` is strict PPT and
`AdversaryRequestCostBounded` yet fails `SteadyAdversaryAdmissible` and
`hComMulExecCutSource.Eligible`, while still satisfying `execCap_hComMulWordProtocol_of_cost` (for
arbitrary `cap : ℕ → ℕ`, including `linCap` and `2 ^ κ`) and both closed strict-PPT output laws
(`isPPT_ideal_exec_hComMulWord_execCut`, `isPPT_real_exec_hComMulWord_execCut`) across every
`C : Finset (Fin 2)`. -/
private example (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR
        (List Bool) (List Bool) :=
      stashAdv 2 hcomMulRealNetPort (.inl ((0 : Fin 2), .queryCommit 0))
    let Z : Environment 2 HComMulInput HComMulOutput (List Bool) (List Bool) :=
      mulScaleEnv [true]
    A.IsPPT hcomMulRealNetPort msgPort ∧
      AdversaryRequestCostBounded hcomMulRealNetPort msgPort A ∧
      ¬ SteadyAdversaryAdmissible hcomMulRealNetPort msgPort A ∧
      ¬ (hComMulExecCutSource msgPort).Eligible msgPort A ∧
      Computational.ExecCap hcomMulPartyPort hcomMulCompNetPort msgPort
        (hComMulWordProtocol cap) A C Z ∧
      Computational.ExecCap hcomMulPartyPort hcomMulCompNetPort msgPort
        (hComMulWordProtocol linCap) A C Z ∧
      IsPPT encBool (fun κ z => exec (fHComMulWord linCap).toProtocol
        (compSim (hComMulSimWord linCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (hComMulWordProtocol linCap) A C Z κ z) ∧
      Computational.ExecCap hcomMulPartyPort hcomMulCompNetPort msgPort
        (hComMulWordProtocol expCap) A C Z ∧
      IsPPT encBool (fun κ z => exec (fHComMulWord expCap).toProtocol
        (compSim (hComMulSimWord expCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (hComMulWordProtocol expCap) A C Z κ z) := by
  intro expCap A Z
  have hA : A.IsPPT hcomMulRealNetPort msgPort := stashAdv_isPPT 2 hcomMulRealNetPort _
  have hAcost : AdversaryRequestCostBounded hcomMulRealNetPort msgPort A :=
    stashAdv_cost 2 hcomMulRealNetPort _
  have hnot : ¬ SteadyAdversaryAdmissible hcomMulRealNetPort msgPort A :=
    not_steady_stashAdv 2 hcomMulRealNetPort _
      (r := fun k => Sum.inl (some (.committed k))) fun _ _ h =>
        HComMulOutput.committed.inj (Option.some.inj (Sum.inl.inj h))
  have hZ := mulScaleEnv_isPPT msgPort [true]
  have hcost := mulScaleEnv_cost msgPort [true]
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  exact ⟨hA, hAcost, hnot, fun h => hnot h.2,
    execCap_hComMulWordProtocol_of_cost cap hA hAcost C Z hcost,
    execCap_hComMulWordProtocol_of_cost linCap hA hAcost C Z hcost,
    isPPT_ideal_exec_hComMulWord_execCut computable_linCap hA hAcost C hZ hcost,
    isPPT_real_exec_hComMulWord_execCut computable_linCap hA hAcost C hZ hcost,
    execCap_hComMulWordProtocol_of_cost expCap hA hAcost C Z hcost,
    isPPT_ideal_exec_hComMulWord_execCut hexp hA hAcost C hZ hcost,
    isPPT_real_exec_hComMulWord_execCut hexp hA hAcost C hZ hcost⟩

/-! ### 4. `#10521` echo-doubling separation from uncapped `hComMulTarget` -/

private def mulDoublingAdv :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR
      (List Bool) (List Bool) :=
  bitsMapAdv 2 _ _ fun w => w ++ w

/-- `#10521` echo-doubling separation at `linCap` across every static corruption set
`C : Finset (Fin 2)`: uncapped `hComMulSource` and `hComMulTarget` admit
`(mulDoublingAdv, feedbackEnv 2)` with an explicit uncapped `Computational.Witness`, whereas
`hComMulExecCutTarget` and `hComMulExecCutSource` reject the interaction (`¬ AdversaryCap`,
`¬ ExecCap`, `¬ Tests`, and no `Witness` from uncapped `hComMulSource` to
`hComMulExecCutTarget`). -/
private example (C : Finset (Fin 2)) :
    let A := mulDoublingAdv
    let S := compSim (hComMulSimWord linCap) A
    (hComMulExecCutSource msgPort).Eligible msgPort A ∧
      (hComMulSource msgPort).Tests hcomMulPartyPort msgPort A C (feedbackEnv 2) ∧
      Computational.Witness hcomMulPartyPort msgPort (hComMulSource msgPort)
        (hComMulTarget (List Bool) (List Bool)) (hComMulWordProtocol linCap)
        (fHComMulWord linCap).toProtocol A S ∧
      (hComMulTarget (List Bool) (List Bool)).Tests hcomMulPartyPort msgPort S C (feedbackEnv 2) ∧
      ¬ Computational.AdversaryCap hcomMulPartyPort hcomMulRealNetPort msgPort A C
        (feedbackEnv 2) ∧
      ¬ Computational.AdversaryCap hcomMulPartyPort hcomMulIdealNetPort msgPort S C
        (feedbackEnv 2) ∧
      ¬ Computational.ExecCap hcomMulPartyPort hcomMulBackPort msgPort
        (fHComMulWord linCap).toProtocol S C (feedbackEnv 2) ∧
      ¬ (hComMulExecCutTarget linCap msgPort).Tests hcomMulPartyPort msgPort S C (feedbackEnv 2) ∧
      ¬ (hComMulExecCutCallTarget linCap msgPort).tester 0 0 S C (feedbackEnv 2) unarySampler ∧
      ¬ (hComMulExecCutSource msgPort).Tests hcomMulPartyPort msgPort A C (feedbackEnv 2) ∧
      ¬ Nonempty (Computational.Witness hcomMulPartyPort msgPort (hComMulSource msgPort)
        (hComMulExecCutTarget linCap msgPort) (hComMulWordProtocol linCap)
        (fHComMulWord linCap).toProtocol A S) := by
  intro A S
  have hA : (hComMulExecCutSource msgPort).Eligible msgPort A :=
    bitsDoubleAdv_isPPT_steady 2 hcomMulRealNetPort
  have hNoRealCap : ¬ Computational.AdversaryCap hcomMulPartyPort hcomMulRealNetPort msgPort
      A C (feedbackEnv 2) := not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
  have hNoIdealCap : ¬ Computational.AdversaryCap hcomMulPartyPort hcomMulIdealNetPort msgPort
      S C (feedbackEnv 2) :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, A, mulDoublingAdv, bitsMapAdv, StateT.run,
        Machine.runFrom_pure, map_pure]
      rfl⟩
  have hNoTarget : ¬ (hComMulExecCutTarget linCap msgPort).Tests hcomMulPartyPort msgPort
      S C (feedbackEnv 2) := fun h => hNoIdealCap h.2.1
  have haw := hComMulWord_execCut_admissible_witness computable_linCap polyBounded_linCap
    msgPort hA
  exact ⟨hA, ⟨feedbackEnv_isPPT 2, trivial⟩,
    hComMulWordWitness computable_linCap polyBounded_linCap msgPort hA,
    ⟨feedbackEnv_isPPT 2, trivial⟩, hNoRealCap, hNoIdealCap, fun h => hNoIdealCap h.1, hNoTarget,
    hNoTarget, fun h => hNoTarget (haw.carry C (feedbackEnv 2) h),
    fun ⟨w⟩ => hNoTarget (w.carry C (feedbackEnv 2) ⟨feedbackEnv_isPPT 2, trivial⟩)⟩

/-- `#10521` separation on the `RuntimeBudget` concrete target (`hComMulExecCutRuntimeTarget` at
`cap = 0`) together with positive poly-cost pairing of `mulDoublingAdv` with `mulScaleEnv [true]`:
`feedbackEnv 2` is rejected by `hComMulExecCutRuntimeTarget` for every budget, whereas
`mulScaleEnv [true]` yields target admission, `Close`, and both closed `IsPPT encBool` output laws.
-/
private example (C : Finset (Fin 2)) (κ : ℕ) (b : Computational.RuntimeBudget) :
    let cap0 : ℕ → ℕ := fun _ => 0
    let A := mulDoublingAdv
    let S0 := compSim (hComMulSimWord cap0) A
    let S := compSim (hComMulSimWord linCap) A
    let Z := mulScaleEnv (R := List Bool) [true]
    ¬ (hComMulExecCutRuntimeTarget cap0 msgPort).tester κ b S0 C (feedbackEnv 2) unarySampler ∧
      (hComMulExecCutTarget linCap msgPort).Tests hcomMulPartyPort msgPort S C Z ∧
      Computational.Close (exec (hComMulWordProtocol linCap) A C Z)
        (exec (fHComMulWord linCap).toProtocol S C Z) ∧
      IsPPT encBool (fun κ z => exec (fHComMulWord linCap).toProtocol S C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (hComMulWordProtocol linCap) A C Z κ z) := by
  intro cap0 A S0 S Z
  have hA : (hComMulExecCutSource msgPort).Eligible msgPort A :=
    bitsDoubleAdv_isPPT_steady 2 hcomMulRealNetPort
  have hNoCap0 : ¬ Computational.AdversaryCap hcomMulPartyPort hcomMulIdealNetPort msgPort
      S0 C (feedbackEnv 2) :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S0, compSim, Machine.comp, A, mulDoublingAdv, bitsMapAdv, StateT.run,
        Machine.runFrom_pure, map_pure]
      rfl⟩
  have hZ : (hComMulExecCutSource msgPort).Tests hcomMulPartyPort msgPort A C Z :=
    ⟨mulScaleEnv_isPPT msgPort [true], mulScaleEnv_cost msgPort [true]⟩
  have haw := hComMulWord_execCut_admissible_witness computable_linCap polyBounded_linCap
    msgPort hA
  exact ⟨fun h => hNoCap0 h.1.1, haw.carry C Z hZ, haw.close C Z hZ,
    isPPT_ideal_exec_hComMulWord_execCut computable_linCap hA.1 hA.2.requestCostBounded C hZ.1 hZ.2,
    isPPT_real_exec_hComMulWord_execCut computable_linCap hA.1 hA.2.requestCostBounded C hZ.1 hZ.2⟩

end CslibFrontierTests.Crypto.HComMulWordExecCutTests
