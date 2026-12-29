/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFEMultiParty
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordExecCut
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# External Tests for `stringOTSimWord`, `DynWordRealize`, and `DynExecCut`

Exercises the computable word-state straight-line simulator `stringOTSimWord`, its total binary
decoder `stringOTSimWordStateDecoder`, its `𝔽₂` row-reduction helpers, its call-budget bound
`stringOTSimWord_polyBounded`, the public interface and wire-port decoders of `DynWordRealize`, and
the execution-capped `Profile.execCut` witnesses, closed strict-PPT execution laws,
premise-minimality boundaries, echo-doubling separation, and super-exponential length sharpness of
`StringOT.DynExecCut` from an external `module`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCStringOTSimWord

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal
open Turing.MultiTapeTM

-- Codec framing pins matching the pre-consolidation field encodings for `OTState Bool`,
-- `StringOTCipher`, and `StringOTSimWordState` (`policy/statements.md#encodings-in-statements`),
-- plus a concrete `by decide` bit-list check on a non-empty simulator state.
example (ot : OTState Bool) (c : StringOTCipher) (s : StringOTSimWordState) :
    let oldEncOT :=
      encProd (encSilentOption encOTBoolMsgs)
        (encProd (encSilentOption encBool) (encProd encBool encBool))
    let oldEncCipher := encProd encBits (encProd encBits (encProd encBits encBits))
    let oldEncSim :=
      encProd (encList (encProd encNat oldEncOT))
        (encProd (encSilentOption oldEncCipher) (encProd (encSilentOption oldEncCipher)
          (encProd encBool (encProd encBool (encProd encBool (encProd encBool
            (encProd (encList (encProd encNat encBool))
              (encProd (encList (encProd encNat encBool))
                (encSilentOption (encProd encBool encBits))))))))))
    let compactOT : OTState Bool :=
      { senderMsgs := some ⟨true, false⟩, receiverChoice := none,
        delivered := true, aborted := false }
    let compactCipher : StringOTCipher :=
      { seed0 := [true], seed1 := [], ct0 := [false], ct1 := [] }
    let compactSim : StringOTSimWordState :=
      { sub := [(0, compactOT)],
        sentCipher := some compactCipher,
        recvFromSent := true,
        idealDelivered := true,
        rev0 := [(0, true)],
        extracted := some (false, [true]) }
    let compactSub : List (ℕ × (Option (OTMessages Bool) × Option Bool × Bool × Bool)) :=
      [(0, (some ⟨true, false⟩, none, true, false))]
    let compactCipherTuple : List Bool × List Bool × List Bool × List Bool :=
      ([true], [], [false], [])
    encOTBoolState ot = oldEncOT (ot.senderMsgs, ot.receiverChoice, ot.delivered, ot.aborted) ∧
      encStringOTCipher c = oldEncCipher (c.seed0, c.seed1, c.ct0, c.ct1) ∧
      encStringOTSimWordState s =
        encProd (encList (encProd encNat encOTBoolState))
          (encProd (encSilentOption encStringOTCipher)
            (encProd (encSilentOption encStringOTCipher)
              (encProd encBool (encProd encBool (encProd encBool (encProd encBool
                (encProd (encList (encProd encNat encBool))
                  (encProd (encList (encProd encNat encBool))
                    (encSilentOption (encProd encBool encBits))))))))))
          (s.sub, s.sentCipher, s.recvCipher, s.recvFromSent, s.outerAborted,
            s.idealDelivered, s.idealAborted, s.rev0, s.rev1, s.extracted) ∧
      encStringOTSimWordState compactSim =
        oldEncSim
          (compactSub, some compactCipherTuple, none, true, false, true, false,
            [(0, true)], [], some (false, [true])) ∧
      encStringOTSimWordState compactSim =
        [true, true, true, false, true, true, true, true, true, true, true, true, true, true,
          true, true, true, true, true, true, true, true, true, true, true, true, true, true,
          true, true, true, true, true, true, true, false, true, true, true, true, true, true,
          true, false, true, true, true, false, true, true, true, false, true, true, true, true,
          true, true, true, true, true, true, true, false, true, true, true, false, true, false,
          false, true, true, true, true, true, true, true, false, true, false, true, true, true,
          false, true, false, false, false, true, true, false, true, false, false, true, true,
          false, true, false, false, true, true, true, false, true, true, true, true, true, false,
          false, false, true, true, false, false, true] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide

-- Codec round-trip and executability on representative word states.
example :
    let ot : OTState Bool :=
      { senderMsgs := some ⟨true, false⟩, receiverChoice := some true,
        delivered := true, aborted := false }
    let c : StringOTCipher :=
      { seed0 := [true, false], seed1 := [false, true], ct0 := [true], ct1 := [false] }
    let s : StringOTSimWordState :=
      { sub := [(2, ot)], sentCipher := some c, recvFromSent := true,
        outerAborted := false, idealDelivered := true, idealAborted := false,
        rev0 := [(0, true), (3, false)], rev1 := [(1, true)],
        extracted := some (true, [false, true, true, false]) }
    stringOTSimWordStateDecoder.decode (encStringOTSimWordState s) = s := by
  intro ot c s
  set d := stringOTSimWordStateDecoder.decode (encStringOTSimWordState s)
  have hcheck :
      (d.sub.map (fun p => (p.1, p.2.senderMsgs.map (fun m => (m.m₀, m.m₁)),
          p.2.receiverChoice, p.2.delivered, p.2.aborted)) ==
        [(2, some (true, false), some true, true, false)]) &&
      (d.sentCipher.map (fun x => (x.seed0, x.seed1, x.ct0, x.ct1)) ==
        some ([true, false], [false, true], [true], [false])) &&
      d.recvCipher.isNone && d.recvFromSent && !d.outerAborted &&
      d.idealDelivered && !d.idealAborted &&
      (d.rev0 == [(0, true), (3, false)]) && (d.rev1 == [(1, true)]) &&
      (d.extracted == some (true, [false, true, true, false])) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, hsc⟩, hrc⟩, hrfs⟩, hoa⟩, hid⟩, hia⟩, hr0⟩, hr1⟩, hext⟩
  rcases d with ⟨sub, sc, rc, rfs, oa, id, ia, r0, r1, ext⟩
  dsimp only at hsub hsc hrc hrfs hoa hid hia hr0 hr1 hext
  rcases sub with _ | ⟨⟨sid, ⟨sm, rc', del, ab⟩⟩, _ | _⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, and_false, reduceCtorEq] at hsub
  rcases sm with _ | ⟨m0, m1⟩ <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      and_false, false_and, reduceCtorEq] at hsub
  rcases sc with _ | ⟨s0, s1, c0, c1⟩ <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at hsc
  rcases hsub with ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, _⟩
  rcases hsc with ⟨rfl, rfl, rfl, rfl⟩
  subst hrc hrfs hoa hid hia hr0 hr1 hext
  rfl

-- Executable `isSurjWord` boundary checks (l = 0, full-rank on empty rev, rank-deficient when
-- branch-0 systematic and middle bits are all revealed).
example : isSurjWord false 0 3 [] [] = true := by decide
example : isSurjWord false 1 2 [true, false] [] = true := by decide
example : isSurjWord true 1 2 [true, false] [] = true := by decide
example : isSurjWord false 1 2 [true, false] [(0, false), (1, true), (2, false)] = false := by
  decide
example : isSurjWord false 1 2 [true, false] [(1, true), (2, false)] = true := by decide

-- Executable RREF consistency and fiber completion checks for `l = 1, M = 2, N = 4`.
example :
    (rref (branchEqs false 1 2 [true, false] [true] [false] [(0, true), (1, false)])).consistent =
      true := by decide

example :
    (rref (branchEqs false 1 2 [true, false] [true] [false] [(0, false), (1, false)])).consistent =
      false := by decide

example :
    let rev := [(0, false), (2, true)]
    let st := rref (branchEqs false 1 2 [true, false] [true] [false] rev)
    let r := completeFib 4 rev st.pivots [false, false, false, false]
    st.consistent = true ∧ r.length = 4 ∧ r.getD 0 false = false ∧ r.getD 1 false = true := by
  decide

-- Computable `stringOTSimWord` handle produces deterministic output on `readCipher` when `0 ∈ C`.
example (len : ℕ → ℕ) (κ : ℕ) :
    (stringOTSimWord len).PolyBounded 8 ∧
      (∀ s, ((stringOTSimWord len κ {0}).handle (.inr (.outer .readCipher)) s) =
        pure (.inr (.inl (.cipher none)), s)) :=
  ⟨stringOTSimWord_polyBounded len, fun _ => rfl⟩

-- Executable `setSentCipher` preserves `effectiveRecvCipher = none` on off-trace aliased states,
-- and `completeAff` preserves revealed coordinates while extending to width `N`.
example :
    let c : StringOTCipher := { seed0 := [true], seed1 := [false], ct0 := [true], ct1 := [false] }
    let s : StringOTSimWordState := { recvCipher := some c, recvFromSent := true }
    s.effectiveRecvCipher = none ∧ (s.setSentCipher c).effectiveRecvCipher = none ∧
      completeAff 3 [(1, true)] [false, false, true] = [false, true, true] := by
  decide

-- Executable round-trip check for `stringOTRoutedNetPort` query decoder on outer and sub-session
-- queries.
example :
    (match stringOTRoutedNetPort.queryDecoder.decode
        (stringOTRoutedNetPort.query (.inr (.outer .readCipher))) with
      | .inr (.outer .readCipher) => true
      | _ => false) = true ∧
    (match stringOTRoutedNetPort.queryDecoder.decode
        (stringOTRoutedNetPort.query (.inr (.sub 3 (.inr .deliver)))) with
      | .inr (.sub 3 (.inr .deliver)) => true
      | _ => false) = true := by
  decide +kernel

-- Kernel-reduced round-trip checks for `dynStringOTPartyPort`, `dynStringOTMultiIdealNetPort`, and
-- `dynStringOTRoutedNetPort` at `SID = ℕ`, plus the concrete `dynStringOTReplyCap` value at
-- `len = 4, κ = 0`.
example :
    let dP := dynStringOTPartyPort Decoder.nat
    let dM := dynStringOTMultiIdealNetPort Decoder.nat
    let dR := dynStringOTRoutedNetPort Decoder.nat
    (match dP.queryDecoder.decode (dP.query (0, ⟨7, .send ⟨[true, false], [false]⟩⟩)) with
      | (0, ⟨7, .send ⟨[true, false], [false]⟩⟩) => true
      | _ => false) = true ∧
    (match dM.queryDecoder.decode (dM.query (.inr ⟨5, .deliver⟩)) with
      | .inr ⟨5, .deliver⟩ => true
      | _ => false) = true ∧
    (match dR.queryDecoder.decode (dR.query (.inr (.outer ()))) with
      | .inr (.outer ()) => true
      | _ => false) = true ∧
    (match dR.queryDecoder.decode (dR.query (.inr (.sub 2 (.inr (.outer .readCipher))))) with
      | .inr (.sub 2 (.inr (.outer .readCipher))) => true
      | _ => false) = true ∧
    dynStringOTReplyCap (fun _ => 4) 0 = 918 := by
  decide +kernel

-- External-module instantiation of `DynWordRealize` at `SID = ℕ`, nonzero constant `len = 4`,
-- verifying `public import` and `module` visibility using only the public module interface.
example :
    let len : ℕ → ℕ := fun _ => 4
    let outer := dynStringOTRoutedNetPort Decoder.nat
    let cap := dynStringOTReplyCap len
    let qA : ℕ → ℕ := fun κ => κ + 1
    (stringOTWordProtocol len).IsPPT fotFixedLenPartyPort stringOTRealNetPort ∧
      (dynStringOTWordProtocol ℕ len).IsPPT
        (dynStringOTPartyPort Decoder.nat) (dynStringOTRealNetPort Decoder.nat) ∧
      (dynStringOTWordSim ℕ len).PolyBounded 35 ∧
      Computational.ConcreteEmulates
        (dynStringOTRuntimeSource Decoder.nat outer qA cap cap)
        (dynStringOTMultiRuntimeTarget Decoder.nat outer cap)
        (dynStringOTWordProtocol ℕ len)
        ((fotFixedLen len).multiSession ℕ).toProtocol
        (fun _ b => b)
        (fun κ b =>
          ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) 1 + 1 : ℕ) : NNReal) *
            (2 : NNReal)⁻¹ ^ (κ + 1)) ∧
      Computational.EmulatesOn (dynStringOTPartyPort Decoder.nat) outer
        (dynStringOTSource Decoder.nat outer)
        (Computational.Profile.execCut (dynStringOTPartyPort Decoder.nat)
          (dynStringOTBackPort Decoder.nat) outer ((fotFixedLen len).multiSession ℕ).toProtocol)
        (dynStringOTWordProtocol ℕ len)
        ((fotFixedLen len).multiSession ℕ).toProtocol := by
  have hlen : ComputableInPolyTime (fun _ : ℕ => 4) encUnary encUnary := .const 4
  exact ⟨stringOTWordProtocol_isPPT hlen,
    dynStringOTWordProtocol_isPPT Decoder.nat hlen,
    dynStringOTWordSim_polyBounded ℕ (fun _ => 4),
    dynStringOTWord_multiSession_concreteEmulates_runtime Decoder.nat hlen _
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl),
    dynStringOTWord_multiSession_emulatesOn_execCut Decoder.nat hlen _⟩

end CslibFrontierTests.Crypto.UCStringOTSimWord

namespace CslibFrontierTests.Crypto.UCDynStringOTExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Positive interactive multi-session tests and premise-minimality checks -/

/-- Interactive multi-session environment querying sender `0`, receiver `1`, and the outer control
port on dynamic session `κ` before returning the leading auxiliary bit. -/
def dynOTInteractiveEnv :
    Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR) := fun κ z => do
  let _ ← ProbOracleComp.query (.inl (0, ⟨κ, .send ⟨[true], [false]⟩⟩))
  let _ ← ProbOracleComp.query (.inl (1, ⟨κ, .choose false⟩))
  let _ ← ProbOracleComp.query (.inl (1, ⟨κ, .query⟩))
  let _ ← ProbOracleComp.query (.inr (.inr (.outer ())))
  pure (z.headD false)

theorem dynOTInteractiveEnv_isPPT :
    dynOTInteractiveEnv.IsPPT (dynStringOTPartyPort Decoder.nat)
      (dynStringOTRoutedNetPort Decoder.nat) := by
  let p := dynStringOTPartyPort Decoder.nat
  let o := dynStringOTRoutedNetPort Decoder.nat
  let iE := WordInterface.exec p o
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hnat : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hparty : ∀ (i : Fin 2) (x : OTInput (List Bool)),
      ComputableInPolyTime (fun e : EnvParam => p.query (i, ⟨e.secParam, x⟩))
        encEnvParam encBits := fun i x =>
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i |>.prod
      (hnat.prod (ComputableInPolyTime.const (encOut := fotBitsIn.query) x))).encoding_comp
    |>.of_enc_eq fun _ => rfl)
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (hparty 0 (.send ⟨[true], [false]⟩)) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (hparty 1 (.choose false)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (hparty 1 .query) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.const (o.query (.inr (.outer ()))) (encOut := encBits)) hlim
  have hhead : ComputableInPolyTime (fun p' : EnvParam × List Bool => p'.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq
      (hq₄.bind_with (second := fun e _ => pure (e.aux.headD false))
        hhead.isOraclePPTOn)))).congr fun e _ o' t =>
    congrArg (fun prog => ProbOracleComp.runWith o' prog t) (by
      simp only [dynOTInteractiveEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, p, o, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

theorem dynOTInteractiveEnv_hasCost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort Decoder.nat)
          (dynStringOTRoutedNetPort Decoder.nat)).requestCost
        (dynOTInteractiveEnv κ z) (B (κ, z)) := by
  let p := dynStringOTPartyPort Decoder.nat
  let o := dynStringOTRoutedNetPort Decoder.nat
  have hnat : ComputableInPolyTime (fun y : ℕ × List Bool => y.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hparty : ∀ (i : Fin 2) (x : OTInput (List Bool)),
      ComputableInPolyTime (fun y : ℕ × List Bool => p.query (i, ⟨y.1, x⟩))
        (encProd encUnary encBits) encBits := fun i x =>
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i |>.prod
      (hnat.prod (ComputableInPolyTime.const (encOut := fotBitsIn.query) x))).encoding_comp
    |>.of_enc_eq fun _ => rfl)
  have _ := hparty 0 (.send ⟨[true], [false]⟩)
  have _ := hparty 1 (.choose false)
  have _ := hparty 1 .query
  have _ := ComputableInPolyTime.const (encIn := encProd encUnary encBits) (encOut := encBits)
    (o.query (.inr (.outer ())))
  exact ⟨fun y =>
      ((p.query (0, ⟨y.1, .send ⟨[true], [false]⟩⟩)).length + 1) +
      (((p.query (1, ⟨y.1, .choose false⟩)).length + 1) +
      (((p.query (1, ⟨y.1, .query⟩)).length + 1) +
      ((o.query (.inr (.outer ()))).length + 1 + 0))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0⟩

-- Positive non-vacuous interactive tests across ALL four static corruption sets
-- `C ∈ {∅, {0}, {1}, {0, 1}}` at growing `len κ = κ + 2` and scaling sampler
-- `fun κ => pure (encUnary κ)`: exercises both dummy and admissible `Profile.execCut` witnesses,
-- `Computational.Close`, `isPPT_ideal_exec_dynStringOTWord_execCut`,
-- `isPPT_real_exec_dynStringOTWord_execCut` (without `AdversaryRequestCostBounded`), and
-- `isPPT_multiIdeal_exec_dynStringOTWord_execCut`.
example (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun κ => κ + 2
    let dP := dynStringOTPartyPort Decoder.nat
    let outer := dynStringOTRoutedNetPort Decoder.nat
    let D := dummyAdversary 2
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)
    let S₁ := dynHybridSimWord (SID := ℕ) (In := SubSessionInput ℕ (OTInput (List Bool)))
      (Out := OTOutput (List Bool)) (NetQ := Unit) (NetR := Unit) (stringOTSimWord len)
    let S₂ := dynStringOTWordSim ℕ len
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (dynStringOTExecCutSource Decoder.nat outer).Eligible outer D ∧
    (dynStringOTExecCutSource Decoder.nat outer).Tests dP outer D C dynOTInteractiveEnv ∧
    (dynStringOTExecCutTarget Decoder.nat len outer).Tests dP outer S₁ C dynOTInteractiveEnv ∧
    (dynStringOTExecCutTarget Decoder.nat len outer).Tests dP outer (compSim S₁ D) C
      dynOTInteractiveEnv ∧
    (dynStringOTMultiExecCutTarget Decoder.nat len outer).Tests dP outer S₂ C dynOTInteractiveEnv ∧
    (dynStringOTMultiExecCutTarget Decoder.nat len outer).Tests dP outer (compSim S₂ D) C
      dynOTInteractiveEnv ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (dynStringOTWordProtocol ℕ len) D C dynOTInteractiveEnv) draw κ)
      (Computational.sampled
        (exec (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol)
          S₁ C dynOTInteractiveEnv) draw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (dynStringOTWordProtocol ℕ len) D C dynOTInteractiveEnv) draw κ)
      (Computational.sampled (exec ((fotFixedLen len).multiSession ℕ).toProtocol
        S₂ C dynOTInteractiveEnv) draw κ)) ∧
    IsPPT encBool (fun κ z =>
      exec (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol)
        (compSim S₁ D) C dynOTInteractiveEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (dynStringOTWordProtocol ℕ len) D C dynOTInteractiveEnv κ z) ∧
    IsPPT encBool (fun κ z => exec ((fotFixedLen len).multiSession ℕ).toProtocol
      (compSim S₂ D) C dynOTInteractiveEnv κ z) := by
  intro len dP outer D S₁ S₂ draw
  have hlen : ComputableInPolyTime len encUnary encUnary := by realize_ppt
  have hD := dynStringOTExecCutSource_eligible_dummy Decoder.nat
  have hZ : (dynStringOTExecCutSource Decoder.nat outer).Tests dP outer D C dynOTInteractiveEnv :=
    ⟨dynOTInteractiveEnv_isPPT, dynOTInteractiveEnv_hasCost⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have wD₁ := dynStringOTWord_execCut_dummy_witness Decoder.nat hlen
  have wA₁ := dynStringOTWord_execCut_admissible_witness Decoder.nat hlen outer hD
  have wD₂ := dynStringOTWord_multiSession_execCut_dummy_witness Decoder.nat hlen
  have wA₂ := dynStringOTWord_multiSession_execCut_admissible_witness Decoder.nat hlen outer hD
  exact ⟨hD, hZ, wD₁.carry C dynOTInteractiveEnv hZ, wA₁.carry C dynOTInteractiveEnv hZ,
    wD₂.carry C dynOTInteractiveEnv hZ, wA₂.carry C dynOTInteractiveEnv hZ,
    wD₁.close C dynOTInteractiveEnv hZ draw hdraw, wD₂.close C dynOTInteractiveEnv hZ draw hdraw,
    isPPT_ideal_exec_dynStringOTWord_execCut Decoder.nat hlen outer hD C hZ,
    isPPT_real_exec_dynStringOTWord_execCut Decoder.nat hlen outer
      (Adversary.isPPT_dummyAdversary 2 _) C hZ,
    isPPT_multiIdeal_exec_dynStringOTWord_execCut Decoder.nat hlen outer hD C hZ⟩

-- Explicit `C = {1}` (corrupt receiver) instantiation of
-- `isPPT_multiIdeal_exec_dynStringOTWord_execCut`.
example :
    let len : ℕ → ℕ := fun κ => κ + 2
    let S₂ := dynStringOTWordSim ℕ len
    let D := dummyAdversary 2
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)
    IsPPT encBool (fun κ z => exec ((fotFixedLen len).multiSession ℕ).toProtocol
      (compSim S₂ D) {1} dynOTInteractiveEnv κ z) := by
  have hlen : ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary := by realize_ppt
  exact isPPT_multiIdeal_exec_dynStringOTWord_execCut Decoder.nat hlen
    (dynStringOTRoutedNetPort Decoder.nat)
    (dynStringOTExecCutSource_eligible_dummy Decoder.nat) {1}
    ⟨dynOTInteractiveEnv_isPPT, dynOTInteractiveEnv_hasCost⟩

-- Explicit instantiation of all four static corruption sets `{∅, {0}, {1}, {0, 1}}`, arbitrary
-- control ports, `Computational.Profile.tests_execCut_iff`, and premise-minimal
-- `Cslib.PolynomiallyBounded` theorems on a non-computable predicate-dependent `len`.
example {Q R : Type} (control : WordPort Q R) (P : ℕ → Prop) [DecidablePred P]
    {S₁ : ExecAdversary 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ ℕ Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)}
    (hS₁ : S₁.IsPPT (WordPort.sum (dynStringOTPartyPort Decoder.nat)
      (dynStringOTIdealNetPort Decoder.nat)) (dynStringOTRoutedNetPort Decoder.nat))
    {S₂ : ExecAdversary 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor ℕ OTBackdoor) OTBackdoorReply
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)}
    (hS₂ : S₂.IsPPT (dynStringOTMultiIdealNetPort Decoder.nat)
      (dynStringOTRoutedNetPort Decoder.nat)) :
    let lenC : ℕ → ℕ := fun κ => κ + 2
    let lenP : ℕ → ℕ := fun κ => if P κ then κ + 2 else 0
    let dP := dynStringOTPartyPort Decoder.nat
    let outer := dynStringOTRoutedNetPort Decoder.nat
    Computational.EmulatesOn dP control (dynStringOTExecCutSource Decoder.nat control)
      (dynStringOTExecCutTarget Decoder.nat lenC control) (dynStringOTWordProtocol ℕ lenC)
      (composeDynWord (dynStringOTForward ℕ) (fotFixedLen lenC).toProtocol) ∧
    Computational.EmulatesOn dP control (dynStringOTExecCutSource Decoder.nat control)
      (dynStringOTMultiExecCutTarget Decoder.nat lenC control) (dynStringOTWordProtocol ℕ lenC)
      ((fotFixedLen lenC).multiSession ℕ).toProtocol ∧
    (∀ C ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))),
      Computational.ExecCap dP (dynStringOTIdealNetPort Decoder.nat) outer
        (composeDynWord (dynStringOTForward ℕ) (fotFixedLen lenP).toProtocol) S₁ C
        dynOTInteractiveEnv ∧
      Computational.ExecCap dP (dynStringOTBackPort Decoder.nat) outer
        ((fotFixedLen lenP).multiSession ℕ).toProtocol S₂ C dynOTInteractiveEnv ∧
      Computational.ExecCap dP (dynStringOTRealNetPort Decoder.nat) outer
        (dynStringOTWordProtocol ℕ lenP) (dummyAdversary 2 _ _) C dynOTInteractiveEnv) ∧
    (∀ C S Z, (dynStringOTExecCutTarget Decoder.nat lenC control).Tests dP control S C Z ↔
      Z.IsPPT dP control ∧ Computational.ExecCap dP (dynStringOTIdealNetPort Decoder.nat) control
        (composeDynWord (dynStringOTForward ℕ) (fotFixedLen lenC).toProtocol) S C Z) := by
  intro lenC lenP dP outer
  have hlenC : ComputableInPolyTime lenC encUnary encUnary := by realize_ppt
  have hlenP : Cslib.PolynomiallyBounded lenP :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨3, 1, fun κ => by
      dsimp only [lenP]
      rw [pow_one]
      split_ifs <;> omega⟩
  exact ⟨dynStringOTWord_emulatesOn_execCut_admissible Decoder.nat hlenC control,
    dynStringOTWord_multiSession_emulatesOn_execCut_admissible Decoder.nat hlenC control,
    fun C _ => ⟨execCap_dynStringOTIdeal_of_cost Decoder.nat hlenP hS₁ C dynOTInteractiveEnv
        dynOTInteractiveEnv_hasCost,
      execCap_dynStringOTMultiIdeal_of_cost Decoder.nat hlenP hS₂ C dynOTInteractiveEnv
        dynOTInteractiveEnv_hasCost,
      execCap_dynStringOTWordProtocol_of_cost Decoder.nat hlenP (Adversary.isPPT_dummyAdversary 2 _)
        C dynOTInteractiveEnv dynOTInteractiveEnv_hasCost⟩,
    fun C S Z => Computational.Profile.tests_execCut_iff dP (dynStringOTIdealNetPort Decoder.nat)
      control _ S C Z⟩

/-! ### 2. Negative separation: echo-doubling adversary vs `Profile.execCut` (`#10521`) -/

def otBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Stateless echo-doubling adversary making zero network queries and returning `w ++ w`, over any
party input type and network query/reply types. -/
def otEchoDoubleAdv {In NQ NR : Type} :
    ExecAdversary 2 In (OTOutput (List Bool)) NQ NR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

/-- Zero-growth strict-PPT certificate for `otEchoDoubleAdv` over any network port. -/
noncomputable def otEchoDoubleAdvCert {In NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 In NQ) (RoutedNetR (OTOutput (List Bool)) NR)) :
    PPTCertificate (otEchoDoubleAdv (In := In)) (WordInterface.net net)
      (WordInterface.net otBitsPort) := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact {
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
      exact le_rfl }

theorem otEchoDoubleAdv_steady {In NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 In NQ) (RoutedNetR (OTOutput (List Bool)) NR)) :
    SteadyAdversaryAdmissible net otBitsPort (otEchoDoubleAdv (In := In)) :=
  ⟨⟨otEchoDoubleAdvCert net, fun _ _ _ => le_rfl⟩,
    ⟨fun _ _ => 0, by realize_ppt, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

theorem otEchoDoubleAdv_eligible :
    (dynStringOTExecCutSource Decoder.nat otBitsPort).Eligible otBitsPort otEchoDoubleAdv :=
  ⟨⟨otEchoDoubleAdvCert _⟩, (otEchoDoubleAdv_steady _).requestCostBounded⟩

/-- `(κ + 1)`-round reply-feedback environment starting from `[true]`. -/
def otFeedbackEnv {In : Type} :
    Environment 2 In (OTOutput (List Bool)) (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

theorem otFeedbackEnv_isPPT {In : Type}
    (party : WordPort (Fin 2 × In) (Option (OTOutput (List Bool)))) :
    otFeedbackEnv.IsPPT party otBitsPort := by
  let iE := WordInterface.exec party otBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [otFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

theorem otFeedbackEnv_polyBounded :
    (otFeedbackEnv (In := SubSessionInput ℕ (OTInput (List Bool)))).PolyBounded
      (Polynomial.X + 1) := fun κ _ => by
  have hiter : ∀ k w, OracleComp.IsQueryBounded
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
          (List Bool) (List Bool)) (.inr u)) w) k := by
    intro k
    induction k with
    | zero =>
      intro w
      rw [OracleComp.iterate_zero]
      exact OracleComp.IsCostBounded.pure _ 0
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ_bind]
      have hq : OracleComp.IsQueryBounded (ProbOracleComp.query
          (spec := execSpec 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
            (List Bool) (List Bool)) (.inr w)) 1 := OracleComp.IsCostBounded.query _
      exact (hq.bind fun u => ih u).mono (by omega)
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact ((hiter (κ + 1) [true]).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

theorem repliesFitOn_query_bind_pure {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {M : Machine I E} {b L : ℕ} {q : ιE} {r : E q}
    {s s' : M.State} {cont : E q → ProbOracleComp E Bool}
    (hstep : (M.handle q).run s = pure (r, s'))
    (hfit : RepliesFitOn M iI iE b L (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (ProbOracleComp.query q >>= cont) s PUnit.unit) :
    (iE.reply q r).length ≤ L ∧
      RepliesFitOn M iI iE b L (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (cont r) s' PUnit.unit := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at hfit
  cases hfit with
  | pure _ _ _ | coin _ => cases hp
  | query fits next =>
    cases hp
    have hmem : ((r, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
        (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) PUnit.unit).support := by
      rw [hstep]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact ⟨fits _ hmem, next _ hmem⟩

theorem not_adversaryCap_otFeedbackEnv {In NQ NR : Type}
    {party : WordPort (Fin 2 × In) (Option (OTOutput (List Bool)))} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net otBitsPort S C otFeedbackEnv := by
  have hpow : ∀ (κ L k : ℕ), 0 < k → ∀ w s,
      RepliesFitOn (liftAdversary (S κ C)) (WordInterface.exec party net)
        (WordInterface.exec party otBitsPort) 0 L
        (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (OracleComp.iterate k (fun u => ProbOracleComp.query
          (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr u)) w >>= fun _ => pure true)
        s PUnit.unit →
      2 ^ k * w.length ≤ L := by
    intro κ L k
    induction k with
    | zero =>
      intro hk
      omega
    | succ k ih =>
      intro _ w s hfit
      rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
      obtain ⟨s', hs'⟩ := hS κ w s
      have hlift : ((liftAdversary (S κ C)).handle (.inr w)).run s = pure (w ++ w, s') := by
        simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
        rw [hs', Machine.liftRightProgram_pure]
      obtain ⟨hlen, hnext⟩ := repliesFitOn_query_bind_pure hlift hfit
      change (w ++ w).length ≤ L at hlen
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' hnext
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h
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
  have h := hpow κ (cap ⟨κ, 0, []⟩) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

theorem absorbAdversary_otEchoDouble_otFeedback {In NQ NR : Type} (C : Finset (Fin 2)) (κ : ℕ)
    (z : List Bool) :
    absorbAdversary C (otEchoDoubleAdv (In := In) (NQ := NQ) (NR := NR))
      (otFeedbackEnv (In := In)) κ z = pure true := by
  let L := liftAdversary (n := 2) (In := In) (Out := OTOutput (List Bool))
    (otEchoDoubleAdv (In := In) (NQ := NQ) (NR := NR) κ C)
  have hiter : ∀ k w (s : L.State), L.runFrom
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 In (OTOutput (List Bool)) (List Bool) (List Bool)) (.inr u)) w >>=
          fun _ => pure true) s =
      pure (true, s) := by
    intro k
    induction k with
    | zero =>
      intro w s
      rw [OracleComp.iterate_zero, pure_bind, Machine.runFrom_pure]
    | succ k ih =>
      intro w s
      rw [OracleComp.iterate_succ_bind, bind_assoc, Machine.runFrom_bind, Machine.runFrom_query]
      have hstep : (L.handle (.inr w)).run s = pure (w ++ w, s) := rfl
      rw [hstep, pure_bind]
      exact ih (w ++ w) s
  change (ProbOracleComp.sample (pure PUnit.unit) >>= fun s =>
    Prod.fst <$> L.runFrom (otFeedbackEnv κ z) s) = pure true
  rw [ProbOracleComp.sample_pure, pure_bind, otFeedbackEnv]
  exact (congrArg (Prod.fst <$> ·) (hiter (κ + 1) [true] PUnit.unit)).trans (map_pure _ _)

-- Full `#10521` negative separation for all static `C : Finset (Fin 2)` and `len κ = κ + 2`:
-- `otEchoDoubleAdv` is eligible in `dynStringOTExecCutSource`, `otFeedbackEnv` is strict-PPT and
-- `(X + 1)`-query-bounded, yet `Profile.execCut` rejects `otEchoDoubleAdv` and BOTH `compSim`-
-- composed simulators (`¬ AdversaryCap`, `¬ Tests`—ruling out any inline unary-encoded polynomial
-- `WordInterface.requestCost` bound on `otFeedbackEnv` in `dynStringOTExecCutSource`—and
-- `¬ Nonempty (Computational.Witness ...)`), while the uncapped target `Profile.all` DOES admit
-- `Computational.Witness` for the exact same concrete pairs `(otEchoDoubleAdv, S₁)` and `S₂`.
example (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun κ => κ + 2
    let dP := dynStringOTPartyPort Decoder.nat
    let S₁ := compSim (dynHybridSimWord (SID := ℕ)
      (In := SubSessionInput ℕ (OTInput (List Bool))) (Out := OTOutput (List Bool))
      (NetQ := Unit) (NetR := Unit) (stringOTSimWord len)) otEchoDoubleAdv
    let S₂ := compSim (dynStringOTWordSim ℕ len) otEchoDoubleAdv
    let pairSrc : Computational.Profile 2 (SubSessionInput ℕ (OTInput (List Bool)))
        (OTOutput (List Bool)) (DynStringOTCompNetQ ℕ) DynStringOTCompNetR
        (List Bool) (List Bool) :=
      { network := dynStringOTRoutedNetPort Decoder.nat
        adversary := fun A => AdversaryRequestCostBounded (dynStringOTRoutedNetPort Decoder.nat)
          otBitsPort A
        tester := fun _ _ Z => Z = otFeedbackEnv }
    (dynStringOTExecCutSource Decoder.nat otBitsPort).Eligible otBitsPort otEchoDoubleAdv ∧
    otFeedbackEnv.IsPPT dP otBitsPort ∧
    (otFeedbackEnv (In := SubSessionInput ℕ (OTInput (List Bool)))).PolyBounded
      (Polynomial.X + 1) ∧
    ¬ Computational.AdversaryCap dP (dynStringOTRoutedNetPort Decoder.nat) otBitsPort
      otEchoDoubleAdv C otFeedbackEnv ∧
    ¬ Computational.AdversaryCap dP (WordPort.sum dP (dynStringOTIdealNetPort Decoder.nat))
      otBitsPort S₁ C otFeedbackEnv ∧
    ¬ Computational.AdversaryCap dP (dynStringOTMultiIdealNetPort Decoder.nat) otBitsPort
      S₂ C otFeedbackEnv ∧
    ¬ (dynStringOTExecCutSource Decoder.nat otBitsPort).Tests dP otBitsPort
      otEchoDoubleAdv C otFeedbackEnv ∧
    ¬ (dynStringOTExecCutTarget Decoder.nat len otBitsPort).Tests dP otBitsPort
      S₁ C otFeedbackEnv ∧
    ¬ (dynStringOTMultiExecCutTarget Decoder.nat len otBitsPort).Tests dP otBitsPort
      S₂ C otFeedbackEnv ∧
    ¬ Nonempty (Computational.Witness dP otBitsPort pairSrc
      (dynStringOTExecCutTarget Decoder.nat len otBitsPort) (dynStringOTWordProtocol ℕ len)
      (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol) otEchoDoubleAdv S₁) ∧
    ¬ Nonempty (Computational.Witness dP otBitsPort pairSrc
      (dynStringOTMultiExecCutTarget Decoder.nat len otBitsPort) (dynStringOTWordProtocol ℕ len)
      ((fotFixedLen len).multiSession ℕ).toProtocol otEchoDoubleAdv S₂) ∧
    Nonempty (Computational.Witness dP otBitsPort pairSrc
      (Computational.Profile.all (WordPort.sum dP (dynStringOTIdealNetPort Decoder.nat)))
      (dynStringOTWordProtocol ℕ len)
      (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol) otEchoDoubleAdv S₁) ∧
    Nonempty (Computational.Witness dP otBitsPort pairSrc
      (Computational.Profile.all (dynStringOTMultiIdealNetPort Decoder.nat))
      (dynStringOTWordProtocol ℕ len)
      ((fotFixedLen len).multiSession ℕ).toProtocol otEchoDoubleAdv S₂) := by
  intro len dP S₁ S₂ pairSrc
  have hlen : ComputableInPolyTime len encUnary encUnary := by realize_ppt
  have hA := otEchoDoubleAdv_eligible
  have hncA : ¬ Computational.AdversaryCap dP (dynStringOTRoutedNetPort Decoder.nat) otBitsPort
      otEchoDoubleAdv C otFeedbackEnv :=
    not_adversaryCap_otFeedbackEnv C fun _ _ _ => ⟨PUnit.unit, rfl⟩
  have hnc₁ : ¬ Computational.AdversaryCap dP
      (WordPort.sum dP (dynStringOTIdealNetPort Decoder.nat)) otBitsPort S₁ C otFeedbackEnv :=
    not_adversaryCap_otFeedbackEnv C fun _ _ s => ⟨s, by
      simp only [S₁, compSim, Machine.comp, otEchoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hnc₂ : ¬ Computational.AdversaryCap dP (dynStringOTMultiIdealNetPort Decoder.nat) otBitsPort
      S₂ C otFeedbackEnv :=
    not_adversaryCap_otFeedbackEnv C fun _ _ s => ⟨s, by
      simp only [S₂, compSim, Machine.comp, otEchoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hrej₁ : ¬ (dynStringOTExecCutTarget Decoder.nat len otBitsPort).Tests dP otBitsPort
      S₁ C otFeedbackEnv := fun h =>
    hnc₁ ((Computational.Profile.tests_execCut_iff dP (dynStringOTIdealNetPort Decoder.nat)
      otBitsPort _ S₁ C otFeedbackEnv).mp h).2.1
  have hrej₂ : ¬ (dynStringOTMultiExecCutTarget Decoder.nat len otBitsPort).Tests dP otBitsPort
      S₂ C otFeedbackEnv := fun h =>
    hnc₂ ((Computational.Profile.tests_execCut_iff dP (dynStringOTBackPort Decoder.nat)
      otBitsPort _ S₂ C otFeedbackEnv).mp h).2.1
  have hclose : ∀ {NQ NR : Type} (F : Protocol 2 (SubSessionInput ℕ (OTInput (List Bool)))
      (OTOutput (List Bool)) NQ NR)
      (S : Adversary 2 (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool)))
          (DynStringOTCompNetQ ℕ))
        (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)
        (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) NQ)
        (RoutedNetR (OTOutput (List Bool)) NR)) (C' : Finset (Fin 2)),
      Computational.Close (exec (dynStringOTWordProtocol ℕ len) otEchoDoubleAdv C' otFeedbackEnv)
        (exec F (compSim S otEchoDoubleAdv) C' otFeedbackEnv) := fun F S C' =>
    Computational.Close.of_eval_eq fun κ z => by
      rw [exec_eq_exec_dummy, exec_compSim]
      dsimp only [exec]
      rw [absorbAdversary_otEchoDouble_otFeedback]
      simp only [Machine.run, Machine.link, Machine.runFrom_pure, map_pure,
        Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have w₁ := dynStringOTWord_execCut_admissible_witness Decoder.nat hlen otBitsPort hA
  have w₂ := dynStringOTWord_multiSession_execCut_admissible_witness Decoder.nat hlen otBitsPort hA
  refine ⟨hA, otFeedbackEnv_isPPT dP, otFeedbackEnv_polyBounded, hncA, hnc₁, hnc₂,
    fun h => hrej₁ (w₁.carry C otFeedbackEnv h), hrej₁, hrej₂,
    fun ⟨w⟩ => hrej₁ (w.carry C otFeedbackEnv ⟨otFeedbackEnv_isPPT dP, rfl⟩),
    fun ⟨w⟩ => hrej₂ (w.carry C otFeedbackEnv ⟨otFeedbackEnv_isPPT dP, rfl⟩),
    ⟨⟨⟨w₁.eligible.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
      fun C' _ hZ => hZ.2 ▸ hclose _ _ C'⟩⟩,
    ⟨⟨⟨w₂.eligible.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
      fun C' _ hZ => hZ.2 ▸ hclose _ _ C'⟩⟩⟩

/-! ### 3. Sharpness of `Cslib.PolynomiallyBounded len` at `len κ = 2 ^ 2 ^ κ` -/

def otDeliverWordEnv :
    Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool)))
        (DynNetQ ℕ Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)))
      (RoutedNetR (OTOutput (List Bool))
        (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) := fun κ _ => do
  let m := List.replicate (2 ^ 2 ^ κ) false
  let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨m, m⟩⟩))
  let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
  let _ ← ProbOracleComp.query (.inr (.inr (.sub 0 (.inr .deliver))))
  let _ ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
  pure true

def otDeliverMultiEnv :
    Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (SubSessionBackdoor ℕ OTBackdoor))
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) := fun κ _ => do
  let m := List.replicate (2 ^ 2 ^ κ) false
  let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨m, m⟩⟩))
  let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
  let _ ← ProbOracleComp.query (.inr (.inr ⟨0, .deliver⟩))
  let _ ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
  pure true

theorem not_protocolCap_of_four_steps {NQ NR : Type} {net : WordPort NQ NR}
    {F : Protocol 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool)) NQ NR}
    {Z : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) NQ)
      (RoutedNetR (OTOutput (List Bool)) NR)}
    (q₃ : RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) NQ)
    (hZ : ∀ κ z, Z κ z = (do
      let m := List.replicate (2 ^ 2 ^ κ) false
      let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨m, m⟩⟩))
      let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
      let _ ← ProbOracleComp.query (.inr q₃)
      let _ ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
      pure true))
    (hsteps : ∀ κ, ∃ (s₀ s₁ s₂ s₃ s₄ : (F κ ∅).State) (r₁ r₂ r₃ : _),
      s₀ ∈ (F κ ∅).init.eval.support ∧
      ((corruptRouter ∅ (F κ ∅)).handle (.inl (0, ⟨0, .send
        ⟨List.replicate (2 ^ 2 ^ κ) false, List.replicate (2 ^ 2 ^ κ) false⟩⟩))).run s₀ =
        pure (r₁, s₁) ∧
      ((corruptRouter ∅ (F κ ∅)).handle (.inl (1, ⟨0, .choose false⟩))).run s₁ = pure (r₂, s₂) ∧
      ((corruptRouter ∅ (F κ ∅)).handle (.inr q₃)).run s₂ = pure (r₃, s₃) ∧
      ((corruptRouter ∅ (F κ ∅)).handle (.inl (1, ⟨0, .query⟩))).run s₃ =
        pure (some (.delivered (List.replicate (2 ^ 2 ^ κ) false)), s₄)) :
    ¬ Computational.ProtocolCap (dynStringOTPartyPort Decoder.nat) net F
      (dummyAdversary 2 _ _) ∅ Z := by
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
  obtain ⟨s₀, s₁, s₂, s₃, s₄, r₁, r₂, r₃, hs₀, h1, h2, h3, h4⟩ := hsteps κ
  have hfit := hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀
  rw [absorbAdversary_dummy, hZ κ []] at hfit
  have hfit₁ := (repliesFitOn_query_bind_pure h1 hfit).2
  have hfit₂ := (repliesFitOn_query_bind_pure h2 hfit₁).2
  have hfit₃ := (repliesFitOn_query_bind_pure h3 hfit₂).2
  have hlen := (repliesFitOn_query_bind_pure h4 hfit₃).1
  have hrep : 2 ^ κ ≤ ((dynStringOTPartyPort Decoder.nat).reply
      (some (.delivered (List.replicate (2 ^ 2 ^ κ) false)))).length := by
    change 2 ^ κ ≤ (fotFixedLenPartyPort.reply
      (some (.delivered (List.replicate (2 ^ 2 ^ κ) false)))).length
    rw [length_fotFixedLenPartyPort_reply]
    have hpow : 2 ^ κ ≤ 2 ^ 2 ^ κ :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
    simpa only [List.length_replicate] using hpow.trans (Nat.le_add_right _ 2)
  change ((dynStringOTPartyPort Decoder.nat).reply _).length ≤ cap ⟨κ, 0, []⟩ at hlen
  omega

private theorem testStateT_map_app {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = Prod.map f _root_.id <$> x s :=
  StateT.run_map f x s

-- Sharpness: at super-exponential `len κ = 2 ^ 2 ^ κ`, `Computational.ProtocolCap` FAILS on
-- `composeDynWord (dynStringOTForward ℕ) (fotFixedLen superExp).toProtocol`, confirming that
-- `Cslib.PolynomiallyBounded len` in `protocolCap_composeDynWord_fotFixedLen` cannot be dropped.
example :
    let superExp : ℕ → ℕ := fun κ => 2 ^ 2 ^ κ
    ¬ Computational.ProtocolCap (dynStringOTPartyPort Decoder.nat)
      (dynStringOTIdealNetPort Decoder.nat)
      (composeDynWord (dynStringOTForward ℕ) (fotFixedLen superExp).toProtocol)
      (dummyAdversary 2 _ _) ∅ otDeliverWordEnv := by
  intro superExp
  let msg (κ : ℕ) : List Bool := List.replicate (superExp κ) false
  let st₁ (κ : ℕ) : FixedLenOTState :=
    { ot := { senderMsgs := some ⟨msg κ, msg κ⟩ }, msgLen := superExp κ }
  let st₂ (κ : ℕ) : FixedLenOTState :=
    { ot := { senderMsgs := some ⟨msg κ, msg κ⟩, receiverChoice := some false },
      msgLen := superExp κ }
  let st₃ (κ : ℕ) : FixedLenOTState :=
    { ot := { senderMsgs := some ⟨msg κ, msg κ⟩, receiverChoice := some false, delivered := true },
      msgLen := superExp κ }
  refine not_protocolCap_of_four_steps (.inr (.sub 0 (.inr .deliver))) (fun _ _ => rfl) fun κ =>
    ⟨((), []), ((), [(0, st₁ κ)]), ((), [(0, st₂ κ)]), ((), [(0, st₃ κ)]), ((), [(0, st₃ κ)]),
      none, none, .inr (.inr (.inr .ack)), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [composeDynWord, Machine.comp, dynHybridWrap, dynStringOTForward,
      dynSessionRouterWord, parFinLazyWord]
    rw [pure_bind, pure_bind, ProbComp.eval_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]
    dsimp only [composeDynWord]
    refine (forwardWrap_comp_inl _ _ _ _ _ _).trans ?_
    simp [dynSessionRouterWord, parFinLazyWord, corruptRouter, IdealFunctionality.toProtocol,
      fotFixedLen, fotFixedLenInput, StateT.run, ProbOracleComp.sample_pure, List.lookup,
      Cslib.ForMathlib.List.upsertAssoc, st₁, msg, superExp]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1)]
    dsimp only [composeDynWord]
    refine (forwardWrap_comp_inl _ _ _ _ _ _).trans ?_
    simp [dynSessionRouterWord, parFinLazyWord, corruptRouter, IdealFunctionality.toProtocol,
      fotFixedLen, fotFixedLenInput, StateT.run, List.lookup, Cslib.ForMathlib.List.upsertAssoc,
      st₁, st₂]
    rfl
  · rw [corruptRouter_handle_inr_inr]
    refine (StateT.run_map _ _ _).trans ?_
    dsimp only [composeDynWord]
    refine (congrArg (Prod.map Sum.inr _root_.id <$> ·)
      (forwardWrap_comp_sub _ _ _ _ _ _)).trans ?_
    simp [dynSessionRouterWord, parFinLazyWord, corruptRouter, IdealFunctionality.toProtocol,
      fotFixedLen, fotFixedLenBackdoor, testStateT_map_app, StateT.run, List.lookup,
      Cslib.ForMathlib.List.upsertAssoc, st₂, st₃]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1)]
    dsimp only [composeDynWord]
    refine (forwardWrap_comp_inl _ _ _ _ _ _).trans ?_
    simp [dynSessionRouterWord, parFinLazyWord, corruptRouter, IdealFunctionality.toProtocol,
      fotFixedLen, fotFixedLenInput, OTState.receiverOutput, OTMessages.select, StateT.run,
      List.lookup, Cslib.ForMathlib.List.upsertAssoc, st₃, msg]
    rfl

-- Sharpness: at super-exponential `len κ = 2 ^ 2 ^ κ`, `Computational.ProtocolCap` FAILS on
-- `((fotFixedLen superExp).multiSession ℕ).toProtocol`, confirming that
-- `Cslib.PolynomiallyBounded len` in `protocolCap_multiSession_fotFixedLen` cannot be dropped.
example :
    let superExp : ℕ → ℕ := fun κ => 2 ^ 2 ^ κ
    ¬ Computational.ProtocolCap (dynStringOTPartyPort Decoder.nat)
      (dynStringOTBackPort Decoder.nat)
      ((fotFixedLen superExp).multiSession ℕ).toProtocol
      (dummyAdversary 2 _ _) ∅ otDeliverMultiEnv := by
  intro superExp
  let msg (κ : ℕ) : List Bool := List.replicate (superExp κ) false
  let st₁ (κ : ℕ) : FixedLenOTState :=
    { ot := { senderMsgs := some ⟨msg κ, msg κ⟩ }, msgLen := superExp κ }
  let st₂ (κ : ℕ) : FixedLenOTState :=
    { ot := { senderMsgs := some ⟨msg κ, msg κ⟩, receiverChoice := some false },
      msgLen := superExp κ }
  let st₃ (κ : ℕ) : FixedLenOTState :=
    { ot := { senderMsgs := some ⟨msg κ, msg κ⟩, receiverChoice := some false, delivered := true },
      msgLen := superExp κ }
  refine not_protocolCap_of_four_steps (.inr ⟨0, .deliver⟩) (fun _ _ => rfl) fun κ =>
    ⟨{ secParam := κ, corrupted := ∅, sessions := fun _ => none },
      { secParam := κ, corrupted := ∅,
        sessions := Function.update (fun _ => none) 0 (some (st₁ κ)) },
      { secParam := κ, corrupted := ∅,
        sessions := Function.update (fun _ => none) 0 (some (st₂ κ)) },
      { secParam := κ, corrupted := ∅,
        sessions := Function.update (fun _ => none) 0 (some (st₃ κ)) },
      { secParam := κ, corrupted := ∅,
        sessions := Function.update (fun _ => none) 0 (some (st₃ κ)) },
      none, none, .inr .ack, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, ProbComp.eval_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]
    simp [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
      lazySessionStep, fotFixedLenInput, StateT.run, ProbOracleComp.sample_pure, st₁, msg,
      superExp]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1)]
    simp [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
      lazySessionStep, fotFixedLenInput, StateT.run, st₁, st₂]
    rfl
  · rw [corruptRouter_handle_inr_inr]
    refine (StateT.run_map _ _ _).trans ?_
    simp [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
      lazySessionStep, fotFixedLenBackdoor, StateT.run, st₂, st₃]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1)]
    simp [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
      lazySessionStep, fotFixedLenInput, OTState.receiverOutput, OTMessages.select,
      StateT.run, st₃, msg]
    rfl

end CslibFrontierTests.Crypto.UCDynStringOTExecCut

namespace CslibFrontierTests.Crypto.UCStringOTWordExecCut

open Cslib.Crypto.Protocols.UC Cslib.Encoding Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCDynStringOTExecCut (otBitsPort otEchoDoubleAdv otEchoDoubleAdvCert
  otEchoDoubleAdv_steady otFeedbackEnv otFeedbackEnv_isPPT not_adversaryCap_otFeedbackEnv)

private def scaleLen (κ : ℕ) : ℕ := κ + 1

private theorem scaleLen_isPPT : ComputableInPolyTime scaleLen encUnary encUnary := by
  unfold scaleLen
  realize_ppt

private noncomputable def noncompPolyLen (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ :=
  fun κ => if P κ then κ + 1 else 0

private theorem polynomiallyBounded_noncompPolyLen (P : ℕ → Prop) [DecidablePred P] :
    Cslib.PolynomiallyBounded (noncompPolyLen P) := by
  refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun κ hκ => ?_⟩⟩
  dsimp only [noncompPolyLen]
  split_ifs
  · nlinarith
  · exact Nat.zero_le _

private def scaleDraw (κ : ℕ) : Cslib.ProbComp (List Bool) :=
  pure (List.replicate κ true)

private theorem scaleDraw_isPPT :
    Cslib.Probability.IsPPTOn encUnary encBits scaleDraw := by
  unfold scaleDraw
  realize_ppt

private noncomputable def wordScaleEnv :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  fun κ z => do
    let _ ← Cslib.ProbOracleComp.query
      (Sum.inl (0, OTInput.send ⟨List.replicate (κ + 1) true, List.replicate (κ + 1) false⟩))
    let _ ← Cslib.ProbOracleComp.query (Sum.inl (1, OTInput.choose (z.headD false)))
    let _ ← Cslib.ProbOracleComp.query
      (Sum.inl (0, OTInput.send ⟨List.replicate (κ + z.length + 1) false,
        List.replicate (κ + z.length + 1) false⟩))
    let out ← Cslib.ProbOracleComp.query (Sum.inl (1, OTInput.query))
    pure (out == some OTOutput.aborted)

private noncomputable def wordScaleCtrlEnv :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← Cslib.ProbOracleComp.query
      (Sum.inl (0, OTInput.send ⟨List.replicate (κ + 1) true, List.replicate (κ + 1) false⟩))
    let _ ← Cslib.ProbOracleComp.query (Sum.inr (List.replicate (κ + z.length + 1) false))
    let out ← Cslib.ProbOracleComp.query (Sum.inl (1, OTInput.query))
    pure (out == some OTOutput.aborted)

private def evalCost {ι : Type} {spec : ι → Type} (cost : ι → ℕ) (resp : (q : ι) → spec q)
    {α : Type} : Cslib.OracleComp spec α → α × ℕ
  | .pure a => (a, 0)
  | .liftBind q cont =>
    let res := evalCost cost resp (cont (resp q))
    (res.1, cost q + res.2)

private theorem evalCost_bind {ι : Type} {spec : ι → Type} (cost : ι → ℕ)
    (resp : (q : ι) → spec q) {α β : Type} (p : Cslib.OracleComp spec α)
    (k : α → Cslib.OracleComp spec β) :
    evalCost cost resp (p >>= k) =
      ((evalCost cost resp (k (evalCost cost resp p).1)).1,
        (evalCost cost resp p).2 + (evalCost cost resp (k (evalCost cost resp p).1)).2) := by
  induction p with
  | pure a =>
    rw [PFunctor.FreeM.pure_eq_pure, pure_bind]
    change evalCost cost resp (k a) =
      ((evalCost cost resp (k a)).1, (0 : ℕ) + (evalCost cost resp (k a)).2)
    rw [Nat.zero_add]
  | liftBind q cont ih =>
    change evalCost cost resp (.liftBind q fun a => cont a >>= k) = _
    dsimp only [evalCost]
    rw [ih (resp q)]
    ext
    · rfl
    · dsimp only []
      omega

private theorem evalCost_le_of_isCostBounded {ι : Type} {spec : ι → Type} (cost : ι → ℕ)
    (resp : (q : ι) → spec q) {α : Type} {p : Cslib.OracleComp spec α} {B : ℕ}
    (h : Cslib.OracleComp.IsCostBounded cost p B) :
    (evalCost cost resp p).2 ≤ B := by
  induction h with
  | pure a n =>
    change (evalCost cost resp (.pure a)).2 ≤ n
    dsimp only [evalCost]
    exact Nat.zero_le _
  | liftBind q cont n _ ih =>
    rw [evalCost_bind]
    have hq := ih (resp q)
    change (evalCost cost resp (.liftBind q .pure)).2 +
      (evalCost cost resp (cont (resp q))).2 ≤ n + cost q
    dsimp only [evalCost]
    omega

private theorem isCostBounded_probQuery_le {ι : Type} (spec : ι → Type) (cost : ι → ℕ)
    (q : ι) {n : ℕ} (hle : cost q ≤ n) :
    Cslib.OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (Cslib.ProbOracleComp.query (spec := spec) q) n :=
  (Cslib.ProbOracleComp.isCostBounded_query cost q).mono hle

private theorem evalCost_pure {ι : Type} {spec : ι → Type} (cost : ι → ℕ)
    (resp : (q : ι) → spec q) {α : Type} (a : α) :
    evalCost cost resp (pure a) = (a, 0) := by
  rw [← PFunctor.FreeM.pure_eq_pure]
  rfl

private theorem evalCost_probQuery {ι : Type} {spec : ι → Type} (cost : ℕ ⊕ ι → ℕ)
    (resp : (q : ℕ ⊕ ι) → Cslib.probOracleSpec spec q) (q : ι) :
    evalCost cost resp (Cslib.ProbOracleComp.query q) = (resp (.inr q), cost (.inr q)) := by
  change evalCost cost resp (.liftBind (Sum.inr q) .pure) = _
  rfl

private theorem isOraclePPTOn_queryAborted {Q R : Type} (control : WordPort Q R) :
    Cslib.Probability.IsOraclePPTOn encEnvParam encBool fun e =>
      Cslib.ProbOracleComp.lowerWith (WordInterface.exec fotFixedLenPartyPort control)
        e.replyBound (do
          let out ← Cslib.ProbOracleComp.query (Sum.inl (1, OTInput.query))
          pure (out == some OTOutput.aborted)) := by
  refine (WordInterface.isOraclePPTOn_lowerWith_queryBind
    (WordInterface.exec fotFixedLenPartyPort control) (lim := fun e => e.replyBound)
    (q := fun _ => Sum.inl (1, OTInput.query))
    (k := fun _ w => pure ((WordInterface.exec fotFixedLenPartyPort control).decodeReply
      (Sum.inl (1, OTInput.query)) w == some OTOutput.aborted))
    (ComputableInPolyTime.const (Sum.inl () :
      (WordInterface.exec fotFixedLenPartyPort control).Channel)) ?_ (by realize_ppt) ?_).of_eq
    fun e => by simp only [WordInterface.decodeReply_reply]
  · dsimp only [WordInterface.exec, WordInterface.net, WordInterface.sum,
      fotFixedLenPartyPort, WordPort.party, WordPort.query, fotBitsIn, WordPort.ofDecoder]
    simp only [Sum.elim_inl]
    realize_ppt
  · refine WordInterface.isOraclePPTOn_lowerWith_pure _ ?_
    have hdec : ComputableInPolyTime
        (fun w : List Bool => (WordInterface.exec fotFixedLenPartyPort control).decodeReply
          (Sum.inl (1, OTInput.query)) w) encBits fotFixedLenPartyPort.reply := by
      simpa only [WordInterface.exec, WordInterface.net, WordInterface.sum,
        fotFixedLenPartyPort, WordPort.party] using
        fotFixedLenPartyPort.replyDecoder.computableInPolyTime
    have hcmp : ComputableInPolyTime (fun x : Option (OTOutput (List Bool)) =>
        x == some OTOutput.aborted) fotFixedLenPartyPort.reply encBool := by
      dsimp only [fotFixedLenPartyPort, WordPort.party, WordPort.reply, fotBitsIn,
        WordPort.ofDecoder]
      realize_ppt
    exact hcmp.comp (hdec.comp (ComputableInPolyTime.snd encEnvParam encBits))

private theorem wordScaleEnv_isPPT :
    wordScaleEnv.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort := by
  unfold Environment.IsPPT wordScaleEnv
  have hin : ∀ (f : EnvParam → Fin 2 × OTInput (List Bool)),
      ComputableInPolyTime f encEnvParam fotFixedLenPartyPort.query →
      ComputableInPolyTime (fun e => (WordInterface.exec fotFixedLenPartyPort
        stringOTRoutedNetPort).request (Sum.inl (f e))) encEnvParam encBits := by
    intro f hf
    dsimp only [WordInterface.exec, WordInterface.net, WordInterface.sum, WordPort.party,
      WordPort.query]
    simp only [Sum.elim_inl]
    exact hf.encoding_comp
  refine WordInterface.isOraclePPTOn_lowerWith_queryIgnore _ _
    (ComputableInPolyTime.const (Sum.inl () : _)) (hin _ (by realize_ppt)) (by realize_ppt) ?_
  refine WordInterface.isOraclePPTOn_lowerWith_queryIgnore _ _
    (ComputableInPolyTime.const (Sum.inl () : _)) (hin _ (by realize_ppt)) (by realize_ppt) ?_
  refine WordInterface.isOraclePPTOn_lowerWith_queryIgnore _ _
    (ComputableInPolyTime.const (Sum.inl () : _)) (hin _ (by realize_ppt)) (by realize_ppt) ?_
  exact isOraclePPTOn_queryAborted stringOTRoutedNetPort

private theorem wordScaleCtrlEnv_isPPT :
    wordScaleCtrlEnv.IsPPT fotFixedLenPartyPort otBitsPort := by
  unfold Environment.IsPPT wordScaleCtrlEnv
  refine WordInterface.isOraclePPTOn_lowerWith_queryIgnore _ _
    (ComputableInPolyTime.const (Sum.inl () :
      (WordInterface.exec fotFixedLenPartyPort otBitsPort).Channel)) ?_ (by realize_ppt) ?_
  · dsimp only [WordInterface.exec, WordInterface.net, WordInterface.sum,
      fotFixedLenPartyPort, WordPort.party, WordPort.query, fotBitsIn, WordPort.ofDecoder]
    simp only [Sum.elim_inl]
    realize_ppt
  refine WordInterface.isOraclePPTOn_lowerWith_queryIgnore _ _
    (ComputableInPolyTime.const (Sum.inr () :
      (WordInterface.exec fotFixedLenPartyPort otBitsPort).Channel)) ?_ (by realize_ppt) ?_
  · dsimp only [WordInterface.exec, WordInterface.net, WordInterface.sum, otBitsPort,
      WordPort.query]
    simp only [Sum.elim_inr]
    realize_ppt
  exact isOraclePPTOn_queryAborted otBitsPort

private theorem length_send_party_le (m₀ m₁ : List Bool) :
    (fotFixedLenPartyPort.query (0, OTInput.send ⟨m₀, m₁⟩)).length ≤
      4 * m₀.length + 2 * m₁.length + 32 := by
  have hfin : (encFinEnum (Fin 2) 0).length ≤ 8 := by decide
  change (delimit (encFinEnum (Fin 2) 0) ++ false :: (delimit m₀ ++ m₁)).length ≤
    4 * m₀.length + 2 * m₁.length + 32
  simp only [length_delimit, List.length_append, List.length_cons]
  omega

private theorem length_send_party_ge (m₀ m₁ : List Bool) :
    2 * m₀.length + m₁.length ≤
      (fotFixedLenPartyPort.query (0, OTInput.send ⟨m₀, m₁⟩)).length := by
  change 2 * m₀.length + m₁.length ≤
    (delimit (encFinEnum (Fin 2) 0) ++ false :: (delimit m₀ ++ m₁)).length
  simp only [length_delimit, List.length_append, List.length_cons]
  omega

private theorem wordScaleEnv_hasPolyRequestCost :
    HasPolyRequestCost fotFixedLenPartyPort stringOTRoutedNetPort wordScaleEnv := by
  let B : ℕ × List Bool → ℕ := fun x => 16 * x.1 + 8 * x.2.length + 192
  refine ⟨B, ?_, fun κ z => ?_⟩
  · dsimp only [B]
    realize_ppt
  dsimp only [wordScaleEnv, B]
  refine (Cslib.OracleComp.IsCostBounded.bind
      (isCostBounded_probQuery_le _ _ _ (n := 6 * (κ + 1) + 40) (by
        have h := length_send_party_le (List.replicate (κ + 1) true)
          (List.replicate (κ + 1) false)
        simp only [WordInterface.exec, WordInterface.net, WordInterface.sum, Sum.elim_inl,
          List.length_replicate] at h ⊢
        omega))
      fun _ => Cslib.OracleComp.IsCostBounded.bind
        (isCostBounded_probQuery_le _ _ _ (n := 24) (by
          simp only [WordInterface.exec, WordInterface.net, WordInterface.sum,
            fotFixedLenPartyPort, WordPort.party, fotBitsIn, WordPort.ofDecoder, Sum.elim_inl]
          cases z.headD false <;> decide))
        fun _ => Cslib.OracleComp.IsCostBounded.bind
          (isCostBounded_probQuery_le _ _ _ (n := 6 * (κ + z.length + 1) + 40) (by
            have h := length_send_party_le (List.replicate (κ + z.length + 1) false)
              (List.replicate (κ + z.length + 1) false)
            simp only [WordInterface.exec, WordInterface.net, WordInterface.sum, Sum.elim_inl,
              List.length_replicate] at h ⊢
            omega))
          fun _ => Cslib.OracleComp.IsCostBounded.bind
            (isCostBounded_probQuery_le _ _ _ (n := 16) (by
              simp only [WordInterface.exec, WordInterface.net, WordInterface.sum,
                fotFixedLenPartyPort, WordPort.party, fotBitsIn, WordPort.ofDecoder, Sum.elim_inl]
              decide))
            fun _ => Cslib.OracleComp.IsCostBounded.pure _ 0).mono ?_
  omega

private theorem wordScaleCtrlEnv_hasPolyRequestCost :
    HasPolyRequestCost fotFixedLenPartyPort otBitsPort wordScaleCtrlEnv := by
  let B : ℕ × List Bool → ℕ := fun x => 8 * x.1 + 4 * x.2.length + 128
  refine ⟨B, ?_, fun κ z => ?_⟩
  · dsimp only [B]
    realize_ppt
  dsimp only [wordScaleCtrlEnv, B]
  refine (Cslib.OracleComp.IsCostBounded.bind
      (isCostBounded_probQuery_le _ _ _ (n := 6 * (κ + 1) + 40) (by
        have h := length_send_party_le (List.replicate (κ + 1) true)
          (List.replicate (κ + 1) false)
        simp only [WordInterface.exec, WordInterface.net, WordInterface.sum, Sum.elim_inl,
          List.length_replicate] at h ⊢
        omega))
      fun _ => Cslib.OracleComp.IsCostBounded.bind
        (isCostBounded_probQuery_le _ _ _ (n := κ + z.length + 8) (by
          dsimp only [WordInterface.exec, WordInterface.net, WordInterface.sum, otBitsPort,
            WordPort.ofDecoder, WordPort.query, encBits]
          simp only [Sum.elim_inr, Function.Embedding.coeFn_mk, id_eq, List.length_replicate]
          omega))
        fun _ => Cslib.OracleComp.IsCostBounded.bind
          (isCostBounded_probQuery_le _ _ _ (n := 16) (by
            simp only [WordInterface.exec, WordInterface.net, WordInterface.sum,
              fotFixedLenPartyPort, WordPort.party, fotBitsIn, WordPort.ofDecoder, Sum.elim_inl]
            decide))
          fun _ => Cslib.OracleComp.IsCostBounded.pure _ 0).mono ?_
  omega

private theorem wordScaleEnv_cost_ge (κ : ℕ) (z : List Bool) {B : ℕ}
    (h : Cslib.OracleComp.IsCostBounded
      (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort).requestCost
      (wordScaleEnv κ z) B) :
    3 * κ + z.length ≤ B := by
  let resp : (q : ℕ ⊕ (Fin 2 × OTInput (List Bool) ⊕
        RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)) →
      Cslib.probOracleSpec (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) q
    | .inl k => (0 : Fin (k + 1))
    | .inr (.inl _) => none
    | .inr (.inr _) => Sum.inl none
  have hle := evalCost_le_of_isCostBounded
    (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort).requestCost resp h
  have hge := length_send_party_ge (List.replicate (κ + z.length + 1) false)
    (List.replicate (κ + z.length + 1) false)
  dsimp only [wordScaleEnv, Cslib.ProbOracleComp.query, Cslib.OracleComp.query,
    PFunctor.FreeM.liftBind] at hle
  simp only [evalCost_bind] at hle
  dsimp only [evalCost, PFunctor.FreeM.lift, WordInterface.requestCost, WordInterface.exec,
    WordInterface.net, WordInterface.sum, Sum.elim_inl, Sum.elim_inr] at hle
  simp only [List.length_replicate] at hge
  omega

-- `HasPolyRequestCost` on `wordScaleEnv` needs a bound depending on both `κ` and `z`: no constant,
-- `κ`-only, or `z`-only bound works.
example :
    (∀ B : ℕ, ∃ κ z, ¬ Cslib.OracleComp.IsCostBounded
      (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort).requestCost
      (wordScaleEnv κ z) B) ∧
    (∀ f : ℕ → ℕ, ∃ κ z, ¬ Cslib.OracleComp.IsCostBounded
      (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort).requestCost
      (wordScaleEnv κ z) (f κ)) ∧
    (∀ g : List Bool → ℕ, ∃ κ z, ¬ Cslib.OracleComp.IsCostBounded
      (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort).requestCost
      (wordScaleEnv κ z) (g z)) := by
  refine ⟨fun B => ⟨B + 1, [], fun h => ?_⟩,
    fun f => ⟨0, List.replicate (f 0 + 1) false, fun h => ?_⟩,
    fun g => ⟨g [] + 1, [], fun h => ?_⟩⟩
  · have := wordScaleEnv_cost_ge (B + 1) [] h
    omega
  · have := wordScaleEnv_cost_ge 0 (List.replicate (f 0 + 1) false) h
    simp only [List.length_replicate] at this
    omega
  · have := wordScaleEnv_cost_ge (g [] + 1) [] h
    omega

example (C : Finset (Fin 2)) :
    (stringOTWordExecCutSource stringOTRoutedNetPort).Eligible stringOTRoutedNetPort
      (dummyAdversary 2
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) ∧
    (stringOTWordExecCutTarget scaleLen stringOTRoutedNetPort).Tests fotFixedLenPartyPort
      stringOTRoutedNetPort (stringOTSimWord scaleLen) C wordScaleEnv ∧
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort stringOTRoutedNetPort
      (fotFixedLen scaleLen).toProtocol (stringOTSimWord scaleLen) C wordScaleEnv ∧
    Computational.ExecCap fotFixedLenPartyPort stringOTRealNetPort stringOTRoutedNetPort
      (stringOTWordProtocol scaleLen) (dummyAdversary 2 _ _) C wordScaleEnv ∧
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (fotFixedLen scaleLen).toProtocol (stringOTSimWord scaleLen) C wordScaleEnv κ z) ∧
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (stringOTWordProtocol scaleLen) (dummyAdversary 2 _ _) C wordScaleEnv κ z) ∧
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (stringOTProtocol scaleLen) (dummyAdversary 2 _ _) C wordScaleEnv κ z) := by
  refine ⟨stringOTWordExecCutSource_eligible_dummy,
    (tests_stringOTWordExecCutTarget_iff scaleLen_isPPT.polynomiallyBounded _ _ C wordScaleEnv).mpr
      ⟨wordScaleEnv_isPPT,
        (execCap_fotFixedLen_stringOTSimWord scaleLen_isPPT.polynomiallyBounded C wordScaleEnv).1⟩,
    execCap_fotFixedLen_stringOTSimWord scaleLen_isPPT.polynomiallyBounded C wordScaleEnv,
    execCap_stringOTWordProtocol_of_cost scaleLen_isPPT.polynomiallyBounded
      (Adversary.isPPT_dummyAdversary 2 _) C wordScaleEnv_hasPolyRequestCost,
    isPPT_ideal_exec_stringOTWord_dummy_execCut scaleLen_isPPT C wordScaleEnv_isPPT,
    isPPT_real_exec_stringOTWordProtocol_execCut scaleLen_isPPT stringOTRoutedNetPort
      (Adversary.isPPT_dummyAdversary 2 _) C ⟨wordScaleEnv_isPPT, wordScaleEnv_hasPolyRequestCost⟩,
    isPPT_real_exec_stringOTProtocol_execCut scaleLen_isPPT stringOTRoutedNetPort
      (Adversary.isPPT_dummyAdversary 2 _) C ⟨wordScaleEnv_isPPT, wordScaleEnv_hasPolyRequestCost⟩⟩

example (C : Finset (Fin 2)) :
    (stringOTWordExecCutTarget scaleLen stringOTRoutedNetPort).Tests fotFixedLenPartyPort
      stringOTRoutedNetPort (stringOTSimWord scaleLen) C wordScaleEnv ∧
    Cslib.Crypto.Negligible (fun κ =>
      (Computational.sampled
        (exec (stringOTWordProtocol scaleLen) (dummyAdversary 2 _ _) C wordScaleEnv)
        scaleDraw κ).advantage
        (Computational.sampled
          (exec (fotFixedLen scaleLen).toProtocol (stringOTSimWord scaleLen) C wordScaleEnv)
          scaleDraw κ)) ∧
    Cslib.Crypto.Negligible (fun κ =>
      (Computational.sampled
        (exec (stringOTProtocol scaleLen) (dummyAdversary 2 _ _) C wordScaleEnv)
        scaleDraw κ).advantage
        (Computational.sampled
          (exec (fotFixedLen scaleLen).toProtocol (stringOTSimWord scaleLen) C wordScaleEnv)
          scaleDraw κ)) := by
  have hw1 := stringOTWordProtocol_execCut_dummy_witness scaleLen_isPPT
  have hw2 := stringOTProtocol_execCut_dummy_witness scaleLen_isPPT
  have hT : (Computational.Profile.all stringOTRoutedNetPort).Tests fotFixedLenPartyPort
      stringOTRoutedNetPort (dummyAdversary 2 _ _) C wordScaleEnv :=
    ⟨wordScaleEnv_isPPT, trivial⟩
  exact ⟨hw1.carry C wordScaleEnv hT, hw1.close C wordScaleEnv hT scaleDraw scaleDraw_isPPT,
    hw2.close C wordScaleEnv hT scaleDraw scaleDraw_isPPT⟩

example (P : ℕ → Prop) [DecidablePred P] {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control)
    {S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT fotFixedLenIdealNetPort control)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Computational.ProtocolCap fotFixedLenPartyPort fotBoolBackPort
      (fotFixedLen (noncompPolyLen P)).toProtocol S C Z ∧
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort control
      (fotFixedLen (noncompPolyLen P)).toProtocol S C Z ∧
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort control
      (fotFixedLen (noncompPolyLen P)).toProtocol (compSim (stringOTSimWord (noncompPolyLen P)) A)
      C Z ∧
    Computational.ProtocolCap fotFixedLenPartyPort stringOTRealNetPort
      (stringOTWordProtocol (noncompPolyLen P)) A C Z ∧
    Computational.ExecCap fotFixedLenPartyPort stringOTRealNetPort control
      (stringOTWordProtocol (noncompPolyLen P)) A C Z :=
  have hp := polynomiallyBounded_noncompPolyLen P
  ⟨protocolCap_fotFixedLen hp S C Z, execCap_fotFixedLen_of_cost hp hS C hZ,
    execCap_fotFixedLen_compSim_of_cost hp hA C hZ,
    protocolCap_stringOTWordProtocol hp A C Z, execCap_stringOTWordProtocol_of_cost hp hA C hZ⟩

example {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT fotFixedLenIdealNetPort control)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R)
    (hZPPT : Z.IsPPT fotFixedLenPartyPort control)
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (fotFixedLen scaleLen).toProtocol S C Z κ z) :=
  isPPT_ideal_exec_fotFixedLen_of_cost scaleLen_isPPT control hS C hZPPT hZ

private noncomputable def wordStashAdv :
    ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR (List Bool) (List Bool) :=
  fun _ _ =>
    { State := List Bool
      init := pure []
      handle := fun _ s => do
        let r ← Cslib.ProbOracleComp.query (Sum.inl (1, OTInput.query))
        let w := stringOTRoutedNetPort.reply r
        pure (w, w ++ s) }

private theorem polyBounded_replyNormalize_length :
    ∃ M d : ℕ, ∀ w : List Bool,
      ((WordInterface.net stringOTRoutedNetPort).replyNormalize () w).length ≤
        M + w.length ^ d := by
  have hlist : ComputableInPolyTime (fun w : List Bool =>
      ((WordInterface.net stringOTRoutedNetPort).replyNormalize () w).length) encBits encUnary :=
    (by realize_ppt : ComputableInPolyTime List.length encBits encUnary).comp
      ((WordInterface.net stringOTRoutedNetPort).computable_replyNormalize.comp
        (by realize_ppt : ComputableInPolyTime (fun w : List Bool => ((() : Unit), w))
          encBits (encProd (encFinite Unit) encBits)))
  rcases hlist.polyBounded with ⟨bound, ⟨d, hdeg⟩, hbound⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdeg
  exact ⟨(Finset.range N).sup bound, d, fun w => if hlt : w.length < N then
    (hbound w).trans ((Finset.le_sup (Finset.mem_range.mpr hlt)).trans (Nat.le_add_right _ _)) else
    (hbound w).trans ((hN w.length (Nat.le_of_not_lt hlt)).trans (Nat.le_add_left _ _))⟩

private theorem polyBounded_const_add_pow (M d : ℕ) :
    PolyBounded (fun pair : PPTParam 2 × List Bool =>
      ((encProd (encPPTParam 2) encBits) pair).length) fun pair => M + pair.1.replyBound ^ d := by
  rcases (by realize_ppt : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool =>
      M + pair.1.replyBound ^ d) (encProd (encPPTParam 2) encBits) encUnary).polyBounded with
    ⟨bound, hb, hle⟩
  exact ⟨bound, hb, fun pair => by simpa only [encUnary, List.length_replicate] using hle pair⟩

private theorem wordStashAdv_handle_isPPT :
    Cslib.Probability.IsOraclePPTOn (Cslib.Probability.encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net otBitsPort).Channel) encBits) (encProd encBits encBits)
      (fun x => wordHandle wordStashAdv (WordInterface.net stringOTRoutedNetPort)
        (WordInterface.net otBitsPort) (fun _ _ => WordCodec.ofDecoder Decoder.bits)
        x.1 x.2.1 x.2.2) := by
  let net := WordInterface.net stringOTRoutedNetPort
  let enc := Cslib.Probability.encHandlerCall (encPPTParam 2)
    (encFinite (WordInterface.net otBitsPort).Channel) encBits
  let reqQ : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ :=
    Sum.inl ((1 : Fin 2), OTInput.query)
  refine (WordInterface.isOraclePPTOn_lowerWith_queryBind net (lim := fun x => x.1.replyBound)
    (q := fun _ => reqQ) (k := fun x w => pure (((WordInterface.net otBitsPort).reply
          ((WordInterface.net otBitsPort).decodeQuery x.2.1.1 x.2.1.2))
          (net.reply reqQ (net.decodeReply reqQ w)),
        (WordCodec.ofDecoder Decoder.bits).enc (net.reply reqQ
          (net.decodeReply reqQ w) ++ (WordCodec.ofDecoder Decoder.bits).decode x.2.2)))
    (ComputableInPolyTime.const ()) (ComputableInPolyTime.const (net.request reqQ))
    (by realize_ppt) ?_).of_eq fun x => ?_
  · refine WordInterface.isOraclePPTOn_lowerWith_pure _ ?_
    have hrep : ComputableInPolyTime (fun p : _ × List Bool =>
        net.reply reqQ (net.decodeReply reqQ p.2)) (encProd enc encBits) encBits := by
      have hp : ComputableInPolyTime (fun p : _ × List Bool => ((() : Unit), p.2))
          (encProd enc encBits) (encProd (encFinite Unit) encBits) :=
        (ComputableInPolyTime.const () (encOut := encFinite Unit)).pair
          (ComputableInPolyTime.snd enc encBits)
      dsimp only [net, WordInterface.net]
      exact (WordInterface.net stringOTRoutedNetPort).computable_replyNormalize.comp hp
    dsimp only [WordCodec.ofDecoder, WordInterface.net, otBitsPort, WordPort.reply]
    realize_ppt
  · dsimp only [wordHandle, wordStashAdv, StateT.run, WordInterface.net, net]
    rw [← bind_pure_comp, Cslib.ProbOracleComp.lowerWith_bind, Cslib.ProbOracleComp.lowerWith_bind,
      bind_assoc]
    congr 1
    ext w
    simp only [Cslib.ProbOracleComp.lowerWith_pure, pure_bind,
      stringOTRoutedNetPort.replyDecoder.decode_enc]
    rfl

private theorem wordStashAdv_preserve (M d : ℕ)
    (hnorm : ∀ w : List Bool,
      ((WordInterface.net stringOTRoutedNetPort).replyNormalize () w).length ≤ M + w.length ^ d)
    (p : PPTParam 2) (req : (WordInterface.net otBitsPort).Channel × List Bool)
    (s : (wordStashAdv p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ Cslib.OracleComp.support (wordHandle wordStashAdv
      (WordInterface.net stringOTRoutedNetPort) (WordInterface.net otBitsPort)
      (fun _ _ => WordCodec.ofDecoder Decoder.bits) p req
      ((WordCodec.ofDecoder Decoder.bits).enc s))) :
    res.2.length ≤ ((WordCodec.ofDecoder Decoder.bits).enc s).length + (M + p.replyBound ^ d) := by
  change List Bool at s
  dsimp only [wordHandle, wordStashAdv, StateT.run, Cslib.OracleComp.support] at hres
  simp only [← bind_pure_comp, Cslib.ProbOracleComp.lowerWith_bind,
    Cslib.ProbOracleComp.lowerWith_pure, Cslib.OracleComp.mem_supportWith_bind_iff,
    Cslib.OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
  rcases hres with ⟨⟨out, next⟩, ⟨r, hr, hnext⟩, hres⟩
  subst hres
  rcases Prod.mk.inj hnext with ⟨rfl, rfl⟩
  rw [Cslib.ProbOracleComp.lowerWith, Cslib.ProbOracleComp.simulate_query] at hr
  dsimp only [WordInterface.lowerQuery] at hr
  simp only [← bind_pure_comp, Cslib.OracleComp.mem_supportWith_bind_iff,
    Cslib.OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
  rcases hr with ⟨w, ⟨a, _, rfl⟩, rfl⟩
  have hnormA := (hnorm (List.take p.replyBound a)).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_left (List.length_take_le p.replyBound a) d) M)
  change ((WordInterface.net stringOTRoutedNetPort).reply (Sum.inl (1, OTInput.query))
      ((WordInterface.net stringOTRoutedNetPort).decodeReply (Sum.inl (1, OTInput.query))
        (List.take p.replyBound a)) ++ s).length ≤ s.length + (M + p.replyBound ^ d)
  rw [(WordInterface.net stringOTRoutedNetPort).reply_decodeReply, List.length_append]
  dsimp only [WordInterface.net] at hnormA ⊢
  omega

private theorem wordStashAdv_isPPT :
    wordStashAdv.IsPPT stringOTRoutedNetPort otBitsPort := by
  obtain ⟨M, d, hnorm⟩ := polyBounded_replyNormalize_length
  refine ⟨fun _ _ => (WordCodec.ofDecoder Decoder.bits), ?_, wordStashAdv_handle_isPPT, ?_,
    fun p _ => M + p.replyBound ^ d, polyBounded_const_add_pow M d,
    fun p req s res hres => wordStashAdv_preserve M d hnorm p req s res hres⟩
  · dsimp only [wordStashAdv, WordCodec.ofDecoder]
    have hconst : ComputableInPolyTime (fun _ : PPTParam 2 => ([] : List Bool))
        (encPPTParam 2) encBits := ComputableInPolyTime.const []
    realize_ppt
  · dsimp only [WordCodec.ofDecoder]
    realize_ppt

private theorem wordStashAdv_costBounded :
    AdversaryRequestCostBounded stringOTRoutedNetPort otBitsPort wordStashAdv := by
  refine ⟨fun _ _ => 32, PolyBounded.const 32, fun p req s => ?_⟩
  dsimp only [wordStashAdv, StateT.run]
  refine Cslib.OracleComp.IsCostBounded.bind
    ((Cslib.ProbOracleComp.isCostBounded_query
      (fun q => ((WordInterface.net stringOTRoutedNetPort).request q).length + 1) _).mono
      (by decide))
    fun _ => Cslib.OracleComp.IsCostBounded.pure _ 0

private theorem exists_long_bitword {L : ℕ} (f : (Fin L → Bool) → List Bool)
    (hfinj : Function.Injective f) (B : ℕ) (hBL : B + 2 ≤ L) :
    ∃ g : Fin L → Bool, B < (f g).length := by
  by_contra hall
  push Not at hall
  have hcode : Function.Injective fun w : List Bool => ofBits (w ++ [true]) := fun a b h => by
    simpa only [bits_ofBits_append_true, List.append_cancel_right_eq] using congrArg Nat.bits h
  have hsub : Finset.image (fun g => ofBits (f g ++ [true])) Finset.univ ⊆
      Finset.range (2 ^ (B + 1)) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨g, _, rfl⟩
    rw [Finset.mem_range]
    refine (ofBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide) ?_)
    rw [List.length_append, List.length_singleton]
    exact Nat.add_le_add_right (hall g) 1
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  rw [Finset.card_image_of_injective _ (fun _ _ h => hfinj (hcode h)), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hlt : 2 ^ (B + 1) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private theorem not_steady_wordStashAdv :
    ¬ SteadyAdversaryAdmissible stringOTRoutedNetPort otBitsPort wordStashAdv := by
  intro ⟨⟨cert, hsteady⟩, _⟩
  let p0 : PPTParam 2 := { secParam := 0, replyBound := 0, corrupted := ∅ }
  let c0 : WordCodec (List Bool) := cert.codec 0 ∅
  let B : ℕ := (c0.enc []).length + cert.growth p0 []
  let mkR : (Fin (B + 2) → Bool) → RoutedNetR (OTOutput (List Bool)) StringOTCompNetR :=
    fun g => Sum.inl (some (OTOutput.delivered (List.ofFn g)))
  let f : (Fin (B + 2) → Bool) → List Bool := fun g => c0.enc (stringOTRoutedNetPort.reply (mkR g))
  have hfinj : Function.Injective f := fun _ _ hg => List.ofFn_injective
    (OTOutput.delivered.inj (Option.some.inj (Sum.inl.inj
      (stringOTRoutedNetPort.reply.injective (c0.enc.injective hg)))))
  obtain ⟨g, hg⟩ := exists_long_bitword f hfinj B le_rfl
  let r := mkR g
  let b : ℕ := (stringOTRoutedNetPort.reply r).length
  have hmem : ((WordInterface.net otBitsPort).reply
      ((WordInterface.net otBitsPort).decodeQuery () [])
      (stringOTRoutedNetPort.reply r), c0.enc (stringOTRoutedNetPort.reply r ++ [])) ∈
      Cslib.OracleComp.support (wordHandle wordStashAdv (WordInterface.net stringOTRoutedNetPort)
        (WordInterface.net otBitsPort) cert.codec { secParam := 0, replyBound := b, corrupted := ∅ }
        ((), []) (c0.enc [])) := by
    dsimp only [wordHandle, wordStashAdv, StateT.run]
    rw [c0.decode_enc [], ← bind_pure_comp, Cslib.OracleComp.mem_supportWith_bind_iff]
    refine ⟨(stringOTRoutedNetPort.reply r, stringOTRoutedNetPort.reply r ++ []), ?_, by
      rw [Cslib.OracleComp.supportWith_pure, Set.mem_singleton_iff]
      rfl⟩
    rw [Cslib.ProbOracleComp.lowerWith_bind, Cslib.OracleComp.mem_supportWith_bind_iff]
    refine ⟨r, WordInterface.mem_support_lowerWith_query
      (WordInterface.net stringOTRoutedNetPort) (Sum.inl (1, OTInput.query)) r b le_rfl, ?_⟩
    rw [Cslib.ProbOracleComp.lowerWith_pure, Cslib.OracleComp.supportWith_pure,
      Set.mem_singleton_iff]
  have hpres := cert.preserve { secParam := 0, replyBound := b, corrupted := ∅ } ((), []) [] _ hmem
  have hgrow := hsteady p0 b []
  change (c0.enc (stringOTRoutedNetPort.reply r ++ [])).length ≤
    (c0.enc []).length + cert.growth { secParam := 0, replyBound := b, corrupted := ∅ } [] at hpres
  rw [List.append_nil] at hpres
  change (f g).length ≤ (c0.enc []).length +
    cert.growth { secParam := p0.secParam, replyBound := b, corrupted := p0.corrupted } [] at hpres
  omega

example : ¬ SteadyAdversaryAdmissible stringOTRoutedNetPort otBitsPort wordStashAdv :=
  not_steady_wordStashAdv

example (C : Finset (Fin 2)) :
    ¬ (stringOTSource otBitsPort).Eligible otBitsPort wordStashAdv ∧
    (stringOTWordExecCutSource otBitsPort).Eligible otBitsPort wordStashAdv ∧
    (compSim (stringOTSimWord scaleLen) wordStashAdv).IsPPT fotFixedLenIdealNetPort otBitsPort ∧
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort otBitsPort
      (fotFixedLen scaleLen).toProtocol (compSim (stringOTSimWord scaleLen) wordStashAdv)
      C wordScaleCtrlEnv ∧
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (fotFixedLen scaleLen).toProtocol (compSim (stringOTSimWord scaleLen) wordStashAdv)
        C wordScaleCtrlEnv κ z) ∧
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (stringOTWordProtocol scaleLen) wordStashAdv C wordScaleCtrlEnv κ z) ∧
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (stringOTProtocol scaleLen) wordStashAdv C wordScaleCtrlEnv κ z) := by
  have hElig : (stringOTWordExecCutSource otBitsPort).Eligible otBitsPort wordStashAdv :=
    ⟨wordStashAdv_isPPT, wordStashAdv_costBounded⟩
  have hT : (stringOTWordExecCutSource otBitsPort).Tests fotFixedLenPartyPort otBitsPort
      wordStashAdv C wordScaleCtrlEnv :=
    ⟨wordScaleCtrlEnv_isPPT, wordScaleCtrlEnv_hasPolyRequestCost⟩
  exact ⟨fun h => not_steady_wordStashAdv h.2, hElig,
    isPPT_compSim_stringOTSimWord_of_cost scaleLen_isPPT wordStashAdv_isPPT
      wordStashAdv_costBounded,
    execCap_fotFixedLen_compSim_of_cost scaleLen_isPPT.polynomiallyBounded wordStashAdv_isPPT
      C wordScaleCtrlEnv_hasPolyRequestCost,
    isPPT_ideal_exec_stringOTWord_execCut scaleLen_isPPT otBitsPort wordStashAdv_isPPT C hT,
    isPPT_real_exec_stringOTWordProtocol_execCut scaleLen_isPPT otBitsPort wordStashAdv_isPPT C hT,
    isPPT_real_exec_stringOTProtocol_execCut scaleLen_isPPT otBitsPort wordStashAdv_isPPT C hT⟩

example (C : Finset (Fin 2)) :
    (stringOTWordExecCutTarget scaleLen otBitsPort).Tests fotFixedLenPartyPort otBitsPort
      (compSim (stringOTSimWord scaleLen) wordStashAdv) C wordScaleCtrlEnv ∧
    Cslib.Crypto.Negligible (fun κ =>
      (Computational.sampled
        (exec (stringOTWordProtocol scaleLen) wordStashAdv C wordScaleCtrlEnv)
        scaleDraw κ).advantage
        (Computational.sampled
          (exec (fotFixedLen scaleLen).toProtocol
            (compSim (stringOTSimWord scaleLen) wordStashAdv) C wordScaleCtrlEnv)
          scaleDraw κ)) ∧
    Cslib.Crypto.Negligible (fun κ =>
      (Computational.sampled
        (exec (stringOTProtocol scaleLen) wordStashAdv C wordScaleCtrlEnv)
        scaleDraw κ).advantage
        (Computational.sampled
          (exec (fotFixedLen scaleLen).toProtocol
            (compSim (stringOTSimWord scaleLen) wordStashAdv) C wordScaleCtrlEnv)
          scaleDraw κ)) := by
  have hElig : (stringOTWordExecCutSource otBitsPort).Eligible otBitsPort wordStashAdv :=
    ⟨wordStashAdv_isPPT, wordStashAdv_costBounded⟩
  have hT : (stringOTWordExecCutSource otBitsPort).Tests fotFixedLenPartyPort otBitsPort
      wordStashAdv C wordScaleCtrlEnv :=
    ⟨wordScaleCtrlEnv_isPPT, wordScaleCtrlEnv_hasPolyRequestCost⟩
  have hw1 := stringOTWordProtocol_execCut_admissible_witness scaleLen_isPPT otBitsPort hElig
  have hw2 := stringOTProtocol_execCut_admissible_witness scaleLen_isPPT otBitsPort hElig
  exact ⟨hw1.carry C wordScaleCtrlEnv hT, hw1.close C wordScaleCtrlEnv hT scaleDraw scaleDraw_isPPT,
    hw2.close C wordScaleCtrlEnv hT scaleDraw scaleDraw_isPPT⟩

example (C : Finset (Fin 2)) :
    (∃ S, (stringOTWordExecCutTarget scaleLen otBitsPort).Tests fotFixedLenPartyPort otBitsPort
        S C wordScaleCtrlEnv ∧
      Cslib.Crypto.Negligible (fun κ =>
        (Computational.sampled
          (exec (stringOTWordProtocol scaleLen) wordStashAdv C wordScaleCtrlEnv)
          scaleDraw κ).advantage
          (Computational.sampled
            (exec (fotFixedLen scaleLen).toProtocol S C wordScaleCtrlEnv) scaleDraw κ))) ∧
    (∃ S, (stringOTWordExecCutTarget scaleLen otBitsPort).Tests fotFixedLenPartyPort otBitsPort
        S C wordScaleCtrlEnv ∧
      Cslib.Crypto.Negligible (fun κ =>
        (Computational.sampled
          (exec (stringOTProtocol scaleLen) wordStashAdv C wordScaleCtrlEnv)
          scaleDraw κ).advantage
          (Computational.sampled
            (exec (fotFixedLen scaleLen).toProtocol S C wordScaleCtrlEnv) scaleDraw κ))) := by
  have hElig : (stringOTWordExecCutSource otBitsPort).Eligible otBitsPort wordStashAdv :=
    ⟨wordStashAdv_isPPT, wordStashAdv_costBounded⟩
  have hT : (stringOTWordExecCutSource otBitsPort).Tests fotFixedLenPartyPort otBitsPort
      wordStashAdv C wordScaleCtrlEnv :=
    ⟨wordScaleCtrlEnv_isPPT, wordScaleCtrlEnv_hasPolyRequestCost⟩
  have ⟨S1, hS1⟩ := stringOTWordProtocol_emulatesOn_execCut_admissible scaleLen_isPPT otBitsPort
    wordStashAdv hElig
  have ⟨S2, hS2⟩ := stringOTProtocol_emulatesOn_execCut_admissible scaleLen_isPPT otBitsPort
    wordStashAdv hElig
  exact ⟨⟨S1, hS1.carry C wordScaleCtrlEnv hT,
      hS1.close C wordScaleCtrlEnv hT scaleDraw scaleDraw_isPPT⟩,
    ⟨S2, hS2.carry C wordScaleCtrlEnv hT,
      hS2.close C wordScaleCtrlEnv hT scaleDraw scaleDraw_isPPT⟩⟩

-- Single-session `#10521` echo-doubling separation: the steady, cost-bounded `otEchoDoubleAdv` and
-- the strict-PPT feedback environment `otFeedbackEnv` pass `stringOTSource`, but
-- `otFeedbackEnv` has no `HasPolyRequestCost` bound (else `AdversaryCap` would hold) and
-- `stringOTWordExecCutSource` rejects the pair.
example (C : Finset (Fin 2)) :
    (stringOTSource otBitsPort).Eligible otBitsPort otEchoDoubleAdv ∧
    (stringOTWordExecCutSource otBitsPort).Eligible otBitsPort otEchoDoubleAdv ∧
    (stringOTSource otBitsPort).Tests fotFixedLenPartyPort otBitsPort
      otEchoDoubleAdv C otFeedbackEnv ∧
    ¬ HasPolyRequestCost fotFixedLenPartyPort otBitsPort otFeedbackEnv ∧
    ¬ Computational.AdversaryCap fotFixedLenPartyPort stringOTRoutedNetPort otBitsPort
      otEchoDoubleAdv C otFeedbackEnv ∧
    ¬ (stringOTWordExecCutSource otBitsPort).Tests fotFixedLenPartyPort otBitsPort
      otEchoDoubleAdv C otFeedbackEnv := by
  have hA : (otEchoDoubleAdv (In := OTInput (List Bool))).IsPPT stringOTRoutedNetPort otBitsPort :=
    ⟨otEchoDoubleAdvCert _⟩
  have hnc : ¬ Computational.AdversaryCap fotFixedLenPartyPort stringOTRoutedNetPort otBitsPort
      otEchoDoubleAdv C otFeedbackEnv :=
    not_adversaryCap_otFeedbackEnv C fun _ _ _ => ⟨PUnit.unit, rfl⟩
  have hncost : ¬ HasPolyRequestCost fotFixedLenPartyPort otBitsPort otFeedbackEnv := fun h =>
    hnc ((hA.liftAdversary (party := fotFixedLenPartyPort)).replyCapOn_of_cost C _ h)
  exact ⟨⟨hA, otEchoDoubleAdv_steady _⟩, ⟨hA, (otEchoDoubleAdv_steady _).requestCostBounded⟩,
    ⟨otFeedbackEnv_isPPT _, trivial⟩, hncost, hnc, fun h => hncost h.2⟩

-- The uncapped `stringOTTarget` admits `compSim (stringOTSimWord len) otEchoDoubleAdv` against
-- `otFeedbackEnv`, while `stringOTWordExecCutTarget` rejects it (`¬ AdversaryCap`).
example (len : ℕ → ℕ) (hlen : ComputableInPolyTime len encUnary encUnary) (C : Finset (Fin 2)) :
    (stringOTTarget (List Bool) (List Bool)).Tests fotFixedLenPartyPort otBitsPort
      (compSim (stringOTSimWord len) otEchoDoubleAdv) C otFeedbackEnv ∧
    ¬ Computational.AdversaryCap fotFixedLenPartyPort fotFixedLenIdealNetPort
      otBitsPort (compSim (stringOTSimWord len) otEchoDoubleAdv) C otFeedbackEnv ∧
    ¬ Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort otBitsPort
      (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) otEchoDoubleAdv) C
      otFeedbackEnv ∧
    ¬ (stringOTWordExecCutTarget len otBitsPort).Tests fotFixedLenPartyPort otBitsPort
      (compSim (stringOTSimWord len) otEchoDoubleAdv) C otFeedbackEnv := by
  have hw := stringOTWordWitness hlen otBitsPort ⟨⟨otEchoDoubleAdvCert _⟩, otEchoDoubleAdv_steady _⟩
  have hnc : ¬ Computational.AdversaryCap fotFixedLenPartyPort fotFixedLenIdealNetPort otBitsPort
      (compSim (stringOTSimWord len) otEchoDoubleAdv) C otFeedbackEnv :=
    not_adversaryCap_otFeedbackEnv C fun _ _ s => ⟨s, by
      simp only [compSim, Machine.comp, otEchoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  exact ⟨hw.carry C otFeedbackEnv ⟨otFeedbackEnv_isPPT _, trivial⟩, hnc, fun h => hnc h.1,
    fun h => hnc ((tests_stringOTWordExecCutTarget_iff hlen.polynomiallyBounded _ _ C _).mp h).2⟩

end CslibFrontierTests.Crypto.UCStringOTWordExecCut

namespace CslibFrontierTests.Crypto.UCPolyTimeOTCompleteness

/-! ## Secure evaluation of polynomial-time functions over oblivious transfer -/

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM

private def width (κ : ℕ) : ℕ := κ + 1

private theorem width_polyTime : ComputableInPolyTime width encUnary encUnary := by
  unfold width
  realize_ppt

/-- Two parties of input width `κ + 1` receive each other's input reversed. -/
private def exchange (p : ℕ × List Bool) : List Bool := p.2.reverse

private theorem exchange_polyTime :
    ComputableInPolyTime exchange (encProd encUnary encBits) encBits := by
  unfold exchange
  realize_ppt

/-- Two parties of input width `κ + 1` both receive the inner product of their inputs. -/
private def innerProduct (p : ℕ × List Bool) : List Bool :=
  List.replicate 2
    ((List.zipWith and (p.2.take (p.1 + 1)) (p.2.drop (p.1 + 1))).count true % 2 == 1)

private theorem innerProduct_polyTime :
    ComputableInPolyTime innerProduct (encProd encUnary encBits) encBits := by
  unfold innerProduct
  realize_ppt

/-- All `n` parties receive the parity and the conjunction of all input bits, and whether more than
`κ` of them are set. -/
private def tally (n : ℕ) (p : ℕ × List Bool) : List Bool :=
  (List.replicate n
    [p.2.count true % 2 == 1, p.2.all _root_.id, decide (p.1 < p.2.count true)]).flatten

private theorem tally_polyTime (n : ℕ) :
    ComputableInPolyTime (tally n) (encProd encUnary encBits) encBits := by
  unfold tally
  realize_ppt

private theorem const_polyTime (c : ℕ) :
    ComputableInPolyTime (fun _ : ℕ => c) encUnary encUnary := .const c

-- Outputs follow the block layout. The last bit of `tally` depends on `κ` as well as on the input.
example :
    polyTimeSFEEval 2 3 (fun u => exchange (2, u)) ![[true, false, false], [true, true, false]] =
      ![[false, true, true], [false, false, true]] ∧
    polyTimeSFEEval 2 1 (fun u => innerProduct (2, u)) ![[true, true, false], [true, false, true]] =
      ![[true], [true]] ∧
    polyTimeSFEEval 3 3 (fun u => tally 3 (1, u)) ![[true, true], [true, false], [true, true]] =
      (fun _ => [true, false, true]) ∧
    polyTimeSFEEval 3 3 (fun u => tally 3 (5, u)) ![[true, true], [true, false], [true, true]] =
      (fun _ => [true, false, false]) := by decide

-- A short output of `F` is padded with `false`, and surplus output is dropped.
example :
    polyTimeSFEEval 2 2 (fun _ => [true, true, true]) ![[], []] = ![[true, true], [true, false]] ∧
    polyTimeSFEEval 2 1 (fun _ => [true, true, true]) ![[], []] = ![[true], [true]] ∧
    polyTimeSFEEval 2 0 (fun _ => [true]) ![[], []] = ![[], []] := by decide

/-! ### Behavior of the ideal functionality -/

private abbrev IdealQ := RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2)

private abbrev IdealR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)

private abbrev Session :=
  ProbOracleComp (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) IdealQ IdealR)

private def ask (i : Fin 2) (x : SFEInput (List Bool)) : Session (Option (SFEOutput (List Bool))) :=
  ProbOracleComp.query (spec := execSpec 2 _ _ IdealQ IdealR) (.inl (i, x))

private def tell (q : SFEBackdoor 2) : Session IdealR :=
  ProbOracleComp.query (spec := execSpec 2 _ _ IdealQ IdealR) (.inr (.inr q))

/-- Both parties submit after party `0` tried a word of the wrong length. Delivery is ignored before
the last input, a second input is ignored, and an abort after delivery to party `0` leaves party `0`
with its output. -/
private def session : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) IdealQ IdealR :=
  fun _ _ => do
    let _ ← ask 0 (.input [true])
    let _ ← ask 0 (.input [true, false])
    let _ ← tell (.deliver 0)
    let early ← ask 0 .query
    let _ ← ask 1 (.input [true, false])
    let _ ← ask 1 (.input [false, false])
    let undelivered ← ask 0 .query
    let _ ← tell (.deliver 0)
    let _ ← tell .abort
    let out₀ ← ask 0 .query
    let out₁ ← ask 1 .query
    pure (early.isNone && undelivered.isNone && match out₀, out₁ with
      | some (.output v), some .aborted => v == [false, true]
      | _, _ => false)

private theorem eval_session (z : List Bool) :
    (exec (fsfePolyTime 2 width width exchange).toProtocol (dummyAdversary 2 _ _) ∅ session
      1 z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.run]
  let M := corruptRouter ∅ ((fsfePolyTime 2 width width exchange).toProtocol 1 ∅)
  let mkSt (s : SFEFamilyState 2) : M.State := s
  let step (i : Fin 2) (x : SFEInput (List Bool)) (s : SFEFamilyState 2) :=
    SFEFamilyState.inputWith width
      (fun κ => polyTimeSFEEval 2 (width κ) fun u => exchange (κ, u)) i x s
  have hinit : M.init = pure (mkSt { secParam := 1 }) := rfl
  have hp (i x) (s : SFEFamilyState 2) :
      (M.handle (.inl (i, x))).run (mkSt s) = pure ((step i x s).1, mkSt (step i x s).2) := by
    dsimp only [M]
    rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]
    exact ProbOracleComp.sample_pure _
  have hb (q : SFEBackdoor 2) (s : SFEFamilyState 2) :
      (M.handle (.inr (.inr q))).run (mkSt s) =
        pure (Sum.inr (SFEFamilyState.backdoor q s).1,
          mkSt (SFEFamilyState.backdoor q s).2) := rfl
  have hlink : M.link (session 1 z) = pure true := by
    simp only [Machine.link, hinit, ProbOracleComp.sample_pure, pure_bind, session, ask, tell,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, hp, hb, map_pure]
    exact congrArg pure (by decide)
  change (Machine.closeProgram (M.link (session 1 z))).eval = PMF.pure true
  rw [hlink, Machine.closeProgram_pure, ProbComp.eval_pure]

-- The same session against a compiled uniform circuit family has the same output law.
example : ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * width κ) (2 * width κ),
    ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
    ∀ z, (exec (fsfeCircuitFamily 2 width width C).toProtocol (dummyAdversary 2 _ _) ∅ session
      1 z).eval = PMF.pure true :=
  have ⟨C, hcode, _, hexec⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2 width_polyTime
    width_polyTime exchange_polyTime
  ⟨C, hcode, fun z => (hexec _ _ _ _ z).trans (eval_session z)⟩

-- A wrong-length input changes nothing, for any evaluation function and state.
example {n : ℕ} (eval : ℕ → (Fin n → List Bool) → Fin n → List Bool) (i : Fin n)
    (s : SFEFamilyState n) :
    SFEFamilyState.inputWith width eval i (.input []) s = (none, s) := by
  simp [width]

/-! ### The two functionalities differ on unreachable states -/

private def notCircuit : Circuit Boolean.signature (1 * 1) (1 * 1) := Circuit.oneGate .not _root_.id

private theorem notCircuit_eval : ∀ x j, notCircuit.eval Boolean.interpretation x j =
    ((List.ofFn x).map not).getD j.val false := by decide

-- On inputs of the declared width the two evaluations agree, and executions agree for every `κ`.
example (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Unit Unit)
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 1)
      (SFEBackdoorReply 1) Unit Unit) (Cset : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    (∀ b, circuitFamilyEval 1 1 1 notCircuit ![[b]] 0 =
      polyTimeSFEEval 1 1 (List.map not) ![[b]] 0) ∧
    (exec (fsfeCircuitFamily 1 (fun _ => 1) (fun _ => 1) fun _ => notCircuit).toProtocol
      A Cset Z κ z).eval =
      (exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) fun p => p.2.map not).toProtocol
        A Cset Z κ z).eval :=
  ⟨fun _ => circuitFamilyEval_eq_polyTimeSFEEval notCircuit_eval (by simp) 0,
    eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ notCircuit_eval A Cset Z z⟩

-- Fixed-`κ` agreement suffices even when circuits at `κ' ≠ κ` differ from `F`.
example (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Unit Unit)
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 1)
      (SFEBackdoorReply 1) Unit Unit) (Cset : Finset (Fin 1)) (z : List Bool) :
    let Cdiff : (κ : ℕ) → Circuit Boolean.signature (1 * 1) (1 * 1) :=
      fun κ => if κ = 0 then notCircuit else Circuit.id Boolean.signature 1
    (Cdiff 1).eval Boolean.interpretation (fun _ => false) 0 ≠ true ∧
    (exec (fsfeCircuitFamily 1 (fun _ => 1) (fun _ => 1) Cdiff).toProtocol
      A Cset Z 0 z).eval =
      (exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) fun p => p.2.map not).toProtocol
        A Cset Z 0 z).eval :=
  ⟨by decide, eval_exec_fsfeCircuitFamily_eq_fsfePolyTime 0 notCircuit_eval A Cset Z z⟩

-- `SFEFamilyState.Valid` is preserved by `inputWith` and `backdoor`, and `inputWith_congr`
-- requires agreement only at the valid state's `κ` and width `wIn κ`.
example :
    let s0 : SFEFamilyState 1 := { secParam := 2 }
    let s1 := (SFEFamilyState.inputWith (fun κ => κ + 1) (fun _ x _ => x 0) 0
      (.input [true, false, true]) s0).2
    let s2 := (SFEFamilyState.backdoor .abort s1).2
    s2.Valid (fun κ => κ + 1) 2 ∧
    SFEFamilyState.inputWith (fun κ => κ + 1)
        (fun κ x i => if κ = 2 then x i else []) 0 .query s2 =
      SFEFamilyState.inputWith (fun κ => κ + 1) (fun _ x i => x i) 0 .query s2 := by
  intro s0 s1 s2
  have hv0 : s0.Valid (fun κ => κ + 1) 2 := ⟨rfl, fun _ _ h => nomatch h⟩
  have hv2 : s2.Valid (fun κ => κ + 1) 2 := (hv0.inputWith _ 0 _).backdoor .abort
  exact ⟨hv2,
    SFEFamilyState.inputWith_congr (fun _ _ _ => by simp only [↓reduceIte]) 0 .query hv2⟩

-- If a two-bit input is planted in the state, the party steps disagree. Equality of executions
-- therefore cannot be strengthened to equality of the functionalities.
example :
    let s : SFEFamilyState 1 := ⟨0, ⟨fun _ => some [true, true], fun _ => true, false⟩⟩
    SFEFamilyState.input (fun _ => 1) (fun _ => 1) (fun _ => notCircuit) 0 .query s =
      (some (.output [true]), s) ∧
    SFEFamilyState.inputWith (fun _ => 1) (fun _ => polyTimeSFEEval 1 1 (List.map not)) 0 .query s =
      (some (.output [false]), s) := by
  have hC : circuitFamilyEval 1 1 1 notCircuit (fun _ => [true, true]) 0 = [true] := by decide
  have hF : polyTimeSFEEval 1 1 (List.map not) (fun _ => [true, true]) 0 = [false] := by decide
  simp [SFEFamilyState.input, SFEState.partyOutput, SFEState.eval?, hC, hF]

/-! ### Strict PPT -/

example (i : Fin 2) : ComputableInPolyTime (fun p : ℕ × (Fin 2 → List Bool) =>
    polyTimeSFEEval 2 (width p.1) (fun u => exchange (p.1, u)) p.2 i)
    (encProd encUnary (encFinFn 2 encBits)) encBits :=
  computable_polyTimeSFEEval width_polyTime exchange_polyTime i

-- The party step is polynomial time for other evaluation functions, here with outputs reversed,
-- and yields a uniform strict-PPT `IdealFunctionality`.
example : ComputableInPolyTime (fun p : (Fin 2 × SFEInput (List Bool)) × SFEFamilyState 2 =>
    SFEFamilyState.inputWith width
      (fun κ x i => (polyTimeSFEEval 2 (width κ) (fun u => exchange (κ, u)) x i).reverse)
      p.1.1 p.1.2 p.2)
    (encProd (sfeFamilyPartyPort 2).query (encSFEFamilyState 2))
    (encProd (sfeFamilyPartyPort 2).reply (encSFEFamilyState 2)) ∧
  IdealFunctionality.IsPPT
    { State := SFEFamilyState 2
      init := fun κ _ => pure { secParam := κ }
      onInput := fun i x s => pure (SFEFamilyState.inputWith width
        (fun κ x i => (polyTimeSFEEval 2 (width κ) (fun u => exchange (κ, u)) x i).reverse)
        i x s)
      onBackdoor := fun q s => pure (SFEFamilyState.backdoor q s) }
    (sfeFamilyPartyPort 2) (sfeBackPort 2) := by
  have heval : ∀ i, ComputableInPolyTime (fun p : ℕ × (Fin 2 → List Bool) =>
      (polyTimeSFEEval 2 (width p.1) (fun u => exchange (p.1, u)) p.2 i).reverse)
      (encProd encUnary (encFinFn 2 encBits)) encBits := fun i => by
    have _ := computable_polyTimeSFEEval width_polyTime exchange_polyTime i
    realize_ppt
  exact ⟨SFEFamilyState.computable_inputWith 2
      (ComputableInPolyTime.unary_to_binary.comp width_polyTime) heval,
    SFEFamilyState.isPPT_of_inputWith 2
      (ComputableInPolyTime.unary_to_binary.comp width_polyTime) heval⟩

example : (fsfePolyTime 2 width (fun _ => 1) innerProduct).IsPPT (sfeFamilyPartyPort 2)
    (sfeBackPort 2) :=
  fsfePolyTime_isPPT 2 (ComputableInPolyTime.unary_to_binary.comp width_polyTime)
    (const_polyTime 1) innerProduct_polyTime

/-! ### Protocols for concrete polynomial-time functions -/

/-- Party `i` submits a `κ + 1`-bit input and polls once. -/
private def pollEnv (n : ℕ) (i : Fin n) {Q R : Type} :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl (i, .input (List.replicate (κ + 1) true)))
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (i, .query))
  pure o.isSome

private theorem pollEnv_input_polyTime (n : ℕ) [NeZero n] (i : Fin n) :
    ComputableInPolyTime (fun κ : ℕ => (sfeFamilyPartyPort n).query
      (i, .input (List.replicate (κ + 1) true))) encUnary encBits :=
  ((ComputableInPolyTime.const (encOut := encFinEnum (Fin n)) i).prod
    (((ComputableInPolyTime.optionSome encBits).comp width_polyTime.encoding_comp).of_enc_eq
      (encD := sfeFamilyInputPort.query)
      (g := fun κ : ℕ => .input (List.replicate (κ + 1) true)) fun _ => rfl)).encoding_comp

private theorem pollEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type} (ctl : WordPort Q R) :
    (pollEnv n i).IsPPT (sfeFamilyPartyPort n) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hκ : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary := by fun_prop
  have hsubmit := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    ((pollEnv_input_polyTime n i).comp hκ) hlim
  have hpoll := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (i, .query))) hlim
  have _ := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hsubmit.seq (hpoll.bind_with
    (second := fun _ u => pure ((sfeFamilyPartyPort n).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn)).congr fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [pollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.elim_inl]
      rfl

private theorem pollEnv_hasPolyRequestCost (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (ctl : WordPort Q R) : HasPolyRequestCost (sfeFamilyPartyPort n) ctl (pollEnv n i) := by
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => (sfeFamilyPartyPort n).query
      (i, .input (List.replicate (p.1 + 1) true))) (encProd encUnary encBits) encBits :=
    (pollEnv_input_polyTime n i).comp (.fst encUnary encBits)
  exact ⟨fun p => ((sfeFamilyPartyPort n).query
      (i, .input (List.replicate (p.1 + 1) true))).length + 1 +
      ((((sfeFamilyPartyPort n).query (i, .query)).length + 1) + 0),
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

-- Two-party inner product over bit OT alone: the circuits and the simulator are fixed before the
-- corruption set, the polling environment is admitted, and the real execution is strict PPT.
example : ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * width κ) (2 * 1),
    (maliciousGMW2CircuitFamilyProtocolOfBitOT width (fun _ => 1) C).IsPPT (sfeFamilyPartyPort 2)
      maliciousGMW2CircuitFamilyOfBitOTCompNetPort ∧
    ∀ Cset : Finset (Fin 2),
      Computational.Close
        (exec (maliciousGMW2CircuitFamilyProtocolOfBitOT width (fun _ => 1) C)
          (dummyAdversary 2 _ _) Cset (pollEnv 2 1))
        (exec (fsfePolyTime 2 width (fun _ => 1) innerProduct).toProtocol
          (maliciousGMW2CircuitFamilyDummySimOfBitOT width (fun _ => 1) C) Cset (pollEnv 2 1)) ∧
      IsPPT encBool (fun κ z =>
        exec (maliciousGMW2CircuitFamilyProtocolOfBitOT width (fun _ => 1) C)
          (dummyAdversary 2 _ _) Cset (pollEnv 2 1) κ z) := by
  obtain ⟨C, -, hπ, -, hdummy, h⟩ :=
    exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier width_polyTime
      (const_polyTime 1) innerProduct_polyTime
  have hZ := And.intro (pollEnv_isPPT 2 1 maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
    (pollEnv_hasPolyRequestCost 2 1 maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
  exact ⟨C, hπ, fun Cset => ⟨hdummy.close Cset _ hZ, (((h _).2 _
    maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy).2 Cset _ hZ).1⟩⟩

-- The negligible error and the concrete witness of the two-party theorem for `exchange`, whose
-- output width grows with `κ`, over the trivial control port.
example : ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * width κ) (2 * width κ),
    Negligible (fun κ => maliciousGMW2CircuitFamilyOfBitOTErr width width C κ (κ ^ 3 + 7)) ∧
    Computational.ConcreteWitness
      (maliciousGMW2CircuitFamilyOfBitOTCallSource maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
      (maliciousGMWCircuitFamilyCallTarget 2 maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT width width C)
      (fsfePolyTime 2 width width exchange).toProtocol (dummyAdversary 2 _ _)
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT width width C) (dummyAdversary 2 _ _))
      (fun _ q => q) (maliciousGMW2CircuitFamilyOfBitOTErr width width C) := by
  obtain ⟨C, -, -, herr, -, h⟩ :=
    exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier width_polyTime
      width_polyTime exchange_polyTime
  exact ⟨C, herr _ (by fun_prop), ((h _).2 _
    maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy).1⟩

-- Three-party `tally` over bit OT with implicit broadcast, for every corruption set (including
-- `{2}`, which is not downward closed).
example : ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * width κ) (3 * 3),
    ∀ Cset : Finset (Fin 3),
      Computational.Close
        (exec (maliciousGMWCircuitFamilyProtocolOfBitOT 3 width (fun _ => 3) C)
          (dummyAdversary 3 _ _) Cset (pollEnv 3 0))
        (exec (fsfePolyTime 3 width (fun _ => 3) (tally 3)).toProtocol
          (maliciousGMWCircuitFamilySimOfBitOT 3 width (fun _ => 3) C) Cset (pollEnv 3 0)) ∧
      IsPPT encBool (fun κ z =>
        exec (maliciousGMWCircuitFamilyProtocolOfBitOT 3 width (fun _ => 3) C)
          (dummyAdversary 3 _ _) Cset (pollEnv 3 0) κ z) := by
  obtain ⟨C, -, -, -, hdummy, h⟩ :=
    exists_maliciousGMWOfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier 3 width_polyTime
      (const_polyTime 3) (tally_polyTime 3)
  have hZ := And.intro (pollEnv_isPPT 3 0 (maliciousGMWCircuitFamilyOfBitOTRealNetPort 3))
    (pollEnv_hasPolyRequestCost 3 0 (maliciousGMWCircuitFamilyOfBitOTRealNetPort 3))
  exact ⟨C, fun Cset => ⟨hdummy.close Cset _ hZ, (((h _).2 _
    (maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy 3)).2 Cset _ hZ).1⟩⟩

-- Over ideal authenticated GMW the real and ideal output laws are equal for every environment, and
-- the protocol realizes `tally` without restrictions on adversaries. One party is allowed.
example (n : ℕ) [NeZero n] {Q R : Type} (ctl : WordPort Q R) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * width κ) (n * 3),
      let π := maliciousGMWCircuitFamilyProtocol n width (fun _ => 3) C
      let F := fsfePolyTime n width (fun _ => 3) (tally n)
      Computational.Realizes π F (sfeFamilyPartyPort n) ctl (gmwAuthComposeNetPort n)
        (sfeBackPort n) ∧
      Computational.BoundedEmulation (sfeFamilyPartyPort n) ctl (gmwAuthComposeNetPort n)
        (sfeBackPort n) π F.toProtocol ∧
      ∀ A Cset (Z : Environment n _ _ Q R) κ z, (exec π A Cset Z κ z).eval =
        (exec F.toProtocol (compSim (maliciousGMWCircuitFamilySim n width (fun _ => 3) C) A)
          Cset Z κ z).eval := by
  obtain ⟨C, -, hexec, h⟩ := exists_maliciousGMW_boundedEmulation_fsfePolyTime n width_polyTime
    (const_polyTime 3) (tally_polyTime n)
  exact ⟨C, (h ctl).2.1, (h ctl).1, hexec⟩

/-! ### Explicit broadcast and the two implicit-broadcast commitment hybrids -/

-- Explicit broadcast: the dummy witness carries the polling test into the actual function's
-- execution cut, and the same compiled circuit gives both untruncated strict-PPT laws.
example : ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * width κ) (3 * 3),
    let π := maliciousGMWCircuitFamilyProtocolOfBC 3 width (fun _ => 3) C
    let D := maliciousGMWCircuitFamilySimOfBC 3 width (fun _ => 3) C
    let ideal := (fsfePolyTime 3 width (fun _ => 3) (tally 3)).toProtocol
    ∀ Cset : Finset (Fin 3),
      Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3)
        (maliciousGMWCircuitFamilyOfBCRealNetPort 3) ideal D Cset (pollEnv 3 0) ∧
      Computational.Close (exec π (dummyAdversary 3 _ _) Cset (pollEnv 3 0))
        (exec ideal D Cset (pollEnv 3 0)) ∧
      IsPPT encBool (fun κ z => exec π (dummyAdversary 3 _ _) Cset (pollEnv 3 0) κ z) ∧
      IsPPT encBool (fun κ z => exec ideal (compSim D (dummyAdversary 3 _ _)) Cset
        (pollEnv 3 0) κ z) := by
  obtain ⟨C, -, -, hd, h⟩ := exists_maliciousGMWOfBC_emulatesOn_fsfePolyTime_of_syncBarrier
    3 width_polyTime (const_polyTime 3) (tally_polyTime 3)
  let net := maliciousGMWCircuitFamilyOfBCRealNetPort 3
  have hz := And.intro (pollEnv_isPPT 3 0 net) (pollEnv_hasPolyRequestCost 3 0 net)
  obtain ⟨-, -, closed⟩ := h net
  exact ⟨C, fun Cset => ⟨(hd.carry Cset _ hz).2, hd.close Cset _ hz,
    closed _ (maliciousGMWCircuitFamilyOfBCSource_eligible_dummy 3) Cset _ hz⟩⟩

-- Pairwise commitments, implicit broadcast: input and output widths both scale, and the
-- uncapped theorem does not assume a request-cost bound on the environment.
example {Q R : Type} (ctl : WordPort Q R) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * width κ) (2 * width κ),
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMWCircuitFamilyOfHCom2Source 2 ctl) (maliciousGMWCircuitFamilyTarget 2 Q R)
        (maliciousGMWCircuitFamilyProtocolOfHCom2 2 width width C)
        (fsfePolyTime 2 width width exchange).toProtocol := by
  obtain ⟨C, -, -, -, h⟩ := exists_maliciousGMWOfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier
    2 width_polyTime width_polyTime exchange_polyTime
  exact ⟨C, (h ctl).1⟩

-- Pairwise commitments and bit OT, implicit broadcast: exercise the call-bounded branch even
-- for a corruption set that is not downward closed. A poll makes exactly two calls.
example : ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * width κ) (3 * 3),
    let net := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3
    let ideal := (fsfePolyTime 3 width (fun _ => 3) (tally 3)).toProtocol
    ∃ S, Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3) net ideal S {2}
      (pollEnv 3 1) ∧
      Computational.Close (exec (maliciousGMWCircuitFamilyProtocolOfHCom2OT 3 width (fun _ => 3) C)
        (dummyAdversary 3 _ _) {2} (pollEnv 3 1)) (exec ideal S {2} (pollEnv 3 1)) := by
  obtain ⟨C, -, -, -, h⟩ := exists_maliciousGMWOfHCom2OT_emulatesOn_fsfePolyTime_of_syncBarrier
    3 width_polyTime (const_polyTime 3) (tally_polyTime 3)
  let net := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3
  obtain ⟨-, em, -⟩ := h net
  obtain ⟨S, w⟩ := em _ (maliciousGMWCircuitFamilyOfHCom2OTSource_eligible_dummy 3)
  have hz : (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource 3 net).Tests
      (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _) {2} (pollEnv 3 1) := by
    refine ⟨pollEnv_isPPT 3 1 net, .inr ⟨Polynomial.C 2, ?_⟩, pollEnv_hasPolyRequestCost 3 1 net⟩
    intro κ z
    rw [absorbAdversary_dummy, Polynomial.eval_C]
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  exact ⟨C, S, (w.carry {2} _ hz).2, w.close {2} _ hz⟩

open CslibFrontierTests.Crypto.UCDynStringOTExecCut (otBitsPort)

-- Two calls suffice for a separation: the environment echoes the first answer twice. Its
-- lowered version reads only a bounded prefix, but total request cost quantifies over *all*
-- answers, not only replies reachable from the chosen adversary.
private def doubleEcho : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (List Bool) (List Bool) := fun _ _ => do
  let w ← ProbOracleComp.query (spec := execSpec 3 _ _ (List Bool) (List Bool)) (.inr [true])
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (List Bool) (List Bool)) (.inr (w ++ w))
  pure true

example (A) (Cset : Finset (Fin 3)) :
    (maliciousGMWCircuitFamilyOfBCSource 3 otBitsPort).Tests (sfeFamilyPartyPort 3) otBitsPort
      A Cset doubleEcho ∧
    ¬ (maliciousGMWCircuitFamilyOfBCExecCutSource 3 otBitsPort).Tests (sfeFamilyPartyPort 3)
      otBitsPort A Cset doubleEcho := by
  constructor
  · refine ⟨?_, trivial⟩
    let iE := WordInterface.exec (sfeFamilyPartyPort 3) otBitsPort
    have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
    have first := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (.const [true]) hlim
    have hw := ComputableInPolyTime.snd encEnvParam encBits
    have second := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hw.bitsAppend hw)
      (hlim.comp (.fst encEnvParam encBits))
    refine ((first.bind_with (second := fun e w => List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inr (), w ++ w)) second).map (.const true)).congr fun e _ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [doubleEcho, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inr, Sum.elim_inr, map_eq_bind_pure_comp, bind_assoc]
    rfl
  · rintro ⟨-, B, -, hb⟩
    have h := (OracleComp.IsCostBounded.liftBind_iff.mp (hb 0 [])).2
      (List.replicate (B (0, [])) true)
    have hlen := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    change (List.replicate (B (0, [])) true ++ List.replicate (B (0, [])) true).length + 1 ≤
      B (0, []) - 2 at hlen
    simp only [List.length_append, List.length_replicate] at hlen
    omega

end CslibFrontierTests.Crypto.UCPolyTimeOTCompleteness
