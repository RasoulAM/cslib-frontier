/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynExecCut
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

/-- Stateless echo-doubling adversary making zero network queries and returning `w ++ w`. -/
def otEchoDoubleAdv :
    ExecAdversary 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ ℕ) DynStringOTCompNetR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

theorem otEchoDoubleAdv_eligible :
    (dynStringOTExecCutSource Decoder.nat otBitsPort).Eligible otBitsPort otEchoDoubleAdv := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  refine ⟨⟨{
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
      exact le_rfl }⟩, ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

/-- `(κ + 1)`-round reply-feedback environment starting from `[true]`. -/
def otFeedbackEnv :
    Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

theorem otFeedbackEnv_isPPT :
    otFeedbackEnv.IsPPT (dynStringOTPartyPort Decoder.nat) otBitsPort := by
  let iE := WordInterface.exec (dynStringOTPartyPort Decoder.nat) otBitsPort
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

theorem otFeedbackEnv_polyBounded : otFeedbackEnv.PolyBounded (Polynomial.X + 1) := fun κ _ => by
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

theorem not_adversaryCap_otFeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (dynStringOTPartyPort Decoder.nat) net otBitsPort S C
      otFeedbackEnv := by
  have hpow : ∀ (κ L k : ℕ), 0 < k → ∀ w s,
      RepliesFitOn (liftAdversary (S κ C))
        (WordInterface.exec (dynStringOTPartyPort Decoder.nat) net)
        (WordInterface.exec (dynStringOTPartyPort Decoder.nat) otBitsPort) 0 L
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

theorem absorbAdversary_otEchoDouble_otFeedback (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    absorbAdversary C otEchoDoubleAdv otFeedbackEnv κ z = pure true := by
  let L := liftAdversary (n := 2) (In := SubSessionInput ℕ (OTInput (List Bool)))
    (Out := OTOutput (List Bool)) (otEchoDoubleAdv κ C)
  have hiter : ∀ k w (s : L.State), L.runFrom
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
          (List Bool) (List Bool)) (.inr u)) w >>= fun _ => pure true) s =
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
    otFeedbackEnv.IsPPT dP otBitsPort ∧ otFeedbackEnv.PolyBounded (Polynomial.X + 1) ∧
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
  refine ⟨hA, otFeedbackEnv_isPPT, otFeedbackEnv_polyBounded, hncA, hnc₁, hnc₂,
    fun h => hrej₁ (w₁.carry C otFeedbackEnv h), hrej₁, hrej₂,
    fun ⟨w⟩ => hrej₁ (w.carry C otFeedbackEnv ⟨otFeedbackEnv_isPPT, rfl⟩),
    fun ⟨w⟩ => hrej₂ (w.carry C otFeedbackEnv ⟨otFeedbackEnv_isPPT, rfl⟩),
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
        (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) := fun _ _ => do
  let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨[], []⟩⟩))
  let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
  let _ ← ProbOracleComp.query (.inr (.inr (.sub 0 (.inr .deliver))))
  let _ ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
  pure true

def otDeliverMultiEnv :
    Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (SubSessionBackdoor ℕ OTBackdoor))
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) := fun _ _ => do
  let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨[], []⟩⟩))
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
      let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨[], []⟩⟩))
      let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
      let _ ← ProbOracleComp.query (.inr q₃)
      let _ ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
      pure true))
    (hsteps : ∀ κ, ∃ (s₀ s₁ s₂ s₃ s₄ : (F κ ∅).State) (r₁ r₂ r₃ : _),
      s₀ ∈ (F κ ∅).init.eval.support ∧
      ((corruptRouter ∅ (F κ ∅)).handle (.inl (0, ⟨0, .send ⟨[], []⟩⟩))).run s₀ = pure (r₁, s₁) ∧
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

private theorem testFitOTMessages_empty (n : ℕ) :
    fitOTMessages n ⟨[], []⟩ =
      ⟨List.replicate n false, List.replicate n false⟩ := by
  have h0 : List.ofFn (Cslib.BitString.ofList n []) = List.replicate n false :=
    List.ext_getElem (by simp) fun i hi _ => by simp [Cslib.BitString.ofList]
  simp [fitOTMessages, h0]

-- Sharpness: at super-exponential `len κ = 2 ^ 2 ^ κ`, `Computational.ProtocolCap` FAILS on
-- `composeDynWord (dynStringOTForward ℕ) (fotFixedLen superExp).toProtocol`, confirming that
-- `Cslib.PolynomiallyBounded len` in `execCap_dynStringOTIdeal_of_cost` cannot be dropped.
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
      fotFixedLen, fotFixedLenInput, testFitOTMessages_empty, StateT.run,
      ProbOracleComp.sample_pure, List.lookup, Cslib.ForMathlib.List.upsertAssoc, st₁, msg]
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
-- `Cslib.PolynomiallyBounded len` in `execCap_dynStringOTMultiIdeal_of_cost` cannot be dropped.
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
      lazySessionStep, fotFixedLenInput, testFitOTMessages_empty, StateT.run,
      ProbOracleComp.sample_pure, st₁, msg]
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
