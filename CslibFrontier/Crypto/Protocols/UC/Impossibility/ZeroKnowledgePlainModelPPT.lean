/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgeComputational
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgePlainModel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.EchoSeparation
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.RealizePPT

/-!
# Impossibility of plain-model UC zero knowledge for hard relations

`PlainZKProtocol.not_emulatesOn_fzk` is the impossibility statement for message-passing protocols.
A strict-PPT protocol without setup whose honest runs are accepted with non-negligible probability
does not UC-emulate `fzk R` in the computational model, provided that finding witnesses is hard for
uniform strict-PPT algorithms.

## Scope

* Messages come from a fixed finite alphabet, and the number of rounds is any polynomial-time
  computable function of the security parameter. Longer messages have to be sent symbol by symbol.
  For arbitrary message types and schedules use `negligible_zkSplitGame_of_emulatesOn`, where the
  schedule is assumed efficient.
* Emulation is `Computational.EmulatesOn` from `zkCostSource` to `Computational.Profile.all`
  (which strictly implies `Computational.Profile.execCut` via `Computational.EmulatesOn.mono`).
  Environments have a polynomial-time computable request cost, and no reply-cap restriction is
  needed on the target profile. No condition mentions a number of calls.
* Hardness is the hypothesis `WitnessHard`. It cannot hold for a relation that is decided by finite
  search, and the closed example at the end of this file both constructs an `EmulatesOn` witness on
  `zkCostSource → Profile.all` for a complete finite protocol and applies the theorem to refute
  hardness for that relation.

## Main definitions

* `Cslib.Crypto.Protocols.UC.zkCostSource`: the source profile.

## Main results

* `Cslib.Crypto.Protocols.UC.isEfficient_relay`: carrying messages is an efficient schedule.
* `Cslib.Crypto.Protocols.UC.PlainZKProtocol.not_emulatesOn_fzk`: the impossibility theorem.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the
  corresponding impossibility argument for commitments.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open PlainZKProtocol (relay)

variable {W X Msg : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}

/-! ### The relay schedule is efficient -/

/-- The message in a reply of the raw network port, if any. -/
private def pendingMsg : Option (ZKOutput X) ⊕ Option Msg → Option Msg
  | .inr (some m) => some m
  | _ => none

private abbrev relaySpec (X W Msg : Type) :=
  zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg) ⊕ₒ
    zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg)

/-- One round of `relay`; the state records whether the run is still going. -/
private def relayStep (X W Msg : Type) (alive : Bool) : ProbOracleComp (relaySpec X W Msg) Bool :=
  if alive then
    ProbOracleComp.query (spec := relaySpec X W Msg) (.inl (.inr (.inr .readToVerifier))) >>=
      fun r => (pendingMsg r).elim (pure false) fun m =>
    ProbOracleComp.query (spec := relaySpec X W Msg) (.inr (.inr (.inr (.deliverToVerifier m)))) >>=
      fun _ =>
    ProbOracleComp.query (spec := relaySpec X W Msg) (.inr (.inr (.inr .readToProver))) >>=
      fun r => (pendingMsg r).elim (pure false) fun c =>
    ProbOracleComp.query (spec := relaySpec X W Msg) (.inl (.inr (.inr (.deliverToProver c)))) >>=
      fun _ => pure true
  else pure false

private theorem iterate_relayStep_false (T : ℕ) :
    OracleComp.iterate T (relayStep X W Msg) false = pure false := by
  induction T with
  | zero => rfl
  | succ T ih => rw [OracleComp.iterate_succ, ih, pure_bind]; rfl

private theorem relay_eq_iterate (T : ℕ) :
    relay X W Msg T = OracleComp.iterate T (relayStep X W Msg) true >>= fun _ => pure ⟨⟩ := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hdead : (pure ⟨⟩ : ProbOracleComp (relaySpec X W Msg) PUnit) = pure false >>= fun alive =>
        OracleComp.iterate T (relayStep X W Msg) alive >>= fun _ => pure ⟨⟩ := by
      rw [pure_bind, iterate_relayStep_false, pure_bind]
    rw [OracleComp.iterate_succ_bind, relay]
    simp only [relayStep, ite_true, bind_assoc]
    refine bind_congr fun | .inl _ | .inr none => hdead | .inr (some m) => ?_
    simp only [pendingMsg, Option.elim, bind_assoc]
    refine bind_congr fun _ => bind_congr fun | .inl _ | .inr none => hdead | .inr (some c) => ?_
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun _ => ih

section Relay

variable [Finite Msg] (decX : Decoder encX) (decW : Decoder encW)
  (net : WordPort (PlainZKNetQ Msg) (Option Msg))

/-- `pendingMsg` on reply words. -/
private def pendingWord (w : List Bool) : Option Msg :=
  if w.headD false then net.replyDecoder.decode w.tail else none

omit [Finite Msg] in
private theorem pendingWord_reply (r : Option (ZKOutput X) ⊕ Option Msg) :
    pendingWord net ((WordPort.sum (zkPartyPort decX decW) net).reply r) = pendingMsg r := by
  rcases r with r | r
  · rfl
  · refine (net.replyDecoder.decode_enc r).trans ?_
    cases r <;> rfl

private theorem computable_pendingWord :
    ComputableInPolyTime (pendingWord net) encBits (encSilentOption (encFinite Msg)) := by
  have h : ComputableInPolyTime (fun w : List Bool => net.replyDecoder.decode w.tail) encBits
      (encSilentOption (encFinite Msg)) :=
    ((ComputableInPolyTime.of_finite (encIn := net.reply)
      (encOut := encSilentOption (encFinite Msg)) fun o : Option Msg => o).comp
      net.replyDecoder.computableInPolyTime).comp (by realize_ppt)
  unfold pendingWord
  realize_ppt

/-- Read a pending message and continue with it. -/
private theorem isOraclePPTOn_readPending {ι α : Type} {E : ι → Type} (I : WordInterface E)
    {ea : α ↪ List Bool} {lim : α → ℕ} (hlim : ComputableInPolyTime lim ea encUnary) (q : ι)
    (pend : E q → Option Msg) (hpend : ∀ r, pendingWord net (I.reply q r) = pend r)
    {k : α → Msg → ProbOracleComp E Bool}
    (hk : IsOraclePPTOn (encProd ea (encFinite Msg)) encBool fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea encBool fun a => ProbOracleComp.lowerWith I (lim a)
      (ProbOracleComp.query q >>= fun r => (pend r).elim (pure false) (k a)) := by
  refine (I.isOraclePPTOn_lowerWith_queryBind (lim := lim) (q := fun _ => q)
    (k := fun a w => (pendingWord net w).elim (pure false) (k a)) (.const _) (.const _) hlim
    (I.isOraclePPTOn_lowerWith_optionCases (encFinite Msg)
      (hs := fun p m => k p.1 m) ((computable_pendingWord net).comp (.snd _ _))
      (hk.preprocess (prepare := fun p : (α × List Bool) × Msg => (p.1.1, p.2)) (by realize_ppt))
      (I.isOraclePPTOn_lowerWith_pure (.const false)))).of_eq fun a => ?_
  exact congrArg _ (bind_congr fun r => congrArg (Option.elim · (pure false) (k a)) (hpend r))

private theorem isOraclePPTOn_relayStep :
    IsOraclePPTOn (encProd encEnvParam encBool) encBool fun p : EnvParam × Bool =>
      ProbOracleComp.lowerWith
        ((zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)) p.1.replyBound
        (relayStep X W Msg p.2) := by
  let I := (zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)
  let port := WordPort.sum (zkPartyPort decX decW) net
  have hdeliver {α : Type} {ea : α ↪ List Bool} (f : Msg → PlainZKNetQ Msg) {g : α → Msg}
      (hg : ComputableInPolyTime g ea (encFinite Msg)) :
      ComputableInPolyTime (fun a => port.query (.inr (f (g a)))) ea encBits :=
    (ComputableInPolyTime.of_finite (encIn := encFinite Msg) (encOut := encBits)
      fun m => port.query (.inr (f m))).comp hg
  refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (.const false))
  refine isOraclePPTOn_readPending net I (by realize_ppt) (.inl (.inr (.inr .readToVerifier)))
    pendingMsg (pendingWord_reply decX decW net) ?_
  refine I.isOraclePPTOn_lowerWith_queryIgnore
    (q := fun p : (EnvParam × Bool) × Msg => .inr (.inr (.inr (.deliverToVerifier p.2))))
    (.const (I.channel (.inr (.inr (.inr .readToProver)))))
    (hdeliver .deliverToVerifier (.snd _ _)) (by realize_ppt) ?_
  refine isOraclePPTOn_readPending net I (by realize_ppt) (.inr (.inr (.inr .readToProver)))
    pendingMsg (pendingWord_reply decX decW net) ?_
  exact I.isOraclePPTOn_lowerWith_queryIgnore
    (q := fun p : ((EnvParam × Bool) × Msg) × Msg => .inl (.inr (.inr (.deliverToProver p.2))))
    (.const (I.channel (.inl (.inr (.inr .readToVerifier)))))
    (hdeliver .deliverToProver (.snd _ _)) (by realize_ppt)
    (I.isOraclePPTOn_lowerWith_pure (.const true))

/-- The cost of `relay` is linear in the number of rounds when messages come from a finite
alphabet. -/
private theorem exists_cost_relay :
    ∃ L : ℕ, ∀ T, OracleComp.IsCostBounded
      ((zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)).requestCost
      (relay X W Msg T) (T * L) := by
  obtain ⟨L, hL⟩ := Finite.exists_le fun q : PlainZKNetQ Msg =>
    ((WordPort.sum (zkPartyPort decX decW) net).query (.inr q)).length + 1
  let I := (zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)
  have hq (q : _) (h : (I.request q).length + 1 ≤ L) : OracleComp.IsCostBounded I.requestCost
      (ProbOracleComp.query (spec := relaySpec X W Msg) q) L :=
    (OracleComp.IsCostBounded.query (Sum.inr q)).mono h
  refine ⟨4 * L, fun T => ?_⟩
  induction T with
  | zero => exact .pure _ _
  | succ T ih =>
    rw [show (T + 1) * (4 * L) = L + (L + (L + (L + T * (4 * L)))) by ring, relay]
    refine (hq (.inl (.inr (.inr .readToVerifier))) (hL .readToVerifier)).bind fun
      | .inl _ | .inr none => .pure _ _
      | .inr (some m) => (hq (.inr (.inr (.inr (.deliverToVerifier m))))
          (hL (.deliverToVerifier m))).bind fun _ =>
        (hq (.inr (.inr (.inr .readToProver))) (hL .readToProver)).bind fun
          | .inl _ | .inr none => .pure _ _
          | .inr (some c) => (hq (.inl (.inr (.inr (.deliverToProver c))))
              (hL (.deliverToProver c))).bind fun _ => ih

/-- Carrying messages from a finite alphabet for a polynomial-time computable number of rounds is
an efficient schedule. -/
theorem isEfficient_relay {T : ℕ → ℕ} (hT : ComputableInPolyTime T encUnary encUnary) :
    ZKSchedule.IsEfficient decX decW net (fun κ (_ : X) => relay X W Msg (T κ)) := by
  obtain ⟨L, hL⟩ := exists_cost_relay decX decW net
  refine ⟨?_, fun p => T p.1 * L, by realize_ppt, fun κ _ => hL (T κ)⟩
  let I := (zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)
  have h := isOraclePPTOn_lowerWith_iterate I (encIn := encEnvParam) (encSt := encBool)
    (lim := fun e => e.replyBound) (count := fun e => T e.secParam) (init := fun _ => true)
    (step := fun _ => relayStep X W Msg) (growth := fun _ => 1) (by realize_ppt) (.const true)
    (isOraclePPTOn_relayStep decX decW net) (.const 1) (fun _ s s' _ => by cases s <;> cases s' <;>
      simp)
  refine (I.isOraclePPTOn_lowerWith_bind (k := fun _ _ => pure PUnit.unit) h
    (I.isOraclePPTOn_lowerWith_pure (.const PUnit.unit))).of_eq fun e => ?_
  rw [relay_eq_iterate]

end Relay

/-! ### The impossibility theorem for message-passing protocols -/

/-- Source profile for the impossibility theorem: every strict-PPT adversary, and every strict-PPT
environment with a polynomial-time computable request cost. -/
@[expose] def zkCostSource {NQ NR : Type} (decX : Decoder encX) (decW : Decoder encW)
    (net : WordPort NQ NR) : Computational.Profile 2 (ZKInput X W) (ZKOutput X) NQ NR
      (RoutedNetQ 2 (ZKInput X W) NQ) (RoutedNetR (ZKOutput X) NR) where
  network := WordPort.sum (zkPartyPort decX decW) net
  adversary _ := True
  tester _ _ Z :=
    HasPolyRequestCost (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net) Z

/-- **Impossibility of plain-model UC zero knowledge.** Let `P` be a strict-PPT two-party
message-passing protocol over a finite message alphabet with polynomially many rounds and no setup.
If finding witnesses for the statements drawn by `Gen` is hard, and honest runs on pairs drawn by
`Gen` are accepted with non-negligible probability, then `P` does not UC-emulate the
witness-submission zero-knowledge functionality `fzk R` in the computational model. -/
theorem PlainZKProtocol.not_emulatesOn_fzk [DecidableEq X] [DecidableEq Msg] [Finite Msg]
    {decX : Decoder encX} {decW : Decoder encW} {net : WordPort (PlainZKNetQ Msg) (Option Msg)}
    {R : W → X → Prop} [∀ w x, Decidable (R w x)]
    (hR : ComputableInPolyTime (fun p : W × X => decide (R p.1 p.2)) (encProd encW encX) encBool)
    (P : PlainZKProtocol X W Msg) (hP : P.toProtocol.IsPPT (zkPartyPort decX decW) net)
    {T : ℕ → ℕ} (hT : ComputableInPolyTime T encUnary encUnary) {Gen : ℕ → ProbComp (X × W)}
    (hGen : IsPPTOn encUnary (encProd encX encW) Gen)
    (hvalid : ∀ κ, ∀ p ∈ (Gen κ).eval.support, R p.2 p.1) (hhard : WitnessHard R encX encW Gen)
    (hcomplete : ¬ Negligible fun κ => Game.succProbability
      ((Gen κ).eval.bind fun p => P.acceptGame (T κ) κ p.1 p.2)) :
    ¬ Computational.EmulatesOn (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net)
      (zkCostSource decX decW net)
      (Computational.Profile.all
        (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)))
      P.toProtocol (fzk R).toProtocol := by
  intro hemu
  refine hcomplete ?_
  have h := negligible_zkSplitGame_of_emulatesOn hR hP (isEfficient_relay decX decW net hT) hGen
    hvalid hhard ⟨Adversary.isPPT_dummyAdversary 2 _, trivial⟩ (fun _ _ hZ hcost => ⟨hZ, hcost⟩) rfl
    hemu
  refine negligible_of_le h fun κ => le_of_eq (congrArg _ (congrArg _ (funext fun p => ?_)))
  exact (P.zkSplitGame_toProtocol (T κ) κ p.1 p.2).symm

/-! ### Example -/

section Example

private abbrev eqRel (w x : Bool) : Prop := w = x

private noncomputable def boolNet : WordPort (PlainZKNetQ (Bool × Bool)) (Option (Bool × Bool)) :=
  haveI : Nonempty (PlainZKNetQ (Bool × Bool)) := ⟨.readToProver⟩
  WordPort.ofDecoder (Decoder.finite _) (Decoder.finite _)

private theorem isPPT_boolProtocol : (canonicalWitnessProtocol eqRel).toProtocol.IsPPT
    (zkPartyPort Decoder.bool Decoder.bool) boolNet := by
  have : Finite (ZKInput Bool Bool) :=
    .of_surjective (fun o : Option (Bool × Bool) => o.elim .query fun p => .prove p.1 p.2) (by
      rintro (⟨x, w⟩ | _)
      exacts [⟨some (x, w), rfl⟩, ⟨none, rfl⟩])
  have : Finite (canonicalWitnessProtocol eqRel).PState := inferInstanceAs (Finite Unit)
  have : Finite (canonicalWitnessProtocol eqRel).VState := inferInstanceAs (Finite (Option Bool))
  have (C : Finset (Fin 2)) : Finite ((canonicalWitnessProtocol eqRel).toProtocol 0 C).State :=
    .of_injective (fun s : (canonicalWitnessProtocol eqRel).State =>
      (s.prover, s.verifier, s.toVerifier, s.toProver)) (by
        rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rfl)
  have (q : Empty) : Finite (OracleSpec.empty q) := q.elim
  have hite {β : Type} {c : Prop} [Decidable c] {a b : ProbOracleComp OracleSpec.empty β}
      (ha : AreDyadicDraws a) (hb : AreDyadicDraws b) : AreDyadicDraws (if c then a else b) := by
    split <;> assumption
  obtain ⟨cert, -, -⟩ := PPTCertificate.exists_of_fixedFinite
    (fun C => (canonicalWitnessProtocol eqRel).toProtocol 0 C) WordInterface.empty
    (WordInterface.protocol (zkPartyPort Decoder.bool Decoder.bool) boolNet) (fun C => .pure _)
    (fun C q s => by
      obtain ⟨p, v, a, b⟩ := s
      rcases q with ⟨i, ⟨x, w⟩ | _⟩ | _ | _ | m | m
      · exact hite (.pure _) (.pure _)
      · exact .pure _
      · exact .pure _
      · exact .pure _
      · exact hite (.pure _) (.pure _)
      · rcases p with _ | p
        · exact .pure _
        · exact hite (.pure _) (.pure _))
  exact ⟨cert⟩

private theorem emulatesOn_boolProtocol :
    Computational.EmulatesOn (zkPartyPort Decoder.bool Decoder.bool)
      (WordPort.sum (zkPartyPort Decoder.bool Decoder.bool) boolNet)
      (zkCostSource Decoder.bool Decoder.bool boolNet)
      (Computational.Profile.all (WordPort.sum (zkPartyPort Decoder.bool Decoder.bool)
        (zkWitnessBackPort Decoder.bool Decoder.bool)))
      (canonicalWitnessProtocol eqRel).toProtocol (fzk eqRel).toProtocol := by
  let party := zkPartyPort Decoder.bool Decoder.bool
  let realNet := WordPort.sum party boolNet
  let idealNet := WordPort.sum party (zkWitnessBackPort Decoder.bool Decoder.bool)
  have : Finite (ZKInput Bool Bool) :=
    .of_surjective (fun o : Option (Bool × Bool) => o.elim .query fun p => .prove p.1 p.2) (by
      rintro (⟨x, w⟩ | _)
      exacts [⟨some (x, w), rfl⟩, ⟨none, rfl⟩])
  have : Finite (ZKOutput Bool) := .of_surjective ZKOutput.verified (by rintro ⟨x⟩; exact ⟨x, rfl⟩)
  have : Finite (RoutedNetQ 2 (ZKInput Bool Bool) (PlainZKNetQ (Bool × Bool))) :=
    inferInstanceAs (Finite ((Fin 2 × ZKInput Bool Bool) ⊕ PlainZKNetQ (Bool × Bool)))
  have : ∀ q : RoutedNetQ 2 (ZKInput Bool Bool) (ZKWitnessBackdoor Bool Bool),
      Finite (netSpec (RoutedNetQ 2 (ZKInput Bool Bool) (ZKWitnessBackdoor Bool Bool))
        (RoutedNetR (ZKOutput Bool) (Option Bool)) q) := fun _ =>
    inferInstanceAs (Finite (Option (ZKOutput Bool) ⊕ Option Bool))
  have hite {β : Type} {c : Prop} [Decidable c] {a b : ProbOracleComp
      (netSpec (RoutedNetQ 2 (ZKInput Bool Bool) (ZKWitnessBackdoor Bool Bool))
        (RoutedNetR (ZKOutput Bool) (Option Bool))) β}
      (ha : AreDyadicDraws a) (hb : AreDyadicDraws b) : AreDyadicDraws (if c then a else b) := by
    split <;> assumption
  have (C : Finset (Fin 2)) : Finite (canonicalWitnessSim eqRel 0 C).State :=
    inferInstanceAs (Finite Bool)
  have hq {β : Type} (q : RoutedNetQ 2 (ZKInput Bool Bool) (ZKWitnessBackdoor Bool Bool))
      {k : RoutedNetR (ZKOutput Bool) (Option Bool) → ProbOracleComp _ β}
      (hk : ∀ r, AreDyadicDraws (k r)) :
      AreDyadicDraws (queryNet (NetR := RoutedNetR (ZKOutput Bool) (Option Bool)) q >>= k) :=
    OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) hk
  obtain ⟨certSim, B, hB⟩ := PPTCertificate.exists_of_fixedFinite
    (fun C => canonicalWitnessSim eqRel 0 C) (WordInterface.net idealNet)
    (WordInterface.net realNet) (fun _ => .pure _) (fun C q (used : Bool) => by
      rcases q with _ | _ | _ | m | m <;> dsimp only [canonicalWitnessSim, StateT.run]
      · exact .pure _
      · exact hite (.pure _) (hq _ fun _ => .pure _)
      · exact .pure _
      · exact hite (.pure _) (hite (hq _ fun _ => hq _ fun _ => .pure _)
          (hite (.pure _) (hq _ fun r => by
            rcases r with _ | _ | x
            · exact .pure _
            · exact .pure _
            · exact hite (hq _ fun _ => .pure _) (.pure _))))
      · exact hite (hq _ fun _ => .pure _) (.pure _))
  obtain ⟨L, hL⟩ := Finite.exists_le fun r : RoutedNetR (ZKOutput Bool) (Option (Bool × Bool)) =>
    (realNet.reply r).length
  have hrb : Machine.IsReplyBounded (canonicalWitnessSim eqRel)
      (WordInterface.net idealNet) (WordInterface.net realNet) :=
    ⟨fun _ => L, PolyBounded.const L, fun _ _ _ x _ => hL x.1⟩
  intro A ⟨⟨certA⟩, _⟩
  refine ⟨compSim (canonicalWitnessSim eqRel) A,
    ⟨certA.isPPT_comp_of_replyBounded_boundedState certSim hrb (fun _ => B) (PolyBounded.const B)
      (fun p _ _ y _ => (hB p.secParam p.corrupted y.2).trans (le_max_left _ _)), trivial⟩,
    fun _ _ hz => ⟨hz.1, trivial⟩, fun C Z _ => Computational.Close.of_eval_eq fun κ z => ?_⟩
  rw [exec_eq_exec_dummy, exec_canonicalWitnessProtocol_eq, exec_compSim]

/-- Closed satisfiability witness on `zkCostSource` → `Profile.all` and contrapositive check of
`PlainZKProtocol.not_emulatesOn_fzk`: `canonicalWitnessProtocol eqRel` UC-emulates `fzk eqRel`,
which rules out `WitnessHard` for `eqRel`. -/
private example :
    Computational.EmulatesOn (zkPartyPort Decoder.bool Decoder.bool)
        (WordPort.sum (zkPartyPort Decoder.bool Decoder.bool) boolNet)
        (zkCostSource Decoder.bool Decoder.bool boolNet)
        (Computational.Profile.all (WordPort.sum (zkPartyPort Decoder.bool Decoder.bool)
          (zkWitnessBackPort Decoder.bool Decoder.bool)))
        (canonicalWitnessProtocol eqRel).toProtocol (fzk eqRel).toProtocol ∧
      ¬ WitnessHard eqRel encBool encBool fun _ => pure (true, true) := by
  refine ⟨emulatesOn_boolProtocol, fun hhard => ?_⟩
  refine (canonicalWitnessProtocol eqRel).not_emulatesOn_fzk (T := fun _ => 1)
    (.of_finite _) isPPT_boolProtocol (.const 1)
    (ComputableInPolyTime.const (true, true)).isPPTOn (fun κ p hp => ?_) hhard (fun hneg => ?_)
    emulatesOn_boolProtocol
  · have hp' : p = (true, true) :=
      (PMF.mem_support_pure_iff _ _).mp (by simpa only [ProbComp.eval_pure] using hp)
    rw [hp']
  · have hone (κ : ℕ) : Game.succProbability ((pure (true, true) : ProbComp (Bool × Bool)).eval.bind
        fun p => (canonicalWitnessProtocol eqRel).acceptGame 1 κ p.1 p.2) = 1 := by
      rw [ProbComp.eval_pure, PMF.pure_bind, acceptGame_canonicalWitnessProtocol eqRel 0 κ rfl,
        Game.succProbability_pure_true]
    simp only [hone] at hneg
    have hlim := hneg 0
    simp at hlim

end Example

end Cslib.Crypto.Protocols.UC
