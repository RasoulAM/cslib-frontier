/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveHybridSimPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReachableReplyBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Sum.Lift
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT adaptive protocols and reachable reply bounds

Original library infrastructure (no cited theorem) toward #6043, #8377, and #10521, extending
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveDummy` and
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition` in this library's fixed-party,
pull-based, snapshot adaptive-corruption word model. No equivalence is claimed to the call-budget
predicates (`PolyBounded`) of `UC.Adaptive`, nor to Canetti's ITM adaptive UC model or write-once
non-erasing storage ([Canetti2020], Section 7.1.1).

* **Closed adaptive protocol execution.** `AdaptiveProtocol.PPTCertificate` and
  `AdaptiveProtocol.IsPPT` mirror `AdaptiveHybridProtocol.PPTCertificate` over
  `WordInterface.empty`. Rather than duplicating the router certificate of
  `CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition`,
  `AdaptiveProtocol.IsPPT.adaptiveRouter` embeds a closed protocol via `AdaptiveProtocol.toHybrid`,
  applies `absorbAdaptiveMachine_isPPT`, and closes the unused subroutine port with a constant
  corruption-report word via `IsOraclePPTOn.isPPTOn_run`. `isPPT_run_adaptiveRouter_of_reachable`
  then follows directly from `Machine.isPPT_run_of_reachable`, covering both `CorruptionMode`s and
  both `PartyMemory` settings whenever the initial corruption schedule is polynomial-time computable
  in unary and the party port exposes party indices in polynomial time.
* **Reachable reply bounds.** `AdaptiveMachineReplyBounded` (specialized via `abbrev`s to
  `AdaptiveProtocol.IsReachableReplyBounded` and `AdaptiveHybridProtocol.IsReachableReplyBounded`)
  and `AdaptiveAdversary.IsReachableReplyBounded` weaken `Machine.IsReplyBounded` with an inductive
  state invariant seeded by initialization (and preserved by `onCorrupt` for protocols), discharging
  `Computational.ReplyCapOn` for `.erasing` protocols and hybrid parents and closing under
  `adaptiveHybridSim`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.PPTCertificate`,
  `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.IsPPT`: strict-PPT certificate and predicate for
  closed `AdaptiveProtocol`s.
* `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.toHybrid`: lift a closed `AdaptiveProtocol` to an
  `AdaptiveHybridProtocol` that never invokes its subroutine.
* `Cslib.Crypto.Protocols.UC.AdaptiveMachineReplyBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.IsReachableReplyBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.IsReachableReplyBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsReachableReplyBounded`: invariant-based reachable
  reply bounds.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.IsPPT.toHybrid`: strict-PPT preservation under
  `AdaptiveProtocol.toHybrid`.
* `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.IsPPT.adaptiveRouter`: strict-PPT machine-family
  closure for `adaptiveRouter`.
* `Cslib.Crypto.Protocols.UC.isPPT_run_adaptiveRouter_of_reachable`: closed `IsPPT` execution of
  `adaptiveRouter` against a strict-PPT adaptive environment under a reachable
  `Computational.ReplyCapOn`.
* `Cslib.Crypto.Protocols.UC.AdaptiveMachineReplyBounded.of_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.IsReachableReplyBounded.toHybrid`,
  `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.IsReachableReplyBounded.adaptiveRouter`,
  `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.IsReachableReplyBounded.replyCapOn_router`,
  `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.IsReachableReplyBounded.replyCapOn_absorb`:
  reachable reply-cap discharges for `.erasing` adaptive protocols and hybrid parents.
* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsReachableReplyBounded.adaptiveHybridSim`:
  `adaptiveHybridSim` closure for adaptive adversary reachable reply bounds (reusing
  `Machine.IsReachableReplyBounded` from `ReachableReplyBound` for conversion and `liftRight`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.3 and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Strict-PPT adaptive protocols and `toHybrid` embedding -/

section ProtocolPPT

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View : Type}

/-- Library construction (no cited definition): strict-PPT certificate for a closed
`AdaptiveProtocol` in this library's word model, mirroring `AdaptiveHybridProtocol.PPTCertificate`
over `WordInterface.empty`. Encoded `view` snapshots are bounded independently of the state so
that `adaptiveRouter`'s per-activation snapshot recording has additive state growth. -/
structure AdaptiveProtocol.PPTCertificate
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) : Type where
  /-- Strict-PPT certificate for the closed protocol machine family. -/
  machine : UC.PPTCertificate (n := 0) (fun κ _ => P.machine κ)
    WordInterface.empty (WordInterface.protocol party net)
  /-- Projecting party `i`'s view from a decoded inner state is computable in polynomial time. -/
  view_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n =>
      P.view x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord))
    (encAdaptiveStateArg n) encView
  /-- State-independent upper bound on encoded view snapshot lengths. -/
  viewBound : ℕ → ℕ
  /-- `viewBound` is polynomially bounded in unary `κ`. -/
  viewBound_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) viewBound
  /-- Every party's encoded view snapshot fits in `viewBound κ` bits. -/
  view_le : ∀ κ i s, (encView (P.view κ i s)).length ≤ viewBound κ
  /-- Applying `P.onCorrupt` to a decoded inner state and re-encoding is polynomial time. -/
  onCorrupt_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n =>
      (machine.codec x.secParam ∅).enc
        (P.onCorrupt x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord)))
    (encAdaptiveStateArg n) encBits
  /-- Additive encoded-state growth bound for one `P.onCorrupt` transition. -/
  corruptGrowth : ℕ → ℕ
  /-- `corruptGrowth` is polynomially bounded in unary `κ`. -/
  corruptGrowth_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) corruptGrowth
  /-- Corrupting a party grows the encoded inner state by at most `corruptGrowth κ` bits. -/
  corrupt_le : ∀ κ i s,
    ((machine.codec κ ∅).enc (P.onCorrupt κ i s)).length ≤
      ((machine.codec κ ∅).enc s).length + corruptGrowth κ

/-- Library construction (no cited definition): a closed `AdaptiveProtocol` is strict PPT in this
library's word model when it admits an `AdaptiveProtocol.PPTCertificate`. -/
@[expose] def AdaptiveProtocol.IsPPT
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) : Prop :=
  Nonempty (AdaptiveProtocol.PPTCertificate P party net dView)

/-- Library construction (no cited definition): embed a closed `AdaptiveProtocol` as an
`AdaptiveHybridProtocol` that never invokes its subroutine port. -/
@[expose] def AdaptiveProtocol.toHybrid (SubIn SubOut : Type)
    (P : AdaptiveProtocol n In Out NetQ NetR View) :
    AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut View where
  machine κ := {
    State := (P.machine κ).State, init := (P.machine κ).init
    handle q s := ProbOracleComp.sample (Machine.closeProgram (((P.machine κ).handle q).run s)) }
  view := P.view
  onCorrupt := P.onCorrupt
  memory := P.memory

/-- Library theorem (no cited result): `AdaptiveProtocol.toHybrid` preserves strict PPT over any
subroutine party word port. -/
theorem AdaptiveProtocol.IsPPT.toHybrid
    {P : AdaptiveProtocol n In Out NetQ NetR View}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} {dView : Decoder encView}
    (hP : P.IsPPT party net dView) (subParty : WordPort (Fin n × SubIn) (Option SubOut)) :
    (P.toHybrid SubIn SubOut).IsPPT party net subParty dView := by
  obtain ⟨cert⟩ := hP
  let iE := WordInterface.protocol party net
  let iS := WordInterface.net subParty
  have hhandle : IsOraclePPTOn (Operation := iS.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x => wordHandle (fun κ _ => (P.toHybrid SubIn SubOut).machine κ) iS iE
        cert.machine.codec x.1 x.2.1 x.2.2) :=
    cert.machine.handle.isPPTOn_runEmptyOracle.isOraclePPTOn.of_eq fun x => by
      dsimp only [wordHandle, AdaptiveProtocol.toHybrid, StateT.run]
      rw [ProbOracleComp.run_map, ProbOracleComp.lowerWith, ProbOracleComp.run_simulate,
        ProbOracleComp.sample_map, ProbOracleComp.lowerWith_sample]
      refine congrArg (fun c => _ <$> ProbOracleComp.sample c) ?_
      exact congrArg (fun O => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin O) _)
        (funext fun q => q.elim)
  exact ⟨{
    machine := {
      codec := cert.machine.codec, init := cert.machine.init, normalize := cert.machine.normalize
      growth := cert.machine.growth, growth_poly := cert.machine.growth_poly, handle := hhandle
      preserve := fun p req s res hres => cert.machine.preserve p req s res <| by
        dsimp only [wordHandle, AdaptiveProtocol.toHybrid, StateT.run] at hres ⊢
        rw [ProbOracleComp.lowerWith_sample, OracleComp.mem_supportWith_map_iff] at hres
        obtain ⟨y, hy, rfl⟩ := hres
        rw [← OracleComp.support, ProbOracleComp.support_sample] at hy
        exact OracleComp.mem_supportWith_map_iff.mpr
          ⟨y, mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _ hy, rfl⟩ }
    view_poly := cert.view_poly, viewBound := cert.viewBound, viewBound_poly := cert.viewBound_poly
    view_le := cert.view_le, onCorrupt_poly := cert.onCorrupt_poly
    corruptGrowth := cert.corruptGrowth, corruptGrowth_poly := cert.corruptGrowth_poly
    corrupt_le := cert.corrupt_le }⟩

end ProtocolPPT

/-! ### 2. Shared port, encoding-length, and reply-cap helpers -/

section SharedHelpers

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁ : Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
  {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
  {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)

private theorem length_toRoutedNetR_le (rep : AdaptiveNetR SubOut NR View₁) {B : ℕ}
    (hrep : ((WordPort.adaptiveNet subParty nq dView₁).reply rep).length ≤ B) :
    ((adaptiveOuterNetPort party net subParty nq dViewρ dView₁).reply
      (.net (.inr (AdaptiveNetR.toRoutedNetR rep)))).length ≤
      B + (subParty.reply none).length + 4 := by
  rcases rep with out | _ | nr
  · exact show (subParty.reply out).length + 4 ≤ _ by
      have : (subParty.reply out).length + 1 ≤ B := hrep
      omega
  · exact show (subParty.reply none).length + 4 ≤ _ by omega
  · exact show (nq.reply nr).length + 4 ≤ _ by
      have : (nq.reply nr).length + 2 ≤ B := hrep
      omega

end SharedHelpers

/-- Encoded-length bound for an erasing corruption report carrying no view history. -/
theorem length_erasing_corruptionReport_le {View : Type} {encView : View ↪ List Bool}
    (v : View) {B : ℕ} (hv : (encView v).length ≤ B) :
    (encCorruptionReport View encView ⟨v, none⟩).length ≤ 2 * B + 2 := by
  change (encProd encView (encSilentOption (encList encView)) (v, none)).length ≤ _
  enc_len

private theorem inv_foldl_onCorrupt {n : ℕ} {S : Type} (onC : Fin n → S → S)
    (C : Finset (Fin n)) (inv : S → Prop) (hC : ∀ i s, inv s → inv (onC i s))
    (l : List (Fin n)) {s : S} (hs : inv s) :
    inv (l.foldl (fun acc i => if i ∈ C then onC i acc else acc) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i _ ih =>
    dsimp only [List.foldl_cons]
    split_ifs
    · exact ih (hC i s hs)
    · exact ih hs

/-- Bound the encoded length of any reply in the support of a `replyBound`-lowered oracle query
from a uniform length bound on decoded truncated reply words. -/
theorem reply_le_of_mem_lowerWith_query {ι : Type} {E : ι → Type}
    (iE : WordInterface E) {b : PPTParam 0 → ℕ}
    (hle : ∀ (p : PPTParam 0) (q : ι) (w : List Bool),
      (iE.reply q (iE.decodeReply q (w.take p.replyBound))).length ≤ b p)
    (p : PPTParam 0) (q : ι) {r : E q}
    (hr : r ∈ OracleComp.support (ProbOracleComp.lowerWith iE p.replyBound
      (ProbOracleComp.query q))) :
    (iE.reply q r).length ≤ b p := by
  obtain ⟨u, hu, rfl⟩ := iE.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
  simpa only [List.take_of_length_le hu] using hle p q u

/-! ### 3. Closed strict-PPT execution of `adaptiveRouter` -/

section RouterExec

variable {n : ℕ} {In Out NetQ NetR View : Type}

private abbrev UnitOutSpec (n : ℕ) (In Out NetQ NetR View : Type) :=
  adaptiveExecSpec n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n Unit Unit))
    (AdaptiveNetR Out (NetR ⊕ RoutedNetR Unit Unit) (AdaptiveHybridView View Unit))

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

private def routerLiftQ :
    AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ →
      AdaptivePartyQ n In ⊕ AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n Unit Unit)
  | .inl pq => .inl pq
  | .inr nq => .inr <| match nq with
      | .party i x => .party i x
      | .corrupt i => .corrupt i
      | .net q => .net (.inl q)

private def routerEmbR :
    (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ) →
      adaptiveProtocolSpec n In Out NetQ NetR View q →
      UnitOutSpec n In Out NetQ NetR View (routerLiftQ q)
  | .inl _, r => r
  | .inr _, r =>
      match r with
      | .party o => .party o
      | .corrupt none => .corrupt none
      | .corrupt (some rep) => .corrupt (some ⟨⟨rep, ⟨(), none⟩⟩, none⟩)
      | .net nr => .net (.inl nr)

private def routerLiftWord : Bool ⊕ Unit → List Bool → List Bool
  | .inl _, w => w
  | .inr _, w =>
      if w.headD false && w.tail.headD false then true :: true :: false :: w.tail.tail else w

private def routerProjWord : Bool ⊕ Unit → List Bool → List Bool
  | .inl _, u => u
  | .inr _, u =>
      if !u.headD false then u
      else if !u.tail.headD false then
        if u.tail.tail.isEmpty then u
        else true :: false :: true :: undelimit (undelimit u.tail.tail.tail)
      else true :: true :: u.tail.tail.tail

private theorem run_lowerWith_absorb_toHybrid (mode : CorruptionMode) (C : Finset (Fin n))
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
    (subParty : WordPort (Fin n × Unit) (Option Unit))
    (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ) :
    let subNet := WordPort.adaptiveNet subParty uPort Decoder.unit
    let w₀ := subNet.reply (.corrupt (some ⟨(), none⟩))
    let mA := absorbAdaptiveMachine (NQ := Unit) (NR := Unit) (View₁ := Unit) mode C
      (P.toHybrid Unit Unit) κ
    ∀ s : mA.State,
      (ProbOracleComp.lowerWith (WordInterface.adaptiveExec subParty subNet) w₀.length
          ((mA.handle (routerLiftQ q)).run s)).run (fun _ => pure w₀) =
        (fun y => (routerEmbR q y.1, (y.2 : mA.State))) <$>
          Machine.closeProgram (((adaptiveRouter mode P κ C).handle q).run s) := by
  intro subNet w₀ mA s
  have hq : ∀ i : Fin n, (ProbOracleComp.lowerWith (WordInterface.adaptiveExec subParty subNet)
      w₀.length (ProbOracleComp.query (.inr (.corrupt i)))).run (fun _ => pure w₀) =
      pure (.corrupt (some ⟨(), none⟩)) := fun _ => by
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, List.take_length]
    exact congrArg pure (subNet.replyDecoder.decode_enc _)
  rcases q with (⟨_, _⟩ | _) | (⟨_, _⟩ | _ | _) <;>
    dsimp only [mA, routerLiftQ, absorbAdaptiveMachine, adaptiveRouter, AdaptiveProtocol.toHybrid,
      corruptHybridState, StateT.run] <;> cases mode <;> (try split_ifs) <;>
    simp only [liftSubParty_sample, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
      ProbOracleComp.lowerWith_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_pure, hq, pure_bind, Machine.closeProgram_bind, Machine.closeProgram_pure,
      map_bind, map_pure, routerEmbR, combineHybridCorruptRep] <;> rfl

/-- Library theorem (no cited result): `adaptiveRouter` preserves strict PPT for every
`CorruptionMode` and `PartyMemory`, closing the unused subroutine port of
`absorbAdaptiveMachine_isPPT` on `AdaptiveProtocol.toHybrid` with a constant corruption report. -/
theorem AdaptiveProtocol.IsPPT.adaptiveRouter (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {P : AdaptiveProtocol n In Out NetQ NetR View} {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort NetQ NetR} {encView : View ↪ List Bool} {dView : Decoder encView}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hP : P.IsPPT party net dView) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => UC.adaptiveRouter mode P κ (C₀ κ)) WordInterface.empty
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt (party.queryDecoder.decode []).1.pos⟩
  let sP : WordPort (Fin n × Unit) (Option Unit) := WordPort.party uPort
  let sN := WordPort.adaptiveNet sP uPort .unit
  let iE := WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)
  let iOut := WordInterface.adaptiveExec party (adaptiveOuterNetPort party net sP uPort dView .unit)
  let w₀ : List Bool := sN.reply (.corrupt (some ⟨(), none⟩))
  obtain ⟨cert⟩ := absorbAdaptiveMachine_isPPT (nq := uPort) mode hC₀ .unit hparty (hP.toHybrid sP)
  have hdec : ∀ ch w, iOut.decodeQuery ch (routerLiftWord ch w) = routerLiftQ (iE.decodeQuery ch w)
    | .inl false, _ | .inl true, _ | .inr (), [] | .inr (), false :: _
    | .inr (), [true] | .inr (), true :: false :: _ | .inr (), true :: true :: _ => rfl
  let mkW (f : Bool ⊕ Unit → List Bool → List Bool)
      (h : ∀ ch, ComputableInPolyTime (fun p : (Bool ⊕ Unit) × List Bool => f ch p.2)
        (encProd (encFinite (Bool ⊕ Unit)) encBits) encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Bool ⊕ Unit)) (tag := Prod.fst)
      (branch := fun ch p => f ch p.2) (.fst _ _) h
  have _ := mkW routerLiftWord fun | .inl _ => .snd _ _ | .inr () => by realize_ppt [routerLiftWord]
  have _ := mkW routerProjWord fun | .inl _ => .snd _ _ | .inr () => by realize_ppt [routerProjWord]
  let pOf (p : PPTParam 0) : PPTParam 0 := ⟨p.secParam, w₀.length, p.corrupted⟩
  let EIn := encHandlerCall (encPPTParam 0) (encFinite iE.Channel) encBits
  have hr := (cert.handle.isPPTOn_run (input := EIn) (oracle := fun _ _ => pure w₀)
    (operationEncoding := encFinite (WordInterface.adaptiveExec sP sN).Channel)
    (prepare := fun x => (pOf x.1, (x.2.1.1, routerLiftWord x.2.1.1 x.2.1.2), x.2.2))
    (by realize_ppt [EIn, encHandlerCall, pOf])
    (ComputableInPolyTime.const w₀).isPPTOn).map_with (right := encProd encBits encBits)
    (f := fun x res => (routerProjWord x.2.1.1 res.1, res.2)) (by realize_ppt [EIn, encHandlerCall])
  have hl (w : List Bool) : (routerLiftWord (.inr ()) w).length ≤ w.length + 3 := by
    simp only [routerLiftWord, apply_ite List.length, List.length_cons, List.length_tail]
    split_ifs <;> omega
  refine ⟨{
    codec := cert.codec, init := cert.init, normalize := cert.normalize
    growth := fun p w => cert.growth (pOf p) w + cert.growth (pOf p) (routerLiftWord (.inr ()) w)
    growth_poly := by growth_poly [cert.growth_poly, hl]
    handle := hr.isOraclePPTOn.congr fun ⟨p, ⟨ch, w⟩, _⟩ _ _ _ => ?_
    preserve := fun p ⟨ch, w⟩ s _ hres => ?_ }⟩
  · dsimp only [wordHandle, pOf, w₀, sN]
    rw [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, runWith_lowerWith_empty,
      ProbOracleComp.run_map, Functor.map_map, hdec ch w, run_lowerWith_absorb_toHybrid,
      Functor.map_map, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ⟨r, _⟩ => Prod.ext (Prod.ext ?_ rfl) rfl)
    rcases ch with (_ | _) | _ <;> try rfl
    rcases r with _ | (_ | rep) | _ <;> try rfl
    exact congrArg (true :: false :: true :: ·) ((congrArg undelimit
      (undelimit_delimit_append (delimit (encCorruptionReport View encView rep) ++
        encCorruptionReport Unit encUnit ⟨(), none⟩) [])).trans (undelimit_delimit_append _ _))
  · obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hm := cert.preserve (pOf p) (ch, routerLiftWord ch w) s
      (iOut.reply (routerLiftQ (iE.decodeQuery ch w)) (routerEmbR _ y.1),
        (cert.codec p.secParam p.corrupted).enc y.2) <| by
      dsimp only [wordHandle, pOf, w₀, sN]
      rw [hdec ch w, OracleComp.mem_supportWith_map_iff]
      refine ⟨(routerEmbR _ y.1, y.2), ProbOracleComp.mem_support_of_mem (State := Unit)
        (fun _ t => ProbComp.eval ((fun a => (a, t)) <$> pure w₀)) (s := ()) (s' := ()) ?_, rfl⟩
      rw [← ProbOracleComp.eval_run_interpret_eq_runWith (fun _ t => (fun a => (a, t)) <$> pure w₀),
        OracleComp.run_interpret_sumHandler_readOnly (right := fun _ _ => pure w₀),
        ← ProbOracleComp.run, run_lowerWith_absorb_toHybrid, Functor.map_map, ProbComp.eval_map,
        PMF.mem_support_map_iff]
      exact ⟨y, mem_closeEval_of_mem_lowerWith_empty hy, rfl⟩
    exact hm.trans (Nat.add_le_add_left (by cases ch <;> simp [routerLiftWord]) _)

/-- Library theorem (no cited result): running a strict-PPT adaptive environment against
`adaptiveRouter mode P κ (C₀ κ)` is closed strict PPT in `(1^κ, z)` whenever `P` is strict PPT,
`C₀` is polynomial-time computable in unary `κ`, `party` exposes the party index in polynomial
time, and `adaptiveRouter` satisfies a caller-specific reachable `Computational.ReplyCapOn`. Covers
both `CorruptionMode`s and both `PartyMemory` settings. -/
theorem isPPT_run_adaptiveRouter_of_reachable
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {P : AdaptiveProtocol n In Out NetQ NetR View}
    {Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} {dView : Decoder encView}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hP : P.IsPPT party net dView)
    (hZ : Z.IsPPT party (WordPort.adaptiveNet party net dView))
    (hcap : Computational.ReplyCapOn (n := 0) (fun κ _ => adaptiveRouter mode P κ (C₀ κ))
      WordInterface.empty
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) ∅ Z) :
    IsPPT encBool (fun κ z => (adaptiveRouter mode P κ (C₀ κ)).run (Z κ z)) :=
  Machine.isPPT_run_of_reachable hZ (hP.adaptiveRouter mode hC₀ hparty) ∅ hcap

end RouterExec

/-! ### 4. Invariant-based reachable reply bounds -/

section ReachableBounds

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View : Type}

/-- Library construction (no cited definition): inductive reachable reply- and view-length bound for
an adaptive protocol or hybrid protocol machine family. Weakens `Machine.IsReplyBounded` by
restricting to an inner-state invariant `inv` seeded by `init` and preserved by both `onCorrupt`
and every `replyBound`-lowered `handle` activation. -/
@[expose] def AdaptiveMachineReplyBounded {ιI : Type} {I : ιI → Type}
    (M : ℕ → Machine I (protocolSpec n In Out NetQ NetR))
    (view : (κ : ℕ) → Fin n → (M κ).State → View)
    (onCorrupt : (κ : ℕ) → Fin n → (M κ).State → (M κ).State)
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) (encView : View ↪ List Bool) : Prop :=
  ∃ (bound : PPTParam 0 → ℕ) (inv : (p : PPTParam 0) → (M p.secParam).State → Prop),
    Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam 0 p).length) bound ∧
    (∀ (p : PPTParam 0) (s : (M p.secParam).State),
      s ∈ (M p.secParam).init.eval.support → inv p s) ∧
    (∀ p i s, inv p s → inv p (onCorrupt p.secParam i s)) ∧
    (∀ p i s, inv p s → (encView (view p.secParam i s)).length ≤ bound p) ∧
    (∀ p q s, inv p s → ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith iI p.replyBound (((M p.secParam).handle q).run s)),
      ((WordInterface.protocol party net).reply q x.1).length ≤ bound p ∧ inv p x.2)

/-- Reachable reply and view bound for a closed `AdaptiveProtocol`. -/
abbrev AdaptiveProtocol.IsReachableReplyBounded
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (encView : View ↪ List Bool) : Prop :=
  AdaptiveMachineReplyBounded P.machine P.view P.onCorrupt WordInterface.empty party net encView

/-- Reachable reply and view bound for an `AdaptiveHybridProtocol`. -/
abbrev AdaptiveHybridProtocol.IsReachableReplyBounded
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut View)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (encView : View ↪ List Bool) : Prop :=
  AdaptiveMachineReplyBounded ρ.machine ρ.view ρ.onCorrupt (WordInterface.net subParty)
    party net encView

/-- Inductive reachable reply-length bound for an `AdaptiveAdversary`, specializing
`Machine.IsReachableReplyBounded` at `n = 0`. -/
abbrev AdaptiveAdversary.IsReachableReplyBounded {AdvQ AdvR : Type}
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (adv : WordPort AdvQ AdvR) : Prop :=
  Machine.IsReachableReplyBounded (n := 0) (fun κ _ => A.machine κ)
    (WordInterface.net net) (WordInterface.net adv)

/-- A global `Machine.IsReplyBounded` bound together with a polynomial view-length bound implies
`AdaptiveMachineReplyBounded` (with the trivial invariant `True`). -/
theorem AdaptiveMachineReplyBounded.of_isReplyBounded {ιI : Type} {I : ιI → Type}
    {M : ℕ → Machine I (protocolSpec n In Out NetQ NetR)}
    {view : (κ : ℕ) → Fin n → (M κ).State → View}
    (onCorrupt : (κ : ℕ) → Fin n → (M κ).State → (M κ).State)
    {iI : WordInterface I} {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort NetQ NetR} {encView : View ↪ List Bool}
    (hM : Machine.IsReplyBounded (n := 0) (fun κ _ => M κ) iI (WordInterface.protocol party net))
    {vB : ℕ → ℕ} (hvPoly : PolyBounded (fun κ => (encUnary κ).length) vB)
    (hvLe : ∀ κ i s, (encView (view κ i s)).length ≤ vB κ) :
    AdaptiveMachineReplyBounded M view onCorrupt iI party net encView := by
  obtain ⟨bM, hbM, hleM⟩ := hM
  have hsec := (by realize_ppt : ComputableInPolyTime (fun p : PPTParam 0 => p.secParam)
    (encPPTParam 0) encUnary).polyBounded_length
  exact ⟨fun p => bM p + vB p.secParam, fun _ _ => True, hbM.add (hvPoly.comp hsec),
    fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun p i s _ => (hvLe p.secParam i s).trans (Nat.le_add_left _ _),
    fun p q s _ x hx => ⟨(hleM p q s x hx).trans (Nat.le_add_right _ _), trivial⟩⟩

/-- `AdaptiveProtocol.toHybrid` preserves `IsReachableReplyBounded` over any subroutine port. -/
theorem AdaptiveProtocol.IsReachableReplyBounded.toHybrid
    {P : AdaptiveProtocol n In Out NetQ NetR View}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} (hP : P.IsReachableReplyBounded party net encView)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) :
    (P.toHybrid SubIn SubOut).IsReachableReplyBounded party net subParty encView := by
  obtain ⟨b, inv, hb, hinit, hcor, hview, hstep⟩ := hP
  refine ⟨b, inv, hb, hinit, hcor, hview, fun p q s hs x hx => hstep p q s hs x ?_⟩
  dsimp only [AdaptiveProtocol.toHybrid, StateT.run] at hx
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hx
  exact mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _ hx

/-- Library theorem (no cited result): an `.erasing` `AdaptiveProtocol` with a reachable reply and
view bound yields a `mode`- and `C₀`-uniform reachable reply bound on `adaptiveRouter`. -/
theorem AdaptiveProtocol.IsReachableReplyBounded.adaptiveRouter
    {P : AdaptiveProtocol n In Out NetQ NetR View}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (hP : P.IsReachableReplyBounded party net encView) (herasing : P.memory = .erasing) :
    ∃ bound : PPTParam 0 → ℕ,
      Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam 0 p).length) bound ∧
      ∀ (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n)),
        ∃ inv : (p : PPTParam 0) →
            (UC.adaptiveRouter mode P p.secParam (C₀ p.secParam)).State → Prop,
          (∀ (p : PPTParam 0), ∀ s ∈
            (UC.adaptiveRouter mode P p.secParam (C₀ p.secParam)).init.eval.support, inv p s) ∧
          ∀ p q s, inv p s →
            ∀ x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
              (((UC.adaptiveRouter mode P p.secParam (C₀ p.secParam)).handle q).run s)),
              ((WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)).reply
                q x.1).length ≤ bound p ∧ inv p x.2 := by
  obtain ⟨b, inv, hb, hinit, hcor, hview, hstep⟩ := hP
  let c0 := (party.reply none).length + Nat.card (Finset (Fin n)) + 6
  refine ⟨fun p => 2 * b p + c0, by growth_poly [hb], fun mode C₀ =>
    ⟨fun p s => inv p s.inner, fun p s hs => ?_, fun p q s hs ⟨rx, sx⟩ hx => ?_⟩⟩
  · supp_cases hs [UC.adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨s0, hs0, rfl⟩
    exact inv_foldl_onCorrupt (P.onCorrupt p.secParam) (C₀ p.secParam) (inv p) (hcor p) _
      (hinit p s0 hs0)
  · have hrep : ∀ (i : Fin n) (s' : AdaptiveRouterState (P.machine p.secParam).State View n),
        inv p s'.inner → ((WordPort.adaptiveNet party net dView).reply
          (.corrupt (some (P.corruptionReport p.secParam i s')))).length ≤ 2 * b p + c0 := by
      intro i s' hs'
      dsimp only [AdaptiveProtocol.corruptionReport]
      rw [ite_eq_right (by simp [herasing])]
      have h1 := length_erasing_corruptionReport_le (P.view p.secParam i s'.inner) (hview p i _ hs')
      exact show (encCorruptionReport View encView _).length + 3 ≤ _ by omega
    rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq) <;>
      dsimp only [UC.adaptiveRouter, StateT.run, WordInterface.adaptiveExec,
        WordInterface.adaptiveParty, WordInterface.sum, WordInterface.net] at hx ⊢
    · split_ifs at hx
      · supp_cases hx [ProbOracleComp.lowerWith_pure]
        exact ⟨show (party.reply none).length ≤ _ by omega, hs⟩
      · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
          ⟨y, hy, rfl, rfl⟩
        obtain ⟨hl, hi⟩ := hstep p (.inl (i, x)) s.inner hs y hy
        exact ⟨hl.trans (by omega), hi⟩
    · supp_cases hx [ProbOracleComp.lowerWith_pure]
      exact ⟨(length_encFinite_lt s.corrupted).le.trans (by omega), hs⟩
    · split_ifs at hx
      · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
          ⟨y, hy, rfl, rfl⟩
        obtain ⟨hl, hi⟩ := hstep p (.inl (i, x)) s.inner hs y hy
        exact ⟨(Nat.add_le_add_right hl 1).trans (by omega), hi⟩
      · supp_cases hx [ProbOracleComp.lowerWith_pure]
        exact ⟨show (party.reply none).length + 1 ≤ _ by omega, hs⟩
    · cases mode with
      | static =>
        split_ifs at hx <;> supp_cases hx [ProbOracleComp.lowerWith_pure]
        · exact ⟨hrep i s hs, hs⟩
        · exact ⟨show 2 ≤ _ by omega, hs⟩
      | adaptive =>
        supp_cases hx [ProbOracleComp.lowerWith_pure]
        by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte]
        · exact ⟨hrep i s hs, hs⟩
        · exact ⟨hrep i _ (hcor p i s.inner hs), hcor p i s.inner hs⟩
    · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨y, hy, rfl, rfl⟩
      obtain ⟨hl, hi⟩ := hstep p (.inr nq) s.inner hs y hy
      exact ⟨(Nat.add_le_add_right hl 2).trans (by omega), hi⟩

/-- Library theorem (no cited result): an `.erasing` `AdaptiveProtocol` with a reachable reply and
view bound satisfies `Computational.ReplyCapOn` on `adaptiveRouter` for every `mode`, initial
corruption schedule `C₀`, and environment `Z`. -/
theorem AdaptiveProtocol.IsReachableReplyBounded.replyCapOn_router
    {P : AdaptiveProtocol n In Out NetQ NetR View}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (hP : P.IsReachableReplyBounded party net encView) (herasing : P.memory = .erasing)
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) :
    Computational.ReplyCapOn (n := 0) (fun κ _ => UC.adaptiveRouter mode P κ (C₀ κ))
      WordInterface.empty
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) ∅ Z :=
  let ⟨bound, hbound, hR⟩ := hP.adaptiveRouter dView herasing
  let ⟨inv, hinit, hstep⟩ := hR mode C₀
  Machine.IsReachableReplyBounded.replyCapOn
    (M := fun κ _ => UC.adaptiveRouter mode P κ (C₀ κ)) ⟨bound, inv, hbound, hinit, hstep⟩ Z ∅

/-- Library theorem (no cited result): an `.erasing` `AdaptiveHybridProtocol` with a reachable reply
and view bound satisfies `Computational.ReplyCapOn` on `absorbAdaptiveMachine` for every `mode`,
initial corruption schedule `C₀`, subroutine network port, and outer environment `Z`. -/
theorem AdaptiveHybridProtocol.IsReachableReplyBounded.replyCapOn_absorb
    {NQ NR View₁ : Type} {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut View}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {encViewρ : View ↪ List Bool} (dViewρ : Decoder encViewρ)
    (nq : WordPort NQ NR) {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hρ : ρ.IsReachableReplyBounded party net subParty encViewρ) (herasing : ρ.memory = .erasing)
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView View View₁))) :
    Computational.ReplyCapOn (n := 0) (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party
        (adaptiveOuterNetPort party net subParty nq dViewρ dView₁)) ∅ Z := by
  obtain ⟨b, inv, hb, hinit, hcor, hview, hstep⟩ := hρ
  let subNet := WordPort.adaptiveNet subParty nq dView₁
  let iIn := WordInterface.adaptiveExec subParty subNet
  obtain ⟨bIn, hbIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := 0)
  let c0 := (party.reply none).length + (subParty.reply none).length +
    Nat.card (Finset (Fin n)) + 20
  refine Machine.IsReachableReplyBounded.replyCapOn
    (M := fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ)
    ⟨fun p => 8 * b p + 2 * bIn p + c0, fun p s => inv p s.inner, by growth_poly [hb, hbIn],
      fun p s hs => ?_, fun p q s hs ⟨rx, sx⟩ hx => ?_⟩ Z ∅
  · supp_cases hs [absorbAdaptiveMachine, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨s0, h0, rfl⟩
    exact inv_foldl_onCorrupt (ρ.onCorrupt p.secParam) (C₀ p.secParam) (inv p) (hcor p) _
      (hinit p s0 h0)
  · dsimp only at hs ⊢
    have hsub := fun q₀ y hy => hstep p q₀ s.inner hs y
      (support_lowerWith_liftSubParty subParty subNet p.replyBound _ ▸ hy)
    have hq := fun q₀ {r} hr => reply_le_of_mem_lowerWith_query iIn hleIn p q₀ (r := r) hr
    rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (qO | qS))
    · dsimp only [absorbAdaptiveMachine, StateT.run] at hx
      split_ifs at hx
      · rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hx) with ⟨rfl, rfl⟩
        exact ⟨show (party.reply none).length ≤ _ by omega, hs⟩
      · obtain ⟨y, hy, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
        rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr) with ⟨rfl, rfl⟩
        exact ⟨(hsub (.inl (i, x)) y hy).1.trans (by omega), (hsub (.inl (i, x)) y hy).2⟩
    · rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hx) with ⟨rfl, rfl⟩
      exact ⟨(length_encFinite_lt sx.corrupted).le.trans (by omega), hs⟩
    · dsimp only [absorbAdaptiveMachine, StateT.run] at hx
      split_ifs at hx
      · obtain ⟨y, hy, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
        rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr) with ⟨rfl, rfl⟩
        obtain ⟨hl, hi⟩ := hsub (.inl (i, x)) y hy
        exact ⟨(Nat.add_le_add_right hl 1).trans (by omega), hi⟩
      · rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hx) with ⟨rfl, rfl⟩
        exact ⟨show (party.reply none).length + 1 ≤ _ by omega, hs⟩
    · rw [show ((absorbAdaptiveMachine mode (C₀ p.secParam) ρ p.secParam).handle
          (.inr (.corrupt i))).run s = _ from absorbAdaptiveMachine_handle_inr_corrupt ..] at hx
      split_ifs at hx
      · rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hx) with ⟨rfl, rfl⟩
        exact ⟨show 2 ≤ _ by omega, hs⟩
      · obtain ⟨rep, hrep, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
        rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret) with ⟨rfl, rfl⟩
        have hs' : inv p (corruptHybridState ρ p.secParam i s).inner := by
          by_cases hi : i ∈ s.corrupted <;> simp [corruptHybridState, hi, hs, hcor p i s.inner hs]
        have hcr := length_erasing_corruptionReport_le _ (hview p i _ hs')
        rw [show (⟨ρ.view p.secParam i _, none⟩ : CorruptionReport View) =
            ρ.corruptionReport p.secParam i (corruptHybridState ρ p.secParam i s) by
          simp [AdaptiveHybridProtocol.corruptionReport, herasing]] at hcr
        exact ⟨(length_combineHybridCorruptRep_le party net subParty nq dViewρ dView₁ _ rep hcr
          (hq (.inr (.corrupt i)) hrep)).trans (by omega), hs'⟩
    · obtain ⟨y, hy, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
      rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr) with ⟨rfl, rfl⟩
      obtain ⟨hl, hi⟩ := hsub (.inr qO) y hy
      exact ⟨(Nat.add_le_add_right hl 3).trans (by omega), hi⟩
    · dsimp only [absorbAdaptiveMachine, StateT.run, StateT.lift] at hx
      rw [bind_map_left] at hx
      obtain ⟨rep, hrep, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
      rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr) with ⟨rfl, rfl⟩
      exact ⟨(length_toRoutedNetR_le party net subParty nq dViewρ dView₁ rep
        (hq (.inr (routedToAdaptiveNetQ qS)) hrep)).trans (by omega), hs⟩

end ReachableBounds

/-- Library theorem (no cited result): `adaptiveHybridSim` preserves
`AdaptiveAdversary.IsReachableReplyBounded`. -/
theorem AdaptiveAdversary.IsReachableReplyBounded.adaptiveHybridSim
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ View₁ View₂ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂}
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} {dView₁ : Decoder encView₁}
    {encView₂ : View₂ ↪ List Bool} {dView₂ : Decoder encView₂}
    {S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    (hS : S.IsReachableReplyBounded (WordPort.adaptiveNet subParty nq₂ dView₂)
      (WordPort.adaptiveNet subParty nq₁ dView₁)) :
    (UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ S).IsReachableReplyBounded
      (adaptiveOuterNetPort party raw subParty nq₂ dViewρ dView₂)
      (adaptiveOuterNetPort party raw subParty nq₁ dViewρ dView₁) := by
  obtain ⟨bS, inv, hbS, hinit, hstep⟩ := hS
  let outerNet₂ := adaptiveOuterNetPort party raw subParty nq₂ dViewρ dView₂
  let sh (p : PPTParam 0) : PPTParam 0 :=
    ⟨p.secParam, p.replyBound + ((subParty.reply none).length + 2), p.corrupted⟩
  obtain ⟨bO, hbO, hleO⟩ := (WordInterface.net outerNet₂).exists_polyBounded_reply_take (n := 0)
  let c1 := (party.reply none).length + (subParty.reply none).length + 12
  refine ⟨fun p => 2 * bS (sh p) + 4 * bO p + c1, fun p s => inv (sh p) s.1,
    by growth_poly [hbS, hbO], fun p s hs => ?_, fun p q ⟨sS, C⟩ hs x hx => ?_⟩
  · supp_cases hs [UC.adaptiveHybridSim, adaptiveHybridSimMachine, ProbComp.eval_bind,
      ProbComp.eval_pure] with ⟨s0, hs0, rfl⟩
    exact hinit (sh p) s0 hs0
  · dsimp only
    have hpass := fun q₂ {r} hr =>
      reply_le_of_mem_lowerWith_query (WordInterface.net outerNet₂) hleO p q₂ (r := r) hr
    rcases q with ⟨i, ix⟩ | i | (qO | qS)
    · dsimp only [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run, StateT.lift] at hx
      supp_cases hx [bind_map_left, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure] with ⟨r, hr, rfl⟩
      have hl := hpass (.party i ix) hr
      rcases r with _ | _ | _
      · exact ⟨hl.trans (by omega), hs⟩
      all_goals exact ⟨show (party.reply none).length + 1 ≤ _ by omega, hs⟩
    · dsimp only [UC.adaptiveHybridSim] at hx
      rw [adaptiveHybridSimMachine_handle_corrupt] at hx
      split_ifs at hx
      · cases WordInterface.eq_of_mem_lowerWith_pure hx
        exact ⟨show 2 ≤ _ by omega, hs⟩
      · obtain ⟨y, hy, hx2⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
        obtain ⟨oR, hoR, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx2
        cases WordInterface.eq_of_mem_lowerWith_pure hret
        obtain ⟨hly, hiy⟩ := hstep (sh p) (.corrupt i) sS hs y
          (support_lowerWith_liftSimSubNet party raw subParty nq₂ dViewρ dView₂ _ _ _ hy)
        refine ⟨?_, hiy⟩
        have hlo := hpass (.corrupt i) hoR
        rcases oR with _ | (_ | repO) | _ <;> try exact show 2 ≤ _ by omega
        have hA : (encCorruptionReport Viewρ encViewρ repO.current.outer).length ≤ bO p := by
          change (true :: false :: true :: encProd
            (encProd (encCorruptionReport Viewρ encViewρ) (encCorruptionReport View₂ encView₂))
            (encSilentOption (encList (encAdaptiveHybridView Viewρ View₂ encViewρ encView₂)))
            ((repO.current.outer, repO.current.sub), repO.history)).length ≤ bO p at hlo
          enc_len at hlo ⊢
        exact (length_combineHybridCorruptRep_le party raw subParty nq₁ dViewρ dView₁
          repO.current.outer y.1 hA hly).trans (by omega)
    · dsimp only [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run, StateT.lift] at hx
      supp_cases hx [bind_map_left, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure] with ⟨r, hr, rfl⟩
      have hl := hpass (.net (.inl qO)) hr
      rcases r with _ | _ | (_ | _)
      all_goals first
        | exact ⟨hl.trans (by omega), hs⟩
        | exact ⟨show (party.reply none).length + 1 ≤ _ by omega, hs⟩
    · supp_cases hx [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨y, hy, rfl⟩
      obtain ⟨hly, hiy⟩ := hstep (sh p) (routedToAdaptiveNetQ qS) sS hs y
        (support_lowerWith_liftSimSubNet party raw subParty nq₂ dViewρ dView₂ _ _ _ hy)
      exact ⟨(length_toRoutedNetR_le party raw subParty nq₁ dViewρ dView₁ y.1 hly).trans
        (by omega), hiy⟩

end Cslib.Crypto.Protocols.UC
