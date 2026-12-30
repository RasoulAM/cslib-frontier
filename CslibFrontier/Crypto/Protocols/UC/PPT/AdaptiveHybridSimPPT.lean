/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT closure for `adaptiveHybridSim`

Original library infrastructure (no cited theorem) toward #6043, #8377, and #10521, extending
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition` in this library's fixed-party,
pull-based, snapshot adaptive-corruption word model. Proves lowered-support and strict oracle-PPT
closure for `liftSimSubNet` over `adaptiveOuterNetPort`, and lifts a subroutine simulator's
`PPTCertificate` through `adaptiveHybridSim` for any polynomial-time computable initial corruption
schedule.

No equivalence is claimed to the call-budget predicates (`PolyBounded`) of `UC.Adaptive`, nor to
Canetti's ITM adaptive UC model or write-once non-erasing storage ([Canetti2020], Section 7.1.1).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PPTCertificate.adaptiveHybridSim`: strict-PPT certificate lift for
  `adaptiveHybridSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.support_lowerWith_liftSimSubNet`,
  `Cslib.Crypto.Protocols.UC.isOraclePPTOn_lowerWith_liftSimSubNet`: lowered-support and strict
  oracle-PPT closure for `liftSimSubNet`.
* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsPPT.adaptiveHybridSim`: strict-PPT preservation
  under `adaptiveHybridSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.3 and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Strict-PPT closure for `liftSimSubNet` and `adaptiveHybridSim` -/

section HybridSimPPT

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ View₁ View₂ : Type}

private theorem liftSimSubNet_eq_simulate {α : Type} (expectedC : Finset (Fin n))
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂)
      (AdaptiveNetR SubOut NR₂ View₂)) α) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      expectedC prog =
    ProbOracleComp.simulate (fun
      | .party j x => toSubPartyReply <$> ProbOracleComp.query (.net (.inr (.inl (j, x))))
      | .net nq => toSubNetReply <$> ProbOracleComp.query (.net (.inr (.inr nq)))
      | .corrupt j =>
          if j ∈ expectedC then toSubCorruptReply <$> ProbOracleComp.query (.corrupt j)
          else pure (.corrupt none)) prog := by
  rw [liftSimSubNet, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun x => by
    rcases x with _ | (_ | _ | _) <;> rfl)

private def simSubReqWord (reqW : List Bool) : List Bool :=
  if !reqW.headD false then true :: true :: true :: false :: reqW.tail
  else if reqW.tail.headD false then true :: true :: true :: true :: reqW.tail.tail
  else reqW

private def simSubReplyWord (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (reqW u : List Bool) : List Bool :=
  if !reqW.headD false then
    if u.headD false && u.tail.headD false && u.tail.tail.headD false &&
        !u.tail.tail.tail.headD false then false :: u.tail.tail.tail.tail
    else false :: subParty.reply none
  else if reqW.tail.headD false then
    if u.headD false && u.tail.headD false && u.tail.tail.headD false &&
        u.tail.tail.tail.headD false then true :: true :: u.tail.tail.tail.tail
    else false :: subParty.reply none
  else if u.headD false && !u.tail.headD false && !u.tail.tail.isEmpty then
    true :: false :: true :: dropDelimited (undelimit u.tail.tail.tail)
  else [true, false]

private theorem simSubReplyWord_take_decode
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₂ : View₂ ↪ List Bool} (dView₂ : Decoder encView₂)
    (b : ℕ) (q : AdaptiveNetQ n SubIn NQ₂) (w : List Bool) :
    let subNet₂ := WordPort.adaptiveNet subParty nq₂ dView₂
    let outerNet₂ := adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂
    subNet₂.replyDecoder.decode
        ((simSubReplyWord subParty (subNet₂.query q) (w.take b)).take
          (b + ((subParty.reply none).length + 2))) =
      match q with
      | .party _ _ => toSubPartyReply (outerNet₂.replyDecoder.decode (w.take b))
      | .net _ => toSubNetReply (outerNet₂.replyDecoder.decode (w.take b))
      | .corrupt _ => toSubCorruptReply (outerNet₂.replyDecoder.decode (w.take b)) := by
  intro subNet₂ outerNet₂
  have hlen : ∀ u : List Bool, (simSubReplyWord subParty (subNet₂.query q) u).length ≤
      u.length + ((subParty.reply none).length + 2) := fun u => by
    rcases q with ⟨_, _⟩ | _ | _
    · rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
        simp only [simSubReplyWord, subNet₂, WordPort.adaptiveNet, WordPort.ofEquiv,
          WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map, Decoder.sum, encSum_inl,
          Function.Embedding.trans_apply, Equiv.coe_fn_mk, Equiv.toEmbedding_apply,
          List.headD, List.tail, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte] <;> enc_len
    · rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_, v⟩⟩⟩ <;>
        simp only [simSubReplyWord, subNet₂, WordPort.adaptiveNet, WordPort.ofEquiv,
          WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map, Decoder.sum, encSum_inl, encSum_inr,
          Function.Embedding.trans_apply, Equiv.coe_fn_mk, Equiv.toEmbedding_apply,
          List.headD, List.tail, List.isEmpty, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_nil,
          List.length_cons] <;> try omega
      have := (length_dropDelimited_le (undelimit v)).trans (length_undelimit_le v)
      omega
    · rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
        simp only [simSubReplyWord, subNet₂, WordPort.adaptiveNet, WordPort.ofEquiv,
          WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map, Decoder.sum, encSum_inr,
          Function.Embedding.trans_apply, Equiv.coe_fn_mk, Equiv.toEmbedding_apply,
          List.headD, List.tail, Bool.not_true, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte] <;> enc_len
  rw [List.take_of_length_le ((hlen (w.take b)).trans
    (Nat.add_le_add_right (List.length_take_le b w) _))]
  have hnone : subNet₂.replyDecoder.decode (false :: subParty.reply none) = .party none :=
    subNet₂.replyDecoder.decode_enc (.party none)
  rcases q with ⟨_, _⟩ | _ | _ <;>
    rcases w.take b with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
    first | rfl | exact hnone

/-- Library theorem (no cited result): lowering `liftSimSubNet` at reply bound `b` lands inside the
inner lowered support at reply bound `b + ((subParty.reply none).length + 2)`, mirroring
`support_lowerWith_liftSubNet` for adaptive hybrid simulators. -/
theorem support_lowerWith_liftSimSubNet {α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₂ : View₂ ↪ List Bool} (dView₂ : Decoder encView₂)
    (expectedC : Finset (Fin n)) (b : ℕ)
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂)
      (AdaptiveNetR SubOut NR₂ View₂)) α) :
    OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂)) b
        (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
          expectedC prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.adaptiveNet subParty nq₂ dView₂))
        (b + ((subParty.reply none).length + 2)) prog) := by
  have hq := simSubReplyWord_take_decode party net subParty nq₂ dViewρ dView₂ b
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, liftSimSubNet_eq_simulate,
    ProbOracleComp.simulate_simulate, ProbOracleComp.simulate, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.substitute_eq_interpret]
  unfold OracleComp.support
  rw [OracleComp.supportWith_interpret, OracleComp.supportWith_interpret]
  refine OracleComp.supportWith_mono (fun | .inl _ => subset_rfl | .inr q => ?_) prog
  intro v hv
  rcases q with ⟨j, x⟩ | j | nq <;> dsimp only [OracleComp.sumHandler] at hv ⊢
  · simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      Functor.map_map, OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
      Set.mem_univ, true_and] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    exact ⟨_, hq (.party j x) w⟩
  · split_ifs at hv
    · simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, Functor.map_map, OracleComp.mem_supportWith_map_iff,
        ProbOracleComp.supportWith_query, Set.mem_univ, true_and] at hv ⊢
      obtain ⟨w, rfl⟩ := hv
      exact ⟨_, hq (.corrupt j) w⟩
    · simp only [ProbOracleComp.simulate_pure, WordInterface.lowerQuery, Functor.map_map,
        OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query, Set.mem_univ,
        true_and] at hv ⊢
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hv
      refine ⟨[true, false], ?_⟩
      rw [List.take_of_length_le (show 2 ≤ b + ((subParty.reply none).length + 2) by omega)]
      rfl
  · simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      Functor.map_map, OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
      Set.mem_univ, true_and] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    exact ⟨_, hq (.net nq) w⟩

/-- Library theorem (no cited result): adapting a lowered strict oracle-PPT subroutine-simulator
program through `liftSimSubNet` preserves `IsOraclePPTOn`, shifting the inner reply bound by
`(subParty.reply none).length + 2`. -/
theorem isOraclePPTOn_lowerWith_liftSimSubNet {α β : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₂ : View₂ ↪ List Bool} (dView₂ : Decoder encView₂)
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : α → ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂)
      (AdaptiveNetR SubOut NR₂ View₂)) β}
    {expectedC : α → Finset (Fin n)} {r : α → ℕ}
    (hprog : IsOraclePPTOn (Operation := Unit) input output fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (WordPort.adaptiveNet subParty nq₂ dView₂))
        (r a + ((subParty.reply none).length + 2)) (prog a))
    (hC : ComputableInPolyTime expectedC input (encFinite (Finset (Fin n))))
    (hr : ComputableInPolyTime r input encUnary) :
    IsOraclePPTOn (Operation := Unit) input output fun a =>
      ProbOracleComp.lowerWith
        (WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂)) (r a)
        (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
          (expectedC a) (prog a)) := by
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  let c₀ := (subParty.reply none).length + 2
  let skip (a : α) (w : List Bool) : Bool :=
    w.headD false && !w.tail.headD false &&
      !decide ((Decoder.finite (Fin n)).decode w.tail.tail ∈ expectedC a)
  let hdl (a : α) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
    if skip a req.2 then pure [true, false]
    else simSubReplyWord subParty req.2 <$> (List.take (r a) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), simSubReqWord req.2))
  let EIn := encProd input (encProd (encFinite Unit) encBits)
  have hhdl : IsOraclePPTOn EIn encBits (fun pair => hdl pair.1 pair.2) :=
    IsOraclePPTOn.cond (by realize_ppt [skip, EIn])
      (ComputableInPolyTime.const [true, false]).isOraclePPTOn
      ((IsOraclePPTOn.query_take (Operation := Unit) ()
        (by realize_ppt [simSubReqWord, EIn]) (by realize_ppt [EIn])).map_with
        (by realize_ppt [simSubReplyWord, EIn]))
  refine (hprog.isOraclePPTOn_simulate (operationEncoding := encFinite Unit) (handler := hdl)
    (prepare := id) .id' hhdl).of_eq fun a => ?_
  dsimp only [id_eq]
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, liftSimSubNet_eq_simulate,
    ProbOracleComp.simulate_simulate]
  refine (ProbOracleComp.simulate_simulate (handler' := hdl a)
    (handler := (WordInterface.net (WordPort.adaptiveNet subParty nq₂ dView₂)).lowerQuery
      (r a + c₀)) (program := prog a)).trans ?_
  congr 1 with q : 1
  have hdec := simSubReplyWord_take_decode party net subParty nq₂ dViewρ dView₂ (r a)
  match q with
  | .party j x =>
    simp only [WordInterface.lowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      hdl, Functor.map_map]
    change (fun w => _) <$> ProbOracleComp.query ((), simSubReqWord _) = _
    exact congrArg (· <$> _) (funext (hdec (.party j x)))
  | .net nq =>
    simp only [WordInterface.lowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      hdl, Functor.map_map]
    change (fun w => _) <$> ProbOracleComp.query ((), simSubReqWord _) = _
    exact congrArg (· <$> _) (funext (hdec (.net nq)))
  | .corrupt j =>
    have hsk : skip a ((WordPort.adaptiveNet subParty nq₂ dView₂).query (.corrupt j)) =
        !decide (j ∈ expectedC a) := by
      simp [skip, WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
        Decoder.map, Decoder.sum, (Decoder.finite (Fin n)).decode_enc]
    refine (ProbOracleComp.simulate_map _ _ _).trans ((congrArg (_ <$> ·)
      ((ProbOracleComp.simulate_map _ _ _).trans
        (congrArg (_ <$> ·) (ProbOracleComp.simulate_query _ _)))).trans ?_)
    change (WordPort.adaptiveNet subParty nq₂ dView₂).replyDecoder.decode <$>
      (List.take (r a + c₀) <$>
        hdl a ((), (WordPort.adaptiveNet subParty nq₂ dView₂).query (.corrupt j))) = _
    dsimp only [hdl]
    rw [hsk]
    by_cases hj : j ∈ expectedC a
    · simp only [hj, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        WordInterface.lowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
        Functor.map_map]
      exact congrArg (· <$> _) (funext (hdec (.corrupt j)))
    · simp only [hj, decide_false, Bool.not_false, ↓reduceIte, map_pure,
        ProbOracleComp.simulate_pure]
      rw [List.take_of_length_le (l := [true, false]) (show 2 ≤ r a + c₀ by omega)]
      rfl

private def routedReqWord (u : List Bool) : List Bool :=
  if !u.headD false then false :: u.tail else true :: true :: u.tail

private theorem decode_routedReqWord (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq₁ : WordPort NQ₁ NR₁) {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (u : List Bool) :
    (WordPort.adaptiveNet subParty nq₁ dView₁).queryDecoder.decode (routedReqWord u) =
      routedToAdaptiveNetQ ((WordPort.sum subParty nq₁).queryDecoder.decode u) := by
  rcases u with _ | ⟨_ | _, _⟩ <;> rfl

private def simCombineCorruptWord (rW oW : List Bool) : List Bool :=
  if oW.headD false && !oW.tail.headD false && !oW.tail.tail.isEmpty &&
      rW.headD false && !rW.tail.headD false && !rW.tail.tail.isEmpty then
    true :: false :: true :: delimit (delimit (undelimit (undelimit oW.tail.tail.tail)) ++
      rW.tail.tail.tail)
  else [true, false]

private def simToRoutedWord (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (rW : List Bool) : List Bool :=
  if !rW.headD false then true :: true :: true :: false :: rW.tail
  else if !rW.tail.headD false then true :: true :: true :: false :: subParty.reply none
  else true :: true :: true :: true :: rW.tail.tail

private abbrev SimCall := PPTParam 0 × (Unit × List Bool) × List Bool

private noncomputable abbrev encSimCall : SimCall ↪ List Bool :=
  encHandlerCall (encPPTParam 0) (encFinite Unit) encBits

private noncomputable abbrev encSimPair (n : ℕ) : List Bool × Finset (Fin n) ↪ List Bool :=
  encProd encBits (encFinite (Finset (Fin n)))

private noncomputable abbrev simStateCodec {S : Type} (inner : WordCodec S) :
    WordCodec (S × Finset (Fin n)) :=
  inner.prod (WordCodec.ofDecoder (Decoder.finite (Finset (Fin n))))

private theorem computable_simStateNorm {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin 0) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ComputableInPolyTime (fun x : PPTParam 0 × List Bool =>
      let c := simStateCodec (n := n) (cert.codec x.1.secParam ∅)
      c.enc (c.decode x.2)) (encProd (encPPTParam 0) encBits) encBits :=
  WordCodec.normalize_prod (fun p : PPTParam 0 => cert.codec p.secParam ∅)
    (fun _ => WordCodec.ofDecoder (Decoder.finite (Finset (Fin n))))
    (cert.normalize.of_enc_eq fun x => by rw [Subsingleton.elim x.1.corrupted ∅])
    (WordCodec.computable_normalize_ofDecoder (Decoder.finite (Finset (Fin n))))

private theorem computable_simCallNorm {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin 0) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ComputableInPolyTime (fun x : SimCall =>
      let c := simStateCodec (n := n) (cert.codec x.1.secParam ∅)
      c.enc (c.decode x.2.2)) encSimCall encBits :=
  (computable_simStateNorm (n := n) cert).comp (by realize_ppt [encSimCall, encHandlerCall] :
    ComputableInPolyTime (fun x : SimCall => (x.1, x.2.2)) encSimCall _)

section SimCert

variable {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂}
  {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
  {encView₁ : View₁ ↪ List Bool} {dView₁ : Decoder encView₁}
  {encView₂ : View₂ ↪ List Bool} {dView₂ : Decoder encView₂}
  {S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}

private abbrev SimSubCert
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq₁ : WordPort NQ₁ NR₁) (nq₂ : WordPort NQ₂ NR₂)
    (dView₁ : Decoder encView₁) (dView₂ : Decoder encView₂)
    (S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :=
  PPTCertificate (n := 0) (fun κ _ => S.machine κ)
    (WordInterface.net (WordPort.adaptiveNet subParty nq₂ dView₂))
    (WordInterface.net (WordPort.adaptiveNet subParty nq₁ dView₁))

private theorem isOraclePPTOn_simOuterQuery {α : Type} {encIn : α ↪ List Bool}
    (o₂ : WordPort (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
    (q : α → AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
    (qW : α → List Bool) (lim : α → ℕ) (f : α → List Bool → List Bool × List Bool)
    (hqW : ComputableInPolyTime qW encIn encBits) (hqEq : ∀ a, o₂.query (q a) = qW a)
    (hlim : ComputableInPolyTime lim encIn encUnary)
    (hf : ComputableInPolyTime (fun z : α × List Bool => f z.1 z.2)
      (encProd encIn encBits) (encProd encBits encBits))
    {β : α → Type} (encOut : ∀ a, β a → List Bool × List Bool)
    (g : ∀ a, AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)
      (AdaptiveHybridView Viewρ View₂) → β a)
    (hg : ∀ a r, f a (o₂.reply r) = encOut a (g a r)) :
    IsOraclePPTOn (Operation := Unit) encIn (encProd encBits encBits) fun a =>
      encOut a <$> ProbOracleComp.lowerWith (WordInterface.net o₂) (lim a)
        (ProbOracleComp.query (q a) >>= fun r => pure (g a r)) :=
  (((WordInterface.net o₂).isOraclePPTOn_lowerWith_query (query := q) (limit := lim) (.const ())
    (hqW.of_enc_eq hqEq) hlim).map_with hf).of_eq fun a => by
      simp only [bind_pure_comp, ProbOracleComp.lowerWith_map, Functor.map_map]
      exact congrArg (· <$> _) (funext (hg a))

private noncomputable abbrev simEncOut
    (cert : SimSubCert subParty nq₁ nq₂ dView₁ dView₂ S) (x : SimCall)
    (res : AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) ×
      ((S.machine x.1.secParam).State × Finset (Fin n))) : List Bool × List Bool :=
  ((adaptiveOuterNetPort party net subParty nq₁ dViewρ dView₁).reply res.1,
    (simStateCodec (n := n) (cert.codec x.1.secParam ∅)).enc res.2)

private theorem isOraclePPTOn_simInnerBind
    (cert : SimSubCert subParty nq₁ nq₂ dView₁ dView₂ S)
    (reqOf : List Bool → List Bool) (hreq : ComputableInPolyTime reqOf encBits encBits)
    (qS : SimCall → AdaptiveNetQ n SubIn NQ₁)
    (hqS : ∀ x, (WordPort.adaptiveNet subParty nq₁ dView₁).queryDecoder.decode
      (reqOf x.2.1.2) = qS x)
    (expC : SimCall → Finset (Fin n))
    (hexp : ComputableInPolyTime expC encSimCall (encFinite (Finset (Fin n))))
    (cont : SimCall → List Bool × List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (hcont : IsOraclePPTOn (encProd encSimCall (encProd encBits encBits)) (encProd encBits encBits)
      fun z => cont z.1 z.2)
    (k : ∀ x, AdaptiveNetR SubOut NR₁ View₁ × (S.machine x.1.secParam).State →
      ProbOracleComp (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) ×
          ((S.machine x.1.secParam).State × Finset (Fin n))))
    (hk : ∀ x res, cont x ((WordPort.adaptiveNet subParty nq₁ dView₁).reply res.1,
        (cert.codec x.1.secParam ∅).enc res.2) =
      simEncOut (party := party) (net := net) (dViewρ := dViewρ) cert x <$>
        ProbOracleComp.lowerWith
          (WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂))
          x.1.replyBound (k x res)) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits) fun x =>
      simEncOut (party := party) (net := net) (dViewρ := dViewρ) cert x <$>
        ProbOracleComp.lowerWith
          (WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂))
          x.1.replyBound
          (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
            (expC x) (((S.machine x.1.secParam).handle (qS x)).run
              ((cert.codec x.1.secParam ∅).decode (undelimit x.2.2))) >>= k x) := by
  let c₀ := (subParty.reply none).length + 2
  let subNet₁ := WordPort.adaptiveNet subParty nq₁ dView₁
  let iO := WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂)
  let pr (x : SimCall) :=
    (fun res => (subNet₁.reply res.1, (cert.codec x.1.secParam ∅).enc res.2)) <$>
      ((S.machine x.1.secParam).handle (subNet₁.queryDecoder.decode (reqOf x.2.1.2))).run
        ((cert.codec x.1.secParam ∅).decode (undelimit x.2.2))
  have hIn := isOraclePPTOn_lowerWith_liftSimSubNet party net subParty nq₂ dViewρ dView₂
    (prog := pr) (r := fun x => x.1.replyBound)
    ((cert.handle.preprocess (prepare := fun x : SimCall =>
      (⟨x.1.secParam, x.1.replyBound + c₀, ∅⟩, ((), reqOf x.2.1.2), undelimit x.2.2))
      (by realize_ppt [encSimCall, encHandlerCall, c₀])).of_eq fun _ => by
        simp only [wordHandle, pr, ProbOracleComp.lowerWith_map]
        rfl)
    hexp (by realize_ppt [encSimCall, encHandlerCall])
  refine (hIn.bind_with (second := cont) hcont).of_eq fun x => ?_
  have hL : ProbOracleComp.lowerWith iO x.1.replyBound (liftSimSubNet (expC x) (pr x)) =
      (fun res => (subNet₁.reply res.1, (cert.codec x.1.secParam ∅).enc res.2)) <$>
        ProbOracleComp.lowerWith iO x.1.replyBound (liftSimSubNet (expC x)
          (((S.machine x.1.secParam).handle (qS x)).run
            ((cert.codec x.1.secParam ∅).decode (undelimit x.2.2)))) := by
    dsimp only [pr, subNet₁]
    rw [hqS x, liftSimSubNet, OracleComp.interpret_map, ProbOracleComp.lowerWith_map,
      ← liftSimSubNet]
  refine (congrArg (· >>= _) hL).trans ((bind_map_left _ _ _).trans ?_)
  exact (bind_congr (hk x)).trans
    ((congrArg (_ <$> ·) (ProbOracleComp.lowerWith_bind iO _ _ _)).trans (map_bind _ _ _)).symm

private noncomputable abbrev simBranch
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (cert : SimSubCert subParty nq₁ nq₂ dView₁ dView₂ S)
    (x : SimCall) (q : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁)) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  simEncOut (party := party) (net := net) (dViewρ := dViewρ) cert x <$>
    ProbOracleComp.lowerWith
      (WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂))
      x.1.replyBound
      (((adaptiveHybridSimMachine mode (C₀ x.1.secParam) (S.machine x.1.secParam)).handle q).run
        ((simStateCodec (n := n) (cert.codec x.1.secParam ∅)).decode x.2.2))

private theorem isOraclePPTOn_simCorrupt [Nonempty (Fin n)] (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n)) (cert : SimSubCert subParty nq₁ nq₂ dView₁ dView₂ S) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits) fun x =>
      simBranch (party := party) (net := net) (dViewρ := dViewρ) mode C₀ cert x
        (.corrupt ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail)) := by
  let dC := Decoder.finite (Finset (Fin n))
  let idx (x : SimCall) : Fin n := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
  let nextC (x : SimCall) : Finset (Fin n) := insert (idx x) (dC.decode (dropDelimited x.2.2))
  let o₂ := adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂
  let fC (x : SimCall) (res : List Bool × List Bool) (oW : List Bool) :=
    (simCombineCorruptWord res.1 oW, encSimPair n (res.2, nextC x))
  have hAct := isOraclePPTOn_simInnerBind (party := party) (net := net) (dViewρ := dViewρ) cert
    (fun w => true :: false :: w.tail.tail) (by realize_ppt) (fun x => .corrupt (idx x))
    (fun _ => rfl) nextC (by realize_ppt [nextC, idx, dC, encSimCall, encHandlerCall])
    (fun x res => id <$> ProbOracleComp.lowerWith (WordInterface.net o₂) x.1.replyBound
      (ProbOracleComp.query (.corrupt (idx x)) >>= fun r => pure (fC x res (o₂.reply r))))
    (isOraclePPTOn_simOuterQuery (encIn := encProd encSimCall (encProd encBits encBits)) o₂
      (fun z => .corrupt (idx z.1)) (fun z => true :: false :: encFinite (Fin n) (idx z.1))
      (·.1.1.replyBound) (fun z => fC z.1 z.2) (by realize_ppt [idx, encSimCall, encHandlerCall])
      (fun _ => rfl) (by realize_ppt [encSimCall, encHandlerCall]) (by realize_ppt [fC,
        simCombineCorruptWord, encSimPair, nextC, idx, dC, encSimCall, encHandlerCall])
      (fun _ => id) (fun z r => fC z.1 z.2 (o₂.reply r)) (fun _ _ => rfl))
    (fun x res => ProbOracleComp.query (.corrupt (idx x)) >>= fun oR =>
      pure (.corrupt (combineSimCorruptRep res.1 oR), (res.2, nextC x))) fun x ⟨r, _⟩ => by
      simp only [bind_pure_comp, ProbOracleComp.lowerWith_map, Functor.map_map]
      refine (id_map _).trans (congrArg (· <$> ProbOracleComp.lowerWith (WordInterface.net o₂)
        x.1.replyBound (ProbOracleComp.query (.corrupt (idx x)))) ?_)
      refine funext fun oR => Prod.ext ?_ rfl
      match oR, r with
      | .party _, _ | .corrupt none, _ | .net _, _ | .corrupt (some _), .party _
      | .corrupt (some _), .corrupt none | .corrupt (some _), .net _ => rfl
      | .corrupt (some ⟨⟨oO, oS⟩, oH⟩), .corrupt (some rS) =>
        change true :: false :: true :: delimit (delimit (undelimit (undelimit (delimit (delimit
            (encCorruptionReport Viewρ encViewρ oO) ++ encCorruptionReport View₂ encView₂ oS) ++
            encSilentOption (encList (encAdaptiveHybridView Viewρ View₂ encViewρ encView₂)) oH))) ++
            encCorruptionReport View₁ encView₁ rS) = true :: false :: true :: (delimit (delimit
            (encCorruptionReport Viewρ encViewρ oO) ++ encCorruptionReport View₁ encView₁ rS) ++ [])
        rw [undelimit_delimit_append, undelimit_delimit_append, List.append_nil]
  refine (IsOraclePPTOn.cond (condition := fun x : SimCall =>
      decide (mode = .static) && !decide (idx x ∈ dC.decode (dropDelimited x.2.2)))
    (by realize_ppt [idx, dC, encSimCall, encHandlerCall])
    ((ComputableInPolyTime.const [true, false]).prod
      (computable_simCallNorm (n := n) cert)).isOraclePPTOn hAct).of_eq fun x => ?_
  dsimp only [simBranch, simStateCodec, WordCodec.prod, WordCodec.ofDecoder, dC, idx, nextC]
  rw [adaptiveHybridSimMachine_handle_corrupt]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  split_ifs <;> rfl

private theorem isOraclePPTOn_adaptiveHybridSim_handle (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n)) (cert : SimSubCert subParty nq₁ nq₂ dView₁ dView₂ S) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits) fun x =>
      simBranch (party := party) (net := net) (dViewρ := dViewρ) mode C₀ cert x
        ((adaptiveOuterNetPort party net subParty nq₁ dViewρ dView₁).queryDecoder.decode
          x.2.1.2) := by
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  let o₁ := adaptiveOuterNetPort party net subParty nq₁ dViewρ dView₁
  let o₂ := adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂
  let cOf (x : SimCall) := (Decoder.finite (Finset (Fin n))).decode (dropDelimited x.2.2)
  let sc (x : SimCall) := simStateCodec (n := n) (cert.codec x.1.secParam ∅)
  let mkPass (q : SimCall → _) qW (hqW : ComputableInPolyTime qW _ _)
      (hqEq : ∀ x, o₂.query (q x) = qW x) rW (hr : ComputableInPolyTime rW encBits encBits)
      (g : _ → _) (hg : ∀ r, rW (o₂.reply r) = o₁.reply (g r)) :=
    isOraclePPTOn_simOuterQuery (encIn := encSimCall) o₂ q qW (fun x => x.1.replyBound)
      (fun x u => (rW u, (sc x).enc ((sc x).decode x.2.2))) hqW hqEq
      (by realize_ppt [encSimCall, encHandlerCall])
      ((hr.comp (.snd _ _)).prod ((computable_simCallNorm (n := n) cert).comp (.fst _ _)))
      (simEncOut cert) (fun x r => (g r, (sc x).decode x.2.2)) (fun _ r => Prod.ext (hg r) rfl)
  have hSub := isOraclePPTOn_simInnerBind (party := party) (net := net) (dViewρ := dViewρ) cert
    (fun w => routedReqWord w.tail.tail.tail) (by realize_ppt [routedReqWord])
    (fun x => routedToAdaptiveNetQ ((subParty.sum nq₁).queryDecoder.decode x.2.1.2.tail.tail.tail))
    (fun x => decode_routedReqWord subParty nq₁ dView₁ x.2.1.2.tail.tail.tail)
    cOf (by realize_ppt [cOf, encSimCall, encHandlerCall])
    (fun x res => pure (simToRoutedWord subParty res.1, encSimPair n (res.2, cOf x)))
    (by realize_ppt [simToRoutedWord, encSimPair, cOf, encSimCall, encHandlerCall])
    (fun x res => pure (.net (.inr res.1.toRoutedNetR), (res.2, cOf x)))
    (fun _ ⟨r, _⟩ => by rcases r with _ | _ | _ <;> rfl)
  have hN := mkPass (fun x => .net (.inl (net.queryDecoder.decode x.2.1.2.tail.tail.tail)))
    (fun x => true :: true :: false :: net.query (net.queryDecoder.decode x.2.1.2.tail.tail.tail))
    (by realize_ppt [encSimCall, encHandlerCall]) (fun _ => rfl)
    (fun u => if u.headD false && u.tail.headD false && !u.tail.tail.headD false then u
      else false :: party.reply none) (by realize_ppt) toOuterNetReply
    (fun r => by rcases r with _ | _ | (_ | _) <;> rfl)
  have hP := mkPass (fun x => Function.uncurry .party (party.queryDecoder.decode x.2.1.2.tail))
    (fun x => false :: party.query (party.queryDecoder.decode x.2.1.2.tail))
    (by realize_ppt [encSimCall, encHandlerCall]) (fun _ => rfl)
    (fun u => if !u.headD false then u else false :: party.reply none) (by realize_ppt)
    toOuterPartyReply (fun r => by rcases r with _ | _ | _ <;> rfl)
  refine (IsOraclePPTOn.cond (condition := fun x : SimCall => x.2.1.2.headD false)
    (by realize_ppt [encSimCall, encHandlerCall])
    (IsOraclePPTOn.cond (condition := fun x : SimCall => x.2.1.2.tail.headD false)
      (by realize_ppt [encSimCall, encHandlerCall])
      (IsOraclePPTOn.cond (condition := fun x : SimCall => x.2.1.2.tail.tail.headD false)
        (by realize_ppt [encSimCall, encHandlerCall]) hSub hN)
      (isOraclePPTOn_simCorrupt (party := party) (net := net) (dViewρ := dViewρ) mode C₀ cert))
    hP).of_eq fun ⟨_, ⟨⟨⟩, w⟩, _⟩ => by
      rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> rfl

private theorem adaptiveHybridSim_preserve (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (cert : SimSubCert subParty nq₁ nq₂ dView₁ dView₂ S) (p : PPTParam 0)
    (w : List Bool) (sS : (S.machine p.secParam).State) (C : Finset (Fin n))
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (fun κ _ => (UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) mode C₀ S).machine κ)
      (WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂))
      (WordInterface.net (adaptiveOuterNetPort party net subParty nq₁ dViewρ dView₁))
      (fun κ _ => simStateCodec (n := n) (cert.codec κ ∅)) p ((), w)
      ((simStateCodec (n := n) (cert.codec p.secParam ∅)).enc (sS, C)))) :
    let p' := PPTParam.mk p.secParam (p.replyBound + ((subParty.reply none).length + 2)) p.corrupted
    let sc := simStateCodec (n := n) (cert.codec p.secParam ∅)
    res.2.length ≤ (sc.enc (sS, C)).length +
      (2 * (cert.growth p' (routedReqWord w.tail.tail.tail) + cert.growth p' w) +
        Nat.card (Finset (Fin n))) := by
  intro p' sc
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  let subNet₁ := WordPort.adaptiveNet subParty nq₁ dView₁
  let iO := WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂)
  let o₁ := adaptiveOuterNetPort party net subParty nq₁ dViewρ dView₁
  have hinner (rw : List Bool) (C' : Finset (Fin n)) {y}
      (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iO p.replyBound
        (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
          C' (((S.machine p.secParam).handle (subNet₁.queryDecoder.decode rw)).run sS)))) :
      (sc.enc (y.2, C')).length ≤ (sc.enc (sS, C)).length +
        (2 * cert.growth p' rw + Nat.card (Finset (Fin n))) := by
    have h1 := cert.preserve p' ((), rw) sS _ <| by
      rw [wordHandle, (cert.codec p'.secParam p'.corrupted).decode_enc,
        OracleComp.mem_supportWith_map_iff]
      exact ⟨y, support_lowerWith_liftSimSubNet party net subParty nq₂ dViewρ dView₂ C'
        p.replyBound _ hy, rfl⟩
    have hC' := (length_encFinite_lt C').le
    rw [show p'.corrupted = ∅ from Subsingleton.elim _ _] at h1
    dsimp only [p', sc, simStateCodec, WordCodec.prod, WordCodec.ofDecoder] at h1 ⊢
    enc_len
  have hres' : res ∈ OracleComp.support ((fun y => (o₁.reply y.1, sc.enc y.2)) <$>
      ProbOracleComp.lowerWith iO p.replyBound
        (((adaptiveHybridSimMachine mode (C₀ p.secParam) (S.machine p.secParam)).handle
          (o₁.queryDecoder.decode w)).run (sc.decode (sc.enc (sS, C))))) := hres
  rw [sc.decode_enc] at hres'
  obtain ⟨⟨_, s'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres'
  have hcor (w' : List Bool) (i : Fin n) {r'}
      (hy' : (r', s') ∈ OracleComp.support (ProbOracleComp.lowerWith iO p.replyBound
        (((adaptiveHybridSimMachine mode (C₀ p.secParam) (S.machine p.secParam)).handle
          (.corrupt i)).run (sS, C)))) (hd : subNet₁.queryDecoder.decode w' = .corrupt i) :
      (sc.enc s').length ≤ (sc.enc (sS, C)).length +
        (2 * cert.growth p' w' + Nat.card (Finset (Fin n))) := by
    rw [adaptiveHybridSimMachine_handle_corrupt] at hy'
    split_ifs at hy'
    · exact (Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy')).2.symm ▸ Nat.le_add_right _ _
    · obtain ⟨y, hy1, hy2⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy'
      obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy2
      exact (Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)).2.symm ▸
        hinner w' _ (hd.symm ▸ hy1)
  dsimp only
  let dF := (Decoder.finite (Fin n)).decode
  match w with
  | [] | false :: _ | [true, true] | true :: true :: false :: _ =>
    obtain ⟨_, _, hret⟩ :=
      (WordInterface.mem_lowerWith_bind_iff (k := fun a => pure (a, (sS, C)))).mp hy
    exact (Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)).2.symm ▸ Nat.le_add_right _ _
  | [true] => exact (hcor [true] (dF []) hy rfl).trans (by omega)
  | true :: false :: u => exact (hcor (true :: false :: u) (dF u) hy rfl).trans (by omega)
  | true :: true :: true :: u =>
    obtain ⟨y, hy1, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    dsimp only [List.tail]
    exact (Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)).2.symm ▸
      (hinner (routedReqWord u) C
        ((decode_routedReqWord subParty nq₁ dView₁ u).symm ▸ hy1)).trans (by omega)

end SimCert

/-- Library construction (no cited definition): lift a subroutine simulator's `PPTCertificate`
through `adaptiveHybridSim` for any polynomial-time computable initial corruption schedule `C₀`. -/
@[expose] noncomputable def PPTCertificate.adaptiveHybridSim
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq₁ : WordPort NQ₁ NR₁) (nq₂ : WordPort NQ₂ NR₂)
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    {encView₂ : View₂ ↪ List Bool} (dView₂ : Decoder encView₂)
    {S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    (cert : PPTCertificate (n := 0) (fun κ _ => S.machine κ)
      (WordInterface.net (WordPort.adaptiveNet subParty nq₂ dView₂))
      (WordInterface.net (WordPort.adaptiveNet subParty nq₁ dView₁))) :
    PPTCertificate (n := 0)
      (fun κ _ => (UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) mode C₀ S).machine κ)
      (WordInterface.net (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂))
      (WordInterface.net (adaptiveOuterNetPort party net subParty nq₁ dViewρ dView₁)) where
  codec κ _ := (cert.codec κ ∅).prod (WordCodec.ofDecoder (Decoder.finite (Finset (Fin n))))
  init := by
    refine (cert.init.map_with (f := fun p w => encSimPair n (w, C₀ p.secParam))
      (by realize_ppt [encSimPair])).congr fun p => ?_
    simp only [UC.adaptiveHybridSim, adaptiveHybridSimMachine, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
      Function.comp_def]
    rw [Subsingleton.elim p.corrupted ∅]
    rfl
  normalize := by exact computable_simStateNorm (n := n) cert
  growth p w :=
    let p' : PPTParam 0 :=
      ⟨p.secParam, p.replyBound + ((subParty.reply none).length + 2), p.corrupted⟩
    let u := w.tail.tail.tail
    let rw := if !u.headD false then false :: u.tail else true :: true :: u.tail
    2 * (cert.growth p' rw + cert.growth p' w) + Nat.card (Finset (Fin n))
  growth_poly := by
    have hr : ∀ u : List Bool,
        (if !u.headD false then false :: u.tail else true :: true :: u.tail).length ≤
          u.length + 2 := fun u => by
      split_ifs <;> simp only [List.length_cons, List.length_tail] <;> omega
    growth_poly [cert.growth_poly, hr, List.length_tail]
  handle := by exact isOraclePPTOn_adaptiveHybridSim_handle mode C₀ cert
  preserve := fun p ⟨⟨⟩, w⟩ ⟨sS, C⟩ res hres => by
    exact adaptiveHybridSim_preserve mode C₀ cert p w sS C res hres

/-- Library theorem (no cited result): `adaptiveHybridSim` preserves `AdaptiveAdversary.IsPPT` for
every polynomial-time computable initial corruption schedule `C₀`. -/
theorem AdaptiveAdversary.IsPPT.adaptiveHybridSim
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂}
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} {dView₁ : Decoder encView₁}
    {encView₂ : View₂ ↪ List Bool} {dView₂ : Decoder encView₂}
    {S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    (hS : S.IsPPT (WordPort.adaptiveNet subParty nq₂ dView₂)
      (WordPort.adaptiveNet subParty nq₁ dView₁)) :
    (UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ S).IsPPT
      (adaptiveOuterNetPort party net subParty nq₂ dViewρ dView₂)
      (adaptiveOuterNetPort party net subParty nq₁ dViewρ dView₁) :=
  let ⟨cert⟩ := hS
  ⟨cert.adaptiveHybridSim mode hC₀ party net subParty nq₁ nq₂ dViewρ dView₁ dView₂⟩

end HybridSimPPT

end Cslib.Crypto.Protocols.UC
