/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveHybridSim.Words
public import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# One activation of `adaptiveHybridSim` on words

Internal branch programs for one `adaptiveHybridSim` activation, their agreement with the typed
machine, their strict oracle-PPT certificates, and the encoded-state bound, under
`Cslib.Crypto.Protocols.UC.AdaptiveHybridSimInternal`. Privately imported by
`PPT.AdaptiveHybridSim` and never re-exported on its public surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AdaptiveHybridSimInternal

open Probability Turing.MultiTapeTM

noncomputable section

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ : Type}
  {encViewρ : Viewρ ↪ List Bool} {encView₁ : View₁ ↪ List Bool} {encView₂ : View₂ ↪ List Bool}
  (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
  (dViewρ : Decoder encViewρ) {dView₁ : Decoder encView₁} {dView₂ : Decoder encView₂}
  {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
  (cert : PPTCertificate (n := 0) (fun κ _ => S_D.machine κ)
    (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂))
    (WordInterface.net (WordPort.adaptiveNet sub subNet₁ dView₁)))

/-! ### Branch programs -/

/-- State codec: the subroutine simulator's state, then the expected corruption set. -/
abbrev simCodec (κ : ℕ) : WordCodec ((S_D.machine κ).State × Finset (Fin n)) :=
  (cert.codec κ ∅).prod (setCodec n)

/-- Word programs calling the network port `port` and returning a reply and a state word. -/
abbrev WordComp {Q R : Type} (port : WordPort Q R) : Type :=
  FunctionOracleComp (WordInterface.net port).Channel (List Bool × List Bool)

/-- Forward the query word `q`, translate the reply by `f`, and keep the state. -/
private def passCall (q : List Bool) (f : List Bool → List Bool) (p : PPTParam 0) (st : List Bool) :
    WordComp (simOuterNetPort party raw sub subNet₂ dViewρ dView₂) :=
  (fun w => (f (List.take p.replyBound w),
      (simCodec cert p.secParam).enc ((simCodec cert p.secParam).decode st))) <$>
    ProbOracleComp.query ((), q)

/-- Run the subroutine simulator on `q` through `liftSimSubNet C`, returning its reply word and its
state word. -/
private def subCall (C : Finset (Fin n)) (q : AdaptiveNetQ n SubIn NQ₁) (p : PPTParam 0)
    (st : List Bool) :
    WordComp (simOuterNetPort party raw sub subNet₂ dViewρ dView₂) :=
  (fun y => ((WordPort.adaptiveNet sub subNet₁ dView₁).reply y.1,
      (cert.codec p.secParam ∅).enc y.2)) <$>
    ProbOracleComp.lowerWith
      (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂)) p.replyBound
      (liftSimSubNet C (((S_D.machine p.secParam).handle q).run
        ((cert.codec p.secParam ∅).decode (undelimit st))))

/-- Corrupt `i` in the subroutine and then in the outer protocol, with expected corruptions `C`. -/
private def corruptCall (C : Finset (Fin n)) (i : Fin n) (p : PPTParam 0) (st : List Bool) :
    WordComp (simOuterNetPort party raw sub subNet₂ dViewρ dView₂) := do
  let y ← subCall party raw dViewρ cert C (.corrupt i) p st
  let w ← ProbOracleComp.query ((), true :: false :: encFinite (Fin n) i)
  pure (combineSimCorruptRepWord dViewρ dView₁ y.1 (List.take p.replyBound w),
    encProd encBits encBits (y.2, (setCodec n).enc C))

/-- Forward a subroutine-network query and re-encode the reply for the composed port. -/
private def routedCall (q : AdaptiveNetQ n SubIn NQ₁) (p : PPTParam 0) (st : List Bool) :
    WordComp (simOuterNetPort party raw sub subNet₂ dViewρ dView₂) :=
  let C := (setCodec n).decode (dropDelimited st)
  (fun y => (toRoutedReplyWord sub y.1, encProd encBits encBits (y.2, (setCodec n).enc C))) <$>
    subCall party raw dViewρ cert C q p st

/-- Answer a `.corrupt i` query. -/
private def corruptQuery (i : Fin n) (p : PPTParam 0) (st : List Bool) :
    WordComp (simOuterNetPort party raw sub subNet₂ dViewρ dView₂) :=
  let C := (setCodec n).decode (dropDelimited st)
  if mode = .static ∧ i ∉ C then
    pure ([true, false], (simCodec cert p.secParam).enc ((simCodec cert p.secParam).decode st))
  else corruptCall party raw dViewρ cert (insert i C) i p st

/-- One activation of `adaptiveHybridSim` on words, branching on the query's tag bits. -/
def simWord [Nonempty (Fin n)] (p : PPTParam 0) (w st : List Bool) :
    WordComp (simOuterNetPort party raw sub subNet₂ dViewρ dView₂) :=
  if w.headD false then
    if w.tail.headD false then
      if w.tail.tail.headD false then
        routedCall party raw dViewρ cert
          ((WordPort.adaptiveNet sub subNet₁ dView₁).queryDecoder.decode
            (if w.tail.tail.tail.headD false then true :: true :: w.tail.tail.tail.tail
              else false :: w.tail.tail.tail.tail)) p st
      else passCall party raw dViewρ cert
        (true :: true :: false :: raw.query (raw.queryDecoder.decode w.tail.tail.tail))
        (toOuterNetReplyWord party raw) p st
    else corruptQuery mode party raw dViewρ cert ((Decoder.finite (Fin n)).decode w.tail.tail) p st
  else passCall party raw dViewρ cert (false :: party.query (party.queryDecoder.decode w.tail))
    (toOuterPartyReplyWord party) p st

/-! ### Agreement with the typed machine -/

/-- One typed `adaptiveHybridSim` activation with encoded reply and state. -/
private def typedStep (q : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁)) (p : PPTParam 0)
    (st : List Bool) : WordComp (simOuterNetPort party raw sub subNet₂ dViewρ dView₂) :=
  (fun res => ((simOuterNetPort party raw sub subNet₁ dViewρ dView₁).reply res.1,
      (simCodec cert p.secParam).enc res.2)) <$>
    ProbOracleComp.lowerWith
      (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂)) p.replyBound
      ((((adaptiveHybridSim mode C₀ S_D).machine p.secParam).handle q).run
        ((simCodec cert p.secParam).decode st))

variable (p : PPTParam 0) (st : List Bool)

private theorem passCall_party_eq (q : Fin n × In) :
    passCall party raw dViewρ cert (false :: party.query q) (toOuterPartyReplyWord party) p st =
      typedStep mode C₀ party raw dViewρ cert (.party q.1 q.2) p st := by
  simp only [passCall, typedStep, adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run,
    StateT.lift, bind_pure_comp, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net, Functor.map_map,
    toOuterPartyReplyWord_eq party raw sub subNet₁ subNet₂ dViewρ dView₁ dView₂]
  rfl

private theorem passCall_net_eq (q : NetQ) :
    passCall party raw dViewρ cert (true :: true :: false :: raw.query q)
        (toOuterNetReplyWord party raw) p st =
      typedStep mode C₀ party raw dViewρ cert (.net (.inl q)) p st := by
  simp only [passCall, typedStep, adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run,
    StateT.lift, bind_pure_comp, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net, Functor.map_map,
    toOuterNetReplyWord_eq party raw sub subNet₁ subNet₂ dViewρ dView₁ dView₂]
  rfl

private theorem routedCall_eq (q : RoutedNetQ n SubIn NQ₁) :
    routedCall party raw dViewρ cert (routedToAdaptiveNetQ q) p st =
      typedStep mode C₀ party raw dViewρ cert (.net (.inr q)) p st := by
  dsimp only [routedCall, subCall, typedStep, adaptiveHybridSim, adaptiveHybridSimMachine,
    StateT.run]
  rw [ProbOracleComp.lowerWith_bind, map_bind]
  simp only [ProbOracleComp.lowerWith_pure, map_pure, bind_pure_comp, Functor.map_map,
    toRoutedReplyWord_eq party raw sub subNet₁ dViewρ dView₁]
  rfl

private theorem corruptQuery_eq (i : Fin n) :
    corruptQuery mode party raw dViewρ cert i p st =
      typedStep mode C₀ party raw dViewρ cert (.corrupt i) p st := by
  dsimp only [corruptQuery, typedStep, adaptiveHybridSim_machine]
  rw [adaptiveHybridSimMachine_handle_corrupt]
  by_cases h : mode = .static ∧ i ∉ ((simCodec cert p.secParam).decode st).2
  · rw [ite_eq_left h]
    exact ite_eq_left h
  · rw [ite_eq_right h]
    refine (ite_eq_right h).trans ?_
    unfold corruptCall subCall
    dsimp only [adaptiveHybridSimMachine]
    rw [ProbOracleComp.lowerWith_bind, map_bind, bind_map_left]
    refine bind_congr fun x => ?_
    rw [ProbOracleComp.lowerWith_bind, map_bind]
    change _ = ProbOracleComp.simulate ((WordInterface.net (simOuterNetPort party raw sub subNet₂
      dViewρ dView₂)).lowerQuery p.replyBound) (ProbOracleComp.query (.corrupt i)) >>= _
    rw [ProbOracleComp.simulate_query, WordInterface.lowerQuery]
    simp only [bind_map_left]
    exact bind_congr fun w => by
      rw [combineSimCorruptRepWord_eq party raw sub subNet₁ subNet₂ dViewρ dView₁ dView₂]
      rfl

theorem simWord_eq [Nonempty (Fin n)] (w : List Bool) :
    simWord mode party raw dViewρ cert p w st =
      wordHandle (fun κ _ => (adaptiveHybridSim mode C₀ S_D).machine κ)
        (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂))
        (WordInterface.net (simOuterNetPort party raw sub subNet₁ dViewρ dView₁))
        (fun κ _ => simCodec cert κ) p ((), w) st := by
  change _ = typedStep mode C₀ party raw dViewρ cert
    ((simOuterNetPort party raw sub subNet₁ dViewρ dView₁).queryDecoder.decode w) p st
  rcases w with _ | ⟨_ | _, w⟩
  · exact passCall_party_eq ..
  · exact passCall_party_eq ..
  rcases w with _ | ⟨_ | _, w⟩
  · exact corruptQuery_eq ..
  · exact corruptQuery_eq ..
  rcases w with _ | ⟨_ | _, w⟩
  · exact passCall_net_eq ..
  · exact passCall_net_eq ..
  rcases w with _ | ⟨_ | _, w⟩
  · exact routedCall_eq (q := .inl (sub.queryDecoder.decode [])) ..
  · exact routedCall_eq (q := .inl (sub.queryDecoder.decode w)) ..
  · exact routedCall_eq (q := .inr (subNet₁.queryDecoder.decode w)) ..

/-! ### Strict oracle-PPT certificates -/

omit p st

theorem computable_simCodec_normalize :
    ComputableInPolyTime (fun x : PPTParam 0 × List Bool =>
      (simCodec cert x.1.secParam).enc ((simCodec cert x.1.secParam).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits :=
  WordCodec.normalize_prod (fun p : PPTParam 0 => cert.codec p.secParam ∅) (fun _ => setCodec n)
    (cert.normalize.of_enc_eq fun x => by rw [Subsingleton.elim x.1.corrupted ∅])
    ((computable_setCodec_enc n).comp ((computable_setCodec_decode n).comp (.snd _ _)))

section Certificates

variable {α : Type} {input : α ↪ List Bool} {p : α → PPTParam 0} {st q : α → List Bool}
  (hp : ComputableInPolyTime p input (encPPTParam 0)) (hst : ComputableInPolyTime st input encBits)
  {cap : PPTParam 0 → ℕ} (hcap : ComputableInPolyTime cap (encPPTParam 0) encUnary)
  (hfit : ∀ p, SubReplyFits sub subNet₂ dView₂ p.replyBound (cap p))
  {C : α → Finset (Fin n)} {i : α → Fin n}

include hp hst

private theorem isOraclePPTOn_passCall (hq : ComputableInPolyTime q input encBits)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    IsOraclePPTOn input (encProd encBits encBits) fun a =>
      passCall party raw dViewρ cert (q a) f (p a) (st a) := by
  have hnorm : ComputableInPolyTime (fun a => (simCodec cert (p a).secParam).enc
      ((simCodec cert (p a).secParam).decode (st a))) input encBits :=
    (computable_simCodec_normalize cert).comp (hp.prod hst)
  exact ((IsOraclePPTOn.query_take_with (opEncoding := encFinite Unit)
    (limit := fun a => (p a).replyBound) (.const ()) hq (by realize_ppt)).map_with
    (f := fun a w => (f w, (simCodec cert (p a).secParam).enc
      ((simCodec cert (p a).secParam).decode (st a)))) (by realize_ppt)).of_eq fun _ => by
        simp only [Functor.map_map]
        rfl

include hcap hfit

private theorem isOraclePPTOn_subCall
    (hC : ComputableInPolyTime C input (encFinite (Finset (Fin n))))
    (hq : ComputableInPolyTime q input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) fun a =>
      subCall party raw dViewρ cert (C a)
        ((WordPort.adaptiveNet sub subNet₁ dView₁).queryDecoder.decode (q a)) (p a) (st a) := by
  refine (isOraclePPTOn_lowerWith_liftSimSubNet party raw dViewρ (C := C)
    (r := fun a => (p a).replyBound) (cap := fun a => cap (p a)) (program := fun a =>
      (fun y => ((WordPort.adaptiveNet sub subNet₁ dView₁).reply y.1,
        (cert.codec (p a).secParam ∅).enc y.2)) <$>
        ((S_D.machine (p a).secParam).handle
          ((WordPort.adaptiveNet sub subNet₁ dView₁).queryDecoder.decode (q a))).run
          ((cert.codec (p a).secParam ∅).decode (undelimit (st a))))
    ((cert.handle.preprocess (prepare := fun a =>
      ((p a).withCap (cap (p a)), ((), q a), undelimit (st a)))
      (by realize_ppt [encHandlerCall])).of_eq fun a => ?_)
    hC (by realize_ppt) fun a => hfit (p a)).of_eq fun a => ?_
  · dsimp only [PPTParam.withCap]
    rw [Subsingleton.elim (p a).corrupted ∅]
    simp only [wordHandle, WordInterface.net, ProbOracleComp.lowerWith_map]
    rfl
  · simp only [subCall, ProbOracleComp.lowerWith, liftSimSubNet, OracleComp.interpret_map,
      ProbOracleComp.simulate_map]

private theorem isOraclePPTOn_routedCall (hq : ComputableInPolyTime q input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) fun a =>
      routedCall party raw dViewρ cert
        ((WordPort.adaptiveNet sub subNet₁ dView₁).queryDecoder.decode (q a)) (p a) (st a) := by
  have _ := computable_setCodec_enc n
  have _ := computable_setCodec_decode n
  have _ := computable_toRoutedReplyWord sub
  exact (isOraclePPTOn_subCall party raw dViewρ cert hp hst hcap hfit (by realize_ppt) hq).map_with
    (by realize_ppt)

private theorem isOraclePPTOn_corruptCall
    (hC : ComputableInPolyTime C input (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i input (encFinite (Fin n))) :
    IsOraclePPTOn input (encProd encBits encBits) fun a =>
      corruptCall party raw dViewρ cert (C a) (i a) (p a) (st a) := by
  have _ := computable_setCodec_enc n
  have _ := computable_combineSimCorruptRepWord dViewρ dView₁
  let q (a : α) : List Bool := true :: false :: encFinite (Fin n) (i a)
  have hq : ComputableInPolyTime q input encBits := by
    dsimp only [q]
    realize_ppt
  refine ((isOraclePPTOn_subCall party raw dViewρ cert hp hst hcap hfit hC hq).bind_with
    (second := fun a y => (fun w => (combineSimCorruptRepWord dViewρ dView₁ y.1 w,
      encProd encBits encBits (y.2, (setCodec n).enc (C a)))) <$>
      (List.take (p a).replyBound <$> ProbOracleComp.query ((), q a))) ?_).of_eq fun a => ?_
  · exact (IsOraclePPTOn.query_take_with (opEncoding := encFinite Unit) (.const ())
      (by realize_ppt) (by realize_ppt)).map_with (by realize_ppt)
  · unfold corruptCall
    rw [show (WordPort.adaptiveNet sub subNet₁ dView₁).queryDecoder.decode (q a) = .corrupt (i a)
      from (WordPort.adaptiveNet sub subNet₁ dView₁).queryDecoder.decode_enc (.corrupt _)]
    simp only [Functor.map_map]
    exact bind_congr fun y => (bind_pure_comp _ _).symm

private theorem isOraclePPTOn_corruptQuery (hi : ComputableInPolyTime i input (encFinite (Fin n))) :
    IsOraclePPTOn input (encProd encBits encBits) fun a =>
      corruptQuery mode party raw dViewρ cert (i a) (p a) (st a) := by
  have _ := computable_setCodec_decode n
  have hstatic : ComputableInPolyTime (fun a => decide (mode = .static ∧
      i a ∉ (setCodec n).decode (dropDelimited (st a)))) input encBool := by
    cases mode
    · exact (by realize_ppt : ComputableInPolyTime (fun a =>
        !decide (i a ∈ (setCodec n).decode (dropDelimited (st a)))) input encBool).of_enc_eq
          fun a => by simp
    · exact (ComputableInPolyTime.const (encOut := encBool) false).of_enc_eq fun a => by simp
  exact .ite hstatic
    (((ComputableInPolyTime.const (encOut := encBits) [true, false]).prod
      ((computable_simCodec_normalize cert).comp (hp.prod hst))).isPPTOn.isOraclePPTOn.of_eq
        fun _ => ProbOracleComp.sample_pure _)
    (isOraclePPTOn_corruptCall party raw dViewρ cert hp hst hcap hfit (by realize_ppt) hi)

theorem isOraclePPTOn_simWord [Nonempty (Fin n)] (hq : ComputableInPolyTime q input encBits) :
    IsOraclePPTOn input (encProd encBits encBits)
      fun a => simWord mode party raw dViewρ cert (p a) (q a) (st a) := by
  have _ := (Decoder.finite (Fin n)).computableInPolyTime
  have _ := (WordInterface.net party).computable_requestNormalize
  have _ := (WordInterface.net raw).computable_requestNormalize
  exact .cond (by realize_ppt) (.cond (by realize_ppt) (.cond (by realize_ppt)
      (isOraclePPTOn_routedCall party raw dViewρ cert hp hst hcap hfit (by realize_ppt))
      (isOraclePPTOn_passCall party raw dViewρ cert hp hst (by realize_ppt)
        (computable_toOuterNetReplyWord party raw)))
    (isOraclePPTOn_corruptQuery mode party raw dViewρ cert hp hst hcap hfit (by realize_ppt)))
    (isOraclePPTOn_passCall party raw dViewρ cert hp hst (by realize_ppt)
      (computable_toOuterPartyReplyWord party))

end Certificates

/-! ### Encoded-state bound -/

private theorem length_simCodec_enc (κ : ℕ) (s : (S_D.machine κ).State × Finset (Fin n)) :
    ((simCodec cert κ).enc s).length =
      2 * ((cert.codec κ ∅).enc s.1).length + 1 + ((setCodec n).enc ∅).length := by
  change (encProd (cert.codec κ ∅).enc (setCodec n).enc s).length = _
  rw [length_encProd, length_setCodec_enc s.2 ∅]

/-- A bounded-state certificate for the subroutine simulator bounds every `adaptiveHybridSim`
activation's successor state. -/
theorem length_simCodec_enc_le_of_step {cap : PPTParam 0 → ℕ}
    (hfit : ∀ p, SubReplyFits sub subNet₂ dView₂ p.replyBound (cap p)) (B : PPTParam 0 → ℕ)
    (hstate : ∀ (p : PPTParam 0) q s
      (y : AdaptiveNetR SubOut NR₁ View₁ × (S_D.machine p.secParam).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂)) p.replyBound
        (((S_D.machine p.secParam).handle q).run s)) →
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((cert.codec p.secParam p.corrupted).enc s).length)
    (p : PPTParam 0) (q : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
    (s : (S_D.machine p.secParam).State × Finset (Fin n))
    (y : AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) ×
      ((S_D.machine p.secParam).State × Finset (Fin n)))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂)) p.replyBound
      ((((adaptiveHybridSim mode C₀ S_D).machine p.secParam).handle q).run s))) :
    ((simCodec cert p.secParam).enc y.2).length ≤
      max (2 * B (p.withCap (cap p)) + 1 + ((setCodec n).enc ∅).length)
        ((simCodec cert p.secParam).enc s).length := by
  have hsub {C' q z} (hz : z ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂)) p.replyBound
      (liftSimSubNet C' (((S_D.machine p.secParam).handle q).run s.1)))) :
      ((simCodec cert p.secParam).enc (z.2, C')).length ≤
        max (2 * B (p.withCap (cap p)) + 1 + ((setCodec n).enc ∅).length)
          ((simCodec cert p.secParam).enc s).length := by
    have h := hstate (p.withCap (cap p)) q s.1 z
      (support_lowerWith_liftSimSubNet party raw dViewρ C' (hfit p) _ hz)
    simp only [length_simCodec_enc]
    dsimp only [PPTParam.withCap] at h ⊢
    rw [Subsingleton.elim p.corrupted ∅] at h ⊢
    omega
  rcases q with ⟨i, ix⟩ | i | (qO | qSub)
  · supp_cases hy [adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_pure]
    exact le_max_right _ _
  · dsimp only [adaptiveHybridSim_machine] at hy
    rw [adaptiveHybridSimMachine_handle_corrupt] at hy
    dsimp only [adaptiveHybridSimMachine] at hy
    split_ifs at hy
    · supp_cases hy [ProbOracleComp.lowerWith_pure]
      exact le_max_right _ _
    · supp_cases hy [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨z, hz, _, -, rfl⟩
      exact hsub hz
  · supp_cases hy [adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_pure]
    exact le_max_right _ _
  · supp_cases hy [adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨z, hz, rfl⟩
    exact hsub hz

end

end Cslib.Crypto.Protocols.UC.AdaptiveHybridSimInternal
