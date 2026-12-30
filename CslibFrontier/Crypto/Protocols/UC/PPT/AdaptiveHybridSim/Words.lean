/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level helpers for `adaptiveHybridSim`

Internal codecs, reply translations, and the word-level simulation of `liftSimSubNet`, under
`Cslib.Crypto.Protocols.UC.AdaptiveHybridSimInternal`. Privately imported by
`PPT.AdaptiveHybridSim` and never re-exported on its public surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AdaptiveHybridSimInternal

open Probability Turing.MultiTapeTM

noncomputable section

/-! ### Fixed-length corruption-set codec -/

/-- Corruption sets as membership tables. -/
private def setEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun C i := decide (i ∈ C)
  invFun f := Finset.univ.filter fun i => f i
  left_inv C := Finset.ext fun i => by simp
  right_inv f := funext fun i => by simp

/-- Corruption sets encoded as membership tables, so that all sets have words of equal length. -/
def setCodec (n : ℕ) : WordCodec (Finset (Fin n)) :=
  .ofDecoder ((Decoder.pi Decoder.bool).mapEquiv (setEquiv n))

theorem length_setCodec_enc {n : ℕ} (C C' : Finset (Fin n)) :
    ((setCodec n).enc C).length = ((setCodec n).enc C').length :=
  have h (f g : Fin n → Bool) := length_encPi_le_add encBool f g 0 fun _ => le_rfl
  Nat.le_antisymm (h (setEquiv n C') (setEquiv n C)) (h (setEquiv n C) (setEquiv n C'))

theorem computable_setCodec_enc (n : ℕ) :
    ComputableInPolyTime (setCodec n).enc (encFinite (Finset (Fin n))) encBits :=
  .of_finite _

theorem computable_setCodec_decode (n : ℕ) :
    ComputableInPolyTime (setCodec n).decode encBits (encFinite (Finset (Fin n))) :=
  (ComputableInPolyTime.of_finite (encIn := (setEquiv n).toEmbedding.trans (encPi encBool)) id).comp
    ((Decoder.pi Decoder.bool).mapEquiv (setEquiv n)).computableInPolyTime

/-! ### Reply translations on words -/

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ : Type}
  {encViewρ : Viewρ ↪ List Bool} {encView₁ : View₁ ↪ List Bool} {encView₂ : View₂ ↪ List Bool}

/-- The composed network port of `adaptiveHybridSim`, in the exact form used by its statements. -/
abbrev simOuterNetPort
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ₁ NR₁)
    (dViewρ : Decoder encViewρ) (dView₁ : Decoder encView₁) :
    WordPort (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)) :=
  WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum sub nq))
    (adaptiveHybridViewDecoder dViewρ dView₁)

variable (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (sub : WordPort (Fin n × SubIn) (Option SubOut))
  (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
  (dViewρ : Decoder encViewρ) (dView₁ : Decoder encView₁) (dView₂ : Decoder encView₂)

/-- `toOuterPartyReply` on words. -/
def toOuterPartyReplyWord (w : List Bool) : List Bool :=
  if !w.headD false then false :: party.reply (party.replyDecoder.decode w.tail)
  else false :: party.reply none

/-- `toOuterNetReply` on words. -/
def toOuterNetReplyWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false && !w.tail.tail.headD false then
    true :: true :: false :: raw.reply (raw.replyDecoder.decode w.tail.tail.tail)
  else false :: party.reply none

/-- `toSubPartyReply` on words. -/
private def toSubPartyReplyWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false && w.tail.tail.headD false &&
      !w.tail.tail.tail.headD false then
    false :: sub.reply (sub.replyDecoder.decode w.tail.tail.tail.tail)
  else false :: sub.reply none

/-- `toSubNetReply` on words. -/
private def toSubNetReplyWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false && w.tail.tail.headD false &&
      w.tail.tail.tail.headD false then
    true :: true :: subNet₂.reply (subNet₂.replyDecoder.decode w.tail.tail.tail.tail)
  else false :: sub.reply none

/-- `toSubCorruptReply` on words. -/
private def toSubCorruptReplyWord (w : List Bool) : List Bool :=
  if w.headD false && !w.tail.headD false && !w.tail.tail.isEmpty then
    true :: false :: true ::
      encCorruptionReport View₂ encView₂
        ((corruptionReportDecoder dView₂).decode (dropDelimited (undelimit w.tail.tail.tail)))
  else [true, false]

/-- The three subroutine reply translations, selected by the two leading query bits. -/
private def simSubReplyWord (tag : Bool × Bool) (w : List Bool) : List Bool :=
  if tag.1 then
    if tag.2 then toSubNetReplyWord sub subNet₂ w
    else toSubCorruptReplyWord dView₂ w
  else toSubPartyReplyWord sub w

/-- `AdaptiveNetR.toRoutedNetR`, followed by the composed network port, on words. -/
def toRoutedReplyWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then true :: true :: true :: true :: w.tail.tail
  else if w.headD false then true :: true :: true :: false :: sub.reply none
  else true :: true :: true :: false :: w.tail

/-- `combineSimCorruptRep` on words. -/
def combineSimCorruptRepWord (rWord outerWord : List Bool) : List Bool :=
  if outerWord.headD false && !outerWord.tail.headD false && !outerWord.tail.tail.isEmpty &&
      rWord.headD false && !rWord.tail.headD false && !rWord.tail.tail.isEmpty then
    let outerRep := (corruptionReportDecoder dViewρ).decode
      (undelimit (undelimit outerWord.tail.tail.tail))
    let subRep := (corruptionReportDecoder dView₁).decode rWord.tail.tail.tail
    true :: false :: true ::
      delimit (delimit (encCorruptionReport Viewρ encViewρ outerRep) ++
        encCorruptionReport View₁ encView₁ subRep)
  else [true, false]

theorem computable_toOuterPartyReplyWord :
    ComputableInPolyTime (toOuterPartyReplyWord party) encBits encBits := by
  have _ := party.replyDecoder.computableInPolyTime
  realize_ppt [toOuterPartyReplyWord]

theorem computable_toOuterNetReplyWord :
    ComputableInPolyTime (toOuterNetReplyWord party raw) encBits encBits := by
  have _ := raw.replyDecoder.computableInPolyTime
  realize_ppt [toOuterNetReplyWord]

private theorem computable_toSubPartyReplyWord :
    ComputableInPolyTime (toSubPartyReplyWord sub) encBits encBits := by
  have _ := sub.replyDecoder.computableInPolyTime
  realize_ppt [toSubPartyReplyWord]

private theorem computable_toSubNetReplyWord :
    ComputableInPolyTime (toSubNetReplyWord sub subNet₂) encBits encBits := by
  have _ := subNet₂.replyDecoder.computableInPolyTime
  realize_ppt [toSubNetReplyWord]

private theorem computable_toSubCorruptReplyWord :
    ComputableInPolyTime (toSubCorruptReplyWord dView₂) encBits encBits := by
  have _ := (corruptionReportDecoder dView₂).computableInPolyTime
  realize_ppt [toSubCorruptReplyWord]

theorem computable_toRoutedReplyWord :
    ComputableInPolyTime (toRoutedReplyWord sub) encBits encBits := by
  realize_ppt [toRoutedReplyWord]

theorem computable_combineSimCorruptRepWord :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => combineSimCorruptRepWord dViewρ dView₁ p.1 p.2)
      (encProd encBits encBits) encBits := by
  have _ := (corruptionReportDecoder dViewρ).computableInPolyTime
  have _ := (corruptionReportDecoder dView₁).computableInPolyTime
  realize_ppt [combineSimCorruptRepWord]

theorem toOuterPartyReplyWord_eq (w : List Bool) :
    toOuterPartyReplyWord party w =
      (simOuterNetPort party raw sub subNet₁ dViewρ dView₁).reply (toOuterPartyReply
        ((simOuterNetPort party raw sub subNet₂ dViewρ dView₂).replyDecoder.decode w)) := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> rfl

theorem toOuterNetReplyWord_eq (w : List Bool) :
    toOuterNetReplyWord party raw w =
      (simOuterNetPort party raw sub subNet₁ dViewρ dView₁).reply (toOuterNetReply
        ((simOuterNetPort party raw sub subNet₂ dViewρ dView₂).replyDecoder.decode w)) := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩⟩ <;> rfl

private theorem toSubPartyReplyWord_eq (w : List Bool) :
    toSubPartyReplyWord sub w =
      (WordPort.adaptiveNet sub subNet₂ dView₂).reply (toSubPartyReply
        ((simOuterNetPort party raw sub subNet₂ dViewρ dView₂).replyDecoder.decode w)) := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩⟩⟩ <;> rfl

private theorem toSubNetReplyWord_eq (w : List Bool) :
    toSubNetReplyWord sub subNet₂ w =
      (WordPort.adaptiveNet sub subNet₂ dView₂).reply (toSubNetReply
        ((simOuterNetPort party raw sub subNet₂ dViewρ dView₂).replyDecoder.decode w)) := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩⟩⟩ <;> rfl

private theorem toSubCorruptReplyWord_eq (w : List Bool) :
    toSubCorruptReplyWord dView₂ w =
      (WordPort.adaptiveNet sub subNet₂ dView₂).reply (toSubCorruptReply
        ((simOuterNetPort party raw sub subNet₂ dViewρ dView₂).replyDecoder.decode w)) := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩⟩ <;> rfl

theorem toRoutedReplyWord_eq (r : AdaptiveNetR SubOut NR₁ View₁) :
    toRoutedReplyWord sub ((WordPort.adaptiveNet sub subNet₁ dView₁).reply r) =
      (simOuterNetPort party raw sub subNet₁ dViewρ dView₁).reply
        (.net (.inr (AdaptiveNetR.toRoutedNetR r))) := by
  cases r <;> rfl

theorem length_toRoutedReplyWord_le (w : List Bool) :
    (toRoutedReplyWord sub w).length ≤ w.length + ((sub.reply none).length + 4) := by
  unfold toRoutedReplyWord
  split_ifs <;> simp <;> omega

theorem combineSimCorruptRepWord_eq (r : AdaptiveNetR SubOut NR₁ View₁) (w : List Bool) :
    combineSimCorruptRepWord dViewρ dView₁ ((WordPort.adaptiveNet sub subNet₁ dView₁).reply r) w =
      (simOuterNetPort party raw sub subNet₁ dViewρ dView₁).reply
        (.corrupt (combineSimCorruptRep r
          ((simOuterNetPort party raw sub subNet₂ dViewρ dView₂).replyDecoder.decode w))) := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩⟩ <;>
    rcases r with _ | (_ | repS) | _ <;> try rfl
  all_goals
    change combineSimCorruptRepWord dViewρ dView₁
        (true :: false :: true :: encCorruptionReport View₁ encView₁ repS) _ =
      true :: false :: true ::
        (delimit (delimit (encCorruptionReport Viewρ encViewρ
            ((corruptionReportDecoder dViewρ).decode (undelimit (undelimit t)))) ++
          encCorruptionReport View₁ encView₁ repS) ++ [])
    simp only [combineSimCorruptRepWord, List.headD_cons, List.tail_cons, Bool.not_false,
      Bool.and_true, List.isEmpty_cons, ↓reduceIte,
      (corruptionReportDecoder dView₁).decode_enc, List.append_nil]

/-! ### `liftSimSubNet` on words -/

/-- Every translated subroutine reply to an outer reply word of length at most `r` fits in `cap`
bits. -/
def SubReplyFits (r cap : ℕ) : Prop :=
  (∀ tag w, (simSubReplyWord sub subNet₂ dView₂ tag (List.take r w)).length ≤ cap) ∧
    ((WordPort.adaptiveNet sub subNet₂ dView₂).reply (.corrupt none)).length ≤ cap

theorem exists_subReplyFits :
    ∃ cap : PPTParam 0 → ℕ, ComputableInPolyTime cap (encPPTParam 0) encUnary ∧
      ∀ p, SubReplyFits sub subNet₂ dView₂ p.replyBound (cap p) := by
  have _ := computable_toSubPartyReplyWord sub
  have _ := computable_toSubNetReplyWord sub subNet₂
  have _ := computable_toSubCorruptReplyWord dView₂
  have hpoly : ComputableInPolyTime
      (fun p : (Bool × Bool) × List Bool => simSubReplyWord sub subNet₂ dView₂ p.1 p.2)
      (encProd (encProd encBool encBool) encBits) encBits := by
    realize_ppt [simSubReplyWord]
  obtain ⟨c, k, hck⟩ := hpoly.polyBounded_length.exists_le
  refine ⟨fun p => c * (p.replyBound + 10) ^ k + 2, by polytime, fun p => ⟨fun tag w => ?_,
    (show ((WordPort.adaptiveNet sub subNet₂ dView₂).reply (.corrupt none)).length = 2
      from rfl) ▸ Nat.le_add_left 2 _⟩⟩
  have hlen : (encProd (encProd encBool encBool) encBits (tag, List.take p.replyBound w)).length ≤
      p.replyBound + 9 := by
    have := List.length_take_le p.replyBound w
    enc_len
  exact (hck (tag, List.take p.replyBound w)).trans
    ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)).trans (Nat.le_add_right _ _))

/-- One query of `liftSimSubNet C` answered through the composed port, on words. -/
private def simSubHandler [Nonempty (Fin n)] (C : Finset (Fin n)) (r : ℕ) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let call (w : List Bool) (f : List Bool → List Bool) :=
    f <$> (List.take r <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), w))
  if req.2.headD false then
    if req.2.tail.headD false then
      call (true :: true :: true :: true :: req.2.tail.tail) (toSubNetReplyWord sub subNet₂)
    else if decide ((Decoder.finite (Fin n)).decode req.2.tail.tail ∈ C) then
      call (true :: false :: req.2.tail.tail) (toSubCorruptReplyWord dView₂)
    else pure [true, false]
  else call (true :: true :: true :: false :: req.2.tail) (toSubPartyReplyWord sub)

variable {sub subNet₂ dView₂}

private theorem simulate_lowerWith_liftSimSubNet_eq [Nonempty (Fin n)] (C : Finset (Fin n))
    {r cap : ℕ}
    (hfit : SubReplyFits sub subNet₂ dView₂ r cap) {γ : Type}
    (prog : ProbOracleComp
      (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) γ) :
    ProbOracleComp.simulate (simSubHandler sub subNet₂ dView₂ C r)
      (ProbOracleComp.lowerWith (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂))
        cap prog) =
    ProbOracleComp.lowerWith
      (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂)) r
      (liftSimSubNet C prog) := by
  let subNet := WordPort.adaptiveNet sub subNet₂ dView₂
  have key (tag : Bool × Bool) (w : List Bool) {a : AdaptiveNetR SubOut NR₂ View₂}
      (h : simSubReplyWord sub subNet₂ dView₂ tag (List.take r w) = subNet.reply a) :
      subNet.replyDecoder.decode (List.take cap
        (simSubReplyWord sub subNet₂ dView₂ tag (List.take r w))) = a := by
    rw [List.take_of_length_le (hfit.1 tag w), h, subNet.replyDecoder.decode_enc]
  induction prog with
  | pure x => rfl
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl k) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) from rfl,
        liftSimSubNet_bind, liftSimSubNet_sample, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
        ProbOracleComp.lowerWith_sample]
      erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact bind_congr fun u => ih u
    | inr q =>
      rw [show PFunctor.FreeM.liftBind (Sum.inr q) cont =
          (ProbOracleComp.query q >>= cont) from rfl,
        liftSimSubNet_bind, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_bind]
      erw [ProbOracleComp.simulate_bind]
      refine congrArg₂ (· >>= ·) ?_ (funext fun u => ih u)
      cases q with
      | party j x =>
        simp only [liftSimSubNet_query_party, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
          WordInterface.net, simSubHandler, Functor.map_map]
        exact congrArg (· <$> ProbOracleComp.query ((), _)) (funext fun w =>
          key (false, false) w (toSubPartyReplyWord_eq party raw sub subNet₂ dViewρ dView₂ _))
      | net nq =>
        simp only [liftSimSubNet_query_net, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
          WordInterface.net, simSubHandler, Functor.map_map]
        exact congrArg (· <$> ProbOracleComp.query ((), _)) (funext fun w =>
          key (true, true) w (toSubNetReplyWord_eq party raw sub subNet₂ dViewρ dView₂ _))
      | corrupt j =>
        have hj := (Decoder.finite (Fin n)).decode_enc j
        rw [liftSimSubNet_query_corrupt]
        by_cases hmem : j ∈ C <;>
          simp only [hmem, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
            ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
            WordInterface.net, simSubHandler, Functor.map_map] <;>
          rw [show subNet.query (.corrupt j) = true :: false :: encFinite (Fin n) j from rfl] <;>
          simp only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, hj, hmem,
            decide_true, decide_false, map_pure]
        · exact congrArg (· <$> ProbOracleComp.query ((), _)) (funext fun w =>
            key (true, false) w (toSubCorruptReplyWord_eq party raw sub subNet₂ dViewρ dView₂ _))
        · change pure (subNet.replyDecoder.decode
            (List.take cap (subNet.reply (.corrupt none)))) = pure (.corrupt none)
          rw [List.take_of_length_le hfit.2, subNet.replyDecoder.decode_enc]

/-- Results of a lifted subroutine program are results of the subroutine program itself. -/
theorem support_lowerWith_liftSimSubNet (C : Finset (Fin n)) {r cap : ℕ}
    (hfit : SubReplyFits sub subNet₂ dView₂ r cap) {γ : Type}
    (prog : ProbOracleComp
      (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) γ) :
    OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂)) r
        (liftSimSubNet C prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂)) cap prog) := by
  let : Nonempty (Fin n) := ⟨(sub.queryDecoder.decode []).1⟩
  rw [← simulate_lowerWith_liftSimSubNet_eq party raw dViewρ C hfit prog]
  exact ProbOracleComp.support_simulate_subset _ _

/-- Lifting a strict oracle-PPT subroutine program through `liftSimSubNet` is strict oracle PPT. -/
theorem isOraclePPTOn_lowerWith_liftSimSubNet
    {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {C : α → Finset (Fin n)} {r cap : α → ℕ}
    {program : α → ProbOracleComp
      (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) β}
    (hprogram : IsOraclePPTOn input output fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂))
        (cap a) (program a))
    (hC : ComputableInPolyTime C input (encFinite (Finset (Fin n))))
    (hr : ComputableInPolyTime r input encUnary)
    (hfit : ∀ a, SubReplyFits sub subNet₂ dView₂ (r a) (cap a)) :
    IsOraclePPTOn input output fun a =>
      ProbOracleComp.lowerWith
        (WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂))
        (r a) (liftSimSubNet (C a) (program a)) := by
  let : Nonempty (Fin n) := ⟨(sub.queryDecoder.decode []).1⟩
  have _ := computable_toSubPartyReplyWord sub
  have _ := computable_toSubNetReplyWord sub subNet₂
  have _ := computable_toSubCorruptReplyWord dView₂
  have _ := (Decoder.finite (Fin n)).computableInPolyTime
  have hhandler : IsOraclePPTOn (encProd input (encProd (encFinite Unit) encBits)) encBits
      (fun pair => simSubHandler sub subNet₂ dView₂ (C pair.1) (r pair.1) pair.2) := by
    unfold simSubHandler
    refine IsOraclePPTOn.cond (by realize_ppt)
      (IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt)
        (IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) (by realize_ppt)))
      (by realize_ppt)
  exact (hprogram.isOraclePPTOn_simulate (operationEncoding := encFinite Unit)
      (handler := fun a => simSubHandler sub subNet₂ dView₂ (C a) (r a))
      (prepare := id) ComputableInPolyTime.id' hhandler).of_eq fun a =>
    simulate_lowerWith_liftSimSubNet_eq party raw dViewρ (C a) (hfit a) (program a)

end

end Cslib.Crypto.Protocols.UC.AdaptiveHybridSimInternal
