/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState.Defs
public import CslibFrontier.Crypto.Protocols.UC.JointStatePorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveProtocolPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.SSP.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.ReserveCodec
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT and reachable reply-bound certificates for `AdaptiveIdealFunctionality.multiSession`

Original library infrastructure (no cited theorem), providing the
canonical `Fin m`-order multi-session view codec and proving that lazy
`AdaptiveIdealFunctionality.multiSession (Fin m)` preserves both `IsReachableReplyBounded` and
`AdaptiveProtocol.IsPPT` in this library's fixed-party (`n ≥ 1`), fixed-session (`m ≥ 1`),
pull-only, snapshot adaptive-corruption word-port UC model. No equivalence is claimed to the ITM
JUC/UC models of [CanettiRabin2003] or [Canetti2020], nor to Section 7.1.1 write-once storage and
coin exposure.

Because `PPTCertificate.preserve` quantifies over all (including unreachable) states with
arbitrarily long `corruptLog`, `multiSession_isPPT` reuses `encWithReserve` to hold
`(unactivated slots) * corruptLog.length * G κ` unary credit (for a polynomial upper bound `G` on
`corruptGrowth`), deposited on `onCorrupt` and released when a `none` slot turns `some`, paying for
chronological `corruptLog` replay without requiring `F.onCorrupt` to commute or `F` to be
reply-bounded. Certificates for `F` are stated directly on `F.toProtocol`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAdaptiveMultiView`,
  `Cslib.Crypto.Protocols.UC.adaptiveMultiViewDecoder`: canonical `Fin m`-order view codec.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded`.
* `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_isPPT`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729, §3: model context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 3.2 and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Multi-session view codec and reachable reply bound -/

/-- Canonical computable binary encoding of `Fin m → Option View` in `Fin m` order, encoding each
slot with `encSilentOption`. -/
abbrev encAdaptiveMultiView (m : ℕ) {View : Type} (encView : View ↪ List Bool) :
    (Fin m → Option View) ↪ List Bool :=
  encFinFn m (encSilentOption encView)

/-- Canonical computable total polynomial-time decoder for `encAdaptiveMultiView m encView`. -/
abbrev adaptiveMultiViewDecoder (m : ℕ) {View : Type} {encView : View ↪ List Bool}
    (dView : Decoder encView) : Decoder (encAdaptiveMultiView m encView) :=
  Decoder.finFn m (Decoder.option dView)

private theorem length_encAdaptiveMultiView_le {m : ℕ} {View : Type}
    (encView : View ↪ List Bool) (v : Fin m → Option View) {b : ℕ}
    (hv : ∀ j a, v j = some a → (encView a).length ≤ b) :
    (encAdaptiveMultiView m encView v).length ≤ m * (2 * (b + 1) + 1) :=
  length_encFinFn_le m (encSilentOption encView) v fun j => length_encOption_le encView (hv j)

private theorem mem_support_lowerWith_sample {α : Type} (b : ℕ) {p : ProbComp α} {x : α}
    (hx : x ∈ p.eval.support) :
    x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (ProbOracleComp.sample p)) := by
  rwa [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample]

private theorem mem_support_lazySessionStep {SSID FState S α : Type} [DecidableEq SSID]
    {init : ProbComp FState} {step : StateT FState ProbComp α} {j : SSID}
    {sess : SSID → Option FState} {wrap : (SSID → Option FState) → S} {out : α} {s' : S}
    (h : (out, s') ∈ (lazySessionStep init step j sess wrap).eval.support) :
    ∃ st st', (sess j = some st ∨ (sess j = none ∧ st ∈ init.eval.support)) ∧
      (out, st') ∈ (step.run st).eval.support ∧
      s' = wrap (Function.update sess j (some st')) := by
  cases hj : sess j
  · supp_cases h [lazySessionStep, hj, ProbComp.eval_bind, ProbComp.eval_pure] with
      ⟨st, hst, ⟨_, st'⟩, hy, rfl, rfl⟩
    exact ⟨st, st', .inr ⟨rfl, hst⟩, hy, rfl⟩
  · supp_cases h [lazySessionStep, hj, ProbComp.eval_bind, ProbComp.eval_pure] with
      ⟨⟨_, st'⟩, hy, rfl, rfl⟩
    exact ⟨_, st', .inl rfl, hy, rfl⟩

private theorem foldl_onCorrupt_inv {α S : Type} (step : α → S → S) (inv : S → Prop)
    (hstep : ∀ a s, inv s → inv (step a s)) :
    ∀ (l : List α) {s : S}, inv s → inv (l.foldl (fun acc a => step a acc) s)
  | [], _, hs => hs
  | a :: l, s, hs => foldl_onCorrupt_inv step inv hstep l (hstep a s hs)

/-- `AdaptiveIdealFunctionality.multiSession (Fin m)` preserves `IsReachableReplyBounded` (including
chronological `corruptLog` replay on lazily activated sub-sessions), with no global
`Machine.IsReplyBounded` assumption on `F`. -/
theorem AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded
    {m n : ℕ} [NeZero m] [NeZero n] {SubIn SubOut BackQ BackR View : Type}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR} {encView : View ↪ List Bool}
    (hF : F.toProtocol.IsReachableReplyBounded (WordPort.party (n := n) subIn) back encView) :
    (F.multiSession (Fin m)).toProtocol.IsReachableReplyBounded (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (encAdaptiveMultiView m encView) := by
  obtain ⟨b, inv, hb, hinit, hcor, hview, hstep⟩ := hF
  let invM (p : PPTParam 0) (s : AdaptiveMultiSessionState n (Fin m) F.State) : Prop :=
    ∀ j st, s.sessions j = some st → inv p st
  have hstInv (p : PPTParam 0) (s : AdaptiveMultiSessionState n (Fin m) F.State) (hs : invM p s)
      (j : Fin m) (st : F.State)
      (h : s.sessions j = some st ∨
        (s.sessions j = none ∧ st ∈ (F.initWithLog p.secParam s.corruptLog).eval.support)) :
      inv p st := by
    rcases h with hj | ⟨_, h⟩
    · exact hs j st hj
    · obtain ⟨st₀, hst₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
        (by simpa only [AdaptiveIdealFunctionality.initWithLog, ProbComp.eval_map] using h)
      exact foldl_onCorrupt_inv (F.onCorrupt p.secParam) (inv p) (hcor p) s.corruptLog
        (hinit p st₀ hst₀)
  have hupd (p : PPTParam 0) (s : AdaptiveMultiSessionState n (Fin m) F.State) (hs : invM p s)
      (j : Fin m) (st' : F.State) (hi : inv p st') :
      invM p { s with sessions := Function.update s.sessions j (some st') } := fun k u hk => by
    by_cases hkj : k = j
    · subst hkj
      exact Option.some.inj (by simpa only [Function.update_self] using hk) ▸ hi
    · exact hs k u (by simpa only [Function.update_of_ne hkj] using hk)
  refine ⟨fun p => b p + m * (2 * (b p + 1) + 1), invM, by growth_poly [hb],
    fun _ s hs j _ hj => by
      have h0 : s = ⟨[], fun _ => none⟩ := (PMF.mem_support_pure_iff _ _).mp hs
      simp [h0] at hj,
    fun p i s hs j u hj =>
      let ⟨st, hst, hu⟩ := Option.map_eq_some_iff.mp hj
      hu ▸ hcor p i st (hs j st hst),
    fun p i s hs => (length_encAdaptiveMultiView_le encView _ fun j _ ha =>
      let ⟨st, hst, hu⟩ := Option.map_eq_some_iff.mp ha
      hu ▸ hview p i st (hs j st hst)).trans (Nat.le_add_left _ _),
    fun p q s hs ⟨out, s'⟩ hx => ?_⟩
  rcases q with ⟨i, req⟩ | req <;>
    obtain ⟨st, st', hst, hy, rfl⟩ :=
      mem_support_lazySessionStep (mem_support_of_lowerWith_sample hx)
  · obtain ⟨hl, hi⟩ := hstep p (.inl (i, req.input)) st (hstInv p s hs req.ssid st hst) (out, st')
      (mem_support_lowerWith_sample p.replyBound hy)
    exact ⟨hl.trans (Nat.le_add_right _ _), hupd p s hs req.ssid st' hi⟩
  · obtain ⟨hl, hi⟩ := hstep p (.inr req.query) st (hstInv p s hs req.ssid st hst) (out, st')
      (mem_support_lowerWith_sample p.replyBound hy)
    exact ⟨hl.trans (Nat.le_add_right _ _), hupd p s hs req.ssid st' hi⟩

/-! ### 2. Unary-reserve state codec and strict-PPT certificate -/

section MultiSessionPPT

private def optWordCodec {S : Type} (c : WordCodec S) : WordCodec (Option S) where
  enc := encSilentOption c.enc
  decode w := if w.isEmpty then none else some (c.decode w.tail)
  decode_enc | none => rfl | some a => by simp [c.decode_enc]

private abbrev msLogDec (n : ℕ) [NeZero n] : Decoder (encList (encFinEnum (Fin n))) :=
  Decoder.list (WordPort.finDecoder n)

private abbrev msTabCodec (m : ℕ) {S : Type} (c : WordCodec S) : WordCodec (Fin m → Option S) :=
  finPiCodec fun _ : Fin m => optWordCodec c

private def msNoneCount {m : ℕ} {S : Type} (sess : Fin m → Option S) : ℕ :=
  ∑ j : Fin m, if (sess j).isNone then 1 else 0

private def msNoneCountWord (m : ℕ) (tabW : List Bool) : ℕ :=
  ∑ j : Fin m, if ((Decoder.finFn m Decoder.bits).decode tabW j).isEmpty then 1 else 0

private def msRawCodec (m n : ℕ) [NeZero n] {S : Type} (c : WordCodec S) :
    WordCodec (AdaptiveMultiSessionState n (Fin m) S) where
  enc := (⟨fun s => (s.corruptLog, s.sessions), fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    rfl⟩ : _ ↪ _).trans (encProd (encList (encFinEnum (Fin n))) (msTabCodec m c).enc)
  decode w := ⟨(msLogDec n).decode (undelimit w), (msTabCodec m c).decode (dropDelimited w)⟩
  decode_enc := fun ⟨log, sess⟩ => by
    let lW := encList (encFinEnum (Fin n)) log
    let tW := (msTabCodec m c).enc sess
    change AdaptiveMultiSessionState.mk ((msLogDec n).decode (undelimit (delimit lW ++ tW)))
      ((msTabCodec m c).decode (dropDelimited (delimit lW ++ tW))) = ⟨log, sess⟩
    rw [undelimit_delimit_append, dropDelimited_delimit_append, (msLogDec n).decode_enc,
      (msTabCodec m c).decode_enc]

private def msReserve (m : ℕ) (G : ℕ → ℕ) (κ : ℕ) {n : ℕ} {S : Type}
    (s : AdaptiveMultiSessionState n (Fin m) S) : ℕ :=
  msNoneCount s.sessions * (s.corruptLog.length * G κ)

private def msCodec (m n : ℕ) [NeZero n] (G : ℕ → ℕ) (κ : ℕ) {S : Type} (c : WordCodec S) :
    WordCodec (AdaptiveMultiSessionState n (Fin m) S) where
  enc := encWithReserve (msRawCodec m n c).enc (msReserve m G κ)
  decode w := (msRawCodec m n c).decode (dropDelimited w)
  decode_enc s := by
    change (msRawCodec m n c).decode
      (dropDelimited (encProd encUnary (msRawCodec m n c).enc (msReserve m G κ s, s))) = s
    rw [encProd_apply, dropDelimited_delimit_append, (msRawCodec m n c).decode_enc]

private def msPackWord (m n : ℕ) (G : ℕ → ℕ) (κ : ℕ) (log : List (Fin n))
    (tabW : List Bool) : List Bool :=
  encProd encUnary encBits (msNoneCountWord m tabW * (log.length * G κ),
    encProd (encList (encFinEnum (Fin n))) encBits (log, tabW))

private theorem msPackWord_eq {m n : ℕ} [NeZero n] {S : Type} (G : ℕ → ℕ) (κ : ℕ)
    (c : WordCodec S) (log : List (Fin n)) (sess : Fin m → Option S) :
    msPackWord m n G κ log ((msTabCodec m c).enc sess) = (msCodec m n G κ c).enc ⟨log, sess⟩ := by
  have hcnt : msNoneCountWord m ((msTabCodec m c).enc sess) = msNoneCount sess :=
    Finset.sum_congr rfl fun j _ => by
      have hj := congrFun ((Decoder.finFn m Decoder.bits).decode_enc
        fun k => (optWordCodec c).enc (sess k)) j
      change (if ((Decoder.finFn m Decoder.bits).decode
        (encFinFn m encBits fun k => (optWordCodec c).enc (sess k)) j).isEmpty then 1 else 0) = _
      rw [hj]
      cases sess j <;> rfl
  dsimp only [msPackWord, msCodec, encWithReserve, msRawCodec, msReserve]
  rw [hcnt]
  rfl

private theorem length_msCodec_enc {m n : ℕ} [NeZero n] {S : Type} (G : ℕ → ℕ) (κ : ℕ)
    (c : WordCodec S) (s : AdaptiveMultiSessionState n (Fin m) S) :
    ((msCodec m n G κ c).enc s).length = 2 * msReserve m G κ s +
      (2 * (encList (encFinEnum (Fin n)) s.corruptLog).length +
        ((msTabCodec m c).enc s.sessions).length + 1) + 1 := by
  change (encWithReserve (msRawCodec m n c).enc (msReserve m G κ) s).length = _
  rw [length_encWithReserve]
  congr 2
  change (encProd (encList (encFinEnum (Fin n))) (msTabCodec m c).enc
    (s.corruptLog, s.sessions)).length = _
  enc_len

private theorem computable_msPackWord {α : Type} {encIn : α ↪ List Bool} (m n : ℕ)
    {G : ℕ → ℕ} (hG : ComputableInPolyTime G encUnary encUnary)
    {κf : α → ℕ} {logf : α → List (Fin n)} {tabf : α → List Bool}
    (hκ : ComputableInPolyTime κf encIn encUnary)
    (hlog : ComputableInPolyTime logf encIn (encList (encFinEnum (Fin n))))
    (htab : ComputableInPolyTime tabf encIn encBits) :
    ComputableInPolyTime (fun a => msPackWord m n G (κf a) (logf a) (tabf a)) encIn encBits := by
  have _ := (Decoder.finFn m Decoder.bits).computableInPolyTime
  have hsum : ∀ t : Finset (Fin m), ComputableInPolyTime (fun a => ∑ j ∈ t,
      if ((Decoder.finFn m Decoder.bits).decode (tabf a) j).isEmpty then 1 else 0)
      encIn encUnary := fun t => by
    induction t using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using ComputableInPolyTime.const 0
    | @insert j t hj ih =>
      have _ : ComputableInPolyTime (fun a =>
          if ((Decoder.finFn m Decoder.bits).decode (tabf a) j).isEmpty then 1 else 0)
          encIn encUnary := by realize_ppt
      simpa only [Finset.sum_insert hj] using (by realize_ppt : ComputableInPolyTime
        (fun a => (if ((Decoder.finFn m Decoder.bits).decode (tabf a) j).isEmpty then 1 else 0) +
          ∑ k ∈ t, if ((Decoder.finFn m Decoder.bits).decode (tabf a) k).isEmpty then 1 else 0)
        encIn encUnary)
  have _ := hsum Finset.univ
  have _ := hG.comp hκ
  have hres : ComputableInPolyTime
      (fun a => msNoneCountWord m (tabf a) * ((logf a).length * G (κf a))) encIn encUnary := by
    realize_ppt [msNoneCountWord]
  exact (hres.prod (hlog.prod htab).encoding_comp).encoding_comp

private theorem computable_optNorm {S : Type} (c : ℕ → WordCodec S)
    (hc : ComputableInPolyTime (fun x : ℕ × List Bool => (c x.1).enc ((c x.1).decode x.2))
      (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun x : ℕ × List Bool =>
      (optWordCodec (c x.1)).enc ((optWordCodec (c x.1)).decode x.2))
      (encProd encUnary encBits) encBits := by
  have _ := hc.comp (by realize_ppt : ComputableInPolyTime
    (fun x : ℕ × List Bool => (x.1, x.2.tail)) (encProd encUnary encBits) _)
  refine (by realize_ppt : ComputableInPolyTime (fun x : ℕ × List Bool =>
    if x.2.isEmpty then ([] : List Bool) else true :: (c x.1).enc ((c x.1).decode x.2.tail))
    (encProd encUnary encBits) encBits).of_enc_eq fun ⟨_, w⟩ => by
    dsimp only [optWordCodec]
    cases w.isEmpty <;> rfl

private theorem computable_msSlotMap {m n : ℕ} (f : AdaptiveStateArg n → List Bool)
    (hf : ComputableInPolyTime f (encAdaptiveStateArg n) encBits) (j : Fin m) :
    ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      let sw := (Decoder.finFn m Decoder.bits).decode (dropDelimited (dropDelimited x.stateWord)) j
      if sw.isEmpty then ([] : List Bool) else true :: f ⟨x.secParam, x.party, sw.tail⟩)
      (encAdaptiveStateArg n) encBits := by
  have _ := (Decoder.finFn m Decoder.bits).computableInPolyTime
  have _ := hf.comp (by realize_ppt : ComputableInPolyTime (fun x : AdaptiveStateArg n =>
    (⟨x.secParam, x.party, ((Decoder.finFn m Decoder.bits).decode
      (dropDelimited (dropDelimited x.stateWord)) j).tail⟩ : AdaptiveStateArg n))
    (encAdaptiveStateArg n) (encAdaptiveStateArg n))
  realize_ppt

private def msSidWord : Unit ⊕ Unit → List Bool → List Bool
  | .inl (), w => undelimit (dropDelimited w)
  | .inr (), w => undelimit w

private def msInnerWord : Unit ⊕ Unit → List Bool → List Bool
  | .inl (), w => delimit (undelimit w) ++ dropDelimited (dropDelimited w)
  | .inr (), w => dropDelimited w

private theorem ms_decode_innerParty {m n : ℕ} [NeZero m] [NeZero n] {SubIn SubOut : Type}
    (subIn : WordPort SubIn SubOut) (w : List Bool) :
    (WordPort.party (n := n) subIn).queryDecoder.decode (msInnerWord (.inl ()) w) =
      (((jointSubPartyPort m n subIn).queryDecoder.decode w).1,
        ((jointSubPartyPort m n subIn).queryDecoder.decode w).2.input) := by
  simp only [msInnerWord, WordPort.party, jointSubPartyPort, subSessionInputPort,
    subSessionInputDecoder, Decoder.pair, Decoder.map, undelimit_delimit_append,
    dropDelimited_delimit_append]

private theorem computable_msChWord (f : Unit ⊕ Unit → List Bool → List Bool)
    (hl : ComputableInPolyTime (f (.inl ())) encBits encBits)
    (hr : ComputableInPolyTime (f (.inr ())) encBits encBits) :
    ComputableInPolyTime (fun c : WordCodec.Call 0 (Unit ⊕ Unit) =>
      f c.request.channel c.request.payload) (WordCodec.callEnc 0) encBits :=
  ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (tag := fun c : WordCodec.Call 0 (Unit ⊕ Unit) => c.request.channel)
    (branch := fun ch (c : WordCodec.Call 0 (Unit ⊕ Unit)) => f ch c.request.payload)
    WordCodec.call_ch_pt fun
      | .inl () => hl.comp WordCodec.call_pay_pt
      | .inr () => hr.comp WordCodec.call_pay_pt

private def msReplay {n : ℕ} {S : Type} (c : ℕ → WordCodec S) (onC : ℕ → Fin n → S → S)
    (κ : ℕ) (log : List (Fin n)) (w₀ : List Bool) : List Bool :=
  log.foldl (fun acc i => (c κ).enc (onC κ i ((c κ).decode acc))) ((c κ).enc ((c κ).decode w₀))

private theorem msReplay_eq {n : ℕ} {S : Type} (c : ℕ → WordCodec S) (onC : ℕ → Fin n → S → S)
    (κ : ℕ) (log : List (Fin n)) (st : S) :
    log.foldl (fun acc i => (c κ).enc (onC κ i ((c κ).decode acc))) ((c κ).enc st) =
      (c κ).enc (log.foldl (fun acc i => onC κ i acc) st) := by
  induction log generalizing st with
  | nil => rfl
  | cons i _ ih => simpa only [List.foldl_cons, (c κ).decode_enc] using ih (onC κ i st)

private theorem length_foldl_onCorrupt_le {n : ℕ} {S : Type} (c : WordCodec S)
    (onC : Fin n → S → S) (g : ℕ) (hg : ∀ i s, (c.enc (onC i s)).length ≤ (c.enc s).length + g) :
    ∀ (log : List (Fin n)) (st : S), (c.enc (log.foldl (fun acc i => onC i acc) st)).length ≤
      (c.enc st).length + log.length * g
  | [], _ => by simp
  | i :: log, st => by
    have := hg i st
    have := length_foldl_onCorrupt_le c onC g hg log (onC i st)
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, one_mul] at this ⊢
    omega

private theorem length_msCodec_update_le {m n : ℕ} [NeZero n] {S : Type} (G : ℕ → ℕ) (κ : ℕ)
    (c : WordCodec S) (s : AdaptiveMultiSessionState n (Fin m) S) (j : Fin m) (st' : S) {k : ℕ}
    (hk : ((optWordCodec c).enc (some st')).length ≤ ((optWordCodec c).enc (s.sessions j)).length +
      (k + if (s.sessions j).isNone then s.corruptLog.length * G κ else 0)) :
    ((msCodec m n G κ c).enc ⟨s.corruptLog, Function.update s.sessions j (some st')⟩).length ≤
      ((msCodec m n G κ c).enc s).length + 2 * k := by
  have hcnt : msNoneCount (Function.update s.sessions j (some st')) +
      (if (s.sessions j).isNone then 1 else 0) = msNoneCount s.sessions := by
    dsimp only [msNoneCount]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (f := fun l => if (s.sessions l).isNone then 1 else 0) _
        (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
    simp [add_comm]
  rw [length_msCodec_enc, length_msCodec_enc]
  dsimp only [msReserve, msTabCodec]
  have hu := length_finPiCodec_update_le (fun _ : Fin m => optWordCodec c) s.sessions j
    (some st') hk
  rw [← hcnt, Nat.add_mul]
  split_ifs at hu ⊢ <;> simp only [one_mul, zero_mul, add_zero] at hu ⊢ <;> omega

section MsCertFields

variable {m n : ℕ} [NeZero n] {SubIn SubOut BackQ BackR View : Type}
  {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
  {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR}
  {encV : View ↪ List Bool} {dV : Decoder encV}
  (cert : F.toProtocol.PPTCertificate (WordPort.party (n := n) subIn) back dV)

private abbrev msFCodec (κ : ℕ) : WordCodec F.State := cert.machine.codec κ ∅

private theorem ms_norm_unary :
    ComputableInPolyTime (fun x : ℕ × List Bool =>
      (msFCodec cert x.1).enc ((msFCodec cert x.1).decode x.2))
      (encProd encUnary encBits) encBits :=
  cert.machine.normalize.comp (by realize_ppt : ComputableInPolyTime
    (fun x : ℕ × List Bool => ((⟨x.1, 0, ∅⟩ : PPTParam 0), x.2))
    (encProd encUnary encBits) (encProd (encPPTParam 0) encBits))

private theorem computable_msReplay {G : ℕ → ℕ}
    (hG : ComputableInPolyTime G encUnary encUnary) (hGle : ∀ κ, cert.corruptGrowth κ ≤ G κ) :
    ComputableInPolyTime (fun x : (ℕ × List (Fin n)) × List Bool =>
        msReplay (msFCodec cert) F.onCorrupt (Prod.fst x.1) (Prod.snd x.1) x.2)
      (encProd (encProd encUnary (encList (encFinEnum (Fin n)))) encBits) encBits := by
  let eIn := encProd (encProd encUnary (encList (encFinEnum (Fin n)))) encBits
  let eSt := encProd (encProd encUnary encBits) (encFinEnum (Fin n))
  have hκ : ComputableInPolyTime (fun x : (ℕ × List (Fin n)) × List Bool => Prod.fst x.1)
      eIn encUnary := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hlog : ComputableInPolyTime (fun x : (ℕ × List (Fin n)) × List Bool => Prod.snd x.1)
      eIn (encList (encFinEnum (Fin n))) := (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hinit := (ms_norm_unary cert).comp (hκ.prod (.snd _ _))
  have harg : ComputableInPolyTime (fun p : (ℕ × List Bool) × Fin n =>
      (⟨Prod.fst p.1, p.2, Prod.snd p.1⟩ : AdaptiveStateArg n)) eSt (encAdaptiveStateArg n) :=
    (by realize_ppt : ComputableInPolyTime (fun p : (ℕ × List Bool) × Fin n =>
        (⟨Prod.fst p.1, p.2, Prod.snd p.1⟩ : AdaptiveStateArg n))
      (encProd (encProd encUnary encBits) (encFinite (Fin n))) (encAdaptiveStateArg n)).comp
      ((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.of_finite (id : Fin n → Fin n)).comp (.snd _ _)))
  have hsz : ComputableInPolyTime (fun x : (ℕ × List (Fin n)) × List Bool =>
      ((msFCodec cert (Prod.fst x.1)).enc ((msFCodec cert (Prod.fst x.1)).decode x.2)).length +
        (Prod.snd x.1).length * G (Prod.fst x.1)) eIn encUnary := by
    have _ := hG.comp hκ
    realize_ppt
  exact (ComputableInPolyTime.foldlWith_spec (encA := encFinEnum (Fin n))
    (encL := encList (encFinEnum (Fin n)))
    (step := fun κ acc i => (msFCodec cert κ).enc (F.onCorrupt κ i ((msFCodec cert κ).decode acc)))
    hκ hlog hinit (cert.onCorrupt_poly.comp harg)
    (fun x pre acc => ∃ st, acc = (msFCodec cert (Prod.fst x.1)).enc st ∧ acc.length ≤
      ((msFCodec cert (Prod.fst x.1)).enc ((msFCodec cert (Prod.fst x.1)).decode x.2)).length +
        pre.length * G (Prod.fst x.1))
    (fun _ => ⟨_, rfl, by simp⟩)
    (fun x pre _ i _ ⟨st, hacc, hle⟩ => by
      subst hacc
      refine ⟨F.onCorrupt (Prod.fst x.1) i st, by rw [(msFCodec cert _).decode_enc], ?_⟩
      have hc : ((msFCodec cert (Prod.fst x.1)).enc (F.onCorrupt (Prod.fst x.1) i st)).length ≤
          ((msFCodec cert (Prod.fst x.1)).enc st).length + G (Prod.fst x.1) :=
        (cert.corrupt_le (Prod.fst x.1) i st).trans (Nat.add_le_add_left (hGle _) _)
      rw [(msFCodec cert _).decode_enc, List.length_append, List.length_singleton, Nat.add_mul,
        one_mul]
      omega)
    (by simpa only [encUnary_apply, List.length_replicate] using hsz.polyBounded_length)
    (fun _ _ _ hpre ⟨_, _, hle⟩ =>
      hle.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hpre.length_le) _))).1

private noncomputable def msBranchComp (G : ℕ → ℕ) (j : Fin m)
    (c : WordCodec.Call 0 (Unit ⊕ Unit)) : FunctionOracleComp Empty (List Bool × List Bool) :=
  let κ := c.param.secParam
  let log := (msLogDec n).decode (undelimit (dropDelimited c.stateWord))
  let tabW := dropDelimited (dropDelimited c.stateWord)
  let slotW := (Decoder.finFn m Decoder.bits).decode tabW j
  (fun res : List Bool × List Bool => (res.1, msPackWord m n G κ log
      (finPiUpdateWord (fun _ => optWordCodec (msFCodec cert κ)) j tabW (true :: res.2)))) <$>
    ((if slotW.isEmpty then
        msReplay (msFCodec cert) F.onCorrupt κ log <$>
          ProbOracleComp.sample ((msFCodec cert κ).enc <$> F.init κ)
      else pure slotW.tail) >>= fun stW =>
        wordHandle (fun κ' _ => F.toProtocol.machine κ') WordInterface.empty
          (WordInterface.protocol (WordPort.party (n := n) subIn) back) cert.machine.codec
          ⟨κ, c.param.replyBound, ∅⟩
          (c.request.channel, msInnerWord c.request.channel c.request.payload) stW)

private theorem ms_lazy_word_eq (G : ℕ → ℕ) (κ rb : ℕ) (log : List (Fin n)) (tabW : List Bool)
    (j : Fin m) {α : Type} {step₁ step₂ : StateT F.State ProbComp α} (hs : step₁ = step₂)
    (rep : α → List Bool) :
    let cF := msFCodec cert κ
    let slotW := (Decoder.finFn m Decoder.bits).decode tabW j
    (fun res : List Bool × List Bool => (res.1, msPackWord m n G κ log
        (finPiUpdateWord (fun _ => optWordCodec cF) j tabW (true :: res.2)))) <$>
      ((if slotW.isEmpty then msReplay (msFCodec cert) F.onCorrupt κ log <$>
          ProbOracleComp.sample (cF.enc <$> F.init κ) else pure slotW.tail) >>= fun stW =>
        (fun y => (rep y.1, cF.enc y.2)) <$>
          ProbOracleComp.lowerWith WordInterface.empty rb
            (ProbOracleComp.sample (step₁.run (cF.decode stW)))) =
    (fun y => (rep y.1, (msCodec m n G κ cF).enc y.2)) <$>
      ProbOracleComp.lowerWith WordInterface.empty rb (ProbOracleComp.sample
        (lazySessionStep (F.initWithLog κ log) step₂ j ((msTabCodec m cF).decode tabW)
          fun t => ⟨log, t⟩)) := by
  subst hs
  intro cF slotW
  have hfin (st' : F.State) : msPackWord m n G κ log
      (finPiUpdateWord (fun _ => optWordCodec cF) j tabW (true :: cF.enc st')) =
      (msCodec m n G κ cF).enc
        ⟨log, Function.update ((msTabCodec m cF).decode tabW) j (some st')⟩ := by
    rw [show true :: cF.enc st' = (optWordCodec cF).enc (some st') from rfl,
      finPiUpdateWord_eq, msPackWord_eq]
  have hsj : (msTabCodec m cF).decode tabW j =
      if slotW.isEmpty then none else some (cF.decode slotW.tail) := rfl
  simp only [ProbOracleComp.lowerWith_sample]
  dsimp only [lazySessionStep, AdaptiveIdealFunctionality.initWithLog]
  rw [hsj]
  cases slotW.isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, map_eq_pure_bind, bind_assoc, pure_bind, msReplay, cF,
    (msFCodec cert κ).decode_enc, msReplay_eq, hfin]

private theorem ms_branch_eq [NeZero m] (G : ℕ → ℕ) (p : PPTParam 0) (ch : Unit ⊕ Unit)
    (w sw : List Bool) :
    msBranchComp cert G ((WordPort.finDecoder m).decode (msSidWord ch w)) ⟨p, ⟨ch, w⟩, sw⟩ =
      wordHandle (fun κ _ => (F.multiSession (Fin m)).toProtocol.machine κ) WordInterface.empty
        (WordInterface.protocol (jointSubPartyPort m n subIn) (jointSubBackPort m back))
        (fun κ _ => msCodec m n G κ (msFCodec cert κ)) p (ch, w) sw := by
  match ch with
  | .inl () =>
    let q₁ := (WordPort.party (n := n) subIn).queryDecoder.decode (msInnerWord (.inl ()) w)
    let q₂ := (jointSubPartyPort m n subIn).queryDecoder.decode w
    exact ms_lazy_word_eq cert G p.secParam p.replyBound _ _ _
      (step₁ := F.onInput p.secParam q₁.1 q₁.2) (step₂ := F.onInput p.secParam q₂.1 q₂.2.input)
      (by
        dsimp only [q₁, q₂]
        rw [ms_decode_innerParty (m := m) subIn w])
      (WordPort.party (n := n) subIn).reply
  | .inr () =>
    exact ms_lazy_word_eq cert G p.secParam p.replyBound _ _ _ rfl back.reply

private theorem ms_branch_ppt [NeZero m] {G : ℕ → ℕ}
    (hG : ComputableInPolyTime G encUnary encUnary)
    (hrep : ComputableInPolyTime (fun x : (ℕ × List (Fin n)) × List Bool =>
        msReplay (msFCodec cert) F.onCorrupt (Prod.fst x.1) (Prod.snd x.1) x.2)
      (encProd (encProd encUnary (encList (encFinEnum (Fin n)))) encBits) encBits) :
    IsOraclePPTOn (Operation := Empty) (WordCodec.callEnc (ch := Unit ⊕ Unit) 0)
      (encProd encBits encBits) fun c =>
        msBranchComp cert G ((WordPort.finDecoder m).decode
          (msSidWord c.request.channel c.request.payload)) c := by
  let eC := WordCodec.callEnc (ch := Unit ⊕ Unit) 0
  have _ := WordCodec.call_param_pt (n := 0) (ch := Unit ⊕ Unit)
  have _ := WordCodec.call_ch_pt (n := 0) (ch := Unit ⊕ Unit)
  have _ := WordCodec.call_sw_pt (n := 0) (ch := Unit ⊕ Unit)
  have _ := (Decoder.finFn m Decoder.bits).computableInPolyTime
  have hκ : ComputableInPolyTime (fun c : WordCodec.Call 0 (Unit ⊕ Unit) => c.param.secParam)
      eC encUnary := by realize_ppt
  have hlog := (msLogDec n).computableInPolyTime.comp (by realize_ppt : ComputableInPolyTime
    (fun c : WordCodec.Call 0 (Unit ⊕ Unit) => undelimit (dropDelimited c.stateWord)) eC encBits)
  have htab : ComputableInPolyTime (fun c : WordCodec.Call 0 (Unit ⊕ Unit) =>
      dropDelimited (dropDelimited c.stateWord)) eC encBits := by realize_ppt
  have hsid := (WordPort.finDecoder m).computableInPolyTime.comp
    (computable_msChWord msSidWord (by realize_ppt [msSidWord]) (by realize_ppt [msSidWord]))
  have _ := computable_msChWord msInnerWord
    (by realize_ppt [msInnerWord]) (by realize_ppt [msInnerWord])
  have hoptN := computable_optNorm (msFCodec cert) (ms_norm_unary cert)
  refine IsOraclePPTOn.finite_cases (Operation := Empty) (tagEncoding := encFinEnum (Fin m))
    (branch := msBranchComp cert G) hsid fun j => ?_
  have hinit0 := (cert.machine.init.preprocess (by realize_ppt : ComputableInPolyTime
    (fun c : WordCodec.Call 0 (Unit ⊕ Unit) => (⟨c.param.secParam, 0, ∅⟩ : PPTParam 0))
    eC (encPPTParam 0))).isOraclePPTOn (Operation := Empty)
  have hinitS := hinit0.map_with
    (f := fun (c : WordCodec.Call 0 (Unit ⊕ Unit)) (w : List Bool) =>
      msReplay (msFCodec cert) F.onCorrupt c.param.secParam
        ((msLogDec n).decode (undelimit (dropDelimited c.stateWord))) w)
    (hrep.comp (((hκ.prod hlog).comp (.fst eC encBits)).prod (.snd eC encBits)))
  have hprep := IsOraclePPTOn.cond (by realize_ppt : ComputableInPolyTime
      (fun c : WordCodec.Call 0 (Unit ⊕ Unit) => ((Decoder.finFn m Decoder.bits).decode
        (dropDelimited (dropDelimited c.stateWord)) j).isEmpty) eC encBool)
    hinitS (by realize_ppt : ComputableInPolyTime (fun c : WordCodec.Call 0 (Unit ⊕ Unit) =>
      ((Decoder.finFn m Decoder.bits).decode
        (dropDelimited (dropDelimited c.stateWord)) j).tail) eC encBits).isOraclePPTOn
  let cont (c : WordCodec.Call 0 (Unit ⊕ Unit)) (stW : List Bool) :=
    wordHandle (fun κ' _ => F.toProtocol.machine κ') WordInterface.empty
      (WordInterface.protocol (WordPort.party (n := n) subIn) back) cert.machine.codec
      ⟨c.param.secParam, c.param.replyBound, ∅⟩
      (c.request.channel, msInnerWord c.request.channel c.request.payload) stW
  have hcont : IsOraclePPTOn (encProd eC encBits) (encProd encBits encBits)
      (fun q => cont q.1 q.2) := cert.machine.handle.preprocess (by
    realize_ppt [encHandlerCall] : ComputableInPolyTime
      (fun q : WordCodec.Call 0 (Unit ⊕ Unit) × List Bool =>
        ((⟨q.1.param.secParam, q.1.param.replyBound, ∅⟩ : PPTParam 0),
          (q.1.request.channel, msInnerWord q.1.request.channel q.1.request.payload), q.2))
      (encProd eC encBits) _)
  have hupd := (computable_finPiUpdateWord (fun _ : Fin m => fun κ =>
      optWordCodec (msFCodec cert κ)) (fun _ => hoptN) j).comp
    (((hκ.prod htab).comp (.fst eC (encProd encBits encBits))).prod (by realize_ppt :
      ComputableInPolyTime (fun q : WordCodec.Call 0 (Unit ⊕ Unit) × (List Bool × List Bool) =>
        true :: Prod.snd q.2) (encProd eC (encProd encBits encBits)) encBits))
  exact (hprep.bind_with hcont).map_with
    (f := fun (c : WordCodec.Call 0 (Unit ⊕ Unit)) (res : List Bool × List Bool) =>
      (res.1, msPackWord m n G c.param.secParam
        ((msLogDec n).decode (undelimit (dropDelimited c.stateWord)))
        (finPiUpdateWord (fun _ => optWordCodec (msFCodec cert c.param.secParam)) j
          (dropDelimited (dropDelimited c.stateWord)) (true :: res.2))))
    (((ComputableInPolyTime.fst encBits encBits).comp (.snd _ _)).prod
      (computable_msPackWord m n hG (hκ.comp (.fst _ _)) (hlog.comp (.fst _ _)) hupd))

private theorem ms_preserve [NeZero m] {G Binit : ℕ → ℕ}
    (hGle : ∀ κ, cert.corruptGrowth κ ≤ G κ)
    (hInit : ∀ κ s₀, s₀ ∈ (F.init κ).eval.support → ((msFCodec cert κ).enc s₀).length ≤ Binit κ)
    (p : PPTParam 0) (req : (Unit ⊕ Unit) × List Bool)
    (s : AdaptiveMultiSessionState n (Fin m) F.State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (fun κ _ => (F.multiSession (Fin m)).toProtocol.machine κ) WordInterface.empty
      (WordInterface.protocol (jointSubPartyPort m n subIn) (jointSubBackPort m back))
      (fun κ _ => msCodec m n G κ (msFCodec cert κ)) p req
      ((msCodec m n G p.secParam (msFCodec cert p.secParam)).enc s))) :
    res.2.length ≤ ((msCodec m n G p.secParam (msFCodec cert p.secParam)).enc s).length +
      2 * (1 + Binit p.secParam + cert.machine.growth p (msInnerWord (.inl ()) req.2) +
        cert.machine.growth p (msInnerWord (.inr ()) req.2)) := by
  rcases p with ⟨κ, rb, C⟩
  obtain rfl : C = ∅ := Subsingleton.elim _ _
  rcases req with ⟨ch, w⟩
  let cF : WordCodec F.State := msFCodec cert κ
  let iF := WordInterface.protocol (WordPort.party (n := n) subIn) back
  dsimp only [wordHandle] at hres
  rw [(msCodec m n G κ cF).decode_enc, OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨⟨out, s'⟩, hy, rfl⟩ := hres
  have hfin (ch₀ : iF.Channel) (mw : List Bool) (j : Fin m) (st st' : F.State) (r)
      (hgl : cert.machine.growth ⟨κ, rb, ∅⟩ mw ≤
        cert.machine.growth ⟨κ, rb, ∅⟩ (msInnerWord (.inl ()) w) +
        cert.machine.growth ⟨κ, rb, ∅⟩ (msInnerWord (.inr ()) w))
      (hst : s.sessions j = some st ∨
        (s.sessions j = none ∧ st ∈ (F.initWithLog κ s.corruptLog).eval.support))
      (hm : (r, st') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty rb
        (((F.toProtocol.machine κ).handle (iF.decodeQuery ch₀ mw)).run st))) :
      ((msCodec m n G κ cF).enc ⟨s.corruptLog, Function.update s.sessions j (some st')⟩).length ≤
        ((msCodec m n G κ cF).enc s).length + 2 * (1 + Binit κ +
          cert.machine.growth ⟨κ, rb, ∅⟩ (msInnerWord (.inl ()) w) +
          cert.machine.growth ⟨κ, rb, ∅⟩ (msInnerWord (.inr ()) w)) := by
    have hgr : (cF.enc st').length ≤ (cF.enc st).length + cert.machine.growth ⟨κ, rb, ∅⟩ mw :=
      cert.machine.preserve ⟨κ, rb, ∅⟩ (ch₀, mw) st (iF.reply (iF.decodeQuery ch₀ mw) r, cF.enc st')
        (by
          dsimp only [wordHandle]
          refine OracleComp.mem_supportWith_map_iff.mpr ⟨(r, st'), ?_, rfl⟩
          change (r, st') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty rb
            (((F.toProtocol.machine κ).handle (iF.decodeQuery ch₀ mw)).run (cF.decode (cF.enc st))))
          rwa [cF.decode_enc])
    refine length_msCodec_update_le G κ cF s j st' ?_
    rcases hst with hj | ⟨hj, hst⟩
    · simp only [hj, optWordCodec, encSilentOption_some, List.length_cons, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · obtain ⟨st₀, hst₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
        (by simpa only [AdaptiveIdealFunctionality.initWithLog, ProbComp.eval_map] using hst)
      have hf := length_foldl_onCorrupt_le cF (F.onCorrupt κ) (G κ)
        (fun i u => (cert.corrupt_le κ i u).trans (Nat.add_le_add_left (hGle κ) _))
        s.corruptLog st₀
      have h0 : (cF.enc st₀).length ≤ Binit κ := hInit κ st₀ hst₀
      simp only [hj, optWordCodec, encSilentOption_some, encSilentOption_none, List.length_cons,
        List.length_nil, Option.isNone_none, ↓reduceIte]
      omega
  rcases ch with ⟨⟩ | ⟨⟩ <;>
    obtain ⟨st, st', hst, hm, rfl⟩ :=
      mem_support_lazySessionStep (mem_support_of_lowerWith_sample hy)
  · refine hfin (.inl ()) (msInnerWord (.inl ()) w) _ st st' out (Nat.le_add_right _ _) hst
      (mem_support_lowerWith_sample rb ?_)
    have hq := ms_decode_innerParty (m := m) (n := n) subIn w
    exact (show (out, st') ∈ ((F.onInput κ
      ((WordPort.party (n := n) subIn).queryDecoder.decode (msInnerWord (.inl ()) w)).1
      ((WordPort.party (n := n) subIn).queryDecoder.decode (msInnerWord (.inl ()) w)).2).run
        st).eval.support by rwa [hq])
  · exact hfin (.inr ()) (msInnerWord (.inr ()) w) _ st st' out (Nat.le_add_left _ _) hst
      (mem_support_lowerWith_sample rb hm)

private theorem ms_corrupt_le {G : ℕ → ℕ} (hGle : ∀ κ, cert.corruptGrowth κ ≤ G κ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveMultiSessionState n (Fin m) F.State) :
    ((msCodec m n G κ (msFCodec cert κ)).enc ((F.multiSession (Fin m)).onCorrupt κ i s)).length ≤
      ((msCodec m n G κ (msFCodec cert κ)).enc s).length + (2 * (2 * n + 1) + 4 * m * G κ) := by
  let cF : WordCodec F.State := msFCodec cert κ
  change ((msCodec m n G κ cF).enc
      ⟨s.corruptLog ++ [i], fun j => (s.sessions j).map (F.onCorrupt κ i)⟩).length ≤
    ((msCodec m n G κ cF).enc s).length + _
  rw [length_msCodec_enc, length_msCodec_enc]
  dsimp only [msReserve]
  have hlog : (encList (encFinEnum (Fin n)) (s.corruptLog ++ [i])).length ≤
      (encList (encFinEnum (Fin n)) s.corruptLog).length + (2 * n + 1) := by
    rw [length_encList, length_encList, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, encFinEnum_fin_apply, encUnary_apply, List.length_replicate]
    have := i.isLt
    omega
  have hcntEq : msNoneCount (fun j => (s.sessions j).map (F.onCorrupt κ i)) =
      msNoneCount s.sessions := Finset.sum_congr rfl fun _ _ => by simp only [Option.isNone_map]
  have hcntLe : msNoneCount s.sessions ≤ m :=
    (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ => by split_ifs <;> omega).trans (by simp)
  have htab : ((msTabCodec m cF).enc (fun j => (s.sessions j).map (F.onCorrupt κ i))).length ≤
      ((msTabCodec m cF).enc s.sessions).length + m * (2 * G κ) := by
    change (encFinFn m encBits _).length ≤ (encFinFn m encBits _).length + _
    rw [length_encFinFn, length_encFinFn]
    refine (Finset.sum_le_sum (g := fun j =>
      (2 * ((optWordCodec cF).enc (s.sessions j)).length + 1) + 2 * G κ) fun j _ => ?_).trans
      (by simp [Finset.sum_add_distrib])
    dsimp only
    cases s.sessions j with
    | none => simp [optWordCodec]
    | some st =>
      have : (cF.enc (F.onCorrupt κ i st)).length ≤ (cF.enc st).length + G κ :=
        (cert.corrupt_le κ i st).trans (Nat.add_le_add_left (hGle κ) _)
      simp only [Option.map_some, optWordCodec, encSilentOption_some, encBits_apply,
        List.length_cons]
      omega
  have hres : msNoneCount s.sessions * ((s.corruptLog.length + 1) * G κ) ≤
      msNoneCount s.sessions * (s.corruptLog.length * G κ) + m * G κ := by
    rw [Nat.add_mul, one_mul, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcntLe) _
  rw [hcntEq, List.length_append, List.length_singleton]
  have h4 : 4 * m * G κ = 2 * (m * G κ) + m * (2 * G κ) := by ring
  omega

private theorem ms_normalize {G : ℕ → ℕ} (hG : ComputableInPolyTime G encUnary encUnary) :
    ComputableInPolyTime (fun x : PPTParam 0 × List Bool =>
      (msCodec m n G x.1.secParam (msFCodec cert x.1.secParam)).enc
        ((msCodec m n G x.1.secParam (msFCodec cert x.1.secParam)).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits := by
  let eIn := encProd (encPPTParam 0) encBits
  have hκ : ComputableInPolyTime (fun x : PPTParam 0 × List Bool => x.1.secParam) eIn encUnary :=
    by realize_ppt
  have hopt := computable_optNorm (msFCodec cert) (ms_norm_unary cert)
  have htab := (computable_finPiCodec_normalize
    (fun _ : Fin m => fun κ => optWordCodec (msFCodec cert κ)) (fun _ => hopt)).comp
    (by realize_ppt : ComputableInPolyTime (fun x : PPTParam 0 × List Bool =>
      (x.1.secParam, dropDelimited (dropDelimited x.2))) eIn (encProd encUnary encBits))
  have hlog := (msLogDec n).computableInPolyTime.comp (by realize_ppt : ComputableInPolyTime
    (fun x : PPTParam 0 × List Bool => undelimit (dropDelimited x.2)) eIn encBits)
  refine (computable_msPackWord m n hG hκ hlog htab).of_enc_eq fun x => ?_
  exact (msPackWord_eq (m := m) (n := n) G x.1.secParam (msFCodec cert x.1.secParam)
    ((msLogDec n).decode (undelimit (dropDelimited x.2)))
    ((msTabCodec m (msFCodec cert x.1.secParam)).decode (dropDelimited (dropDelimited x.2)))).symm

private theorem ms_view_poly (G : ℕ → ℕ) :
    ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      (F.multiSession (Fin m)).toProtocol.view x.secParam x.party
        ((msCodec m n G x.secParam (msFCodec cert x.secParam)).decode x.stateWord))
      (encAdaptiveStateArg n) (encAdaptiveMultiView m encV) :=
  ComputableInPolyTime.finFn fun j =>
    (computable_msSlotMap (m := m) _ cert.view_poly.encoding_comp j).of_enc_eq fun _ => by
      dsimp only [AdaptiveIdealFunctionality.toProtocol, AdaptiveIdealFunctionality.multiSession,
        msCodec, msRawCodec, msTabCodec, finPiCodec, optWordCodec, Function.comp_apply]
      split_ifs <;> rfl

private theorem ms_onCorrupt_poly {G : ℕ → ℕ} (hG : ComputableInPolyTime G encUnary encUnary) :
    ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      (msCodec m n G x.secParam (msFCodec cert x.secParam)).enc
        ((F.multiSession (Fin m)).toProtocol.onCorrupt x.secParam x.party
          ((msCodec m n G x.secParam (msFCodec cert x.secParam)).decode x.stateWord)))
      (encAdaptiveStateArg n) encBits := by
  have hκ : ComputableInPolyTime (AdaptiveStateArg.secParam : AdaptiveStateArg n → ℕ)
      (encAdaptiveStateArg n) encUnary := by realize_ppt
  have hlog : ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      (msLogDec n).decode (undelimit (dropDelimited x.stateWord)) ++ [x.party])
      (encAdaptiveStateArg n) (encList (encFinEnum (Fin n))) := by
    have _ := (msLogDec n).computableInPolyTime
    have _ : ComputableInPolyTime (fun b : Fin n => b)
      (encFinite (Fin n)) (encFinEnum (Fin n)) := .of_finite _
    realize_ppt
  have htab := (ComputableInPolyTime.finFn fun j : Fin m =>
    computable_msSlotMap (m := m) _ cert.onCorrupt_poly j).encoding_comp
  refine (computable_msPackWord m n hG hκ hlog htab).of_enc_eq fun x => ?_
  let cF := msFCodec cert x.secParam
  let log' := (msLogDec n).decode (undelimit (dropDelimited x.stateWord)) ++ [x.party]
  let sess' := fun j : Fin m => ((msTabCodec m cF).decode
    (dropDelimited (dropDelimited x.stateWord)) j).map (F.onCorrupt x.secParam x.party)
  refine (msPackWord_eq G x.secParam cF log' sess').symm.trans (congrArg
    (msPackWord m n G x.secParam log') (congrArg (encFinFn m encBits) (funext fun j => ?_)))
  dsimp only [sess', cF, msFCodec, msTabCodec, finPiCodec, optWordCodec,
    AdaptiveIdealFunctionality.toProtocol]
  split_ifs <;> rfl

private noncomputable def msCert [NeZero m] (G Binit : ℕ → ℕ)
    (hG : ComputableInPolyTime G encUnary encUnary) (hGle : ∀ κ, cert.corruptGrowth κ ≤ G κ)
    (hGpoly : PolyBounded (fun κ => (encUnary κ).length) G)
    (hBpoly : PolyBounded (fun x : PPTParam 0 × List Bool =>
      (encProd (encPPTParam 0) encBits x).length) (fun x => Binit x.1.secParam))
    (hInit : ∀ κ s₀, s₀ ∈ (F.init κ).eval.support → ((msFCodec cert κ).enc s₀).length ≤ Binit κ) :
    (F.multiSession (Fin m)).toProtocol.PPTCertificate
      (jointSubPartyPort m n subIn) (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV) where
  machine := {
    codec := fun κ _ => msCodec m n G κ (msFCodec cert κ)
    init := (ComputableInPolyTime.const (encProd encUnary encBits
      (0, encProd (encList (encFinEnum (Fin n))) encBits
        ([], encFinFn m encBits fun _ => [])))).isPPTOn.congr fun p => by
      simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
        AdaptiveIdealFunctionality.toProtocol, AdaptiveIdealFunctionality.multiSession]
      refine congrArg PMF.pure ?_
      have h0 := msPackWord_eq (n := n) G p.secParam (msFCodec cert p.secParam) []
        (fun _ : Fin m => none)
      simp only [msPackWord, List.length_nil, zero_mul, mul_zero] at h0
      exact h0
    handle := ((ms_branch_ppt cert hG (computable_msReplay cert hG hGle)).preprocess
      (WordCodec.callEnc_of_handler 0)).of_eq fun ⟨p, ⟨ch, w⟩, sw⟩ =>
        ms_branch_eq cert G p ch w sw
    normalize := ms_normalize cert hG
    growth := fun p w => 2 * (1 + Binit p.secParam +
      cert.machine.growth p (msInnerWord (.inl ()) w) +
      cert.machine.growth p (msInnerWord (.inr ()) w))
    growth_poly := by
      have hL1 (w : List Bool) : (msInnerWord (.inl ()) w).length ≤ 3 * w.length + 1 := by
        have := length_undelimit_le w
        have := (length_dropDelimited_le (dropDelimited w)).trans (length_dropDelimited_le w)
        dsimp only [msInnerWord]
        enc_len
      have hL2 (w : List Bool) : (msInnerWord (.inr ()) w).length ≤ w.length :=
        length_dropDelimited_le w
      growth_poly [hBpoly, cert.machine.growth_poly, hL1, hL2]
    preserve := ms_preserve cert hGle hInit }
  view_poly := ms_view_poly cert G
  viewBound := fun κ => m * (2 * (cert.viewBound κ + 1) + 1)
  viewBound_poly := by growth_poly [cert.viewBound_poly]
  view_le := fun κ i _ => length_encAdaptiveMultiView_le encV _ fun _ _ ha =>
    let ⟨st, _, hu⟩ := Option.map_eq_some_iff.mp ha
    hu ▸ cert.view_le κ i st
  onCorrupt_poly := ms_onCorrupt_poly cert hG
  corruptGrowth := fun κ => 2 * (2 * n + 1) + 4 * m * G κ
  corruptGrowth_poly := by growth_poly [hGpoly]
  corrupt_le := ms_corrupt_le cert hGle

end MsCertFields

/-- Library theorem (no cited result): `AdaptiveIdealFunctionality.multiSession (Fin m)` preserves
`AdaptiveProtocol.IsPPT` for every fixed `m, n ≥ 1`, with arbitrary (possibly non-commuting,
state-growing) `F.onCorrupt` and no reply-bound hypothesis on `F`, amortizing chronological
`corruptLog` replay via `encWithReserve`. -/
theorem AdaptiveIdealFunctionality.multiSession_isPPT
    {m n : ℕ} [NeZero m] [NeZero n] {SubIn SubOut BackQ BackR View : Type}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR}
    {encV : View ↪ List Bool} {dV : Decoder encV}
    (hF : F.toProtocol.IsPPT (WordPort.party (n := n) subIn) back dV) :
    (F.multiSession (Fin m)).toProtocol.IsPPT (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV) := by
  obtain ⟨cert⟩ := hF
  obtain ⟨cG, dG, hcG⟩ := cert.corruptGrowth_poly.exists_le
  obtain ⟨cI, dI, hcI⟩ := cert.machine.init.length_le
  let G (κ : ℕ) : ℕ := cG * (κ + 1) ^ dG
  let Binit (κ : ℕ) : ℕ := cI * ((encPPTParam 0 ⟨κ, 0, ∅⟩).length + 1) ^ dI
  have hG : ComputableInPolyTime G encUnary encUnary := by
    have _ := (ComputableInPolyTime.unary_pow dG).comp
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary)
    realize_ppt [G]
  have hB : ComputableInPolyTime (fun x : PPTParam 0 × List Bool => Binit x.1.secParam)
      (encProd (encPPTParam 0) encBits) encUnary := by
    have _ := (ComputableInPolyTime.unary_pow dI).comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool => (encPPTParam 0 ⟨x.1.secParam, 0, ∅⟩).length + 1)
      (encProd (encPPTParam 0) encBits) encUnary)
    realize_ppt [Binit]
  exact ⟨msCert cert G Binit hG
    (fun κ => by simpa only [encUnary_apply, List.length_replicate] using hcG κ)
    (by simpa only [encUnary_apply, List.length_replicate] using hG.polyBounded_length)
    (by simpa only [encUnary_apply, List.length_replicate] using hB.polyBounded_length)
    (fun κ s₀ hs₀ => hcI ⟨κ, 0, ∅⟩ _ (by
      rw [ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨s₀, hs₀, rfl⟩))⟩

end MultiSessionPPT

end Cslib.Crypto.Protocols.UC
