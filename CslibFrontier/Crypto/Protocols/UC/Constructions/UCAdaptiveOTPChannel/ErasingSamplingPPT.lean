/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSampling
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveDummy
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform strict-PPT certificates for `bhOTPChannelSampled` and `bhOTPSimSampled`

Original formalization in this library's pull-only, snapshot, erasing adaptive UC word model
(not a cited theorem and not Canetti's ITM UC model [Canetti2020]; closes the strict-PPT
certification gap for `bhOTPChannel` and `bhOTPSim` using the fair-coin sampled variants of
`UCAdaptiveOTPChannel.ErasingSampling`).

Because `bhOTPChannelSampled` and `bhOTPSimSampled` sanitize `BHState` on entry via
`bhSanitizeState` (dropping non-canonical words via `DecodablePrimeOrderGroupFamily.isElem` and
reducing `senderExp` modulo `F.order (d κ)`) and draw exponents with
`PrimeOrderGroupFamily.sampleExp`, every activation of `bhOTPChannelSampled`'s inner machine (and
of `bhOTPSimSampled`, for its embedded `BHState` field) from *any* (even unreachable) state
finishes with a sanitized inner protocol state `BHState` of encoded bit-length at most
`64 * F.elemLenBound (d κ) + 256`. That `64 * F.elemLenBound (d κ) + 256` state bound applies
strictly to the sanitized inner `BHState` (and also bounds every exported reply of the inner
machine, the erasing `adaptiveRouter`, and `bhOTPSimSampled`): `bhOTPSimSampled` uses its own
`BHSimState` bound of `256 * F.elemLenBound (d κ) + 1024` (covering the framed `BHState` and
simulator flags), and the `adaptiveRouter` certificate does not bound total state length, instead
tracking additive per-activation growth of at most `256 * F.elemLenBound (d κ) + 1024` bits for
the retained append-only `trace` history (with router no-op branches leaving the state unchanged).
Thus:

* `Machine.IsReplyBounded` holds for `bhOTPChannelSampled`'s inner machine, its `adaptiveRouter`
  (in every `CorruptionMode`, since `memory = .erasing` omits `trace` from replies), and
  `bhOTPSimSampled`, assuming only `PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no
  computability of `d` or `C₀`).
* Uniform strict-PPT certificates hold for `bhOTPChannelSampled`'s inner machine (over
  `WordInterface.protocol smtParty bhNetPort`), its `toStatic` `Protocol`, and its `adaptiveRouter`
  over `bhDummyInterface` (combining `bhAdaptivePartyInterface` and `bhAdaptiveNetPort`, in every
  `CorruptionMode`, tracking additive per-activation growth of the retained append-only `trace`
  history), assuming only `ComputableInPolyTime d encUnary F.encDesc`.
* `bhOTPSimSampled F d C₀` is uniform strict PPT (`AdaptiveAdversary.IsPPT`) over
  `fsmtAdaptiveNetPort` and `bhAdaptiveNetPort` whenever `d` and `C₀` are computable in polynomial
  time from unary `κ`, and composes via `compAdaptiveSim` with *every* strict-PPT adaptive
  adversary `A` (no admissibility hypothesis on `A`, via
  `PPTCertificate.isPPT_comp_of_replyBounded_boundedState`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.fsmtAdaptiveNetPort`: total polynomial-time routed adaptive network
  `WordPort` for `fsmtGroupAdaptive` (`WordPort.adaptiveNet smtParty smtBack`).
* `Cslib.Crypto.Protocols.UC.bhCanonNetPort`: canonical routed adaptive network `WordPort` for
  `bhOTPChannelSampled` (`WordPort.adaptiveNet smtParty bhNetPort`).
* `Cslib.Crypto.Protocols.UC.bhReqConvert`: polynomial-time re-encoding of the party index in a
  `.corrupt` request word, relating `bhCanonNetPort` and `bhAdaptiveNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_machine_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_router_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.bhOTPSimSampled_isReplyBounded`: global reply-length bounds.
* `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_machine_isPPT`,
  `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_toStatic_isPPT`,
  `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_router_isPPT`: uniform strict-PPT certificates for
  `bhOTPChannelSampled` (inner machine, static embedding, and routed machine over
  `bhDummyInterface`).
* `Cslib.Crypto.Protocols.UC.bhOTPSimSampled_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compAdaptiveSim_bhOTPSimSampled`: uniform strict-PPT
  certificates for `bhOTPSimSampled` and its composition `compAdaptiveSim` with any strict-PPT
  adaptive adversary.
* `Cslib.Crypto.Protocols.UC.bhOTPSimSampled_isReplyBounded_adaptiveNet`,
  `Cslib.Crypto.Protocols.UC.exists_bhOTPSimSampled_cert_boundedState_adaptiveNet`,
  `Cslib.Crypto.Protocols.UC.bhOTPSimSampled_isPPT_adaptiveNet`: the same reply bound and
  (bounded-state) strict-PPT certificate over the canonical port `bhCanonNetPort`.
* `Cslib.Crypto.Protocols.UC.length_encSilentOption_bhSanitizeOpt_le`: encoding-length bound for
  sanitized optional group-element words.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020
  (context only; not claimed equivalent to this pull-only word model).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ideal routed network word port -/

/-- Total polynomial-time routed adaptive network `WordPort` for `fsmtGroupAdaptive`. -/
@[expose] noncomputable def fsmtAdaptiveNetPort :
    WordPort (AdaptiveNetQ 2 SmtInput SmtBackdoor)
      (AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))) :=
  WordPort.adaptiveNet smtParty smtBack (Decoder.option Decoder.bits)

/-! ### Private codecs and sanitized-state length bounds -/

noncomputable section

private dec_structure encBHState bhStateDecoder : BHState where
  pubA : (Decoder.option Decoder.bits),
  deliveredA : (Decoder.option Decoder.bits),
  pubB : (Decoder.option Decoder.bits),
  deliveredB : (Decoder.option Decoder.bits),
  pubC : (Decoder.option Decoder.bits),
  senderExp : (Decoder.option Decoder.nat),
  pendingMsg : (Decoder.option Decoder.bits),
  senderSent : Decoder.bool,
  recvActive : Decoder.bool,
  recvKey : (Decoder.option Decoder.bits),
  delivered : (Decoder.option Decoder.bits),
  corrupted : (Decoder.finite (Finset (Fin 2)))

private dec_structure encBHSimState bhSimStateDecoder : BHSimState where
  bh : bhStateDecoder,
  lazyRecvKey : Decoder.bool,
  simDelivered : Decoder.bool

private def bhRouterEquiv :
    AdaptiveRouterState BHState BHView 2 ≃
      BHState × Finset (Fin 2) × List BHView × List BHView where
  toFun s := (s.inner, s.corrupted, s.trace 0, s.trace 1)
  invFun t := ⟨t.1, t.2.1, fun i => if i = 0 then t.2.2.1 else t.2.2.2⟩
  left_inv s := by
    rcases s with ⟨_, _, tr⟩
    dsimp only
    congr 1
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private abbrev encBHRouterTuple :
    BHState × Finset (Fin 2) × List BHView × List BHView ↪ List Bool :=
  encProd encBHState (encProd (encFinite (Finset (Fin 2)))
    (encProd (encList encBHView) (encList encBHView)))

private def encBHRouterState : AdaptiveRouterState BHState BHView 2 ↪ List Bool :=
  bhRouterEquiv.toEmbedding.trans encBHRouterTuple

private def bhRouterStateDecoder : Decoder encBHRouterState :=
  (Decoder.pair bhStateDecoder (Decoder.pair (Decoder.finite (Finset (Fin 2)))
    (Decoder.pair (Decoder.list bhViewDecoder) (Decoder.list bhViewDecoder)))).mapEquiv
    bhRouterEquiv

private def bhBound (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  64 * F.elemLenBound desc + 256

private def bhRouterGrowth (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  256 * F.elemLenBound desc + 1024

/-- Encoding-length bound for `bhSanitizeOpt`: a sanitized optional word is either `none` or a valid
encoded group element, so its `encSilentOption encBits` encoding has length at most
`F.elemLenBound desc + 1`. -/
theorem length_encSilentOption_bhSanitizeOpt_le (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (o : Option (List Bool)) :
    (encSilentOption encBits (bhSanitizeOpt F desc o)).length ≤ F.elemLenBound desc + 1 := by
  cases o with
  | none => simp [bhSanitizeOpt]
  | some w =>
    dsimp only [bhSanitizeOpt]
    split_ifs with hw
    · obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hw
      have _ := F.length_encode_le_elemLenBound desc x
      enc_len
    · simp

private theorem len_opt_of_san {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {o : Option (List Bool)} (ho : bhSanitizeOpt F desc o = o) :
    (encSilentOption encBits o).length ≤ F.elemLenBound desc + 1 :=
  ho ▸ length_encSilentOption_bhSanitizeOpt_le F desc o

private theorem len_exp_of_san {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {o : Option ℕ} (ho : o.map (· % F.order desc) = o) :
    (encSilentOption encNat o).length ≤ F.elemLenBound desc + 2 := by
  cases o with
  | none => simp
  | some a =>
    have ha : a % F.order desc = a := Option.some.inj (by simpa using ho)
    have hlt : a < F.order desc := ha ▸ Nat.mod_lt a (F.prime_order desc).pos
    have h1 := length_encNat_mono hlt.le
    have h2 := length_encNat_order_le_elemLenBound_succ F.toPrimeOrderGroupFamily desc
    enc_len

private theorem len_finset2 (C : Finset (Fin 2)) : (encFinite (Finset (Fin 2)) C).length ≤ 4 :=
  (length_encFinite_lt C).le.trans <| by
    rw [Nat.card_eq_fintype_card]
    decide

private theorem len_encBHState_of_san {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) :
    (encBHState s).length ≤ bhBound F.toPrimeOrderGroupFamily desc := by
  have _ := len_opt_of_san (congrArg BHState.pubA hs)
  have _ := len_opt_of_san (congrArg BHState.deliveredA hs)
  have _ := len_opt_of_san (congrArg BHState.pubB hs)
  have _ := len_opt_of_san (congrArg BHState.deliveredB hs)
  have _ := len_opt_of_san (congrArg BHState.pubC hs)
  have _ := len_exp_of_san (congrArg BHState.senderExp hs)
  have _ := len_opt_of_san (congrArg BHState.pendingMsg hs)
  have _ := len_opt_of_san (congrArg BHState.recvKey hs)
  have _ := len_opt_of_san (congrArg BHState.delivered hs)
  have _ := len_finset2 s.corrupted
  enc_len [encBHState_apply, encBHStateFields, bhBound]

private theorem len_encBHSimState_of_san {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : BHSimState} (hs : bhSanitizeState F desc st.bh = st.bh) :
    (encBHSimState st).length ≤ bhRouterGrowth F.toPrimeOrderGroupFamily desc := by
  have h1 := len_encBHState_of_san hs
  dsimp only [bhBound] at h1
  enc_len [encBHSimState_apply, encBHSimStateFields, bhRouterGrowth]

private theorem len_encBHView_of_san {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    (i : Fin 2) {s : BHState} (hs : bhSanitizeState F desc s = s) :
    (encBHView (bhViewOf i s)).length ≤ 16 * F.elemLenBound desc + 32 := by
  have _ := len_exp_of_san (congrArg BHState.senderExp hs)
  have _ := len_opt_of_san (congrArg BHState.pendingMsg hs)
  have _ := len_opt_of_san (congrArg BHState.recvKey hs)
  have _ := len_opt_of_san (congrArg BHState.delivered hs)
  dsimp only [bhViewOf]
  split_ifs
  · change (encSum (encProd (encSilentOption encNat) (encProd (encSilentOption encBits) encBool))
      encUnit (.inl (s.senderExp, s.pendingMsg, s.senderSent))).length ≤ _
    enc_len
  · change (encSum encUnit (encProd (encSilentOption encBits) (encSilentOption encBits))
      (.inr (s.recvKey, s.delivered))).length ≤ _
    enc_len

private def SanAdaptiveReply (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    AdaptiveNetR (List Bool) BHNetR BHView → Prop
  | .party o => bhSanitizeOpt F desc o = o
  | .net .ack => True
  | .net (.leak o) => bhSanitizeOpt F desc o = o
  | .corrupt none => True
  | .corrupt (some rep) => rep.history = none ∧ ∃ i s, bhSanitizeState F desc s = s ∧
      rep.current = bhViewOf i s

private theorem len_adaptiveReply_of_san {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {r : AdaptiveNetR (List Bool) BHNetR BHView} (hr : SanAdaptiveReply F desc r) :
    (bhAdaptiveNetPort.reply r).length ≤ bhBound F.toPrimeOrderGroupFamily desc := by
  rcases r with o | (_ | ⟨cur, hist⟩) | (o | ⟨⟩)
  · have _ := len_opt_of_san hr
    change (encSum (encSilentOption encBits) encUnit (.inl o)).length ≤ _
    enc_len [bhBound]
  · change (encSum encUnit (encSum (encSilentOption encUnit) encUnit) (.inr (.inl none))).length ≤ _
    enc_len [bhBound]
  · obtain ⟨rfl, i, s, hs, rfl⟩ := hr
    have _ := len_encBHView_of_san i hs
    change (encSum encUnit (encSum (encSilentOption (encProd encBHView (encSilentOption encUnit)))
      encUnit) (.inr (.inl (some (bhViewOf i s, none))))).length ≤ _
    enc_len [bhBound]
  · have _ := len_opt_of_san hr
    change (encSum encUnit (encSum encUnit (encSilentOption (encSilentOption encBits)))
      (.inr (.inr (some o)))).length ≤ _
    enc_len [bhBound]
  · change (encSum encUnit (encSum encUnit (encSilentOption encUnit))
      (.inr (.inr none))).length ≤ _
    enc_len [bhBound]

private theorem polyBounded_bound_of_pb {n : ℕ} (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (c k : ℕ) (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => c * F.elemLenBound (d p.secParam) + k) := by
  have hκ : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  have hsec : PolyBounded (fun p : PPTParam n => (encPPTParam n p).length) (·.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using hκ.polyBounded_length
  exact ((PolyBounded.const c).mul ((PolyBounded.of_polynomiallyBounded id hB).comp hsec)).add
    (.const k)


/-! ### Deterministic and closed-sampling PPT lemmas -/

private theorem bhSan_cor {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc} {s : BHState}
    (hs : bhSanitizeState F desc s = s) (cor : Finset (Fin 2)) :
    bhSanitizeState F desc { s with corrupted := cor } = { s with corrupted := cor } :=
  bhSanitizeState_withFlags hs s.recvActive cor

private theorem bhSan_rk {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc} {s : BHState}
    (hs : bhSanitizeState F desc s = s) {rk : Option (List Bool)}
    (hrk : bhSanitizeOpt F desc rk = rk) :
    bhSanitizeState F desc { s with recvKey := rk } = { s with recvKey := rk } :=
  bhSanitizeState_with (congrArg BHState.pubA hs) (congrArg BHState.deliveredA hs)
    (congrArg BHState.pubB hs) (congrArg BHState.deliveredB hs) (congrArg BHState.pubC hs)
    (congrArg BHState.senderExp hs) (congrArg BHState.pendingMsg hs) hrk
    (congrArg BHState.delivered hs)

private theorem bhSan_del {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc} {s : BHState}
    (hs : bhSanitizeState F desc s = s) {del : Option (List Bool)}
    (hdel : bhSanitizeOpt F desc del = del) :
    bhSanitizeState F desc { s with delivered := del } = { s with delivered := del } :=
  bhSanitizeState_with (congrArg BHState.pubA hs) (congrArg BHState.deliveredA hs)
    (congrArg BHState.pubB hs) (congrArg BHState.deliveredB hs) (congrArg BHState.pubC hs)
    (congrArg BHState.senderExp hs) (congrArg BHState.pendingMsg hs)
    (congrArg BHState.recvKey hs) hdel

private theorem bhSenderStepSampled_out {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {desc : F.Desc} {x : SmtInput} {s : BHState} {p : Option (List Bool) × BHState}
    (hp : p ∈ (bhSenderStepSampled F κ desc x s).eval.support) : p.1 = none := by
  cases x with
  | recv =>
    supp_cases hp [bhSenderStepSampled]
    rfl
  | send _ =>
    dsimp only [bhSenderStepSampled] at hp
    split_ifs at hp <;> supp_cases hp <;> rfl

private theorem bhRecvStepSampled_out {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {desc : F.Desc} {s : BHState} {p : Option (List Bool) × BHState}
    (hp : p ∈ (bhRecvStepSampled F κ desc s).eval.support) : p.1 = s.delivered := by
  rcases s with ⟨pA, dA, pB, dB, pC, se, pm, ss, ra, rk, del, cor⟩
  dsimp only [bhRecvStepSampled] at hp
  by_cases hB : pB.isNone = true
  · simp only [hB, ↓reduceIte] at hp
    cases dA with
    | none =>
      supp_cases hp
      rfl
    | some wA =>
      by_cases hwA : F.isElem (desc, wA) = true <;>
        simp only [hwA, Bool.false_eq_true, ↓reduceIte] at hp <;>
        supp_cases hp [bhRecvDeriveSampled] <;> rfl
  · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hp
    supp_cases hp
    rfl

private theorem bhDeliverASampled_out {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {desc : F.Desc} {w : List Bool} {s : BHState} {p : BHNetR × BHState}
    (hp : p ∈ (bhDeliverASampled F κ desc w s).eval.support) : p.1 = .ack := by
  dsimp only [bhDeliverASampled] at hp
  split_ifs at hp <;> supp_cases hp [bhRecvDeriveSampled] <;> rfl

@[local fun_prop] private theorem cpt_fin2_of_enum {α : Type} {enc : α ↪ List Bool} {i : α → Fin 2}
    (hi : ComputableInPolyTime i enc (encFinEnum (Fin 2))) :
    ComputableInPolyTime i enc (encFinite (Fin 2)) :=
  (ComputableInPolyTime.of_finite (id : Fin 2 → Fin 2)).comp hi

@[local fun_prop] private theorem cpt_smtParty_fst {α : Type} {enc : α ↪ List Bool}
    {q : α → Fin 2 × SmtInput} (hq : ComputableInPolyTime q enc smtParty.query) :
    ComputableInPolyTime (fun a => (q a).1) enc (encFinite (Fin 2)) :=
  cpt_fin2_of_enum ((ComputableInPolyTime.fst (encFinEnum (Fin 2)) smtIn.query).comp hq)

@[local fun_prop] private theorem cpt_smtParty_snd {α : Type} {enc : α ↪ List Bool}
    {q : α → Fin 2 × SmtInput} (hq : ComputableInPolyTime q enc smtParty.query) :
    ComputableInPolyTime (fun a => (q a).2) enc smtIn.query :=
  (ComputableInPolyTime.snd (encFinEnum (Fin 2)) smtIn.query).comp hq

private theorem cpt_bhRouter_tuple {α : Type} {enc : α ↪ List Bool}
    {rs : α → AdaptiveRouterState BHState BHView 2}
    (hrs : ComputableInPolyTime rs enc encBHRouterState) :
    ComputableInPolyTime (fun a => bhRouterEquiv (rs a)) enc encBHRouterTuple :=
  hrs.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_bhRouter_inner {α : Type} {enc : α ↪ List Bool}
    {rs : α → AdaptiveRouterState BHState BHView 2}
    (hrs : ComputableInPolyTime rs enc encBHRouterState) :
    ComputableInPolyTime (fun a => (rs a).inner) enc encBHState :=
  (cpt_bhRouter_tuple hrs).fst'

@[local fun_prop] private theorem cpt_bhRouter_corrupted {α : Type} {enc : α ↪ List Bool}
    {rs : α → AdaptiveRouterState BHState BHView 2}
    (hrs : ComputableInPolyTime rs enc encBHRouterState) :
    ComputableInPolyTime (fun a => (rs a).corrupted) enc (encFinite (Finset (Fin 2))) :=
  (cpt_bhRouter_tuple hrs).snd'.fst'

@[local fun_prop] private theorem cpt_bhRouter_trace0 {α : Type} {enc : α ↪ List Bool}
    {rs : α → AdaptiveRouterState BHState BHView 2}
    (hrs : ComputableInPolyTime rs enc encBHRouterState) :
    ComputableInPolyTime (fun a => (rs a).trace 0) enc (encList encBHView) :=
  (cpt_bhRouter_tuple hrs).snd'.snd'.fst'

@[local fun_prop] private theorem cpt_bhRouter_trace1 {α : Type} {enc : α ↪ List Bool}
    {rs : α → AdaptiveRouterState BHState BHView 2}
    (hrs : ComputableInPolyTime rs enc encBHRouterState) :
    ComputableInPolyTime (fun a => (rs a).trace 1) enc (encList encBHView) :=
  (cpt_bhRouter_tuple hrs).snd'.snd'.snd'

@[local fun_prop] private theorem cpt_bhSanitizeOpt (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {o : α → Option (List Bool)}
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (ho : ComputableInPolyTime o enc (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => bhSanitizeOpt F (desc a) (o a)) enc
      (encSilentOption encBits) := by
  have hfn : (fun a => bhSanitizeOpt F (desc a) (o a)) = fun a =>
      if (o a).isSome && F.isElem (desc a, (o a).getD []) then o a else none :=
    funext fun a => by cases o a <;> simp [bhSanitizeOpt]
  rw [hfn]
  realize_ppt

@[local fun_prop] private theorem cpt_bhSanitizeState (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {s : α → BHState}
    (hd : ComputableInPolyTime desc enc F.encDesc) (hs : ComputableInPolyTime s enc encBHState) :
    ComputableInPolyTime (fun a => bhSanitizeState F (desc a) (s a)) enc encBHState := by
  have hmod : ComputableInPolyTime (fun a => (s a).senderExp.map (· % F.order (desc a))) enc
      (encSilentOption encNat) := by
    have hfn : (fun a => (s a).senderExp.map (· % F.order (desc a))) = fun a =>
        if (s a).senderExp.isSome then some ((s a).senderExp.getD 0 % F.order (desc a)) else none :=
      funext fun a => by cases (s a).senderExp <;> rfl
    rw [hfn]
    have _ := ComputableInPolyTime.binary_mod' (by realize_ppt : ComputableInPolyTime
      (fun a => (s a).senderExp.getD 0) enc encNat) (F.computableInPolyTime_order_comp hd)
    realize_ppt
  realize_ppt [bhSanitizeState]

@[local fun_prop] private theorem cpt_bhFinishSenderWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {s : α → BHState}
    (hd : ComputableInPolyTime desc enc F.encDesc) (hs : ComputableInPolyTime s enc encBHState) :
    ComputableInPolyTime (fun a => bhFinishSenderWord F (desc a) (s a)) enc encBHState := by
  have hfn : (fun a => bhFinishSenderWord F (desc a) (s a)) = fun a =>
      let t := s a
      if !t.senderSent && t.senderExp.isSome && t.pendingMsg.isSome && t.deliveredB.isSome &&
          F.isElem (desc a, t.pendingMsg.getD []) && F.isElem (desc a, t.deliveredB.getD []) then
        { t with
          senderExp := none, pendingMsg := none, senderSent := true
          pubC := some (F.add (desc a, t.pendingMsg.getD [],
            F.smul (desc a, t.senderExp.getD 0, t.deliveredB.getD []))) }
      else t := funext fun a => by
    dsimp only [bhFinishSenderWord]
    cases (s a).senderSent <;> cases (s a).senderExp <;> cases (s a).pendingMsg <;>
      cases (s a).deliveredB <;> simp
  rw [hfn]
  realize_ppt

@[local fun_prop] private theorem cpt_bhDeliverB (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {w : α → List Bool} {s : α → BHState}
    (hd : ComputableInPolyTime desc enc F.encDesc) (hw : ComputableInPolyTime w enc encBits)
    (hs : ComputableInPolyTime s enc encBHState) :
    ComputableInPolyTime (fun a => bhDeliverB F (desc a) (w a) (s a)) enc encBHState := by
  realize_ppt [bhDeliverB]

@[local fun_prop] private theorem cpt_bhWordSubOpt (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {o₁ o₂ : α → Option (List Bool)}
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (h₁ : ComputableInPolyTime o₁ enc (encSilentOption encBits))
    (h₂ : ComputableInPolyTime o₂ enc (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => bhWordSubOpt F (desc a) (o₁ a) (o₂ a)) enc
      (encSilentOption encBits) := by
  have hfn : (fun a => bhWordSubOpt F (desc a) (o₁ a) (o₂ a)) = fun a =>
      if (o₁ a).isSome && (o₂ a).isSome && F.isElem (desc a, (o₁ a).getD []) &&
          F.isElem (desc a, (o₂ a).getD []) then
        some (F.toPrimeOrderGroupFamily.wordSub (desc a) ((o₁ a).getD []) ((o₂ a).getD []))
      else none := funext fun a => by cases o₁ a <;> cases o₂ a <;> simp [bhWordSubOpt]
  rw [hfn]
  realize_ppt

@[local fun_prop] private theorem cpt_bhDeliverCWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {w : α → List Bool} {s : α → BHState}
    (hd : ComputableInPolyTime desc enc F.encDesc) (hw : ComputableInPolyTime w enc encBits)
    (hs : ComputableInPolyTime s enc encBHState) :
    ComputableInPolyTime (fun a => bhDeliverCWord F (desc a) (w a) (s a)) enc encBHState := by
  let oM (a : α) := bhWordSubOpt F (desc a) (some (w a)) (s a).recvKey
  have _ : ComputableInPolyTime oM enc (encSilentOption encBits) :=
    cpt_bhWordSubOpt F hd (by realize_ppt) (by realize_ppt)
  have hfn : (fun a => bhDeliverCWord F (desc a) (w a) (s a)) = fun a =>
      let t := s a
      if t.delivered.isNone &&
          (decide (t.pubC = some (w a)) || (t.pubC.isNone && decide ((0 : Fin 2) ∈ t.corrupted))) &&
          (oM a).isSome then
        { t with recvKey := none, delivered := oM a }
      else t := funext fun a => by
    dsimp only [bhDeliverCWord, oM]
    split_ifs <;> cases h : bhWordSubOpt F (desc a) (some (w a)) (s a).recvKey <;> simp_all
  rw [hfn]
  realize_ppt

@[local fun_prop] private theorem cpt_bhViewOf {α : Type} {enc : α ↪ List Bool}
    {i : α → Fin 2} {s : α → BHState} (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hs : ComputableInPolyTime s enc encBHState) :
    ComputableInPolyTime (fun a => bhViewOf (i a) (s a)) enc encBHView := by
  let eV := encSum (encProd (encSilentOption encNat) (encProd (encSilentOption encBits) encBool))
    (encProd (encSilentOption encBits) (encSilentOption encBits))
  exact (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun a => decide (i a = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime
      (fun a => Sum.inl ((s a).senderExp, (s a).pendingMsg, (s a).senderSent)) enc eV)
    (by realize_ppt : ComputableInPolyTime
      (fun a => Sum.inr ((s a).recvKey, (s a).delivered)) enc eV)).of_enc_eq fun a => by
    by_cases h : i a = 0 <;> simp [bhViewOf, h, encBHView, eV]

@[local fun_prop] private theorem cpt_bhNetReply_leak {α : Type} {enc : α ↪ List Bool}
    {o : α → Option (List Bool)} (ho : ComputableInPolyTime o enc (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => BHNetR.leak (o a)) enc bhNetPort.reply :=
  ((ComputableInPolyTime.optionSome (encSilentOption encBits)).comp ho).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_bhAdaptiveNetReply_corrupt {α : Type} {enc : α ↪ List Bool}
    {v : α → BHView} (hv : ComputableInPolyTime v enc encBHView) :
    ComputableInPolyTime
      (fun a => AdaptiveNetR.corrupt (some { current := v a, history := none } :
        Option (CorruptionReport BHView)) : α → AdaptiveNetR (List Bool) BHNetR BHView)
      enc bhAdaptiveNetPort.reply :=
  ((ComputableInPolyTime.sumInr smtParty.reply _).comp
    ((ComputableInPolyTime.sumInl
        (encSilentOption (encCorruptionReport BHView encBHView)) bhNetPort.reply).comp
      ((ComputableInPolyTime.optionSome (encCorruptionReport BHView encBHView)).comp
        ((hv.prod (ComputableInPolyTime.const (none : Option (List BHView)))).of_enc_eq
          (g := fun a => ({ current := v a, history := none } : CorruptionReport BHView))
          fun _ => rfl)))).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_bhAdaptiveNetReply_party {α : Type} {enc : α ↪ List Bool}
    {o : α → Option (List Bool)} (ho : ComputableInPolyTime o enc (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun a => (AdaptiveNetR.party (o a) : AdaptiveNetR (List Bool) BHNetR BHView))
      enc bhAdaptiveNetPort.reply :=
  ((ComputableInPolyTime.sumInl (encSilentOption encBits)
    (encSum (encSilentOption (encCorruptionReport BHView encBHView))
      bhNetPort.reply)).comp ho).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_bhAdaptiveNetReply_net {α : Type} {enc : α ↪ List Bool}
    {r : α → BHNetR} (hr : ComputableInPolyTime r enc bhNetPort.reply) :
    ComputableInPolyTime
      (fun a => (AdaptiveNetR.net (r a) : AdaptiveNetR (List Bool) BHNetR BHView))
      enc bhAdaptiveNetPort.reply :=
  ((ComputableInPolyTime.sumInr smtParty.reply _).comp
    ((ComputableInPolyTime.sumInr
        (encSilentOption (encCorruptionReport BHView encBHView)) bhNetPort.reply).comp
      hr)).of_enc_eq fun _ => rfl

private theorem cpt_bhRouter_mk {α : Type} {enc : α ↪ List Bool}
    {inn : α → BHState} {cor : α → Finset (Fin 2)} {t0 t1 : α → List BHView}
    (hi : ComputableInPolyTime inn enc encBHState)
    (hc : ComputableInPolyTime cor enc (encFinite (Finset (Fin 2))))
    (h0 : ComputableInPolyTime t0 enc (encList encBHView))
    (h1 : ComputableInPolyTime t1 enc (encList encBHView)) :
    ComputableInPolyTime (fun a => (⟨inn a, cor a, fun i => if i = 0 then t0 a else t1 a⟩ :
      AdaptiveRouterState BHState BHView 2)) enc encBHRouterState :=
  (hi.prod (hc.prod (h0.prod h1))).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_bhRouter_snap (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {desc : α → F.Desc} {inn : α → BHState}
    {rs : α → AdaptiveRouterState BHState BHView 2}
    (hd : ComputableInPolyTime desc enc F.encDesc) (hi : ComputableInPolyTime inn enc encBHState)
    (hrs : ComputableInPolyTime rs enc encBHRouterState) :
    ComputableInPolyTime (fun a => (⟨inn a, (rs a).corrupted, fun j =>
      (rs a).trace j ++ [bhViewOf j (bhSanitizeState F (desc a) (inn a))]⟩ :
      AdaptiveRouterState BHState BHView 2)) enc encBHRouterState := by
  refine (cpt_bhRouter_mk hi (cpt_bhRouter_corrupted hrs)
    (by realize_ppt : ComputableInPolyTime
      (fun a => (rs a).trace 0 ++ [bhViewOf 0 (bhSanitizeState F (desc a) (inn a))])
      enc (encList encBHView))
    (by realize_ppt : ComputableInPolyTime
      (fun a => (rs a).trace 1 ++ [bhViewOf 1 (bhSanitizeState F (desc a) (inn a))])
      enc (encList encBHView))).of_enc_eq fun a => ?_
  dsimp only [encBHRouterState, bhRouterEquiv]
  simp

private def bhNetQToSum :
    BHNetQ → (Unit ⊕ Unit ⊕ Unit) ⊕ (List Bool ⊕ List Bool ⊕ List Bool)
  | .leakA => .inl (.inl ()) | .leakB => .inl (.inr (.inl ()))
  | .leakC => .inl (.inr (.inr ())) | .deliverA w => .inr (.inl w)
  | .deliverB w => .inr (.inr (.inl w)) | .deliverC w => .inr (.inr (.inr w))

private def bhAdaptiveNetQToSum :
    AdaptiveNetQ 2 SmtInput BHNetQ → (Fin 2 × SmtInput) ⊕ Fin 2 ⊕ BHNetQ
  | .party i x => .inl (i, x) | .corrupt i => .inr (.inl i) | .net nq => .inr (.inr nq)

private theorem cpt_bhNetQToSum {α : Type} {enc : α ↪ List Bool} {q : α → BHNetQ}
    (hq : ComputableInPolyTime q enc bhNetPort.query) :
    ComputableInPolyTime (fun a => bhNetQToSum (q a)) enc
      (encSum (encSum encUnit (encSum encUnit encUnit))
        (encSum encBits (encSum encBits encBits))) :=
  hq.of_enc_eq fun a => by cases q a <;> rfl

private theorem cpt_bhAdaptiveNetQToSum {α : Type} {enc : α ↪ List Bool}
    {q : α → AdaptiveNetQ 2 SmtInput BHNetQ}
    (hq : ComputableInPolyTime q enc bhAdaptiveNetPort.query) :
    ComputableInPolyTime (fun a => bhAdaptiveNetQToSum (q a)) enc
      (encSum smtParty.query (encSum (encFinEnum (Fin 2)) bhNetPort.query)) :=
  hq.of_enc_eq fun a => by cases q a <;> rfl

private theorem ppt_bhRecvDeriveSampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k : α → ℕ} {desc : α → F.Desc} {wA : α → List Bool} {s : α → BHState}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime desc enc F.encDesc)
    (hwA : ComputableInPolyTime wA enc encBits) (hs : ComputableInPolyTime s enc encBHState) :
    IsPPTOn enc encBHState (fun a => bhRecvDeriveSampled F (k a) (desc a) (wA a) (s a)) :=
  (F.toPrimeOrderGroupFamily.isPPTOn_sampleExp hk hd).bind_with (by realize_ppt)

private theorem ppt_bhSenderStepSampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k : α → ℕ} {desc : α → F.Desc} {x : α → SmtInput} {s : α → BHState}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime desc enc F.encDesc)
    (hx : ComputableInPolyTime x enc smtIn.query) (hs : ComputableInPolyTime s enc encBHState) :
    IsPPTOn enc (encProd smtParty.reply encBHState)
      (fun a => bhSenderStepSampled F (k a) (desc a) (x a) (s a)) := by
  let oM (a : α) : Option (List Bool) := SmtInput.equivOption (x a)
  have _ : ComputableInPolyTime oM enc (encSilentOption encBits) := hx.of_enc_eq fun _ => rfl
  let body (a : α) (r : ℕ) : Option (List Bool) × BHState :=
    (none, bhFinishSenderWord F (desc a) { s a with
      pubA := some (F.smul (desc a, r, F.encode (desc a) (F.generator (desc a))))
      senderExp := some r, pendingMsg := some ((oM a).getD []) })
  refine (IsPPTOn.cond (condition := fun a =>
      (oM a).isSome && (s a).pendingMsg.isNone && !(s a).senderSent &&
        F.isElem (desc a, (oM a).getD [])) (by realize_ppt)
    ((F.toPrimeOrderGroupFamily.isPPTOn_sampleExp hk hd).map_with (f := body)
      (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => body p.1 p.2)
        (encProd enc encNat) (encProd (encSilentOption encBits) encBHState)))
    (by realize_ppt : ComputableInPolyTime
      (fun a => ((none : Option (List Bool)), bhFinishSenderWord F (desc a) (s a)))
      enc (encProd (encSilentOption encBits) encBHState)).isPPTOn).congr fun a => by
    cases h : x a <;> simp [h, bhSenderStepSampled, oM, body, SmtInput.equivOption]

private theorem ppt_bhRecvStepSampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k : α → ℕ} {desc : α → F.Desc} {s : α → BHState}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime desc enc F.encDesc)
    (hs : ComputableInPolyTime s enc encBHState) :
    IsPPTOn enc (encProd smtParty.reply encBHState)
      (fun a => bhRecvStepSampled F (k a) (desc a) (s a)) := by
  let s₁ (a : α) : BHState := { s a with recvActive := true }
  have hs₁ : ComputableInPolyTime s₁ enc encBHState := by realize_ppt
  refine (IsPPTOn.cond (condition := fun a => (s₁ a).pubB.isNone && (s₁ a).deliveredA.isSome &&
      F.isElem (desc a, (s₁ a).deliveredA.getD [])) (by realize_ppt)
    ((ppt_bhRecvDeriveSampled F hk hd
      (by realize_ppt : ComputableInPolyTime (fun a => (s₁ a).deliveredA.getD []) enc encBits)
      hs₁).map (by realize_ppt : ComputableInPolyTime (fun b : BHState => (b.delivered, b))
        encBHState (encProd (encSilentOption encBits) encBHState)))
    (by realize_ppt : ComputableInPolyTime (fun a => ((s₁ a).delivered, s₁ a)) enc
      (encProd (encSilentOption encBits) encBHState)).isPPTOn).congr fun a => by
    dsimp only [bhRecvStepSampled, s₁]
    cases (s a).pubB <;> cases (s a).deliveredA <;> simp

private theorem ppt_bhPartyStep (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k : α → ℕ} {desc : α → F.Desc} {i : α → Fin 2} {x : α → SmtInput}
    {s : α → BHState} (hk : ComputableInPolyTime k enc encUnary)
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hx : ComputableInPolyTime x enc smtIn.query) (hs : ComputableInPolyTime s enc encBHState) :
    IsPPTOn enc (encProd smtParty.reply encBHState) (fun a =>
      if i a = 0 then bhSenderStepSampled F (k a) (desc a) (x a) (s a)
      else bhRecvStepSampled F (k a) (desc a) (s a)) :=
  IsPPTOn.ite (by realize_ppt) (ppt_bhSenderStepSampled F hk hd hx hs)
    (ppt_bhRecvStepSampled F hk hd hs)

private theorem ppt_bhDeliverASampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k : α → ℕ} {desc : α → F.Desc} {w : α → List Bool} {s : α → BHState}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime desc enc F.encDesc)
    (hw : ComputableInPolyTime w enc encBits) (hs : ComputableInPolyTime s enc encBHState) :
    IsPPTOn enc (encProd bhNetPort.reply encBHState)
      (fun a => bhDeliverASampled F (k a) (desc a) (w a) (s a)) := by
  let s₁ (a : α) : BHState := { s a with deliveredA := some (w a) }
  have hacc : ComputableInPolyTime (fun a => (s a).deliveredA.isNone &&
      (decide ((s a).pubA = some (w a)) ||
        ((s a).pubA.isNone && decide ((0 : Fin 2) ∈ (s a).corrupted))) &&
      F.isElem (desc a, w a)) enc encBool := by realize_ppt
  have hder : ComputableInPolyTime (fun a => (s a).recvActive &&
      decide ((1 : Fin 2) ∉ (s a).corrupted) && (s a).pubB.isNone) enc encBool := by realize_ppt
  refine (IsPPTOn.cond hacc
    (IsPPTOn.cond hder
      ((ppt_bhRecvDeriveSampled F hk hd hw
        (by realize_ppt : ComputableInPolyTime s₁ enc encBHState)).map
        (by realize_ppt : ComputableInPolyTime (fun b : BHState => (BHNetR.ack, b))
          encBHState (encProd bhNetPort.reply encBHState)))
      (by realize_ppt : ComputableInPolyTime (fun a => (BHNetR.ack, s₁ a)) _ _).isPPTOn)
    (by realize_ppt : ComputableInPolyTime (fun a => (BHNetR.ack, s a)) _ _).isPPTOn).congr
    fun a => by
      dsimp only [bhDeliverASampled, s₁]
      split_ifs <;> simp_all

private theorem ppt_bhNetStepSampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k : α → ℕ} {desc : α → F.Desc} {q : α → BHNetQ} {s : α → BHState}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime desc enc F.encDesc)
    (hq : ComputableInPolyTime q enc bhNetPort.query) (hs : ComputableInPolyTime s enc encBHState) :
    IsPPTOn enc (encProd bhNetPort.reply encBHState)
      (fun a => bhNetStepSampled F (k a) (desc a) (q a) (s a)) := by
  let eOut := encProd bhNetPort.reply encBHState
  let hL : IsPPTOn (encProd enc (encSum encUnit (encSum encUnit encUnit))) eOut _ :=
    IsPPTOn.sumElimSnd
      (by realize_ppt : ComputableInPolyTime (fun p : α × Unit =>
        (BHNetR.leak (s p.1).pubA, s p.1)) _ eOut).isPPTOn
      (IsPPTOn.sumElimSnd
        (by realize_ppt : ComputableInPolyTime (fun p : α × Unit =>
          (BHNetR.leak (s p.1).pubB, s p.1)) _ eOut).isPPTOn
        (by realize_ppt : ComputableInPolyTime (fun p : α × Unit =>
          (BHNetR.leak (s p.1).pubC, s p.1)) _ eOut).isPPTOn)
  let hD : IsPPTOn (encProd enc (encSum encBits (encSum encBits encBits))) eOut _ :=
    IsPPTOn.sumElimSnd
      (ppt_bhDeliverASampled F (hk.comp (.fst _ _)) (hd.comp (.fst _ _)) (.snd _ _)
        (hs.comp (.fst _ _)))
      (IsPPTOn.sumElimSnd
        (by realize_ppt : ComputableInPolyTime (fun p : α × List Bool =>
          (BHNetR.ack, bhDeliverB F (desc p.1) p.2 (s p.1))) _ eOut).isPPTOn
        (by realize_ppt : ComputableInPolyTime (fun p : α × List Bool =>
          (BHNetR.ack, bhDeliverCWord F (desc p.1) p.2 (s p.1))) _ eOut).isPPTOn)
  exact ((IsPPTOn.sumElimSnd hL hD).preprocess
    (ComputableInPolyTime.id'.prod (cpt_bhNetQToSum hq))).congr fun a => by cases q a <;> rfl

/-! ### Protocol postconditions, reply bounds, and strict-PPT certificates -/

private theorem bhProto_step_san {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    (q : (Fin 2 × SmtInput) ⊕ BHNetQ) (s : BHState)
    {y : protocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR q × BHState}
    (hy : y ∈ OracleComp.support ((((bhOTPChannelSampled F d).machine κ).handle q).run s)) :
    bhSanitizeState F (d κ) y.2 = y.2 ∧
      match q, y.1 with
      | .inl _, o => bhSanitizeOpt F (d κ) o = o
      | .inr _, r => SanAdaptiveReply F (d κ) (.net r) := by
  have hs0 := bhSanitizeState_idemp F (d κ) s
  rcases q with ⟨i, x⟩ | nq
  · change y ∈ OracleComp.support (ProbOracleComp.sample (if i = 0 then
        bhSenderStepSampled F κ (d κ) x (bhSanitizeState F (d κ) s)
      else bhRecvStepSampled F κ (d κ) (bhSanitizeState F (d κ) s))) at hy
    rw [ProbOracleComp.support_sample] at hy
    split_ifs at hy
    · exact ⟨bhSanitizeState_bhSenderStepSampled hs0 hy, by
        rw [bhSenderStepSampled_out hy]
        rfl⟩
    · exact ⟨bhSanitizeState_bhRecvStepSampled hs0 hy, by
        rw [bhRecvStepSampled_out hy]
        exact congrArg BHState.delivered hs0⟩
  · change y ∈ OracleComp.support (ProbOracleComp.sample
      (bhNetStepSampled F κ (d κ) nq (bhSanitizeState F (d κ) s))) at hy
    rw [ProbOracleComp.support_sample] at hy
    cases nq with
    | leakA =>
      supp_cases hy [bhNetStepSampled]
      exact ⟨hs0, congrArg BHState.pubA hs0⟩
    | leakB =>
      supp_cases hy [bhNetStepSampled]
      exact ⟨hs0, congrArg BHState.pubB hs0⟩
    | leakC =>
      supp_cases hy [bhNetStepSampled]
      exact ⟨hs0, congrArg BHState.pubC hs0⟩
    | deliverA w =>
      exact ⟨bhSanitizeState_bhDeliverASampled hs0 hy, by
        rw [bhDeliverASampled_out hy]
        trivial⟩
    | deliverB w =>
      supp_cases hy [bhNetStepSampled]
      exact ⟨bhSanitizeState_bhDeliverB w hs0, trivial⟩
    | deliverC w =>
      supp_cases hy [bhNetStepSampled]
      exact ⟨bhSanitizeState_bhDeliverCWord w hs0, trivial⟩

/-- Global reply-length bound for the inner machine of `bhOTPChannelSampled` over
`WordInterface.protocol smtParty bhNetPort`. -/
theorem bhOTPChannelSampled_machine_isReplyBounded (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => (bhOTPChannelSampled F d).machine κ)
      WordInterface.empty (WordInterface.protocol smtParty bhNetPort) := by
  refine ⟨fun p => bhBound F.toPrimeOrderGroupFamily (d p.secParam),
    polyBounded_bound_of_pb F.toPrimeOrderGroupFamily 64 256 hB, fun p q s y hy => ?_⟩
  have hsup := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rcases q with ⟨i, x⟩ | nq
  · have hm := (bhProto_step_san (.inl (i, x)) s hsup).2
    have _ := len_opt_of_san hm
    change (encSilentOption encBits y.1).length ≤ _
    enc_len [bhBound]
  · have hm := (bhProto_step_san (.inr nq) s hsup).2
    rcases y with ⟨o | ⟨⟩, _⟩
    · have _ := len_opt_of_san hm
      change (encSilentOption (encSilentOption encBits) (some o)).length ≤ _
      enc_len [bhBound]
    · change (encSilentOption encUnit none).length ≤ _
      enc_len [bhBound]

private theorem isOraclePPTOn_wordHandle_cases {n : ℕ} {ι : Type} {E : ι → Type}
    {I : WordInterface E} (M : (κ : ℕ) → Finset (Fin n) → Machine OracleSpec.empty E)
    (codec : ∀ κ C, WordCodec (M κ C).State)
    (h : ∀ c : I.Channel, IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite I.Channel) encBits) (encProd encBits encBits)
      fun z => wordHandle M WordInterface.empty I codec z.1 (c, z.2.1.2) z.2.2) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite I.Channel) encBits)
      (encProd encBits encBits)
      fun z => wordHandle M WordInterface.empty I codec z.1 z.2.1 z.2.2 :=
  (IsOraclePPTOn.finite_cases (tagEncoding := encFinite I.Channel) (tag := fun z => z.2.1.1)
    (by realize_ppt [encHandlerCall]) h).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl

private theorem isPPTOn_encode_pair {α β γ : Type} {eα : α ↪ List Bool} {eβ : β ↪ List Bool}
    {eγ : γ ↪ List Bool} {f : α → ProbComp (β × γ)} (hf : IsPPTOn eα (encProd eβ eγ) f) :
    IsPPTOn eα (encProd encBits encBits) fun a => (fun p => (eβ p.1, eγ p.2)) <$> f a :=
  hf.map (by realize_ppt : ComputableInPolyTime (fun p : β × γ => (eβ p.1, eγ p.2))
    (encProd eβ eγ) (encProd encBits encBits))

private noncomputable def bhProtoCert (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (n : ℕ)
    (initFn : Finset (Fin n) → BHState)
    (hinit : ComputableInPolyTime initFn (encFinite (Finset (Fin n))) encBHState) :
    PPTCertificate (fun κ C =>
        { State := BHState, init := pure (initFn C),
          handle := ((bhOTPChannelSampled F d).machine κ).handle })
      WordInterface.empty (WordInterface.protocol smtParty bhNetPort) where
  codec _ _ := WordCodec.ofDecoder bhStateDecoder
  init := (by realize_ppt : ComputableInPolyTime
    (fun p : PPTParam n => encBHState (initFn p.corrupted)) (encPPTParam n) encBits).isPPTOn.congr
    fun _ => by simp
  handle := by
    let I := WordInterface.protocol smtParty bhNetPort
    let eH := encHandlerCall (encPPTParam n) (encFinite I.Channel) encBits
    have _ := bhStateDecoder.computableInPolyTime
    have _ := smtParty.queryDecoder.computableInPolyTime
    have _ := bhNetPort.queryDecoder.computableInPolyTime
    refine isOraclePPTOn_wordHandle_cases _ _ fun c => ?_
    have hk : ComputableInPolyTime (fun z : PPTParam n × (I.Channel × List Bool) × List Bool =>
        z.1.secParam) eH encUnary := by realize_ppt [eH, encHandlerCall]
    have hdesc := hd.comp hk
    have hst : ComputableInPolyTime (fun z : PPTParam n × (I.Channel × List Bool) × List Bool =>
        bhSanitizeState F (d z.1.secParam) (bhStateDecoder.decode z.2.2)) eH encBHState := by
      realize_ppt [eH, encHandlerCall]
    rcases c with ⟨⟩ | ⟨⟩
    · have hpq : ComputableInPolyTime (fun z : PPTParam n × (I.Channel × List Bool) × List Bool =>
          smtParty.queryDecoder.decode z.2.1.2) eH smtParty.query := by
        realize_ppt [eH, encHandlerCall]
      have hbody := isPPTOn_encode_pair (ppt_bhPartyStep F hk hdesc (cpt_smtParty_fst hpq)
        (cpt_smtParty_snd hpq) hst)
      exact (WordInterface.empty.isOraclePPTOn_lowerWith_sample (lim := fun _ => 0) hbody).congr
        fun _ _ _ _ => by
          dsimp only [wordHandle, I, WordInterface.protocol, WordInterface.sum, WordInterface.net,
            bhOTPChannelSampled, StateT.run, StateT.mk, Function.comp_apply, Decoder.decode]
          simp only [ProbOracleComp.lowerWith_sample]
          rw [← ProbOracleComp.sample_map]
          rfl
    · have hnq : ComputableInPolyTime (fun z : PPTParam n × (I.Channel × List Bool) × List Bool =>
          bhNetPort.queryDecoder.decode z.2.1.2) eH bhNetPort.query := by
        realize_ppt [eH, encHandlerCall]
      have hbody := isPPTOn_encode_pair (ppt_bhNetStepSampled F hk hdesc hnq hst)
      exact (WordInterface.empty.isOraclePPTOn_lowerWith_sample (lim := fun _ => 0) hbody).congr
        fun _ _ _ _ => by
          dsimp only [wordHandle, I, WordInterface.protocol, WordInterface.sum, WordInterface.net,
            bhOTPChannelSampled, StateT.run, StateT.mk, Function.comp_apply]
          simp only [ProbOracleComp.lowerWith_sample]
          rw [← ProbOracleComp.sample_map]
          rfl
  normalize := WordCodec.computable_normalize_ofDecoder bhStateDecoder
  growth p _ := bhBound F.toPrimeOrderGroupFamily (d p.secParam)
  growth_poly := (polyBounded_bound_of_pb F.toPrimeOrderGroupFamily 64 256
    (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)).comp (g := Prod.fst)
    (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  preserve p req s res hres := by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (by
      simpa only [wordHandle, WordCodec.ofDecoder, bhStateDecoder.decode_enc] using hres)
    have hsup := ProbOracleComp.support_lowerWith_subset _ _ _ hy
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩ <;>
      exact (len_encBHState_of_san (bhProto_step_san _ s hsup).1).trans (Nat.le_add_left _ _)

/-- Uniform strict-PPT certificate for the inner machine of `bhOTPChannelSampled F d`. -/
theorem bhOTPChannelSampled_machine_isPPT (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => (bhOTPChannelSampled F d).machine κ)
      WordInterface.empty (WordInterface.protocol smtParty bhNetPort) :=
  ⟨bhProtoCert F hd 0 (fun _ => {}) (.const ({} : BHState))⟩

/-- Uniform strict-PPT certificate for the static embedding `(bhOTPChannelSampled F d).toStatic`. -/
theorem bhOTPChannelSampled_toStatic_isPPT (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (bhOTPChannelSampled F d).toStatic.IsPPT smtParty bhNetPort := by
  have heq : (bhOTPChannelSampled F d).toStatic = fun κ C =>
      { State := BHState, init := pure { corrupted := C },
        handle := ((bhOTPChannelSampled F d).machine κ).handle } := by
    funext κ C
    have hi : ((bhOTPChannelSampled F d).applyInitialCorruptions κ C <$>
        ((bhOTPChannelSampled F d).machine κ).init : ProbComp BHState) =
        pure { corrupted := C } := by
      have hm : ((bhOTPChannelSampled F d).machine κ).init = (pure {} : ProbComp BHState) := rfl
      have hcor := applyInitialCorruptions_bhOTPChannelSampled F d κ C
      calc (bhOTPChannelSampled F d).applyInitialCorruptions κ C <$>
            ((bhOTPChannelSampled F d).machine κ).init
          = pure ((bhOTPChannelSampled F d).applyInitialCorruptions κ C {}) := by
            rw [hm]
            exact map_pure _ _
        _ = pure { corrupted := C } := congrArg pure hcor
    let mkM (init : ProbComp BHState) :
        Machine OracleSpec.empty (protocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR) :=
      { State := BHState, init := init, handle := ((bhOTPChannelSampled F d).machine κ).handle }
    exact congrArg mkM hi
  rw [Protocol.IsPPT, heq]
  exact ⟨bhProtoCert F hd 2 (fun C => { corrupted := C }) (by realize_ppt)⟩

private theorem len_routerSnap_le {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s' : BHState} (hs' : bhSanitizeState F desc s' = s')
    (rs : AdaptiveRouterState BHState BHView 2) (cor' : Finset (Fin 2)) (append : Bool) :
    let tr' : Fin 2 → List BHView := if append then fun j => rs.trace j ++ [bhViewOf j s']
      else rs.trace
    (encBHRouterState ⟨s', cor', tr'⟩).length ≤
      (encBHRouterState rs).length + bhRouterGrowth F.toPrimeOrderGroupFamily desc := by
  intro tr'
  have _ := len_encBHState_of_san hs'
  have _ := len_finset2 cor'
  have _ := len_encBHView_of_san 0 hs'
  have _ := len_encBHView_of_san 1 hs'
  have _ := length_encList_append_singleton encBHView (rs.trace 0) (bhViewOf 0 s')
  have _ := length_encList_append_singleton encBHView (rs.trace 1) (bhViewOf 1 s')
  cases append <;>
    simp only [tr', encBHRouterState, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      bhRouterEquiv, Equiv.coe_fn_mk, encBHRouterTuple, ↓reduceIte, Bool.false_eq_true,
      length_encProd] <;>
    dsimp only [bhBound, bhRouterGrowth] at * <;> omega

private theorem bhRouter_snap_post {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {R : Type} (rs : AdaptiveRouterState BHState BHView 2)
    (q : (Fin 2 × SmtInput) ⊕ BHNetQ)
    (g : protocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR q → R)
    {y : R × AdaptiveRouterState BHState BHView 2}
    (hy : y ∈ OracleComp.support ((((bhOTPChannelSampled F d).machine κ).handle q).run rs.inner >>=
      fun z => pure (g z.1,
        (bhOTPChannelSampled F d).recordSnapshot κ z.2 rs.corrupted rs.trace))) :
    (∃ r, y.1 = g r ∧ match q, r with
      | .inl _, o => bhSanitizeOpt F (d κ) o = o
      | .inr _, nr => SanAdaptiveReply F (d κ) (.net nr)) ∧
    (encBHRouterState y.2).length ≤
      (encBHRouterState rs).length + bhRouterGrowth F.toPrimeOrderGroupFamily (d κ) := by
  obtain ⟨z, hz, hzy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hzy
  obtain ⟨hsan, hrep⟩ := bhProto_step_san q rs.inner hz
  exact ⟨⟨z.1, rfl, by cases q <;> exact hrep⟩, by
    simpa [AdaptiveProtocol.recordSnapshot, bhOTPChannelSampled, hsan] using
      len_routerSnap_le hsan rs rs.corrupted true⟩

private theorem bhRouter_handle_post (mode : CorruptionMode) (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (rs : AdaptiveRouterState BHState BHView 2)
    {y : adaptiveProtocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR BHView q ×
      AdaptiveRouterState BHState BHView 2}
    (hsup : y ∈ OracleComp.support
      (((adaptiveRouter mode (bhOTPChannelSampled F d) κ C).handle q).run rs)) :
    (bhDummyInterface.reply q y.1).length ≤ bhBound F.toPrimeOrderGroupFamily (d κ) ∧
    (encBHRouterState y.2).length ≤
      (encBHRouterState rs).length + bhRouterGrowth F.toPrimeOrderGroupFamily (d κ) := by
  rcases q with (⟨i, x⟩ | ⟨⟩) | (⟨i, x⟩ | i | nq)
  · dsimp only [adaptiveRouter, StateT.run] at hsup
    split_ifs at hsup
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hsup
      refine ⟨?_, Nat.le_add_right _ _⟩
      change (encSilentOption encBits none).length ≤ _
      enc_len [bhBound]
    · obtain ⟨⟨o, ho, hsan⟩, hlen⟩ := bhRouter_snap_post rs (.inl (i, x)) id hsup
      refine ⟨?_, hlen⟩
      have _ := len_opt_of_san hsan
      rw [ho]
      change (encSilentOption encBits o).length ≤ _
      enc_len [bhBound]
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hsup
    refine ⟨?_, Nat.le_add_right _ _⟩
    change (encProd encBool encBool _).length ≤ _
    enc_len [bhBound]
  · dsimp only [adaptiveRouter, StateT.run] at hsup
    split_ifs at hsup
    · obtain ⟨⟨o, ho, hsan⟩, hlen⟩ := bhRouter_snap_post rs (.inl (i, x)) AdaptiveNetR.party hsup
      exact ⟨ho ▸ len_adaptiveReply_of_san (r := .party o) hsan, hlen⟩
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hsup
      exact ⟨len_adaptiveReply_of_san (r := .party none) rfl, Nat.le_add_right _ _⟩
  · simp only [adaptiveRouter, StateT.run, bhOTPChannelSampled,
      AdaptiveProtocol.corruptionReport, reduceCtorEq, ↓reduceIte] at hsup
    have hs0 := bhSanitizeState_idemp F (d κ) rs.inner
    have hsc := bhSan_cor hs0 (insert i rs.inner.corrupted)
    cases mode <;> by_cases hi : i ∈ rs.corrupted <;> simp only [hi, ↓reduceIte] at hsup
    all_goals
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hsup
      first
      | exact ⟨len_adaptiveReply_of_san (r := .corrupt none) trivial, Nat.le_add_right _ _⟩
      | exact ⟨len_adaptiveReply_of_san ⟨rfl, i, _, hs0, rfl⟩, Nat.le_add_right _ _⟩
      | exact ⟨len_adaptiveReply_of_san ⟨rfl, i, _, hsc, by rw [hsc]⟩,
          len_routerSnap_le hsc rs (insert i rs.corrupted) false⟩
  · obtain ⟨⟨r, hr, hsan⟩, hlen⟩ := bhRouter_snap_post rs (.inr nq) AdaptiveNetR.net hsup
    exact ⟨hr ▸ len_adaptiveReply_of_san hsan, hlen⟩

/-- Global reply-length bound for `adaptiveRouter mode (bhOTPChannelSampled F d)` over
`bhDummyInterface` (in every `CorruptionMode`, since `memory = .erasing` omits `trace`). -/
theorem bhOTPChannelSampled_router_isReplyBounded (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    Machine.IsReplyBounded (fun κ C => adaptiveRouter mode (bhOTPChannelSampled F d) κ C)
      WordInterface.empty bhDummyInterface :=
  ⟨fun p => bhBound F.toPrimeOrderGroupFamily (d p.secParam),
    polyBounded_bound_of_pb F.toPrimeOrderGroupFamily 64 256 hB,
    fun p q rs _ hy => (bhRouter_handle_post mode F d p.secParam p.corrupted q rs
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).1⟩

private theorem ppt_bhRouter_partyRun (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} {i : α → Fin 2} {x : α → SmtInput}
    {rs : α → AdaptiveRouterState BHState BHView 2} {cond : α → Bool}
    (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hx : ComputableInPolyTime x enc smtIn.query)
    (hrs : ComputableInPolyTime rs enc encBHRouterState)
    (hcond : ComputableInPolyTime cond enc encBool) :
    IsPPTOn enc (encProd smtParty.reply encBHRouterState) fun a =>
      if cond a then do
        let s₀ := bhSanitizeState F (d (k a)) (rs a).inner
        let p ← if i a = 0 then bhSenderStepSampled F (k a) (d (k a)) (x a) s₀
          else bhRecvStepSampled F (k a) (d (k a)) s₀
        pure (p.1, (bhOTPChannelSampled F d).recordSnapshot (k a) p.2 (rs a).corrupted (rs a).trace)
      else pure (none, rs a) := by
  have hdesc := hd.comp hk
  let wrap (a : α) (p : Option (List Bool) × BHState) :
      Option (List Bool) × AdaptiveRouterState BHState BHView 2 :=
    (p.1, ⟨p.2, (rs a).corrupted, fun j =>
      (rs a).trace j ++ [bhViewOf j (bhSanitizeState F (d (k a)) p.2)]⟩)
  refine (IsPPTOn.cond hcond
    ((ppt_bhPartyStep F hk hdesc hi hx (cpt_bhSanitizeState F hdesc
      (cpt_bhRouter_inner hrs))).map_with (f := wrap)
      (by realize_ppt : ComputableInPolyTime (fun u : α × Option (List Bool) × BHState =>
        wrap u.1 u.2) (encProd enc (encProd smtParty.reply encBHState))
        (encProd smtParty.reply encBHRouterState)))
    ((ComputableInPolyTime.const (none : Option (List Bool))).prod hrs).isPPTOn).congr fun a => by
    dsimp only [wrap, AdaptiveProtocol.recordSnapshot, bhOTPChannelSampled]
    split_ifs <;> simp [ProbComp.eval_map, ProbComp.eval_pure, bind_pure_comp]

private abbrev BHRouterCall := PPTParam 2 × (bhDummyInterface.Channel × List Bool) × List Bool

private noncomputable abbrev encBHRouterCall :=
  encHandlerCall (encPPTParam 2) (encFinite bhDummyInterface.Channel) encBits

private noncomputable abbrev encBHRouterOut := encProd bhAdaptiveNetPort.reply encBHRouterState

private def bhRouterCorruptStep (mode : CorruptionMode) (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (i : Fin 2) (rs : AdaptiveRouterState BHState BHView 2) :
    AdaptiveNetR (List Bool) BHNetR BHView × AdaptiveRouterState BHState BHView 2 :=
  match mode with
  | .static =>
    if i ∈ rs.corrupted then (.corrupt (some {
      current := bhViewOf i (bhSanitizeState F desc rs.inner), history := none }), rs)
    else (.corrupt none, rs)
  | .adaptive =>
    let rs' := if i ∈ rs.corrupted then rs
      else { inner := { bhSanitizeState F desc rs.inner with
               corrupted := insert i rs.inner.corrupted }
             corrupted := insert i rs.corrupted, trace := rs.trace }
    (.corrupt (some {
      current := bhViewOf i (bhSanitizeState F desc rs'.inner), history := none }), rs')

private theorem isOraclePPTOn_empty_sample_of_eq {n : ℕ} {ι : Type} {E : ι → Type}
    {I : WordInterface E} (M : (κ : ℕ) → Finset (Fin n) → Machine OracleSpec.empty E)
    (codec : ∀ κ C, WordCodec (M κ C).State) (c : I.Channel)
    {f : PPTParam n × (I.Channel × List Bool) × List Bool → ProbComp (List Bool × List Bool)}
    (hf : IsPPTOn (encHandlerCall (encPPTParam n) (encFinite I.Channel) encBits)
      (encProd encBits encBits) f)
    (h : ∀ z : PPTParam n × (I.Channel × List Bool) × List Bool,
        (fun y => (I.reply (I.decodeQuery c z.2.1.2) y.1,
          (codec z.1.secParam z.1.corrupted).enc y.2)) <$>
        ((M z.1.secParam z.1.corrupted).handle (I.decodeQuery c z.2.1.2)).run
          ((codec z.1.secParam z.1.corrupted).decode z.2.2) = ProbOracleComp.sample (f z)) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite I.Channel) encBits)
      (encProd encBits encBits) (fun z => wordHandle M WordInterface.empty I codec z.1
        (c, z.2.1.2) z.2.2) :=
  (WordInterface.empty.isOraclePPTOn_lowerWith_sample (lim := fun _ => 0) hf).congr
    fun z _ _ _ => by
      dsimp only [wordHandle]
      rw [ProbOracleComp.lowerWith_sample, ← ProbOracleComp.lowerWith_map, h z,
        ProbOracleComp.lowerWith_sample]

private theorem cpt_bhRouterCall_sec :
    ComputableInPolyTime (fun z : BHRouterCall => z.1.secParam) encBHRouterCall encUnary := by
  realize_ppt [encBHRouterCall, encHandlerCall]

private theorem cpt_bhRouterCall_state :
    ComputableInPolyTime (fun z : BHRouterCall => bhRouterStateDecoder.decode z.2.2)
      encBHRouterCall encBHRouterState := by
  have _ := bhRouterStateDecoder.computableInPolyTime
  realize_ppt [encBHRouterCall, encHandlerCall]

private noncomputable def bhRouterNetStep (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (rs : AdaptiveRouterState BHState BHView 2) :
    AdaptiveNetQ 2 SmtInput BHNetQ →
      ProbComp (AdaptiveNetR (List Bool) BHNetR BHView × AdaptiveRouterState BHState BHView 2)
  | .party i x =>
    if decide (i ∈ rs.corrupted) then
      let s₀ := bhSanitizeState F (d κ) rs.inner
      (fun p => (.party p.1, (bhOTPChannelSampled F d).recordSnapshot κ p.2 rs.corrupted rs.trace))
        <$> if i = 0 then bhSenderStepSampled F κ (d κ) x s₀ else bhRecvStepSampled F κ (d κ) s₀
    else pure (.party none, rs)
  | .corrupt i => pure (bhRouterCorruptStep mode F (d κ) i rs)
  | .net nq =>
    (fun p => (.net p.1, (bhOTPChannelSampled F d).recordSnapshot κ p.2 rs.corrupted rs.trace)) <$>
      bhNetStepSampled F κ (d κ) nq (bhSanitizeState F (d κ) rs.inner)

private theorem ppt_bhRouter_netBranch (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encBHRouterCall (encProd encBits encBits) fun z =>
      (fun y => (bhAdaptiveNetPort.reply y.1, encBHRouterState y.2)) <$>
        bhRouterNetStep mode F d z.1.secParam (bhRouterStateDecoder.decode z.2.2)
          (bhAdaptiveNetPort.queryDecoder.decode z.2.1.2) := by
  have _ := bhRouterStateDecoder.computableInPolyTime
  have _ := bhAdaptiveNetPort.queryDecoder.computableInPolyTime
  have hk := cpt_bhRouterCall_sec
  have hdesc := hd.comp hk
  have hrs := cpt_bhRouterCall_state
  have hP := (ppt_bhRouter_partyRun F hd (hk.comp (.fst _ _)) (cpt_smtParty_fst (.snd _ _))
    (cpt_smtParty_snd (.snd _ _)) (hrs.comp (.fst _ _))
    (cond := fun u : BHRouterCall × (Fin 2 × SmtInput) =>
      decide (u.2.1 ∈ (bhRouterStateDecoder.decode u.1.2.2).corrupted)) (by realize_ppt)).map
    (by realize_ppt : ComputableInPolyTime (fun p : Option (List Bool) × _ =>
      (AdaptiveNetR.party p.1, p.2)) _ encBHRouterOut)
  let eU := encProd encBHRouterCall (encFinEnum (Fin 2))
  have hC : IsPPTOn eU encBHRouterOut fun u =>
      pure (bhRouterCorruptStep mode F (d u.1.1.secParam) u.2
        (bhRouterStateDecoder.decode u.1.2.2)) := by
    have hi' := cpt_fin2_of_enum (ComputableInPolyTime.snd encBHRouterCall (encFinEnum (Fin 2)))
    have hdesc' := hdesc.comp (ComputableInPolyTime.fst encBHRouterCall (encFinEnum (Fin 2)))
    have hrs' := hrs.comp (ComputableInPolyTime.fst encBHRouterCall (encFinEnum (Fin 2)))
    cases mode <;> dsimp only [bhRouterCorruptStep]
    · exact (by realize_ppt : ComputableInPolyTime _ _ encBHRouterOut).isPPTOn
    · let rsIns (u : BHRouterCall × Fin 2) : AdaptiveRouterState BHState BHView 2 :=
        let rs := bhRouterStateDecoder.decode u.1.2.2
        { inner := { bhSanitizeState F (d u.1.1.secParam) rs.inner with
            corrupted := insert u.2 rs.inner.corrupted }
          corrupted := insert u.2 rs.corrupted, trace := rs.trace }
      have hstIns : ComputableInPolyTime rsIns eU encBHRouterState :=
        (cpt_bhRouter_mk (by realize_ppt) (by realize_ppt)
          (cpt_bhRouter_trace0 hrs') (cpt_bhRouter_trace1 hrs')).of_enc_eq fun _ => rfl
      have hst' : ComputableInPolyTime (fun u : BHRouterCall × Fin 2 =>
          if u.2 ∈ (bhRouterStateDecoder.decode u.1.2.2).corrupted then
            bhRouterStateDecoder.decode u.1.2.2 else rsIns u) eU encBHRouterState :=
        (ComputableInPolyTime.ite (c := fun u : BHRouterCall × Fin 2 =>
            decide (u.2 ∈ (bhRouterStateDecoder.decode u.1.2.2).corrupted))
          (by realize_ppt) hrs' hstIns).of_enc_eq fun u => by
            simp only [decide_eq_true_eq, Function.comp_apply]
      exact ((cpt_bhAdaptiveNetReply_corrupt (cpt_bhViewOf hi'
        (cpt_bhSanitizeState F hdesc' (cpt_bhRouter_inner hst')))).prod hst').isPPTOn
  let wrapN (u : BHRouterCall × BHNetQ) (p : BHNetR × BHState) :
      AdaptiveNetR (List Bool) BHNetR BHView × AdaptiveRouterState BHState BHView 2 :=
    (AdaptiveNetR.net p.1, ⟨p.2, (bhRouterStateDecoder.decode u.1.2.2).corrupted, fun j =>
      (bhRouterStateDecoder.decode u.1.2.2).trace j ++
        [bhViewOf j (bhSanitizeState F (d u.1.1.secParam) p.2)]⟩)
  have hN := (ppt_bhNetStepSampled F (hk.comp (.fst _ _)) (hdesc.comp (.fst _ _)) (.snd _ _)
    (cpt_bhSanitizeState F (hdesc.comp (.fst _ _))
      (cpt_bhRouter_inner (hrs.comp (.fst _ _))))).map_with (f := wrapN) (by realize_ppt)
  have hq : ComputableInPolyTime (fun z : BHRouterCall =>
      bhAdaptiveNetPort.queryDecoder.decode z.2.1.2) encBHRouterCall bhAdaptiveNetPort.query := by
    realize_ppt [encBHRouterCall, encHandlerCall]
  refine (isPPTOn_encode_pair (eβ := bhAdaptiveNetPort.reply) (eγ := encBHRouterState)
    ((IsPPTOn.sumElimSnd hP (IsPPTOn.sumElimSnd hC hN)).preprocess
      (ComputableInPolyTime.id'.prod (cpt_bhAdaptiveNetQToSum hq)))).congr fun z => by
    cases bhAdaptiveNetPort.queryDecoder.decode z.2.1.2 <;>
      simp only [bhRouterNetStep, bhAdaptiveNetQToSum, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, AdaptiveProtocol.recordSnapshot, bhOTPChannelSampled, wrapN,
        bind_pure_comp, Functor.map_map]
    split_ifs <;> simp [Functor.map_map]

private theorem isOraclePPTOn_router_branch (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (c : bhDummyInterface.Channel)
    {f : BHRouterCall → ProbComp (List Bool × List Bool)}
    (hf : IsPPTOn encBHRouterCall (encProd encBits encBits) f)
    (h : ∀ z : BHRouterCall,
        (fun y => (bhDummyInterface.reply (bhDummyInterface.decodeQuery c z.2.1.2) y.1,
          encBHRouterState y.2)) <$>
        ((adaptiveRouter mode (bhOTPChannelSampled F d) z.1.secParam z.1.corrupted).handle
          (bhDummyInterface.decodeQuery c z.2.1.2)).run (bhRouterStateDecoder.decode z.2.2) =
        ProbOracleComp.sample (f z)) :
    IsOraclePPTOn encBHRouterCall (encProd encBits encBits)
      fun z => wordHandle (fun κ C => adaptiveRouter mode (bhOTPChannelSampled F d) κ C)
        WordInterface.empty bhDummyInterface (fun _ _ => WordCodec.ofDecoder bhRouterStateDecoder)
        z.1 (c, z.2.1.2) z.2.2 :=
  isOraclePPTOn_empty_sample_of_eq _ _ c hf h

/-- Uniform strict-PPT certificate for `adaptiveRouter mode (bhOTPChannelSampled F d)` over
`bhDummyInterface` (combining `bhAdaptivePartyInterface` and `bhAdaptiveNetPort`), in every
`CorruptionMode`. -/
theorem bhOTPChannelSampled_router_isPPT (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Machine.IsPPTFamily (fun κ C => adaptiveRouter mode (bhOTPChannelSampled F d) κ C)
      WordInterface.empty bhDummyInterface := by
  have _ := smtParty.queryDecoder.computableInPolyTime
  have _ := cpt_bhRouterCall_state
  refine ⟨⟨fun _ _ => .ofDecoder bhRouterStateDecoder, ?_, isOraclePPTOn_wordHandle_cases _ _ ?_,
    WordCodec.computable_normalize_ofDecoder bhRouterStateDecoder,
    fun p _ => bhRouterGrowth _ (d p.secParam),
    (polyBounded_bound_of_pb _ 256 1024 (polynomiallyBounded_elemLenBound _ hd)).comp
      (g := Prod.fst) (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length, ?_⟩⟩
  · refine (cpt_bhRouter_mk (inn := fun p : PPTParam 2 => ({ corrupted := p.corrupted } : BHState))
      (cor := fun p : PPTParam 2 => p.corrupted) (by realize_ppt) (by realize_ppt)
      (.const [bhViewOf 0 {}]) (.const [bhViewOf 1 {}])).encoding_comp.isPPTOn.congr fun p => by
      change (pure _ : ProbComp _).eval =
        (encBHRouterState <$> ((pure {} : ProbComp BHState) >>= fun _ => pure _)).eval
      simp only [pure_bind, applyInitialCorruptions_bhOTPChannelSampled, ProbComp.eval_pure]
      rfl
  · rintro ((⟨⟩ | ⟨⟩) | ⟨⟩)
    · have hpq : ComputableInPolyTime (fun z : BHRouterCall => smtParty.queryDecoder.decode z.2.1.2)
          encBHRouterCall smtParty.query := by realize_ppt [encBHRouterCall, encHandlerCall]
      refine isOraclePPTOn_router_branch mode F d (.inl (.inl ())) (isPPTOn_encode_pair
        (ppt_bhRouter_partyRun F hd cpt_bhRouterCall_sec (cpt_smtParty_fst hpq)
          (cpt_smtParty_snd hpq) cpt_bhRouterCall_state
          (cond := fun z : BHRouterCall => decide ((smtParty.queryDecoder.decode z.2.1.2).1 ∉
            (bhRouterStateDecoder.decode z.2.2).corrupted)) (by realize_ppt))) fun z => by
        dsimp only [bhDummyInterface, WordInterface.sum, bhAdaptivePartyInterface, adaptiveRouter,
          StateT.run]
        by_cases h : (smtParty.queryDecoder.decode z.2.1.2).1 ∈
            (bhRouterStateDecoder.decode z.2.2).corrupted
        · simp only [h, ↓reduceIte, map_pure]
          rfl
        · simp only [h, not_false_eq_true, decide_true, ↓reduceIte,
            AdaptiveProtocol.recordSnapshot, bhOTPChannelSampled, StateT.mk, bind_pure_comp,
            Functor.map_map, ← ProbOracleComp.sample_map]
          split_ifs <;> simp only [Functor.map_map] <;> rfl
    · exact isOraclePPTOn_router_branch mode F d (.inl (.inr ()))
        (((ComputableInPolyTime.of_finite fun C : Finset (Fin 2) =>
          bhAdaptivePartyInterface.reply .status C).comp (cpt_bhRouter_corrupted
            cpt_bhRouterCall_state)).prod cpt_bhRouterCall_state.encoding_comp).isPPTOn fun _ => by
        simp only [bhDummyInterface, WordInterface.sum, bhAdaptivePartyInterface, adaptiveRouter,
          StateT.run, ProbOracleComp.sample_pure, map_pure]
        rfl
    · exact isOraclePPTOn_router_branch mode F d (.inr ()) (ppt_bhRouter_netBranch mode F hd)
        fun z => by
          dsimp only [bhDummyInterface, WordInterface.sum, WordInterface.net, adaptiveRouter,
            StateT.run, bhRouterNetStep, bhRouterCorruptStep, AdaptiveProtocol.recordSnapshot]
          rcases bhAdaptiveNetPort.queryDecoder.decode z.2.1.2 with ⟨i, x⟩ | i | nq
          · by_cases h : i ∈ (bhRouterStateDecoder.decode z.2.2).corrupted <;>
              simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                bhOTPChannelSampled, StateT.mk, bind_pure_comp, Functor.map_map,
                ← ProbOracleComp.sample_map, ProbOracleComp.sample_pure, map_pure] <;> rfl
          · cases mode <;> simp only [bhOTPChannelSampled, AdaptiveProtocol.corruptionReport,
              reduceCtorEq, ↓reduceIte, ProbOracleComp.sample_pure, map_pure] <;> split_ifs <;> rfl
          · simp only [bhOTPChannelSampled, StateT.mk, bind_pure_comp, Functor.map_map,
              ← ProbOracleComp.sample_map]
            rfl
  · intro p ⟨c, w⟩ (rs : AdaptiveRouterState BHState BHView 2) _ hres
    dsimp only [wordHandle, WordCodec.ofDecoder] at hres ⊢
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have h := (bhRouter_handle_post mode F d p.secParam p.corrupted
      (bhDummyInterface.decodeQuery c w) (bhRouterStateDecoder.decode (encBHRouterState rs))
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2
    rwa [bhRouterStateDecoder.decode_enc] at h

/-! ### Simulator postconditions, reply bounds, and strict-PPT certificates -/

private theorem allOut_bind_of {α β : Type} {P : α → Prop} {Q : β → Prop}
    {x : ProbOracleComp FsmtNetSpec α} {f : α → ProbOracleComp FsmtNetSpec β}
    (hx : AllOut P x) (hf : ∀ a, P a → AllOut Q (f a)) : AllOut Q (x >>= f) := fun _ hy =>
  let ⟨a, ha, hya⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  hf a (hx a ha) _ hya

private theorem allOut_sample_pure {α β : Type} {P : β → Prop} {p : ProbComp α} {f : α → β}
    (h : ∀ x ∈ p.eval.support, P (f x)) :
    AllOut P (ProbOracleComp.sample (spec := FsmtNetSpec) p >>= fun x => pure (f x)) := fun _ hy =>
  let ⟨x, hx, hxy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  OracleComp.eq_of_mem_supportWith_pure hxy ▸ h x (ProbOracleComp.support_sample p ▸ hx)

private theorem bhSimSyncSampled_allOut (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) {st : BHSimState} (hs : bhSanitizeState F desc st.bh = st.bh) :
    AllOut (fun st' => bhSanitizeState F desc st'.bh = st'.bh)
      (bhSimSyncSampled F κ desc st) := by
  refine allOut_bind fun _ =>
    allOut_bind_of (P := fun bh => bhSanitizeState F desc bh = bh) ?_ fun bh₁ hbh₁ => ?_
  · dsimp only [bhSimSyncSenderSampled]
    exact allOut_ite (allOut_sample_pure fun a ha => bhSanitizeState_senderInit hs
      (F.lt_order_of_mem_support_sampleExp ha) (congrArg BHState.pendingMsg hs)) (allOut_pure hs)
  · refine allOut_bind_of (P := fun bh => bhSanitizeState F desc bh = bh) (fun _ h2 => ?_)
      fun bh₂ hbh₂ => ?_
    · dsimp only [bhSimSyncRecvSampled] at h2
      split_ifs at h2
      · rw [ProbOracleComp.support_sample, ProbComp.eval_map, PMF.mem_support_map_iff] at h2
        obtain ⟨p, hp, rfl⟩ := h2
        exact bhSanitizeState_bhRecvStepSampled hbh₁ hp
      · exact OracleComp.eq_of_mem_supportWith_pure h2 ▸ hbh₁
    · dsimp only [bhSimSyncDeliverSampled]
      refine allOut_ite (allOut_ite ?_ ?_) (allOut_pure hbh₂)
      · exact allOut_sample_pure fun z _ => bhSanitizeState_setLazyPubC hbh₂
          (bhSanitizeOpt_some_of_isElem (F.isElem_smul_of_isElem z (F.isElem_encode desc _)))
      · exact allOut_bind fun _ => allOut_bind fun _ => allOut_pure
          (bhSanitizeState_bhFinishSenderWord
            (bhSanitizeState_setPendingMsg hbh₂ (bhSanitizeOpt_idemp F desc _)))

private theorem bhSimBodySampled_allOut (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (q : AdaptiveNetQ 2 SmtInput BHNetQ) {st : BHSimState}
    (hs : bhSanitizeState F desc st.bh = st.bh) :
    AllOut (fun y => SanAdaptiveReply F desc y.1 ∧ bhSanitizeState F desc y.2.bh = y.2.bh)
      (bhSimBodySampled F κ desc q st) := by
  have mkCor (i : Fin 2) {b : BHState} (hb : bhSanitizeState F desc b = b) {lz sd : Bool} :
      AllOut (fun y : AdaptiveNetR (List Bool) BHNetR BHView × BHSimState =>
          SanAdaptiveReply F desc y.1 ∧ bhSanitizeState F desc y.2.bh = y.2.bh)
        (pure (.corrupt (some { current := bhViewOf i b, history := none }),
          { bh := b, lazyRecvKey := lz, simDelivered := sd }) :
          ProbOracleComp FsmtNetSpec (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState)) :=
    allOut_pure ⟨⟨rfl, i, b, hb, rfl⟩, hb⟩
  rcases q with ⟨i, x⟩ | i | nq <;> dsimp only [bhSimBodySampled]
  · refine allOut_ite (allOut_sample_pure fun p hp => ?_) (allOut_pure ⟨rfl, hs⟩)
    split_ifs at hp
    · exact ⟨bhSenderStepSampled_out hp ▸ rfl, bhSanitizeState_bhSenderStepSampled hs hp⟩
    · exact ⟨bhRecvStepSampled_out hp ▸ congrArg BHState.delivered hs,
        bhSanitizeState_bhRecvStepSampled hs hp⟩
  · refine allOut_ite (mkCor i hs) (allOut_bind fun rC => ?_)
    have h1 := bhSan_cor hs (insert i st.bh.corrupted)
    refine allOut_ite ?_ (allOut_ite (allOut_bind fun _ => allOut_bind fun rM => ?_)
      (allOut_ite ?_ (mkCor 1 h1)))
    · split_ifs
      · exact mkCor 0 (bhSanitizeState_setPendingMsg h1 (bhSanitizeOpt_idemp F desc _))
      · exact mkCor 0 h1
    · exact mkCor 1 (bhSan_rk h1 (bhWordSubOpt_san F desc st.bh.pubC (fsmtPartyOutOf rM)))
    · exact mkCor 1 (bhSan_del h1 (bhSanitizeOpt_idemp F desc _))
  · cases nq with
    | leakA => exact allOut_pure ⟨congrArg BHState.pubA hs, hs⟩
    | leakB => exact allOut_pure ⟨congrArg BHState.pubB hs, hs⟩
    | leakC => exact allOut_pure ⟨congrArg BHState.pubC hs, hs⟩
    | deliverA w => exact allOut_sample_pure fun p hp =>
        ⟨bhDeliverASampled_out hp ▸ trivial, bhSanitizeState_bhDeliverASampled hs hp⟩
    | deliverB w =>
      have hb := bhSanitizeState_bhDeliverB w hs
      exact allOut_ite (allOut_bind fun _ => allOut_pure ⟨trivial, hb⟩) (allOut_pure ⟨trivial, hb⟩)
    | deliverC w =>
      have hc := bhSanitizeState_bhDeliverCWord w hs
      refine allOut_ite (allOut_pure ⟨trivial, hs⟩)
        (allOut_ite (allOut_ite (allOut_bind fun _ => allOut_pure ⟨trivial, hs⟩)
            (allOut_pure ⟨trivial, hs⟩))
          (allOut_ite ?_ (allOut_pure ⟨trivial, hc⟩)))
      cases (bhDeliverCWord F desc w st.bh).delivered
      · exact allOut_pure ⟨trivial, hc⟩
      · exact allOut_ite (allOut_bind fun _ => allOut_bind fun _ => allOut_bind fun _ =>
            allOut_bind fun _ => allOut_pure ⟨trivial, hc⟩)
          (allOut_bind fun _ => allOut_pure ⟨trivial, hc⟩)

private theorem bhOTPSimSampled_handle_post (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ b : ℕ) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState)
    {y : AdaptiveNetR (List Bool) BHNetR BHView × BHSimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort)
      b (((bhOTPSimSampled F d C₀).machine κ).handle q |>.run st))) :
    SanAdaptiveReply F (d κ) y.1 ∧ bhSanitizeState F (d κ) y.2.bh = y.2.bh := by
  have hsup := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  obtain ⟨st₁, h1, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp hsup
  exact bhSimBodySampled_allOut F κ (d κ) q
    (bhSimSyncSampled_allOut F κ (d κ) (bhSanitizeState_idemp F (d κ) st.bh) st₁ h1) y h2

/-- Global reply-length bound for `bhOTPSimSampled F d C₀` over `fsmtAdaptiveNetPort` and
`bhAdaptiveNetPort`, assuming only `PolynomiallyBounded fun κ => F.elemLenBound (d κ)`. -/
theorem bhOTPSimSampled_isReplyBounded (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (C₀ : ℕ → Finset (Fin 2)) (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => (bhOTPSimSampled F d C₀).machine κ)
      (WordInterface.net fsmtAdaptiveNetPort) (WordInterface.net bhAdaptiveNetPort) :=
  ⟨fun p => bhBound F.toPrimeOrderGroupFamily (d p.secParam),
    polyBounded_bound_of_pb F.toPrimeOrderGroupFamily 64 256 hB,
    fun p q st _ hy => len_adaptiveReply_of_san
      (bhOTPSimSampled_handle_post F d C₀ p.secParam p.replyBound q st hy).1⟩

private def fsmtStatusOf :
    AdaptiveNetR (List Bool) SmtStatus (Option (List Bool)) → SmtStatus
  | .net sm => sm
  | _ => { submitted := false, live := false, receiverActive := false }

private def fsmtNetRToSum :
    AdaptiveNetR (List Bool) SmtStatus (Option (List Bool)) →
      Option (List Bool) ⊕ Option (CorruptionReport (Option (List Bool))) ⊕ SmtStatus
  | .party o => .inl o | .corrupt r => .inr (.inl r) | .net sm => .inr (.inr sm)

private theorem cpt_fsmtNetRToSum {α : Type} {enc : α ↪ List Bool}
    {r : α → AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))}
    (hr : ComputableInPolyTime r enc fsmtAdaptiveNetPort.reply) :
    ComputableInPolyTime (fun a => fsmtNetRToSum (r a)) enc
      (encSum smtParty.reply
        (encSum (encSilentOption (encCorruptionReport (Option (List Bool))
          (encSilentOption encBits))) smtBack.reply)) :=
  hr.of_enc_eq fun a => by cases r a <;> rfl

@[local fun_prop] private theorem cpt_fsmtStatusOf {α : Type} {enc : α ↪ List Bool}
    {r : α → AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))}
    (hr : ComputableInPolyTime r enc fsmtAdaptiveNetPort.reply) :
    ComputableInPolyTime (fun a => fsmtStatusOf (r a)) enc smtBack.reply :=
  ((ComputableInPolyTime.sumElim
      (.const ({ submitted := false, live := false, receiverActive := false } : SmtStatus))
      (ComputableInPolyTime.sumElim
        (.const ({ submitted := false, live := false, receiverActive := false } : SmtStatus))
        .id')).comp (cpt_fsmtNetRToSum hr)).of_enc_eq fun a => by
    cases h : r a <;> simp [h, fsmtStatusOf, fsmtNetRToSum]

private theorem cpt_smtStatus_prod {α : Type} {enc : α ↪ List Bool} {s : α → SmtStatus}
    (hs : ComputableInPolyTime s enc smtBack.reply) :
    ComputableInPolyTime (fun a => SmtStatus.equivProd (s a)) enc
      (encProd encBool (encProd encBool encBool)) :=
  hs.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_smtStatus_submitted {α : Type} {enc : α ↪ List Bool}
    {s : α → SmtStatus} (hs : ComputableInPolyTime s enc smtBack.reply) :
    ComputableInPolyTime (fun a => (s a).submitted) enc encBool :=
  (cpt_smtStatus_prod hs).fst'

@[local fun_prop] private theorem cpt_smtStatus_live {α : Type} {enc : α ↪ List Bool}
    {s : α → SmtStatus} (hs : ComputableInPolyTime s enc smtBack.reply) :
    ComputableInPolyTime (fun a => (s a).live) enc encBool :=
  (cpt_smtStatus_prod hs).snd'.fst'

@[local fun_prop] private theorem cpt_smtStatus_recvActive {α : Type} {enc : α ↪ List Bool}
    {s : α → SmtStatus} (hs : ComputableInPolyTime s enc smtBack.reply) :
    ComputableInPolyTime (fun a => (s a).receiverActive) enc encBool :=
  (cpt_smtStatus_prod hs).snd'.snd'

@[local fun_prop] private theorem cpt_fsmtPartyOutOf {α : Type} {enc : α ↪ List Bool}
    {r : α → AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))}
    (hr : ComputableInPolyTime r enc fsmtAdaptiveNetPort.reply) :
    ComputableInPolyTime (fun a => fsmtPartyOutOf (r a)) enc (encSilentOption encBits) :=
  ((ComputableInPolyTime.sumElim .id' (.const (none : Option (List Bool)))).comp
    (cpt_fsmtNetRToSum hr)).of_enc_eq fun a => by
    simp only [Function.comp_apply]
    cases r a <;> rfl

@[local fun_prop] private theorem cpt_fsmtCorruptMsgOf {α : Type} {enc : α ↪ List Bool}
    {r : α → AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))}
    (hr : ComputableInPolyTime r enc fsmtAdaptiveNetPort.reply) :
    ComputableInPolyTime (fun a => fsmtCorruptMsgOf (r a)) enc (encSilentOption encBits) := by
  have hrep : ComputableInPolyTime
      (fun o : Option (CorruptionReport (Option (List Bool))) =>
        Option.elim o (none : Option (List Bool)) CorruptionReport.current)
      (encSilentOption (encCorruptionReport (Option (List Bool)) (encSilentOption encBits)))
      (encSilentOption encBits) :=
    ComputableInPolyTime.optionElimWithInput .id' (.const (none : Option (List Bool)))
      (by realize_ppt : ComputableInPolyTime
        (fun p : Option (CorruptionReport (Option (List Bool))) ×
            CorruptionReport (Option (List Bool)) => p.2.current)
        _ (encSilentOption encBits))
  exact ((ComputableInPolyTime.sumElim (.const (none : Option (List Bool)))
    (ComputableInPolyTime.sumElim hrep (.const (none : Option (List Bool))))).comp
    (cpt_fsmtNetRToSum hr)).of_enc_eq fun a => by
    simp only [Function.comp_apply]
    rcases r a with _ | (_ | _) | _ <;> rfl

private theorem cpt_fsmtNetQ_send0 {α : Type} {enc : α ↪ List Bool} {w : α → List Bool}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => (AdaptiveNetQ.party 0 (.send (w a)) :
      AdaptiveNetQ 2 SmtInput SmtBackdoor)) enc fsmtAdaptiveNetPort.query :=
  ((ComputableInPolyTime.sumInl smtParty.query
      (encSum (encFinite (Fin 2)) smtBack.query)).comp
    (((ComputableInPolyTime.const (0 : Fin 2) :
        ComputableInPolyTime _ enc (encFinEnum (Fin 2))).prod
      ((ComputableInPolyTime.optionSome encBits).comp hw)).of_enc_eq
      (g := fun a => ((0 : Fin 2), SmtInput.send (w a))) fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem cpt_fsmtNetQ_corrupt {α : Type} {enc : α ↪ List Bool} {i : α → Fin 2}
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2))) :
    ComputableInPolyTime (fun a => (AdaptiveNetQ.corrupt (i a) :
      AdaptiveNetQ 2 SmtInput SmtBackdoor)) enc fsmtAdaptiveNetPort.query :=
  ((ComputableInPolyTime.sumInr smtParty.query _).comp
    ((ComputableInPolyTime.sumInl (encFinite (Fin 2)) smtBack.query).comp hi)).of_enc_eq
    fun _ => rfl

private theorem oppt_fsmtNetCall {α : Type} {enc : α ↪ List Bool} {lim : α → ℕ}
    (q : AdaptiveNetQ 2 SmtInput SmtBackdoor) (hlim : ComputableInPolyTime lim enc encUnary) :
    IsOraclePPTOn (Operation := Unit) enc fsmtAdaptiveNetPort.reply fun a =>
      ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort) (lim a) (queryNet q) :=
  fsmtAdaptiveNetPort.isOraclePPTOn_netCall (.const q) hlim

private theorem oppt_fsmtQueryPure {α β : Type} {enc : α ↪ List Bool} {eβ : β ↪ List Bool}
    {lim : α → ℕ} {f : α → β}
    (q : AdaptiveNetQ 2 SmtInput SmtBackdoor) (hlim : ComputableInPolyTime lim enc encUnary)
    (hf : ComputableInPolyTime f enc eβ) :
    IsOraclePPTOn (Operation := Unit) enc eβ fun a =>
      ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort) (lim a)
        (queryNet q >>= fun _ => pure (f a)) :=
  fsmtAdaptiveNetPort.lowerWith_queryPure hlim (.const q) hf

private theorem oppt_bhSimSyncSampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k lim : α → ℕ} {desc : α → F.Desc} {st : α → BHSimState}
    (hk : ComputableInPolyTime k enc encUnary) (hlim : ComputableInPolyTime lim enc encUnary)
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (hst : ComputableInPolyTime st enc encBHSimState) :
    IsOraclePPTOn (Operation := Unit) enc encBHSimState fun a =>
      ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort) (lim a)
        (bhSimSyncSampled F (k a) (desc a) (st a)) := by
  let P := fsmtAdaptiveNetPort
  let R := AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))
  refine P.lowerWith_bind (oppt_fsmtNetCall (.net .status) hlim) ?_
  have hS : IsOraclePPTOn (Operation := Unit) (encProd enc P.reply) encBHState fun p =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim p.1)
        (bhSimSyncSenderSampled F (k p.1) (desc p.1) (fsmtStatusOf p.2) (st p.1).bh) :=
    P.lowerWith_cond (by realize_ppt)
      (P.lowerWith_sampleBind (F.toPrimeOrderGroupFamily.isPPTOn_sampleExp (by realize_ppt)
        (by realize_ppt)) (P.lowerWith_pure (by realize_ppt)))
      (P.lowerWith_pure (by realize_ppt))
  refine P.lowerWith_bind hS ?_
  let eR := encProd (encProd enc P.reply) encBHState
  let pR := (ComputableInPolyTime.fst enc P.reply).comp (ComputableInPolyTime.fst _ encBHState)
  have hR : IsOraclePPTOn (Operation := Unit) eR encBHState fun p =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim p.1.1)
        (bhSimSyncRecvSampled F (k p.1.1) (desc p.1.1) (fsmtStatusOf p.1.2) p.2) :=
    P.lowerWith_cond (by realize_ppt)
      (P.lowerWith_sample ((ppt_bhRecvStepSampled F (hk.comp pR) (hd.comp pR)
        (.snd _ _)).map (.snd _ _)))
      (P.lowerWith_pure (.snd _ _))
  refine P.lowerWith_bind hR ?_
  let eD := encProd eR encBHState
  let pD := pR.comp (ComputableInPolyTime.fst eR encBHState)
  let limD := fun p : ((α × R) × BHState) × BHState => lim p.1.1.1
  have _ := hk.comp pD
  have _ := hd.comp pD
  have _ := hst.comp pD
  have hlimD := hlim.comp pD
  exact (P.lowerWith_cond (lim := limD)
    (c := fun p => decide ((0 : Fin 2) ∉ p.2.corrupted) && (fsmtStatusOf p.1.1.2).live &&
      !p.2.senderSent) (by realize_ppt)
    (P.lowerWith_ite (lim := limD) (c := fun p => decide ((1 : Fin 2) ∉ p.2.corrupted))
      (by realize_ppt)
      (P.lowerWith_sampleBind (lim := limD)
        (F.toPrimeOrderGroupFamily.isPPTOn_sampleExp (hk.comp pD) (hd.comp pD))
        (P.lowerWith_pure (lim := fun q : (((α × R) × BHState) × BHState) × ℕ => limD q.1)
          (by realize_ppt : ComputableInPolyTime
            (fun q : (((α × R) × BHState) × BHState) × ℕ =>
              let ds := desc q.1.1.1.1
              { bh := { q.1.2 with
                  senderExp := none, pendingMsg := none, senderSent := true
                  pubC := some (F.smul (ds, q.2, F.encode ds (F.generator ds))), recvKey := none }
                lazyRecvKey := true, simDelivered := (st q.1.1.1.1).simDelivered })
            (encProd eD encNat) encBHSimState)))
      (P.lowerWith_bind (lim := limD) (oppt_fsmtNetCall (.net .deliver) hlimD)
        (P.lowerWith_bind (lim := fun q : (((α × R) × BHState) × BHState) × R => limD q.1)
          (oppt_fsmtNetCall (.party 1 .recv) (hlimD.comp (.fst eD P.reply)))
          (P.lowerWith_pure (lim := fun q : ((((α × R) × BHState) × BHState) × R) × R => limD q.1.1)
            (by realize_ppt : ComputableInPolyTime
              (fun q : ((((α × R) × BHState) × BHState) × R) × R =>
                { bh := bhFinishSenderWord F (desc q.1.1.1.1.1) { q.1.1.2 with
                    pendingMsg := bhSanitizeOpt F (desc q.1.1.1.1.1) (fsmtPartyOutOf q.2) }
                  lazyRecvKey := (st q.1.1.1.1.1).lazyRecvKey
                  simDelivered := (st q.1.1.1.1.1).simDelivered })
              (encProd (encProd eD P.reply) P.reply) encBHSimState)))))
    (P.lowerWith_pure (lim := limD) (by realize_ppt : ComputableInPolyTime
      (fun p : ((α × R) × BHState) × BHState => { st p.1.1.1 with bh := p.2 })
      eD encBHSimState))).congr fun _ _ _ _ => by
    simp only [bhSimSyncDeliverSampled, decide_eq_true_eq]
    rfl

private theorem oppt_bhSimDeliverCSampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {lim : α → ℕ} {desc : α → F.Desc} {w : α → List Bool}
    {st : α → BHSimState}
    (hlim : ComputableInPolyTime lim enc encUnary) (hd : ComputableInPolyTime desc enc F.encDesc)
    (hw : ComputableInPolyTime w enc encBits) (hst : ComputableInPolyTime st enc encBHSimState) :
    IsOraclePPTOn (Operation := Unit) enc (encProd bhAdaptiveNetPort.reply encBHSimState) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort) (lim a)
        (bhSimDeliverCSampled F (desc a) (w a) (st a)) := by
  let P := fsmtAdaptiveNetPort
  let bh' (a : α) := bhDeliverCWord F (desc a) (w a) (st a).bh
  have _ : ComputableInPolyTime bh' enc encBHState := by realize_ppt
  let eOut := encProd bhAdaptiveNetPort.reply encBHSimState
  have h1 : IsOraclePPTOn (Operation := Unit) enc eOut fun a =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim a)
        (if (st a).bh.delivered.isNone && decide ((st a).bh.pubC = some (w a)) then
          queryNet (.net .deliver) >>= fun _ =>
            pure (.net .ack, { st a with lazyRecvKey := false, simDelivered := true })
        else pure (.net .ack, st a)) :=
    P.lowerWith_cond (by realize_ppt)
      (oppt_fsmtQueryPure (.net .deliver) hlim (by realize_ppt))
      (P.lowerWith_pure (by realize_ppt))
  have h2 : IsOraclePPTOn (Operation := Unit) enc eOut fun a =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim a)
        (if (st a).bh.delivered.isNone && decide ((1 : Fin 2) ∉ (st a).bh.corrupted) &&
            (bh' a).delivered.isSome then
          if (0 : Fin 2) ∈ (st a).bh.corrupted then
            queryNet (.party 0 (.send ((bh' a).delivered.getD []))) >>= fun _ =>
              queryNet (.net .arm) >>= fun _ => queryNet (.party 0 .recv) >>= fun _ =>
                queryNet (.net .deliver) >>= fun _ => pure (.net .ack, { st a with bh := bh' a })
          else queryNet (.net .deliver) >>= fun _ => pure (.net .ack, { st a with bh := bh' a })
        else pure (.net .ack, { st a with bh := bh' a })) :=
    P.lowerWith_cond (by realize_ppt)
      (P.lowerWith_ite (by realize_ppt)
        (P.lowerWith_bind (P.isOraclePPTOn_netCall (cpt_fsmtNetQ_send0 (by realize_ppt)) hlim)
          (P.lowerWith_bind (oppt_fsmtNetCall (.net .arm) (by realize_ppt))
            (P.lowerWith_bind (oppt_fsmtNetCall (.party 0 .recv) (by realize_ppt))
              (oppt_fsmtQueryPure (.net .deliver) (by realize_ppt) (by realize_ppt)))))
        (oppt_fsmtQueryPure (.net .deliver) hlim (by realize_ppt)))
      (P.lowerWith_pure (by realize_ppt))
  refine (P.lowerWith_cond (c := fun a => (st a).simDelivered) (by realize_ppt)
    (P.lowerWith_pure (by realize_ppt : ComputableInPolyTime (fun a =>
      (AdaptiveNetR.net .ack, st a)) _ _))
    (P.lowerWith_cond (c := fun a => (st a).lazyRecvKey) (by realize_ppt) h1 h2)).congr
    fun a _ _ _ => by
      dsimp only [bhSimDeliverCSampled, bh']
      cases (bhDeliverCWord F (desc a) (w a) (st a).bh).delivered <;>
        simp only [Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true,
          Option.getD_some, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> rfl

private theorem oppt_bhSimBodySampled (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {k lim : α → ℕ} {desc : α → F.Desc}
    {q : α → AdaptiveNetQ 2 SmtInput BHNetQ} {st : α → BHSimState}
    (hk : ComputableInPolyTime k enc encUnary) (hlim : ComputableInPolyTime lim enc encUnary)
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (hq : ComputableInPolyTime q enc bhAdaptiveNetPort.query)
    (hst : ComputableInPolyTime st enc encBHSimState) :
    IsOraclePPTOn (Operation := Unit) enc (encProd bhAdaptiveNetPort.reply encBHSimState) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort) (lim a)
        (bhSimBodySampled F (k a) (desc a) (q a) (st a)) := by
  let P := fsmtAdaptiveNetPort
  let eOut := encProd bhAdaptiveNetPort.reply encBHSimState
  have hP : IsOraclePPTOn (Operation := Unit) (encProd enc smtParty.query) eOut fun u =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim u.1)
        (bhSimBodySampled F (k u.1) (desc u.1) (.party u.2.1 u.2.2) (st u.1)) :=
    P.lowerWith_ite (by realize_ppt)
      (P.lowerWith_sampleBind (ppt_bhPartyStep F (hk.comp (.fst _ _)) (hd.comp (.fst _ _))
        (cpt_smtParty_fst (.snd _ _)) (cpt_smtParty_snd (.snd _ _)) (by realize_ppt))
        (P.lowerWith_pure (by realize_ppt : ComputableInPolyTime _ _ eOut)))
      (P.lowerWith_pure (by realize_ppt : ComputableInPolyTime _ _ eOut))
  have hC : IsOraclePPTOn (Operation := Unit) (encProd enc (encFinEnum (Fin 2))) eOut fun u =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim u.1)
        (bhSimBodySampled F (k u.1) (desc u.1) (.corrupt u.2) (st u.1)) := by
    have _ := cpt_fin2_of_enum (ComputableInPolyTime.snd enc (encFinEnum (Fin 2)))
    refine P.lowerWith_ite (by realize_ppt) (P.lowerWith_pure (by realize_ppt))
      (P.lowerWith_bind (P.isOraclePPTOn_netCall (cpt_fsmtNetQ_corrupt (by realize_ppt))
          (by realize_ppt))
        (P.lowerWith_ite (by realize_ppt) (P.lowerWith_pure (by realize_ppt))
          (P.lowerWith_cond (by realize_ppt)
            (P.lowerWith_bind (oppt_fsmtNetCall (.net .deliver) (by realize_ppt))
              (P.lowerWith_bind (oppt_fsmtNetCall (.party 1 .recv) (by realize_ppt))
                (P.lowerWith_pure (by realize_ppt))))
            (P.lowerWith_cond (by realize_ppt) (P.lowerWith_pure (by realize_ppt))
              (P.lowerWith_pure (by realize_ppt))))))
  have hDA : IsOraclePPTOn (Operation := Unit) (encProd enc encBits) eOut fun u =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim u.1)
        (bhSimBodySampled F (k u.1) (desc u.1) (.net (.deliverA u.2)) (st u.1)) :=
    P.lowerWith_sampleBind (ppt_bhDeliverASampled F (hk.comp (.fst _ _)) (hd.comp (.fst _ _))
      (.snd _ _) (by realize_ppt)) (P.lowerWith_pure (by realize_ppt))
  have hDB : IsOraclePPTOn (Operation := Unit) (encProd enc encBits) eOut fun u =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim u.1)
        (bhSimBodySampled F (k u.1) (desc u.1) (.net (.deliverB u.2)) (st u.1)) :=
    P.lowerWith_cond (by realize_ppt)
      (oppt_fsmtQueryPure (.net .arm) (by realize_ppt) (by realize_ppt))
      (P.lowerWith_pure (by realize_ppt))
  have leak (f : BHState → Option (List Bool))
      (hf : ComputableInPolyTime (fun u : α × Unit => f (st u.1).bh)
        (encProd enc encUnit) (encSilentOption encBits)) :=
    P.lowerWith_pure (lim := fun u : α × Unit => lim u.1) (by realize_ppt :
      ComputableInPolyTime (fun u : α × Unit => (AdaptiveNetR.net (.leak (f (st u.1).bh)), st u.1))
        (encProd enc encUnit) eOut)
  have hN : IsOraclePPTOn (Operation := Unit) (encProd enc bhNetPort.query) eOut fun u =>
      ProbOracleComp.lowerWith (WordInterface.net P) (lim u.1)
        (bhSimBodySampled F (k u.1) (desc u.1) (.net u.2) (st u.1)) :=
    ((IsOraclePPTOn.sumElimSnd
      (IsOraclePPTOn.sumElimSnd (leak BHState.pubA (by realize_ppt))
        (IsOraclePPTOn.sumElimSnd (leak BHState.pubB (by realize_ppt))
          (leak BHState.pubC (by realize_ppt))))
      (IsOraclePPTOn.sumElimSnd hDA (IsOraclePPTOn.sumElimSnd hDB
        (oppt_bhSimDeliverCSampled F (hlim.comp (.fst _ _)) (hd.comp (.fst _ _)) (.snd _ _)
          (hst.comp (.fst _ _)))))).preprocess
      ((ComputableInPolyTime.fst _ _).prod (cpt_bhNetQToSum (.snd _ _)))).congr fun u _ _ _ => by
        cases u.2 <;> rfl
  exact ((IsOraclePPTOn.sumElimSnd hP (IsOraclePPTOn.sumElimSnd hC hN)).preprocess
    (ComputableInPolyTime.id'.prod (cpt_bhAdaptiveNetQToSum hq))).congr fun a _ _ _ => by
      cases q a <;> rfl

private noncomputable def bhOTPSimSampledCert (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {C₀ : ℕ → Finset (Fin 2)} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    PPTCertificate (n := 0) (fun κ _ => (bhOTPSimSampled F d C₀).machine κ)
      (WordInterface.net fsmtAdaptiveNetPort) (WordInterface.net bhAdaptiveNetPort) where
  codec _ _ := WordCodec.ofDecoder bhSimStateDecoder
  init := (by realize_ppt : ComputableInPolyTime
    (fun p : PPTParam 0 => encBHSimState { bh := { corrupted := C₀ p.secParam } })
    (encPPTParam 0) encBits).isPPTOn.congr fun _ => by
    simp only [bhOTPSimSampled, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl
  handle := by
    let eH := encHandlerCall (encPPTParam 0)
      (encFinite (WordInterface.net bhAdaptiveNetPort).Channel) encBits
    let α := PPTParam 0 × (Unit × List Bool) × List Bool
    have _ := bhSimStateDecoder.computableInPolyTime
    have _ := bhAdaptiveNetPort.queryDecoder.computableInPolyTime
    have hk : ComputableInPolyTime (fun z : α => z.1.secParam) eH encUnary := by
      realize_ppt [eH, encHandlerCall]
    have hlim : ComputableInPolyTime (fun z : α => z.1.replyBound) eH encUnary := by
      realize_ppt [eH, encHandlerCall]
    have hdesc := hd.comp hk
    have hq : ComputableInPolyTime (fun z : α => bhAdaptiveNetPort.queryDecoder.decode z.2.1.2)
        eH bhAdaptiveNetPort.query := by realize_ppt [eH, encHandlerCall]
    have hst : ComputableInPolyTime (fun z : α =>
        let s := bhSimStateDecoder.decode z.2.2
        { s with bh := bhSanitizeState F (d z.1.secParam) s.bh }) eH encBHSimState := by
      realize_ppt [eH, encHandlerCall]
    have hk1 : ComputableInPolyTime (fun z : α × BHSimState => z.1.1.secParam)
        (encProd eH encBHSimState) encUnary := hk.comp (.fst eH encBHSimState)
    have hlim1 : ComputableInPolyTime (fun z : α × BHSimState => z.1.1.replyBound)
        (encProd eH encBHSimState) encUnary := hlim.comp (.fst eH encBHSimState)
    have hd1 : ComputableInPolyTime (fun z : α × BHSimState => d z.1.1.secParam)
        (encProd eH encBHSimState) F.encDesc := hdesc.comp (.fst eH encBHSimState)
    have hq1 : ComputableInPolyTime (fun z : α × BHSimState =>
        bhAdaptiveNetPort.queryDecoder.decode z.1.2.1.2)
        (encProd eH encBHSimState) bhAdaptiveNetPort.query := hq.comp (.fst eH encBHSimState)
    have hpair : ComputableInPolyTime (fun p : AdaptiveNetR (List Bool) BHNetR BHView ×
        BHSimState => (bhAdaptiveNetPort.reply p.1, encBHSimState p.2))
        (encProd bhAdaptiveNetPort.reply encBHSimState) (encProd encBits encBits) := by realize_ppt
    have hsync := oppt_bhSimSyncSampled F hk hlim hdesc hst
    have hbody := oppt_bhSimBodySampled F hk1 hlim1 hd1 hq1 (.snd eH encBHSimState)
    have hbind := fsmtAdaptiveNetPort.lowerWith_bind (eb := encBHSimState)
      (ec := encProd bhAdaptiveNetPort.reply encBHSimState)
      (k := fun z st₁ => bhSimBodySampled F z.1.secParam (d z.1.secParam)
        (bhAdaptiveNetPort.queryDecoder.decode z.2.1.2) st₁) hsync hbody
    exact (hbind.map hpair).congr fun z _ _ _ => by
      dsimp only [wordHandle, WordCodec.ofDecoder, WordInterface.net, bhOTPSimSampled,
        StateT.run, StateT.mk]
      simp only [ProbOracleComp.lowerWith_bind, Function.comp_apply]
  normalize := WordCodec.computable_normalize_ofDecoder bhSimStateDecoder
  growth p _ := bhRouterGrowth F.toPrimeOrderGroupFamily (d p.secParam)
  growth_poly := (polyBounded_bound_of_pb F.toPrimeOrderGroupFamily 256 1024
    (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)).comp (g := Prod.fst)
    (ComputableInPolyTime.fst (encPPTParam 0) encBits).polyBounded_length
  preserve p req s res hres := by
    have hmap : res ∈ OracleComp.support ((fun y => (bhAdaptiveNetPort.reply y.1,
        encBHSimState y.2)) <$> ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort)
        p.replyBound (((bhOTPSimSampled F d C₀).machine p.secParam).handle
          (bhAdaptiveNetPort.queryDecoder.decode req.2) |>.run
          (bhSimStateDecoder.decode (encBHSimState s)))) := hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmap
    have hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net fsmtAdaptiveNetPort) p.replyBound
        (((bhOTPSimSampled F d C₀).machine p.secParam).handle
          (bhAdaptiveNetPort.queryDecoder.decode req.2) |>.run s)) := by
      have hdec : bhSimStateDecoder.decode (encBHSimState s) = s := bhSimStateDecoder.decode_enc s
      exact hdec ▸ hy
    exact (len_encBHSimState_of_san
      (bhOTPSimSampled_handle_post F d C₀ p.secParam p.replyBound _ s hy').2).trans
      (Nat.le_add_left _ _)

/-- Uniform strict-PPT certificate for `bhOTPSimSampled F d C₀` over `fsmtAdaptiveNetPort` and
`bhAdaptiveNetPort`. -/
theorem bhOTPSimSampled_isPPT (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {C₀ : ℕ → Finset (Fin 2)} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    (bhOTPSimSampled F d C₀).IsPPT fsmtAdaptiveNetPort bhAdaptiveNetPort :=
  ⟨bhOTPSimSampledCert F hd hC₀⟩

/-- Uniform strict-PPT certificate for `bhOTPSimSampled F d C₀` together with a polynomially
bounded state-size capacity preserved across every lowered activation. -/
theorem exists_bhOTPSimSampled_cert_boundedState (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    ∃ (cert : PPTCertificate (n := 0) (fun κ _ => (bhOTPSimSampled F d C₀).machine κ)
        (WordInterface.net fsmtAdaptiveNetPort) (WordInterface.net bhAdaptiveNetPort))
      (B : PPTParam 0 → ℕ),
      PolyBounded (fun p => (encPPTParam 0 p).length) B ∧
      ∀ (p : PPTParam 0) q s
        (y : AdaptiveNetR (List Bool) BHNetR BHView ×
          ((bhOTPSimSampled F d C₀).machine p.secParam).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort)
          p.replyBound (((bhOTPSimSampled F d C₀).machine p.secParam).handle q |>.run s)) →
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          max (B p) ((cert.codec p.secParam p.corrupted).enc s).length :=
  ⟨bhOTPSimSampledCert F hd hC₀,
    fun p => bhRouterGrowth F.toPrimeOrderGroupFamily (d p.secParam),
    polyBounded_bound_of_pb F.toPrimeOrderGroupFamily 256 1024
      (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd),
    fun p q s _ hy => (len_encBHSimState_of_san
      (bhOTPSimSampled_handle_post F d C₀ p.secParam p.replyBound q s hy).2).trans
      (le_max_left _ _)⟩

/-- Composing `bhOTPSimSampled F d C₀` with *any* uniform strict-PPT adaptive adversary `A` yields
a uniform strict-PPT ideal adaptive adversary `compAdaptiveSim (bhOTPSimSampled F d C₀) A` over
`fsmtAdaptiveNetPort` and `control`, with no admissibility condition on `A`. -/
theorem isPPT_compAdaptiveSim_bhOTPSimSampled (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : A.IsPPT bhAdaptiveNetPort control) :
    (compAdaptiveSim (bhOTPSimSampled F d C₀) A).IsPPT fsmtAdaptiveNetPort control :=
  hA.elim fun certA => certA.isPPT_comp_of_replyBounded_boundedState
    (bhOTPSimSampledCert F hd hC₀)
    (bhOTPSimSampled_isReplyBounded F C₀
      (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd))
    (fun p => bhRouterGrowth F.toPrimeOrderGroupFamily (d p.secParam))
    (polyBounded_bound_of_pb F.toPrimeOrderGroupFamily 256 1024
      (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd))
    fun p q s _ hy => (len_encBHSimState_of_san
      (bhOTPSimSampled_handle_post F d C₀ p.secParam p.replyBound q s hy).2).trans
      (le_max_left _ _)

/-! ### Canonical `WordPort.adaptiveNet` presentation of the real network port -/

/-- Canonical routed adaptive network `WordPort` for `bhOTPChannelSampled`. It has the same reply
words as `bhAdaptiveNetPort` but encodes the party index of a `.corrupt` request with
`encFinite (Fin 2)` rather than `encFinEnum (Fin 2)`. -/
abbrev bhCanonNetPort :
    WordPort (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder

/-- Re-encode the party index of a `.corrupt` request word (prefix `true :: false`) from the
encoding decoded by `d₁` to `e₂`, leaving every other request word unchanged. -/
@[expose] def bhReqConvert {e₁ : Fin 2 ↪ List Bool} (d₁ : Decoder e₁) (e₂ : Fin 2 ↪ List Bool)
    (w : List Bool) : List Bool :=
  if w.headD false && !w.tail.headD false then
    true :: false :: e₂ (d₁.decode w.tail.tail)
  else w

/-- `bhReqConvert d₁ e₂` is computable in polynomial time. -/
theorem computable_bhReqConvert {e₁ : Fin 2 ↪ List Bool} (d₁ : Decoder e₁)
    (e₂ : Fin 2 ↪ List Bool) :
    ComputableInPolyTime (bhReqConvert d₁ e₂) encBits encBits := by
  have _ : ComputableInPolyTime e₂ e₁ encBits := .of_finite e₂
  have _ := d₁.computableInPolyTime
  realize_ppt [bhReqConvert]

private theorem bhCanonNetPort_reply_eq (r : AdaptiveNetR (List Bool) BHNetR BHView) :
    bhCanonNetPort.reply r = bhAdaptiveNetPort.reply r := by
  rcases r with _ | (_ | _) | _ <;> rfl

private theorem bhReqConvert_decode (w : List Bool) :
    bhAdaptiveNetPort.queryDecoder.decode
        (bhReqConvert (Decoder.finite (Fin 2)) (encFinEnum (Fin 2)) w) =
      bhCanonNetPort.queryDecoder.decode w := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> try rfl
  all_goals exact congrArg AdaptiveNetQ.corrupt ((WordPort.finDecoder 2).decode_enc _)

/-- Global reply-length bound for `bhOTPSimSampled F d C₀` over `fsmtAdaptiveNetPort` and
`bhCanonNetPort`, assuming only `PolynomiallyBounded fun κ => F.elemLenBound (d κ)`. -/
theorem bhOTPSimSampled_isReplyBounded_adaptiveNet (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (C₀ : ℕ → Finset (Fin 2))
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => (bhOTPSimSampled F d C₀).machine κ)
      (WordInterface.net fsmtAdaptiveNetPort) (WordInterface.net bhCanonNetPort) := by
  obtain ⟨b, hb, hle⟩ := bhOTPSimSampled_isReplyBounded F C₀ hB
  exact ⟨b, hb, fun p q s x hx =>
    (congrArg List.length (bhCanonNetPort_reply_eq x.1)).trans_le (hle p q s x hx)⟩

/-- Uniform strict-PPT certificate for `bhOTPSimSampled F d C₀` over `fsmtAdaptiveNetPort` and
`bhCanonNetPort`, together with a polynomially bounded state-size capacity preserved across every
lowered activation. -/
theorem exists_bhOTPSimSampled_cert_boundedState_adaptiveNet (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    ∃ (cert : PPTCertificate (n := 0) (fun κ _ => (bhOTPSimSampled F d C₀).machine κ)
        (WordInterface.net fsmtAdaptiveNetPort) (WordInterface.net bhCanonNetPort))
      (B : PPTParam 0 → ℕ),
      PolyBounded (fun p => (encPPTParam 0 p).length) B ∧
      ∀ (p : PPTParam 0) q s
        (y : AdaptiveNetR (List Bool) BHNetR BHView ×
          ((bhOTPSimSampled F d C₀).machine p.secParam).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net fsmtAdaptiveNetPort)
          p.replyBound (((bhOTPSimSampled F d C₀).machine p.secParam).handle q |>.run s)) →
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          max (B p) ((cert.codec p.secParam p.corrupted).enc s).length := by
  obtain ⟨cert, B, hB, hstate⟩ := exists_bhOTPSimSampled_cert_boundedState F hd hC₀
  let conv := bhReqConvert (Decoder.finite (Fin 2)) (encFinEnum (Fin 2))
  have hconv : ComputableInPolyTime conv encBits encBits := computable_bhReqConvert _ _
  let Call := PPTParam 0 × ((WordInterface.net bhCanonNetPort).Channel × List Bool) × List Bool
  have hprep : ComputableInPolyTime (fun ((p, (_, w), st) : Call) => (p, ((), conv w), st))
      (encHandlerCall (encPPTParam 0) (encFinite (WordInterface.net bhCanonNetPort).Channel)
        encBits)
      (encHandlerCall (encPPTParam 0)
        (encFinite (WordInterface.net bhAdaptiveNetPort).Channel) encBits) := by
    realize_ppt [encHandlerCall]
  refine ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    handle := (cert.handle.preprocess hprep).of_eq fun z => by
      dsimp only [wordHandle, WordInterface.net, conv]
      rw [bhReqConvert_decode]
      exact congrArg (fun f => f <$> _)
        (funext fun r => Prod.ext (bhCanonNetPort_reply_eq r.1).symm rfl)
    growth := fun p w => cert.growth p (conv w)
    growth_poly := cert.growth_poly.comp
      ((ComputableInPolyTime.fst (encPPTParam 0) encBits).prod
        (hconv.comp (ComputableInPolyTime.snd (encPPTParam 0) encBits))).polyBounded_length
    preserve := fun p req s res hres =>
      cert.preserve p ((), conv req.2) s res (by
        dsimp only [wordHandle, WordInterface.net, conv] at hres ⊢
        rw [bhReqConvert_decode]
        simpa [bhCanonNetPort_reply_eq] using hres)
  }, B, hB, hstate⟩

/-- Uniform strict-PPT certificate for `bhOTPSimSampled F d C₀` over `fsmtAdaptiveNetPort` and
`bhCanonNetPort`. -/
theorem bhOTPSimSampled_isPPT_adaptiveNet (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {C₀ : ℕ → Finset (Fin 2)} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    (bhOTPSimSampled F d C₀).IsPPT fsmtAdaptiveNetPort bhCanonNetPort :=
  let ⟨cert, _⟩ := exists_bhOTPSimSampled_cert_boundedState_adaptiveNet F hd hC₀
  ⟨cert⟩

end

end Cslib.Crypto.Protocols.UC
