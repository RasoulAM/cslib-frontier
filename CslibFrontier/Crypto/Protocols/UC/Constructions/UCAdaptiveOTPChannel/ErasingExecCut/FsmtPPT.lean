/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Reachable reply bounds and strict-PPT execution for `fsmtGroupAdaptive`

Original formalization (no cited theorem) establishing the ideal-side efficiency and boundary
results for `fsmtGroupAdaptive` used by `UCAdaptiveOTPChannel.ErasingExecCut` and
`UCAdaptiveOTPChannel.ErasingExecCut.Composition`.

## Proof structure and scope

Every result holds in this library's fixed-two-party (`Fin 2`), single-session, single-message,
pull-only, snapshot erasing adaptive-corruption, uniform strict-PPT word-port UC model over a
`DecodablePrimeOrderGroupFamily` with deterministic group-description schedule `d : ℕ → F.Desc`
(no equivalence to Canetti's ITM UC model [Canetti2020]).

* **Reachable reply bound and `AdaptiveExecCap`.** On reachable states, `s.smt.secParam = κ` and
  `s.smt.msg` is fixed by `bhSanitizeOpt F (d κ)`. Whenever `fun κ => F.elemLenBound (d κ)` is
  `PolynomiallyBounded` (no computability of `d` or `S.initial`), `fsmtGroupAdaptive F d` satisfies
  `AdaptiveProtocol.IsReachableReplyBounded`, collapsing `AdaptiveExecCap` to `AdaptiveAdversaryCap`
  in every `CorruptionMode`.
* **Inner machine PPT and closed execution law.** Under `ComputableInPolyTime d encUnary F.encDesc`,
  the inner machine of `fsmtGroupAdaptive F d` is uniform strict PPT
  (`fsmtGroupAdaptive_machine_isPPT`). A private view-sanitized twin matches `fsmtGroupAdaptive F d`
  identically on all reachable router states (via `Machine.eval_run_eq_of_kernel`) while satisfying
  `AdaptiveProtocol.IsPPT`, yielding the DDH-free closed `IsPPT encBool` output law for untruncated
  `adaptiveExec` in every `CorruptionMode`.
* **Unreachable-state `AdaptiveProtocol.IsPPT` obstruction.** `fsmtGroupAdaptive F d` itself fails
  `AdaptiveProtocol.IsPPT` (`not_isPPT_fsmtGroupAdaptive`) because `fsmtGroupReveal` returns
  `s.smt.msg` unsanitized on unreachable `AdaptiveSmtState`s, violating the state-independent
  `AdaptiveProtocol.PPTCertificate.view_le` bound. Hence `Computational.AdaptiveBoundedEmulation`
  does not hold for `fsmtGroupAdaptive` as defined.

## Main results

* `Cslib.Crypto.Protocols.UC.fsmtGroupAdaptive_isReachableReplyBounded`,
  `Cslib.Crypto.Protocols.UC.adaptiveExecCap_fsmtGroupAdaptive_iff`: reachable reply bound and
  reduction of `AdaptiveExecCap` to `AdaptiveAdversaryCap` in every `CorruptionMode`.
* `Cslib.Crypto.Protocols.UC.fsmtGroupAdaptive_machine_isPPT`: uniform strict-PPT certificate for
  the inner machine of `fsmtGroupAdaptive`.
* `Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_fsmtGroupAdaptive`: DDH-free closed strict-PPT
  output law for untruncated `adaptiveExec` of `fsmtGroupAdaptive` in every `CorruptionMode`.
* `Cslib.Crypto.Protocols.UC.not_isPPT_fsmtGroupAdaptive`: refutation of
  `AdaptiveProtocol.IsPPT` (and hence `AdaptiveBoundedEmulation`) for `fsmtGroupAdaptive`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 7.1.1 and 7.2: model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational

private abbrev fsmtViewDec : Decoder (encSilentOption encBits) := Decoder.option Decoder.bits

/-! ### 1. Reachable reply bound and `AdaptiveExecCap` characterization -/

private theorem fsmt_polyBounded_elem (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} (k : ℕ)
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    PolyBounded (fun κ => (encUnary κ).length) (fun κ => F.elemLenBound (d κ) + k) :=
  (show PolyBounded (fun κ => (encUnary κ).length) (fun κ => F.elemLenBound (d κ)) by
    simpa only [encUnary_apply, List.length_replicate] using
      PolyBounded.of_polynomiallyBounded (fun κ => κ) hB).add (.const k)

private def FsmtReachInv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (s : AdaptiveSmtState) : Prop :=
  s.smt.secParam = κ ∧ bhSanitizeOpt F (d κ) s.smt.msg = s.smt.msg

private theorem fsmtReachInv_input {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {s : AdaptiveSmtState} (hs : FsmtReachInv F d κ s) (i : Fin 2) (x : SmtInput) :
    let p := AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) i x s
    bhSanitizeOpt F (d κ) p.1 = p.1 ∧ FsmtReachInv F d κ p.2 := by
  obtain ⟨hsec, hmsg⟩ := hs
  dsimp only [AdaptiveSmtState.input]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases x with
    | recv => split_ifs <;> exact ⟨rfl, hsec, hmsg⟩
    | send m =>
      by_cases hg : ((s.smt.msg.isNone || (s.senderCorrupt && !s.smt.live && !s.smt.delivered)) &&
          F.isElem (d s.smt.secParam, m)) = true
      · have hm : F.isElem (d κ, m) = true := hsec ▸ ((Bool.and_eq_true _ _).mp hg).2
        simp only [hg, ↓reduceIte]
        split_ifs <;> exact ⟨rfl, hsec, bhSanitizeOpt_some_of_isElem hm⟩
      · simp only [eq_false hg, ↓reduceIte]
        split_ifs <;> exact ⟨rfl, hsec, hmsg⟩
  · simp only [hi, ↓reduceIte]
    exact ⟨by split_ifs <;> first | exact hmsg | rfl, hsec, hmsg⟩

private theorem fsmtReachInv_backdoor {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {s : AdaptiveSmtState} (hs : FsmtReachInv F d κ s) (q : SmtBackdoor) :
    FsmtReachInv F d κ (AdaptiveSmtState.backdoor q s).2 := by
  obtain ⟨hsec, hmsg⟩ := SmtState.backdoor_facts q s.smt
  exact ⟨hsec.trans hs.1, hmsg.symm ▸ hs.2⟩

private theorem fsmtReachInv_onCorrupt {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {s : AdaptiveSmtState} (hs : FsmtReachInv F d κ s) (i : Fin 2) :
    FsmtReachInv F d κ ((fsmtGroupAdaptive F d).onCorrupt κ i s) := by
  dsimp only [fsmtGroupAdaptive]
  split_ifs <;> exact hs

private theorem fsmtReachInv_reveal_san {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {s : AdaptiveSmtState} (hs : FsmtReachInv F d κ s) (i : Fin 2) :
    bhSanitizeOpt F (d κ) (fsmtGroupReveal κ s i) = fsmtGroupReveal κ s i := by
  dsimp only [fsmtGroupReveal]
  split_ifs <;> first | exact hs.2 | rfl

private def fsmtGroupAdaptiveSan (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveProtocol 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool)) :=
  { fsmtGroupAdaptive F d with
    view := fun κ i s => bhSanitizeOpt F (d κ) (fsmtGroupReveal κ s i) }

private theorem fsmt_reachable_with_view (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    (v : ℕ → Fin 2 → AdaptiveSmtState → Option (List Bool))
    (hv : ∀ κ i s, FsmtReachInv F d κ s → bhSanitizeOpt F (d κ) (v κ i s) = v κ i s) :
    ({ fsmtGroupAdaptive F d with view := v } :
      AdaptiveProtocol 2 SmtInput (List Bool) SmtBackdoor SmtStatus
        (Option (List Bool))).IsReachableReplyBounded
      smtParty smtBack (encSilentOption encBits) := by
  have hsec := (by fun_prop : ComputableInPolyTime (fun p : PPTParam 0 => p.secParam)
    (encPPTParam 0) encUnary).polyBounded_length
  have hlenOpt : ∀ κ (o : Option (List Bool)), bhSanitizeOpt F (d κ) o = o →
      (encSilentOption encBits o).length ≤ F.elemLenBound (d κ) + 7 := fun κ o ho =>
    (ho ▸ length_encSilentOption_bhSanitizeOpt_le F (d κ) o).trans
      (Nat.add_le_add_left (by omega) _)
  refine ⟨fun p => F.elemLenBound (d p.secParam) + 7, fun p s => FsmtReachInv F d p.secParam s,
    (fsmt_polyBounded_elem F.toPrimeOrderGroupFamily 7 hB).comp hsec,
    fun _ _ hs => ?_, fun _ i _ hs => fsmtReachInv_onCorrupt hs i,
    fun p i s hs => hlenOpt p.secParam _ (hv p.secParam i s hs), fun p q s hs _ hy => ?_⟩
  · supp_cases hs [fsmtGroupAdaptive, ProbComp.eval_pure]
    exact ⟨rfl, rfl⟩
  · rcases q with ⟨i, x⟩ | bq <;>
      supp_cases hy [fsmtGroupAdaptive, StateT.run, ProbOracleComp.lowerWith_pure]
    · obtain ⟨ho, hs'⟩ := fsmtReachInv_input hs i x
      exact ⟨hlenOpt p.secParam _ ho, hs'⟩
    · refine ⟨?_, fsmtReachInv_backdoor hs bq⟩
      change (encProd encBool (encProd encBool encBool) _).length ≤ _
      enc_len

/-- `fsmtGroupAdaptive F d` satisfies `AdaptiveProtocol.IsReachableReplyBounded` whenever
`fun κ => F.elemLenBound (d κ)` is polynomially bounded (no computability of `d` required), even
though it fails global `Machine.IsReplyBounded` on unreachable states with oversized `smt.msg`. -/
theorem fsmtGroupAdaptive_isReachableReplyBounded (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    (fsmtGroupAdaptive F d).IsReachableReplyBounded smtParty smtBack (encSilentOption encBits) :=
  fsmt_reachable_with_view F hB (fsmtGroupAdaptive F d).view fun _ i _ hs =>
    fsmtReachInv_reveal_san hs i

/-- Because `fsmtGroupAdaptive F d` is `.erasing` and reachably reply-bounded, its
`AdaptiveExecCap` reduces to `AdaptiveAdversaryCap` alone in every `CorruptionMode` (no
computability of `d` or `S.initial` required). -/
theorem adaptiveExecCap_fsmtGroupAdaptive_iff (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) :
    AdaptiveExecCap mode smtParty smtBack (Decoder.option Decoder.bits) control
        (fsmtGroupAdaptive F d) S Z ↔
      AdaptiveAdversaryCap smtParty fsmtAdaptiveNetPort control S Z :=
  ⟨And.left, fun hcap => ⟨hcap,
    (fsmtGroupAdaptive_isReachableReplyBounded F hB).replyCapOn_router
      fsmtViewDec rfl mode S.initial _⟩⟩

/-! ### 2. Inner machine PPT, closed execution law, and `AdaptiveProtocol.IsPPT` boundary -/

noncomputable section FsmtPPT

private dec_structure encAdaptiveSmtState adaptiveSmtStateDecoder : AdaptiveSmtState where
  smt : smtStateDecoder,
  senderCorrupt : Decoder.bool

private theorem length_encAdaptiveSmtState (s : AdaptiveSmtState) :
    (encAdaptiveSmtState s).length =
      4 * s.smt.secParam + 4 * (encSilentOption encBits s.smt.msg).length + 26 := by
  enc_len [encAdaptiveSmtState_apply, encAdaptiveSmtStateFields, length_encSmtState]

private theorem fsmtGroupMachine_handle (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 0)
        (encFinite (WordInterface.protocol smtParty smtBack).Channel) encBits)
      (encProd encBits encBits) fun x => let rest := x.2
        wordHandle (fun κ _ => (fsmtGroupAdaptive F d).machine κ) WordInterface.empty
          (WordInterface.protocol smtParty smtBack)
          (fun _ _ => WordCodec.ofDecoder adaptiveSmtStateDecoder) x.1 rest.1 rest.2 := by
  let inp := PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool
  let encIn := encProd (encPPTParam 0) (encProd (encProd (encFinite (Unit ⊕ Unit)) encBits) encBits)
  let chOf : inp → Unit ⊕ Unit := fun ⟨_, ⟨c, _⟩, _⟩ => c
  let qOf : inp → List Bool := fun ⟨_, ⟨_, w⟩, _⟩ => w
  let sOf : inp → AdaptiveSmtState := fun ⟨_, _, sw⟩ => adaptiveSmtStateDecoder.decode sw
  let stepP : (Fin 2 × Option (List Bool)) × AdaptiveSmtState →
      Option (List Bool) × AdaptiveSmtState := fun ⟨⟨i, o⟩, s⟩ =>
    if i = 0 then
      let t := if o.isSome && (s.smt.msg.isNone || (s.senderCorrupt && !s.smt.live &&
          !s.smt.delivered)) && F.isElem (d s.smt.secParam, o.getD [])
        then { s.smt with msg := o } else s.smt
      (none, { s with smt := if t.armed && t.msg.isSome then { t with live := true } else t })
    else (if s.smt.delivered then s.smt.msg else none,
      { s with smt := { s.smt with receiverActive := true } })
  let stepB : Option Bool × AdaptiveSmtState → (Bool × Bool × Bool) × AdaptiveSmtState := fun u =>
    let t := if u.1.isNone then u.2.smt else if u.1.getD false then (if u.2.smt.live then
      { u.2.smt with delivered := true } else u.2.smt) else { u.2.smt with armed := true }
    ((t.msg.isSome, t.live, t.receiverActive), { u.2 with smt := t })
  have _ := hd
  have _ := adaptiveSmtStateDecoder.computableInPolyTime
  have _ := smtParty.queryDecoder.computableInPolyTime
  have hch : ComputableInPolyTime chOf encIn (encFinite (Unit ⊕ Unit)) := by realize_ppt [chOf]
  have hq : ComputableInPolyTime qOf encIn encBits := by realize_ppt [qOf]
  have _ : ComputableInPolyTime sOf encIn encAdaptiveSmtState := by realize_ppt [sOf]
  have _ : ComputableInPolyTime (fun x : inp =>
      SmtInput.equivOption (smtParty.queryDecoder.decode (qOf x)).2) encIn
      (encSilentOption encBits) := ((ComputableInPolyTime.snd _ smtIn.query).comp
    (smtParty.queryDecoder.computableInPolyTime.comp hq)).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x : inp => SmtBackdoor.equivOptionBool
      (smtBack.queryDecoder.decode (qOf x))) encIn (encSilentOption encBool) :=
    (smtBack.queryDecoder.computableInPolyTime.comp hq).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime stepP
      (encProd (encProd (encFinEnum (Fin 2)) (encSilentOption encBits)) encAdaptiveSmtState)
      (encProd (encSilentOption encBits) encAdaptiveSmtState) := by realize_ppt [stepP]
  have _ : ComputableInPolyTime stepB (encProd (encSilentOption encBool) encAdaptiveSmtState)
      (encProd (encProd encBool (encProd encBool encBool)) encAdaptiveSmtState) := by
    realize_ppt [stepB]
  refine (ComputableInPolyTime.finite_cases (tag := chOf) (branch := fun c x => match c with
      | .inl () => let r := stepP (((smtParty.queryDecoder.decode (qOf x)).1,
          SmtInput.equivOption (smtParty.queryDecoder.decode (qOf x)).2), sOf x)
        (encSilentOption encBits r.1, encAdaptiveSmtState r.2)
      | .inr () => let r := stepB (SmtBackdoor.equivOptionBool
          (smtBack.queryDecoder.decode (qOf x)), sOf x)
        (encProd encBool (encProd encBool encBool) r.1, encAdaptiveSmtState r.2))
    hch (fun | .inl () => by realize_ppt | .inr () => by realize_ppt)).isOraclePPTOn.of_eq ?_
  rintro ⟨_, ⟨c, w⟩, sw⟩
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> refine congrArg pure ?_ <;>
    dsimp only [chOf, qOf, sOf, WordInterface.protocol, WordInterface.net, WordCodec.ofDecoder]
  · rw [show ∀ (i : Fin 2) (u : SmtInput) (s : AdaptiveSmtState),
        stepP ((i, SmtInput.equivOption u), s) =
          AdaptiveSmtState.input (fun k m => F.isElem (d k, m)) i u s from fun i u _ => by
      cases u <;> by_cases h : i = 0 <;>
        simp [stepP, AdaptiveSmtState.input, SmtInput.equivOption, h]]
    rfl
  · cases smtBack.queryDecoder.decode w <;> rfl

private theorem fsmtGroupMachine_preserve (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 0) (req : (WordInterface.protocol smtParty smtBack).Channel × List Bool)
    (s : AdaptiveSmtState) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (fun κ _ => (fsmtGroupAdaptive F d).machine κ)
      WordInterface.empty (WordInterface.protocol smtParty smtBack)
      (fun _ _ => WordCodec.ofDecoder adaptiveSmtStateDecoder) p req (encAdaptiveSmtState s))) :
    res.2.length ≤ (encAdaptiveSmtState s).length +
      4 * ((smtParty.query (smtParty.queryDecoder.decode req.2)).length + 1) := by
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩ <;>
    supp_cases hy [fsmtGroupAdaptive, StateT.run, WordInterface.protocol, WordInterface.net,
      WordCodec.ofDecoder, ProbOracleComp.lowerWith_pure, adaptiveSmtStateDecoder.decode_enc]
  · obtain rfl : y = AdaptiveSmtState.input (fun k u => F.isElem (d k, u))
        (smtParty.queryDecoder.decode w).1 (smtParty.queryDecoder.decode w).2 s := hy
    change (encAdaptiveSmtState (AdaptiveSmtState.input _
      (smtParty.queryDecoder.decode w).1 (smtParty.queryDecoder.decode w).2 s).2).length ≤ _
    rcases smtParty.queryDecoder.decode w with ⟨i, x⟩
    simp only [length_encAdaptiveSmtState, AdaptiveSmtState.input]
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      cases x with
      | recv => split_ifs <;> exact Nat.le_add_right _ _
      | send m =>
        have hml : m.length + 1 ≤ (smtParty.query (0, .send m)).length := by
          change m.length + 1 ≤ (encProd (encFinEnum (Fin 2)) smtIn.query (0, .send m)).length
          enc_len [show (smtIn.query (.send m)).length = m.length + 1 from rfl]
        dsimp only
        split_ifs <;> cases s.smt.msg <;> enc_len
    · simp only [hi, ↓reduceIte]
      omega
  · obtain rfl : y = AdaptiveSmtState.backdoor (smtBack.queryDecoder.decode w) s := hy
    change (encAdaptiveSmtState (AdaptiveSmtState.backdoor _ _).2).length ≤ _
    obtain ⟨hsec, hmsg⟩ := SmtState.backdoor_facts (smtBack.queryDecoder.decode w) s.smt
    simp only [length_encAdaptiveSmtState, AdaptiveSmtState.backdoor, hsec, hmsg]
    exact Nat.le_add_right _ _

private def fsmtGroupMachineCert (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PPTCertificate (n := 0) (fun κ _ => (fsmtGroupAdaptive F d).machine κ)
      WordInterface.empty (WordInterface.protocol smtParty smtBack) where
  codec _ _ := WordCodec.ofDecoder adaptiveSmtStateDecoder
  init := (by realize_ppt : ComputableInPolyTime
    (fun p : PPTParam 0 => encAdaptiveSmtState { smt := { secParam := p.secParam } })
    (encPPTParam 0) encBits).isPPTOn.congr fun _ => by
      simp only [fsmtGroupAdaptive, map_pure]
      rfl
  handle := fsmtGroupMachine_handle F hd
  normalize := WordCodec.computable_normalize_ofDecoder adaptiveSmtStateDecoder
  growth _ req := 4 * ((smtParty.query (smtParty.queryDecoder.decode req)).length + 1)
  growth_poly := (PolyBounded.const 4).mul
    ((smtParty.queryDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd (encPPTParam 0) encBits)).polyBounded_length.add (.const 1))
  preserve := fsmtGroupMachine_preserve F d

/-- Uniform strict-PPT certificate for the inner machine of `fsmtGroupAdaptive F d` over
`WordInterface.protocol smtParty smtBack` (contrasting with `not_isPPT_fsmtGroupAdaptive`, where
only the all-states `view_le` condition fails on unreachable states). -/
theorem fsmtGroupAdaptive_machine_isPPT (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => (fsmtGroupAdaptive F d).machine κ)
      WordInterface.empty (WordInterface.protocol smtParty smtBack) :=
  ⟨fsmtGroupMachineCert F hd⟩

private theorem fsmtGroupAdaptiveSan_isPPT (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (fsmtGroupAdaptiveSan F d).IsPPT smtParty smtBack fsmtViewDec := by
  have _ := adaptiveSmtStateDecoder.computableInPolyTime
  let rev (x : AdaptiveStateArg 2) :=
    fsmtGroupReveal x.secParam (adaptiveSmtStateDecoder.decode x.stateWord) x.party
  have _ : ComputableInPolyTime rev (encAdaptiveStateArg 2) (encSilentOption encBits) := by
    realize_ppt [rev, fsmtGroupReveal]
  refine ⟨{
    machine := fsmtGroupMachineCert F hd
    view_poly := (by realize_ppt : ComputableInPolyTime (fun x : AdaptiveStateArg 2 =>
        if (rev x).isSome && F.isElem (d x.secParam, (rev x).getD []) then rev x else none)
      (encAdaptiveStateArg 2) (encSilentOption encBits)).of_enc_eq fun x => by
        change encSilentOption encBits (bhSanitizeOpt _ _ (rev x)) = encSilentOption encBits _
        cases rev x <;> simp [bhSanitizeOpt]
    viewBound := fun κ => F.elemLenBound (d κ) + 1,
    view_le := fun κ i s =>
      length_encSilentOption_bhSanitizeOpt_le F (d κ) (fsmtGroupReveal κ s i)
    viewBound_poly := fsmt_polyBounded_elem F.toPrimeOrderGroupFamily 1
      (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)
    onCorrupt_poly := (by realize_ppt : ComputableInPolyTime (fun x : AdaptiveStateArg 2 =>
      encAdaptiveSmtState (if x.party = 0 then
        { adaptiveSmtStateDecoder.decode x.stateWord with senderCorrupt := true }
      else adaptiveSmtStateDecoder.decode x.stateWord)) (encAdaptiveStateArg 2) encBits)
    corruptGrowth := fun _ => 0, corruptGrowth_poly := .const 0
    corrupt_le := fun _ i (s : AdaptiveSmtState) => by
      change (encAdaptiveSmtState (if i = 0 then { s with senderCorrupt := true } else s)).length ≤
        (encAdaptiveSmtState s).length + 0
      split_ifs <;> simp only [length_encAdaptiveSmtState, add_zero, le_refl] }⟩

private theorem eval_adaptiveExec_fsmtGroupAdaptiveSan_eq (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode (fsmtGroupAdaptiveSan F d) S Z κ z).eval =
      (adaptiveExec mode (fsmtGroupAdaptive F d) S Z κ z).eval := by
  rw [adaptiveExec_eq_adaptiveExec_dummy mode (fsmtGroupAdaptiveSan F d),
    adaptiveExec_eq_adaptiveExec_dummy mode (fsmtGroupAdaptive F d),
    adaptiveExec_dummyAdversary, adaptiveExec_dummyAdversary]
  let P₁ := fsmtGroupAdaptiveSan F d
  let P₂ := fsmtGroupAdaptive F d
  let s₁ := P₂.applyInitialCorruptions κ (S.initial κ) { smt := { secParam := κ } }
  have hinitInv : FsmtReachInv F d κ s₁ := by
    simp only [s₁, AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, P₂, fsmtGroupAdaptive]
    split_ifs <;> exact ⟨rfl, rfl⟩
  refine Machine.eval_run_eq_of_kernel (adaptiveRouter mode P₁ κ (S.initial κ))
    (adaptiveRouter mode P₂ κ (S.initial κ)) (fun rs => FsmtReachInv F d κ rs.inner) PMF.pure
    (fun q (rs : AdaptiveRouterState AdaptiveSmtState (Option (List Bool)) 2) hs => ?_)
    (fun q (rs : AdaptiveRouterState AdaptiveSmtState (Option (List Bool)) 2) hs _ hy => ?_)
    (Eq.trans ?_ (PMF.bind_pure _).symm) (fun _ hrs => ?_) _
  · refine (PMF.pure_bind _ _).trans ((Eq.trans (congrArg Machine.closeEval ?_)
      (PMF.bind_pure _).symm).trans
        (congrArg _ (funext fun ⟨r, t⟩ => (PMF.pure_map (fun u => (r, u)) t).symm)))
    match q with
    | .inl .status => rfl
    | .inl (.party i x) | .inr (.party i x) =>
      simp only [adaptiveRouter, P₁, P₂, fsmtGroupAdaptiveSan, fsmtGroupAdaptive, StateT.run,
        pure_bind, AdaptiveProtocol.recordSnapshot,
        fsmtReachInv_reveal_san (fsmtReachInv_input hs i x).2]
    | .inr (.net bq) =>
      simp only [adaptiveRouter, P₁, P₂, fsmtGroupAdaptiveSan, fsmtGroupAdaptive, StateT.run,
        pure_bind, AdaptiveProtocol.recordSnapshot,
        fsmtReachInv_reveal_san (fsmtReachInv_backdoor hs bq)]
    | .inr (.corrupt i) =>
      have hc : FsmtReachInv F d κ
          (if i = 0 then { rs.inner with senderCorrupt := true } else rs.inner) :=
        fsmtReachInv_onCorrupt hs i
      cases mode <;> by_cases hi : i ∈ rs.corrupted <;>
        simp only [adaptiveRouter, P₁, P₂, fsmtGroupAdaptiveSan, fsmtGroupAdaptive, StateT.run,
          hi, ↓reduceIte, AdaptiveProtocol.corruptionReport, fsmtReachInv_reveal_san hs,
          fsmtReachInv_reveal_san hc]
  · rcases q with (⟨i, x⟩ | ⟨⟩) | (⟨i, x⟩ | i | bq) <;>
      dsimp only [adaptiveRouter, P₂, fsmtGroupAdaptive, StateT.run] at hy <;>
      cases mode <;> (try split_ifs at hy) <;>
      simp only [pure_bind, Machine.closeEval_pure] at hy <;>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy <;> dsimp only <;>
      first | exact hs | exact (fsmtReachInv_input hs i x).2 | exact fsmtReachInv_backdoor hs bq
  · simp only [adaptiveRouter, P₁, P₂, fsmtGroupAdaptiveSan, fsmtGroupAdaptive, pure_bind,
      ProbComp.eval_pure]
    exact congrArg (fun tr => PMF.pure (AdaptiveRouterState.mk s₁ (S.initial κ) tr))
      (funext fun i => congrArg (· :: []) (fsmtReachInv_reveal_san hinitInv i))
  · simp only [adaptiveRouter, P₂, fsmtGroupAdaptive, pure_bind, ProbComp.eval_pure] at hrs
    exact ((PMF.mem_support_pure_iff _ _).mp hrs) ▸ hinitInv

/-- DDH-free closed strict-PPT output law for the untruncated execution of `fsmtGroupAdaptive F d`
in every `CorruptionMode`, for every strict-PPT ideal adversary `S` (in particular
`bhOTPSimSampled` and `compAdaptiveSim (bhOTPSimSampled ...) A`) with polynomial-time computable
`S.initial` and every strict-PPT environment `Z` satisfying `AdaptiveAdversaryCap`. -/
theorem isPPT_adaptiveExec_fsmtGroupAdaptive (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      AdvQ AdvR}
    (hS : S.IsPPT fsmtAdaptiveNetPort control)
    (hSinit : ComputableInPolyTime S.initial encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT smtParty control)
    (hcap : AdaptiveAdversaryCap smtParty fsmtAdaptiveNetPort control S Z) :
    IsPPT encBool (fun κ z => adaptiveExec mode (fsmtGroupAdaptive F d) S Z κ z) := by
  have hR : (fsmtGroupAdaptiveSan F d).IsReachableReplyBounded smtParty smtBack
      (encSilentOption encBits) :=
    fsmt_reachable_with_view F (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)
      (fsmtGroupAdaptiveSan F d).view fun κ _ _ _ => bhSanitizeOpt_idemp F (d κ) _
  exact (isPPT_adaptiveExec_of_reachable mode (WordPort.computable_partyIndex smtIn)
    (fsmtGroupAdaptiveSan_isPPT F hd) hS hSinit hZ
    ⟨hcap, hR.replyCapOn_router fsmtViewDec rfl mode S.initial _⟩).congr
    (eval_adaptiveExec_fsmtGroupAdaptiveSan_eq mode F d S Z)

end FsmtPPT

/-- Unreachable-state obstruction: `fsmtGroupAdaptive F d` fails
`AdaptiveProtocol.IsPPT` (and hence `Computational.AdaptiveBoundedEmulation`) because
`fsmtGroupReveal` exposes `s.smt.msg` unsanitized on unreachable `AdaptiveSmtState`s, violating the
state-independent `AdaptiveProtocol.PPTCertificate.view_le` bound. -/
theorem not_isPPT_fsmtGroupAdaptive (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    ¬ (fsmtGroupAdaptive F d).IsPPT smtParty smtBack (Decoder.option Decoder.bits) := by
  rintro ⟨cert⟩
  let big := List.replicate (cert.viewBound 0 + 1) true
  let s : AdaptiveSmtState := { smt := { secParam := 0, msg := some big } }
  have hle := cert.view_le 0 0 s
  change (true :: big).length ≤ cert.viewBound 0 at hle
  simp only [big, List.length_cons, List.length_replicate] at hle
  omega

/-- Unreachable-state boundary on the order-`11` Schnorr group: `fsmtGroupAdaptive` has a strict-PPT
inner machine and is `IsReachableReplyBounded`, yet fails global `Machine.IsReplyBounded` and
`AdaptiveBoundedEmulation` (via `not_isPPT_fsmtGroupAdaptive`). -/
private example (mode : CorruptionMode) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    let F := schnorrDecodableGroups
    let d : ℕ → F.Desc := fun _ =>
      ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
    let Q := fsmtGroupAdaptive F d
    Machine.IsPPTFamily (n := 0) (fun κ _ => Q.machine κ)
        WordInterface.empty (WordInterface.protocol smtParty smtBack) ∧
      Q.IsReachableReplyBounded smtParty smtBack (encSilentOption encBits) ∧
      ¬ Machine.IsReplyBounded (n := 0) (fun κ _ => Q.machine κ)
        WordInterface.empty (WordInterface.protocol smtParty smtBack) ∧
      ¬ AdaptiveBoundedEmulation mode smtParty control bhNetPort bhViewDecoder smtBack fsmtViewDec
        (bhOTPChannelSampled F d) Q := by
  intro F d Q
  have hd : ComputableInPolyTime d encUnary F.encDesc := .const (d 0)
  refine ⟨fsmtGroupAdaptive_machine_isPPT F hd,
    fsmtGroupAdaptive_isReachableReplyBounded F
      (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd), ?_,
    fun h => not_isPPT_fsmtGroupAdaptive F d h.ideal⟩
  rintro ⟨b, _, hle⟩
  let big := List.replicate (b ⟨0, 0, ∅⟩ + 1) true
  let s : AdaptiveSmtState := { smt := { secParam := 0, msg := some big, delivered := true } }
  have h := hle ⟨0, 0, ∅⟩ (.inl (1, .recv)) s
    (some big, { s with smt := { s.smt with receiverActive := true } })
    ((ProbOracleComp.lowerWith_pure WordInterface.empty 0
      (AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) 1 .recv s)).symm ▸
      Set.mem_singleton_self _)
  change (true :: big).length ≤ b ⟨0, 0, ∅⟩ at h
  simp only [big, List.length_cons, List.length_replicate] at h
  omega

end Cslib.Crypto.Protocols.UC
