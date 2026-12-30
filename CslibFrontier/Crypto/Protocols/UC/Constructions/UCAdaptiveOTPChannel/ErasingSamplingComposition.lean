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
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.CorruptSyncSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingComposition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingCorrupt
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingRealize
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveHybridSim
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Replacing an adaptive secure channel with `bhOTPChannelSampled` under an erasing outer protocol

Original results in the library's single-session, pull-only snapshot erasing adaptive UC word model
(background context: `#8377`, `#10559`, `#10521`; not Canetti's ITM UC model [Canetti2020] and not
write-once non-erasing storage). Mirrors `UCAdaptiveOTPChannel.ErasingComposition` for the
fair-coin sampled protocol `bhOTPChannelSampled` and simulator `bhOTPSimSampled`, and closes the
composed-simulator strict-PPT gap noted in `ErasingComposition`.

* **Pointwise DDH reduction (`+ 5 / 2 ^ κ`):**
  `bhOTPSimSampled` answers a repeated `.corrupt i` from its own state without querying
  `fsmtGroupAdaptive`, so it does not satisfy the all-states predicate
  `AdaptiveAdversary.CorruptSync`. Instead, its simulated corruption set stays inside the router's
  on every reachable run, and `eval_adaptiveExec_compose_sim_of_invariant` regroups the composed
  execution exactly under that invariant. Combining this with `adaptiveExec_compose_dummy` and
  `advantage_bhOTPChannelSampled_fsmt_le_ddh` yields a pointwise `DDH + 5 / 2 ^ κ` bound with zero
  call-bound or efficiency hypotheses.
* **Sampled computational closeness under DDH:**
  Reuses `ppt_bhDummyInterface` from `ErasingComposition` and
  `close_bhOTPChannelSampled_fsmt_of_ddh` (splitting on `A.initial κ = ∅` vs. `A.initial κ ≠ ∅`,
  where `advantage_bhOTPChannelSampled_fsmt_of_nonempty` gives a DDH-free `4 / 2 ^ κ` bound without
  any computability assumption on `AdaptiveAdversary.initial`). `Computational.Close` quantifies
  over uniform strict-PPT auxiliary-input samplers, not arbitrary non-uniform advice.
* **Strict-PPT and reply-boundedness certification of the composed simulator:**
  Lifting `bhOTPSimSampled`'s global reply bound and bounded-state strict-PPT certificate through
  `adaptiveHybridSim` certifies `adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)` as
  globally reply-bounded (requiring only `PolynomiallyBounded fun κ => F.elemLenBound (d κ)`) and
  uniform strict PPT (assuming polynomial-time computable `d` and `C₀`), and composes it via
  `compAdaptiveSim` with *every* uniform strict-PPT outer adaptive adversary `A` (no admissibility
  condition on `A`). Generic `composeAdaptive` router strict-PPT certification is not included here.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_composeAdaptive_bhOTPChannelSampled_fsmt_le_ddh`:
  pointwise `DDH + 5 / 2 ^ κ` reduction with no call-bound or efficiency hypotheses.
* `Cslib.Crypto.Protocols.UC.close_composeAdaptive_bhOTPChannelSampled_fsmt_of_ddh`:
  sampled `Computational.Close` under DDH for erasing, reply-bounded strict-PPT callers.
* `Cslib.Crypto.Protocols.UC.adaptiveHybridSim_bhOTPSimSampled_isReplyBounded`:
  global reply-length bound for `adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)`.
* `Cslib.Crypto.Protocols.UC.adaptiveHybridSim_bhOTPSimSampled_isPPT`:
  uniform strict-PPT certificate for `adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)`.
* `Cslib.Crypto.Protocols.UC.isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled`:
  uniform strict-PPT certificate for `compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
  (bhOTPSimSampled F d A.initial)) A` for every strict-PPT adaptive adversary `A`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 7.1.1 and 7.2 (context only; not claimed equivalent to this pull-only word model).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open BHSimSampledInternal
open scoped NNReal

variable {In Out NetQ NetR View AdvQ AdvR : Type}
  {ρ : AdaptiveHybridProtocol 2 In Out NetQ NetR SmtInput (List Bool) View}
  {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
    (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView View BHView) AdvQ AdvR}
  {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR}

/-! ### Exact regrouping -/

private theorem eval_adaptiveExec_compose_fsmt_bhOTPSimSampled
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (hview : ρ.ViewStableOnCorrupt)
    (E : AdaptiveEnvironment 2 In Out
      (AdaptiveNetQ 2 In (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView View BHView)))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (composeAdaptive ρ (fsmtGroupAdaptive F d))
      (adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)) E κ z).eval =
    (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
      (bhOTPSimSampled F d C₀) (absorbAdaptiveHybrid .adaptive C₀ ρ E) κ z).eval :=
  eval_adaptiveExec_compose_sim_of_invariant ρ (fsmtGroupAdaptive F d) hview (.of_erasing rfl) κ
    (S := bhOTPSimSampled F d C₀)
    (fun q _ => (queriesSatisfy_bhSimSyncSampled F κ (d κ) q _).bind fun st =>
      queriesSatisfy_bhSimBodySampled F κ (d κ) q st)
    (fun st C => st.bh.corrupted ⊆ C) z
    (fun s hs => by
      supp_cases hs [bhOTPSimSampled]
      exact subset_rfl)
    (fun q st rs hJ => bhOTPSimSampled_corrupted_subset F d C₀ κ q st rs hJ) E

/-! ### Pointwise DDH reduction -/

/-- Original pointwise reduction in the pull-only, snapshot, erasing adaptive UC word model: for
any view-stable (in particular erasing) outer hybrid protocol `ρ`, replacing `fsmtGroupAdaptive` by
`bhOTPChannelSampled` under `adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)`
incurs at most the DDH advantage plus `5 / 2 ^ κ`, with no call-bound or efficiency hypotheses. -/
theorem advantage_composeAdaptive_bhOTPChannelSampled_fsmt_le_ddh
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (hview : ρ.ViewStableOnCorrupt)
    {κ : ℕ} {z : List Bool} :
    let D := bhDDHDistinguisher F A.initial
      (absorbAdaptiveHybrid .adaptive A.initial ρ (absorbAdaptiveAdversary A Z)) z
    adaptiveAdvantage .adaptive (composeAdaptive ρ (bhOTPChannelSampled F d))
        (composeAdaptive ρ (fsmtGroupAdaptive F d)) A
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A)
        Z κ z ≤
      Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) D κ) + (5 : ℝ≥0) / 2 ^ κ := by
  intro D
  rw [adaptiveAdvantage_compAdaptiveSim, adaptiveAdvantage,
    adaptiveExec_compose_dummy .adaptive A.initial ρ _ hview (.of_erasing rfl),
    eval_adaptiveExec_compose_fsmt_bhOTPSimSampled F d A.initial hview]
  exact advantage_bhOTPChannelSampled_fsmt_le_ddh F d A.initial _ κ z

/-! ### Sampled computational closeness under DDH -/

/-- Original result in the pull-only, snapshot, erasing adaptive UC word model: under DDH,
replacing `fsmtGroupAdaptive` in an erasing, reply-bounded strict-PPT hybrid caller by
`bhOTPChannelSampled` preserves sampled closeness with no extra call-bound hypotheses and no
computability assumption on `d` or `A.initial`. -/
theorem close_composeAdaptive_bhOTPChannelSampled_fsmt_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {party : WordPort (Fin 2 × In) (Option Out)} {net : WordPort NetQ NetR}
    {control : WordPort AdvQ AdvR} {encView : View ↪ List Bool} {dv : Decoder encView}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (herase : ρ.memory = .erasing) (hρ : ρ.IsPPT party net smtParty dv)
    (hρR : Machine.IsReplyBounded (n := 0) (fun κ _ => ρ.machine κ)
      (WordInterface.net smtParty) (WordInterface.protocol party net))
    (hA : A.IsPPT (WordPort.adaptiveNet party (net.sum (smtParty.sum bhNetPort))
      (adaptiveHybridViewDecoder dv bhViewDecoder)) control)
    (hZ : Z.IsPPT party control)
    (hcap : Computational.ReplyCapOn (n := 0) (fun κ _ => liftAdaptiveAdversary (A.machine κ))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (net.sum (smtParty.sum bhNetPort)) (adaptiveHybridViewDecoder dv bhViewDecoder)))
      (WordInterface.adaptiveExec party control) ∅ Z) :
    Computational.Close
      (adaptiveExec .adaptive (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z)
      (adaptiveExec .adaptive (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A)
        Z) := by
  have hv := AdaptiveHybridProtocol.ViewStableOnCorrupt.of_erasing herase
  have hP := (hZ.absorbAdaptiveAdversary_of_reachable hA hcap).absorbAdaptiveHybrid_of_erasing
    .adaptive (C₀ := fun _ => ∅) (.const ∅) bhViewDecoder hparty herase hρ hρR
  intro draw hdraw
  let E_A := absorbAdaptiveAdversary A Z
  let E₀ := absorbAdaptiveHybrid .adaptive (fun _ => ∅) ρ E_A
  let EA := absorbAdaptiveHybrid .adaptive A.initial ρ E_A
  let D₀ : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView
    (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
    adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR
  let DA : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView
    (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
    adaptiveDummyAdversary A.initial BHNetQ BHNetR
  have hc := close_bhOTPChannelSampled_fsmt_of_ddh F (C₀ := fun _ => ∅) hddh
    (ppt_bhDummyInterface hP) draw hdraw
  have hneg4 := Cslib.Crypto.negligible_const_div_two_pow 4
  have hle (κ : ℕ) : Game.advantage
      (Computational.sampled
        (adaptiveExec .adaptive (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z) draw κ)
      (Computational.sampled
        (adaptiveExec .adaptive (composeAdaptive ρ (fsmtGroupAdaptive F d))
          (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial))
            A) Z) draw κ) ≤
      Game.advantage
        (Computational.sampled (adaptiveExec .adaptive (bhOTPChannelSampled F d) D₀ E₀) draw κ)
        (Computational.sampled (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
          (bhOTPSimSampled F d (fun _ => ∅)) E₀) draw κ) + (4 : ℝ≥0) / 2 ^ κ := by
    dsimp only [Computational.sampled]
    simp_rw [adaptiveExec_eq_adaptiveExec_dummy .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) A,
      adaptiveExec_compose_dummy .adaptive A.initial ρ (bhOTPChannelSampled F d) hv
        (.of_erasing rfl),
      adaptiveExec_compAdaptiveSim,
      eval_adaptiveExec_compose_fsmt_bhOTPSimSampled F d A.initial hv]
    by_cases h : A.initial κ = ∅
    · refine (le_of_eq ?_).trans (le_add_right le_rfl)
      simp only [adaptiveExec, adaptiveExecMachine, adaptiveDummyAdversary, bhOTPSimSampled,
        absorbAdaptiveHybrid_apply, D₀, E₀, E_A, h]
    · refine (Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z _ =>
        Game.closeTo_iff_advantage_le.mpr ?_).trans (le_add_left le_rfl)
      have hbound := advantage_bhOTPChannelSampled_fsmt_of_nonempty F d DA EA κ h z
      rw [adaptiveAdvantage_compAdaptiveSim, show absorbAdaptiveAdversary DA EA = EA by
        funext k w
        simp [absorbAdaptiveAdversary, DA, adaptiveDummyAdversary, Machine.liftRight_id,
          Machine.link_id]] at hbound
      exact hbound
  negligible using hle

/-! ### Strict-PPT and reply-boundedness certification of the composed simulator -/

private noncomputable def bhStdNetPort :
    WordPort (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder

private theorem bhStdNetPort_reply (r : AdaptiveNetR (List Bool) BHNetR BHView) :
    bhStdNetPort.reply r = bhAdaptiveNetPort.reply r := by
  rcases r with _ | (_ | _) | _ <;> rfl

private noncomputable def bhStdToFinQuery (w : List Bool) : List Bool :=
  if w.headD false && !w.tail.headD false then
    true :: false :: encFinEnum (Fin 2) ((Decoder.finite (Fin 2)).decode w.tail.tail)
  else w

private theorem bhStdToFinQuery_decode (w : List Bool) :
    bhAdaptiveNetPort.queryDecoder.decode (bhStdToFinQuery w) =
      bhStdNetPort.queryDecoder.decode w := by
  have hcorrupt (u : List Bool) : bhAdaptiveNetPort.queryDecoder.decode
      (true :: false :: encFinEnum (Fin 2) ((Decoder.finite (Fin 2)).decode u)) =
      .corrupt ((Decoder.finite (Fin 2)).decode u) :=
    congrArg AdaptiveNetQ.corrupt ((WordPort.finDecoder 2).decode_enc _)
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hcorrupt []
  · exact hcorrupt u
  · rfl

private theorem computable_bhStdToFinQuery :
    ComputableInPolyTime bhStdToFinQuery encBits encBits := by
  have _ := (Decoder.finite (Fin 2)).computableInPolyTime
  have _ : ComputableInPolyTime (encFinEnum (Fin 2)) (encFinite (Fin 2)) encBits := .of_finite _
  realize_ppt [bhStdToFinQuery]

private theorem bhOTPSimSampled_isReplyBounded_std (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (C₀ : ℕ → Finset (Fin 2))
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => (bhOTPSimSampled F d C₀).machine κ)
      (WordInterface.net fsmtAdaptiveNetPort) (WordInterface.net bhStdNetPort) := by
  obtain ⟨b, hb, hle⟩ := bhOTPSimSampled_isReplyBounded F C₀ hB
  exact ⟨b, hb, fun p q s x hx =>
    (congrArg List.length (bhStdNetPort_reply x.1)).trans_le (hle p q s x hx)⟩

private theorem exists_bhOTPSimSampled_cert_boundedState_std (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    ∃ (cert : PPTCertificate (n := 0) (fun κ _ => (bhOTPSimSampled F d C₀).machine κ)
        (WordInterface.net (WordPort.adaptiveNet smtParty smtBack (Decoder.option Decoder.bits)))
        (WordInterface.net bhStdNetPort))
      (B : PPTParam 0 → ℕ),
      PolyBounded (fun p => (encPPTParam 0 p).length) B ∧
      ∀ (p : PPTParam 0) q s
        (y : AdaptiveNetR (List Bool) BHNetR BHView ×
          ((bhOTPSimSampled F d C₀).machine p.secParam).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net (WordPort.adaptiveNet smtParty smtBack (Decoder.option Decoder.bits)))
          p.replyBound ((((bhOTPSimSampled F d C₀).machine p.secParam).handle q).run s)) →
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          max (B p) ((cert.codec p.secParam p.corrupted).enc s).length := by
  obtain ⟨cert, B, hB, hstate⟩ := exists_bhOTPSimSampled_cert_boundedState F hd hC₀
  have _ := computable_bhStdToFinQuery
  let Call := PPTParam 0 × ((WordInterface.net bhStdNetPort).Channel × List Bool) × List Bool
  have hprep : ComputableInPolyTime (fun ((p, (_, w), st) : Call) =>
        (p, ((), bhStdToFinQuery w), st))
      (encHandlerCall (encPPTParam 0) (encFinite (WordInterface.net bhStdNetPort).Channel) encBits)
      (encHandlerCall (encPPTParam 0)
        (encFinite (WordInterface.net bhAdaptiveNetPort).Channel) encBits) := by
    realize_ppt [encHandlerCall]
  refine ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    handle := (cert.handle.preprocess hprep).of_eq fun z => by
      dsimp only [wordHandle, WordInterface.net, fsmtAdaptiveNetPort]
      rw [bhStdToFinQuery_decode]
      exact congrArg (fun f => f <$> _) (funext fun r => Prod.ext (bhStdNetPort_reply r.1).symm rfl)
    growth := fun p w => cert.growth p (bhStdToFinQuery w)
    growth_poly := cert.growth_poly.comp
      ((ComputableInPolyTime.fst (encPPTParam 0) encBits).prod
        (computable_bhStdToFinQuery.comp
          (ComputableInPolyTime.snd (encPPTParam 0) encBits))).polyBounded_length
    preserve := fun p req s res hres =>
      cert.preserve p ((), bhStdToFinQuery req.2) s res (by
        dsimp only [wordHandle, WordInterface.net, fsmtAdaptiveNetPort] at hres ⊢
        rw [bhStdToFinQuery_decode]
        simpa [bhStdNetPort_reply] using hres)
  }, B, hB, hstate⟩

/-- Global reply-length bound for `adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)` over
the composed adaptive routed network ports, requiring only
`PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability hypothesis on `d` or `C₀`). -/
theorem adaptiveHybridSim_bhOTPSimSampled_isReplyBounded
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc} (C₀ : ℕ → Finset (Fin 2))
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    (party : WordPort (Fin 2 × In) (Option Out)) (raw : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) :
    Machine.IsReplyBounded (n := 0)
      (fun κ _ => (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := View) .adaptive C₀ (bhOTPSimSampled F d C₀)).machine κ)
      (WordInterface.net (WordPort.adaptiveNet party
        (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dView (Decoder.option Decoder.bits))))
      (WordInterface.net (WordPort.adaptiveNet party
        (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dView bhViewDecoder))) :=
  Machine.IsReplyBounded.adaptiveHybridSim .adaptive party raw C₀
    (bhOTPSimSampled_isReplyBounded_std F C₀ hB)

/-- Uniform strict-PPT certificate for `adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)`
whenever `d` and `C₀` are computable in polynomial time from unary `κ`. -/
theorem adaptiveHybridSim_bhOTPSimSampled_isPPT
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (party : WordPort (Fin 2 × In) (Option Out)) (raw : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) :
    (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := View) .adaptive C₀ (bhOTPSimSampled F d C₀)).IsPPT
      (WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dView (Decoder.option Decoder.bits)))
      (WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dView bhViewDecoder)) := by
  obtain ⟨certS, B, hB, hstate⟩ := exists_bhOTPSimSampled_cert_boundedState_std F hd hC₀
  obtain ⟨cert', -, -, -⟩ :=
    exists_adaptiveHybridSim_cert_boundedState .adaptive party raw hC₀ certS B hB hstate
  exact ⟨cert'⟩

/-- Composing `adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)` with *every*
uniform strict-PPT outer adaptive adversary `A` yields a uniform strict-PPT ideal adaptive adversary
with no admissibility hypothesis on `A`. -/
theorem isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (party : WordPort (Fin 2 × In) (Option Out)) (raw : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (control : WordPort AdvQ AdvR)
    (hA : A.IsPPT
      (WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dView bhViewDecoder)) control)
    (hC₀ : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin 2)))) :
    (compAdaptiveSim
      (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A).IsPPT
      (WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dView (Decoder.option Decoder.bits))) control := by
  obtain ⟨certS, B, hB, hstate⟩ := exists_bhOTPSimSampled_cert_boundedState_std F hd hC₀
  obtain ⟨cert', B', hB', hstate'⟩ :=
    exists_adaptiveHybridSim_cert_boundedState .adaptive party raw hC₀ certS B hB hstate
  have hrb := adaptiveHybridSim_bhOTPSimSampled_isReplyBounded F A.initial
    (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd) party raw dView
  exact hA.elim fun certA =>
    certA.isPPT_comp_of_replyBounded_boundedState cert' hrb B' hB' hstate'

end Cslib.Crypto.Protocols.UC
