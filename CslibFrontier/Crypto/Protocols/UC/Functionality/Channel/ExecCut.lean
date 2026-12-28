/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution caps and closed output laws for the ideal authenticated channel `fauth`

Ideal-side `Computational.ProtocolCap` and `Computational.ExecCap` bounds, and the uniform closed
strict-PPT output law, for untruncated executions of `(fauth dom).toProtocol` on
`(authPartyPort, authBack)` against an arbitrary ideal adversary `Sim` (`#10521`). These are the
target-side premises of `Computational.Profile.execCut` for any construction that realizes `fauth`,
and depend on no particular protocol or simulator; they are used by
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/ExecCut.lean`. They live apart from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/PPT.lean` so that importers of the `fauth`
codecs do not import `CslibFrontier/Crypto/Protocols/UC/PPT/Concrete.lean`.

## Model boundary

All statements hold in this library's two-party, single-message, static-corruption, pull-based
uniform strict-PPT word-port model (`#5293`, `#8377`); no equivalence to the interactive Turing
machine formulation of [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.authRouted_slot_msg_cases`: single-step origin of `slot.msg` in
  `authRouted` from either prior state or a valid `.send` query.
* `Cslib.Crypto.Protocols.UC.protocolCap_fauth_of_length`: `ProtocolCap` for every adversary and
  environment when `dom` is polynomially length-bounded.
* `Cslib.Crypto.Protocols.UC.protocolCap_fauth_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fauth_of_cost`: `ProtocolCap` and `ExecCap` for arbitrary
  `dom` (no computability or length bound) under `AdversaryRequestCostBounded` and
  `HasPolyRequestCost`.
* `Cslib.Crypto.Protocols.UC.isPPT_exec_fauth_of_cost`: uniform closed strict-PPT output law for the
  untruncated execution under the same request-cost conditions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework and the message
  authentication functionality. The word-port execution caps here are a library construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Single routed-step origin of `slot.msg` in `authRouted`: any word stored after `q` was either
already stored in `r.slot.msg` or arrived via `q = .inl (i, .send w)` in `dom r.secParam`. -/
theorem authRouted_slot_msg_cases (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (r : AuthState) :
    ∀ w, (authRouted dom C q r).2.slot.msg = some w →
      r.slot.msg = some w ∨ (∃ i, q = .inl (i, .send w) ∧ dom r.secParam w = true) := by
  rcases q with ⟨i, inp⟩ | b
  · by_cases hi : i ∈ C <;> simp only [authRouted, routedPure_inl, hi, ↓reduceIte]
    · intro w hw
      obtain ⟨_, _, _, f4⟩ := AuthState.input_facts dom i inp r
      exact (f4 w hw).imp_right fun ⟨_, hsend, hd⟩ =>
        ⟨i, congrArg (Sum.inl ∘ Prod.mk i) hsend, hd⟩
    · exact fun _ hw => .inl hw
  · cases b
    · exact fun _ hw => .inl hw
    · exact fun _ hw => .inl ((AuthSlot.release_msg r.slot).symm.trans hw)

private theorem fauth_step_bounds {dom : ℕ → List Bool → Bool} {L κ rb : ℕ}
    (C : Finset (Fin 2)) (q : (Fin 2 × AuthInput) ⊕ RoutedNetQ 2 AuthInput AuthBackdoor)
    (s : AuthState) (hs : ∀ w, s.slot.msg = some w → w.length ≤ L)
    {x : protocolSpec 2 AuthInput (List Bool) (RoutedNetQ 2 AuthInput AuthBackdoor)
      (RoutedNetR (List Bool) (Option (List Bool))) q × AuthState}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty rb
      (((corruptRouter C ((fauth dom).toProtocol κ C)).handle q).run s))) :
    let iE := WordInterface.exec authPartyPort authIdealNetPort
    (iE.reply q x.1).length ≤ L + 4 ∧ x.2.secParam = s.secParam ∧
      ∀ w, x.2.slot.msg = some w → s.slot.msg = some w ∨
        (dom s.secParam w = true ∧ w.length ≤ (iE.request q).length) := by
  intro iE
  rw [ProbOracleComp.lowerWith_empty_eq_zero] at hx
  have hreq : ∀ (i : Fin 2) (w : List Bool),
      w.length ≤ (authPartyPort.query (i, .send w)).length := fun i w => by
    have hm : (authIn.query (.send w)).length = w.length + 1 := rfl
    enc_len [authPartyPort, WordPort.party, hm]
  rcases q with ⟨i, inp⟩ | nq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨Nat.zero_le _, rfl, fun _ hw => .inl hw⟩
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      obtain ⟨f1, -, -, f4⟩ := AuthState.input_facts dom i inp s
      have hrep : (authPartyPort.reply (AuthState.input dom i inp s).1).length ≤ L + 4 := by
        cases inp with
        | send _ => enc_len [AuthState.input, authPartyPort, WordPort.party]
        | recv =>
          simp only [AuthState.input, AuthSlot.read]
          split_ifs
          · cases hm : s.slot.msg with
            | none => enc_len [authPartyPort, WordPort.party]
            | some w =>
              have hw := hs w hm
              enc_len [authPartyPort, WordPort.party, authIn]
          · enc_len [authPartyPort, WordPort.party]
          · enc_len [authPartyPort, WordPort.party]
      exact ⟨hrep, f1, fun w hw => (f4 w hw).imp_right fun ⟨_, hsend, hdom⟩ =>
        ⟨hdom, hsend ▸ hreq i w⟩⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure
      (fauth_corruptRouter_handle_inr dom κ C nq s ▸ hx)
    have hrep := length_authIdealNetPort_reply_authRouted_le dom C nq s hs
    refine ⟨hrep, (authRouted_facts dom C nq s).1, fun w hw =>
      (authRouted_slot_msg_cases dom C nq s w hw).imp_right fun ⟨i, hnq, hdom⟩ => ?_⟩
    subst hnq
    have hql : (authPartyPort.query (i, .send w)).length ≤
        (iE.request (.inr (.inl (i, .send w)))).length := by
      enc_len [iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.elim_inr, authIdealNetPort, WordPort.sum]
    exact ⟨hdom, (hreq i w).trans hql⟩

/-- Whenever `dom` is polynomially length-bounded, `(fauth dom).toProtocol` satisfies
`Computational.ProtocolCap` against every adversary `Sim`, corruption set `C`, and environment
`Z` (no `ComputableInPolyTime`, `AdversaryRequestCostBounded`, or `HasPolyRequestCost` needed). -/
theorem protocolCap_fauth_of_length {dom : ℕ → List Bool → Bool}
    (hℓ : ∃ ℓ : Polynomial ℕ, ∀ κ w, dom κ w → w.length ≤ ℓ.eval κ)
    {Q R : Type} (Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R) :
    Computational.ProtocolCap authPartyPort authBack (fauth dom).toProtocol Sim C Z := by
  obtain ⟨ℓ, hlen⟩ := hℓ
  obtain ⟨c, d, -, -, (hcd : ∀ κ, ℓ.eval κ ≤ c * (κ + 1) ^ d)⟩ :=
    ControlTime.exists_le_gluePoly (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
  refine ⟨fun e => c * (e.secParam + 1) ^ d + 4, by realize_ppt,
    fun e _ oracle sO s0 hs0 => ?_⟩
  have h0 : s0 = { secParam := e.secParam } := (PMF.mem_support_pure_iff _ _).mp hs0
  refine RepliesFitOn.of_inv _ _ _ _ _ (fun s : AuthState =>
    s.secParam = e.secParam ∧ ∀ w, s.slot.msg = some w → dom e.secParam w = true)
    (fun q s x ⟨hsp, hdom⟩ hx => ?_) oracle _ s0
    ⟨congrArg AuthState.secParam h0, fun _ hw => by cases h0 ▸ hw⟩ sO
  have hstep := fauth_step_bounds C q s
    (fun w hw => (hlen e.secParam w (hdom w hw)).trans (hcd e.secParam)) hx
  exact ⟨hstep.1, hstep.2.1.trans hsp, fun w hw =>
    (hstep.2.2 w hw).elim (hdom w) fun h => hsp ▸ h.1⟩

/-- For an arbitrary domain `dom` (no computability or length bound required),
`(fauth dom).toProtocol` satisfies `Computational.ProtocolCap` against every
`AdversaryRequestCostBounded` adversary `Sim` and `HasPolyRequestCost` environment `Z`
(no `Sim.IsPPT` or `Z.IsPPT` required). -/
theorem protocolCap_fauth_of_cost (dom : ℕ → List Bool → Bool)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R}
    (hSimCost : AdversaryRequestCostBounded authIdealNetPort control Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : HasPolyRequestCost authPartyPort control Z) :
    Computational.ProtocolCap authPartyPort authBack (fauth dom).toProtocol Sim C Z := by
  obtain ⟨B, hB, hAbs⟩ :=
    hasPolyRequestCost_absorbAdversary authPartyPort authIdealNetPort control hSimCost C Z hZ
  let L (e : EnvParam) := B (e.secParam, e.aux)
  let cap (e : EnvParam) := L e + 4
  refine ⟨cap, by realize_ppt [cap, L], fun e _ oracle sO s0 hs0 => ?_⟩
  let iE := WordInterface.exec authPartyPort authIdealNetPort
  have hrec : ∀ {α : Type} {prog : ProbOracleComp
      (protocolSpec 2 AuthInput (List Bool) (RoutedNetQ 2 AuthInput AuthBackdoor)
        (RoutedNetR (List Bool) (Option (List Bool)))) α} {k : ℕ},
      OracleComp.IsCostBounded iE.requestCost prog k →
      ∀ (s : AuthState) (t : _), k ≤ L e → (∀ w, s.slot.msg = some w → w.length ≤ L e) →
        RepliesFitOn (corruptRouter C ((fauth dom).toProtocol e.secParam C)) WordInterface.empty
          iE e.replyBound (cap e) oracle prog s t := by
    intro α prog k hk
    induction hk with
    | pure a _ => exact fun _ _ _ _ => .pure a _ _
    | liftBind op cont m _ ih =>
      intro s t hk hs
      cases op with
      | inl _ => exact .coin fun u => ih u s t hk hs
      | inr q =>
        have hq : (iE.request q).length ≤ L e := by
          change m + ((iE.request q).length + 1) ≤ L e at hk
          omega
        have hstep {x} (hx : x ∈ OracleComp.support
            (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
              (((corruptRouter C ((fauth dom).toProtocol e.secParam C)).handle q).run s))) :=
          fauth_step_bounds C q s hs hx
        refine .query (fun x hx => (hstep (ProbOracleComp.mem_support_of_mem oracle hx)).1)
          fun x hx => ih x.1.1 x.1.2 x.2 ?_ fun w hw => ?_
        · change m + ((iE.request q).length + 1) ≤ L e at hk
          omega
        · exact ((hstep (ProbOracleComp.mem_support_of_mem oracle hx)).2.2 w hw).elim
            (hs w) fun h => h.2.trans hq
  have h0 : s0 = { secParam := e.secParam } := (PMF.mem_support_pure_iff _ _).mp hs0
  exact hrec (hAbs e.secParam e.aux) s0 sO le_rfl fun _ hw => by cases h0 ▸ hw

/-- For an arbitrary domain `dom` (no computability or length bound required), every strict-PPT
`AdversaryRequestCostBounded` adversary `Sim` and `HasPolyRequestCost` environment `Z` carry full
ideal-side `Computational.ExecCap` against `(fauth dom).toProtocol` (`#10521`). -/
theorem execCap_fauth_of_cost (dom : ℕ → List Bool → Bool)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R}
    (hSim : Sim.IsPPT authIdealNetPort control)
    (hSimCost : AdversaryRequestCostBounded authIdealNetPort control Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : HasPolyRequestCost authPartyPort control Z) :
    Computational.ExecCap authPartyPort authBack control (fauth dom).toProtocol Sim C Z :=
  ⟨(hSim.liftAdversary (party := authPartyPort)).replyCapOn_of_cost C Z hZ,
    protocolCap_fauth_of_cost dom control hSimCost C Z hZ⟩

/-- For any polynomial-time decidable domain `dom`, strict-PPT `AdversaryRequestCostBounded`
adversary `Sim`, and strict-PPT `HasPolyRequestCost` environment `Z`, the output law
(`ProbComp.eval`) of untruncated `exec (fauth dom).toProtocol Sim C Z` is realized by one uniform
closed strict-PPT machine in `(1^κ, z)` (`#10521`; no length bound on `dom` required). -/
theorem isPPT_exec_fauth_of_cost {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R}
    (hSim : Sim.IsPPT authIdealNetPort control)
    (hSimCost : AdversaryRequestCostBounded authIdealNetPort control Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : Z.IsPPT authPartyPort control)
    (hZCost : HasPolyRequestCost authPartyPort control Z) :
    IsPPT encBool (fun κ z => exec (fauth dom).toProtocol Sim C Z κ z) :=
  have hCap := execCap_fauth_of_cost dom control hSim hSimCost C Z hZCost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex authIn) (fauth_isPPT hdom).toProtocol
    hSim hZ C hCap.1 hCap.2

end Cslib.Crypto.Protocols.UC
