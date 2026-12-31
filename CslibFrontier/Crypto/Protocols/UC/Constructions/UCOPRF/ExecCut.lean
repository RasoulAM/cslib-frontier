/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.OneMoreGapDH
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.ExecCut.Simulator
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Internal
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped emulation for the fair-coin two-party OPRF

The simulator is fixed before the tester and the static corruption set. In the single-session
pull-based model of `UCOPRF.Sampling`, testers have polynomial total request cost. This bounds
both the group descriptors they can submit and the number of ideal tickets. The latter is
essential: a status reply contains the accumulated allowance, not just setup parameters.

`oprfExecCutSource` requires steady adversaries for composition. The reply caps and sampled
advantage estimates themselves work with the weaker per-activation request cost condition.
Neither a global reply bound nor a request cost bound on the simulator is assumed.

This is `Computational.EmulatesOn`, not unprofiled realization or a closed running-time result.
`Protocol.IsPPT` for the endpoints and `Computational.BoundedEmulation` require a separate bridge
for unreachable states with oversized stored parameters (#8377, #10521).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.oprfExecCutSource`: source profile admitting steady adversaries
  and request-cost-bounded testers under a chosen static corruption policy.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_emulatesOn_execCut`: profiled computational UC
  emulation for the dyadic sampler, without replacing the actual protocol by an exact sampler.
* `Cslib.Crypto.Protocols.UC.OPRF.execCap_oprfSimSampled`: both ideal-side reply caps without
  requiring a steady caller.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open SamplingInternal
open scoped NNReal

variable (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
  {gen : ℕ → ProbComp F.Desc} {out : ℕ → ℕ}

private theorem party_step {κ : ℕ} {d : F.Desc} {s t : OPRFState F.Desc}
    {i : Fin 2} {x : OPRFInput} {r : Option (OPRFOutput F.Desc)}
    (hs : FoprfStateFits out κ d s) (h : (r, t) ∈ (foprfOnInput out i x s).eval.support) :
    FoprfStateFits out κ d t ∧ t.allowed ≤ s.allowed + 1 ∧
      ((oprfPartyPort F dd).reply r).length ≤ (F.encDesc d).length + out κ + 2 := by
  obtain ⟨ht, ha, _, hr⟩ := foprfOnInput_stateFits i x hs h
  refine ⟨ht, ha, ?_⟩
  rcases r with _ | (d' | y)
  · change 0 ≤ _
    exact Nat.zero_le _
  · have hd : d' = d := by cases x <;> simp_all
    subst d'
    change (_ :: _ :: F.encDesc d).length ≤ _
    simp
  · have hy : (encNat y).length ≤ out κ := by cases x <;> simp_all
    change (_ :: _ :: encNat y).length ≤ _
    simp only [List.length_cons]
    omega

private abbrev idealWire := WordInterface.exec (oprfPartyPort F dd) (oprfIdealNetPort F dd)

private theorem ideal_step {κ b : ℕ} {d : F.Desc} {s t : OPRFState F.Desc}
    (C : Finset (Fin 2)) (q : (Fin 2 × OPRFInput) ⊕ OPRFIdealNetQ)
    (r : execSpec 2 OPRFInput (OPRFOutput F.Desc) OPRFIdealNetQ (OPRFIdealNetR F) q)
    (hs : FoprfStateFits out κ d s)
    (h : (r, t) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((foprf gen out).toProtocol κ C)).handle q).run s))) :
    FoprfStateFits out κ d t ∧ t.allowed ≤ s.allowed + 1 ∧
      ((idealWire F dd).reply q r).length ≤
        2 * (F.encDesc d).length + 2 * s.allowed + out κ + 6 := by
  dsimp only [corruptRouter, foprf, IdealFunctionality.toProtocol, routeNet, StateT.run,
    Functor.map, StateT.map, Pure.pure, StateT.pure] at h
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | q)
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      exact ⟨hs, Nat.le_succ _, Nat.zero_le _⟩
    · rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at h
      obtain ⟨ht, ha, hr⟩ := party_step F dd hs h
      exact ⟨ht, ha, hr.trans (by omega)⟩
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at h
    · change OPRFIdealNetR F at r
      change (r, t) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (do
          let (v, t) ← ProbOracleComp.sample (foprfOnInput out i x s)
          return (Sum.inl v, t))) at h
      obtain ⟨⟨v, t'⟩, hv, heq⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure heq)
      rw [ProbOracleComp.lowerWith_sample] at hv
      rw [ProbOracleComp.support_sample] at hv
      obtain ⟨ht, ha, hr⟩ := party_step F dd hs hv
      refine ⟨ht, ha, ?_⟩
      enc_len [idealWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        oprfIdealNetPort, WordPort.sum]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      refine ⟨hs, Nat.le_succ _, ?_⟩
      change 1 ≤ _
      omega
  · change OPRFIdealNetR F at r
    change (r, t) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (do
        let (v, t) ← ProbOracleComp.sample (foprfOnBackdoor out q s)
        return (Sum.inr v, t))) at h
    obtain ⟨⟨v, t'⟩, hv, heq⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure heq)
    rw [ProbOracleComp.lowerWith_sample] at hv
    rw [ProbOracleComp.support_sample] at hv
    obtain ⟨ht, ha, _, hr⟩ := foprfOnBackdoor_stateFits q hs hv
    refine ⟨ht, by omega, ?_⟩
    have hlen := length_encNat_le_self s.allowed
    rcases v with st | (_ | y) <;> dsimp only at hr
    · subst st
      enc_len [idealWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        oprfIdealNetPort, WordPort.sum, length_oprfBackPort_status, OPRFState.toStatus,
        ht.param, ha]
    all_goals enc_len [idealWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      oprfIdealNetPort, WordPort.sum, length_oprfBackPort_evalResult]

private theorem replies_ideal {κ b B L : ℕ} {d : F.Desc} (C : Finset (Fin 2))
    {σ : Type} (oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (hlen : 2 * (F.encDesc d).length + 2 * B + out κ + 6 ≤ L)
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput F.Desc) OPRFIdealNetQ
      (OPRFIdealNetR F)) Bool) (n : ℕ) (s : OPRFState F.Desc) (u : σ)
    (hs : FoprfStateFits out κ d s) (ha : s.allowed + n ≤ B) (hp : prog.IsQueryBounded n) :
    RepliesFitOn (corruptRouter C ((foprf gen out).toProtocol κ C)) WordInterface.empty
      (idealWire F dd) b L oracle prog s u := by
  induction prog generalizing n s u with
  | pure a => exact .pure a _ _
  | liftBind op cont ih =>
    obtain ⟨hle, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    cases op with
    | inl k =>
      exact .coin fun r => ih r n s u hs ha (by simpa using hc r)
    | inr q =>
      change 1 ≤ n at hle
      refine .query (fun ⟨⟨r, t⟩, u'⟩ hr => ?_) ?_
      · have h := ideal_step F dd (gen := gen) (b := b) C q r (t := t) hs
          (ProbOracleComp.mem_support_of_mem oracle hr)
        exact h.2.2.trans (by omega)
      · rintro ⟨⟨r, t⟩, u'⟩ hr
        obtain ⟨ht, hta, _⟩ := ideal_step F dd (gen := gen) (b := b) C q r (t := t) hs
          (ProbOracleComp.mem_support_of_mem oracle hr)
        exact ih r (n - 1) t u' ht (by omega) (hc r)

variable {Q R : Type} {control : WordPort Q R}
  {A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) Q R}
  {Z : Environment 2 OPRFInput (OPRFOutput F.Desc) Q R}

/-- A polynomial bound on the number of external queries suffices to cap the ideal protocol's
replies. This does not require bounding the simulator's outgoing message lengths. -/
theorem protocolCap_foprf (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary)
    {S : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) OPRFBackQ (OPRFBackR F.Desc) Q R}
    (C : Finset (Fin 2)) {B : ℕ × List Bool → ℕ}
    (hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary)
    (hb : ∀ κ z, (absorbAdversary C S Z κ z).IsQueryBounded (B (κ, z))) :
    Computational.ProtocolCap (oprfPartyPort F dd) (oprfBackPort F dd)
      (foprf gen out).toProtocol S C Z := by
  obtain ⟨c, d, h⟩ := hgen.length_le
  refine ⟨fun e => 2 * (c * (e.secParam + 1) ^ d) + 2 * B (e.secParam, e.aux) +
      out e.secParam + 6, by realize_ppt, fun e _ oracle u s hs => ?_⟩
  supp_cases hs [corruptRouter, foprf, IdealFunctionality.toProtocol] with ⟨x, hx, rfl⟩
  have hlen := h e.secParam x hx
  simp only [encUnary_apply, List.length_replicate] at hlen
  refine replies_ideal F dd (d := x) (B := B (e.secParam, e.aux)) C oracle
    ?_ _ _ _ u ?_ (by simp) (hb e.secParam e.aux)
  · dsimp only
    omega
  exact ⟨rfl, rfl, by simp, by simp⟩

/-- Both reachable reply caps for the composed simulator, including for nonsteady strict-PPT
adversaries satisfying the request cost bound. This is a cap, not a certificate for composition. -/
theorem execCap_oprfSimSampled (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary)
    (hA : A.IsPPT (oprfRealNetPort F dd) control)
    (ha : AdversaryRequestCostBounded (oprfRealNetPort F dd) control A)
    (C : Finset (Fin 2)) (hz : HasPolyRequestCost (oprfPartyPort F dd) control Z) :
    Computational.ExecCap (oprfPartyPort F dd) (oprfBackPort F dd) control
      (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) C Z := by
  obtain ⟨B, hB, hb⟩ := hasPolyRequestCost_absorbAdversary _ _ _ ha C Z hz
  refine ⟨Computational.adversaryCap_compSim_of_cost _ _ _ _
      (isPPT_oprfSimSampled F dd hout) hA ha C Z hz,
    protocolCap_foprf F dd hgen hout C (B := fun p => 2 * B p) (by fun_prop) ?_⟩
  rw [absorbAdversary_compSim]
  intro κ z
  have hs : (oprfSimSampled F out κ C).IsExtQueryBounded 2 :=
    oprfSimSampledHandle_isQueryBounded F out κ C
  exact Machine.isExtQueryBounded_link
    (Machine.isExtQueryBounded_liftRight (partySpec 2 OPRFInput (OPRFOutput F.Desc)) hs)
    ((hb κ z).of_le fun q => by cases q <;> simp [WordInterface.requestCost])

/-! ### Off-group queries and sampling -/

private theorem elem_of_cost {α : Type} {prog : ProbOracleComp (OPRFExecSpec F) α} {B L : ℕ}
    (h : OracleComp.IsCostBounded (oprfExecWire F dd).requestCost prog B)
    (hl : ∀ w : List Bool, w.length ≤ B →
      oprfPartyReqPayloadLen F dd w + oprfNetReqPayloadLen F dd w ≤ L)
    (d : F.Desc) (m : ℕ) : OPRFElemBoundedAt F d L m prog := by
  refine OPRFElemBoundedAt.of_queriesSatisfy
    (ProbOracleComp.QueriesSatisfy.mono (queriesSatisfy_of_cost _ h) ?_)
  intro q hq
  let I := oprfExecWire F dd
  have hlen := (oprfExecPayloadLen_decodeQuery_le F dd (I.channel q) (I.request q)).trans
    (hl (I.request q) hq)
  rw [I.decodeQuery_request] at hlen
  rcases q with _ | (_ | (_ | (⟨_, rq⟩ | rq))) <;> try trivial
  all_goals
    cases rq <;> simp only [OPRFQueryElemBound, oprfExecPayloadLen] at *
    omega

/-- A polynomial-time sampler and request-cost-bounded environment induce a polynomial-time
off-group element-length cap `L` satisfying `OPRFElemBoundedAt` on the sampler's support. -/
theorem sampled_elem_cap {draw : Computational.Sampler}
    (hdraw : IsPPTOn encUnary encBits draw)
    {Y : Environment 2 OPRFInput (OPRFOutput F.Desc) (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))}
    (hy : HasPolyRequestCost (oprfPartyPort F dd) (oprfRealNetPort F dd) Y) :
    ∃ L : ℕ → ℕ, ComputableInPolyTime L encUnary encUnary ∧
      ∀ κ, ∀ z ∈ (draw κ).eval.support, ∀ d m, OPRFElemBoundedAt F d (L κ) m (Y κ z) := by
  obtain ⟨B, hB, hb⟩ := hy
  obtain ⟨c, e, hc⟩ := hB.polyBounded.exists_le
  obtain ⟨a, b, ha⟩ := hdraw.length_le
  obtain ⟨u, v, hu⟩ := (polyBounded_oprfReqPayloadLen F dd).exists_le
  refine ⟨fun κ => u * (c * (2 * κ + a * (κ + 1) ^ b + 3) ^ e + 1) ^ v,
    by realize_ppt, fun κ z hz => elem_of_cost F dd (hb κ z) ?_⟩
  intro w hw
  have hz' := ha κ z hz
  refine (hu w).trans (Nat.mul_le_mul_left u (Nat.pow_le_pow_left
    (Nat.add_le_add_right (hw.trans ((hc (κ, z)).trans ?_)) 1) v))
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len at hz' ⊢) e)

/-- Sampled distinguishing advantage under request cost bounds, without steadiness. A corrupted
server needs no hardness assumption. Honest-server tests use the certified reductions for the
empty and client-only corruption sets. -/
theorem close_oprfSampled_of_oneMoreGapDH_of_cost (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary)
    (hA : A.IsPPT (oprfRealNetPort F dd) control)
    (ha : AdversaryRequestCostBounded (oprfRealNetPort F dd) control A)
    (C : Finset (Fin 2)) (hOM : 0 ∉ C → F.OneMoreGapDH (fun κ => (gen κ).eval))
    (hZ : Z.IsPPT (oprfPartyPort F dd) control)
    (hz : HasPolyRequestCost (oprfPartyPort F dd) control Z) :
    Computational.Close (exec (oprfRealSampled F gen out) A C Z)
      (exec (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) C Z) := by
  intro draw hdraw
  have hy := hasPolyRequestCost_absorbAdversary _ _ _ ha C Z hz
  by_cases hc : 0 ∈ C
  · obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost hy hdraw
    have hp : PolynomiallyBounded (fun κ => 5 * q κ + 1) := by fun_prop
    have hn : Negligible fun κ => (5 * q κ + 1 : ℝ≥0) / 2 ^ κ := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        hp.negligible_div_two_pow
    refine negligible_of_le hn fun κ => Game.closeTo_iff_advantage_le.mp
      (CloseTo.bind_right (draw κ).eval fun z hm => Game.closeTo_iff_advantage_le.mpr ?_)
    simpa only [advantage, ite_eq_left hc] using
      advantage_oprfSampled_all_corruptions F gen out A C Z κ z (hcalls κ z hm)
  · obtain ⟨L, hL, hle⟩ := sampled_elem_cap F dd hdraw hy
    have hcap := (hA.liftAdversary (party := oprfPartyPort F dd)).replyCapOn_of_cost C Z hz
    exact negligible_sampled_advantage_oprfSampled_of_oneMoreGapDH F dd gen out
      (fun κ _ => L κ) A C Z draw (hOM hc) hgen hdraw hout (hL.comp (.fst _ _))
      (hZ.absorbAdversary_of_reachable hA C hcap) (fun κ d _ z hm => hle κ z hm d _)

/-! ### Profiled emulation -/

/-- The steady real adversary has polynomial per-activation request cost. Testers satisfy the
chosen static corruption policy and have polynomial total request cost in `(κ, z)`. -/
@[expose] def oprfExecCutSource (control : WordPort Q R) (scope : Finset (Fin 2) → Prop) :
    Computational.Profile 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      Q R where
  network := oprfRealNetPort F dd
  adversary := SteadyAdversaryAdmissible (oprfRealNetPort F dd) control
  tester _ C Z := scope C ∧ HasPolyRequestCost (oprfPartyPort F dd) control Z

/-- The same composed simulator works for all admitted static sets, testers and samplers.
Choose `scope := fun _ => True` under one-more gap DH or `scope := fun C => 0 ∈ C`
unconditionally. The target enforces both reachable reply caps, not global response bounds. -/
theorem oprfSampled_execCut_witness (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop)
    (hOM : F.OneMoreGapDH (fun κ => (gen κ).eval) ∨ ∀ C, scope C → 0 ∈ C)
    (ha : SteadyAdversaryAdmissible (oprfRealNetPort F dd) control A) :
    Computational.Witness (oprfPartyPort F dd) control (oprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (oprfPartyPort F dd) (oprfBackPort F dd) control
        (foprf gen out).toProtocol)
      (oprfRealSampled F gen out) (foprf gen out).toProtocol A
      (compSim (oprfSimSampled F out) A) := by
  obtain ⟨cert, _⟩ := ha.steady
  have hA : A.IsPPT (oprfRealNetPort F dd) control := ⟨cert⟩
  refine ⟨⟨ha.isPPT_compSim (isPPT_oprfSimSampled F dd hout), trivial⟩, ?_, ?_⟩
  · rintro C Z ⟨hZ, _, hz⟩
    exact ⟨hZ, execCap_oprfSimSampled F dd hgen hout hA ha.requestCostBounded C hz⟩
  · rintro C Z ⟨hZ, hc, hz⟩
    exact close_oprfSampled_of_oneMoreGapDH_of_cost F dd hgen hout hA ha.requestCostBounded C
      (fun hn => hOM.resolve_right (fun h => hn (h C hc))) hZ hz

/-- The fair-coin protocol emulates the ticketed ideal OPRF into `Profile.execCut` against
steady adversaries and request-cost-bounded testers. One-more gap DH is needed only if the
corruption policy permits an honest server. -/
theorem oprfSampled_emulatesOn_execCut (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop)
    (hOM : F.OneMoreGapDH (fun κ => (gen κ).eval) ∨ ∀ C, scope C → 0 ∈ C) :
    Computational.EmulatesOn (oprfPartyPort F dd) control (oprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (oprfPartyPort F dd) (oprfBackPort F dd) control
        (foprf gen out).toProtocol)
      (oprfRealSampled F gen out) (foprf gen out).toProtocol :=
  fun A ha => ⟨compSim (oprfSimSampled F out) A,
    oprfSampled_execCut_witness F dd hgen hout control scope hOM ha.2⟩

end Cslib.Crypto.Protocols.UC.OPRF

end
