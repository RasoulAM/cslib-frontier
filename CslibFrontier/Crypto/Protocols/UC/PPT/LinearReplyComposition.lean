/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT composition with request-polynomial and linear-reply callees

When a strict-PPT callee's encoded replies are bounded by a polynomial in the encoded `PPTParam`
and the encoded request length (independently of the callee's stored state), any strict-PPT caller
with a polynomially bounded per-activation `WordInterface.requestCost` budget composes with it into
a strict-PPT family, without requiring the caller's additive state growth to ignore
`PPTParam.replyBound`. Computable unary polynomials majorizing the caller's request-cost budget and
the callee's reply bound cap every internal request length and therefore yield a state-independent
internal reply cap for `PPTCertificate.compOfReachable`.

This generalizes `Machine.IsPPTFamily.comp_of_replyBounded_cost` from parameter-only reply bounds
to request-polynomial reply bounds (`Machine.IsRequestReplyBounded`), including request-linear
reply bounds `cR * |q| + dR κ` (such as stateful word-state simulators whose replies echo
query-derived payloads) as a direct specialization. It also records closure of
`AdversaryRequestCostBounded` under `compSim`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.IsRequestReplyBounded`: every encoded reply exported by a
  machine family, from any state, has length at most a polynomial in the encoded parameter and the
  encoded request.

## Main results

* `Cslib.Crypto.Protocols.UC.repliesFitOn_of_cost_inv`: invariant-carrying version of
  `repliesFitOn_of_cost`, bounding reachable replies along a `WordInterface.requestCost`-bounded
  program when every step from an invariant state on a query of cost at most `B` replies within `L`
  bits and preserves the invariant.
* `Cslib.Crypto.Protocols.UC.repliesFitOn_of_cost`: every reachable reply along a
  `WordInterface.requestCost`-bounded program fits `L` when every query of cost at most `B` receives
  a reply of length at most `L`.
* `Cslib.Crypto.Protocols.UC.Machine.runFrom_cost_bounds`: a `WordInterface.requestCost`-bounded
  program run against a callee with a bounded state-size potential stays inside the caller's lowered
  support and grows the potential at most linearly in its budget.
* `Cslib.Crypto.Protocols.UC.Machine.IsRequestReplyBounded.of_linearReply`: every request-linear
  reply bound `cR * |q| + dR κ` with a `PolynomiallyBounded` offset is request-polynomial.
* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.requestReplyBounded`: every parameter-only
  reply bound is request-polynomial.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.comp_of_requestReply_cost`: composes a strict-PPT
  caller carrying a `PolyBounded` per-activation request-cost budget with a strict-PPT
  `Machine.IsRequestReplyBounded` callee.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.comp_of_linearReply_poly_cost`: request-linear
  specialization of `Machine.IsPPTFamily.comp_of_requestReply_cost` for callees whose replies have
  length at most `cR * |q| + dR κ` with a `PolynomiallyBounded` offset `dR : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.comp_of_linearReply_cost`: constant-offset
  specialization of `Machine.IsPPTFamily.comp_of_linearReply_poly_cost` for `cR * |q| + dR`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.isPPT_compSim_of_linearReply_poly`:
  adversary specialization of `Machine.IsPPTFamily.comp_of_linearReply_poly_cost` yielding
  `(compSim S A).IsPPT` for a `PolynomiallyBounded` offset `dR : ℕ → ℕ` without a steadiness
  assumption on `A`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.isPPT_compSim_of_linearReply`:
  constant-offset adversary specialization yielding `(compSim S A).IsPPT` without a steadiness
  assumption on `A`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.compSim`: closure of
  `AdversaryRequestCostBounded` under `compSim`.
* `Cslib.Crypto.Protocols.UC.mem_support_lowerWith_stateMap`: every supported outcome of a lowered
  `StateT` functor map `f <$> m` comes from a supported outcome of `m` with unchanged final state.
* `Cslib.Crypto.Protocols.UC.mem_support_lowerWith_liftAdversary_inl`: every supported outcome of a
  lowered party-port query to `liftAdversary` preserves the adversary state and decodes a reply word
  truncated at the reply limit.
* `Cslib.Crypto.Protocols.UC.Computational.ReplyCap.liftAdversary_of_linearReply_inv`: derives
  `Computational.ReplyCap` for `liftAdversary` from a reachable request-linear reply bound and a
  polynomial-time computable unary `WordInterface.requestCost` bound on the environment.

These are original library constructions for strict PPT in this library's pull-based word-port UC
model, not statements about interactive Turing machine UC. Removing the remaining request-cost
restriction on general adversaries is tracked in #5293.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

variable {n : ℕ}

section LinearReply

variable {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

/-- Every reachable reply along a `requestCost`-bounded program fits `L` when every step from a
state satisfying `inv` on a query of cost at most `B` receives a reply of length at most `L` and
preserves `inv`. -/
theorem repliesFitOn_of_cost_inv {α σ : Type} {m : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {b L B : ℕ}
    (inv : m.State → Prop)
    (hstep : ∀ q s (y : J q × m.State), inv s → (iJ.request q).length + 1 ≤ B →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L ∧ inv y.2)
    (o : iI.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp J α)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) (s : m.State) (hs : inv s) (t : σ) :
    RepliesFitOn m iI iJ b L o prog s t := by
  induction prog generalizing s t with
  | pure a => exact .pure a s t
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
    cases op with
    | inl _ => exact .coin fun u => ih u (hcont u) s hs t
    | inr q =>
      exact .query
        (fun x hx => (hstep q s x.1 hs hle (ProbOracleComp.mem_support_of_mem o hx)).1)
        (fun x hx => ih x.1.1 ((hcont x.1.1).mono (Nat.sub_le _ _)) x.1.2
          (hstep q s x.1 hs hle (ProbOracleComp.mem_support_of_mem o hx)).2 x.2)

/-- Every reachable reply along a `requestCost`-bounded program fits `L` when every query of cost at
most `B` receives a reply of length at most `L`. -/
theorem repliesFitOn_of_cost {α σ : Type} {m : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {b L B : ℕ}
    (hrep : ∀ q s (y : J q × m.State), (iJ.request q).length + 1 ≤ B →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L)
    (o : iI.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp J α)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) (s : m.State) (t : σ) :
    RepliesFitOn m iI iJ b L o prog s t :=
  repliesFitOn_of_cost_inv (fun _ => True) (fun q s y _ hq hy => ⟨hrep q s y hq hy, trivial⟩)
    o prog hB s trivial t

/-- Running a `requestCost`-bounded caller program against a callee whose steps, on queries of cost
at most `B₀` and from states of `size` at most `M`, reply within `L` bits and grow `size` by at most
`G` projects into the caller's `L`-lowered support and grows `size` by at most `G * B`. The premise
`hs` keeps every state of the run within `M`, so replies may depend on the callee's state. -/
theorem Machine.runFrom_cost_bounds {α : Type} {m : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {b L B₀ G M : ℕ} (size : m.State → ℕ)
    (hstep : ∀ q s (y : J q × m.State), size s ≤ M → (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L ∧ size y.2 ≤ size s + G)
    (prog : ProbOracleComp J α) {B : ℕ} (hB₀ : B ≤ B₀)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) (s : m.State)
    (hs : size s + G * B ≤ M) (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧
      size x.2 ≤ size s + G * B := by
  induction hB generalizing s x with
  | pure _ _ =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact hx)
    exact ⟨by simp [OracleComp.support], Nat.le_add_right _ _⟩
  | liftBind op cont k _ ih =>
    rw [Machine.runFrom_bind, ProbOracleComp.lowerWith_bind] at hx
    supp_cases hx with ⟨y, hy, hx'⟩
    rw [ProbOracleComp.lowerWith_bind, OracleComp.support, OracleComp.mem_supportWith_bind_iff]
    cases op with
    | inl r =>
      rw [Machine.runFrom_query_inl, ProbOracleComp.lowerWith_map,
        ProbOracleComp.lowerWith_sample] at hy
      supp_cases hy with ⟨u, _, rfl⟩
      obtain ⟨hout, hsz⟩ := ih u hB₀ s hs x hx'
      exact ⟨⟨u, by simp [ProbOracleComp.lowerWith, ProbOracleComp.simulate], hout⟩, hsz⟩
    | inr q =>
      change y ∈ OracleComp.support
        (ProbOracleComp.lowerWith iI b (m.runFrom (ProbOracleComp.query q) s)) at hy
      rw [Machine.runFrom_query] at hy
      have hmul : G * k + G ≤ G * (k + iJ.requestCost (.inr q)) :=
        Nat.mul_le_mul_left G (Nat.add_le_add_left (Nat.le_add_left 1 _) k)
      obtain ⟨hr, hsy⟩ := hstep q s y ((Nat.le_add_right _ _).trans hs)
        ((Nat.le_add_left _ _).trans hB₀) hy
      obtain ⟨hout, hsz⟩ := ih y.1 ((Nat.le_add_right _ _).trans hB₀) y.2 (by omega) x hx'
      exact ⟨⟨y.1, iJ.mem_support_lowerWith_query q y.1 L hr, hout⟩, by omega⟩

/-- Every encoded reply that `M` exports, from any state, has length at most a polynomial in the
encoded parameter and the encoded request. This weakens `Machine.IsReplyBounded`, whose bound
ignores the request, and contains the request-linear bounds of
`Machine.IsPPTFamily.comp_of_linearReply_poly_cost`. -/
@[expose] def Machine.IsRequestReplyBounded (M : ℕ → Finset (Fin n) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E) : Prop :=
  ∃ bound : PPTParam n → List Bool → ℕ,
    PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => bound x.1 x.2) ∧
    ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State),
      ∀ x ∈ OracleComp.support
          (ProbOracleComp.lowerWith iI p.replyBound (((M p.secParam p.corrupted).handle q).run s)),
        (iE.reply q x.1).length ≤ bound p (iE.request q)

/-- A reply bound `cR * |q| + dR κ` with a `PolynomiallyBounded` offset is request-polynomial. -/
theorem Machine.IsRequestReplyBounded.of_linearReply {M : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E} (cR : ℕ) {dR : ℕ → ℕ}
    (hdR : PolynomiallyBounded dR)
    (hreply : ∀ (p : PPTParam n) q s (y : E q × (M p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((M p.secParam p.corrupted).handle q).run s)) →
      (iE.reply q y.1).length ≤ cR * (iE.request q).length + dR p.secParam) :
    Machine.IsRequestReplyBounded M iI iE := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hdR
  have hκ : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
  have hw := (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length
  have hκb := hκ.polyBounded
  exact ⟨fun p w => cR * (encBits w).length + c * (p.secParam + 1) ^ d,
    by growth_poly [hw, hκb],
    fun p q s y hy => (hreply p q s y hy).trans (Nat.add_le_add_left (hcd _) _)⟩

/-- A parameter-only reply bound is request-polynomial. -/
theorem Machine.IsReplyBounded.requestReplyBounded {M : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E} (h : Machine.IsReplyBounded M iI iE) :
    Machine.IsRequestReplyBounded M iI iE :=
  let ⟨bound, hpoly, hle⟩ := h
  ⟨fun p _ => bound p,
    hpoly.comp (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length, hle⟩

/-- Joint state growth of one activation of a request-cost-bounded caller `A` against a callee `D`
whose replies to requests of cost at most `B₀` fit in `L` bits. -/
private theorem comp_requestReply_preserve
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ) {G B₀ L : ℕ} (p : PPTParam n)
    (hG : ∀ q, (iJ.request q).length + 1 ≤ B₀ → d.growth p (iJ.request q) ≤ G)
    (hreply : ∀ q s (y : J q × (D p.secParam p.corrupted).State),
      (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) → (iJ.reply q y.1).length ≤ L)
    (req : iE.Channel × List Bool)
    (st : (A p.secParam p.corrupted).State × (D p.secParam p.corrupted).State)
    (hsends : OracleComp.IsCostBounded iJ.requestCost
      (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run st.1) B₀)
    (r : List Bool × List Bool)
    (hr : r ∈ OracleComp.support
      (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE (a.codec.comp d.codec) p req
        ((a.codec.comp d.codec p.secParam p.corrupted).enc st))) :
    r.2.length ≤ ((a.codec.comp d.codec p.secParam p.corrupted).enc st).length +
      (2 * a.growth (p.withCap L) req.2 + G * B₀) := by
  let cA := a.codec p.secParam p.corrupted
  let cD := d.codec p.secParam p.corrupted
  dsimp only [wordHandle] at hr
  rw [(a.codec.comp d.codec p.secParam p.corrupted).decode_enc st] at hr
  simp only [Machine.comp, StateT.run, ProbOracleComp.lowerWith_map, Functor.map_map] at hr
  supp_cases hr with ⟨⟨⟨rv, sa'⟩, sd'⟩, hv, rfl⟩
  obtain ⟨hout, hcallee⟩ := Machine.runFrom_cost_bounds (L := L) (B₀ := B₀) (G := G)
    (fun s => (cD.enc s).length) (fun j s z _ hj hz => ⟨hreply j s z hj hz,
      (d.preserve p (iJ.channel j, iJ.request j) s (iJ.reply j z.1, cD.enc z.2) (by
        rw [wordHandle_canonical]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)).trans
        (Nat.add_le_add_left (hG j hj) _)⟩)
    _ le_rfl hsends st.2 le_rfl ((rv, sa'), sd') hv
  have hcaller : (cA.enc sa').length ≤ (cA.enc st.1).length + a.growth (p.withCap L) req.2 :=
    a.preserve (p.withCap L) req st.1 (iE.reply (iE.decodeQuery req.1 req.2) rv, cA.enc sa') (by
      simpa only [wordHandle, WordCodec.decode_enc] using
        OracleComp.mem_supportWith_map_iff.mpr ⟨(rv, sa'), hout, rfl⟩)
  change (encProd cA.enc cD.enc (sa', sd')).length ≤
    (encProd cA.enc cD.enc (st.1, st.2)).length + _
  dsimp only at hcallee
  generalize G * B₀ = gb at hcallee ⊢
  enc_len

/-- Compose a strict-PPT caller `A` with a strict-PPT callee `D` whose replies are polynomial in the
parameter and the request, given a polynomially bounded per-activation request-cost budget on `A`.
This contains both `Machine.IsPPTFamily.comp_of_replyBounded_cost` and
`Machine.IsPPTFamily.comp_of_linearReply_poly_cost`. -/
theorem Machine.IsPPTFamily.comp_of_requestReply_cost
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (hA : Machine.IsPPTFamily A iJ iE) (hD : Machine.IsPPTFamily D iI iJ)
    (hDR : Machine.IsRequestReplyBounded D iI iJ) (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits x).length) (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State), OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  rcases hA, hD with ⟨⟨a⟩, ⟨d⟩⟩
  obtain ⟨bR, hbR, hreply⟩ := hDR
  obtain ⟨cR, dR, hR⟩ := hbR.exists_le
  obtain ⟨cB, dB, hB⟩ := hbudget.exists_le
  obtain ⟨cG, dG, hG⟩ := d.growth_poly.exists_le
  let poly (c e : ℕ) (p : PPTParam n) (B : ℕ) := c * (2 * (encPPTParam n p).length + B + 1) ^ e
  let B (x : PPTParam n × List Bool) := cB * ((encProd (encPPTParam n) encBits x).length + 1) ^ dB
  let L (x : PPTParam n × List Bool) := poly cR dR x.1 (B x)
  have hBpt : ComputableInPolyTime B (encProd (encPPTParam n) encBits) encUnary := by
    unfold B
    polytime
  have hLpt : ComputableInPolyTime L (encProd (encPPTParam n) encBits) encUnary := by
    unfold L poly
    realize_ppt
  have hfit (p : PPTParam n) (w : List Bool) (q : ιJ) (s : (D p.secParam p.corrupted).State)
      (y : J q × (D p.secParam p.corrupted).State) (hq : (iJ.request q).length + 1 ≤ B (p, w))
      (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s))) : (iJ.reply q y.1).length ≤ L (p, w) :=
    (hreply p q s y hy).trans (growth_le_of_request_le hR p hq)
  have hinner : ComputableInPolyTime (fun x : PPTParam n × List Bool => (x.1.withCap (L x), x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
    realize_ppt [PPTParam.withCap]
  have haG := a.growth_poly.comp hinner.polyBounded_length
  have hpL := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  have hBpb := hBpt.polyBounded
  have hcap : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => L (x.1, x.2.1.2))
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) encUnary :=
    hLpt.comp (g := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (x.1, x.2.1.2))
      (by realize_ppt [encHandlerCall])
  refine ⟨PPTCertificate.compOfReachable a d (fun x => L (x.1, x.2.1.2)) hcap ?_
    (fun p w => 2 * a.growth (p.withCap (L (p, w))) w + poly cG dG p (B (p, w)) * B (p, w))
    (by growth_poly [haG, hpL, hBpb]) fun p req st r hr => ?_⟩
  · rintro ⟨p, ⟨ch, w⟩, _⟩ _ o t
    exact repliesFitOn_of_cost (fun q s y hq hy => hfit p w q s y hq hy) o _
      ((sends p (ch, w) _).mono (hB (p, w))) _ t
  · exact comp_requestReply_preserve a d p (fun q hq => growth_le_of_request_le hG p hq)
      (fun q s y hq hy => hfit p req.2 q s y hq hy) req st
      ((sends p req st.1).mono (hB (p, req.2))) r hr

/-- Compose a strict-PPT caller `A` with a strict-PPT callee `D` whose encoded replies are bounded
by `cR * |q| + dR κ` independently of `D`'s state, for a `PolynomiallyBounded` offset
`dR : ℕ → ℕ`, given a polynomially bounded per-activation `WordInterface.requestCost` budget on
`A`. Request-linear specialization of `Machine.IsPPTFamily.comp_of_requestReply_cost`; unlike
`PPTCertificate.isPPT_comp_of_steady_cost`, `A`'s additive state growth may depend on
`PPTParam.replyBound`. -/
theorem Machine.IsPPTFamily.comp_of_linearReply_poly_cost
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (hA : Machine.IsPPTFamily A iJ iE) (hD : Machine.IsPPTFamily D iI iJ)
    (cR : ℕ) (dR : ℕ → ℕ) (hdR : PolynomiallyBounded dR)
    (hreply : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ cR * (iJ.request q).length + dR p.secParam)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE :=
  hA.comp_of_requestReply_cost hD (.of_linearReply cR hdR hreply) budget hbudget sends

/-- Compose a strict-PPT caller `A` with a strict-PPT callee `D` whose encoded replies are bounded
by `cR * |q| + dR` independently of `D`'s state, given a polynomially bounded per-activation
`WordInterface.requestCost` budget on `A`. Constant-offset specialization of
`Machine.IsPPTFamily.comp_of_linearReply_poly_cost`; unlike
`PPTCertificate.isPPT_comp_of_steady_cost`, `A`'s additive state growth may depend on
`PPTParam.replyBound`. -/
theorem Machine.IsPPTFamily.comp_of_linearReply_cost
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (hA : Machine.IsPPTFamily A iJ iE) (hD : Machine.IsPPTFamily D iI iJ)
    (cR dR : ℕ)
    (hreply : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ cR * (iJ.request q).length + dR)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE :=
  hA.comp_of_linearReply_poly_cost hD cR (fun _ => dR) (.const dR) hreply budget hbudget sends

end LinearReply

namespace AdversaryRequestCostBounded

/-- Composing a strict-PPT simulator `S` whose lowered encoded replies have length at most
`cR * |q| + dR κ` (independently of state, for a `PolynomiallyBounded` offset `dR : ℕ → ℕ`) with
any strict-PPT, `AdversaryRequestCostBounded` adversary `A` yields a strict-PPT adversary
`compSim S A`, without requiring `A` to be `SteadyAdversaryAdmissible`. -/
theorem isPPT_compSim_of_linearReply_poly {BackQ BackR NetQ NetR AdvQ AdvR : Type}
    {back : WordPort BackQ BackR} {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {S : Adversary n NetQ NetR BackQ BackR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hAcost : AdversaryRequestCostBounded net control A)
    (hA : A.IsPPT net control) (hS : S.IsPPT back net)
    (cR : ℕ) (dR : ℕ → ℕ) (hdR : PolynomiallyBounded dR)
    (hreply : ∀ (p : PPTParam n) (q : NetQ) (s : (S p.secParam p.corrupted).State)
      (y : NetR × (S p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net back) p.replyBound
        (((S p.secParam p.corrupted).handle q).run s)) →
      (net.reply y.1).length ≤ cR * (net.query q).length + dR p.secParam) :
    (compSim S A).IsPPT back control :=
  let ⟨budget, hbudget, hsends⟩ := hAcost
  hA.comp_of_linearReply_poly_cost hS cR dR hdR hreply budget hbudget fun p req s =>
    hsends p req.2 s

/-- Composing a strict-PPT simulator `S` whose encoded replies have length at most `cR * |q| + dR`
(independently of state) with any strict-PPT, `AdversaryRequestCostBounded` adversary `A` yields a
strict-PPT adversary `compSim S A`, without requiring `A` to be `SteadyAdversaryAdmissible`.
Constant-offset specialization of `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply_poly`.
-/
theorem isPPT_compSim_of_linearReply {BackQ BackR NetQ NetR AdvQ AdvR : Type}
    {back : WordPort BackQ BackR} {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {S : Adversary n NetQ NetR BackQ BackR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hAcost : AdversaryRequestCostBounded net control A)
    (hA : A.IsPPT net control) (hS : S.IsPPT back net)
    (cR dR : ℕ)
    (hreply : ∀ (κ : ℕ) (C : Finset (Fin n)) (q : NetQ) (s : (S κ C).State)
      (y : NetR × (S κ C).State),
      y ∈ OracleComp.support (((S κ C).handle q).run s) →
      (net.reply y.1).length ≤ cR * (net.query q).length + dR) :
    (compSim S A).IsPPT back control :=
  hAcost.isPPT_compSim_of_linearReply_poly hA hS cR (fun _ => dR) (.const dR)
    fun p q s y hy => hreply p.secParam p.corrupted q s y
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy)

/-- Replace a positive per-query cost with a uniform cap `K` on all queries fitting inside `B₀`. -/
private theorem isCostBounded_uniform_of_le {Q R α : Type} (net : WordPort Q R)
    (f : Q → ℕ) {B₀ K b : ℕ} (hf : ∀ q, (net.query q).length + 1 ≤ B₀ → f q ≤ K)
    {prog : ProbOracleComp (netSpec Q R) α} (hb : b ≤ B₀)
    (h : OracleComp.IsCostBounded (WordInterface.net net).requestCost prog b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) f) prog (K * b) := by
  induction prog generalizing b with
  | pure a => exact .pure a _
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    rw [OracleComp.IsCostBounded.liftBind_iff]
    cases op with
    | inl _ =>
      exact ⟨Nat.zero_le _, fun u => ih u hb (hcont u)⟩
    | inr q =>
      change (net.query q).length + 1 ≤ b at hle
      have hq : f q ≤ K := hf q (hle.trans hb)
      have hmul : K * (1 + (b - ((net.query q).length + 1))) ≤ K * b :=
        Nat.mul_le_mul_left K (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      refine ⟨?_, fun r =>
        (ih r ((Nat.sub_le _ _).trans hb) (hcont r)).mono ?_⟩
      · dsimp only [Sum.elim_inr, WordInterface.requestCost, WordInterface.net]
        omega
      · dsimp only [Sum.elim_inr, WordInterface.requestCost, WordInterface.net]
        omega

/-- `AdversaryRequestCostBounded` is closed under simulator composition `compSim S A`. -/
theorem compSim {BackQ BackR NetQ NetR AdvQ AdvR : Type}
    {back : WordPort BackQ BackR} {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {S : Adversary n NetQ NetR BackQ BackR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hS : AdversaryRequestCostBounded back net S)
    (hA : AdversaryRequestCostBounded net control A) :
    AdversaryRequestCostBounded back control (UC.compSim S A) := by
  obtain ⟨bS, hbS, hsS⟩ := hS
  obtain ⟨bA, hbA, hsA⟩ := hA
  obtain ⟨cS, dS, hmaj⟩ := hbS.exists_le
  let K (p : PPTParam n) (w : List Bool) : ℕ :=
    cS * (2 * (encPPTParam n p).length + bA p w + 2) ^ dS
  refine ⟨fun p w => K p w * bA p w, ?_, fun p req ⟨sA, sS⟩ => ?_⟩
  · have hpL := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
    dsimp only [K]
    growth_poly [hpL, hbA]
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret
        (cost := fun q => bS p (net.query q))
        (fun q s => by
          have hq := hsS p (net.query q) s
          rw [net.queryDecoder.decode_enc] at hq
          exact hq)
        (isCostBounded_uniform_of_le net (fun q => bS p (net.query q))
          (fun q hq => (hmaj (p, net.query q)).trans
            (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by enc_len) dS)))
          le_rfl (hsA p req sA))
        sS)

end AdversaryRequestCostBounded

/-- Every supported outcome of a lowered `StateT` functor map `f <$> m` comes from a supported
outcome of the lowered `m` with `f` applied to its return value and unchanged final state. -/
theorem mem_support_lowerWith_stateMap {ιI σ α β : Type} {I : ιI → Type}
    {iI : WordInterface I} {lim : ℕ} {f : α → β} {m : StateT σ (ProbOracleComp I) α}
    {s : σ} {y : β × σ}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI lim ((f <$> m).run s))) :
    ∃ z ∈ OracleComp.support (ProbOracleComp.lowerWith iI lim (m.run s)), (f z.1, z.2) = y := by
  rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
  obtain ⟨⟨a, s'⟩, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  exact ⟨(a, s'), hz, rfl⟩

/-- Every supported outcome of a lowered party-port query to `liftAdversary A` leaves `A`'s state
unchanged and returns a reply decoded from a word truncated at `limit` bits. -/
theorem mem_support_lowerWith_liftAdversary_inl {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (A : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR))
    (limit : ℕ) (pq : Fin n × In) (s : A.State) {y : Option Out × A.State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.exec party net) limit
      (((liftAdversary A).handle (.inl pq)).run s))) :
    ∃ w : List Bool, y = (party.replyDecoder.decode (List.take limit w), s) := by
  change y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.exec party net) limit
    (ProbOracleComp.query (Sum.inl pq) >>= fun r => pure (r, s))) at hy
  simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨r, hr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain ⟨u, hu, rfl⟩ :=
    (WordInterface.exec party net).exists_word_of_mem_support_lowerWith_query limit (.inl pq) hr
  refine ⟨u, ?_⟩
  rw [List.take_of_length_le hu]
  exact OracleComp.eq_of_mem_supportWith_pure hret

/-- `Computational.ReplyCap` for `liftAdversary A` from a reachable request-linear reply-length
bound `cR * |q| + dR` on `A` (under a state invariant `inv` holding on all supported initial states)
and a polynomial-time computable unary `WordInterface.requestCost` bound on `Z`. Forwarded party
replies are bounded via `WordInterface.exists_polyBounded_reply_take`, and `A` need not be strict
PPT. -/
theorem Computational.ReplyCap.liftAdversary_of_linearReply_inv
    {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (control : WordPort AdvQ AdvR)
    (A : Adversary n AdvQ AdvR NetQ NetR) (C : Finset (Fin n))
    (inv : ∀ κ, (A κ C).State → Prop) (cR dR : ℕ)
    (hinit : ∀ κ s, s ∈ (A κ C).init.eval.support → inv κ s)
    (hstep : ∀ κ b q s (y : AdvR × (A κ C).State), inv κ s →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net) b
        (((A κ C).handle q).run s)) →
      (control.reply y.1).length ≤ cR * (control.query q).length + dR ∧ inv κ y.2)
    (Z : Environment n In Out AdvQ AdvR) {B : ℕ × List Bool → ℕ}
    (hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary)
    (hZ : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec party control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ReplyCap (fun κ set => liftAdversary (A κ set))
      (WordInterface.exec party net) party control C Z := by
  obtain ⟨pBound, hpPoly, hpLe⟩ := (WordInterface.net party).exists_polyBounded_reply_take (n := n)
  obtain ⟨cP, dP, hcP⟩ := hpPoly.exists_le
  let L (e : EnvParam) : ℕ :=
    cP * ((encPPTParam n ⟨e.secParam, e.replyBound, C⟩).length + 1) ^ dP +
      (cR * B (e.secParam, e.aux) + dR)
  have _ : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin n))) := .const C
  refine ⟨L, by realize_ppt [L], fun e _ oracle sO s₀ hs₀ => ?_⟩
  refine repliesFitOn_of_cost_inv (m := liftAdversary (A e.secParam C)) (inv e.secParam)
    (fun q s y hs hq hy => ?_) oracle (Z e.secParam e.aux) (hZ e.secParam e.aux)
    s₀ (hinit e.secParam s₀ hs₀) sO
  rcases q with pq | nq
  · obtain ⟨w, rfl⟩ := mem_support_lowerWith_liftAdversary_inl party net
      (A e.secParam C) e.replyBound pq s hy
    exact ⟨((hpLe ⟨e.secParam, e.replyBound, C⟩ pq w).trans (hcP _)).trans
      (Nat.le_add_right _ _), hs⟩
  · have hy' := (support_lowerWith_liftRightProgram (WordInterface.net party)
      (WordInterface.net net) e.replyBound (((A e.secParam C).handle nq).run s)).subset hy
    obtain ⟨hlen, hs'⟩ := hstep e.secParam e.replyBound nq s y hs hy'
    have hq' : (control.query nq).length ≤ B (e.secParam, e.aux) := Nat.le_of_succ_le hq
    exact ⟨(hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left cR hq') dR)).trans
      (Nat.le_add_left _ _), hs'⟩

end Cslib.Crypto.Protocols.UC

end
