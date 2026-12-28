/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT composition with linear-reply callees and request-cost closure

When a strict-PPT callee's encoded replies are bounded linearly in the encoded request length
(independently of the callee's stored state), any strict-PPT caller with a polynomially bounded
per-activation `WordInterface.requestCost` budget composes with it into a strict-PPT family, without
requiring the caller's additive state growth to ignore `PPTParam.replyBound`. A computable unary
polynomial majorizing the caller's request-cost budget caps every internal request length and
therefore yields a state-independent internal reply cap for `PPTCertificate.compOfReachable`.

This generalizes `Machine.IsPPTFamily.comp_of_replyBounded_cost` from parameter-only reply bounds
to request-linear reply bounds (such as stateful word-state simulators whose replies echo
query-derived payloads). It also records closure of `AdversaryRequestCostBounded` under `compSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.repliesFitOn_of_cost`: every reachable reply along a
  `WordInterface.requestCost`-bounded program fits `L` when every query of cost at most `B` receives
  a reply of length at most `L`.
* `Cslib.Crypto.Protocols.UC.Machine.runFrom_cost_bounds`: a `WordInterface.requestCost`-bounded
  program run against a callee with a bounded state-size potential stays inside the caller's lowered
  support and grows the potential at most linearly in its budget.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.comp_of_linearReply_cost`: composes a strict-PPT
  caller carrying a `PolyBounded` per-activation request-cost budget with a strict-PPT callee whose
  replies have length at most `cR * |q| + dR`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.isPPT_compSim_of_linearReply`: adversary
  specialization yielding `(compSim S A).IsPPT` without a steadiness assumption on `A`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.compSim`: closure of
  `AdversaryRequestCostBounded` under `compSim`.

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
    RepliesFitOn m iI iJ b L o prog s t := by
  induction prog generalizing s t with
  | pure a => exact .pure a s t
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
    cases op with
    | inl _ => exact .coin fun u => ih u (hcont u) s t
    | inr q =>
      exact .query
        (fun x hx => hrep q s x.1 hle (ProbOracleComp.mem_support_of_mem o hx))
        (fun x _ => ih x.1.1 ((hcont x.1.1).mono (Nat.sub_le _ _)) x.1.2 x.2)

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

/-- Single-activation paired-state growth bound for `comp_of_linearReply_cost`. -/
private theorem comp_linearReply_preserve
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ)
    {cG dG cR dR B₀ : ℕ}
    (hG : ∀ x : PPTParam n × List Bool,
      d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam n) encBits x).length + 1) ^ dG)
    (hreply : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ cR * (iJ.request q).length + dR)
    (p : PPTParam n) (req : iE.Channel × List Bool)
    (st : (A p.secParam p.corrupted).State × (D p.secParam p.corrupted).State)
    (hsends : OracleComp.IsCostBounded iJ.requestCost
      (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run st.1) B₀)
    (r : List Bool × List Bool)
    (hr : r ∈ OracleComp.support
      (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE (a.codec.comp d.codec) p req
        ((a.codec.comp d.codec p.secParam p.corrupted).enc st))) :
    let L := cR * B₀ + dR
    let G := cG * (2 * (encPPTParam n p).length + B₀ + 2) ^ dG
    r.2.length ≤ ((a.codec.comp d.codec p.secParam p.corrupted).enc st).length +
      (2 * a.growth (p.withCap L) req.2 + G * B₀) := by
  intro L G
  let cA := a.codec p.secParam p.corrupted
  let cD := d.codec p.secParam p.corrupted
  dsimp only [wordHandle] at hr
  rw [(a.codec.comp d.codec p.secParam p.corrupted).decode_enc st] at hr
  simp only [Machine.comp, StateT.run, ProbOracleComp.lowerWith_map, Functor.map_map] at hr
  supp_cases hr with ⟨⟨⟨rv, sa'⟩, sd'⟩, hv, rfl⟩
  obtain ⟨hout, hcallee⟩ := Machine.runFrom_cost_bounds (L := L) (B₀ := B₀) (G := G)
    (fun s => (cD.enc s).length) (fun j s z _ hj hz =>
      ⟨(hreply p j s z hz).trans (Nat.add_le_add_right (Nat.mul_le_mul_left cR (by omega)) dR),
        (d.preserve p (iJ.channel j, iJ.request j) s (iJ.reply j z.1, cD.enc z.2) (by
          dsimp only [wordHandle]
          rw [WordCodec.decode_enc, WordInterface.decodeQuery_request]
          exact OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)).trans
          (Nat.add_le_add_left ((hG (p, iJ.request j)).trans
            (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by enc_len) dG))) _)⟩)
    _ le_rfl hsends st.2 le_rfl ((rv, sa'), sd') hv
  have hcaller : (cA.enc sa').length ≤ (cA.enc st.1).length + a.growth (p.withCap L) req.2 :=
    a.preserve (p.withCap L) req st.1
      (iE.reply (iE.decodeQuery req.1 req.2) rv, cA.enc sa') (by
        simpa only [wordHandle, WordCodec.decode_enc] using
          OracleComp.mem_supportWith_map_iff.mpr ⟨(rv, sa'), hout, rfl⟩)
  change (encProd cA.enc cD.enc (sa', sd')).length ≤
    (encProd cA.enc cD.enc (st.1, st.2)).length + _
  dsimp only at hcallee
  generalize G * B₀ = gb at hcallee ⊢
  enc_len

/-- Compose a strict-PPT caller `A` with a strict-PPT callee `D` whose encoded replies are bounded
by `cR * |q| + dR` independently of `D`'s state, given a polynomially bounded per-activation
`WordInterface.requestCost` budget on `A`. Unlike `PPTCertificate.isPPT_comp_of_steady_cost`, `A`'s
additive state growth may depend on `PPTParam.replyBound`. -/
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
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  rcases hA, hD with ⟨⟨a⟩, ⟨d⟩⟩
  obtain ⟨cB, dB, hBmaj⟩ := hbudget.exists_le
  obtain ⟨cG, dG, hG⟩ := d.growth_poly.exists_le
  have hpoly : ∀ (enc : PPTParam n × List Bool ↪ List Bool),
      ComputableInPolyTime (fun x => cB * ((enc x).length + 1) ^ dB) enc encUnary :=
    fun _ => by polytime
  obtain ⟨B, hBpt, hB⟩ : ∃ B : PPTParam n × List Bool → ℕ,
      ComputableInPolyTime B (encProd (encPPTParam n) encBits) encUnary ∧
      ∀ x, budget x.1 x.2 ≤ B x :=
    ⟨_, hpoly _, hBmaj⟩
  obtain ⟨L, hLpt, hL⟩ : ∃ L : PPTParam n × List Bool → ℕ,
      ComputableInPolyTime L (encProd (encPPTParam n) encBits) encUnary ∧
      ∀ x, L x = cR * B x + dR :=
    ⟨fun x => cR * B x + dR, by realize_ppt, fun _ => rfl⟩
  have hinner : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (x.1.withCap (L x), x.2))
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
    (fun p w => 2 * a.growth (p.withCap (L (p, w))) w +
      cG * (2 * (encPPTParam n p).length + B (p, w) + 2) ^ dG * B (p, w))
    (by growth_poly [haG, hpL, hBpb]) fun p req st r hr => ?_⟩
  · rintro ⟨p, ⟨ch, w⟩, _⟩ _ o t
    exact repliesFitOn_of_cost (fun q s y hq hy => (hreply p q s y hy).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_left cR (Nat.le_of_succ_le hq)) dR).trans_eq
        (hL (p, w)).symm))
      o _ ((sends p (ch, w) _).mono (hB (p, w))) _ t
  · simpa only [← hL (p, req.2)] using
      comp_linearReply_preserve a d hG hreply p req st
        ((sends p req st.1).mono (hB (p, req.2))) r hr

end LinearReply

namespace AdversaryRequestCostBounded

/-- Composing a strict-PPT simulator `S` whose encoded replies have length at most `cR * |q| + dR`
(independently of state) with any strict-PPT, `AdversaryRequestCostBounded` adversary `A` yields a
strict-PPT adversary `compSim S A`, without requiring `A` to be `SteadyAdversaryAdmissible`. -/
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
  let ⟨budget, hbudget, hsends⟩ := hAcost
  hA.comp_of_linearReply_cost hS cR dR
    (fun p q s y hy => hreply p.secParam p.corrupted q s y
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy))
    budget hbudget fun p req s => hsends p req.2 s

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

end Cslib.Crypto.Protocols.UC

end
