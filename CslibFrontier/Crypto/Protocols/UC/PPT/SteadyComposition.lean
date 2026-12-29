/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.RealizePPT

/-!
# Steady strict-PPT callers compose with every strict-PPT callee

A *steady* caller has a `PPTCertificate` whose additive state growth ignores
`PPTParam.replyBound`, and the cost of its calls in one activation is at most a polynomial-time
function of the parameter and the request word. Such a caller composes with an arbitrary strict-PPT
callee: the output length of the callee's certified word handler already bounds its replies
polynomially in the parameter, the request, and the encoded callee state, so no separate reply
bound relative to the callee state is required.

## Main results

* `Cslib.Crypto.Protocols.UC.PPTCertificate.isPPT_comp_of_steady_cost`: a steady, cost-bounded
  caller composed with any certified callee is a strict-PPT family.
* `Cslib.Crypto.Protocols.UC.isCostBounded_liftSubNet`: lifting a subroutine-simulator program to
  the composed routed network at most triples its request cost.
* `Cslib.Crypto.Protocols.UC.isCostBounded_hybridWrap`: wrapping a cost-bounded hybrid machine
  through `hybridWrap` adds at most the encoded network query length on network activations.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.isPPT_compSim`: composing any
  strict-PPT simulator with any `SteadyAdversaryAdmissible` adversary is strict PPT.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.compSim`: `SteadyAdversaryAdmissible` is
  closed under composition.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.hybridSim`: `SteadyAdversaryAdmissible`
  is preserved when a subroutine simulator is lifted through `UC.hybridSim`.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.of_support_lowerWith_subset`: builds
  `SteadyAdversaryAdmissible` when truncating network replies to a polynomial-time bound `b₀ κ`
  loses no supported outcome of an activation.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.isPPT_execMachine`: a steady simulator
  against a strict-PPT protocol yields a strict-PPT closed ideal execution machine.

These are original library constructions for strict PPT in this library's word-port UC model, not
statements about interactive Turing machine UC. Removing the `SteadyAdversaryAdmissible`
restriction itself is tracked in #5293.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM

variable {n : ℕ}

/-- A strict-PPT certificate bounds the encoded reply of every supported activation by a fixed
polynomial in the security parameter, the reply bound, the request, and the encoded state. -/
private theorem PPTCertificate.exists_reply_poly {ιI ιJ : Type} {I : ιI → Type} {J : ιJ → Type}
    {D : ℕ → Finset (Fin n) → Machine I J} {iI : WordInterface I} {iJ : WordInterface J}
    (d : PPTCertificate D iI iJ) :
    ∃ c e : ℕ, ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ c * (p.secParam + p.replyBound + (iJ.request q).length +
        ((d.codec p.secParam p.corrupted).enc s).length + 1) ^ e := by
  obtain ⟨c, e, _, _, _, _, _, _, hact⟩ := d.exists_handle_activation_bounds
  let k := 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iJ.Channel + 9
  refine ⟨c * k ^ e, e, fun p q s y hy => ?_⟩
  have hreply := ((hact p (iJ.channel q) (iJ.request q)
    ((d.codec p.secParam p.corrupted).enc s)).2.2.1
      (iJ.reply q y.1, (d.codec p.secParam p.corrupted).enc y.2) (by
        unfold wordHandle
        rw [WordCodec.decode_enc, WordInterface.decodeQuery_request]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩)).1
  refine hreply.trans ?_
  rw [Nat.mul_assoc, ← Nat.mul_pow, gluePoly]
  refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ e)
  dsimp only [k]
  nlinarith

/-- A steady, cost-bounded caller composed with an arbitrary certified callee is a strict-PPT
family. Unlike `PPTCertificate.isPPT_comp_of_steady_of_reply_le`, no bound on the callee's replies
is assumed: it is read off the output length of the callee's certified word handler. -/
theorem PPTCertificate.isPPT_comp_of_steady_cost {ιI ιJ ιE : Type} {I : ιI → Type}
    {J : ιJ → Type} {E : ιE → Type} {A : ℕ → Finset (Fin n) → Machine J E}
    {D : ℕ → Finset (Fin n) → Machine I J} {iI : WordInterface I} {iJ : WordInterface J}
    {iE : WordInterface E} (a : PPTCertificate A iJ iE) (hD : Machine.IsPPTFamily D iI iJ)
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE :=
  let ⟨d⟩ := hD
  let ⟨c, e, hreply⟩ := d.exists_reply_poly
  a.isPPT_comp_of_steady_of_reply_poly d steady budget hbudget sends c e hreply

/-- Lifting a program of a subroutine simulator to the composed routed network at most triples its
request cost, since every call gains two tag bits. -/
theorem isCostBounded_liftSubNet {In Out NetQ NetR SubIn SubOut NQ NR α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    {prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α} {B : ℕ}
    (h : OracleComp.IsCostBounded (WordInterface.net sub).requestCost prog B) :
    OracleComp.IsCostBounded
      (WordInterface.net (WordPort.sum party (WordPort.sum raw sub))).requestCost
      (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) prog) (B * 3) := by
  refine (h.mul_of_le (cost' := Sum.elim (fun _ => 0) fun q => (sub.query q).length + 3)
    ?_).interpret ?_
  · rintro (_ | q)
    · exact Nat.zero_le _
    · change (sub.query q).length + 3 ≤ ((sub.query q).length + 1) * 3
      omega
  · rintro (k | q)
    · exact .query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-- Wrapping a hybrid machine `M` whose every activation has party-port request cost at most `B`
through `hybridWrap` adds at most the encoded length of the query under `WordPort.sum net subNet`
on network activations (and `0` on party activations). -/
theorem isCostBounded_hybridWrap {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (net : WordPort NetQ NetR) (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet : WordPort NQ NR)
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) {B : ℕ}
    (hB : ∀ q s, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun a => (subParty.query a).length + 1)
      ((M.handle q).run s) B)
    (q : (Fin n × In) ⊕ (NetQ ⊕ NQ)) (s : M.State) :
    OracleComp.IsCostBounded (WordInterface.protocol subParty subNet).requestCost
      (((hybridWrap (NQ := NQ) (NR := NR) M).handle q).run s)
      (B + q.elim (fun _ => 0) fun a => ((WordPort.sum net subNet).query a).length) := by
  rcases q with ix | u | sq
  · rw [hybridWrap_handle_inl]
    exact (isCostBounded_liftParty subNet (hB (.inl ix) s)).mono (Nat.le_add_right _ _)
  · rw [hybridWrap_handle_inr_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isCostBounded_liftParty subNet (hB (.inr u) s)).mono (Nat.le_add_right _ _))
  · rw [hybridWrap_handle_inr_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))

namespace SteadyAdversaryAdmissible

/-- Composing any strict-PPT simulator `S` with any `SteadyAdversaryAdmissible` adversary `A`
yields a strict-PPT adversary `compSim S A`. -/
theorem isPPT_compSim {NetQ NetR BackQ BackR AdvQ AdvR : Type} {net : WordPort NetQ NetR}
    {back : WordPort BackQ BackR} {control : WordPort AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR} (hA : SteadyAdversaryAdmissible net control A)
    {S : Adversary n NetQ NetR BackQ BackR} (hS : S.IsPPT back net) :
    (compSim S A).IsPPT back control :=
  let ⟨a, hsteady⟩ := hA.steady
  let ⟨budget, hbudget, hsends⟩ := hA.sends
  a.isPPT_comp_of_steady_cost hS hsteady budget hbudget fun p req s => hsends p req.2 s

/-- A budget `n ≤ N` for `cost` gives the budget `n * c` for a cost that is at most `c` times it on
the calls of cost at most `N`: no call of the program costs more than `n`. -/
private theorem isCostBounded_mul_of_le {ι α : Type} {spec : OracleSpec ι} {cost cost' : ι → ℕ}
    {prog : OracleComp spec α} {n N c : ℕ} (h : OracleComp.IsCostBounded cost prog n) (hn : n ≤ N)
    (hcost : ∀ q, cost q ≤ N → cost' q ≤ cost q * c) :
    OracleComp.IsCostBounded cost' prog (n * c) := by
  induction h with
  | pure a n => exact .pure a (n * c)
  | liftBind q cont n _ ih =>
    rw [Nat.add_mul]
    exact (OracleComp.IsCostBounded.liftBind q cont (n * c) fun a =>
      ih a ((Nat.le_add_right _ _).trans hn)).mono
        (Nat.add_le_add_left (hcost q ((Nat.le_add_left _ _).trans hn)) _)

/-- `SteadyAdversaryAdmissible` is closed under composition: running a steady adversary `A` on top
of a steady simulator `S` is again steady. The certificates and budgets are evaluated at reply bound
`0`, so neither the composite growth nor its request cost depends on the reply bound. -/
theorem compSim {NetQ NetR BackQ BackR AdvQ AdvR : Type} {net : WordPort NetQ NetR}
    {back : WordPort BackQ BackR} {control : WordPort AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR} (hA : SteadyAdversaryAdmissible net control A)
    {S : Adversary n NetQ NetR BackQ BackR} (hS : SteadyAdversaryAdmissible back net S) :
    SteadyAdversaryAdmissible back control (UC.compSim S A) := by
  obtain ⟨⟨a, ha⟩, bA, hbA, sendsA⟩ := hA
  obtain ⟨⟨d, hd⟩, bS, hbS, sendsS⟩ := hS
  let p₀ (p : PPTParam n) : PPTParam n := ⟨p.secParam, 0, p.corrupted⟩
  have hp₀ : ComputableInPolyTime p₀ (encPPTParam n) (encPPTParam n) := by
    unfold p₀
    realize_ppt
  let budget (p : PPTParam n) (w : List Bool) : ℕ := bA (p₀ p) w
  have hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary :=
    hbA.comp ((hp₀.comp (.fst _ _)).prod (.snd _ _))
  obtain ⟨cG, eG, hG⟩ := d.growth_poly.exists_le
  obtain ⟨cS, eS, hSb⟩ := hbS.polyBounded.exists_le
  let bound (c e : ℕ) (p : PPTParam n) (w : List Bool) : ℕ :=
    c * (2 * (encPPTParam n (p₀ p)).length + budget p w + 1) ^ e
  have hbound (c e : ℕ) : ComputableInPolyTime (fun x : PPTParam n × List Bool => bound c e x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    unfold bound
    realize_ppt
  obtain ⟨c, e, hreply⟩ := d.exists_reply_poly
  obtain ⟨cert, hcert⟩ := a.exists_comp_of_steady_of_reply_poly d ha budget (bound cG eG) hbudget
    (hbound cG eG) (fun p req s => sendsA (p₀ p) req.2 s)
    (fun p w q hq => (hd (p₀ p) p.replyBound _).trans (growth_le_of_request_le hG (p₀ p) hq))
    c e hreply
  refine ⟨⟨cert, fun p b w => ?_⟩, fun p w => budget p w * bound cS eS p w, by realize_ppt,
    fun p w s => (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_⟩
  · rw [hcert, hcert]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (ha p b w)) _
  · refine ProbOracleComp.IsCostBounded.run_interpret
      (cost := fun q => bS (p₀ p) (net.query q)) (fun q t => ?_)
      (isCostBounded_mul_of_le (sendsA (p₀ p) w s.1) le_rfl fun q hq => ?_) s.2
    · have h := sendsS (p₀ p) (net.query q) t
      rw [net.queryDecoder.decode_enc] at h
      exact h
    · rcases q with _ | q
      · exact Nat.zero_le _
      · exact (growth_le_of_request_le hSb (p₀ p) hq).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- `SteadyAdversaryAdmissible` is preserved when a subroutine simulator `S` is lifted through
`UC.hybridSim` to the composed routed network port, whatever the outer party and network ports. -/
theorem hybridSim {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : SteadyAdversaryAdmissible (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) S) :
    SteadyAdversaryAdmissible
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂)))
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁)))
      (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) := by
  obtain ⟨⟨cert, hsteady⟩, budget, hbudget, hsends⟩ := hS
  let ctrl := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))
  refine ⟨⟨cert.hybridSim party raw sub subNet₁ subNet₂, fun p b w =>
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    hsteady ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ (b + c₀) w.tail.tail⟩,
    fun p w => budget p w.tail.tail * 3 + ((ctrl.query (ctrl.queryDecoder.decode w)).length + 1),
    ?_, fun p w s => ?_⟩
  · have hq := ctrl.queryDecoder.computableInPolyTime.encoding_comp
    have hb : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2.tail.tail)
        (encProd (encPPTParam n) encBits) encUnary :=
      hbudget.comp (g := fun x : PPTParam n × List Bool => (x.1, x.2.tail.tail)) (by realize_ppt)
    realize_ppt
  · rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
    case cons.true.cons.true =>
      exact (isCostBounded_liftSubNet party raw (WordPort.sum sub subNet₂)
        ((hsends p u s).bind fun _ => .pure _ 0)).mono (Nat.le_add_right _ _)
    all_goals
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind
        fun _ => .pure _ 0).mono (Nat.le_add_left _ _)

/-- A strict-PPT adversary of polynomial request cost is steady when truncating every network reply
to a polynomial-time computable bound `b₀ κ` of bits loses no supported outcome of an activation. -/
theorem of_support_lowerWith_subset {NetQ NetR AdvQ AdvR : Type}
    {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR} (hA : A.IsPPT net control) {b₀ : ℕ → ℕ}
    (hb₀ : ComputableInPolyTime b₀ encUnary encUnary)
    (hst : ∀ κ C q s b,
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net) b
        (((A κ C).handle q).run s)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net) (b₀ κ)
        (((A κ C).handle q).run s)))
    {budget : PPTParam n → List Bool → ℕ}
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) req s, OracleComp.IsCostBounded (WordInterface.net net).requestCost
      (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req)).run s)
        (budget p req)) :
    SteadyAdversaryAdmissible net control A := by
  obtain ⟨a⟩ := hA
  let cut (p : PPTParam n) : PPTParam n := ⟨p.secParam, b₀ p.secParam, p.corrupted⟩
  have hcut : ComputableInPolyTime (fun x : PPTParam n × List Bool => (cut x.1, x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt [cut]
  refine ⟨⟨{ a with
    growth := fun p w => a.growth (cut p) w
    growth_poly := a.growth_poly.comp hcut.polyBounded_length
    preserve := fun p req s res hres => a.preserve (cut p) req s res ?_ }, fun _ _ _ => le_rfl⟩,
    budget, hbudget, sends⟩
  dsimp only [wordHandle] at hres ⊢
  rw [OracleComp.mem_supportWith_map_iff] at hres ⊢
  exact hres.imp fun y ⟨hy, he⟩ => ⟨hst _ _ _ _ _ hy, he⟩

/-- A steady simulator against a strict-PPT protocol gives a strict-PPT closed ideal session. -/
theorem isPPT_execMachine {In Out NetQ NetR AdvQ AdvR : Type}
    {φ : Protocol n In Out NetQ NetR} {S : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hS : SteadyAdversaryAdmissible (WordPort.sum party net) adv S) (hφ : φ.IsPPT party net) :
    Machine.IsPPTFamily (execMachine φ S) WordInterface.empty (WordInterface.exec party adv) := by
  obtain ⟨⟨a, ha⟩, budget, hbudget, sends⟩ := hS
  have hq := party.queryDecoder.computableInPolyTime.encoding_comp
  refine (a.liftAdversary party).isPPT_comp_of_steady_cost (hφ.corruptRouter hparty) ha
    (fun p w => budget p w + ((party.query (party.queryDecoder.decode w)).length + 1))
    (by realize_ppt) fun p req s => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact ((OracleComp.isCostBounded_run_lift _).mpr
      (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)))
      (cost := (WordInterface.protocol party (party.sum net)).requestCost)
        (.inr (.inl (party.queryDecoder.decode w))))).mono (Nat.le_add_left _ _)
  · exact (isCostBounded_liftRightProgram (WordInterface.net party) _ (sends p w s)).mono
      (Nat.le_add_right _ _)

end SteadyAdversaryAdmissible

end Cslib.Crypto.Protocols.UC
