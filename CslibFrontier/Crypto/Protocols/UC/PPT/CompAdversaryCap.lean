/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# `Computational.AdversaryCap` for composed simulators under request-cost bounds

`Computational.adversaryCap_compSim` bounds the replies of `compSim D A` when the simulator `D` has
a state-independent reply bound (`Machine.IsReplyBounded`). Simulators that buffer and later release
stored words have none. This module proves the cap from strict PPT of `D` and `A` together with
request-cost bounds on `A` (`AdversaryRequestCostBounded`) and on the environment
(`HasPolyRequestCost`).

The proof applies `repliesFitOn_compSim_of_pot` to the encoded state lengths of `D` and `A` along
the environment's `WordInterface.requestCost` budget. `PPTCertificate.init_length_le` bounds the
initial lengths, `PPTCertificate.exists_handle_activation_bounds` bounds each activation's reply
length and state growth, and `Machine.runFrom_cost_bounds` runs one activation of `A` against `D`.
Both state lengths therefore stay below a polynomial, which bounds every reply of `D` to `A` and of
`A` to the environment.

## Main results

* `Cslib.Crypto.Protocols.UC.repliesFitOn_compSim_of_pot`: reachable reply bound for a composed
  machine from per-activation bounds on two arbitrary state potentials.
* `Cslib.Crypto.Protocols.UC.Computational.adversaryCap_compSim_of_cost`:
  `Computational.AdversaryCap` for `compSim D A`.

This is library infrastructure for this library's static-corruption, pull-based word-port UC model,
not a statement about interactive Turing machine UC. Removing the request-cost restrictions is
tracked in #5293 and #10521.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM

/-- Potential-based reachable reply bound for a caller `A` composed with a callee `D` (library
theorem, no cited result). While `potD ≤ Smax_D`, each step of `D` on a request of cost at most `M`
replies within `L_D` bits and grows `potD` by at most `G_D`. While `potA ≤ Smax_A`, each activation
of `A` on a request of cost at most `B` makes calls of total cost at most `M`, replies within `cap`
bits, and grows `potA` by at most `G_A`. If direct party replies also fit `cap` and the initial
potentials leave room for a program of cost `k ≤ B`, then every reply along that program fits `cap`.
The potentials need not come from a `PPTCertificate`. -/
theorem repliesFitOn_compSim_of_pot {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R α σ : Type}
    (party : WordPort (Fin n × In) (Option Out))
    (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂) (control : WordPort Q R)
    (D : Machine (netSpec NQ₂ NR₂) (netSpec NQ₁ NR₁))
    (A : Machine (netSpec NQ₁ NR₁) (netSpec Q R))
    {b B M L_D G_D Smax_D G_A Smax_A cap : ℕ}
    (potD : D.State → ℕ) (potA : A.State → ℕ)
    (hparty : ∀ pq r, r ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
        (ProbOracleComp.query (Sum.inl pq))) → (party.reply r).length ≤ cap)
    (hD : ∀ q s (y : NR₁ × D.State), potD s ≤ Smax_D → (net₁.query q).length + 1 ≤ M →
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net net₂) b ((D.handle q).run s)) →
      (net₁.reply y.1).length ≤ L_D ∧ potD y.2 ≤ potD s + G_D)
    (hA : ∀ q s, potA s ≤ Smax_A → (control.query q).length + 1 ≤ B →
      OracleComp.IsCostBounded (WordInterface.net net₁).requestCost ((A.handle q).run s) M ∧
      ∀ y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net net₁) L_D ((A.handle q).run s)),
        (control.reply y.1).length ≤ cap ∧ potA y.2 ≤ potA s + G_A)
    (oracle : (WordInterface.exec party net₂).Channel × List Bool → StateT σ PMF (List Bool))
    {prog : ProbOracleComp (execSpec n In Out Q R) α} {k : ℕ}
    (hk : OracleComp.IsCostBounded (WordInterface.exec party control).requestCost prog k) :
    ∀ (sA : A.State) (sD : D.State) (sO : σ), k ≤ B →
      potD sD + k * (G_D * M) ≤ Smax_D → potA sA + k * G_A ≤ Smax_A →
      RepliesFitOn (liftAdversary (A.comp D)) (WordInterface.exec party net₂)
        (WordInterface.exec party control) b cap oracle prog (sA, sD) sO := by
  induction hk with
  | pure a _ => exact fun sA sD sO _ _ _ => .pure (m := liftAdversary (A.comp D)) a (sA, sD) sO
  | liftBind op cont k _ ih =>
    intro sA sD sO hkB hsD hsA
    rcases op with _ | (pq | q)
    · exact .coin fun u => ih u sA sD sO hkB hsD hsA
    · have hstep : ∀ r s' sO', ((r, s'), sO') ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
            (((liftAdversary (Out := Out) (A.comp D)).handle (.inl pq)).run (sA, sD))) sO).support →
          (party.reply r).length ≤ cap ∧ s' = (sA, sD) := fun r s' sO' hx => by
        have hm := Eq.mp (congrArg (fun c => (r, s') ∈ OracleComp.support c)
          ((congrArg (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b)
            (liftAdversary_handle_inl (Out := Out) (A.comp D) pq (sA, sD))).trans
            (ProbOracleComp.lowerWith_map (WordInterface.exec party net₂) b _ _)))
          (ProbOracleComp.mem_support_of_mem oracle hx)
        obtain ⟨r₀, hr, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hm
        obtain ⟨hr₀, hs₀⟩ := Prod.mk.inj heq
        exact ⟨hr₀ ▸ hparty pq r₀ hr, hs₀.symm⟩
      have hle : k ≤ k + ((party.query pq).length + 1) := Nat.le_add_right _ _
      refine .query (fun ⟨⟨r, s'⟩, sO'⟩ hx => (hstep r s' sO' hx).1)
        fun ⟨⟨r, s'⟩, sO'⟩ hx => ?_
      have hst : s' = (sA, sD) := (hstep r s' sO' hx).2
      subst hst
      exact ih r sA sD sO' (hle.trans hkB)
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _).trans hsD)
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _).trans hsA)
    · have hqB : k + ((control.query q).length + 1) ≤ B := hkB
      have hsD' : potD sD + (k + ((control.query q).length + 1)) * (G_D * M) ≤ Smax_D := hsD
      have hsA' : potA sA + (k + ((control.query q).length + 1)) * G_A ≤ Smax_A := hsA
      have hmD : k * (G_D * M) + G_D * M ≤ (k + ((control.query q).length + 1)) * (G_D * M) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hmA : k * G_A + G_A ≤ (k + ((control.query q).length + 1)) * G_A := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨hcostA, hbdA⟩ := hA q sA (by omega) (by omega)
      have hstep : ∀ r sA' sD' sO', ((r, (sA', sD')), sO') ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
            (((liftAdversary (Out := Out) (A.comp D)).handle (.inr q)).run (sA, sD))) sO).support →
          (control.reply r).length ≤ cap ∧
            potD sD' + k * (G_D * M) ≤ Smax_D ∧ potA sA' + k * G_A ≤ Smax_A := by
        intro r sA' sD' sO' hx
        have hm := (Set.ext_iff.mp (support_lowerWith_liftRightProgram (WordInterface.net party)
          (WordInterface.net net₂) b (((A.comp D).handle q).run (sA, sD))) (r, (sA', sD'))).mp
          (ProbOracleComp.mem_support_of_mem oracle hx)
        change (r, (sA', sD')) ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net net₂) b (Equiv.prodAssoc _ _ _ <$>
            D.runFrom ((A.handle q).run sA) sD)) at hm
        rw [ProbOracleComp.lowerWith_map] at hm
        obtain ⟨⟨⟨r₀, sA₀⟩, sD₀⟩, hy, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hm
        cases heq
        obtain ⟨hyA, hyD⟩ := Machine.runFrom_cost_bounds (iJ := .net net₁) potD hD _ le_rfl hcostA
          sD (by omega) ((r₀, sA₀), sD₀) hy
        obtain ⟨hr, hAs⟩ := hbdA (r₀, sA₀) hyA
        dsimp only at hyD hAs ⊢
        exact ⟨hr, by omega, by omega⟩
      exact .query (fun ⟨⟨r, sA', sD'⟩, sO'⟩ hx => (hstep r sA' sD' sO' hx).1)
        fun ⟨⟨r, sA', sD'⟩, sO'⟩ hx =>
          ih r sA' sD' sO' (by omega) (hstep r sA' sD' sO' hx).2.1 (hstep r sA' sD' sO' hx).2.2

/-- `PPTCertificate.init_length_le` and `PPTCertificate.exists_handle_activation_bounds` restated
for decoded queries and states of a machine family between two network ports. -/
private theorem exists_net_step_bounds {n : ℕ} {QI RI QO RO : Type}
    {netIn : WordPort QI RI} {netOut : WordPort QO RO} {M : Adversary n QO RO QI RI}
    (cert : PPTCertificate M (WordInterface.net netIn) (WordInterface.net netOut)) :
    ∃ cI dI cH dH cG dG : ℕ,
      (∀ κ C s, s ∈ (M κ C).init.eval.support →
        ((cert.codec κ C).enc s).length ≤
          gluePoly cI dI (2 * κ + Nat.card (Finset (Fin n)) + 2)) ∧
      ∀ (κ b Qmax Smax : ℕ) (C : Finset (Fin n)) (q : QO) (s : (M κ C).State)
        (y : RO × (M κ C).State),
        ((cert.codec κ C).enc s).length ≤ Smax →
        (netOut.query q).length + 1 ≤ Qmax →
        y ∈ OracleComp.support
          (ProbOracleComp.lowerWith (WordInterface.net netIn) b (((M κ C).handle q).run s)) →
        (netOut.reply y.1).length ≤ gluePoly cH dH
          (4 * κ + 4 * b + 2 * Nat.card (Finset (Fin n)) + 2 * Qmax + Smax + 12) ∧
        ((cert.codec κ C).enc y.2).length ≤ ((cert.codec κ C).enc s).length +
          gluePoly cG dG (4 * κ + 4 * b + 2 * Nat.card (Finset (Fin n)) + Qmax + 6) := by
  obtain ⟨cI, dI, _, _, hinit⟩ := cert.init_length_le
  obtain ⟨cH, dH, cG, dG, _, _, _, _, hact⟩ := cert.exists_handle_activation_bounds
  refine ⟨cI, dI, cH, dH, cG, dG, hinit, fun κ b Qmax Smax C q s y hs hq hy => ?_⟩
  let p : PPTParam n := ⟨κ, b, C⟩
  have hm : ((WordInterface.net netOut).reply q y.1, (cert.codec p.secParam p.corrupted).enc y.2) ∈
      OracleComp.support (wordHandle M (WordInterface.net netIn) (WordInterface.net netOut)
        cert.codec p ((WordInterface.net netOut).channel q, (WordInterface.net netOut).request q)
        ((cert.codec p.secParam p.corrupted).enc s)) := by
    rw [wordHandle_canonical]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩
  obtain ⟨-, -, hrep, hgr⟩ := hact p ((WordInterface.net netOut).channel q)
    ((WordInterface.net netOut).request q) ((cert.codec κ C).enc s)
  have hch : Nat.card (WordInterface.net netOut).Channel = 1 :=
    show Nat.card Unit = 1 from Nat.card_unique
  have hreq : ((WordInterface.net netOut).request q).length + 1 ≤ Qmax := hq
  refine ⟨(hrep _ hm).1.trans (gluePoly_mono_right cH dH ?_),
    (cert.preserve p ((WordInterface.net netOut).channel q, (WordInterface.net netOut).request q)
      s _ hm).trans (Nat.add_le_add_left (hgr.trans (gluePoly_mono_right cG dG ?_)) _)⟩ <;>
    dsimp only [p] <;> omega

/-- Library theorem (no cited result): if the simulator `D` and the adversary `A` are strict PPT,
`A` has polynomially bounded per-activation `WordInterface.requestCost`, and `Z` has polynomially
bounded total `WordInterface.requestCost`, then the untruncated replies of `compSim D A` to `Z` are
polynomially bounded. `A` need not be `SteadyAdversaryAdmissible` and, unlike in
`Computational.adversaryCap_compSim`, `D` need not be `Machine.IsReplyBounded`. -/
theorem Computational.adversaryCap_compSim_of_cost {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
    (party : WordPort (Fin n × In) (Option Out))
    (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂) (control : WordPort Q R)
    {D : Adversary n NQ₁ NR₁ NQ₂ NR₂} {A : Adversary n Q R NQ₁ NR₁}
    (hD : D.IsPPT net₂ net₁) (hA : A.IsPPT net₁ control)
    (hA_cost : AdversaryRequestCostBounded net₁ control A)
    (C : Finset (Fin n)) (Z : Environment n In Out Q R)
    (hZ : HasPolyRequestCost party control Z) :
    Computational.AdversaryCap party net₂ control (compSim D A) C Z := by
  obtain ⟨certD⟩ := hD
  obtain ⟨certA⟩ := hA
  obtain ⟨cDI, dDI, cDH, dDH, cDG, dDG, hinitD, hstepD⟩ := exists_net_step_bounds certD
  obtain ⟨cAI, dAI, cAH, dAH, cAG, dAG, hinitA, hstepA⟩ := exists_net_step_bounds certA
  obtain ⟨bP, hbP, hleP⟩ := (WordInterface.exec party net₂).exists_polyBounded_reply_take (n := n)
  obtain ⟨cP, dP, hcdP⟩ := hbP.exists_le
  obtain ⟨budget, hpoly, hsends⟩ := hA_cost
  obtain ⟨cM, dM, hcdM⟩ := hpoly.exists_le
  obtain ⟨B, hB, hZB⟩ := hZ
  let KC := Nat.card (Finset (Fin n))
  let M (e : EnvParam) := cM * (4 * e.secParam + (2 * KC + 6) + B (e.secParam, e.aux)) ^ dM
  let S0D (e : EnvParam) := gluePoly cDI dDI (2 * e.secParam + KC + 2)
  let GD (e : EnvParam) := gluePoly cDG dDG (4 * e.secParam + 4 * e.replyBound + 2 * KC + M e + 6)
  let SmaxD (e : EnvParam) := S0D e + B (e.secParam, e.aux) * (GD e * M e)
  let LD (e : EnvParam) :=
    gluePoly cDH dDH (4 * e.secParam + 4 * e.replyBound + 2 * KC + 2 * M e + SmaxD e + 12)
  let S0A (e : EnvParam) := gluePoly cAI dAI (2 * e.secParam + KC + 2)
  let GA (e : EnvParam) :=
    gluePoly cAG dAG (4 * e.secParam + 4 * LD e + 2 * KC + B (e.secParam, e.aux) + 6)
  let SmaxA (e : EnvParam) := S0A e + B (e.secParam, e.aux) * GA e
  let LA (e : EnvParam) := gluePoly cAH dAH
    (4 * e.secParam + 4 * LD e + 2 * KC + 2 * B (e.secParam, e.aux) + SmaxA e + 12)
  let LP (e : EnvParam) := cP * (2 * e.secParam + 2 * e.replyBound + KC + 3) ^ dP
  let cap (e : EnvParam) := max (LP e) (LA e)
  refine ⟨cap, by realize_ppt [cap, LP, LA, SmaxA, GA, S0A, LD, SmaxD, GD, S0D, M, KC, gluePoly],
    fun e _ oracle sO ⟨sA0, sD0⟩ hs0 => ?_⟩
  supp_cases hs0 [liftAdversary, compSim, Machine.liftRight, Machine.comp,
    ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, hsD0, _, hsA0, hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hcor : (encFinite (Finset (Fin n)) C).length < KC := length_encFinite_lt C
  refine repliesFitOn_compSim_of_pot party net₁ net₂ control (D e.secParam C) (A e.secParam C)
    (M := M e) (L_D := LD e) (G_D := GD e) (Smax_D := SmaxD e) (G_A := GA e) (Smax_A := SmaxA e)
    (fun s => ((certD.codec e.secParam C).enc s).length)
    (fun s => ((certA.codec e.secParam C).enc s).length)
    (fun pq r hr => ?_)
    (fun q s y hs hq hy => hstepD e.secParam e.replyBound (M e) (SmaxD e) C q s y hs hq hy)
    (fun q s hs hq => ⟨?_, fun y hy =>
      let ⟨hr, hg⟩ := hstepA e.secParam (LD e) (B (e.secParam, e.aux)) (SmaxA e) C q s y hs hq hy
      ⟨hr.trans (le_max_right _ _), hg⟩⟩)
    oracle (hZB e.secParam e.aux) sA0 sD0 sO le_rfl
    (Nat.add_le_add_right (hinitD e.secParam C sD0 hsD0) _)
    (Nat.add_le_add_right (hinitA e.secParam C sA0 hsA0) _)
  · obtain ⟨u, hu, rfl⟩ :=
      (WordInterface.exec party net₂).exists_word_of_mem_support_lowerWith_query e.replyBound _ hr
    have h1 := hleP ⟨e.secParam, e.replyBound, C⟩ (Sum.inl pq) u
    rw [List.take_of_length_le hu] at h1
    refine (h1.trans ((hcdP _).trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left ?_ dP)))).trans
      (le_max_left _ _)
    enc_len [encPPTParam_apply, encPPTParamFields]
  · have hst := hsends ⟨e.secParam, 0, C⟩ (control.query q) s
    rw [control.queryDecoder.decode_enc] at hst
    refine hst.mono ((hcdM (⟨e.secParam, 0, C⟩, control.query q)).trans
      (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left ?_ dM)))
    enc_len [encPPTParam_apply, encPPTParamFields]

end Cslib.Crypto.Protocols.UC

end
