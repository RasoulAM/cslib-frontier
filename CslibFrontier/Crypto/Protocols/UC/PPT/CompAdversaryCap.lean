/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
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

* `Cslib.Crypto.Protocols.UC.queriesSatisfy_of_cost`: every external query of a
  `WordInterface.requestCost`-bounded program has encoded request length at most the budget.
* `Cslib.Crypto.Protocols.UC.repliesFitOn_of_queriesSatisfy_inv`: invariant-carrying `RepliesFitOn`
  induction along a `QueriesSatisfy` predicate.
* `Cslib.Crypto.Protocols.UC.queriesSatisfy_liftAdversary_of_inv`: invariant-carrying
  `QueriesSatisfy` transport through `liftAdversary`.
* `Cslib.Crypto.Protocols.UC.Machine.runFrom_queriesSatisfy_bounds`: `QueriesSatisfy` and
  invariant-preserving support projection through `Machine.runFrom`.
* `Cslib.Crypto.Protocols.UC.repliesFitOn_compSim_of_pot`: reachable reply bound for a composed
  machine from per-activation bounds on two arbitrary state potentials.
* `Cslib.Crypto.Protocols.UC.exists_net_step_bounds`: decoded query and state-length bounds
  extracted from a `PPTCertificate` between two network ports.
* `Cslib.Crypto.Protocols.UC.Computational.adversaryCap_compSim_of_cost`:
  `Computational.AdversaryCap` for `compSim D A`.
* `Cslib.Crypto.Protocols.UC.Computational.adversaryCap_compSim_of_inv`:
  `Computational.AdversaryCap` for `compSim D A` from a callee invariant and `QueriesSatisfy` caller
  bound (without `Adversary.IsPPT` on `D`, `AdversaryRequestCostBounded`, or steadiness).
* `Cslib.Crypto.Protocols.UC.Computational.execCap_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_exec_of_cost`: protocol-agnostic `Computational.ExecCap` and
  closed strict-PPT output law from `Protocol.IsPPT`, `Adversary.IsPPT`,
  `AdversaryRequestCostBounded`, and `HasPolyRequestCost` (no steadiness required).
* `Cslib.Crypto.Protocols.UC.Protocol.IsPPT.exists_step_poly_bounds`: step-indexed polynomial
  reply-length envelope for constant-depth traces of a corruption-routed strict-PPT protocol.
* `Cslib.Crypto.Protocols.UC.runWith_lowerWith_liftAdv_inl`: lowered oracle execution of
  `liftAdversary` on a direct party query over any party and network word ports.
* `Cslib.Crypto.Protocols.UC.Computational.adversaryCap_dummy`: unconditional
  `Computational.AdversaryCap` for `dummyAdversary` over arbitrary party and network word ports.
* `Cslib.Crypto.Protocols.UC.Machine.isReplyBounded_protocol_of_finite`: global constant
  `Machine.IsReplyBounded` bound for any `protocolSpec` machine family with finite party-output
  and network-reply types.

This is library infrastructure for this library's static-corruption, pull-based word-port UC model,
not a statement about interactive Turing machine UC. Removing the request-cost restrictions is
tracked in #5293 and #10521.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM

/-- Every external query of a `WordInterface.requestCost`-bounded program has encoded request
length at most the cost budget `B`. -/
theorem queriesSatisfy_of_cost {ι α : Type} {J : ι → Type} (iJ : WordInterface J)
    {prog : ProbOracleComp J α} {B : ℕ}
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) :
    prog.QueriesSatisfy fun q => (iJ.request q).length ≤ B := by
  induction hB with
  | pure _ _ => exact .pure _
  | liftBind op _ k _ ih =>
    refine OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨?_, fun u => (ih u).mono fun _ hq => hq.trans (Nat.le_add_right k _)⟩
    cases op with
    | inl _ => trivial
    | inr _ => exact Nat.le_of_succ_le (Nat.le_add_left _ k)

/-- Invariant-carrying `RepliesFitOn` induction along a `QueriesSatisfy` predicate `qPred`: if
every supported step from an `inv`-state on a `qPred`-query replies within `L` bits and preserves
`inv`, then every reachable reply along `prog` fits `L`. -/
theorem repliesFitOn_of_queriesSatisfy_inv {ιI ιJ α σ : Type}
    {I : ιI → Type} {J : ιJ → Type} {m : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {b L : ℕ}
    (o : iI.Channel × List Bool → StateT σ PMF (List Bool))
    (qPred : ιJ → Prop) (inv : m.State → Prop)
    (hstep : ∀ q s t (r : J q) (s' : m.State) (t' : σ), qPred q → inv s →
      ((r, s'), t') ∈ (ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) t).support →
      (iJ.reply q r).length ≤ L ∧ inv s')
    (prog : ProbOracleComp J α) (hprog : prog.QueriesSatisfy qPred)
    (s : m.State) (hs : inv s) (t : σ) :
    RepliesFitOn m iI iJ b L o prog s t := by
  induction prog generalizing s t with
  | pure a => exact .pure a s t
  | liftBind op _ ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    cases op with
    | inl _ => exact .coin fun u => ih u (hcont u) s hs t
    | inr q =>
      exact .query (fun ⟨⟨r, s'⟩, t'⟩ hx => (hstep q s t r s' t' hq hs hx).1)
        (fun ⟨⟨r, s'⟩, t'⟩ hx => ih r (hcont r) s' (hstep q s t r s' t' hq hs hx).2 t')

/-- Invariant-carrying `QueriesSatisfy` transport through `liftAdversary`: generalizes
`queriesSatisfy_liftAdversary_runFrom` to adversary handlers whose outgoing network queries satisfy
`outPred (.inr ·)` under a reachable state invariant `inv` and caller query predicate `qPred`. -/
theorem queriesSatisfy_liftAdversary_of_inv {n : ℕ} {In Out NQ NR Q R α : Type}
    (M : Machine (netSpec NQ NR) (netSpec Q R)) (inv : M.State → Prop)
    (qPred : (Fin n × In) ⊕ Q → Prop) (outPred : (Fin n × In) ⊕ NQ → Prop)
    (hparty : ∀ pq, qPred (.inl pq) → outPred (.inl pq))
    (hstep : ∀ qc s, qPred (.inr qc) → inv s →
      (((M.handle qc).run s).QueriesSatisfy fun nq => outPred (.inr nq)) ∧
      ∀ y ∈ OracleComp.support ((M.handle qc).run s), inv y.2)
    (prog : ProbOracleComp (execSpec n In Out Q R) α) (hprog : prog.QueriesSatisfy qPred)
    (s : M.State) (hs : inv s) :
    ((liftAdversary (n := n) (In := In) (Out := Out) M).runFrom prog s).QueriesSatisfy outPred := by
  classical
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    exact (Machine.runFrom_pure (liftAdversary (n := n) (In := In) (Out := Out) M) a s).symm ▸
      .pure _
  | query_bind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rw [PFunctor.FreeM.bind_eq_bind]
    let LA := liftAdversary (n := n) (In := In) (Out := Out) M
    let sL : LA.State := s
    change ProbOracleComp.QueriesSatisfy outPred (LA.runFrom (OracleComp.query q >>= cont) sL)
    rw [Machine.runFrom_bind LA (OracleComp.query q) cont sL]
    rcases q with m' | (pq | qc)
    · have hsmp : LA.runFrom (OracleComp.query (Sum.inl m')) sL =
          (fun a => (a, sL)) <$> ProbOracleComp.sample (.unifFin m') :=
        Machine.runFrom_sample LA (.unifFin m') sL
      rw [hsmp, bind_map_left]
      exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun u => ih u (hcont u) s hs
    · have hL : LA.runFrom (OracleComp.query (Sum.inr (.inl pq))) sL =
          (fun a => (a, sL)) <$> ProbOracleComp.query (Sum.inl pq) :=
        (Machine.runFrom_query LA (.inl pq) sL).trans (liftAdversary_handle_inl M pq s)
      rw [hL, bind_map_left]
      exact (ProbOracleComp.QueriesSatisfy.query (hparty pq hq)).bind fun u => ih u (hcont u) s hs
    · have hR : LA.runFrom (OracleComp.query (Sum.inr (.inr qc))) sL =
          Machine.liftRightProgram (partySpec n In Out) ((M.handle qc).run s) :=
        Machine.runFrom_query LA (.inr qc) sL
      rw [hR]
      obtain ⟨hqs, hinv⟩ := hstep qc s hq hs
      let cost : ℕ ⊕ (Fin n × In) ⊕ NQ → ℕ :=
        fun op => if Sum.elim (fun _ => True) outPred op then 0 else 1
      have hlift : (Machine.liftRightProgram (partySpec n In Out)
          ((M.handle qc).run s)).QueriesSatisfy outPred :=
        OracleComp.IsCostBounded.interpret (cost := fun op =>
            if Sum.elim (fun _ => True) (fun nq => outPred (.inr nq)) op then 0 else 1)
          (fun
            | .inl k => by
              simpa [OracleComp.sumHandler, cost] using
                OracleComp.IsCostBounded.query (cost := cost)
                  (spec := probOracleSpec (protocolSpec n In Out NQ NR)) (Sum.inl k)
            | .inr nq => by
              exact OracleComp.IsCostBounded.query (cost := cost)
                (spec := probOracleSpec (protocolSpec n In Out NQ NR)) (Sum.inr (.inr nq)))
          hqs
      refine OracleComp.IsCostBounded.bind_on_support hlift fun y hy => ih y.1 (hcont y.1) y.2 ?_
      simp only [Machine.liftRightProgram, OracleComp.support,
        OracleComp.supportWith_interpret] at hy
      exact hinv y (OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy)

/-- Running a `qPred`-satisfying caller program against a callee whose steps from `inv`-states on
`qPred`-queries reply within `L` bits and preserve `inv` stays inside the caller's `L`-lowered
support and preserves `inv` (library theorem, no cited result). -/
theorem Machine.runFrom_queriesSatisfy_bounds {ιI ιJ α : Type} {I : ιI → Type} {J : ιJ → Type}
    {m : Machine I J} {iI : WordInterface I} {iJ : WordInterface J} {b L : ℕ}
    (qPred : ιJ → Prop) (inv : m.State → Prop)
    (hstep : ∀ q s (y : J q × m.State), qPred q → inv s →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L ∧ inv y.2)
    (prog : ProbOracleComp J α) (hprog : prog.QueriesSatisfy qPred) (s : m.State) (hs : inv s)
    (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧ inv x.2 := by
  induction prog generalizing s x with
  | pure _ =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact hx)
    exact ⟨by simp [OracleComp.support], hs⟩
  | liftBind op cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    change x ∈ OracleComp.support
      (ProbOracleComp.lowerWith iI b (m.runFrom (OracleComp.query op >>= cont) s)) at hx
    rw [Machine.runFrom_bind, ProbOracleComp.lowerWith_bind] at hx
    supp_cases hx with ⟨y, hy, hx'⟩
    change x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L (OracleComp.query op >>= cont)) ∧
      inv x.2
    rw [ProbOracleComp.lowerWith_bind, OracleComp.support, OracleComp.mem_supportWith_bind_iff]
    cases op with
    | inl r =>
      rw [Machine.runFrom_query_inl, ProbOracleComp.lowerWith_map,
        ProbOracleComp.lowerWith_sample] at hy
      supp_cases hy with ⟨u, _, rfl⟩
      obtain ⟨hout, hs'⟩ := ih u (hcont u) s hs x hx'
      exact ⟨⟨u, by simp [ProbOracleComp.lowerWith, ProbOracleComp.simulate], hout⟩, hs'⟩
    | inr q =>
      change y ∈ OracleComp.support
        (ProbOracleComp.lowerWith iI b (m.runFrom (ProbOracleComp.query q) s)) at hy
      rw [Machine.runFrom_query] at hy
      obtain ⟨hr, hsy⟩ := hstep q s y hq hs hy
      obtain ⟨hout, hs'⟩ := ih y.1 (hcont y.1) y.2 hsy x hx'
      exact ⟨⟨y.1, iJ.mem_support_lowerWith_query q y.1 L hr, hout⟩, hs'⟩

private theorem repliesFitOn_of_cost_rem {ιI ιJ α σ : Type} {I : ιI → Type} {J : ιJ → Type}
    {m : Machine I J} {iI : WordInterface I} {iJ : WordInterface J} {b B L : ℕ}
    (o : iI.Channel × List Bool → StateT σ PMF (List Bool)) (inv : ℕ → m.State → Prop)
    (hstep : ∀ k q s t (r : J q) (s' : m.State) (t' : σ),
      k + ((iJ.request q).length + 1) ≤ B → inv (k + ((iJ.request q).length + 1)) s →
      ((r, s'), t') ∈ (ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) t).support →
      (iJ.reply q r).length ≤ L ∧ inv k s')
    {prog : ProbOracleComp J α} {k : ℕ} (hk : OracleComp.IsCostBounded iJ.requestCost prog k) :
    ∀ (s : m.State) (t : σ), k ≤ B → inv k s → RepliesFitOn m iI iJ b L o prog s t := by
  induction hk with
  | pure a _ => exact fun s t _ _ => .pure a s t
  | liftBind op _ k _ ih =>
    intro s t hkB hs
    cases op with
    | inl _ => exact .coin fun u => ih u s t hkB hs
    | inr q =>
      exact .query (fun ⟨⟨r, s'⟩, t'⟩ hx => (hstep k q s t r s' t' hkB hs hx).1)
        fun ⟨⟨r, s'⟩, t'⟩ hx => ih r s' t' (by omega) (hstep k q s t r s' t' hkB hs hx).2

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
theorem exists_net_step_bounds {n : ℕ} {QI RI QO RO : Type}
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

/-- Library theorem (no cited result): if a callee `D` preserves a state invariant `inv e` and
replies within a uniform polynomial-time unary cap `LD e` on every `qPred e`-query (without
requiring `D` to be strict PPT or `Machine.IsReplyBounded`), and a strict-PPT caller `A` emits only
`qPred e`-queries on control requests fitting `Z`'s `WordInterface.requestCost` budget `B` (without
requiring `AdversaryRequestCostBounded` or steadiness on `A`), then the untruncated replies of
`compSim D A` to `Z` are polynomially bounded. -/
theorem Computational.adversaryCap_compSim_of_inv {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
    (party : WordPort (Fin n × In) (Option Out))
    (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂) (control : WordPort Q R)
    {D : Adversary n NQ₁ NR₁ NQ₂ NR₂} {A : Adversary n Q R NQ₁ NR₁}
    (hA : A.IsPPT net₁ control) (C : Finset (Fin n)) (Z : Environment n In Out Q R)
    {B : ℕ × List Bool → ℕ} (hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary)
    (hZB : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec party control).requestCost (Z κ z) (B (κ, z)))
    (inv : ∀ e : EnvParam, (D e.secParam C).State → Prop) (qPred : EnvParam → NQ₁ → Prop)
    (LD : EnvParam → ℕ) (hLD : ComputableInPolyTime LD encEnvParam encUnary)
    (hinit : ∀ e (sD : (D e.secParam C).State), sD ∈ (D e.secParam C).init.eval.support → inv e sD)
    (hD : ∀ e q sD (y : NR₁ × (D e.secParam C).State), inv e sD → qPred e q →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂) e.replyBound
        (((D e.secParam C).handle q).run sD)) →
      (net₁.reply y.1).length ≤ LD e ∧ inv e y.2)
    (hAq : ∀ e q sA, (control.query q).length + 1 ≤ B (e.secParam, e.aux) →
      (((A e.secParam C).handle q).run sA).QueriesSatisfy (qPred e)) :
    Computational.AdversaryCap party net₂ control (compSim D A) C Z := by
  obtain ⟨certA⟩ := hA
  obtain ⟨cAI, dAI, cAH, dAH, cAG, dAG, hinitA, hstepA⟩ := exists_net_step_bounds certA
  obtain ⟨bP, hbP, hleP⟩ := (WordInterface.net party).exists_polyBounded_reply_take (n := n)
  obtain ⟨cP, dP, hcdP⟩ := hbP.exists_le
  have _ : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin n))) := .const C
  let KC := Nat.card (Finset (Fin n))
  let S0A (e : EnvParam) := gluePoly cAI dAI (2 * e.secParam + KC + 2)
  let GA (e : EnvParam) :=
    gluePoly cAG dAG (4 * e.secParam + 4 * LD e + 2 * KC + B (e.secParam, e.aux) + 6)
  let SmaxA (e : EnvParam) := S0A e + B (e.secParam, e.aux) * GA e
  let LA (e : EnvParam) := gluePoly cAH dAH
    (4 * e.secParam + 4 * LD e + 2 * KC + 2 * B (e.secParam, e.aux) + SmaxA e + 12)
  let LP (e : EnvParam) := cP * ((encPPTParam n ⟨e.secParam, e.replyBound, C⟩).length + 1) ^ dP
  let cap (e : EnvParam) := LP e + LA e
  refine ⟨cap, by realize_ppt [cap, LP, LA, SmaxA, GA, S0A, KC, gluePoly],
    fun e _ oracle sO ⟨sA0, sD0⟩ hs0 => ?_⟩
  supp_cases hs0 [liftAdversary, compSim, Machine.liftRight, Machine.comp,
    ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, hsD0, _, hsA0, hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  let invK (k : ℕ) (st : (A e.secParam C).State × (D e.secParam C).State) : Prop :=
    inv e st.2 ∧ ((certA.codec e.secParam C).enc st.1).length + k * GA e ≤ SmaxA e
  refine repliesFitOn_of_cost_rem (m := liftAdversary ((A e.secParam C).comp (D e.secParam C)))
    oracle (B := B (e.secParam, e.aux)) invK
    (fun k q st _ r s' _ hkB ⟨hsD, hsA⟩ hx => ?_) (hZB e.secParam e.aux) (sA0, sD0) sO le_rfl
    ⟨hinit e sD0 hsD0, Nat.add_le_add_right (hinitA e.secParam C sA0 hsA0) _⟩
  have hy := ProbOracleComp.mem_support_of_mem oracle hx
  rcases q with pq | q
  · obtain ⟨w, hw⟩ := mem_support_lowerWith_liftAdversary_inl party net₂
      ((A e.secParam C).comp (D e.secParam C)) e.replyBound pq st hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have hmul := Nat.mul_le_mul_right (GA e) (Nat.le_add_right k ((party.query pq).length + 1))
    exact ⟨((hleP ⟨e.secParam, e.replyBound, C⟩ pq w).trans (hcdP _)).trans (Nat.le_add_right _ _),
      hsD, le_trans (Nat.add_le_add_left hmul _) hsA⟩
  · have hm := (support_lowerWith_liftRightProgram (WordInterface.net party)
      (WordInterface.net net₂) e.replyBound
      ((((A e.secParam C).comp (D e.secParam C)).handle q).run st)).subset hy
    change (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂)
      e.replyBound (Equiv.prodAssoc _ _ _ <$>
        (D e.secParam C).runFrom (((A e.secParam C).handle q).run st.1) st.2)) at hm
    rw [ProbOracleComp.lowerWith_map] at hm
    obtain ⟨⟨⟨r0, sA1⟩, sD1⟩, hrun, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hm
    cases heq
    have hqB : k + ((control.query q).length + 1) ≤ B (e.secParam, e.aux) := hkB
    have hmul : k * GA e + GA e ≤ (k + ((control.query q).length + 1)) * GA e :=
      (Nat.succ_mul k (GA e)).symm ▸ Nat.mul_le_mul_right _ (by omega)
    obtain ⟨hyA, hsD1⟩ := Machine.runFrom_queriesSatisfy_bounds (iJ := .net net₁) (qPred e) (inv e)
      (fun q s y hq hs => hD e q s y hs hq) _ (hAq e q st.1 (by omega)) st.2 hsD _ hrun
    obtain ⟨hr, hAs⟩ := hstepA e.secParam (LD e) (B (e.secParam, e.aux)) (SmaxA e) C q st.1
      (r0, sA1) (by omega) (by omega) hyA
    have hsA' : ((certA.codec e.secParam C).enc st.1).length +
        (k + ((control.query q).length + 1)) * GA e ≤ SmaxA e := hsA
    have hAs' : ((certA.codec e.secParam C).enc sA1).length ≤
        ((certA.codec e.secParam C).enc st.1).length + GA e := hAs
    exact ⟨hr.trans (Nat.le_add_left _ _), hsD1,
      show ((certA.codec e.secParam C).enc sA1).length + k * GA e ≤ SmaxA e by omega⟩

/-- Library theorem (no cited result): any strict-PPT protocol `π` paired with any strict-PPT,
`AdversaryRequestCostBounded` adversary `A` and `HasPolyRequestCost` environment `Z` satisfies
`Computational.ExecCap`, without requiring `SteadyAdversaryAdmissible` or `Environment.IsPPT`.
Efficient corruption routing requires `hparty` (discharged for `WordPort.party input` by
`WordPort.computable_partyIndex`). -/
theorem Computational.execCap_of_cost {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {π : Protocol n In Out NetQ NetR} (hπ : π.IsPPT party net)
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum party net) control)
    (hA_cost : AdversaryRequestCostBounded (WordPort.sum party net) control A)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (hZ : HasPolyRequestCost party control Z) :
    Computational.ExecCap party net control π A C Z :=
  ⟨(hA.liftAdversary (party := party)).replyCapOn_of_cost C Z hZ,
    (hπ.corruptRouter hparty).replyCapOn_of_cost C (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary party (WordPort.sum party net) control hA_cost C Z hZ)⟩

/-- Library theorem (no cited result): the untruncated UC execution of any strict-PPT protocol `π`,
strict-PPT `AdversaryRequestCostBounded` adversary `A`, and strict-PPT `HasPolyRequestCost`
environment `Z` is uniform strict PPT in `(1^κ, z)` via `isPPT_exec_of_reachable` and
`Computational.execCap_of_cost`, without requiring `SteadyAdversaryAdmissible` or global reply
bounds. -/
theorem isPPT_exec_of_cost {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {π : Protocol n In Out NetQ NetR} (hπ : π.IsPPT party net)
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum party net) control)
    (hA_cost : AdversaryRequestCostBounded (WordPort.sum party net) control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR}
    (hZ : Z.IsPPT party control) (hZ_cost : HasPolyRequestCost party control Z) :
    IsPPT encBool (fun κ z => exec π A C Z κ z) :=
  let cap := Computational.execCap_of_cost party net control hparty hπ hA hA_cost C Z hZ_cost
  isPPT_exec_of_reachable hparty hπ hA hZ C cap.1 cap.2

/-- Library theorem (no cited result): every strict-PPT protocol `π` (with polytime party-index
decoding `hparty`) admits a step-indexed family of `Cslib.PolynomiallyBounded` reply-length bounds
`B k` along `Machine.closeEval` traces of `corruptRouter C (π κ C)` whose queries fit `2 * m + c0`
bits for `κ ≤ m`. -/
theorem Protocol.IsPPT.exists_step_poly_bounds {n : ℕ} {In Out NetQ NetR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {π : Protocol n In Out NetQ NetR} (hπ : π.IsPPT party net)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (c0 : ℕ) :
    let iE := WordInterface.protocol party (WordPort.sum party net)
    ∃ B : ℕ → ℕ → ℕ, (∀ k, Cslib.PolynomiallyBounded (B k)) ∧
      ∀ κ m C, κ ≤ m → ∃ P : ℕ → (π κ C).State → Prop,
        (∀ s ∈ (π κ C).init.eval.support, P 0 s) ∧
        ∀ j q s r s', P j s → (iE.request q).length ≤ 2 * m + c0 →
          (r, s') ∈ (Machine.closeEval (((UC.corruptRouter C (π κ C)).handle q).run s)).support →
          (iE.reply q r).length ≤ B (j + 1) m ∧ P (j + 1) s' := by
  let iE := WordInterface.protocol party (WordPort.sum party net)
  obtain ⟨cert⟩ := hπ.corruptRouter hparty
  obtain ⟨cI, dI, _, _, hinit⟩ := cert.init_length_le
  obtain ⟨cH, dH, cG, dG, _, _, _, _, hact⟩ := cert.exists_empty_handle_bounds
  let K := 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel + 8
  let step (m x : ℕ) := x + gluePoly cH dH (4 * m + K + 3 * x) + gluePoly cG dG (4 * m + K + 3 * x)
  let B (k m : ℕ) := (step m)^[k] (gluePoly cI dI (2 * m + K) + (2 * m + c0))
  have hpoly (k : ℕ) : Cslib.PolynomiallyBounded (B k) := by
    induction k with
    | zero =>
      dsimp only [B, Function.iterate_zero_apply, gluePoly]
      fun_prop
    | succ k ih =>
      simp only [B, Function.iterate_succ_apply', step, gluePoly] at ih ⊢
      fun_prop
  have hmono {m : ℕ} (j : ℕ) : 2 * m + c0 ≤ B j m := by
    induction j with
    | zero => exact Nat.le_add_left _ _
    | succ j ih =>
      rw [show B (j + 1) m = step m (B j m) from Function.iterate_succ_apply' ..]
      exact ih.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  refine ⟨B, hpoly, fun κ m C hκ => ⟨fun j s => ((cert.codec κ C).enc s).length ≤ B j m,
    fun s hs => ((hinit κ C s hs).trans (gluePoly_mono_right cI dI (by
      dsimp only [K]
      omega))).trans (Nat.le_add_right _ _), fun j q s r s' hs hq hy => ?_⟩⟩
  let o : WordInterface.empty.Channel × List Bool → StateT Unit PMF (List Bool) :=
    fun cw _ => cw.1.elim
  have hcl : ((r, s'), ()) ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith
      WordInterface.empty 0 (((UC.corruptRouter C (π κ C)).handle q).run s)) ()).support :=
    (runWith_lowerWith_empty 0 o _ ()).symm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, s'), hy, rfl⟩
  obtain ⟨hr, hg⟩ := hact ⟨κ, 0, C⟩ q s (r, s') (ProbOracleComp.mem_support_of_mem o hcl)
  have hm := hq.trans (hmono j)
  have h1 : 4 * κ + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
      2 * (iE.request q).length + ((cert.codec κ C).enc s).length + 8 ≤
      4 * m + K + 3 * B j m := by
    dsimp only [K, iE] at hm ⊢
    omega
  have h2 : 4 * κ + 2 * Nat.card (Finset (Fin n)) + (iE.request q).length + 6 ≤
      4 * m + K + 3 * B j m := by
    dsimp only [K, iE] at hm ⊢
    omega
  rw [show B (j + 1) m = step m (B j m) from Function.iterate_succ_apply' ..]
  exact ⟨(hr.trans (gluePoly_mono_right cH dH h1)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    (hg.trans (Nat.add_le_add_left (gluePoly_mono_right cG dG h2) _)).trans
      (Nat.add_le_add_right (hs.trans (Nat.le_add_right _ _)) _)⟩

/-- Lowered oracle execution of `liftAdversary` on a direct party query. -/
theorem runWith_lowerWith_liftAdv_inl {m : ℕ} {In Out NQ NR Q R State : Type}
    (party : WordPort (Fin m × In) (Option Out)) (net : WordPort NQ NR) (b : ℕ)
    (M : Machine (netSpec NQ NR) (netSpec Q R))
    (o : (Unit ⊕ Unit) × List Bool → StateT State PMF (List Bool))
    (pq : Fin m × In) (s : M.State) (sO : State) :
    ProbOracleComp.runWith o (ProbOracleComp.lowerWith (.exec party net) b
        (((liftAdversary (Out := Out) M).handle (.inl pq)).run s)) sO =
      (o (.inl (), party.query pq) sO).map fun x =>
        ((party.replyDecoder.decode (List.take b x.1), s), x.2) := by
  let iE := WordInterface.exec party net
  refine (congrArg (fun p => ProbOracleComp.runWith o (ProbOracleComp.lowerWith iE b p) sO)
    (liftAdversary_handle_inl (Out := Out) M pq s)).trans ?_
  refine (congrArg (fun p => ProbOracleComp.runWith o p sO)
    (ProbOracleComp.lowerWith_map iE b (fun a => (a, s)) _)).trans ?_
  refine (ProbOracleComp.runWith_map _ _ _ _).trans ?_
  refine (congrArg (PMF.map _) ((congrArg (ProbOracleComp.runWith o · sO)
    (ProbOracleComp.simulate_query _ _)).trans ((ProbOracleComp.runWith_map _ _ _ _).trans
      (congrArg (PMF.map _) ((ProbOracleComp.runWith_map _ _ _ _).trans
        (congrArg (PMF.map _) (ProbOracleComp.runWith_query _ _ _))))))).trans ?_
  simp only [PMF.map_comp]
  rfl

/-- Library theorem (no cited result): `dummyAdversary` satisfies `Computational.AdversaryCap`
unconditionally over arbitrary party and network word ports, static corruption sets `C`, and
environments `Z`. -/
theorem Computational.adversaryCap_dummy {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (C : Finset (Fin n)) (Z : Environment n In Out NQ NR) :
    Computational.AdversaryCap party net net (dummyAdversary n NQ NR) C Z := by
  refine Computational.ReplyCap.of_global Z C ?_
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id, execSpec, protocolSpec] using
    Machine.isReplyBounded_id (n := n) (WordInterface.exec party net)

/-- Library theorem (no cited result): any machine family exporting `protocolSpec n In Out NQ NR`
with finite party-output type `Out` and finite network-reply type `NR` is globally
`Machine.IsReplyBounded` (by a constant) over arbitrary party and network word ports. -/
theorem Machine.isReplyBounded_protocol_of_finite {n : ℕ} {ιI : Type} {I : ιI → Type}
    {In Out NQ NR : Type} [Finite Out] [Finite NR]
    (M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NQ NR))
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR) :
    Machine.IsReplyBounded M iI (WordInterface.protocol party net) := by
  obtain ⟨b₁, hb₁⟩ := (Set.finite_range fun x : Option Out => (party.reply x).length).bddAbove
  obtain ⟨b₂, hb₂⟩ := (Set.finite_range fun x : NR => (net.reply x).length).bddAbove
  refine ⟨fun _ => max b₁ b₂, PolyBounded.const _, fun _ q _ x _ => ?_⟩
  cases q with
  | inl _ => exact (hb₁ ⟨x.1, rfl⟩).trans (le_max_left _ _)
  | inr _ => exact (hb₂ ⟨x.1, rfl⟩).trans (le_max_right _ _)

/-- Transport `HasPolyRequestCost` through `absorbAdversary C Sim` by gating queries exceeding
`Z`'s per-instance cost budget `B`, when `Sim` starts at potential `0`, grows potential by at most
`(|query| + 1) * gF` per activation, and emits request cost at most `mStep b` on states of
potential at most `b * gF` and queries of length at most `b`. -/
theorem hasPolyRequestCost_absorb_of_growth {n : ℕ} {In Out NQ NR Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (ctrl : WordPort Q R) (Sim : Adversary n Q R NQ NR)
    (sz : ∀ κ C, (Sim κ C).State → ℕ)
    (hinit : ∀ κ C s, s ∈ (Sim κ C).init.eval.support → sz κ C s = 0)
    (gF : ℕ) (mStep : ℕ → ℕ) (hmStep : ComputableInPolyTime mStep encUnary encUnary)
    (hstep : ∀ b κ C q s, sz κ C s ≤ b * gF → (ctrl.query q).length ≤ b →
      OracleComp.IsCostBounded (WordInterface.net net).requestCost
        (((Sim κ C).handle q).run s) (mStep b) ∧
      ∀ y ∈ OracleComp.support (((Sim κ C).handle q).run s),
        sz κ C y.2 ≤ sz κ C s + ((ctrl.query q).length + 1) * gF)
    (C : Finset (Fin n)) {Z : Environment n In Out Q R} (hZ : HasPolyRequestCost party ctrl Z) :
    HasPolyRequestCost party net (absorbAdversary C Sim Z) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  refine ⟨fun p => B p * max 1 (mStep (B p)), by realize_ppt, fun κ z => ?_⟩
  let b := B (κ, z)
  let gate : Adversary n Q R NQ NR := fun κ' C' => ⟨(Sim κ' C').State, (Sim κ' C').init, fun q s =>
    if (ctrl.query q).length ≤ b then ((Sim κ' C').handle q).run s
    else pure (ctrl.replyDecoder.decode [], s)⟩
  let M₁ := liftAdversary (n := n) (In := In) (Out := Out) (gate κ C)
  let M₂ := liftAdversary (n := n) (In := In) (Out := Out) (Sim κ C)
  have hrun (s : (Sim κ C).State) : ∀ {α : Type} {prog : ProbOracleComp (execSpec n In Out Q R) α},
      prog.QueriesSatisfy (fun q => ((WordInterface.exec party ctrl).request q).length ≤ b) →
      M₁.runFrom prog s = M₂.runFrom prog s := by
    intro _ prog hp
    induction prog using ProbOracleComp.induction generalizing s with
    | pure _ => rfl
    | sample_bind k c ih =>
      have hs (M : Machine (protocolSpec n In Out NQ NR) (execSpec n In Out Q R)) (t : M.State) :=
        (M.runFrom_bind (ProbOracleComp.sample (ProbComp.unifFin k)) c t).trans
          ((congrArg (· >>= _) (M.runFrom_sample (ProbComp.unifFin k) t)).trans
            (bind_map_left _ _ _))
      exact (hs M₁ s).trans ((bind_congr fun a =>
        ih a s ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 a)).trans (hs M₂ s).symm)
    | query_bind q c ih =>
      obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
      have hhd : (M₁.handle q).run s = (M₂.handle q).run s := match q with
        | .inl _ => rfl
        | .inr _ => congrArg (Machine.liftRightProgram (partySpec n In Out)) (ite_eq_left hq)
      have hq' (M : Machine (protocolSpec n In Out NQ NR) (execSpec n In Out Q R)) (t : M.State) :=
        (M.runFrom_bind (ProbOracleComp.query q) c t).trans
          (congrArg (· >>= _) (M.runFrom_query q t))
      exact (hq' M₁ s).trans ((congrArg₂ Bind.bind hhd
        (funext fun y => ih y.1 y.2 (hc y.1))).trans (hq' M₂ s).symm)
  rw [show absorbAdversary C Sim Z κ z = absorbAdversary C gate Z κ z from (bind_congr fun st =>
    congrArg (Prod.fst <$> ·) (hrun st (queriesSatisfy_of_cost _ (hZB κ z)))).symm]
  refine isCostBounded_absorbAdversary_of_growth party net ctrl gate C Z κ z b gF (b * gF) (mStep b)
    (sz κ C) (fun st hst => hinit κ C st hst ▸ (Nat.zero_add _).le) (fun q st hst => ?_) (hZB κ z)
  by_cases hq : (ctrl.query q).length ≤ b
  · rw [show ((gate κ C).handle q).run st = _ from ite_eq_left hq]
    exact hstep b κ C q st hst hq
  · rw [show ((gate κ C).handle q).run st = _ from ite_eq_right hq]
    exact ⟨.pure _ _, fun _ hy => OracleComp.eq_of_mem_supportWith_pure hy ▸ Nat.le_add_right _ _⟩

end Cslib.Crypto.Protocols.UC

end
