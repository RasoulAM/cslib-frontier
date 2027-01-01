/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Broadcast.Hexagon
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility of 3-Party UC Byzantine Broadcast (Pease-Shostak-Lamport / FLM)

This module proves the Pease-Shostak-Lamport (1980) and Fischer-Lynch-Merritt (1986)
impossibility of 3-party single-sender Byzantine broadcast tolerating 1 corrupted party
(`n = 3, t = 1`) in the plain model (pairwise private authenticated point-to-point synchronous
channels, no PKI, CRS, or shared setup), targeting the ideal broadcast functionality
`fbc 3 0 Bool` of `CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`.

## Proof summary

Building on the protocol model, 6-node hexagon ring `hexExec pi k`, and exact real-world coupling
`eval_exec_real_bcastEnvs` of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/Broadcast/Hexagon.lean`:

1. **Ideal-world zero-acceptance laws (`eval_exec_fbc_bcastEnvs`):** against `fbc 3 0 Bool`, for
   **every** triple of simulators `S0, S1, S2` (even computationally and query-unbounded, and even
   environment-dependent), agreement (`C = {0}`) and honest-sender validity (`C = {1}, {2}`) of
   `fbc` force `bcastAgr0Env pi`, `bcastVal1Env pi`, and `bcastVal2Env pi` to output `false` with
   probability `1`.
2. **Exact quantitative trade-off (`hexTerm_add_le_one_add_advantage`):** combining the three
   real-world marginals on the single probability space `hexExec pi k` yields the tight
   unconditional inequality
   `pi.hexTermOne k + pi.hexTermTwo k <= 1 + adv0 + adv1 + adv2`.
3. **Concrete and asymptotic UC impossibility:**
   - `hexTerm_add_le_of_indistinguishableWithin`: concrete `Game.IndistinguishableWithin` lower
     bound at `C = {0}, {1}, {2}` under pointwise total-call budget `bcastCallBudget`.
   - `not_emulatesDummyWithin_fbc` and `not_realizesWithin_fbc`: concrete impossibility of
     `EmulatesDummyWithin` and `RealizesWithin` whenever `1 + 3 * eps < hexTermOne + hexTermTwo`.
   - `not_realizes_fbc` and `not_realizes_fbc_of_terminating`: asymptotic impossibility of
     `Realizes pi.toProtocol (fbc 3 0 Bool)` for any nontrivial-termination or terminating
     plain-model protocol with polynomial round count and sampling budgets.

## Model and scope

- Protocols in `PlainBroadcastProtocol` execute a fixed finite number `pi.rounds k` of synchronous
  lock-step rounds over pairwise private authenticated point-to-point channels with no PKI, CRS,
  or external setup.
- All three attack environments have total-call budget `bcastCallBudget` independent of any
  simulator budget; the concrete trade-offs hold even for unbounded, environment-dependent
  simulators `S0, S1, S2`.
- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are this library's call-bounded
  statistical UC security notions (`CslibFrontier/Crypto/Protocols/UC/Emulation.lean`), where
  budgets bound oracle calls and private samples rather than Turing-machine running time.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fbc_bcastEnvs`: exact ideal-world `PMF.pure false` laws
  against `fbc 3 0 Bool` for arbitrary simulators.
* `Cslib.Crypto.Protocols.UC.hexTerm_add_le_one_add_advantage`: exact unconditional quantitative
  trade-off `hexTermOne + hexTermTwo <= 1 + adv0 + adv1 + adv2`.
* `Cslib.Crypto.Protocols.UC.hexTerm_add_le_of_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` lower bound at `C = {0}, {1}, {2}`.
* `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fbc`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_fbc`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fbc`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fbc_of_terminating`: concrete and asymptotic UC
  impossibility theorems for `fbc 3 0 Bool`.

## References

* M. Pease, R. Shostak, L. Lamport, *Reaching Agreement in the Presence of Faults*, JACM 1980.
* M. J. Fischer, N. A. Lynch, M. Merritt, *Easy Impossibility Proofs for Distributed Consensus
  Problems*, Distributed Computing 1986.
* R. Canetti, *Universally Composable Security*, ePrint 2000/067.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal ENNReal

section IdealAndTradeoff

variable {State Msg : Type}

/-! ### Ideal-world zero-acceptance laws against `fbc 3 0 Bool` -/

private theorem mem_support_fbc_onInput {κ : ℕ} {C : Finset (Fin 3)} {i : Fin 3}
    {x : BroadcastInput Bool} {s : ((fbc 3 0 Bool).toProtocol κ C).State}
    {r : Option (BroadcastOutput Bool) × ((fbc 3 0 Bool).toProtocol κ C).State}
    (hr : r ∈ (Machine.closeEval
      ((((fbc 3 0 Bool).toProtocol κ C).handle (.inl (i, x))).run s)).support) :
    r = s.onInput 0 i x := by
  simp only [IdealFunctionality.toProtocol, fbc, StateT.run, Machine.closeEval_sample,
    ProbComp.eval_pure, PMF.support_pure] at hr
  exact hr

private theorem broadcastStepRel_execMachine_runFrom {AdvQ AdvR α : Type}
    (S : ExecAdversary 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ 3 Bool) (BroadcastBackR 3 Bool) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 3))
    (prog : ProbOracleComp (execSpec 3 (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR) α)
    (st0 : (execMachine (fbc 3 0 Bool).toProtocol S κ C).State)
    {a : α} {st1 : (execMachine (fbc 3 0 Bool).toProtocol S κ C).State}
    (hx : (a, st1) ∈ (Machine.closeEval
      ((execMachine (fbc 3 0 Bool).toProtocol S κ C).runFrom prog st0)).support) :
    BroadcastStepRel st0.2 st1.2 := by
  refine execMachine_invariant_of_mem_support_runFrom (fbc 3 0 Bool).toProtocol S κ C
    BroadcastStepRel (SubmitLatchRel.refl _ _ _) (fun h1 h2 => SubmitLatchRel.trans h1 h2)
    ?_ prog st0 hx
  rintro (⟨i, x⟩ | q) s r hr
  · rw [mem_support_fbc_onInput hr]
    exact broadcastStepRel_onInput 0 i x s
  · have hq : r = s.onBackdoor q := by
      simp only [IdealFunctionality.toProtocol, fbc, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_pure, PMF.support_pure] at hr
      exact hr
    rw [hq]
    exact broadcastStepRel_onBackdoor q s

private theorem onInput_poll_snd {n : ℕ} {M : Type} (sender i : Fin n) (s : BroadcastState n M) :
    (s.onInput sender i .poll).2 = s := by
  dsimp only [BroadcastState.onInput]
  split_ifs <;> rfl

private theorem eval_exec_fbc_val (π : PlainBroadcastProtocol State Msg)
    (S : PlainBroadcastSim Msg) (C : Finset (Fin 3)) (h0 : (0 : Fin 3) ∉ C)
    (i : Fin 3) (hi : i ∉ C) (b : Bool) (k : Fin 3) (κ : ℕ) (z : List Bool) :
    (exec (fbc 3 0 Bool).toProtocol S C (fun κ' _ => do
        let _ ← queryParty 0 (.broadcast b)
        let ok ← runCutChain π k κ'
        if ok then
          let out ← queryParty i .poll
          return decide (out.isSome ∧ out ≠ some (.delivered (some b)))
        else pure false) κ z).eval = PMF.pure false := by
  refine Probability.PMF.ext_bool ?_
  rw [PMF.pure_apply_of_ne _ _ (by decide), PMF.apply_eq_zero_iff]
  intro hres
  rw [exec, Machine.eval_run_eq_bind_closeEval] at hres
  supp_cases hres with ⟨st0, hst0, ⟨res', stf⟩, hrun, htrue⟩
  have hinit : st0.2 = { senderCorrupt := decide ((0 : Fin 3) ∈ C) } := by
    have h2 := (mem_support_execMachine_init hst0).2
    supp_cases h2 [IdealFunctionality.toProtocol, fbc]
    exact h2
  rw [Machine.closeEval_runFrom_bind] at hrun
  supp_cases hrun with ⟨⟨_, st1⟩, hbc, hrun1⟩
  rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ h0,
    Machine.closeEval_map] at hbc
  supp_cases hbc with ⟨⟨_, s1⟩, hs1, hst1⟩
  have hs1' := mem_support_fbc_onInput hs1
  have hs1eq : st1.2 = { senderCorrupt := false, submitted := some b } := by
    have hst1' : st1.2 = (st0.2.onInput 0 0 (.broadcast b)).2 :=
      (congrArg (Prod.snd ∘ Prod.snd) hst1.symm).trans (congrArg Prod.snd hs1')
    rw [hst1', hinit]
    simp only [BroadcastState.onInput, decide_eq_false h0, Option.isNone_none, and_self, ↓reduceIte]
    rfl
  rw [Machine.closeEval_runFrom_bind] at hrun1
  supp_cases hrun1 with ⟨⟨ok, st2⟩, hchain, htail⟩
  have hrel := broadcastStepRel_execMachine_runFrom S κ C (runCutChain π k κ) st1 hchain
  cases ok
  · dsimp only at htail
    rw [ite_eq_right (by decide), Machine.runFrom_pure, Machine.closeEval_pure] at htail
    supp_cases htail
    exact Bool.false_ne_true htrue
  · dsimp only at htail
    rw [ite_eq_left rfl, Machine.closeEval_runFrom_bind] at htail
    supp_cases htail with ⟨⟨out, st3⟩, hpoll, hret⟩
    rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hi,
      Machine.closeEval_map] at hpoll
    supp_cases hpoll with ⟨⟨out', _⟩, hout', houtEq⟩
    have hout'' := mem_support_fbc_onInput hout'
    rw [Machine.runFrom_pure, Machine.closeEval_pure] at hret
    supp_cases hret
    have hout_eq : out = (st2.2.onInput 0 i .poll).1 :=
      (congrArg Prod.fst houtEq.symm).trans (congrArg Prod.fst hout'')
    rw [hout_eq] at htrue
    cases hp : (st2.2.onInput 0 i .poll).1 with
    | none =>
      rw [hp] at htrue
      exact Bool.false_ne_true htrue
    | some o =>
      obtain ⟨v, hv, rfl⟩ := outcome_of_poll_eq_some hp
      have hvb := (hrel.honest_outcome_eq_of_submitted
        (by rw [hs1eq]) (by rw [hs1eq]) (by rw [hs1eq]) hv).2
      rw [hp, hvb] at htrue
      simp only [Option.isSome_some, ne_eq, not_true_eq_false, and_false, decide_false] at htrue
      exact Bool.false_ne_true htrue

private theorem eval_exec_fbc_agr0 (π : PlainBroadcastProtocol State Msg)
    (S : PlainBroadcastSim Msg) (κ : ℕ) (z : List Bool) :
    (exec (fbc 3 0 Bool).toProtocol S {0} (bcastAgr0Env π) κ z).eval = PMF.pure false := by
  refine Probability.PMF.ext_bool ?_
  rw [PMF.pure_apply_of_ne _ _ (by decide), PMF.apply_eq_zero_iff]
  intro hres
  rw [exec, Machine.eval_run_eq_bind_closeEval] at hres
  supp_cases hres with ⟨st0, _, ⟨res', stf⟩, hrun, htrue⟩
  rw [bcastAgr0Env, Machine.closeEval_runFrom_bind] at hrun
  supp_cases hrun with ⟨⟨ok, st1⟩, _, htail⟩
  cases ok
  · dsimp only at htail
    rw [ite_eq_right (by decide), Machine.runFrom_pure, Machine.closeEval_pure] at htail
    supp_cases htail
    exact Bool.false_ne_true htrue
  · dsimp only at htail
    rw [ite_eq_left rfl, Machine.closeEval_runFrom_bind] at htail
    supp_cases htail with ⟨⟨out1, st2⟩, hp1, htail2⟩
    rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by decide),
      Machine.closeEval_map] at hp1
    supp_cases hp1 with ⟨⟨_, s1'⟩, h1, h1eq⟩
    have h1' := mem_support_fbc_onInput h1
    rw [Machine.closeEval_runFrom_bind] at htail2
    supp_cases htail2 with ⟨⟨out2, st3⟩, hp2, hret⟩
    rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by decide),
      Machine.closeEval_map] at hp2
    supp_cases hp2 with ⟨⟨_, _⟩, h2, h2eq⟩
    have h2' := mem_support_fbc_onInput h2
    rw [Machine.runFrom_pure, Machine.closeEval_pure] at hret
    supp_cases hret
    have hs2 : st2.2 = st1.2 :=
      ((show st2.2 = s1' from congrArg (Prod.snd ∘ Prod.snd) h1eq.symm).trans
        (congrArg Prod.snd h1')).trans (onInput_poll_snd 0 1 st1.2)
    have ho1 : out1 = (st1.2.onInput 0 1 .poll).1 :=
      (congrArg Prod.fst h1eq.symm).trans (congrArg Prod.fst h1')
    have ho2 : out2 = (st1.2.onInput 0 2 .poll).1 := by
      rw [← hs2]
      exact (congrArg Prod.fst h2eq.symm).trans (congrArg Prod.fst h2')
    rw [ho1, ho2] at htrue
    cases h1p : (st1.2.onInput 0 1 .poll).1 with
    | none =>
      rw [h1p] at htrue
      exact Bool.false_ne_true htrue
    | some o1 => cases h2p : (st1.2.onInput 0 2 .poll).1 with
      | none =>
        rw [h1p, h2p] at htrue
        exact Bool.false_ne_true htrue
      | some o2 =>
        obtain ⟨v1, hv1, rfl⟩ := outcome_of_poll_eq_some h1p
        obtain ⟨v2, hv2, rfl⟩ := outcome_of_poll_eq_some h2p
        rw [hv1] at hv2
        rw [h1p, h2p, Option.some.inj hv2] at htrue
        simp only [Option.isSome_some, ne_eq, not_true_eq_false, and_false, decide_false] at htrue
        exact Bool.false_ne_true htrue

/-- **Ideal-world zero-acceptance laws against `fbc 3 0 Bool`:** for arbitrary simulators
`S0, S1, S2` (with no query-bound or computational restrictions), all three hexagon-cut
environments output `false` with probability `1` in the ideal world. -/
theorem eval_exec_fbc_bcastEnvs (π : PlainBroadcastProtocol State Msg)
    (S0 S1 S2 : PlainBroadcastSim Msg) (κ : ℕ) (z0 z1 z2 : List Bool) :
    (exec (fbc 3 0 Bool).toProtocol S0 {0} (bcastAgr0Env π) κ z0).eval = PMF.pure false ∧
      (exec (fbc 3 0 Bool).toProtocol S1 {1} (bcastVal1Env π) κ z1).eval = PMF.pure false ∧
      (exec (fbc 3 0 Bool).toProtocol S2 {2} (bcastVal2Env π) κ z2).eval = PMF.pure false :=
  ⟨eval_exec_fbc_agr0 π S0 κ z0,
    eval_exec_fbc_val π S1 {1} (by decide) 2 (by decide) true 2 κ z1,
    eval_exec_fbc_val π S2 {2} (by decide) 1 (by decide) false 0 κ z2⟩

/-! ### Quantitative trade-off and impossibility theorems -/

private theorem map_bool_add_le_one_add_and {α : Type} (p : PMF α) (A B : α → Bool) :
    (p.map A) true + (p.map B) true ≤ 1 + (p.map fun a => A a && B a) true := by
  have h1 : (p.map A) true + (p.map B) true =
      ∑' a, p a * ((if A a then 1 else 0) + (if B a then 1 else 0)) := by
    rw [Probability.PMF.map_apply_true, Probability.PMF.map_apply_true,
      ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact tsum_congr fun a => (mul_add _ _ _).symm
  have h2 : (1 : ℝ≥0∞) + (p.map fun a => A a && B a) true =
      ∑' a, p a * (1 + if A a && B a then 1 else 0) := by
    conv_lhs => rw [← p.tsum_coe, Probability.PMF.map_apply_true,
      ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact tsum_congr fun a => (by rw [mul_add, mul_one] :
      p a * (1 + if A a && B a then 1 else 0) = _).symm
  rw [h1, h2]
  exact CompleteLattice.summable.tsum_le_tsum
    (fun a => mul_le_mul_right (by cases A a <;> cases B a <;> simp) (p a))
    CompleteLattice.summable

/-- **Pease-Shostak-Lamport / Fischer-Lynch-Merritt Quantitative Trade-Off:** for every `R`-round
plain-model 3-party broadcast protocol `pi`, every triple of simulators `S0, S1, S2` (even
unbounded and environment-dependent), every security parameter `k`, and arbitrary auxiliary inputs
`z0, z1, z2`, the hexagon termination probabilities of `B0` and `C0` satisfy
`pi.hexTermOne k + pi.hexTermTwo k <= 1 + adv0 + adv1 + adv2`. -/
theorem hexTerm_add_le_one_add_advantage (π : PlainBroadcastProtocol State Msg)
    (S0 S1 S2 : PlainBroadcastSim Msg) (κ : ℕ) (z0 z1 z2 : List Bool) :
    π.hexTermOne κ + π.hexTermTwo κ ≤
      1 +
      advantage π.toProtocol (fbc 3 0 Bool).toProtocol (dummyAdversary 3 _ _) S0 {0}
        (bcastAgr0Env π) κ z0 +
      advantage π.toProtocol (fbc 3 0 Bool).toProtocol (dummyAdversary 3 _ _) S1 {1}
        (bcastVal1Env π) κ z1 +
      advantage π.toProtocol (fbc 3 0 Bool).toProtocol (dummyAdversary 3 _ _) S2 {2}
        (bcastVal2Env π) κ z2 := by
  obtain ⟨hr0, _, _⟩ := eval_exec_real_bcastEnvs π κ z0
  obtain ⟨_, hr1, _⟩ := eval_exec_real_bcastEnvs π κ z1
  obtain ⟨_, _, hr2⟩ := eval_exec_real_bcastEnvs π κ z2
  obtain ⟨hi0, hi1, hi2⟩ := eval_exec_fbc_bcastEnvs π S0 S1 S2 κ z0 z1 z2
  let μ := (hexExec π κ).eval
  let A : (Fin 6 → State) → Bool := fun h => decide (π.decideOut κ 1 (h 1) = some (some false))
  let B : (Fin 6 → State) → Bool := fun h => decide (π.decideOut κ 2 (h 2) = some (some true))
  let E0 : (Fin 6 → State) → Bool := fun h =>
    decide ((π.decideOut κ 1 (h 1)).isSome ∧ (π.decideOut κ 2 (h 2)).isSome ∧
      π.decideOut κ 1 (h 1) ≠ π.decideOut κ 2 (h 2))
  let E1 : (Fin 6 → State) → Bool := fun h =>
    decide ((π.decideOut κ 2 (h 2)).isSome ∧ π.decideOut κ 2 (h 2) ≠ some (some true))
  let E2 : (Fin 6 → State) → Bool := fun h =>
    decide ((π.decideOut κ 1 (h 1)).isSome ∧ π.decideOut κ 1 (h 1) ≠ some (some false))
  rw [PlainBroadcastProtocol.hexTermOne, PlainBroadcastProtocol.hexTermTwo,
    advantage, advantage, advantage, hr0, hr1, hr2, hi0, hi1, hi2,
    Game.advantage_pure_false, Game.advantage_pure_false, Game.advantage_pure_false,
    ← ENNReal.coe_le_coe]
  simp only [ENNReal.coe_add, ENNReal.coe_one, Game.coe_succProbability_ennreal]
  have h1 := Probability.PMF.map_true_le_add μ (E := fun h => (π.decideOut κ 1 (h 1)).isSome)
    (A := A) (B := E2) fun h _ hsome => by
      by_cases hEq : π.decideOut κ 1 (h 1) = some (some false)
      · exact Or.inl (decide_eq_true hEq)
      · exact Or.inr (decide_eq_true ⟨hsome, hEq⟩)
  have h2 := Probability.PMF.map_true_le_add μ (E := fun h => (π.decideOut κ 2 (h 2)).isSome)
    (A := B) (B := E1) fun h _ hsome => by
      by_cases hEq : π.decideOut κ 2 (h 2) = some (some true)
      · exact Or.inl (decide_eq_true hEq)
      · exact Or.inr (decide_eq_true ⟨hsome, hEq⟩)
  have h3 := map_bool_add_le_one_add_and μ A B
  have h4 := Probability.PMF.map_true_mono μ (E := fun h => A h && B h) (F := E0) fun h _ hAB => by
    simp only [A, B, E0, Bool.and_eq_true, decide_eq_true_eq] at hAB ⊢
    rw [hAB.1, hAB.2]
    exact ⟨rfl, rfl, by decide⟩
  calc
    (μ.map fun h => (π.decideOut κ 1 (h 1)).isSome) true +
        (μ.map fun h => (π.decideOut κ 2 (h 2)).isSome) true
      ≤ ((μ.map A) true + (μ.map E2) true) + ((μ.map B) true + (μ.map E1) true) :=
        add_le_add h1 h2
    _ = ((μ.map A) true + (μ.map B) true) + (μ.map E1) true + (μ.map E2) true := by ring
    _ ≤ (1 + (μ.map fun h => A h && B h) true) + (μ.map E1) true + (μ.map E2) true :=
        add_le_add (add_le_add h3 le_rfl) le_rfl
    _ ≤ (1 + (μ.map E0) true) + (μ.map E1) true + (μ.map E2) true :=
        add_le_add (add_le_add (add_le_add le_rfl h4) le_rfl) le_rfl

/-- **Concrete `Game.IndistinguishableWithin` lower bound for plain-model 3-party UC broadcast:**
given pointwise sampling bounds `qInit, qUpd` at security parameter `k`, concrete
`Game.IndistinguishableWithin` bounds `eps0, eps1, eps2` for arbitrary simulators `S0, S1, S2` at
`C = {0}, {1}, {2}` imply
`pi.hexTermOne k + pi.hexTermTwo k <= 1 + eps0 k q + eps1 k q + eps2 k q`
where `q = bcastCallBudget (pi.rounds k) qInit qUpd`. -/
theorem hexTerm_add_le_of_indistinguishableWithin
    {π : PlainBroadcastProtocol State Msg} {S0 S1 S2 : PlainBroadcastSim Msg}
    {κ qInit qUpd : ℕ} (z : List Bool)
    (hI : ∀ i x, (π.init κ i x).IsQueryBounded qInit)
    (hU : ∀ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded qUpd)
    {ε0 ε1 ε2 : ℕ → ℕ → ℝ≥0}
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
        (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
        (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg))) κ' =>
        (exec π.toProtocol (dummyAdversary 3 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fbc 3 0 Bool).toProtocol S0 {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε0)
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
        (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
        (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg))) κ' =>
        (exec π.toProtocol (dummyAdversary 3 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fbc 3 0 Bool).toProtocol S1 {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε1)
    (h2 : Game.IndistinguishableWithin
      (fun (Z : Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
        (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
        (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg))) κ' =>
        (exec π.toProtocol (dummyAdversary 3 _ _) {2} Z κ' z).eval)
      (fun Z κ' => (exec (fbc 3 0 Bool).toProtocol S2 {2} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε2) :
    π.hexTermOne κ + π.hexTermTwo κ ≤
      1 + ε0 κ (bcastCallBudget (π.rounds κ) qInit qUpd) +
        ε1 κ (bcastCallBudget (π.rounds κ) qInit qUpd) +
        ε2 κ (bcastCallBudget (π.rounds κ) qInit qUpd) := by
  obtain ⟨hb0, hb1, hb2⟩ := isQueryBounded_bcastEnvs hI hU z
  exact (hexTerm_add_le_one_add_advantage π S0 S1 S2 κ z z z).trans
    (add_le_add (add_le_add (add_le_add le_rfl (h0 κ _ _ hb0)) (h1 κ _ _ hb1)) (h2 κ _ _ hb2))

private theorem bcastEnvs_polyBounded {π : PlainBroadcastProtocol State Msg}
    {pR pInit pUpd : Polynomial ℕ}
    (hR : ∀ κ, π.rounds κ ≤ pR.eval κ)
    (hI : ∀ κ i x, (π.init κ i x).IsQueryBounded (pInit.eval κ))
    (hU : ∀ κ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded (pUpd.eval κ)) :
    (bcastAgr0Env π).PolyBounded (bcastPolyBudget pR pInit pUpd) ∧
      (bcastVal1Env π).PolyBounded (bcastPolyBudget pR pInit pUpd) ∧
      (bcastVal2Env π).PolyBounded (bcastPolyBudget pR pInit pUpd) := by
  have hle (κ : ℕ) : bcastCallBudget (π.rounds κ) (pInit.eval κ) (pUpd.eval κ) ≤
      (bcastPolyBudget pR pInit pUpd).eval κ := by
    simp only [bcastCallBudget, bcastPolyBudget, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hR κ)) _) 2
  exact ⟨fun κ z => (isQueryBounded_bcastEnvs (hI κ) (hU κ) z).1.mono (hle κ),
    fun κ z => (isQueryBounded_bcastEnvs (hI κ) (hU κ) z).2.1.mono (hle κ),
    fun κ z => (isQueryBounded_bcastEnvs (hI κ) (hU κ) z).2.2.mono (hle κ)⟩

/-- **Concrete impossibility against the dummy adversary (`EmulatesDummyWithin`):** if `pi` has
polynomial round count `pR` and polynomial sampling budgets `pInit, pUpd`, and at security
parameter `k` the error bound `eps` satisfies
`1 + 3 * eps (bcastPolyBudget pR pInit pUpd) k < pi.hexTermOne k + pi.hexTermTwo k`,
then `pi.toProtocol` does not emulate `(fbc 3 0 Bool).toProtocol` against the dummy adversary
within `(pD, eps)` (for any simulator budget `pD`). -/
theorem not_emulatesDummyWithin_fbc {π : PlainBroadcastProtocol State Msg}
    {pR pInit pUpd : Polynomial ℕ}
    (hR : ∀ κ, π.rounds κ ≤ pR.eval κ)
    (hI : ∀ κ i x, (π.init κ i x).IsQueryBounded (pInit.eval κ))
    (hU : ∀ κ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded (pUpd.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 3 * ε (bcastPolyBudget pR pInit pUpd) κ < π.hexTermOne κ + π.hexTermTwo κ) :
    ¬ EmulatesDummyWithin π.toProtocol (fbc 3 0 Bool).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  obtain ⟨hp0, hp1, hp2⟩ := bcastEnvs_polyBounded hR hI hU
  refine not_lt_of_ge ?_ hgap
  grw [hexTerm_add_le_one_add_advantage π S S S κ [] [] [],
    hadv {0} _ _ hp0 κ [], hadv {1} _ _ hp1 κ [], hadv {2} _ _ hp2 κ []]
  exact le_of_eq (by ring)

/-- **Concrete impossibility of UC Byzantine broadcast (`RealizesWithin`):** under the same
polynomial bounds and error gap `1 + 3 * eps 1 (bcastPolyBudget pR pInit pUpd) k <
pi.hexTermOne k + pi.hexTermTwo k`, `pi.toProtocol` does not UC-realize `fbc 3 0 Bool` within
`(g, eps)` for any simulator overhead `g`. -/
theorem not_realizesWithin_fbc {π : PlainBroadcastProtocol State Msg}
    {pR pInit pUpd : Polynomial ℕ}
    (hR : ∀ κ, π.rounds κ ≤ pR.eval κ)
    (hI : ∀ κ i x, (π.init κ i x).IsQueryBounded (pInit.eval κ))
    (hU : ∀ κ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded (pUpd.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 3 * ε 1 (bcastPolyBudget pR pInit pUpd) κ < π.hexTermOne κ + π.hexTermTwo κ) :
    ¬ RealizesWithin π.toProtocol (fbc 3 0 Bool) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fbc hR hI hU pD (ε 1) κ hgap hd

/-- **Asymptotic Pease-Shostak-Lamport / FLM impossibility for `fbc 3 0 Bool`:** no plain-model
3-party broadcast protocol with polynomial round count and sampling budgets whose hexagon
termination probabilities eventually satisfy `1 + c <= pi.hexTermOne k + pi.hexTermTwo k` (for
some constant `c > 0`) UC-realizes `fbc 3 0 Bool` in the call-bounded statistical sense of
`Realizes`. -/
theorem not_realizes_fbc {π : PlainBroadcastProtocol State Msg}
    {pR pInit pUpd : Polynomial ℕ}
    (hR : ∀ κ, π.rounds κ ≤ pR.eval κ)
    (hI : ∀ κ i x, (π.init κ i x).IsQueryBounded (pInit.eval κ))
    (hU : ∀ κ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded (pUpd.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hterm : ∀ᶠ κ in Filter.atTop, 1 + c ≤ π.hexTermOne κ + π.hexTermTwo κ) :
    ¬ Realizes π.toProtocol (fbc 3 0 Bool) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨hp0, hp1, hp2⟩ := bcastEnvs_polyBounded hR hI hU
  obtain ⟨ν, hν_neg, hν⟩ := hsim (bcastPolyBudget pR pInit pUpd)
  have ht : Filter.Tendsto (fun κ => 3 * ν κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, mul_one, one_mul] using (hν_neg.const_mul 3) 0
  obtain ⟨κ, hκ_term, hκ_lt⟩ := (hterm.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  grw [hκ_term, hexTerm_add_le_one_add_advantage π S S S κ [] [] [],
    hν {0} _ hp0 κ [], hν {1} _ hp1 κ [], hν {2} _ hp2 κ []]
  exact le_of_eq (by ring)

/-- **Impossibility for terminating plain-model 3-party broadcast protocols:** no terminating
plain-model 3-party broadcast protocol with polynomial round count and sampling budgets can
UC-realize `fbc 3 0 Bool`. -/
theorem not_realizes_fbc_of_terminating {π : PlainBroadcastProtocol State Msg}
    {pR pInit pUpd : Polynomial ℕ}
    (hR : ∀ κ, π.rounds κ ≤ pR.eval κ)
    (hI : ∀ κ i x, (π.init κ i x).IsQueryBounded (pInit.eval κ))
    (hU : ∀ κ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded (pUpd.eval κ))
    (hterm : π.Terminating) :
    ¬ Realizes π.toProtocol (fbc 3 0 Bool) := by
  refine not_realizes_fbc hR hI hU (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => ?_)
  have h1 : π.hexTermOne κ = 1 := by
    rw [PlainBroadcastProtocol.hexTermOne, show (fun x : Fin 6 → State =>
      (π.decideOut κ 1 (x 1)).isSome) = Function.const _ true from funext fun x => hterm κ 1 (x 1),
      PMF.map_const, Game.succProbability_pure_true]
  have h2 : π.hexTermTwo κ = 1 := by
    rw [PlainBroadcastProtocol.hexTermTwo, show (fun x : Fin 6 → State =>
      (π.decideOut κ 2 (x 2)).isSome) = Function.const _ true from funext fun x => hterm κ 2 (x 2),
      PMF.map_const, Game.succProbability_pure_true]
  rw [h1, h2]

end IdealAndTradeoff

/-! ### Closed non-vacuous witnesses -/

section Witnesses

/-- Concrete 1-round deterministic echo broadcast protocol (non-vacuity witness). -/
private def echoBroadcastProtocol : PlainBroadcastProtocol (Option Bool) (Option Bool) where
  rounds := fun _ => 1
  init := fun _ _ x => pure x
  sendNext := fun _ _ _ st => st
  sendPrev := fun _ _ _ st => st
  update := fun _ i _ st fromPrev fromNext =>
    match i with
    | 0 => pure st
    | 1 => pure fromPrev
    | 2 => pure fromNext
  decideOut := fun _ _ st => some st

/-- Concrete 2-round randomized protocol (private coin per round, non-vacuity witness). -/
private def coinBroadcastProtocol : PlainBroadcastProtocol (Option Bool) (Option Bool) where
  rounds := fun _ => 2
  init := fun _ _ x => do
    let _ ← ProbComp.unifFin 1
    return x
  sendNext := fun _ _ _ st => st
  sendPrev := fun _ _ _ st => st
  update := fun _ i _ st fromPrev fromNext => do
    let _ ← ProbComp.unifFin 1
    return match i with
      | 0 => st
      | 1 => fromPrev
      | 2 => fromNext
  decideOut := fun _ _ st => some st

private example : ¬ Realizes echoBroadcastProtocol.toProtocol (fbc 3 0 Bool) :=
  not_realizes_fbc_of_terminating (pR := 1) (pInit := 0) (pUpd := 0)
    (fun _ => by simp only [echoBroadcastProtocol, Polynomial.eval_one, le_refl])
    (fun _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (fun _ i _ _ _ _ => by rw [Polynomial.eval_zero]; fin_cases i <;> exact .pure _ 0)
    (fun _ _ _ => rfl)

private example : ¬ Realizes coinBroadcastProtocol.toProtocol (fbc 3 0 Bool) :=
  not_realizes_fbc_of_terminating (pR := 2) (pInit := 1) (pUpd := 1)
    (fun _ => by simp only [coinBroadcastProtocol, Polynomial.eval_ofNat, le_refl])
    (fun _ _ _ => by
      rw [Polynomial.eval_one]
      exact (OracleComp.IsCostBounded.query _).bind_pure)
    (fun _ _ _ _ _ _ => by
      rw [Polynomial.eval_one]
      exact (OracleComp.IsCostBounded.query _).bind_pure)
    (fun _ _ _ => rfl)

private example (κ : ℕ) (S0 S1 S2 : PlainBroadcastSim (Option Bool)) :
    (1 : ℝ≥0) ≤
      advantage echoBroadcastProtocol.toProtocol (fbc 3 0 Bool).toProtocol
        (dummyAdversary 3 _ _) S0 {0} (bcastAgr0Env echoBroadcastProtocol) κ [] +
      advantage echoBroadcastProtocol.toProtocol (fbc 3 0 Bool).toProtocol
        (dummyAdversary 3 _ _) S1 {1} (bcastVal1Env echoBroadcastProtocol) κ [] +
      advantage echoBroadcastProtocol.toProtocol (fbc 3 0 Bool).toProtocol
        (dummyAdversary 3 _ _) S2 {2} (bcastVal2Env echoBroadcastProtocol) κ [] := by
  have htr := hexTerm_add_le_one_add_advantage echoBroadcastProtocol S0 S1 S2 κ [] [] []
  have h1 : echoBroadcastProtocol.hexTermOne κ = 1 := by
    rw [PlainBroadcastProtocol.hexTermOne, show (fun x : Fin 6 → Option Bool =>
      (echoBroadcastProtocol.decideOut κ 1 (x 1)).isSome) = Function.const _ true from rfl,
      PMF.map_const, Game.succProbability_pure_true]
  have h2 : echoBroadcastProtocol.hexTermTwo κ = 1 := by
    rw [PlainBroadcastProtocol.hexTermTwo, show (fun x : Fin 6 → Option Bool =>
      (echoBroadcastProtocol.decideOut κ 2 (x 2)).isSome) = Function.const _ true from rfl,
      PMF.map_const, Game.succProbability_pure_true]
  rw [h1, h2] at htr
  rw [← NNReal.coe_le_coe] at htr ⊢
  push_cast at htr ⊢
  linarith

end Witnesses

end Cslib.Crypto.Protocols.UC

end
