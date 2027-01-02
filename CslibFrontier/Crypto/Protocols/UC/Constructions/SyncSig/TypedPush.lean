/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.EchoSeparation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Typed-Push Realizations of `syncSigProtocol`

Original library results (no cited theorem is claimed) lifting the signature-based synchronous
broadcast-signature protocol `syncSigProtocol` and its simulator `syncSigSim` from the pull-model
execution `UC.exec` to the statically typed pull-to-push bridge `TypedPush.ucTypedPushSystem`
(toward `#8377`; related to `#10521`, `#11047`).

## Why the simulator is capped

The bridge requires a per-activation external-query budget that holds from every adversary state.
`syncSigSim` has none for `1 ≤ rounds` (`not_isExtQueryBounded_syncSigSim`): `.advanceRound`
forwards every buffered injection that verifies, and the budget quantifies over unreachable states
with arbitrarily large buffers. `syncSigCapSim` therefore fails closed above a buffer cap `B κ`. One
activation buffers at most one new injection, so an environment making at most `B κ` external
queries cannot reach the cut, and `absorbAdversary_syncSigCapSim` is an equality of programs.

## Model and scope

* Bounds live in this library's fixed-party, fixed-round, single-session, static-corruption UC port
  model. The typed-push systems embed pull-model components only: arbitrary native push components
  are out of scope, and no equivalence with interactive Turing machine UC [Canetti2020] is claimed.
* `SyncSigPushBudget` counts external queries only (private coins are free). Its budgets are
  explicit hypotheses and are not derived from strict PPT. The ideal simulator depends on the cap
  `B`, hence on the query budget of the environments it serves.
* The strict-PPT statements concern output laws. No running-time certificate is given for the
  scheduler or for `syncSigCapSim`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.syncSigCapSim`: `syncSigSim` cut at `B κ` buffered injections.
* `Cslib.Crypto.Protocols.UC.TypedPush.SyncSigPushBudget`: pointwise query and step budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPushReal`,
  `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPushIdeal`: real and ideal typed-push runs.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_syncSigCapSim`,
  `Cslib.Crypto.Protocols.UC.bufferedCount_syncSigSim_step_le`,
  `Cslib.Crypto.Protocols.UC.absorbAdversary_syncSigCapSim`: uniform budget `n + 1 + B κ`,
  unit-step buffer growth, and invisibility of the cut.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSigCapSim`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_syncSigPushReal`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_syncSigPushIdeal`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSig_none_eq_zero`: exact pull-model
  output laws (with `eval_syncSigPushReal` at the cap-free real-side budget
  `ucPullBridgeFuel qZ qA`) and zero timeout probability.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_syncSigPush_of_exact`,
  `Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_fsyncSig_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_indistinguishableWithin_of_reduction_within`:
  concrete security with the factor `n - C.card` (requiring `SyncSigPushBudget` only on
  `(draw κ).eval.support`), and error `0` on `IsExactSyncSigRegime`.
* `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_close_of_eufCma`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isPPT_syncSigPush`: closeness under `S.EUFCMA` directly from
  `(absorbAdversary C A Z).IsPPT` and `Computational.ProtocolCap`, and strict-PPT output laws on
  `syncSigExecCutSource` tests. (Protocol-generic sharpness at `ucPullBridgeFuel 1 1 = 5` lives in
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`.)

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background for the UC execution
  model and the dummy adversary; no statement is imported from it.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM (ComputableInPolyTime encBool encFinite encProd encUnary)
open scoped NNReal

/-! ### 1. A per-activation-bounded cut of `syncSigSim` -/

section CapSim

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)

/-- Fail-closed cut of `syncSigSim`: an activation from a state buffering more than `B κ` raw
injections returns `.inl none` without external queries; every other activation is that of
`syncSigSim`. The cut makes the per-activation external-query budget uniform in the state
(`isExtQueryBounded_syncSigCapSim`), which `syncSigSim` itself lacks for `1 ≤ rounds`
(`not_isExtQueryBounded_syncSigSim`). -/
@[expose] def syncSigCapSim (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ)
    (B : ℕ → ℕ) :
    ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n) := fun κ C =>
  { syncSigSim S n sender rounds κ C with
    handle := fun q st =>
      if SyncSigSimState.bufferedCount st ≤ B κ then
        ((syncSigSim S n sender rounds κ C).handle q).run st
      else pure (.inl none, st) }

/-- `syncSigCapSim` makes at most `n + 1 + B κ` external queries per activation from every state,
including unreachable ones (private coins are free). -/
theorem isExtQueryBounded_syncSigCapSim (B : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (syncSigCapSim S n sender rounds B κ C).IsExtQueryBounded (n + 1 + B κ) := by
  intro q st
  change ProbOracleComp.IsQueryBounded (if SyncSigSimState.bufferedCount st ≤ B κ then
    ((syncSigSim S n sender rounds κ C).handle q).run st else pure (.inl none, st)) _
  split_ifs with h
  · refine (isExtQueryBounded_syncSigSim_handle S sender rounds κ C q st).mono ?_
    split_ifs <;> omega
  · exact .pure _ _

private theorem bufferedCount_inject_le (st : SyncSigSimState n) (j : Fin n)
    (pkt : SyncSignedChain n) :
    SyncSigSimState.bufferedCount
      { st with net := (st.net.onBackdoor rounds (.inject j pkt)).2 } ≤ st.bufferedCount + 1 := by
  dsimp only [SyncNetState.onBackdoor, SyncSigSimState.bufferedCount]
  split_ifs
  · rw [Finset.sum_congr rfl fun k _ =>
        Function.apply_update (fun _ s => Finset.card s) st.net.injected j
          (insert pkt (st.net.injected j)) k,
      Finset.sum_update_of_mem (Finset.mem_univ j),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
        (fun k => (st.net.injected k).card)]
    have := Finset.card_insert_le pkt (st.net.injected j)
    omega
  · exact Nat.le_succ _

/-- One activation of `syncSigSim` buffers at most one additional raw injection. -/
theorem bufferedCount_syncSigSim_step_le (κ : ℕ) (C : Finset (Fin n)) (q : SyncSigRealQ n)
    (st : SyncSigSimState n) (y : SyncSigRealR n × SyncSigSimState n)
    (hy : y ∈ OracleComp.support (((syncSigSim S n sender rounds κ C).handle q).run st)) :
    y.2.bufferedCount ≤ st.bufferedCount + 1 := by
  have hsame : ∀ s' : SyncSigSimState n, s'.net.injected = st.net.injected →
      s'.bufferedCount ≤ st.bufferedCount + 1 := fun s' hs' => by
    simp only [SyncSigSimState.bufferedCount, hs']
    exact Nat.le_succ _
  rcases q with _ | ⟨⟨i⟩⟩ | ⟨i, x⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run] at hy
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact hsame _ rfl
  · split_ifs at hy <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    · exact hsame _ rfl
    · exact hsame _ (SyncNetState.registerKey_injected _ _ _)
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
    · cases x with
      | registerKey _ =>
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact hsame _ (SyncNetState.registerKey_injected _ _ _)
      | sendRound _ _ =>
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact hsame _ rfl
      | readInbox =>
        supp_cases hy with ⟨_, -, rfl⟩
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
  · split_ifs at hy
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
    · supp_cases hy with ⟨_, -, rfl⟩
      exact hsame _ rfl
  · split_ifs at hy
    · obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split_ifs at hy'
      · supp_cases hy' with ⟨_, -, rfl⟩
        exact hsame _ (SyncNetState.registerKey_injected _ _ _)
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact bufferedCount_inject_le rounds st j pkt
  · split_ifs at hy
    · obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split_ifs at hy'
      · supp_cases hy' with ⟨_, -, _, -, _, -, rfl⟩
        simp [SyncSigSimState.bufferedCount, SyncSigSimState.advance]
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl

/-- The cut is invisible to every environment making at most `B κ` external queries: absorbing
`syncSigCapSim` or `syncSigSim` gives the same program (an equality of programs, not only of output
laws). -/
theorem absorbAdversary_syncSigCapSim (B : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n)) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) (B κ)) :
    absorbAdversary C (syncSigCapSim S n sender rounds B) Z κ z =
      absorbAdversary C (syncSigSim S n sender rounds) Z κ z := by
  refine OracleComp.bind_congr_on_support fun s hs => congrArg (Functor.map Prod.fst) ?_
  have hst : s ∈ (syncSigSim S n sender rounds κ C).init.eval.support :=
    ProbOracleComp.support_sample _ ▸ hs
  dsimp only [syncSigSim] at hst
  rw [ProbComp.eval_map] at hst
  obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
  exact liftAdversary_runFrom_congr (syncSigSim S n sender rounds κ C)
    (syncSigCapSim S n sender rounds B κ C).handle SyncSigSimState.bufferedCount (B κ)
    (fun q s hs => ite_eq_left hs) (bufferedCount_syncSigSim_step_le S sender rounds κ C)
    (Z κ z) hZ _ (by simp [SyncSigSimState.bufferedCount])

end CapSim

/-! ### 2. Typed-push realizations -/

namespace TypedPush

section Realize

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ) {Q R : Type}

/-- Pointwise resource condition at `(κ, z)` for the typed-push runs below. For some `qZ` and `qA`,
the environment makes at most `qZ` external queries, the adversary makes at most `qA` external
queries per activation, the simulator cap `B κ` covers all `max qA 1 * qZ` queries of the absorbed
environment, and `fuel κ z` covers `ucPullBridgeFuel` for the capped composed simulator. -/
@[expose] def SyncSigPushBudget {n : ℕ} {Q R : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (B : ℕ → ℕ) (fuel : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) : Prop :=
  ∃ qZ qA : ℕ, ProbOracleComp.IsQueryBounded (Z κ z) qZ ∧ (A κ C).IsExtQueryBounded qA ∧
    max qA 1 * qZ ≤ B κ ∧ ucPullBridgeFuel qZ (qA * (n + 1 + B κ)) ≤ fuel κ z

variable {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
    (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R} {C : Finset (Fin n)}
  {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R}
  {B : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}

private theorem SyncSigPushBudget.exists_real_budget {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    ∃ qZ qA : ℕ, ProbOracleComp.IsQueryBounded (Z κ z) qZ ∧ (A κ C).IsExtQueryBounded qA ∧
      ucPullBridgeFuel qZ qA ≤ fuel κ z := by
  obtain ⟨qZ, qA, hZ, hA, -, hf⟩ := h
  refine ⟨qZ, qA, hZ, hA, le_trans ?_ hf⟩
  have hq : qA ≤ qA * (n + 1 + B κ) := Nat.le_mul_of_pos_right _ (by omega)
  unfold ucPullBridgeFuel
  gcongr

/-- Within `SyncSigPushBudget`, the typed-push run of any `φ` on the `fSyncSigWord` backdoor
interface with the capped simulator `compSim (syncSigCapSim S n sender rounds B) A` never times out
and has the output law of the pull-model execution with the uncapped `compSim (syncSigSim ..) A`.
-/
theorem eval_run_typedPush_syncSigCapSim
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (run (ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ) z
        (fuel κ z)).eval =
      (UC.exec φ (compSim (syncSigSim S n sender rounds) A) C Z κ z).eval.map some := by
  obtain ⟨qZ, qA, hZ, hA, hB, hf⟩ := h
  rw [eval_run_ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ z hZ
    (hA.comp (isExtQueryBounded_syncSigCapSim S sender rounds B κ C)) hf, exec_compSim,
    exec_compSim, exec_eq_exec_dummy, exec_eq_exec_dummy φ (syncSigSim S n sender rounds)]
  have habs := absorbAdversary_syncSigCapSim S sender rounds B C (absorbAdversary C A Z) κ z
    ((Machine.isExtQueryBounded_link
      (Machine.isExtQueryBounded_liftRight (partySpec n _ _) hA) hZ).mono hB)
  simp only [exec_dummyAdversary, habs]

/-- Typed-push run of `syncSigProtocol` against `A` and `Z` at step budget `fuel`, with timeouts
decided as `false`. -/
@[expose] def syncSigPushReal {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    {Q R : Type} (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (fuel : ℕ → List Bool → ℕ) : Computational.Run := fun κ z =>
  exec (ucTypedPushSystem (syncSigProtocol S n sender rounds) A C Z κ) z (fuel κ z)

/-- Typed-push run of an ideal protocol `φ` against the capped composed simulator and `Z` at step
budget `fuel`, with timeouts decided as `false`. -/
@[expose] def syncSigPushIdeal {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)))
    {Q R : Type} (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (B : ℕ → ℕ) (fuel : ℕ → List Bool → ℕ) : Computational.Run := fun κ z =>
  exec (ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ) z (fuel κ z)

/-- `syncSigPushReal` has the pull-model output law at the real-side bridge step budget
`ucPullBridgeFuel qZ qA`, with no dependence on any simulator cap. -/
theorem eval_syncSigPushReal {κ qZ qA : ℕ} {z : List Bool}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) qZ) (hA : (A κ C).IsExtQueryBounded qA)
    (hfuel : ucPullBridgeFuel qZ qA ≤ fuel κ z) :
    (syncSigPushReal S sender rounds A C Z fuel κ z).eval =
      (UC.exec (syncSigProtocol S n sender rounds) A C Z κ z).eval :=
  eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel

private theorem eval_syncSigPushReal_of_budget {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (syncSigPushReal S sender rounds A C Z fuel κ z).eval =
      (UC.exec (syncSigProtocol S n sender rounds) A C Z κ z).eval :=
  let ⟨_, _, hZ, hA, hf⟩ := h.exists_real_budget
  eval_syncSigPushReal S sender rounds hZ hA hf

/-- `syncSigPushIdeal` has the pull-model output law of the uncapped simulator within
`SyncSigPushBudget`. -/
theorem eval_syncSigPushIdeal
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (syncSigPushIdeal S sender rounds φ A C Z B fuel κ z).eval =
      (UC.exec φ (compSim (syncSigSim S n sender rounds) A) C Z κ z).eval := by
  rw [syncSigPushIdeal, eval_exec, eval_run_typedPush_syncSigCapSim S sender rounds φ h,
    PMF.map_comp]
  exact PMF.map_id _

/-- Both typed-push runs have timeout probability exactly `0` within `SyncSigPushBudget`. -/
theorem eval_run_typedPush_syncSig_none_eq_zero
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (run (ucTypedPushSystem (syncSigProtocol S n sender rounds) A C Z κ) z
        (fuel κ z)).eval none = 0 ∧
      (run (ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ) z
        (fuel κ z)).eval none = 0 := by
  obtain ⟨_, _, hZ, hA, hf⟩ := h.exists_real_budget
  obtain ⟨_, _, hZ', hA', -, hf'⟩ := h
  exact ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hf,
    eval_run_ucTypedPushSystem_none_eq_zero φ (compSim (syncSigCapSim S n sender rounds B) A)
      C Z κ z hZ' (hA'.comp (isExtQueryBounded_syncSigCapSim S sender rounds B κ C)) hf'⟩

/-! ### 3. Concrete security -/

private theorem sampled_syncSigPushReal_eq (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z ∈ (draw κ).eval.support, SyncSigPushBudget A C Z B fuel κ z) :
    Computational.sampled (syncSigPushReal S sender rounds A C Z fuel) draw κ =
      Computational.sampled (UC.exec (syncSigProtocol S n sender rounds) A C Z) draw κ :=
  PMF.bind_congr_on_support _ _ _ fun z hz =>
    eval_syncSigPushReal_of_budget S sender rounds (h z hz)

private theorem sampled_syncSigPushIdeal_eq
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)))
    (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z ∈ (draw κ).eval.support, SyncSigPushBudget A C Z B fuel κ z) :
    Computational.sampled (syncSigPushIdeal S sender rounds φ A C Z B fuel) draw κ =
      Computational.sampled
        (UC.exec φ (compSim (syncSigSim S n sender rounds) A) C Z) draw κ :=
  PMF.bind_congr_on_support _ _ _ fun z hz =>
    eval_syncSigPushIdeal S sender rounds φ (h z hz)

/-- On `IsExactSyncSigRegime`, the real and ideal typed-push runs have equal output laws, with no
assumption on `S`. -/
theorem eval_syncSigPush_of_exact (hex : IsExactSyncSigRegime rounds sender C) {κ : ℕ}
    {z : List Bool} (h : SyncSigPushBudget A C Z B fuel κ z) :
    (syncSigPushReal S sender rounds A C Z fuel κ z).eval =
      (syncSigPushIdeal S sender rounds (fSyncSigWord n sender rounds).toProtocol
        A C Z B fuel κ z).eval := by
  rw [eval_syncSigPushReal_of_budget S sender rounds h, eval_syncSigPushIdeal S sender rounds _ h]
  exact eval_exec_syncSigProtocol_of_exact S sender rounds A Z hex κ z

/-- Concrete security of the typed-push runs for every corruption set and round count: when
`SyncSigPushBudget` holds on `(draw κ).eval.support`, the sampled distinguishing advantage against
`fSyncSigWord` is at most `n - C.card` times the EUF-CMA success of the explicit forger
`syncSigForger`. -/
theorem advantage_syncSigPush_le_eufCma (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z ∈ (draw κ).eval.support, SyncSigPushBudget A C Z B fuel κ z) :
    Game.advantage
        (Computational.sampled (syncSigPushReal S sender rounds A C Z fuel) draw κ)
        (Computational.sampled (syncSigPushIdeal S sender rounds
          (fSyncSigWord n sender rounds).toProtocol A C Z B fuel) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) * Game.succProbability
        (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval := by
  rw [sampled_syncSigPushReal_eq S sender rounds draw κ h,
    sampled_syncSigPushIdeal_eq S sender rounds _ draw κ h]
  exact advantage_syncSigProtocol_le_eufCma S sender rounds A C Z draw κ

/-- `fsyncSig` counterpart of `advantage_syncSigPush_le_eufCma`, likewise requiring
`SyncSigPushBudget` only on `(draw κ).eval.support`. -/
theorem advantage_syncSigPush_fsyncSig_le_eufCma (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z ∈ (draw κ).eval.support, SyncSigPushBudget A C Z B fuel κ z) :
    Game.advantage
        (Computational.sampled (syncSigPushReal S sender rounds A C Z fuel) draw κ)
        (Computational.sampled (syncSigPushIdeal S sender rounds
          (fsyncSig n sender rounds (List Bool)).toProtocol A C Z B fuel) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) * Game.succProbability
        (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval := by
  rw [sampled_syncSigPushReal_eq S sender rounds draw κ h,
    sampled_syncSigPushIdeal_eq S sender rounds _ draw κ h]
  exact advantage_syncSigProtocol_fsyncSig_le_eufCma S sender rounds A C Z draw κ

/-- Conditional resource form of `advantage_syncSigPush_le_eufCma`: concrete EUF-CMA security on
`WithinF` lifts to typed-push indistinguishability on `WithinUC`, with error `0` on
`IsExactSyncSigRegime`, requiring `SyncSigPushBudget` only on `(draw κ).eval.support`. The caller
supplies the admissibility `hMap` of the reduction. Since `verify` is deterministic, a bound
`εF < 1` requires `WithinF` to restrict forgers computationally. -/
theorem syncSigPush_indistinguishableWithin_of_reduction_within {UCRes FRes : Type*}
    (draw : Computational.Sampler)
    {WithinUC : ℕ → UCRes → Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      Q R → Prop}
    {WithinF : ℕ → FRes → Forger → Prop} {εF : ℕ → FRes → ℝ≥0} (mapRes : ℕ → UCRes → FRes)
    (hEUF : Game.SuccWithin (fun f κ => (S.eufCmaGame f κ).eval) WithinF εF)
    (hMap : ∀ κ r Z, WithinUC κ r Z → ¬ IsExactSyncSigRegime rounds sender C →
      WithinF κ (mapRes κ r) (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw))
    (hBudget : ∀ κ r Z, WithinUC κ r Z → ∀ z ∈ (draw κ).eval.support,
      SyncSigPushBudget A C Z B fuel κ z) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (syncSigPushReal S sender rounds A C Z fuel) draw κ)
      (fun Z κ => Computational.sampled (syncSigPushIdeal S sender rounds
        (fSyncSigWord n sender rounds).toProtocol A C Z B fuel) draw κ)
      WithinUC
      (fun κ r =>
        if IsExactSyncSigRegime rounds sender C then 0
        else ((n - C.card : ℕ) : ℝ≥0) * εF κ (mapRes κ r)) := fun κ r Z hW => by
  dsimp only
  rw [sampled_syncSigPushReal_eq S sender rounds draw κ (hBudget κ r Z hW),
    sampled_syncSigPushIdeal_eq S sender rounds _ draw κ (hBudget κ r Z hW)]
  exact syncSig_indistinguishableWithin_of_eufCma_of_reduction_within S sender rounds A C draw
    mapRes hEUF hMap κ r Z hW

/-! ### 4. EUF-CMA closeness and strict-PPT output laws -/

/-- Under `S.EUFCMA`, the typed-push runs of `syncSigProtocol` are computationally close to those of
both `fSyncSigWord` and `fsyncSig` whenever `absorbAdversary C A Z` is strict PPT,
`syncSigProtocol` satisfies `Computational.ProtocolCap` against `(A, C, Z)`, and
`SyncSigPushBudget` holds at every `(κ, z)`. Neither `SteadyAdversaryAdmissible` nor
`HasPolyRequestCost` is assumed (callers with `A.IsPPT`, `AdversaryRequestCostBounded`, and a
`syncSigExecCutSource` test discharge `hZ` and `hfit` via `execCap_syncSigProtocol_of_cost` and
`Environment.IsPPT.absorbAdversary_of_reachable`). The query budgets are separate hypotheses;
strict PPT alone does not supply them, and the simulator depends on the cap `B`. -/
theorem syncSigPush_close_of_eufCma [NeZero n] (hS : S.EUFCMA)
    (hZ : (absorbAdversary C A Z).IsPPT (syncSigPartyPort n) (syncSigRealNetPort n))
    (hfit : Computational.ProtocolCap (syncSigPartyPort n) (syncSigFullNetPort n)
      (syncSigProtocol S n sender rounds) A C Z)
    (h : ∀ κ z, SyncSigPushBudget A C Z B fuel κ z) :
    Computational.Close (syncSigPushReal S sender rounds A C Z fuel)
        (syncSigPushIdeal S sender rounds (fSyncSigWord n sender rounds).toProtocol
          A C Z B fuel) ∧
      Computational.Close (syncSigPushReal S sender rounds A C Z fuel)
        (syncSigPushIdeal S sender rounds (fsyncSig n sender rounds (List Bool)).toProtocol
          A C Z B fuel) := by
  have hR := Computational.Close.of_eval_eq fun κ z =>
    eval_syncSigPushReal_of_budget S sender rounds (h κ z)
  have hI (φ) := Computational.Close.of_eval_eq fun κ z =>
    (eval_syncSigPushIdeal S sender rounds φ (h κ z)).symm
  have hcl := syncSig_close S hS n sender rounds A C Z hZ hfit
  have hW := Computational.Close.of_eval_eq fun κ z =>
    eval_exec_fSyncSigWord_eq sender rounds (compSim (syncSigSim S n sender rounds) A) C Z κ z
  exact ⟨hR.trans (hcl.trans (hI _)), hR.trans ((hcl.trans hW).trans (hI _))⟩

/-- Uniform strict-PPT output laws: the real run and both ideal runs have output laws realized by
strict-PPT machines in `(1^κ, z)`, without `S.EUFCMA`. This concerns output laws only and gives no
running-time certificate for the scheduler or for `syncSigCapSim`. -/
theorem isPPT_syncSigPush [NeZero n] (control : WordPort Q R)
    (hA : A.IsPPT (syncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (syncSigRealNetPort n) control A)
    (hZ : (syncSigExecCutSource n control).Tests (syncSigPartyPort n) control A C Z)
    (h : ∀ κ z, SyncSigPushBudget A C Z B fuel κ z) :
    IsPPT encBool (syncSigPushReal S sender rounds A C Z fuel) ∧
      IsPPT encBool (syncSigPushIdeal S sender rounds (fSyncSigWord n sender rounds).toProtocol
        A C Z B fuel) ∧
      IsPPT encBool (syncSigPushIdeal S sender rounds
        (fsyncSig n sender rounds (List Bool)).toProtocol A C Z B fuel) :=
  ⟨(isPPT_real_exec_syncSig_execCut S n sender rounds control hA hA_cost C hZ).congr
      fun κ z => (eval_syncSigPushReal_of_budget S sender rounds (h κ z)).symm,
    (isPPT_ideal_exec_syncSig_execCut S n sender rounds control hA hA_cost C hZ).congr
      fun κ z => (eval_syncSigPushIdeal S sender rounds _ (h κ z)).symm,
    (isPPT_ideal_exec_fsyncSig_execCut S n sender rounds control hA hA_cost C hZ).congr
      fun κ z => (eval_syncSigPushIdeal S sender rounds _ (h κ z)).symm⟩

end Realize

/-! ### 5. Non-vacuity and boundary witnesses -/

/- Above-cap boundary witness: at `bufferedCount = B κ + 1`, `syncSigCapSim` fails closed to
`pure (.inl none, st)` on `.advanceRound`, whereas `syncSigSim` does not. -/
private example {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (B : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    let pkt (k : Fin (B κ + 1)) : SyncSignedChain n := ⟨List.replicate k.val true, []⟩
    let st : SyncSigSimState n :=
      ⟨fun _ => ⟨[], []⟩,
        { corrupt := C
          injected := Function.update (fun _ => ∅) sender (Finset.univ.image pkt) }⟩
    let q : SyncSigRealQ n := .inr (.inr (.inr .advanceRound))
    st.bufferedCount = B κ + 1 ∧
      ((syncSigCapSim S n sender rounds B κ C).handle q).run st = pure (.inl none, st) ∧
      ((syncSigSim S n sender rounds κ C).handle q).run st ≠ pure (.inl none, st) := by
  intro pkt st q
  have hcard : (Finset.univ.image pkt).card = B κ + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ hab => Fin.ext <| by
      simpa [pkt] using congrArg (List.length ∘ SyncSignedChain.msg) hab,
      Finset.card_univ, Fintype.card_fin]
  have hbuf : st.bufferedCount = B κ + 1 := by
    dsimp only [SyncSigSimState.bufferedCount, st]
    rw [Finset.sum_congr rfl fun k _ =>
        Function.apply_update (fun _ s => Finset.card s) (fun _ => (∅ : Finset _)) sender
          (Finset.univ.image pkt) k,
      Finset.sum_update_of_mem (Finset.mem_univ sender)]
    simp [hcard]
  refine ⟨hbuf, ?_, fun heq => ?_⟩
  · dsimp only [syncSigCapSim, StateT.run]
    exact ite_eq_right (by omega)
  · have hy : ((.inl none : SyncSigRealR n), st) ∈
        OracleComp.support (((syncSigSim S n sender rounds κ C).handle q).run st) := by
      rw [heq]
      exact Set.mem_singleton_self _
    dsimp only [syncSigSim, StateT.run, q] at hy
    split_ifs at hy
    · obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split_ifs at hy'
      · supp_cases hy' with ⟨_, -, _, -, _, -, h, -⟩
        cases h
      · cases OracleComp.eq_of_mem_supportWith_pure hy'
    · cases OracleComp.eq_of_mem_supportWith_pure hy

/- Non-vacuity witness in a non-exact regime (`n = 2, sender = 0, rounds = 1, C = {1}`): a
`(κ, z)`- and reply-reading environment making `κ + 1` external queries jointly satisfies
`SyncSigPushBudget` (with non-constant `B κ = κ + 1`) and all non-hardness premises of both
`syncSigPush_close_of_eufCma` and `isPPT_syncSigPush`. -/
private example (S : WordSignatureScheme) :
    let port := syncSigRealNetPort 2
    let A := dummyAdversary 2 (SyncSigRealQ 2) (SyncSigRealR 2)
    let C : Finset (Fin 2) := {1}
    let qInj : SyncSigRealQ 2 := .inr (.inr (.inr (.inject 0 ⟨[], []⟩)))
    let Z : Environment 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
        (SyncSigRealQ 2) (SyncSigRealR 2) := fun κ z => do
      let _ ← OracleComp.iterate κ (fun _ => queryAdv qInj >>= fun _ => pure ()) ()
      let r ← queryParty 0 .readInbox
      return r.isSome && (z.headD false && decide (z.length ≤ κ))
    let B : ℕ → ℕ := fun κ => κ + 1
    let fuel : ℕ → List Bool → ℕ := fun κ _ => ucPullBridgeFuel (κ + 1) (κ + 4)
    ¬ IsExactSyncSigRegime 1 (0 : Fin 2) C ∧
      (∀ κ z, SyncSigPushBudget A C Z B fuel κ z) ∧
      A.IsPPT port port ∧ AdversaryRequestCostBounded port port A ∧
      (syncSigExecCutSource 2 port).Tests (syncSigPartyPort 2) port A C Z ∧
      (absorbAdversary C A Z).IsPPT (syncSigPartyPort 2) port ∧
      Computational.ProtocolCap (syncSigPartyPort 2) (syncSigFullNetPort 2)
        (syncSigProtocol S 2 0 1) A C Z ∧
      IsPPT encBool (syncSigPushReal S 0 1 A C Z fuel) ∧
      IsPPT encBool (syncSigPushIdeal S 0 1 (fSyncSigWord 2 0 1).toProtocol A C Z B fuel) ∧
      (S.EUFCMA → Computational.Close (syncSigPushReal S 0 1 A C Z fuel)
        (syncSigPushIdeal S 0 1 (fSyncSigWord 2 0 1).toProtocol A C Z B fuel)) := by
  intro port A C qInj Z B fuel
  let iE := WordInterface.exec (syncSigPartyPort 2) port
  let qRead : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2 := .inl (0, .readInbox)
  have hcost (cost : ℕ ⊕ ((Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2) → ℕ)
      (κ : ℕ) (z : List Bool) :
      OracleComp.IsCostBounded cost (Z κ z)
        (κ * cost (.inr (.inr qInj)) + cost (.inr qRead)) :=
    (OracleComp.IsCostBounded.iterate
      (fun _ => ((OracleComp.IsCostBounded.query (cost := cost) (.inr (.inr qInj))).bind (m := 0)
        fun _ => .pure _ 0).mono (Nat.add_zero _).le)
      κ ()).bind fun _ =>
      ((OracleComp.IsCostBounded.query (cost := cost) (.inr qRead)).bind (m := 0)
        fun _ => .pure _ 0).mono (Nat.add_zero _).le
  have hBudget : ∀ κ z, SyncSigPushBudget A C Z B fuel κ z := fun κ z =>
    ⟨κ + 1, 1, by simpa using hcost (Sum.elim (fun _ => 0) fun _ => 1) κ z,
      Machine.isExtQueryBounded_id _, by simp [B], by
        dsimp only [B, fuel]
        rw [show 1 * (2 + 1 + (κ + 1)) = κ + 4 by omega]⟩
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hstep : IsOraclePPTOn (encProd encEnvParam (encFinite Unit)) (encFinite Unit) fun p =>
      ProbOracleComp.lowerWith iE p.1.replyBound (queryAdv qInj >>= fun _ => pure ()) :=
    iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr qInj) (.const (Sum.inr ()))
      (.const _) (hlim.comp (.fst _ _)) (iE.isOraclePPTOn_lowerWith_pure (.const ()))
  have hiter := isOraclePPTOn_lowerWith_iterate iE (encSt := encFinite Unit)
    (count := EnvParam.secParam) (init := fun _ => ())
    (step := fun _ _ => queryAdv qInj >>= fun _ => pure ()) (growth := fun _ => 0)
    (by fun_prop) (.const ()) hstep (.const 0) fun _ () () _ => Nat.le_add_right _ 0
  let tail (e : EnvParam) : ProbOracleComp (SyncSigExecSpec 2) Bool :=
    queryParty 0 .readInbox >>= fun r =>
      pure (r.isSome && (e.aux.headD false && decide (e.aux.length ≤ e.secParam)))
  have htail : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iE e.replyBound (tail e) :=
    (iE.isOraclePPTOn_lowerWith_queryBind (q := fun _ => qRead)
      (k := fun e w => pure (w.headD false &&
        (e.aux.headD false && decide (e.aux.length ≤ e.secParam))))
      (.const (Sum.inl ())) (.const _) hlim
      (iE.isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun _ =>
        congrArg _ (bind_congr fun r => by cases r <;> rfl)
  have hZppt : Z.IsPPT (syncSigPartyPort 2) port :=
    iE.isOraclePPTOn_lowerWith_bind (k := fun e _ => tail e) hiter (htail.preprocess (.fst _ _))
  have hZcost : HasPolyRequestCost (syncSigPartyPort 2) port Z :=
    ⟨fun p => p.1 * iE.requestCost (.inr (.inr qInj)) + iE.requestCost (.inr qRead),
      by realize_ppt, fun κ z => hcost iE.requestCost κ z⟩
  have hA := syncSigExecCutSource_eligible_dummy 2
  have hCap := execCap_syncSigProtocol_of_cost S 2 0 1 port hA.1 hA.2.requestCostBounded C Z hZcost
  have hAZ := hZppt.absorbAdversary_of_reachable hA.1 C hCap.1
  obtain ⟨hPR, hPI, -⟩ := isPPT_syncSigPush S 0 1 port hA.1 hA.2.requestCostBounded
    ⟨hZppt, hZcost⟩ hBudget
  exact ⟨by decide, hBudget, hA.1, hA.2.requestCostBounded, ⟨hZppt, hZcost⟩, hAZ, hCap.2, hPR, hPI,
    fun hS => (syncSigPush_close_of_eufCma S 0 1 hS hAZ hCap.2 hBudget).1⟩

/- Closed completion witness exercising `eval_syncSigPushReal` at the uninflated real-side budget
`ucPullBridgeFuel 1 1 = 5` alongside `eval_syncSigPushIdeal` at `ucPullBridgeFuel 1 4 = 11`. -/
private example (S : WordSignatureScheme) (κ : ℕ) (z : List Bool) :
    let Z : Environment 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2) := pushProbeEnv (.inr (.inr (.inr .advanceRound)))
    (syncSigPushReal S 0 1 (dummyAdversary 2 _ _) {1} Z (fun _ _ => 5) κ z).eval =
        PMF.pure true ∧
      (syncSigPushIdeal S 0 1 (fSyncSigWord 2 0 1).toProtocol (dummyAdversary 2 _ _) {1} Z
        (fun _ => 1) (fun _ _ => 11) κ z).eval = PMF.pure true := by
  intro Z
  have hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hA := Machine.isExtQueryBounded_id (netSpec (SyncSigRealQ 2) (SyncSigRealR 2))
  have h : SyncSigPushBudget (dummyAdversary 2 _ _) {1} Z (fun _ => 1) (fun _ _ => 11) κ z :=
    ⟨1, 1, hZ, hA, le_rfl, le_rfl⟩
  exact ⟨(eval_syncSigPushReal S 0 1 hZ hA le_rfl).trans (eval_exec_pushProbeEnv ..),
    (eval_syncSigPushIdeal S 0 1 _ h).trans (eval_exec_pushProbeEnv ..)⟩

/- Closed instantiation of the generic `4`-step refutation on `syncSigProtocol` at error `1 / 2`. -/
private example (S : WordSignatureScheme)
    (Sim : ExecAdversary 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigBackQ 2 (List Bool)) (SyncSigBackR 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (syncSigProtocol S 2 0 1) (dummyAdversary 2 _ _) fun _ _ => 4)
        (ucGame (fSyncSigWord 2 0 1).toProtocol Sim) ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_ucTypedPushGame_indistinguishableWithin_four (syncSigProtocol S 2 0 1) _ Sim
    (κ := 0) (r := 1) (C := {1}) (q := .inr (.inr (.inr .advanceRound))) (z := [])
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
    (by norm_num)

end TypedPush

end Cslib.Crypto.Protocols.UC
