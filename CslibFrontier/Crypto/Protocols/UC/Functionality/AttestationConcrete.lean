/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Attestation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call Budgets, Security Bounds, and Separations for `fplatQuote`

Original library characterizations (no cited theorem) over `Game.SuccWithin`,
`Game.IndistinguishableWithin`, and `OracleComp.IsQueryBounded` for `fplatQuoteWith`
(`fplatQuote`, `fplatQuoteNoCounter`) of
`CslibFrontier/Crypto/Protocols/UC/Functionality/Attestation.lean` (`#8377`, `#10521`).

1. **Call budgets:** reuses `fplatQuoteWith_isBounded` to charge only private samples of `A` and
   `Z` in `exec`, giving `qA + qZ * max 1 qA` (tighter than `isQueryBounded_exec` for `1 ≤ qA`,
   `1 ≤ qZ`) and a sample-only `dummyAdversary` bound.
2. **Execution invariants:** lifts `AttestState.Inv`, monotonic `AttestSlots.enclaveEpoch`, and
   write-once `EnclaveRecord.prog` across `execMachine`, bounds per-enclave epoch growth by honest
   `AttestInput.sealState` calls (`0 ∉ C`), and characterizes accepted `AttestInput.unsealState`.
3. **Monitor and `Game.SuccWithin`:** `fplatQuoteMonitor` preserves `exec` and tracks three sticky
   `AttestSecurityEvent` flags over arbitrary `Within`: existential quote forgery / tag mismatch
   (`0 ∉ C`), storage-ledger integrity (all `C`), and stale unseal (`checkEpoch = true`, all `C`).
4. **Sealed-payload hiding (`Game.IndistinguishableWithin`):** `SealedBlob.payload` is exported in
   cleartext on party `0`'s port (no confidentiality against party `0`). Redacting `target`'s
   `AttestInput.sealState` reply (`redactSealEnv`) and forbidding honest `AttestInput.unsealState`
   on `target` (`AttestAvoidsUnseal`) when `0 ∉ C` gives identical `exec` programs for arbitrary
   (even length-changing) rewrites `f₀, f₁`, every `A` (including `AttestBackQ.listEnclaves` and
   `1 ∈ C`), all `C` (when `0 ∈ C`, `corruptRouter` drops honest `.inl (0, _)` calls trivially), and
   all `eid' ≠ target`; when `0 ∉ C`, `attestSealIsolationGame` also has `0`-error isolation.
5. **Sharp separations:** `attestCorruptForgeEnv` (`5` calls, `0 ∈ C`) forges with probability `1`;
   `attestQuotedAcceptEnv` (`8` calls, `0 ∉ C`, `1 ∉ C`) accepts a quoted claim with probability
   `1` despite `AttestBackQ.deliverVerify false`; `rollbackEnv` (`4` calls, `0 ∉ C`) triggers stale
   unseal with probability `1` on `fplatQuoteNoCounter` and refutes `ucWithinCalls`
   indistinguishability below `1` (`4 ≤ q`); `corruptUnsealProbeEnv` (`1` call, `0 ∈ C`, satisfies
   `AttestAvoidsUnseal`) breaks `attestSealIsolationGame` with advantage `1` for `p₀ ≠ p₁`.

## Scope and model conventions

Statistical, static-corruption, pull-port UC model; inherits all deviations of `Attestation.lean`
from Pass–Shi–Tramèr (EUROCRYPT 2017): non-executing `EnclaveRecord.prog` tags, local two-party
`IdealFunctionality`, static platform corruption `0 ∈ C` collapsing host OS and hardware signing key
(no per-enclave corruption), and an idealized plaintext in-memory storage registry (no AEAD/MAC
sealing). Unforgeability is **existential** (not strong) and holds only under registered `(pk, hk)`.
`attestPostSealState` seeds `AttestState` before `corruptRouter` to expose a pre-sealed payload to
party `0`'s routed port when `0 ∈ C`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Attestation.AttestSecurityEvent`,
  `Cslib.Crypto.Protocols.UC.Attestation.AttestAnsweredVerify`,
  `Cslib.Crypto.Protocols.UC.Attestation.AttestMonitorState`,
  `Cslib.Crypto.Protocols.UC.Attestation.AttestMonitorState.event`,
  `Cslib.Crypto.Protocols.UC.Attestation.AttestMonitorState.input`,
  `Cslib.Crypto.Protocols.UC.Attestation.AttestMonitorState.backdoor`,
  `Cslib.Crypto.Protocols.UC.Attestation.fplatQuoteMonitor`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestEventGame`
* `Cslib.Crypto.Protocols.UC.Attestation.AttestAvoidsUnseal`,
  `Cslib.Crypto.Protocols.UC.Attestation.redactSealOutput`,
  `Cslib.Crypto.Protocols.UC.Attestation.redactSealEnv`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestPostSealState`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestSealIsolationGame`
* `Cslib.Crypto.Protocols.UC.Attestation.attestCorruptForgeEnv`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestQuotedAcceptEnv`,
  `Cslib.Crypto.Protocols.UC.Attestation.corruptUnsealProbeEnv`

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.exec_fplatQuoteWith_isQueryBounded_of_coinCost`,
  `Cslib.Crypto.Protocols.UC.Attestation.exec_fplatQuoteWith_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Attestation.exec_fplatQuoteWith_dummy_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Attestation.fplatQuoteMonitor_isBounded`
* `Cslib.Crypto.Protocols.UC.Attestation.execMachine_fplatQuoteWith_inv`,
  `Cslib.Crypto.Protocols.UC.Attestation.execMachine_fplatQuoteWith_epoch_mono`,
  `Cslib.Crypto.Protocols.UC.Attestation.execMachine_fplatQuoteWith_prog_eq`,
  `Cslib.Crypto.Protocols.UC.Attestation.execMachine_fplatQuoteWith_epoch_le_add`,
  `Cslib.Crypto.Protocols.UC.Attestation.unseal_fplatQuoteWith_of_eq_some`
* `Cslib.Crypto.Protocols.UC.Attestation.exec_fplatQuoteMonitor_eq`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestEventGame_dummyAdversary`,
  `Cslib.Crypto.Protocols.UC.Attestation.fplatQuoteWith_unforgeable_succWithin`,
  `Cslib.Crypto.Protocols.UC.Attestation.fplatQuoteWith_unsealIntegrity_succWithin`,
  `Cslib.Crypto.Protocols.UC.Attestation.fplatQuote_unsealFresh_succWithin`
* `Cslib.Crypto.Protocols.UC.Attestation.exec_fplatQuoteWith_redactSealEnv_eq`,
  `Cslib.Crypto.Protocols.UC.Attestation.fplatQuoteWith_redactSeal_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestSealIsolationGame_eq`,
  `Cslib.Crypto.Protocols.UC.Attestation.fplatQuoteWith_sealIsolation_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.Attestation.attestCorruptForgeEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Attestation.succProbability_attestCorruptForgeEnv_eq_one`,
  `Cslib.Crypto.Protocols.UC.Attestation.not_fplatQuoteWith_unforgeable_succWithin_of_mem`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestQuotedAcceptEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Attestation.succProbability_attestQuotedAcceptEnv_eq_one`,
  `Cslib.Crypto.Protocols.UC.Attestation.rollbackEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Attestation.succProbability_rollbackEnv_staleUnseal_eq_one`,
  `Cslib.Crypto.Protocols.UC.Attestation.not_fplatQuoteNoCounter_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.Attestation.corruptUnsealProbeEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Attestation.corruptUnsealProbeEnv_avoidsUnseal`,
  `Cslib.Crypto.Protocols.UC.Attestation.advantage_corruptUnsealProbeEnv_eq_one`,
  `Cslib.Crypto.Protocols.UC.Attestation.not_fplatQuoteWith_sealIsolation_of_mem`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model background only.
* Background context: R. Pass, E. Shi, and F. Tramèr, *Formal Abstractions for Attested Execution
  Secure Processors*, EUROCRYPT 2017.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc lookup_map_pair map_pair_upsertAssoc)
open scoped NNReal

variable {AdvQ AdvR : Type}

/-! ### 1. Concrete call and closed-execution budgets -/

/-- **Private-sample-only closed execution budget:** `exec` on `fplatQuoteWith checkEpoch` costs
`≤ cInit + cZ` when `(A κ C).init` uses `≤ cInit` samples, each `A` step uses `≤ cA` samples, and
`Z κ z` costs `≤ cZ` (`1` per sample, `0` per party query, `cA` per adversary query). -/
theorem exec_fplatQuoteWith_isQueryBounded_of_coinCost (checkEpoch : Bool)
    {A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR}
    {C : Finset (Fin 2)} {Z : Environment 2 AttestInput AttestOutput AdvQ AdvR}
    {κ cInit cA cZ : ℕ} {z : List Bool} (hInit : OracleComp.IsQueryBounded (A κ C).init cInit)
    (hA : ∀ a sA, OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (((A κ C).handle a).run sA) cA)
    (hZ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) (fun _ => cA))) (Z κ z) cZ) :
    (exec (fplatQuoteWith checkEpoch).toProtocol A C Z κ z).IsQueryBounded (cInit + cZ) := by
  have hrun : ∀ {ι α : Type} {E : ι → Type} (M : Machine OracleSpec.empty E) {cost : ι → ℕ}
      {prog : ProbOracleComp E α} {n : ℕ},
      (∀ q s, OracleComp.IsQueryBounded ((M.handle q).run s) (cost q)) →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) cost) prog n →
      ∀ s, OracleComp.IsQueryBounded (M.runFrom prog s) n := fun {_ _ _} M {_ _ _} hM hp s =>
    OracleComp.IsCostBounded.run_interpret (fun q s' => by
      rcases q with k | j
      · change OracleComp.IsQueryBounded
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') 1
        rw [StateT.run_lift, bind_pure_comp]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k))
      · exact hM j s') hp s
  let F := fplatQuoteWith checkEpoch
  have hR := isBounded_routeCorrupt C (fplatQuoteWith_isBounded checkEpoch κ C)
  have hMInit : (execMachine F.toProtocol A κ C).init.IsQueryBounded cInit := by
    rw [execMachine_ideal_init_of_pure F A κ C rfl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hInit
  refine Machine.isQueryBounded_closeProgram
    ((Machine.isQueryBounded_sample hMInit).bind fun st₀ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (hrun (execMachine F.toProtocol A κ C) (fun q st => ?_) hZ st₀))
  rcases q with ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem F.toProtocol A κ C hi]
      exact .pure _ 0
    · rw [execMachine_ideal_handle_inl_of_pure F A κ C hi x st rfl]
      exact .pure _ 0
  · rw [execMachine_handle_inr]
    have hLift : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (liftNet (n := 2) (In := AttestInput) (Out := AttestOutput)
          (((A κ C).handle a).run st.1)) cA :=
      OracleComp.IsCostBounded.interpret (fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr q => OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))) (hA a st.1)
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (hrun (corruptRouter C (F.toProtocol κ C)) hR.2 hLift st.2)

/-- **Tight closed-execution budget:** `qA + qZ * max 1 qA` calls under `ucWithinCalls`. -/
theorem exec_fplatQuoteWith_isQueryBounded (checkEpoch : Bool)
    {A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR}
    {C : Finset (Fin 2)} {Z : Environment 2 AttestInput AttestOutput AdvQ AdvR}
    {κ qA qZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded qA)
    (hZ : ucWithinCalls κ qZ ⟨C, Z, z⟩) :
    (exec (fplatQuoteWith checkEpoch).toProtocol A C Z κ z).IsQueryBounded
      (qA + qZ * max 1 qA) :=
  exec_fplatQuoteWith_isQueryBounded_of_coinCost checkEpoch hA.1
    (fun a sA => (hA.2 a sA).of_le fun q => by cases q <;> simp)
    (OracleComp.IsQueryBounded.isCostBounded_mul_of_forall_le hZ fun q => by
      rcases q with _ | (_ | _) <;> simp)

/-- Against `dummyAdversary`, `exec` on `fplatQuoteWith checkEpoch` costs only `Z`'s samples. -/
theorem exec_fplatQuoteWith_dummy_isQueryBounded (checkEpoch : Bool) {C : Finset (Fin 2)}
    {Z : Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR)}
    {κ cZ : ℕ} {z : List Bool}
    (hZ : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) (Z κ z) cZ) :
    (exec (fplatQuoteWith checkEpoch).toProtocol (dummyAdversary 2 _ _) C Z κ z).IsQueryBounded
      cZ := by
  simpa only [Nat.zero_add] using
    exec_fplatQuoteWith_isQueryBounded_of_coinCost (cInit := 0) (cA := 0) checkEpoch
      (A := dummyAdversary 2 _ _) (.pure _ 0) (fun a sA => by
        change OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
          ((StateT.lift (ProbOracleComp.query a)).run sA) 0
        rw [StateT.run_lift, bind_pure_comp]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr a)))
      (hZ.of_le fun q => by rcases q with _ | (_ | _) <;> simp)

/-! ### 2. Lifted execution invariants, epoch bounds, and unseal integrity -/

private theorem measure_le_of_runFrom {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {cost : ι → ℕ} {prog : ProbOracleComp E α} {n : ℕ}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog n) (size : M.State → ℕ)
    (hstep : ∀ q s r s', (r, s') ∈ (Machine.closeEval ((M.handle q).run s)).support →
      size s' ≤ size s + cost q)
    {s s' : M.State} {a : α} (hmem : (a, s') ∈ (Machine.closeEval (M.runFrom prog s)).support) :
    size s' ≤ size s + n := by
  rw [Machine.closeEval_runFrom_eq_interpret] at hmem
  refine hprog.measure_le _ size (fun q st r st' hr => ?_) hmem
  rcases q with k | q
  · change (r, st') ∈ (Machine.closeEval ((M.handler (.inl k)).run st)).support at hr
    rw [Machine.closeEval_handler_coin] at hr
    supp_cases hr with ⟨_, _, rfl, rfl⟩
    simp
  · exact hstep q st r st' hr

/-- `AttestState.Inv` lifted across every `execMachine` run of `fplatQuoteWith checkEpoch`. -/
theorem execMachine_fplatQuoteWith_inv {α : Type} (checkEpoch : Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 AttestInput AttestOutput AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State}
    (hs₀ : st₀.2.Inv) {a : α} (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.Inv :=
  execMachine_ideal_inv_of_pure (fplatQuoteWith checkEpoch) A κ C (fun _ _ _ => rfl)
    (fun _ _ => rfl) AttestState.Inv (fun i x _ h => h.onInputWith checkEpoch i x)
    (fun q _ h => h.onBackdoor q) prog hs₀ hx

/-- **Execution-level epoch monotonicity:** `enclaveEpoch eid` is nondecreasing on `execMachine`. -/
theorem execMachine_fplatQuoteWith_epoch_mono {α : Type} (checkEpoch : Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (eid : List Bool)
    (prog : ProbOracleComp (execSpec 2 AttestInput AttestOutput AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State} {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).runFrom prog st₀)).support) :
    st₀.2.enclaveEpoch eid ≤ st₁.2.enclaveEpoch eid :=
  execMachine_ideal_rel_of_pure (fplatQuoteWith checkEpoch) A κ C (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun s₁ s₂ => s₁.enclaveEpoch eid ≤ s₂.enclaveEpoch eid)
    (fun _ => le_rfl) (fun h₁ h₂ => h₁.trans h₂)
    (fun i x s => AttestState.epoch_le_of_onInputWith checkEpoch i x s eid)
    (fun q s => AttestState.epoch_le_of_onBackdoor q s eid) prog st₀ hx

/-- **Execution-level write-once tag immutability:** installed `eid` keeps tag `r.prog`. -/
theorem execMachine_fplatQuoteWith_prog_eq {α : Type} (checkEpoch : Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) {eid : List Bool} {r : EnclaveRecord}
    (prog : ProbOracleComp (execSpec 2 AttestInput AttestOutput AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State}
    (hr : st₀.2.getEnclave eid = some r) {a : α} (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).runFrom prog st₀)).support) :
    ∃ r', st₁.2.getEnclave eid = some r' ∧ r'.prog = r.prog :=
  execMachine_ideal_inv_of_pure (fplatQuoteWith checkEpoch) A κ C (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun s => ∃ r', s.getEnclave eid = some r' ∧ r'.prog = r.prog)
    (fun i x _ ⟨_, h1, h2⟩ =>
      let ⟨r'', hr'', hp''⟩ := AttestState.prog_eq_of_onInputWith checkEpoch i x h1
      ⟨r'', hr'', hp''.trans h2⟩)
    (fun q (s : AttestState) ⟨r', h1, h2⟩ =>
      ⟨r', by rwa [show (fplatQuoteOnBackdoor q s).2.getEnclave eid = s.getEnclave eid by
        simp [AttestSlots.getEnclave, fplatQuoteOnBackdoor_enclaves]], h2⟩)
    prog ⟨r, hr, rfl⟩ hx

/-- **Per-enclave epoch growth (`0 ∉ C`):** `eid`'s epoch grows by at most `qSeal` seals. -/
theorem execMachine_fplatQuoteWith_epoch_le_add {α : Type} (checkEpoch : Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (eid : List Bool) {qSeal : ℕ}
    (prog : ProbOracleComp (execSpec 2 AttestInput AttestOutput AdvQ AdvR) α)
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun
      | .inl (i, .sealState eid' _) => if i = 0 ∧ eid' = eid then 1 else 0 | _ => 0) prog qSeal)
    {st₀ st₁ : (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State} {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.enclaveEpoch eid ≤ st₀.2.enclaveEpoch eid + qSeal := by
  let F := fplatQuoteWith checkEpoch
  refine measure_le_of_runFrom (execMachine F.toProtocol A κ C) hprog
    (fun st => st.2.enclaveEpoch eid) (fun q st _ _ hr => ?_) hx
  rcases q with ⟨i, x⟩ | aq
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem F.toProtocol A κ C hi] at hr
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hr)
      exact Nat.le_add_right _ _
    · rw [execMachine_ideal_handle_inl_of_pure F A κ C hi x st rfl] at hr
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hr)
      fin_cases i
      · cases x with
        | install e _ =>
          cases hg : st.2.getEnclave e with
          | some _ => simp [hg]
          | none =>
            simp only [Fin.zero_eta, AttestSlots.onInput_zero,
              AttestSlots.onHost_install_none _ _ _ _ _ hg, AttestSlots.enclaveEpoch_setEnclave,
              Nat.add_zero]
            split_ifs <;> omega
        | sealState e _ =>
          cases hg : st.2.getEnclave e with
          | none => simp [hg]
          | some rec =>
            simp only [Fin.zero_eta, AttestSlots.onInput_zero,
              AttestSlots.onHost_sealState_some _ _ _ _ _ rec hg, AttestSlots.enclaveEpoch,
              AttestSlots.getEnclave, AttestSlots.setEnclave, lookup_upsertAssoc, true_and]
            by_cases he : eid = e
            · subst he
              simp [show st.2.enclaves.lookup eid = some rec from hg]
            · simp [he, Ne.symm he]
        | _ =>
          simp only [Fin.zero_eta, AttestSlots.onInput_zero, AttestSlots.onHost, Nat.add_zero]
          (try split) <;> (try split_ifs) <;>
            simp [AttestSlots.enclaveEpoch, AttestSlots.getEnclave]
      · cases x <;> simp [AttestSlots.enclaveEpoch, AttestSlots.getEnclave]
  · rw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hr
    rcases hr with ⟨⟨⟨_, _⟩, s'⟩, hz, hpair⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj hpair
    have heq : s'.enclaves = st.2.enclaves :=
      corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom F κ C
        (fun s => s.enclaves = st.2.enclaves) (fun i x s hi hs y hy => by
          fin_cases i
          · exact (h0 hi).elim
          · have hy' : y = fplatQuoteOnInputWith checkEpoch 1 x s :=
              (PMF.mem_support_pure_iff _ _).mp (by simpa [F, fplatQuoteWith, StateT.run] using hy)
            exact (congrArg (fun r : _ × AttestState => r.2.enclaves) hy').trans
              ((AttestSlots.onVerifier_enclaves _ _).trans hs))
        (fun bq s hs y hy => by
          have hy' : y = fplatQuoteOnBackdoor bq s :=
            (PMF.mem_support_pure_iff _ _).mp (by simpa [F, fplatQuoteWith, StateT.run] using hy)
          exact (congrArg (fun r : _ × AttestState => r.2.enclaves) hy').trans
            ((fplatQuoteOnBackdoor_enclaves bq s).trans hs))
        (((A κ C).handle aq).run st.1) rfl hz
    simp [AttestSlots.enclaveEpoch, AttestSlots.getEnclave, heq]

/-- **Single-step storage-ledger integrity:** an accepted `unsealState eid blob` lies in
`s.sealedBlobs`, binds `eid`, `p`, and `r.prog`, and matches `r.epoch` when `checkEpoch = true`. -/
theorem unseal_fplatQuoteWith_of_eq_some {checkEpoch : Bool} {s : AttestState}
    {eid p : List Bool} {blob : SealedBlob}
    (hacc : (fplatQuoteOnInputWith checkEpoch 0 (.unsealState eid blob) s).1 =
      some (.unsealed (some p))) :
    blob ∈ s.sealedBlobs ∧ blob.eid = eid ∧ blob.payload = p ∧
      ∃ r, s.getEnclave eid = some r ∧ r.prog = blob.prog ∧
        (checkEpoch = true → blob.epoch = r.epoch) := by
  dsimp only [fplatQuoteOnInputWith, AttestSlots.onInput_zero, AttestSlots.onHost] at hacc
  rcases hget : s.getEnclave eid with _ | r
  · simp [hget] at hacc
  · simp only [hget] at hacc
    split_ifs at hacc with hcond
    · simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, Bool.or_eq_true,
        Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hmem, heid⟩, hprog⟩, hep⟩
      have hp := Option.some.inj (AttestOutput.unsealed.inj (Option.some.inj hacc))
      exact ⟨hmem, heid, hp, r, rfl, hprog.symm, fun hc => hep.resolve_left (by simp [hc])⟩
    · simp at hacc

/-! ### 3. Non-interfering security monitor and `0`-error `Game.SuccWithin` bounds -/

/-- Security failure events monitored on `fplatQuoteMonitor`. -/
inductive AttestSecurityEvent : Type
  /-- `verified true` under registered `(pk, hk)` for an unquoted or wrong-`prog` claim. -/
  | forgery
  /-- `unsealed (some p)` for an unemitted, tampered, cross-enclave, or wrong-`prog` blob. -/
  | badUnseal
  /-- `unsealed (some p)` whose epoch or payload differs from the enclave's current state. -/
  | staleUnseal
  deriving DecidableEq, Repr

/-- Ghost record of the request in `AttestSlots.verifyOut` and its delivery-time quote status. -/
structure AttestAnsweredVerify : Type where
  /-- Answered verification request. -/
  req : VerifyRequest
  /-- Snapshot of `hasQuotedStmt quoteLog req.stmt` at `deliverVerify` time. -/
  quotedAtDelivery : Bool
  deriving DecidableEq, Repr

/-- State of `fplatQuoteMonitor`: underlying `AttestState`, ghost logs, and sticky event flags. -/
structure AttestMonitorState : Type where
  /-- Underlying `fplatQuoteWith` state. -/
  attest : AttestState
  /-- Request whose verdict currently sits in `attest.verifyOut`, if any. -/
  lastVerify : Option AttestAnsweredVerify := none
  /-- Ghost log of blobs emitted by `sealState` on party `0`, newest first. -/
  sealedHistory : List SealedBlob := []
  /-- Sticky flag for `AttestSecurityEvent.forgery`. -/
  forged : Bool := false
  /-- Sticky flag for `AttestSecurityEvent.badUnseal`. -/
  badUnseal : Bool := false
  /-- Sticky flag for `AttestSecurityEvent.staleUnseal`. -/
  staleUnseal : Bool := false
  deriving DecidableEq, Repr

/-- Read the Boolean failure flag selected by `ev` from `AttestMonitorState`. -/
@[expose] def AttestMonitorState.event (s : AttestMonitorState) : AttestSecurityEvent → Bool
  | .forgery => s.forged
  | .badUnseal => s.badUnseal
  | .staleUnseal => s.staleUnseal

/-- Party-port transition of `fplatQuoteMonitor checkEpoch`, updating ghost logs and flags. -/
@[expose] def AttestMonitorState.input (checkEpoch : Bool) (i : Fin 2) (x : AttestInput)
    (s : AttestMonitorState) : Option AttestOutput × AttestMonitorState :=
  let (out, att') := fplatQuoteOnInputWith checkEpoch i x s.attest
  let next :=
    if i = 0 then
      match x, out with
      | .sealState _ _, some (.sealed (some blob)) =>
        { s with attest := att', sealedHistory := blob :: s.sealedHistory }
      | .unsealState eid blob, some (.unsealed (some p)) =>
        let ok := s.sealedHistory.contains blob && blob.eid == eid &&
          (s.attest.getEnclave eid).map EnclaveRecord.prog == some blob.prog && blob.payload == p
        let stale := match s.attest.getEnclave eid with
          | some r => blob.epoch != r.epoch || r.sealed != some p
          | none => true
        { s with attest := att', badUnseal := s.badUnseal || !ok,
                 staleUnseal := s.staleUnseal || stale }
      | _, _ => { s with attest := att' }
    else
      match x, s.attest.verifyOut, s.lastVerify with
      | .verify _ _ _ _, _, _ =>
        { s with attest := att',
                 lastVerify := if s.attest.pendingVerify.isNone then none else s.lastVerify }
      | .pollVerify, some b, some ans =>
        let req := ans.req
        let mp := s.attest.params == some (req.pk, req.hk)
        let badQ := !ans.quotedAtDelivery || !hasQuotedStmt s.attest.quoteLog req.stmt ||
          (s.attest.getEnclave req.stmt.eid).map EnclaveRecord.prog != some req.stmt.prog
        { s with attest := att', forged := s.forged || (b && mp && badQ) }
      | _, _, _ => { s with attest := att' }
  (out, next)

/-- Backdoor transition of `fplatQuoteMonitor`, snapshotting `hasQuotedStmt` on `deliverVerify`. -/
@[expose] def AttestMonitorState.backdoor (q : AttestBackQ) (s : AttestMonitorState) :
    AttestBackR × AttestMonitorState :=
  let (r, att') := fplatQuoteOnBackdoor q s.attest
  let last' := match q, s.attest.pendingVerify with
    | .deliverVerify _, some req =>
      some { req := req, quotedAtDelivery := hasQuotedStmt s.attest.quoteLog req.stmt }
    | _, _ => s.lastVerify
  (r, { s with attest := att', lastVerify := last' })

/-- Instrumented `fplatQuoteWith checkEpoch` with identical replies and `AttestState` steps. -/
@[expose] def fplatQuoteMonitor (checkEpoch : Bool) :
    IdealFunctionality 2 AttestInput AttestOutput AttestBackQ AttestBackR where
  State := AttestMonitorState
  init _ C := pure { attest := { platformCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x s := pure (AttestMonitorState.input checkEpoch i x s)
  onBackdoor q s := pure (AttestMonitorState.backdoor q s)

/-- `fplatQuoteMonitor checkEpoch` makes zero oracle calls per activation. -/
theorem fplatQuoteMonitor_isBounded (checkEpoch : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fplatQuoteMonitor checkEpoch).toProtocol κ C).IsBounded 0 :=
  ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩

/-- Concrete game running `fplatQuoteMonitor checkEpoch` against `A` and `Z`, reading flag `ev`. -/
@[expose] noncomputable def attestEventGame (checkEpoch : Bool) (ev : AttestSecurityEvent)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (fplatQuoteMonitor checkEpoch).toProtocol A κ C
  M.init.eval.bind fun st₀ =>
    (Machine.closeEval (M.runFrom (Z κ z) st₀)).map fun (_, (_, s)) => s.event ev

/-- `fplatQuoteMonitor checkEpoch` has the same `exec` program as `fplatQuoteWith checkEpoch`. -/
theorem exec_fplatQuoteMonitor_eq (checkEpoch : Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    exec (fplatQuoteMonitor checkEpoch).toProtocol A C Z κ z =
      exec (fplatQuoteWith checkEpoch).toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z AttestMonitorState.attest
    (by simp [IdealFunctionality.toProtocol, fplatQuoteWith, fplatQuoteMonitor]) fun q s => ?_
  rcases q with ⟨i, x⟩ | _ <;>
    simp only [IdealFunctionality.toProtocol, fplatQuoteWith, fplatQuoteMonitor, StateT.run,
      ProbOracleComp.sample_pure, map_pure]
  · dsimp only [AttestMonitorState.input, Prod.map, id_eq]
    split_ifs <;> split <;> rfl
  · rfl

/-- `attestEventGame` against `dummyAdversary` collapses to `corruptRouter` directly. -/
theorem attestEventGame_dummyAdversary (checkEpoch : Bool) (ev : AttestSecurityEvent)
    (C : Finset (Fin 2)) (z : List Bool) (Z : Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR)) (κ : ℕ) :
    attestEventGame checkEpoch ev (dummyAdversary 2 _ _) C z Z κ =
      (Machine.closeEval ((corruptRouter C ((fplatQuoteMonitor checkEpoch).toProtocol κ C)).runFrom
        (Z κ z) { attest := { platformCorrupt := decide ((0 : Fin 2) ∈ C) } })).map
        fun res => res.2.event ev := by
  refine (eval_execMachine_dummyAdversary_runFrom (fplatQuoteMonitor checkEpoch).toProtocol
    κ C (Z κ z) (fun res => res.2.event ev)).trans ?_
  simp only [IdealFunctionality.toProtocol, fplatQuoteMonitor, ProbComp.eval_pure, PMF.pure_bind]
  rfl

private def ForgeLastOk (s : AttestMonitorState) : Prop :=
  ∀ ⦃ans⦄, s.lastVerify = some ans → s.attest.verifyOut = some true →
    (s.attest.params = some (ans.req.pk, ans.req.hk) →
      ans.quotedAtDelivery = true ∧ hasQuotedStmt s.attest.quoteLog ans.req.stmt = true) ∧
    (s.attest.params = none → hasAcceptedParams s.attest.verifyTable ans.req.pk ans.req.hk = true)

private theorem forgeLastOk_onBackdoor (q : AttestBackQ) {s : AttestMonitorState}
    (hc : s.attest.platformCorrupt = false) (hl : ForgeLastOk s) :
    ForgeLastOk (AttestMonitorState.backdoor q s).2 := by
  intro ans hL hV
  cases q with
  | deliverVerify ok =>
    cases hp : s.attest.pendingVerify with
    | none =>
      simp only [AttestMonitorState.backdoor, fplatQuoteOnBackdoor, hp] at hL hV ⊢
      exact hl hL hV
    | some req =>
      simp only [AttestMonitorState.backdoor, fplatQuoteOnBackdoor, hp, Option.some.injEq]
        at hL hV ⊢
      subst hL
      rcases s.attest.verdict_spec req ok with ⟨hpar, hm, -⟩ | ⟨-, -, -, he⟩ | ⟨-, hn2, htbl⟩
      · exact ⟨fun _ => ⟨hasQuotedStmt_iff.2 ⟨_, hm⟩, hasQuotedStmt_iff.2 ⟨_, hm⟩⟩,
          fun hn => nomatch hn.symm.trans hpar⟩
      · simp [he] at hV
      · refine ⟨fun h => ⟨hasQuotedStmt_iff.2 (hn2 h hc), hasQuotedStmt_iff.2 (hn2 h hc)⟩,
          fun _ => ?_⟩
        rcases htbl with ⟨_, hlk, he⟩ | ⟨-, he⟩ <;> simp only [he] at hV ⊢
        · exact hasAcceptedParams_iff.2 ⟨_, _, mem_of_lookupAttestVerify (hV ▸ hlk)⟩
        · exact hasAcceptedParams_iff.2 ⟨req.stmt, req.quote, by simp [hV]⟩
  | deliverKeyGen pk hk =>
    dsimp only [AttestMonitorState.backdoor, fplatQuoteOnBackdoor] at hL hV ⊢
    split_ifs at hV ⊢ with hcond
    · rw [Bool.and_eq_true, AttestState.acceptsParams_iff] at hcond
      rcases hcond with ⟨-, hnone, hcor⟩
      refine ⟨fun hp => ?_, fun hn => nomatch hn⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      exact absurd ((hl hL hV).2 hnone) (by simp [hcor.resolve_left (by simp [hc])])
    · exact hl hL hV
  | deliverQuote _ =>
    dsimp only [AttestMonitorState.backdoor, fplatQuoteOnBackdoor] at hL hV ⊢
    cases hpa : s.attest.pendingAttest <;> simp only [hpa] at hV ⊢ <;> (try split_ifs at hV ⊢)
    all_goals try exact hl hL hV
    exact ⟨fun hp => ((hl hL hV).1 hp).imp_right fun h2 =>
      hasQuotedStmt_iff.2 ((hasQuotedStmt_iff.1 h2).imp fun _ => List.mem_cons_of_mem _),
      (hl hL hV).2⟩
  | _ => exact hl hL hV

/-- **Concrete `0`-error existential quote unforgeability (`0 ∉ C`):** verifier `1` never polls
`verified true` under registered `(pk, hk)` for an unquoted or wrong-`prog` claim. -/
theorem fplatQuoteWith_unforgeable_succWithin {Resource : Type*} (checkEpoch : Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 AttestInput AttestOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (attestEventGame checkEpoch .forgery A C z) Within (fun _ _ => 0) := by
  let P (s : AttestMonitorState) : Prop :=
    s.attest.Inv ∧ s.attest.platformCorrupt = false ∧ s.forged = false ∧ ForgeLastOk s
  refine Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    execMachine_ideal_obs_eq_pure_false_of_inv (fplatQuoteMonitor checkEpoch) A κ C (Z κ z)
      (fun s => s.event .forgery) (fun _ _ _ => rfl) (fun _ _ => rfl) P
      (fun _ hst₀ => (mem_support_execMachine_ideal_init_of_pure rfl hst₀).symm ▸
        ⟨AttestState.inv_init _, decide_eq_false h0, rfl, fun _ h => by cases h⟩)
      (fun i x s ⟨hinv, hc, hf, hl⟩ => ?_) (fun q s ⟨hinv, hc, hf, hl⟩ => ⟨hinv.onBackdoor q,
        (fplatQuoteOnBackdoor_platformCorrupt q s.attest).trans hc, hf,
        forgeLastOk_onBackdoor q hc hl⟩) (fun _ ⟨_, _, hf, _⟩ => hf)
  have hi' := hinv.onInputWith checkEpoch i x
  fin_cases i
  · have hvo : (fplatQuoteOnInputWith checkEpoch 0 x s.attest).2.verifyOut =
        s.attest.verifyOut := by
      cases x <;> dsimp only [fplatQuoteOnInputWith, AttestSlots.onInput_zero, AttestSlots.onHost]
      all_goals split <;> (try split_ifs) <;> rfl
    simp only [AttestMonitorState.input, Fin.zero_eta, ↓reduceIte]
    split <;> exact ⟨hi', hc, hf, fun _ hL hV => hl hL (hvo.symm.trans hV)⟩
  · simp only [AttestMonitorState.input, Fin.mk_one, one_ne_zero, ↓reduceIte]
    cases x with
    | verify _ _ _ _ =>
      cases hp : s.attest.pendingVerify with
      | none => exact ⟨hi', hc, hf, fun _ hL => by simp at hL⟩
      | some _ => exact ⟨hi', hc, hf, fun _ hL hV => hl (by simpa [hp] using hL)
          (by simpa [fplatQuoteOnInputWith, AttestSlots.onVerifier, hp] using hV)⟩
    | pollVerify =>
      rcases hv : s.attest.verifyOut with _ | b <;> rcases hlv : s.lastVerify with _ | ans <;>
        dsimp only [P, fplatQuoteOnInputWith, AttestSlots.onInput_one,
          AttestSlots.onVerifier_pollVerify]
      all_goals try exact ⟨hinv, hc, hf, fun _ hL hV => hl (hlv.trans hL) hV⟩
      refine ⟨hinv, hc, ?_, fun _ hL hV => hl (hlv.trans hL) hV⟩
      cases b with
      | false => simp [hf]
      | true =>
        by_cases hpar : s.attest.params = some (ans.req.pk, ans.req.hk)
        · obtain ⟨hqd, hqs⟩ := (hl hlv hv).1 hpar
          obtain ⟨r, hr, hpr⟩ := let ⟨_, hq⟩ := hasQuotedStmt_iff.1 hqs
            hinv.quotedInstalled _ _ hq
          simp [hf, hpar, hqd, hqs, hr, hpr]
        · simp [hf, hpar]
    | _ => exact ⟨hi', hc, hf, hl⟩

private theorem sealMon_eq_pure_false (checkEpoch : Bool) (ev : AttestSecurityEvent)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (hobs : ∀ s : AttestMonitorState, s.badUnseal = false →
      (checkEpoch = true → s.staleUnseal = false) → s.event ev = false)
    (z : List Bool) (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ) :
    attestEventGame checkEpoch ev A C z Z κ = PMF.pure false := by
  let P (s : AttestMonitorState) : Prop :=
    s.attest.Inv ∧ s.sealedHistory = s.attest.sealedBlobs ∧
      s.badUnseal = false ∧ (checkEpoch = true → s.staleUnseal = false)
  refine execMachine_ideal_obs_eq_pure_false_of_inv (fplatQuoteMonitor checkEpoch) A κ C (Z κ z)
    (fun s => s.event ev) (fun _ _ _ => rfl) (fun _ _ => rfl) P
    (fun _ hst₀ => (mem_support_execMachine_ideal_init_of_pure rfl hst₀).symm ▸
      ⟨AttestState.inv_init _, rfl, rfl, fun _ => rfl⟩)
    (fun i x s ⟨hinv, hhist, hbad, hstale⟩ => ?_)
    (fun q s ⟨hinv, hhist, hbad, hstale⟩ => ⟨hinv.onBackdoor q, ?_, hbad, hstale⟩)
    (fun s ⟨_, _, hbad, hstale⟩ => hobs s hbad hstale)
  · fin_cases i
    · have hinv' := hinv.onInputWith checkEpoch 0 x
      cases x with
      | sealState eid _ =>
        cases hg : s.attest.getEnclave eid with
        | none =>
          simp only [P, AttestMonitorState.input, Fin.zero_eta, ↓reduceIte, fplatQuoteOnInputWith,
            AttestSlots.onInput_zero, AttestSlots.onHost_sealState_none _ _ _ _ _ hg]
          exact ⟨hinv, hhist, hbad, hstale⟩
        | some r =>
          simp only [P, AttestMonitorState.input, Fin.zero_eta, ↓reduceIte, fplatQuoteOnInputWith,
            AttestSlots.onInput_zero, AttestSlots.onHost_sealState_some _ _ _ _ _ r hg] at hinv' ⊢
          exact ⟨hinv', congrArg (_ :: ·) hhist, hbad, hstale⟩
      | unsealState eid blob =>
        simp only [AttestMonitorState.input, Fin.zero_eta, ↓reduceIte]
        rcases hout : (fplatQuoteOnInputWith checkEpoch 0 (.unsealState eid blob) s.attest).1 with
          _ | (_ | _ | _ | (_ | p) | _ | _)
        all_goals try exact ⟨hinv', by simpa [fplatQuoteOnInputWith] using hhist, hbad, hstale⟩
        obtain ⟨hmem, heid, hp, r, hr, hpr, hep⟩ := unseal_fplatQuoteWith_of_eq_some hout
        refine ⟨hinv', by simpa [fplatQuoteOnInputWith] using hhist,
          by simp [hbad, hhist, hmem, heid, hr, hpr, hp], fun hc => ?_⟩
        obtain ⟨r', hr', hcur⟩ := unseal_fplatQuote_eq_current hinv (hc ▸ hout)
        obtain rfl := Option.some.inj (hr.symm.trans hr')
        simp [hstale hc, hr, hep hc, hcur]
      | _ =>
        refine ⟨hinv', ?_, hbad, hstale⟩
        simp only [AttestMonitorState.input, Fin.zero_eta, ↓reduceIte, fplatQuoteOnInputWith,
          AttestSlots.onInput_zero, AttestSlots.onHost]
        (try split) <;> (try split_ifs) <;> exact hhist
    · have hinv' := hinv.onInputWith checkEpoch 1 x
      have hsb : (fplatQuoteOnInputWith checkEpoch 1 x s.attest).2.sealedBlobs =
          s.attest.sealedBlobs := by
        cases x <;>
          dsimp only [fplatQuoteOnInputWith, AttestSlots.onInput_one, AttestSlots.onVerifier]
        split_ifs <;> rfl
      simp only [AttestMonitorState.input, Fin.mk_one, one_ne_zero, ↓reduceIte]
      split <;> exact ⟨hinv', hhist.trans hsb.symm, hbad, hstale⟩
  · cases q <;> dsimp only [AttestMonitorState.backdoor, fplatQuoteOnBackdoor]
    all_goals (try split) <;> (try split_ifs) <;> exact hhist

/-- **Concrete `0`-error sealed-blob integrity:** `unsealState` never accepts an unemitted,
tampered, cross-enclave, or wrong-`prog` blob (all `checkEpoch`, `A`, `C`, `Within`). -/
theorem fplatQuoteWith_unsealIntegrity_succWithin {Resource : Type*} (checkEpoch : Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 AttestInput AttestOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (attestEventGame checkEpoch .badUnseal A C z) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    sealMon_eq_pure_false checkEpoch .badUnseal A C (fun _ hb _ => hb) z Z κ

/-- **Concrete `0`-error sealed-blob freshness (`fplatQuote`):** no stale-epoch unseal accepts. -/
theorem fplatQuote_unsealFresh_succWithin {Resource : Type*}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 AttestInput AttestOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (attestEventGame true .staleUnseal A C z) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    sealMon_eq_pure_false true .staleUnseal A C (fun _ _ hs => hs rfl) z Z κ

/-! ### 4. Sealed-payload hiding and post-seal enclave isolation (`IndistinguishableWithin`) -/

/-- `prog` never queries honest party `0`'s `unsealState target _` port. -/
@[expose] def AttestAvoidsUnseal {α : Type} (target : List Bool)
    (prog : ProbOracleComp (execSpec 2 AttestInput AttestOutput AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (fun | .inl (i, .unsealState eid _) => i ≠ 0 ∨ eid ≠ target | _ => True) prog

/-- Erase `payload` of `.sealed (some blob)` when `blob.eid = target`, keeping all else intact. -/
@[expose] def redactSealOutput (target : List Bool) : AttestOutput → AttestOutput
  | .sealed (some blob) =>
    .sealed (some (if blob.eid = target then { blob with payload := [] } else blob))
  | out => out

/-- Rewrite honest `.sealState target p` to `f p` and redact the reply payload. -/
@[expose] def redactSealEnv (target : List Bool) (f : List Bool → List Bool)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) :
    Environment 2 AttestInput AttestOutput AdvQ AdvR :=
  fun κ z => ProbOracleComp.simulate
    (fun
      | .inl (i, .sealState eid payload) =>
        if i = 0 ∧ eid = target then
          Option.map (redactSealOutput target) <$> queryParty 0 (.sealState target (f payload))
        else queryParty i (.sealState eid payload)
      | q => ProbOracleComp.query q)
    (Z κ z)

/-- Initial `AttestState` after installing `(target, prog)` and sealing `payload` at epoch `1`. -/
@[expose] def attestPostSealState (platformCorrupt : Bool) (target prog payload : List Bool) :
    AttestState :=
  let s₁ := (fplatQuoteOnInput 0 (.install target prog) { platformCorrupt := platformCorrupt }).2
  (fplatQuoteOnInput 0 (.sealState target payload) s₁).2

/-- Post-seal isolation game seeding `attestPostSealState` directly before `corruptRouter`. -/
@[expose] noncomputable def attestSealIsolationGame (checkEpoch : Bool)
    (target prog payload : List Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C
  (A κ C).init.eval.bind fun sA =>
    (Machine.closeEval (M.runFrom (Z κ z)
      (sA, attestPostSealState (decide ((0 : Fin 2) ∈ C)) target prog payload))).map Prod.fst

private def eraseEnc (target e : List Bool) (r : EnclaveRecord) : EnclaveRecord :=
  if e = target then { r with sealed := none } else r

private def eraseSealedFor (target : List Bool) (s : AttestState) : AttestState :=
  { s with
    enclaves := s.enclaves.map fun e => (e.1, eraseEnc target e.1 e.2)
    sealedBlobs := s.sealedBlobs.filter fun b => b.eid != target }

private theorem eraseEnc_idem (target e : List Bool) (r : EnclaveRecord) :
    eraseEnc target e (eraseEnc target e r) = eraseEnc target e r := by
  by_cases h : e = target <;> simp [eraseEnc, h]

private theorem eraseSealedFor_idem (target : List Bool) (s : AttestState) :
    eraseSealedFor target (eraseSealedFor target s) = eraseSealedFor target s := by
  simp [eraseSealedFor, eraseEnc_idem, List.filter_filter]

private theorem eraseSealedFor_getEnclave (target eid : List Bool) (s : AttestState) :
    (eraseSealedFor target s).getEnclave eid = (s.getEnclave eid).map (eraseEnc target eid) :=
  lookup_map_pair _ s.enclaves eid

private theorem eraseSealedFor_sealState_target (checkEpoch : Bool) (target p : List Bool)
    (s : AttestState) :
    (fplatQuoteOnInputWith checkEpoch 0 (.sealState target p) s).1.map (redactSealOutput target) =
      (fplatQuoteOnInputWith checkEpoch 0 (.sealState target []) (eraseSealedFor target s)).1 ∧
    eraseSealedFor target (fplatQuoteOnInputWith checkEpoch 0 (.sealState target p) s).2 =
      eraseSealedFor target (fplatQuoteOnInputWith checkEpoch 0 (.sealState target [])
        (eraseSealedFor target s)).2 := by
  cases hg : s.getEnclave target with
  | none =>
    simpa [fplatQuoteOnInputWith, hg, eraseSealedFor_getEnclave, redactSealOutput] using
      (eraseSealedFor_idem target s).symm
  | some r =>
    have hg' : (eraseSealedFor target s).getEnclave target = some { r with sealed := none } := by
      simp [eraseSealedFor_getEnclave, hg, eraseEnc]
    simp only [fplatQuoteOnInputWith, AttestSlots.onInput_zero,
      AttestSlots.onHost_sealState_some _ _ _ _ _ r hg,
      AttestSlots.onHost_sealState_some _ _ _ _ _ _ hg',
      Option.map_some, redactSealOutput, ↓reduceIte, true_and]
    simp [eraseSealedFor, AttestSlots.setEnclave, map_pair_upsertAssoc, Function.comp_def,
      eraseEnc_idem, List.filter_filter, show ∀ q, eraseEnc target target
        { r with epoch := r.epoch + 1, sealed := some q } =
        { r with epoch := r.epoch + 1, sealed := none } from fun _ => by simp [eraseEnc]]

private theorem eraseSealedFor_onInput (checkEpoch : Bool) (target : List Bool) (i : Fin 2)
    (x : AttestInput) (s : AttestState)
    (hx : match x with | .unsealState eid _ => i ≠ 0 ∨ eid ≠ target | _ => True) :
    (fplatQuoteOnInputWith checkEpoch i x s).1 =
      (fplatQuoteOnInputWith checkEpoch i x (eraseSealedFor target s)).1 ∧
    eraseSealedFor target (fplatQuoteOnInputWith checkEpoch i x s).2 =
      eraseSealedFor target (fplatQuoteOnInputWith checkEpoch i x (eraseSealedFor target s)).2 := by
  fin_cases i
  · simp only [fplatQuoteOnInputWith, Fin.zero_eta, AttestSlots.onInput_zero]
    cases x with
    | install eid _ =>
      cases hg : s.getEnclave eid with
      | some _ => simpa [hg, eraseSealedFor_getEnclave] using (eraseSealedFor_idem target s).symm
      | none =>
        have hg' := by simpa [hg] using eraseSealedFor_getEnclave target eid s
        simp only [AttestSlots.onHost_install_none _ _ _ _ _ hg,
          AttestSlots.onHost_install_none _ _ _ _ _ hg', true_and]
        simp [eraseSealedFor, AttestSlots.setEnclave, map_pair_upsertAssoc, Function.comp_def,
          eraseEnc_idem, List.filter_filter]
    | sealState eid p =>
      cases hg : s.getEnclave eid with
      | none => simpa [hg, eraseSealedFor_getEnclave] using (eraseSealedFor_idem target s).symm
      | some r =>
        by_cases he : eid = target
        · subst he
          refine ⟨by simp [hg, eraseSealedFor_getEnclave, eraseEnc],
            (eraseSealedFor_sealState_target checkEpoch eid p s).2.trans ?_⟩
          simpa [fplatQuoteOnInputWith, eraseSealedFor_idem] using
            (eraseSealedFor_sealState_target checkEpoch eid p (eraseSealedFor eid s)).2.symm
        · have hg' : (eraseSealedFor target s).getEnclave eid = some r := by
            simp [eraseSealedFor_getEnclave, hg, eraseEnc, he]
          simp only [AttestSlots.onHost_sealState_some _ _ _ _ _ r hg,
            AttestSlots.onHost_sealState_some _ _ _ _ _ r hg', true_and]
          simp [eraseSealedFor, AttestSlots.setEnclave, map_pair_upsertAssoc, Function.comp_def,
            eraseEnc_idem, List.filter_filter, he]
    | unsealState eid blob =>
      have hne : eid ≠ target := hx.resolve_left fun h => h rfl
      refine ⟨?_, by simpa using (eraseSealedFor_idem target s).symm⟩
      simp only [AttestSlots.onHost, eraseSealedFor_getEnclave]
      cases s.getEnclave eid with
      | none => rfl
      | some _ =>
        simp only [Option.map_some, eraseEnc, hne, ↓reduceIte]
        by_cases hb : blob.eid = eid <;> simp [eraseSealedFor, hb, hne, apply_ite Prod.fst]
    | attest eid _ _ =>
      simp only [AttestSlots.onHost, eraseSealedFor_getEnclave]
      cases s.getEnclave eid with
      | none => exact ⟨rfl, (eraseSealedFor_idem target s).symm⟩
      | some r =>
        have hpr : (eraseEnc target eid r).prog = r.prog := by
          by_cases h : eid = target <;> simp [eraseEnc, h]
        simp only [Option.map_some, hpr, eraseSealedFor]
        split_ifs <;> simp [eraseEnc_idem, List.filter_filter]
    | keyGen =>
      by_cases hc : (s.params.isNone && !s.keyGenPending) = true <;>
        simp only [AttestSlots.onHost, eraseSealedFor, hc, ↓reduceIte] <;>
        simp [eraseEnc_idem, List.filter_filter]
    | _ => exact ⟨rfl, (eraseSealedFor_idem target s).symm⟩
  · cases x with
    | verify _ _ _ _ =>
      simp only [fplatQuoteOnInputWith, Fin.mk_one, AttestSlots.onInput_one,
        AttestSlots.onVerifier, eraseSealedFor]
      split_ifs <;> simp [eraseEnc_idem, List.filter_filter]
    | _ => exact ⟨rfl, (eraseSealedFor_idem target s).symm⟩

private theorem execMachine_inl_eraseSealedFor {β : Type} (checkEpoch : Bool) (target : List Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : AttestInput)
    (hx : match x with | .unsealState eid _ => i ≠ 0 ∨ eid ≠ target | _ => True)
    {u₁ u₂ : (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State}
    (hR : u₁.1 = u₂.1 ∧ eraseSealedFor target u₁.2 = eraseSealedFor target u₂.2)
    (k₁ k₂ : Option AttestOutput ×
        (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State →
      ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r t₁ t₂, t₁.1 = t₂.1 ∧ eraseSealedFor target t₁.2 = eraseSealedFor target t₂.2 →
      k₁ (r, t₁) = k₂ (r, t₂)) :
    (((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).handle (.inl (i, x))).run u₁ >>=
        k₁) =
      (((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).handle (.inl (i, x))).run u₂ >>=
        k₂) := by
  by_cases hi : i ∈ C
  · simp only [execMachine_handle_inl_of_mem (fplatQuoteWith checkEpoch).toProtocol A κ C hi,
      StateT.run_pure, pure_bind]
    exact hk none u₁ u₂ hR
  · have h1 := eraseSealedFor_onInput checkEpoch target i x u₁.2 hx
    have h2 := eraseSealedFor_onInput checkEpoch target i x u₂.2 hx
    rw [← hR.2] at h2
    have hs1 := (congrArg (· >>= k₁) (execMachine_ideal_handle_inl_of_pure
      (fplatQuoteWith checkEpoch) A κ C hi x u₁ rfl)).trans (pure_bind _ k₁)
    have hs2 := (congrArg (· >>= k₂) (execMachine_ideal_handle_inl_of_pure
      (fplatQuoteWith checkEpoch) A κ C hi x u₂ rfl)).trans (pure_bind _ k₂)
    exact hs1.trans (((congrArg (fun r => k₁ (r, (u₁.1,
      (fplatQuoteOnInputWith checkEpoch i x u₁.2).2))) (h1.1.trans h2.1.symm)).trans
      (hk _ (u₁.1, (fplatQuoteOnInputWith checkEpoch i x u₁.2).2)
        (u₂.1, (fplatQuoteOnInputWith checkEpoch i x u₂.2).2)
        ⟨hR.1, h1.2.trans h2.2.symm⟩)).trans hs2.symm)

private theorem execMachine_inr_eraseSealedFor {β : Type} (checkEpoch : Bool) (target : List Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (aq : AdvQ)
    {u₁ u₂ : (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State}
    (hR : u₁.1 = u₂.1 ∧ eraseSealedFor target u₁.2 = eraseSealedFor target u₂.2)
    (k₁ k₂ : AdvR × (execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).State →
      ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r t₁ t₂, t₁.1 = t₂.1 ∧ eraseSealedFor target t₁.2 = eraseSealedFor target t₂.2 →
      k₁ (r, t₁) = k₂ (r, t₂)) :
    (((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).handle (.inr aq)).run u₁ >>= k₁) =
      (((execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C).handle (.inr aq)).run u₂ >>=
        k₂) := by
  have hbk : ∀ (bq : AttestBackQ) (s : AttestState),
      (fplatQuoteOnBackdoor bq s).1 = (fplatQuoteOnBackdoor bq (eraseSealedFor target s)).1 ∧
      eraseSealedFor target (fplatQuoteOnBackdoor bq s).2 =
        (fplatQuoteOnBackdoor bq (eraseSealedFor target s)).2 := fun bq s => by
    cases bq with
    | listEnclaves =>
      refine ⟨congrArg AttestBackR.enclaveList ?_, rfl⟩
      simp only [AttestSlots.enclaveViews, eraseSealedFor, List.map_map]
      exact List.map_congr_left fun ⟨e, _⟩ _ => by
        dsimp only [Function.comp_def, eraseEnc]
        split_ifs <;> rfl
    | deliverKeyGen pk hk =>
      simp only [fplatQuoteOnBackdoor,
        show (eraseSealedFor target s).keyGenPending = s.keyGenPending from rfl,
        show (eraseSealedFor target s).acceptsParams pk hk = s.acceptsParams pk hk from rfl]
      split_ifs <;> exact ⟨trivial, rfl⟩
    | deliverQuote sig =>
      cases hp : s.pendingAttest <;> simp only [fplatQuoteOnBackdoor,
        show (eraseSealedFor target s).pendingAttest = s.pendingAttest from rfl, hp]
      · exact ⟨trivial, trivial⟩
      · rw [show (eraseSealedFor target s).acceptsQuote _ sig = s.acceptsQuote _ sig from rfl]
        split_ifs <;> exact ⟨trivial, rfl⟩
    | deliverVerify _ =>
      cases hp : s.pendingVerify <;> simp only [fplatQuoteOnBackdoor,
        show (eraseSealedFor target s).pendingVerify = s.pendingVerify from rfl, hp]
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  let F := fplatQuoteWith checkEpoch
  rw [execMachine_handle_inr, execMachine_handle_inr, bind_map_left, bind_map_left, hR.1]
  exact corruptRouter_ideal_runFrom_intertwine_of_pure F F κ C
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => False) (fun _ => True)
    (fun t₁ t₂ => eraseSealedFor target t₁ = eraseSealedFor target t₂)
    (fun _ _ _ _ _ h => h.elim) (fun i x t₁ t₂ hi _ ht => by
      have hx : match x with | .unsealState eid _ => i ≠ 0 ∨ eid ≠ target | _ => True := by
        cases x <;> first | exact Or.inl (fun h => h0 (h ▸ hi)) | trivial
      have h1 := eraseSealedFor_onInput checkEpoch target i x t₁ hx
      have h2 := eraseSealedFor_onInput checkEpoch target i x t₂ hx
      exact ⟨h1.1.trans (ht ▸ h2.1.symm), h1.2.trans (ht ▸ h2.2.symm)⟩)
    (fun bq t₁ t₂ _ ht => ⟨(hbk bq t₁).1.trans (ht ▸ (hbk bq t₂).1.symm),
      (hbk bq t₁).2.trans (ht ▸ (hbk bq t₂).2.symm)⟩) (liftNet (((A κ C).handle aq).run u₂.1))
    (queriesSatisfy_liftNet (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _))
    u₁.2 u₂.2 hR.2 _ _ fun ⟨r, sA'⟩ t₁ t₂ ht => hk r (sA', t₁) (sA', t₂) ⟨rfl, ht⟩

/-- **Exact `exec` invariance under redacted `sealState` rewriting (all `C`):** any `f₀, f₁` (even
length-changing) yield equal `exec` programs (trivially when `0 ∈ C`, and under
`AttestAvoidsUnseal target` when `0 ∉ C`, incl. `1 ∈ C`). -/
theorem exec_fplatQuoteWith_redactSealEnv_eq (checkEpoch : Bool) (target : List Bool)
    (f₀ f₁ : List Bool → List Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hZ : (0 : Fin 2) ∉ C → AttestAvoidsUnseal target (Z κ z)) :
    exec (fplatQuoteWith checkEpoch).toProtocol A C (redactSealEnv target f₀ Z) κ z =
      exec (fplatQuoteWith checkEpoch).toProtocol A C (redactSealEnv target f₁ Z) κ z := by
  let F := fplatQuoteWith checkEpoch
  let M := execMachine F.toProtocol A κ C
  let σ (f : List Bool → List Bool) : (q : (Fin 2 × AttestInput) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 AttestInput AttestOutput AdvQ AdvR)
        (execSpec 2 AttestInput AttestOutput AdvQ AdvR q) := fun
    | .inl (i, .sealState eid p) =>
      if i = 0 ∧ eid = target then
        Option.map (redactSealOutput target) <$> queryParty 0 (.sealState target (f p))
      else queryParty i (.sealState eid p)
    | q => ProbOracleComp.query q
  have hsum : ∀ f, OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (σ f) = OracleComp.sumHandler (fun k => OracleComp.query (.inl k)) (σ f) :=
    fun _ => funext fun q => by cases q <;> rfl
  refine congrArg Machine.closeProgram (bind_congr fun st₀ => ?_)
  change Prod.fst <$> M.runFrom (ProbOracleComp.simulate (σ f₀) (Z κ z)) st₀ =
    Prod.fst <$> M.runFrom (ProbOracleComp.simulate (σ f₁) (Z κ z)) st₀
  simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, hsum, ← bind_pure_comp]
  by_cases h0 : (0 : Fin 2) ∈ C
  · refine Machine.runFrom_interpret_intertwine M M (σ f₀) (σ f₁) (fun _ => True) Eq
      (Z κ z) (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _) st₀ st₀ rfl
      (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_
    rintro q u _ k₁ k₂ _ rfl hk
    have hq : M.runFrom (σ f₀ q) u = M.runFrom (σ f₁ q) u := by
      rcases q with ⟨i, x⟩ | aq <;> try rfl
      cases x <;> try rfl
      dsimp only [σ]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp only [M, queryParty, Machine.runFrom_map, Machine.runFrom_query,
          execMachine_handle_inl_of_mem F.toProtocol A κ C h0, StateT.run_pure, map_pure]
      · rfl
    exact (congrArg (· >>= k₁) hq).trans (bind_congr fun ⟨r, s⟩ => hk r s s rfl)
  · refine Machine.runFrom_interpret_intertwine M M (σ f₀) (σ f₁)
      (fun | .inl (i, .unsealState eid _) => i ≠ 0 ∨ eid ≠ target | _ => True)
      (fun t₁ t₂ => t₁.1 = t₂.1 ∧ eraseSealedFor target t₁.2 = eraseSealedFor target t₂.2)
      (Z κ z) (hZ h0) st₀ st₀ ⟨rfl, rfl⟩
      (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_
    rintro (⟨i, x⟩ | aq) u₁ u₂ k₁ k₂ hq hR hk
    · cases x with
      | sealState eid p =>
        dsimp only [σ]
        split_ifs
        · have hstep (p' : List Bool) (u : M.State)
              (k : Option AttestOutput × M.State → ProbOracleComp OracleSpec.empty Bool) :=
            (congrArg (fun m => (Prod.map (Option.map (redactSealOutput target)) id <$> m) >>= k)
              (execMachine_ideal_handle_inl_of_pure F A κ C h0 (.sealState target p') u rfl)).trans
              ((congrArg (· >>= k) (map_pure _ _)).trans (pure_bind _ k))
          have h1 := eraseSealedFor_sealState_target checkEpoch target (f₀ p) u₁.2
          have h2 := eraseSealedFor_sealState_target checkEpoch target (f₁ p) u₂.2
          simp only [M, queryParty, Machine.runFrom_map, Machine.runFrom_query]
          rw [hstep (f₀ p) u₁ k₁, hstep (f₁ p) u₂ k₂]
          exact (congrArg (fun r => k₁ (r, (u₁.1, _))) (h1.1.trans (hR.2 ▸ h2.1.symm))).trans
            (hk _ _ _ ⟨hR.1, h1.2.trans (hR.2 ▸ h2.2.symm)⟩)
        · simpa only [queryParty, Machine.runFrom_query] using
            execMachine_inl_eraseSealedFor checkEpoch target A κ C i _ hq hR k₁ k₂ hk
      | _ => simpa only [σ, Machine.runFrom_query] using
          execMachine_inl_eraseSealedFor checkEpoch target A κ C i _ hq hR k₁ k₂ hk
    · simpa only [σ, Machine.runFrom_query] using
        execMachine_inr_eraseSealedFor checkEpoch target A κ h0 aq hR k₁ k₂ hk

/-- **Concrete `0`-error sealed-payload hiding (all `C`)** under `AttestAvoidsUnseal target` when
`0 ∉ C`. -/
theorem fplatQuoteWith_redactSeal_indistinguishableWithin {Resource : Type*} (checkEpoch : Bool)
    (target : List Bool) (f₀ f₁ : List Bool → List Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (z : List Bool)
    (Within : ℕ → Resource → Environment 2 AttestInput AttestOutput AdvQ AdvR → Prop)
    (hNoUnseal : (0 : Fin 2) ∉ C → ∀ κ r Z, Within κ r Z → AttestAvoidsUnseal target (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fplatQuoteWith checkEpoch).toProtocol A C
        (redactSealEnv target f₀ Z) κ' z).eval)
      (fun Z κ' => (exec (fplatQuoteWith checkEpoch).toProtocol A C
        (redactSealEnv target f₁ Z) κ' z).eval)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ r Z hW =>
    congrArg ProbComp.eval
      (exec_fplatQuoteWith_redactSealEnv_eq checkEpoch target f₀ f₁ A Z κ z
        fun h0 => hNoUnseal h0 κ r Z hW)

/-- **Exact post-seal isolation (`0 ∉ C`):** agrees on any `p₀, p₁` under `AttestAvoidsUnseal`. -/
theorem attestSealIsolationGame_eq (checkEpoch : Bool) (target prog p₀ p₁ : List Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ)
    (hZ : AttestAvoidsUnseal target (Z κ z)) :
    attestSealIsolationGame checkEpoch target prog p₀ A C z Z κ =
      attestSealIsolationGame checkEpoch target prog p₁ A C z Z κ := by
  let M := execMachine (fplatQuoteWith checkEpoch).toProtocol A κ C
  let sInst := (fplatQuoteOnInput 0 (.install target prog)
    { platformCorrupt := decide ((0 : Fin 2) ∈ C) }).2
  have hinit := (eraseSealedFor_sealState_target true target p₀ sInst).2.trans
    (eraseSealedFor_sealState_target true target p₁ sInst).2.symm
  refine congrArg (PMF.bind (A κ C).init.eval) (funext fun sA => ?_)
  let st₀ : M.State := (sA, attestPostSealState (decide ((0 : Fin 2) ∈ C)) target prog p₀)
  let st₁ : M.State := (sA, attestPostSealState (decide ((0 : Fin 2) ∈ C)) target prog p₁)
  change (Machine.closeEval (M.runFrom (Z κ z) st₀)).map Prod.fst =
    (Machine.closeEval (M.runFrom (Z κ z) st₁)).map Prod.fst
  rw [← Machine.closeEval_map, ← Machine.closeEval_map, ← bind_pure_comp, ← bind_pure_comp]
  refine congrArg Machine.closeEval (Machine.runFrom_intertwine M M
    (fun | .inl (i, .unsealState eid _) => i ≠ 0 ∨ eid ≠ target | _ => True)
    (fun t₁ t₂ => t₁.1 = t₂.1 ∧ eraseSealedFor target t₁.2 = eraseSealedFor target t₂.2)
    (Z κ z) hZ st₀ st₁ ⟨rfl, hinit⟩
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_)
  rintro (⟨i, x⟩ | aq) _ _ k₁ k₂ hq hR hk
  · exact execMachine_inl_eraseSealedFor checkEpoch target A κ C i x (by cases x <;> exact hq)
      hR k₁ k₂ hk
  · exact execMachine_inr_eraseSealedFor checkEpoch target A κ h0 aq hR k₁ k₂ hk

/-- **Concrete `0`-error post-seal isolation (`0 ∉ C`)** under `AttestAvoidsUnseal target`. -/
theorem fplatQuoteWith_sealIsolation_indistinguishableWithin {Resource : Type*} (checkEpoch : Bool)
    (target prog p₀ p₁ : List Bool)
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 AttestInput AttestOutput AdvQ AdvR → Prop)
    (hNoUnseal : ∀ κ r Z, Within κ r Z → AttestAvoidsUnseal target (Z κ z)) :
    Game.IndistinguishableWithin
      (attestSealIsolationGame checkEpoch target prog p₀ A C z)
      (attestSealIsolationGame checkEpoch target prog p₁ A C z)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ r Z hW =>
    attestSealIsolationGame_eq checkEpoch target prog p₀ p₁ A h0 z Z κ (hNoUnseal κ r Z hW)

/-! ### 5. Sharp separations -/

private theorem extQueryBounded_of_isQueryBounded {ι α : Type} {spec : ι → Type}
    {prog : ProbOracleComp spec α} {n m : ℕ} (h : OracleComp.IsQueryBounded prog n)
    (hnm : n ≤ m) : ProbOracleComp.IsQueryBounded prog m :=
  (h.of_le fun q => by cases q <;> simp).mono hnm

private theorem closeEval_corruptRouter_pure {S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → AttestInput → S → Option AttestOutput × S)
    (onBack : AttestBackQ → S → AttestBackR × S) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR)) α) (s : S) :
    Machine.closeEval ((corruptRouter C ((IdealFunctionality.mk S init
      (fun i x t => pure (onIn i x t)) (fun q t => pure (onBack q t))).toProtocol κ C)).runFrom
      prog s) =
      ProbOracleComp.runWith (fun q st => PMF.pure (match q with
        | .inl (i, x) => if i ∈ C then (none, st) else onIn i x st
        | .inr rq => routedPure C onIn onBack rq st)) prog s := by
  let G : IdealFunctionality 2 AttestInput AttestOutput AttestBackQ AttestBackR :=
    ⟨S, init, fun i x t => pure (onIn i x t), fun q t => pure (onBack q t)⟩
  refine (Machine.closeEval_runFrom (corruptRouter C (G.toProtocol κ C)) prog s).trans
    (congrArg (fun h => ProbOracleComp.runWith h prog s) (funext fun q => funext fun st => ?_))
  rcases q with ⟨i, x⟩ | rq
  · exact (congrArg Machine.closeEval (G.corruptRouter_handle_inl_run_pure κ C
      (fun _ _ _ => rfl) i x st)).trans (Machine.closeEval_pure _)
  · exact (congrArg Machine.closeEval (G.corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) (fun _ _ => rfl) rq st)).trans (Machine.closeEval_pure _)

/-- `5`-call compromised-platform forgery environment: provisions `(pk, hk)` via routed port `0`,
verifies unquoted `(stmt, quote)` (routed iff `verifierCorrupt`), and delivers `true`. -/
@[expose] def attestCorruptForgeEnv (verifierCorrupt : Bool) (pk hk : List Bool)
    (stmt : QuoteClaim) (quote : List Bool) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR) :=
  fun _ _ => do
    let _ ← queryAdv (.inl (0, .keyGen))
    let _ ← queryAdv (.inr (.deliverKeyGen pk hk))
    if verifierCorrupt then
      let _ ← queryAdv (.inl (1, .verify pk hk stmt quote))
      let _ ← queryAdv (.inr (.deliverVerify true))
      let r ← queryAdv (.inl (1, .pollVerify))
      return decide (r = .inl (some (.verified true)))
    else
      let _ ← queryParty 1 (.verify pk hk stmt quote)
      let _ ← queryAdv (.inr (.deliverVerify true))
      let r ← queryParty 1 .pollVerify
      return decide (r = some (.verified true))

/-- `attestCorruptForgeEnv` makes at most `5` total calls. -/
theorem attestCorruptForgeEnv_isQueryBounded (verifierCorrupt : Bool) (pk hk : List Bool)
    (stmt : QuoteClaim) (quote : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (attestCorruptForgeEnv verifierCorrupt pk hk stmt quote κ z) 5 := by
  cases verifierCorrupt <;>
    simp only [attestCorruptForgeEnv, Bool.false_eq_true, ↓reduceIte, queryAdv, queryParty,
      ProbOracleComp.query] <;>
    (repeat refine .liftBind _ _ _ fun _ => ?_) <;> exact .pure _ 0

/-- **Compromised-platform forgery (`0 ∈ C`):** `attestCorruptForgeEnv` forges with prob `1`. -/
theorem succProbability_attestCorruptForgeEnv_eq_one (checkEpoch : Bool)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (pk hk : List Bool) (stmt : QuoteClaim)
    (quote z : List Bool) (κ : ℕ) :
    Game.succProbability (attestEventGame checkEpoch .forgery (dummyAdversary 2 _ _) C z
      (attestCorruptForgeEnv (decide ((1 : Fin 2) ∈ C)) pk hk stmt quote) κ) = 1 := by
  rw [Game.succProbability_eq_one_iff, attestEventGame_dummyAdversary]
  refine (congrArg (PMF.map _) (closeEval_corruptRouter_pure _ (AttestMonitorState.input checkEpoch)
    AttestMonitorState.backdoor κ C _ _)).trans ?_
  by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [attestCorruptForgeEnv, h1, h0, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, queryAdv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, routedPure_inl, routedPure_inr, PMF.pure_bind] <;>
    refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_) <;>
    simp [AttestMonitorState.input, AttestMonitorState.backdoor, AttestMonitorState.event,
      fplatQuoteOnInputWith, fplatQuoteOnBackdoor, AttestSlots.onHost, AttestSlots.onVerifier,
      AttestState.acceptsParams, AttestState.verdict, hasQuotedPair, hasQuotedStmt]

/-- When `0 ∈ C`, `fplatQuoteWith` fails `WithinAllQueries` unforgeability for `5 ≤ q`, `ε < 1`. -/
theorem not_fplatQuoteWith_unforgeable_succWithin_of_mem (checkEpoch : Bool)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (z : List Bool) {κ q : ℕ} (hq : 5 ≤ q)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ q < 1) :
    ¬ Game.SuccWithin (attestEventGame checkEpoch .forgery (dummyAdversary 2 _ _) C z)
        Game.WithinAllQueries ε := by
  let stmt : QuoteClaim := { eid := [], prog := [], inp := [], out := [] }
  refine Game.SuccWithin.not_of_lt κ q
    (attestCorruptForgeEnv (decide ((1 : Fin 2) ∈ C)) [] [] stmt [])
    (fun inp => extQueryBounded_of_isQueryBounded
      (attestCorruptForgeEnv_isQueryBounded _ [] [] stmt [] κ inp) hq) ?_
  rwa [succProbability_attestCorruptForgeEnv_eq_one checkEpoch h0]

/-- `8`-call honest-platform environment provisioning `(pk, hk)`, installing and quoting `stmt`
with `sig`, verifying against `deliverVerify false`, and checking `verified true`. -/
@[expose] def attestQuotedAcceptEnv (pk hk : List Bool) (stmt : QuoteClaim) (sig : List Bool) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen pk hk))
    let _ ← queryParty 0 (.install stmt.eid stmt.prog)
    let _ ← queryParty 0 (.attest stmt.eid stmt.inp stmt.out)
    let _ ← queryAdv (.inr (.deliverQuote sig))
    let _ ← queryParty 1 (.verify pk hk stmt sig)
    let _ ← queryAdv (.inr (.deliverVerify false))
    let r ← queryParty 1 .pollVerify
    return decide (r = some (.verified true))

/-- `attestQuotedAcceptEnv` makes at most `8` total calls. -/
theorem attestQuotedAcceptEnv_isQueryBounded (pk hk : List Bool) (stmt : QuoteClaim)
    (sig : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (attestQuotedAcceptEnv pk hk stmt sig κ z) 8 := by
  dsimp only [attestQuotedAcceptEnv, queryParty, queryAdv, ProbOracleComp.query]
  repeat refine .liftBind _ _ _ fun _ => ?_
  exact .pure _ 0

/-- **Quoted acceptance (`0 ∉ C`, `1 ∉ C`):** `attestQuotedAcceptEnv` succeeds with prob `1`. -/
theorem succProbability_attestQuotedAcceptEnv_eq_one (checkEpoch : Bool)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (pk hk : List Bool) (stmt : QuoteClaim) (sig z : List Bool) (κ : ℕ) :
    Game.succProbability (exec (fplatQuoteWith checkEpoch).toProtocol (dummyAdversary 2 _ _) C
      (attestQuotedAcceptEnv pk hk stmt sig) κ z).eval = 1 := by
  rw [Game.succProbability_eq_one_iff, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter C ((fplatQuoteWith checkEpoch).toProtocol κ C)).init.eval =
      PMF.pure { platformCorrupt := decide ((0 : Fin 2) ∈ C) } := ProbComp.eval_pure _
  refine (congrArg (fun d => PMF.bind d _) hinit).trans ((PMF.pure_bind _ _).trans ?_)
  refine (congrArg (PMF.map Prod.fst) (closeEval_corruptRouter_pure _
    (fplatQuoteOnInputWith checkEpoch) fplatQuoteOnBackdoor κ C _ _)).trans ?_
  simp only [attestQuotedAcceptEnv, queryParty, queryAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, routedPure_inr, h0, h1, ↓reduceIte,
    PMF.pure_bind]
  refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
  simp [fplatQuoteOnInputWith, fplatQuoteOnBackdoor, AttestSlots.onHost, AttestSlots.onVerifier,
    AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, AttestState.acceptsParams,
    hasAcceptedParams, AttestState.acceptsQuote, AttestState.verdict, hasQuotedPair]

/-- `rollbackEnv` (from `Attestation.lean`) makes at most `4` total calls. -/
theorem rollbackEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (rollbackEnv (AdvQ := AdvQ) (AdvR := AdvR) κ z) 4 := by
  dsimp only [rollbackEnv, queryParty, ProbOracleComp.query]
  refine .liftBind _ _ 3 fun _ => .liftBind _ _ 2 fun _ => ?_
  split
  · exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  · exact .pure _ 2

/-- On `fplatQuoteNoCounter`, `rollbackEnv` triggers `.staleUnseal` with prob `1` (`0 ∉ C`). -/
theorem succProbability_rollbackEnv_staleUnseal_eq_one
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool) (κ : ℕ) :
    Game.succProbability (attestEventGame false .staleUnseal A C z rollbackEnv κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  dsimp only [attestEventGame]
  let M := execMachine (fplatQuoteMonitor false).toProtocol A κ C
  refine (PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => ?_).trans (PMF.bind_const _ _)
  have hs₀ : st₀.2 = ({ attest := { platformCorrupt := decide ((0 : Fin 2) ∈ C) } } :
      AttestMonitorState) :=
    mem_support_execMachine_ideal_init_of_pure (F := fplatQuoteMonitor false) rfl hst₀
  rcases st₀ with ⟨a₀, s₀⟩
  let step : (q : (Fin 2 × AttestInput) ⊕ AdvQ) → (liftAdversary (A κ C)).State ×
      AttestMonitorState → PMF (execSpec 2 AttestInput AttestOutput AdvQ AdvR q ×
      ((liftAdversary (A κ C)).State × AttestMonitorState)) :=
    fun q st => Machine.closeEval ((M.handle q).run st)
  have hstep (x : AttestInput) (a' : (liftAdversary (A κ C)).State) (s : AttestMonitorState) :
      step (.inl (0, x)) (a', s) = PMF.pure ((AttestMonitorState.input false 0 x s).1,
        (a', (AttestMonitorState.input false 0 x s).2)) :=
    (congrArg Machine.closeEval (execMachine_ideal_handle_inl_of_pure (fplatQuoteMonitor false)
      A κ C h0 x (a', s) rfl)).trans (Machine.closeEval_pure _)
  refine (congrArg (PMF.map _) (Machine.closeEval_runFrom M (rollbackEnv κ z) (a₀, s₀))).trans ?_
  refine (congrArg (fun s : AttestMonitorState =>
    (ProbOracleComp.runWith step (rollbackEnv κ z) (a₀, s)).map
      fun (_, (_, t)) => t.event .staleUnseal) hs₀).trans ?_
  simp only [rollbackEnv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, hstep, PMF.pure_bind, AttestMonitorState.input, ↓reduceIte,
    fplatQuoteOnInputWith, AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc, List.lookup, BEq.rfl]
  refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
  simp [AttestMonitorState.event]

/-- **Rollback separation:** `fplatQuoteNoCounter` vs `fplatQuote` fails for `4 ≤ q`, `ε < 1`. -/
theorem not_fplatQuoteNoCounter_indistinguishableWithin
    (A S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {κ q : ℕ} (hq : 4 ≤ q) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucGame fplatQuoteNoCounter.toProtocol A)
        (ucGame fplatQuote.toProtocol S) ucWithinCalls ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ q ⟨∅, rollbackEnv, []⟩
    ((rollbackEnv_isQueryBounded κ []).mono hq) ?_
  change ε κ q < UC.advantage fplatQuoteNoCounter.toProtocol fplatQuote.toProtocol A S ∅
    rollbackEnv κ []
  rwa [advantage_fplatQuoteNoCounter_fplatQuote_rollbackEnv A S (Finset.notMem_empty 0) κ []]

/-- `1`-call probe calling routed `unsealState target { target, prog, 1, guess }`. -/
@[expose] def corruptUnsealProbeEnv (target prog guess : List Bool) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR) :=
  fun _ _ => do
    let r ← queryAdv (.inl (0, .unsealState target
      { eid := target, prog := prog, epoch := 1, payload := guess }))
    return decide (r = .inl (some (.unsealed (some guess))))

/-- `corruptUnsealProbeEnv` makes at most `1` total call. -/
theorem corruptUnsealProbeEnv_isQueryBounded (target prog guess : List Bool) (κ : ℕ)
    (z : List Bool) : OracleComp.IsQueryBounded (corruptUnsealProbeEnv target prog guess κ z) 1 :=
  (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- `corruptUnsealProbeEnv` satisfies `AttestAvoidsUnseal target`. -/
theorem corruptUnsealProbeEnv_avoidsUnseal (target prog guess : List Bool) (κ : ℕ)
    (z : List Bool) : AttestAvoidsUnseal target (corruptUnsealProbeEnv target prog guess κ z) :=
  OracleComp.QueriesSatisfy.bind (.query trivial) fun _ => .pure _

/-- **Post-seal isolation break (`0 ∈ C`):** `corruptUnsealProbeEnv` gets advantage `1`. -/
theorem advantage_corruptUnsealProbeEnv_eq_one (checkEpoch : Bool) (target prog : List Bool)
    {p₀ p₁ : List Bool} (hne : p₀ ≠ p₁) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (z : List Bool) (κ : ℕ) :
    Game.advantage
      (attestSealIsolationGame checkEpoch target prog p₀ (dummyAdversary 2 _ _) C z
        (corruptUnsealProbeEnv target prog p₀) κ)
      (attestSealIsolationGame checkEpoch target prog p₁ (dummyAdversary 2 _ _) C z
        (corruptUnsealProbeEnv target prog p₀) κ) = 1 := by
  have heval : ∀ p, attestSealIsolationGame checkEpoch target prog p (dummyAdversary 2 _ _) C z
      (corruptUnsealProbeEnv target prog p₀) κ = PMF.pure (decide (p₀ = p)) := fun p => by
    dsimp only [attestSealIsolationGame]
    refine (PMF.bind_congr_on_support _ _ _ fun sA _ => ?_).trans (PMF.bind_const _ _)
    cases sA
    refine (congrArg (fun m => (Machine.closeEval m).map Prod.fst)
      (execMachine_dummyAdversary_runFrom (fplatQuoteWith checkEpoch).toProtocol κ C _ _)).trans ?_
    refine ((congrArg (PMF.map Prod.fst) (Machine.closeEval_map _ _)).trans
      (PMF.map_comp _ _ _)).trans ?_
    refine (congrArg (PMF.map _) (closeEval_corruptRouter_pure _
      (fplatQuoteOnInputWith checkEpoch) fplatQuoteOnBackdoor κ C _ _)).trans ?_
    simp only [corruptUnsealProbeEnv, queryAdv, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, routedPure_inl, h0, ↓reduceIte,
      PMF.pure_bind]
    refine (PMF.pure_map (fun r : Bool × AttestState => r.1) _).trans (congrArg PMF.pure ?_)
    by_cases hp : p₀ = p <;>
      simp [attestPostSealState, fplatQuoteOnInput, fplatQuoteOnInputWith, AttestSlots.onHost,
        AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, hp]
  rw [heval p₀, heval p₁, decide_eq_true rfl, decide_eq_false hne]
  exact Game.advantage_pure_of_ne (by decide)

/-- When `0 ∈ C` and `p₀ ≠ p₁`, `attestSealIsolationGame` fails for `1 ≤ q` and `ε κ q < 1`. -/
theorem not_fplatQuoteWith_sealIsolation_of_mem (checkEpoch : Bool) (target prog : List Bool)
    {p₀ p₁ : List Bool} (hne : p₀ ≠ p₁) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (z : List Bool) {κ q : ℕ} (hq : 1 ≤ q) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin
        (attestSealIsolationGame checkEpoch target prog p₀ (dummyAdversary 2 _ _) C z)
        (attestSealIsolationGame checkEpoch target prog p₁ (dummyAdversary 2 _ _) C z)
        (fun κ' q' Z => Game.WithinAllQueries κ' q' Z ∧ AttestAvoidsUnseal target (Z κ' z)) ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ q (corruptUnsealProbeEnv target prog p₀)
    ⟨fun inp => extQueryBounded_of_isQueryBounded
      (corruptUnsealProbeEnv_isQueryBounded target prog p₀ κ inp) hq,
      corruptUnsealProbeEnv_avoidsUnseal target prog p₀ κ z⟩ ?_
  rwa [advantage_corruptUnsealProbeEnv_eq_one checkEpoch target prog hne h0 z κ]

/-! ### 6. Inline boundary, non-vacuity, and separation witnesses -/

-- Tightness of `qA + qZ * max 1 qA`: 3 samples suffice (below `1 + 2 * (1 + 1)`), 2 do not.
private example :
    let A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR Unit (Fin 2) :=
      fun _ _ => { State := Fin 2, init := ProbComp.unifFin 1,
                   handle := fun _ => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin 1)) }
    let Z : Environment 2 AttestInput AttestOutput Unit (Fin 2) := fun _ _ => do
      let b₁ ← queryAdv ()
      let b₂ ← queryAdv ()
      return decide (b₁ = b₂)
    (exec (fplatQuoteWith true).toProtocol A ∅ Z 0 [true]).IsQueryBounded 3 ∧
      ¬ (exec (fplatQuoteWith true).toProtocol A ∅ Z 0 [true]).IsQueryBounded 2 := by
  intro A Z
  have hA : (A 0 ∅).IsBounded 1 := ⟨.query 1, fun _ s => by
    change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin 1))).run s) 1
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_sample (.query 1))⟩
  have hZ : ucWithinCalls 0 2 ⟨∅, Z, [true]⟩ :=
    .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  refine ⟨exec_fplatQuoteWith_isQueryBounded true hA hZ, fun h2 => ?_⟩
  have heq : exec (fplatQuoteWith true).toProtocol A ∅ Z 0 [true] =
      (ProbComp.unifFin 1 >>= fun _ => ProbComp.unifFin 1 >>= fun b₁ =>
        ProbComp.unifFin 1 >>= fun b₂ => pure (decide (b₁ = b₂))) := rfl
  rw [heq] at h2
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).2 0
  have h0 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 0
  exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)

-- Monitor firing non-vacuity: delivery-time snapshot, wrong tag, unemitted blob, and stale epoch.
private example :
    let c : QuoteClaim := { eid := [true], prog := [true, false], inp := [false], out := [true] }
    let req : VerifyRequest := { pk := [true], hk := [false], stmt := c, quote := [false, true] }
    let s1 := (AttestMonitorState.backdoor (.deliverVerify true)
      { attest := { platformCorrupt := true, params := some ([true], [false]),
                    enclaves := [([true], { prog := [true, false] })],
                    pendingVerify := some req } }).2
    let sLate := { s1 with attest := { s1.attest with quoteLog := [(c, [true, true])] } }
    let cBad := { c with prog := [false, true] }
    let sWrong : AttestMonitorState :=
      { attest := { platformCorrupt := false, params := some ([true], [false]),
                    enclaves := [([true], { prog := [true, false] })],
                    quoteLog := [(cBad, [false, true])], verifyOut := some true }
        lastVerify := some { req := { req with stmt := cBad }, quotedAtDelivery := true } }
    let b1 : SealedBlob := { eid := [true], prog := [true, false], epoch := 1, payload := [true] }
    let sUnemit : AttestMonitorState :=
      { attest := attestPostSealState false [true] [true, false] [true], sealedHistory := [] }
    let m3 := (AttestMonitorState.input false 0 (.sealState [true] [false, true])
      (AttestMonitorState.input false 0 (.sealState [true] [true])
        (AttestMonitorState.input false 0 (.install [true] [true, false])
          { attest := { platformCorrupt := false } }).2).2).2
    s1.lastVerify = some { req := req, quotedAtDelivery := false } ∧
      (AttestMonitorState.input true 1 .pollVerify sLate).2.event .forgery = true ∧
      (AttestMonitorState.input true 1 .pollVerify sWrong).2.event .forgery = true ∧
      (AttestMonitorState.input true 0 (.unsealState [true] b1) sUnemit).2.event .badUnseal = true ∧
      (AttestMonitorState.input true 0 (.unsealState [true] b1) m3).1 = some (.unsealed none) ∧
      (AttestMonitorState.input false 0 (.unsealState [true] b1) m3).2.event .staleUnseal = true ∧
      (AttestMonitorState.input false 0 (.unsealState [true] b1) m3).2.event .badUnseal = false :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- Model boundaries: fresh quote on a quoted claim, unregistered `pk`, and cleartext seal export.
private example :
    let c : QuoteClaim := { eid := [true], prog := [true, false], inp := [false], out := [true] }
    let rStrong := AttestMonitorState.input true 1 .pollVerify
      (AttestMonitorState.backdoor (.deliverVerify true)
        (AttestMonitorState.input true 1 (.verify [true] [false] c [true, false])
          { attest := { platformCorrupt := false, params := some ([true], [false]),
                        enclaves := [([true], { prog := [true, false] })],
                        quoteLog := [(c, [false, true])] } }).2).2
    let rOther := AttestMonitorState.input true 1 .pollVerify
      (AttestMonitorState.backdoor (.deliverVerify true)
        (AttestMonitorState.input true 1 (.verify [false, true] [false] c [false, true])
          { attest := { platformCorrupt := false, params := some ([true], [false]) } }).2).2
    let bA : SealedBlob := { eid := [true], prog := [true, false], epoch := 1, payload := [false] }
    let bB : SealedBlob := { bA with eid := [false, true] }
    let sInst := (fplatQuoteOnInput 0 (.install [true] [true, false])
      { platformCorrupt := false }).2
    rStrong.1 = some (.verified true) ∧ rStrong.2.event .forgery = false ∧
      rOther.1 = some (.verified true) ∧ rOther.2.event .forgery = false ∧
      (fplatQuoteOnInput 0 (.sealState [true] [false]) sInst).1 = some (.sealed (some bA)) ∧
      redactSealOutput [true] (.sealed (some bA)) = .sealed (some { bA with payload := [] }) ∧
      redactSealOutput [true] (.sealed (some bB)) = .sealed (some bB) := by
  decide

-- Forgery separation: `1` at `{0}` and `{0, 1}`, `0` at `{1}`, and `false` on the 4-call prefix.
private example :
    let c : QuoteClaim := { eid := [true], prog := [true, false], inp := [false], out := [true] }
    let half : ℕ → ℕ → ℝ≥0 := fun _ _ => (1 : ℝ≥0) / 2
    let G := fun b C => attestEventGame b .forgery (dummyAdversary 2 _ _) C []
    let Z := fun vc => attestCorruptForgeEnv vc [true] [false] c [false, true]
    let pre : Environment 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR) :=
      fun _ _ => do
        let _ ← queryAdv (.inl (0, .keyGen))
        let _ ← queryAdv (.inr (.deliverKeyGen [true] [false]))
        let _ ← queryParty 1 (.verify [true] [false] c [false, true])
        let _ ← queryAdv (.inr (.deliverVerify true))
        return false
    Game.succProbability (G true {0} (Z false) 0) = 1 ∧
      Game.succProbability (G false {0, 1} (Z true) 0) = 1 ∧
      ¬ Game.SuccWithin (G true {0}) Game.WithinAllQueries half ∧
      Game.succProbability (G false {1} (Z true) 0) = 0 ∧
      G true {0} pre 0 = PMF.pure false := by
  intro c half G Z pre
  have h0s : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h0p : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hU := fplatQuoteWith_unforgeable_succWithin false (dummyAdversary 2 _ _)
    (C := {1}) (by decide) [] (fun _ (_ : Unit) _ => True) 0 () (Z true) trivial
  refine ⟨(by decide : decide ((1 : Fin 2) ∈ ({0} : Finset (Fin 2))) = false) ▸
      succProbability_attestCorruptForgeEnv_eq_one true h0s [true] [false] c [false, true] [] 0,
    (by decide : decide ((1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) = true) ▸
      succProbability_attestCorruptForgeEnv_eq_one false h0p [true] [false] c [false, true] [] 0,
    not_fplatQuoteWith_unforgeable_succWithin_of_mem true h0s [] (κ := 0) (q := 5) le_rfl
      (by norm_num [half]), le_antisymm hU zero_le, ?_⟩
  dsimp only [G]
  rw [attestEventGame_dummyAdversary]
  refine (congrArg (PMF.map _) (closeEval_corruptRouter_pure _ (AttestMonitorState.input true)
    AttestMonitorState.backdoor 0 {0} _ _)).trans ?_
  simp only [pre, queryAdv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, routedPure_inl, routedPure_inr, Finset.mem_singleton, one_ne_zero,
    ↓reduceIte, PMF.pure_bind]
  exact PMF.pure_map _ _

-- Honest quoted acceptance: accepted with probability `1` (even monitored), forgery `0`.
private example :
    let c : QuoteClaim := { eid := [true], prog := [true, false], inp := [false], out := [true] }
    let Z := attestQuotedAcceptEnv [true] [false] c [false, true]
    Game.succProbability (exec (fplatQuoteWith true).toProtocol (dummyAdversary 2 _ _) ∅
      Z 0 [true]).eval = 1 ∧
      Game.succProbability (exec (fplatQuoteMonitor false).toProtocol (dummyAdversary 2 _ _) ∅
        Z 0 [true]).eval = 1 ∧
      Game.succProbability (attestEventGame true .forgery (dummyAdversary 2 _ _) ∅ [true] Z 0) =
        0 := by
  intro c Z
  have h0 := Finset.notMem_empty (0 : Fin 2)
  have h1 := Finset.notMem_empty (1 : Fin 2)
  have hF := fplatQuoteWith_unforgeable_succWithin true (dummyAdversary 2 _ _) h0 [true]
    (fun _ (_ : Unit) _ => True) 0 () Z trivial
  refine ⟨succProbability_attestQuotedAcceptEnv_eq_one true h0 h1 _ _ _ _ _ 0, ?_,
    le_antisymm hF zero_le⟩
  rw [exec_fplatQuoteMonitor_eq]
  exact succProbability_attestQuotedAcceptEnv_eq_one false h0 h1 _ _ _ _ _ 0

-- Rollback and `checkEpoch` contrast: stale unseal `1` (no counter, `∅`), `0` (counter or `{0}`).
private example :
    let half : ℕ → ℕ → ℝ≥0 := fun _ _ => (1 : ℝ≥0) / 2
    let G := fun b ev C => attestEventGame b ev (dummyAdversary 2 _ _) C [] rollbackEnv 0
    Game.succProbability (G false .staleUnseal ∅) = 1 ∧
      Game.succProbability (G true .staleUnseal ∅) = 0 ∧
      Game.succProbability (G false .badUnseal ∅) = 0 ∧
      ¬ Game.IndistinguishableWithin (ucGame fplatQuoteNoCounter.toProtocol (dummyAdversary 2 _ _))
          (ucGame fplatQuote.toProtocol (dummyAdversary 2 _ _)) ucWithinCalls half ∧
      Game.succProbability (G false .staleUnseal {0}) = 0 := by
  intro half G
  have hF := fplatQuote_unsealFresh_succWithin (dummyAdversary 2 _ _) ∅ []
    (fun _ (_ : Unit) _ => True) 0 () rollbackEnv trivial
  have hB := fplatQuoteWith_unsealIntegrity_succWithin false (dummyAdversary 2 _ _) ∅ []
    (fun _ (_ : Unit) _ => True) 0 () rollbackEnv trivial
  refine ⟨succProbability_rollbackEnv_staleUnseal_eq_one _ (Finset.notMem_empty 0) [] 0,
    le_antisymm hF zero_le, le_antisymm hB zero_le,
    not_fplatQuoteNoCounter_indistinguishableWithin _ _ (κ := 0) (q := 4) le_rfl
      (by norm_num [half]), ?_⟩
  dsimp only [G]
  rw [Game.succProbability_eq_zero_iff, attestEventGame_dummyAdversary]
  refine (congrArg (PMF.map _) (closeEval_corruptRouter_pure _ (AttestMonitorState.input false)
    AttestMonitorState.backdoor 0 {0} _ _)).trans ?_
  simp only [rollbackEnv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, Finset.mem_singleton, ↓reduceIte, PMF.pure_bind]
  exact PMF.pure_map _ _

-- Post-seal unseal separation: `{0}`/`{0, 1}` break, `{1}` hides, dropping guard breaks at `∅`.
private example :
    let b₀ : SealedBlob := { eid := [true], prog := [false], epoch := 1, payload := [true] }
    let half : ℕ → ℕ → ℝ≥0 := fun _ _ => (1 : ℝ≥0) / 2
    let G := fun p C => attestSealIsolationGame true [true] [false] p (dummyAdversary 2 _ _) C []
    let Zc := corruptUnsealProbeEnv [true] [false] [true]
    let Zh : Environment 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR) :=
      fun _ _ => do
        let r ← queryParty 0 (.unsealState [true] b₀)
        return decide (r = some (.unsealed (some [true])))
    Game.advantage (G [true] {0} Zc 0) (G [false, true, false] {0} Zc 0) = 1 ∧
      ¬ Game.IndistinguishableWithin (G [true] {0, 1}) (G [false, true, false] {0, 1})
          (fun κ q Z => Game.WithinAllQueries κ q Z ∧ AttestAvoidsUnseal [true] (Z κ [])) half ∧
      Game.advantage (G [true] {1} Zc 0) (G [false, true, false] {1} Zc 0) = 0 ∧
      Game.advantage (G [true] ∅ Zh 0) (G [false, true, false] ∅ Zh 0) = 1 := by
  intro b₀ half G Zc Zh
  have hne : ([true] : List Bool) ≠ [false, true, false] := by decide
  have hhon := attestSealIsolationGame_eq true [true] [false] [true] [false, true, false]
    (dummyAdversary 2 _ _) (C := {1}) (by decide) [] Zc 0
    (corruptUnsealProbeEnv_avoidsUnseal _ _ _ 0 [])
  have hev (p : List Bool) : G p ∅ Zh 0 = PMF.pure (decide ((fplatQuoteOnInputWith true 0
      (.unsealState [true] b₀) (attestPostSealState false [true] [false] p)).1 =
      some (.unsealed (some [true])))) := by
    dsimp only [G, attestSealIsolationGame]
    refine (PMF.bind_congr_on_support _ _ _ fun ⟨⟩ _ => ?_).trans (PMF.bind_const _ _)
    refine (congrArg (fun m => (Machine.closeEval m).map Prod.fst)
      (execMachine_dummyAdversary_runFrom (fplatQuoteWith true).toProtocol 0 ∅ _ _)).trans
      (((congrArg (PMF.map Prod.fst) (Machine.closeEval_map _ _)).trans
        (PMF.map_comp _ _ _)).trans ((congrArg (PMF.map _) (closeEval_corruptRouter_pure _
          (fplatQuoteOnInputWith true) fplatQuoteOnBackdoor 0 ∅ _ _)).trans ?_))
    simp only [Zh, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, Finset.notMem_empty, ↓reduceIte, PMF.pure_bind]
    exact PMF.pure_map (fun r : Bool × AttestState => r.1) _
  refine ⟨advantage_corruptUnsealProbeEnv_eq_one true _ _ hne (by decide) [] 0,
    not_fplatQuoteWith_sealIsolation_of_mem true _ _ hne (by decide) [] (κ := 0) (q := 1) le_rfl
      (by norm_num [half]), by simp [G, hhon, Game.advantage], ?_⟩
  rw [hev [true], hev [false, true, false]]
  exact Game.advantage_pure_of_ne (by decide)

end Cslib.Crypto.Protocols.UC.Attestation
