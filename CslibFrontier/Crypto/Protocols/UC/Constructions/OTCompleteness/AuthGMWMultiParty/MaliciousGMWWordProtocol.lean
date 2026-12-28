/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCompose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Malicious `n`-Party Word-State GMW Protocol over `(fMultiHComWord, fHComMulWord)`

Composes the authenticated-wire-share hybrid protocol `maliciousGMWAuthHybrid`
(`MaliciousGMW.Hybrid`) with the compiled word-state `fAuthGMW` realization
`authGMWWordProtocol` (`AuthGMWMultiParty.AuthGMWWordState`) at capacity
`gmwCap n wIn wOut C = fun _ => gmwCapVal n wIn wOut C` (`#1212`).

## Model boundary

* This module constructs an **intermediate fixed-circuit** (`C`), **fixed-rank** (`n`, with
  `n ≥ 1` via `[NeZero n]` for strict-PPT word certification), **static-corruption**,
  pull-based word-port UC composition in this library's execution model (`#1212`, `#5285`).
* It inherits `authGMWHybridWord`'s synchronous-barrier, circuit-`C`-dependent branching,
  implicit-relay, and shared-transcript stand-ins (`AuthGMWWordState.lean`), as well as the
  fixed-instance, non-circuit-uniform `IsOraclePPTOn.finite_cases` PPT witness from
  `maliciousGMWAuthHybrid_handle_isOraclePPT_of_fixedFinite` (`MaliciousGMW.SimStep`, with
  computable `n`-bit binary state codec `Decoder.bitString n`).
* `maliciousGMWWordProtocol_isPPT_of_fixedFinite` establishes intermediate fixed-instance strict PPT
  (`Protocol.IsPPT`) in the library's word-port model only.
  `realizes_maliciousGMWWord_of_hComMul_syncBarrier` transfers the call-bounded
  statistical `Realizes` (`Emulates`) theorem of `maliciousGMWProtocolOfHComMul`
  (`AuthGMWCompose.lean`), **not** computational strict-PPT `EmulatesOn`. No distributed,
  party-local, circuit-uniform, or ITM UC ([Canetti2020]) claim is made.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordNetPort`: binary word port for the exposed network
  interface of `maliciousGMWWordProtocol` (`Unit` outer channel alongside `authGMWRealNetPort n`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol`: composition of
  `maliciousGMWAuthHybrid n wIn wOut C` with `authGMWWordProtocol n (gmwCap n wIn wOut C)`.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol_isPPT_of_fixedFinite`: intermediate
  fixed-instance / synchronous-barrier strict-PPT (`Protocol.IsPPT`) certificate over
  `(sfePartyPort n wIn wOut, maliciousGMWWordNetPort n)` for every fixed `n ≥ 1` (`[NeZero n]`) and
  fixed Boolean circuit `C` (`#1212` / `#5285`).
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWWordProtocol_eq`: exact UC execution
  distribution equality between `maliciousGMWWordProtocol` and `maliciousGMWProtocolOfHComMul`
  for all adversaries, corruption sets, environments, security parameters, and auxiliary inputs.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol_polyBounded`: unconditional polynomial
  call-bounded budget for `maliciousGMWWordProtocol n wIn wOut C`, matching
  `maliciousGMWProtocolOfHComMul_polyBounded`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMWWord_of_hComMul_syncBarrier`: intermediate
  fixed-circuit / synchronous-barrier statistical call-bounded realization step over
  `(fMultiHComWord, fHComMulWord)` targeting `fsfe (MPC.circuitFunctionality n wIn wOut C)`
  (`#1212` / `#5285`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], ePrint 2000/067 (rev. Feb 11,
  2020), Section 4, Section 6.1 (pp. 58-62, Theorem 22 and Corollaries 23-24), and
  Section 7.1.1 (p. 74): static-corruption UC execution and hybrid composition context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  ideal SFE (`fsfe`).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 (pp. 708-728) treat malicious security via the GMW
  zero-knowledge compiler (this construction instead evaluates Boolean circuits via committed
  authenticated shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM Polynomial
open scoped NNReal

/-! ### Definitions -/

section Definitions

/-- Binary network word port for `maliciousGMWWordProtocol n wIn wOut C` (`[NeZero n]`), pairing
`maliciousGMWAuthHybrid`'s trivial `Unit` network port with `authGMWRealNetPort n`. -/
noncomputable abbrev maliciousGMWWordNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n)

/-- Intermediate fixed-circuit (`C`), static-corruption word-state `MaliciousGMW` protocol over
`(fMultiHComWord, fHComMulWord)`, composing `maliciousGMWAuthHybrid` with `authGMWWordProtocol` at
fixed circuit capacity `gmwCap n wIn wOut C = fun _ => gmwCapVal n wIn wOut C`. Inherits
`authGMWHybridWord`'s synchronous-barrier, circuit-branching, implicit-relay, and shared-transcript
stand-ins (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) :=
  UC.compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocol n (gmwCap n wIn wOut C))

end Definitions

/-! ### Strict-PPT word certification (`maliciousGMWWordProtocol_isPPT_of_fixedFinite`) -/

section StrictPPT

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, the
outer hybrid uses `maliciousGMWAuthHybrid_isPPT_of_fixedFinite` via `IsOraclePPTOn.finite_cases`
with computable `n`-bit binary state codec `Decoder.bitString n`, and the subprotocol retains
`authGMWHybridWord`'s synchronous-barrier, circuit-`C`-dependent branching, implicit-relay, and
shared-transcript stand-ins; not ITM UC [Canetti2020]): `maliciousGMWWordProtocol n wIn wOut C`
satisfies `Protocol.IsPPT` over `(sfePartyPort n wIn wOut, maliciousGMWWordNetPort n)` at every
fixed `n ≥ 1` (`[NeZero n]`) and fixed Boolean circuit `C`. -/
theorem maliciousGMWWordProtocol_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocol n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n) :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite n wIn wOut C
    (authGMWWordProtocol_isPPT n (ComputableInPolyTime.const (gmwCapVal n wIn wOut C)))

end StrictPPT

/-! ### Execution equivalence, polynomial call bounds, and realization transfer -/

section ExecutionAndRealization

/-- Exact UC execution equivalence between `maliciousGMWWordProtocol n wIn wOut C` and
`maliciousGMWProtocolOfHComMul n wIn wOut C` for all adversaries, corruption sets, environments,
security parameters, and auxiliary inputs (`#1212`).

In this fixed-circuit, static-corruption, pull-based UC model, `maliciousGMWWordProtocol` and
`maliciousGMWProtocolOfHComMul` induce identical execution distributions by lifting
`eval_exec_authGMWWordProtocol_eq` through `exec_compose_dummy`. -/
theorem eval_exec_maliciousGMWWordProtocol_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) A Cset Z κ z).eval := by
  calc (exec (maliciousGMWWordProtocol n wIn wOut C) A Cset Z κ z).eval
      = (exec (maliciousGMWWordProtocol n wIn wOut C) (dummyAdversary n _ _) Cset
          (absorbAdversary Cset A Z) κ z).eval := by rw [exec_eq_exec_dummy]
    _ = (exec (authGMWWordProtocol n (gmwCap n wIn wOut C)) (dummyAdversary n _ _) Cset
          (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C)
            (absorbAdversary Cset A Z)) κ z).eval := by
          rw [maliciousGMWWordProtocol, exec_compose_dummy]
    _ = (exec (authGMWProtocol n (gmwCap n wIn wOut C)) (dummyAdversary n _ _) Cset
          (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C)
            (absorbAdversary Cset A Z)) κ z).eval :=
          eval_exec_authGMWWordProtocol_eq n (gmwCap n wIn wOut C) _ Cset _ κ z
    _ = (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) (dummyAdversary n _ _) Cset
          (absorbAdversary Cset A Z) κ z).eval := by
          rw [maliciousGMWProtocolOfHComMul, exec_compose_dummy]
    _ = (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) A Cset Z κ z).eval := by
          rw [← exec_eq_exec_dummy]

/-- Unconditional polynomial call budget for `maliciousGMWWordProtocol n wIn wOut C`, matching
`maliciousGMWProtocolOfHComMul_polyBounded`. -/
theorem maliciousGMWWordProtocol_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocol n wIn wOut C).PolyBounded
      ((Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) *
          (Polynomial.C (authGMWProtocolBudget n) + 1) +
        Polynomial.C (authGMWProtocolBudget n)) :=
  compose_polyBounded
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (authGMWWordProtocol_polyBounded n (gmwCap n wIn wOut C))

/-- Intermediate fixed-circuit / synchronous-barrier step of `#1212` / `#5285` (falls short of a
distributed, party-local, `C`-independent, circuit-uniform, strict-PPT UC realization, not
interactive Turing machine UC [Canetti2020]; `#1212` and `#5285` remain open):
`maliciousGMWWordProtocol n wIn wOut C` statistically UC-realizes
`fsfe (MPC.circuitFunctionality n wIn wOut C)` (`Realizes`, i.e., call-bounded `Emulates` rather
than computational strict-PPT `EmulatesOn`) over `(fMultiHComWord, fHComMulWord)`, inheriting the
synchronous-barrier, circuit-`C`-branching, implicit-relay, and shared-transcript stand-ins from
`authGMWHybrid` / `authGMWHybridWord`. -/
theorem realizes_maliciousGMWWord_of_hComMul_syncBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) :=
  (Emulates.of_eval_exec_eq (eval_exec_maliciousGMWWordProtocol_eq n wIn wOut C)).trans
    (realizes_maliciousGMW_of_hComMul_syncBarrier n wIn wOut C)

end ExecutionAndRealization

/-! ### Checked boundary and instantiation witnesses -/

section Witnesses

/-- Non-vacuity `n = 1` boundary witness for `maliciousGMWWordProtocol_isPPT_of_fixedFinite`
(`pairCount 1 = 0`, only `fMultiHComWord 1` in the subroutine family). -/
private example (C : Circuit Boolean.signature (1 * 1) (1 * 1)) :
    (maliciousGMWWordProtocol 1 1 1 C).IsPPT (sfePartyPort 1 1 1) (maliciousGMWWordNetPort 1) :=
  maliciousGMWWordProtocol_isPPT_of_fixedFinite 1 1 1 C

/-- Non-vacuity `n = 2` joint witness bundling strict PPT (`IsPPT`), unconditional call budget
`maliciousGMWWordProtocol_polyBounded`, component call budgets for `authGMWHybridWord` and
`fMultiHComWord`, and synchronous-barrier `Realizes`. -/
private example (C : Circuit Boolean.signature (2 * 1) (2 * 1)) :
    (maliciousGMWWordProtocol 2 1 1 C).IsPPT (sfePartyPort 2 1 1) (maliciousGMWWordNetPort 2) ∧
    (maliciousGMWWordProtocol 2 1 1 C).PolyBounded
      ((Polynomial.C (gmwHybridBudget 2 1 1 C) + 1) *
          (Polynomial.C (authGMWProtocolBudget 2) + 1) +
        Polynomial.C (authGMWProtocolBudget 2)) ∧
    (authGMWHybridWord 2 (gmwCap 2 1 1 C)).PolyBounded (Polynomial.C (authGMWHybridBudget 2)) ∧
    (fMultiHComWord 2 (authGMWMultiCap 2 (gmwCap 2 1 1 C))).toProtocol.PolyBounded 0 ∧
    Realizes (maliciousGMWWordProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)) :=
  ⟨maliciousGMWWordProtocol_isPPT_of_fixedFinite 2 1 1 C,
    maliciousGMWWordProtocol_polyBounded 2 1 1 C,
    authGMWHybridWord_polyBounded 2 (gmwCap 2 1 1 C),
    fMultiHComWord_polyBounded 2 (authGMWMultiCap 2 (gmwCap 2 1 1 C)),
    realizes_maliciousGMWWord_of_hComMul_syncBarrier 2 1 1 C⟩

/-- Non-vacuity `n = 3` execution-equivalence and simulator-extraction witness against
`dummyAdversary` on a `3`-party Boolean circuit. -/
private example (C : Circuit Boolean.signature (3 * 1) (3 * 1)) :
    (∀ (Cset : Finset (Fin 3))
        (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _)
        (κ : ℕ) (z : List Bool),
      (exec (maliciousGMWWordProtocol 3 1 1 C) (dummyAdversary 3 _ _) Cset Z κ z).eval =
        (exec (maliciousGMWProtocolOfHComMul 3 1 1 C) (dummyAdversary 3 _ _) Cset Z κ z).eval) ∧
    (∃ S pS, Adversary.PolyBounded S pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν, Negligible ν ∧
        ∀ (Cset : Finset (Fin 3))
          (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _),
          Z.PolyBounded pZ → ∀ κ z,
            advantage (maliciousGMWWordProtocol 3 1 1 C)
              (fsfe (MPC.circuitFunctionality 3 1 1 C)).toProtocol
              (dummyAdversary 3 _ _) S Cset Z κ z ≤ ν κ) :=
  ⟨fun Cset Z κ z => eval_exec_maliciousGMWWordProtocol_eq 3 1 1 C _ Cset Z κ z,
    realizes_maliciousGMWWord_of_hComMul_syncBarrier 3 1 1 C _ _ (dummyAdversary 3 _ _) 1
      (dummyAdversary_polyBounded 3 _ _)⟩

/-- Negative/boundary corruption-routing witness for `maliciousGMWWordProtocol`: an environment
directing `dummyAdversary` to impersonate party `0` via `fMultiHCom`'s `commit 0 true` input and
polling `queryCommit 0 0` succeeds with probability `1` when `0 ∈ C = {0}` (`PMF.pure true`), but
is rejected with probability `1` when `0 ∉ C = ∅` (`PMF.pure false`), separating the two
executions and verifying that honest party `0` cannot be impersonated on the exposed network port.
-/
private example (C : Circuit Boolean.signature (2 * 1) (2 * 1)) (κ : ℕ) (z : List Bool) :
    let Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _ := fun _ _ => do
      let _ ← queryAdv (.inr (.inr (.inr (.sub 0 (.inl (0, .commit 0 true))))))
      let r ← queryAdv (.inr (.inr (.inr (.sub 0 (.inr (.queryCommit 0 0))))))
      pure (match r with
        | .inr (.inr (.inr (.inr ⟨j, r'⟩))) =>
          Fin.cases (fun b => match b with | .inr (some (.committed 0 0)) => true | _ => false)
            (fun _ _ => false) j r'
        | _ => false)
    (exec (maliciousGMWWordProtocol 2 1 1 C) (dummyAdversary 2 _ _) ∅ Z κ z).eval =
        PMF.pure false ∧
      (exec (maliciousGMWWordProtocol 2 1 1 C) (dummyAdversary 2 _ _) ({0} : Finset (Fin 2))
        Z κ z).eval = PMF.pure true ∧
      (exec (maliciousGMWWordProtocol 2 1 1 C) (dummyAdversary 2 _ _) ({0} : Finset (Fin 2))
        Z κ z).eval ≠
        (exec (maliciousGMWWordProtocol 2 1 1 C) (dummyAdversary 2 _ _) ∅ Z κ z).eval := by
  intro Z
  have hstep (Cset : Finset (Fin 2)) :
      (exec (maliciousGMWWordProtocol 2 1 1 C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
        PMF.pure (decide ((0 : Fin 2) ∈ Cset)) := by
    rw [eval_exec_maliciousGMWWordProtocol_eq, maliciousGMWProtocolOfHComMul, exec_compose_dummy,
      exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    let cap := gmwCap 2 1 1 C
    let M := corruptRouter Cset (authGMWProtocol 2 cap κ Cset)
    let s0 : MultiHComState 2 :=
      MultiHComState.init 2 (authGMWMultiCap 2 cap κ) (decide Cset.Nonempty)
    let sub0 : AuthGMWSubState 2 cap κ Cset := Fin.cases s0 fun e =>
      HComMulState.init (authGMWPairCap cap κ)
        (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) Cset)
    have hMinit : M.init = pure (({}, sub0) : M.State) := by
      have hf : ∀ j : Fin (pairCount 2 + 1),
          (corruptRouter Cset (authGMWSubFamily 2 cap j κ Cset)).init = pure (sub0 j) :=
        fun j => Fin.cases rfl (fun _ => rfl) j
      exact (congrArg (· >>= _) ((congrArg OracleComp.pi (funext hf)).trans
        (OracleComp.pi_pure sub0))).trans ((pure_bind (m := ProbComp) sub0 _).trans
          (pure_bind (m := ProbComp) _ _))
    refine (congrArg (PMF.bind · _) ((congrArg ProbComp.eval hMinit).trans
      (ProbComp.eval_pure _))).trans ((PMF.pure_bind _ _).trans ?_)
    let r1 := routedPure Cset MultiHComState.stepInput MultiHComState.stepBackdoor
      (.inl (0, .commit 0 true)) s0
    let sub1 := Function.update sub0 0 r1.2
    let r2 := routedPure Cset MultiHComState.stepInput MultiHComState.stepBackdoor
      (.inr (.queryCommit 0 0)) (sub1 0)
    have hrh (q : AuthGMWRealQ 2) (s : Fin 2 → Bool) :
        ((routeCorrupt Cset (hybridWrap (NQ := AuthGMWRealQ 2) (NR := AuthGMWRealR 2)
            (maliciousGMWAuthHybrid 2 1 1 C κ Cset))).handle (.inr (.inr (.inr q)))).run s =
          (fun r => (Sum.inr (Sum.inr r), s)) <$> ProbOracleComp.query (Sum.inr q) := rfl
    have hri : (routeCorrupt Cset (hybridWrap (NQ := AuthGMWRealQ 2) (NR := AuthGMWRealR 2)
        (maliciousGMWAuthHybrid 2 1 1 C κ Cset))).init = pure (fun _ => false) := rfl
    dsimp only [absorbHybrid, Machine.link, Z, queryAdv]
    rw [hri]
    uc_norm [hrh]
    refine (congrArg (PMF.bind · _) (closeEval_authGMWReal_subNet_multiHCom 2 cap κ Cset
      (.inl (0, .commit 0 true)) {} sub0)).trans ((PMF.pure_bind _ _).trans ?_)
    refine (congrArg (PMF.bind · _) (closeEval_authGMWReal_subNet_multiHCom 2 cap κ Cset
      (.inr (.queryCommit 0 0)) {} sub1)).trans ((PMF.pure_bind _ _).trans ?_)
    have hcap : 0 < authGMWMultiCap 2 cap κ := by
      simp only [authGMWMultiCap, mpGMWMultiStride, cap, gmwCap, gmwCapVal_eq]
      exact Nat.mul_pos (by omega) (by omega)
    have hres : r2.1 = if (0 : Fin 2) ∈ Cset then .inr (some (.committed 0 0)) else .inr none := by
      rw [show r2 = routedPure Cset MultiHComState.stepInput MultiHComState.stepBackdoor
          (.inr (.queryCommit 0 0)) r1.2 from congrArg _ (Function.update_self 0 r1.2 sub0),
        routedPure_inr]
      dsimp only [r1]
      rw [routedPure_inl]
      by_cases h0 : (0 : Fin 2) ∈ Cset <;>
        simp [h0, s0, MultiHComState.init, MultiHComState.stepInput, MultiHComState.stepBackdoor,
          hcap]
    refine congrArg PMF.pure ((congrArg (fun b => match b with
      | .inr (some (.committed 0 0)) => true | _ => false) hres).trans ?_)
    by_cases h0 : (0 : Fin 2) ∈ Cset <;> simp [h0]
  have h0 := hstep ∅
  have h1 := hstep ({0} : Finset (Fin 2))
  simp only [Finset.notMem_empty, decide_false, Finset.mem_singleton, decide_true] at h0 h1
  exact ⟨h0, h1, fun h => by simpa using congrArg (fun p => p true) (h1.symm.trans (h.trans h0))⟩

end Witnesses

end Cslib.Crypto.Protocols.UC

end
