/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBitOT
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Tactic.RealizePPT

/-!
# Secure Evaluation of Randomized Polynomial-Time Functions over Oblivious Transfer

Original library step toward `#1212`, `#5285`, and `#10521` (not a registered textbook endpoint).
The randomized circuit-family results of `randSFEProtocol` and `randSFEProtocolOfBitOT` evaluate a
given uniform family of Boolean circuits `fsfeRandCircuitFamily`. This module removes the circuit
from the ideal functionality, lifting `fsfePolyTime` to randomized functions:
`fsfeRandPolyTime n wIn wRand wOut F` draws a uniform `wRand κ`-bit tape `r` once when the last
party submits and evaluates `F : ℕ × List Bool → List Bool` directly on
`(κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` (matching `randCircuitEval` and `MPC.wordRandomizedFunctionality`). Every
`F` computable in polynomial time from `(1^κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` with unary-computable widths is
compiled once by `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily` and composed with
`randSFEProtocol` (over ideal deterministic `fsfeCircuitFamily`) and `randSFEProtocolOfBitOT` (over
local ideal bit OT `fot Bool`).

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------+
| Ideal Functionality fsfeRandPolyTime n wIn wRand wOut F                         |
| Parties: i : Fin n. Static Cset routed externally via corruptRouter Cset.       |
| Init:    base := { secParam := kappa } (inputs := none, delivered := false,     |
|          aborted := false), tape := 0^(wRand kappa) (placeholder, never read).  |
+---------------------------------------------------------------------------------+
| Party i -- SFEInput.input val / query  (val : List Bool):                       |
|   input val: write-once submission of val when val.length = wIn secParam        |
|              (wrong lengths and later inputs are no-ops). If this submission    |
|              completes all n inputs, draw tape uniformly from                   |
|              {0,1}^(wRand kappa). Return none.                                  |
|   query:     if delivered i, return y_i (none if some input is missing), where  |
|                y_i[j] := F(secParam, x_0 || ... || x_(n-1) || tape)             |
|                          [i * wOut secParam + j] for j < wOut secParam          |
|                (false past the end of F's output);                              |
|              else if aborted, return aborted; else return none.                 |
| Backdoor -- SFEBackdoor.query / deliver i / abort:                              |
|   status / selective delivery / abort via RandSFEFamilyState.backdoor.          |
|   The tape is neither changed nor leaked.                                       |
+---------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Equality holds for executions, not for the two functionalities

`fsfeRandCircuitFamily n wIn wRand wOut C` and `fsfeRandPolyTime n wIn wRand wOut F` share the
state type `RandSFEFamilyState n` and the transition `RandSFEFamilyState.inputWith`, yet are
distinct functionalities even when `C` computes `F`: on an unreachable state whose stored inputs or
tape do not sum to `n * wIn κ + wRand κ` bits, `randCircuitEval` misaligns the wires of `C` and
need not match the padded output of `F`. Reachable states always satisfy `SFEFamilyState.Valid` and
keep tape length `wRand κ`, so `eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime` proves exact
equality of output laws for every adversary, environment, corruption set, security parameter, and
auxiliary input (assuming `C κ` computes `F (κ, ·)` only at that `κ`). When `wRand κ = 0`,
`eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero` recovers `fsfePolyTime` identically,
and when `∀ κ, wRand κ = 0`, `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero` transports
`Computational.Profile.execCut` directly to `fsfePolyTime`.

Because `IdealFunctionality.IsPPT` quantifies over all states, `fsfeRandPolyTime_isPPT` instantiates
the shared `RandSFEFamilyState.isPPT_of_inputWith` certificate and reuses
`computable_polyTimeSFEEval` at `n + 1` via `Fin.snoc` rather than transporting
`fsfeRandCircuitFamily_isPPT`. Reachable execution caps are transported from
`fsfeRandCircuitFamily` to `fsfeRandPolyTime` by `RepliesFitOn.of_eval_run_eq` in
`execCap_fsfeRandPolyTime_of_eval`, `witness_fsfeRandCircuitFamily_fsfeRandPolyTime`, and
`witness_dummy_fsfeRandPolyTime`, keeping the simulator unchanged.

## Model boundary

Every emulation result is an intermediate step toward `#1212` (supporting `#5285` and `#10521`),
with zero computational hardness assumptions; `#1212`, `#5285`, `#5293`, and `#10521` remain open.
The circuit family `C` is chosen from `F` and the widths alone, before the control port, adversary,
corruption set, environment, and auxiliary-input sampler.

* **Uniform-tape one-shot functions, constant party count (`#1212`, `#5285`).** `F` is a
  deterministic function of `(κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` for a single exact uniform tape `r` of
  polynomial length `wRand κ` (`BitString.uniformBits`); reactive multi-round functionalities and
  non-dyadic distributions outside exact fixed-length uniform-tape sampling are not treated. The
  placeholder tape `0^(wRand κ)` is allocated at initialization so per-step state growth depends
  only on the request word; polls read it only after all inputs arrive (and for `n = 0` no party
  exists to poll). The party count `n` is a fixed constant, not a function `n(κ)`; word-port
  certificates and emulation require `n ≥ 1` (`NeZero n`), while `fsfeRandPolyTime`,
  `randCircuitEval_eq_polyTimeSFEEval`, both execution-equality theorems, and
  `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` hold for all `n`, including `n = 0`.
* **Synchronous barriers, broadcast, and local bit OT (`#1212`).** The bit-OT theorem carries the
  suffix `_of_syncBarrier` and inherits from `randSFEProtocolOfBitOT` (and hence
  `maliciousGMWCircuitFamilyProtocolOfBitOT`, including at `n = 2`) monolithic synchronous barrier
  and abort activations, corruption-set branching, an implicit non-equivocating authenticated
  broadcast modeled by shared transcripts (not a broadcast functionality), inline authenticated
  point-to-point channels, and local (non-global) ideal `fot Bool` in nested dynamic sessions in
  both directions for each unordered pair (no OT reversal). The theorem over ideal deterministic
  `fsfeCircuitFamily` does not use those stand-ins.
* **Adversaries, environments, and targets (`#5293`, `#10521`).** Emulation and concrete witnesses
  require strict-PPT `SteadyAdversaryAdmissible` adversaries (at `Finset.univ`, both simulators run
  the real protocol locally). Execution-cut profiles additionally require `HasPolyRequestCost` (a
  bound over all reply sequences, not only reachable ones). Without the execution cap,
  `randSFEOfBitOTSource` requires a polynomial call bound after absorbing the adversary unless the
  corruption set is downward closed. Over bit OT, the call-indexed `Computational.ConcreteWitness`
  uses the uncapped target `maliciousGMWCircuitFamilyCallTarget`, while the designated
  `Computational.Witness` and execution-cut `Computational.EmulatesOn` target
  `Computational.Profile.execCut` (over ideal `fsfeCircuitFamily`, the `Computational.RuntimeBudget`
  concrete witness targets `Computational.ConcreteProfile.ofRuntime` of
  `Computational.Profile.execCut` with reply-cap floor `0`, bounding only the environment and
  sampler). Both closed untruncated strict-PPT output laws drop steadiness and need only strict PPT
  and `AdversaryRequestCostBounded`. Neither `Computational.Realizes` nor
  `Computational.BoundedEmulation` is proved here, and `Computational.Close` quantifies over
  uniform strict-PPT samplers rather than non-uniform advice.
* **UC model and computability.** Static corruption, one session, and pull-based binary word ports;
  no equivalence with interactive Turing machine UC [Canetti2020] is claimed. `fsfeRandPolyTime` is
  computable, while `randSFEProtocolOfBitOT`, `randSFESimOfBitOT`, `randSFEOfBitOTErr`, and their
  ports and profiles are `noncomputable` (inherited from `maliciousGMWCircuitFamilyProtocolOfBitOT`
  and `ℝ≥0`); strict-PPT certificates supply explicit polynomial-time machines and codecs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fsfeRandPolyTime`: ideal randomized secure evaluation of `F` with
  abort, reusing `polyTimeSFEEval` and `RandSFEFamilyState.inputWith`.

## Main results

* `Cslib.Crypto.Protocols.UC.randCircuitEval_eq_polyTimeSFEEval`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime`,
  `Cslib.Crypto.Protocols.UC.exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime`: a circuit family
  computing `F` induces the same execution output laws, and a uniform one exists for every `n`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero`: exact
  recovery of deterministic `fsfePolyTime` whenever `wRand κ = 0`.
* `Cslib.Crypto.Protocols.UC.fsfeRandPolyTime_isPPT`: uniform strict PPT of `fsfeRandPolyTime`.
* `Cslib.Crypto.Protocols.UC.execCap_fsfeRandPolyTime_of_eval`: reachable execution-cap transport
  from `fsfeRandCircuitFamily` to `fsfeRandPolyTime` whenever `C` computes `F`.
* `Cslib.Crypto.Protocols.UC.witness_fsfeRandCircuitFamily_fsfeRandPolyTime`: exact
  simulator-preserving `Computational.Witness` from `randSFEExecCutTarget` to
  `Computational.Profile.execCut` of `fsfeRandPolyTime`.
* `Cslib.Crypto.Protocols.UC.witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero`: exact
  simulator-preserving `Computational.Profile.execCut` transport from `fsfeRandPolyTime` to
  deterministic `fsfePolyTime` when `∀ κ, wRand κ = 0`.
* `Cslib.Crypto.Protocols.UC.witness_dummy_fsfeRandPolyTime`: direct `dummyAdversary`
  `Computational.Profile.execCut` witness for `fsfeRandPolyTime` from a circuit-family simulator.
* `Cslib.Crypto.Protocols.UC.exists_randSFE_emulatesOn_fsfeRandPolyTime`: `n` parties over ideal
  deterministic `fsfeCircuitFamily`, with exact error `0`.
* `Cslib.Crypto.Protocols.UC.exists_randSFEOfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier`: `n`
  parties over local ideal bit OT with synchronous barriers and implicit broadcast.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): background
  on randomized functionalities with a shared random tape and coin-sharing reduction.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfe` and `fsfeRandCircuitFamily`.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: context for the UC
  execution and emulation model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ideal functionality -/

/-- Ideal `n`-party randomized secure evaluation with abort of `F`, where
`F (κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` lists the parties' `wOut κ`-bit outputs in order (padded with `false` or
truncated as in `polyTimeSFEEval`) on the parties' `wIn κ`-bit inputs and a uniform `wRand κ`-bit
tape `r` drawn once when the last input arrives. Captures `κ` and a `false`-filled placeholder tape
at `init`, rejects wrong-length inputs, and handles delivery and abort as in
`fsfeRandCircuitFamily`. The definition mentions no circuit and no computability assumption. -/
@[expose] def fsfeRandPolyTime (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) :
    IdealFunctionality n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) where
  State := RandSFEFamilyState n
  init κ _ := pure { base := { secParam := κ }, tape := List.replicate (wRand κ) false }
  onInput i x s := RandSFEFamilyState.inputWith wIn
    (fun κ tape => polyTimeSFEEval n (wOut κ) fun u => F (κ, u ++ tape)) i x s
  onBackdoor q s := pure (RandSFEFamilyState.backdoor q s)

/-! ### Agreement with circuit-family and deterministic functionalities -/

/-- A circuit whose output bits are the padded bits of `F` gives every party the same output as
`polyTimeSFEEval` on `u ↦ F (u ++ tape)` whenever the concatenated inputs and tape have exact total
length `n * wIn + wRand` (in particular, when every `x j` has length `wIn` and `tape` has length
`wRand`). -/
theorem randCircuitEval_eq_polyTimeSFEEval {n wIn wRand wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn + wRand) (n * wOut)} {F : List Bool → List Bool}
    (hC : ∀ x j, C.eval Boolean.interpretation x j = (F (List.ofFn x)).getD j.val false)
    {tape : List Bool} {x : Fin n → List Bool}
    (hlen : ((List.ofFn x).flatten ++ tape).length = n * wIn + wRand) (i : Fin n) :
    randCircuitEval n wIn wRand wOut C tape x i =
      polyTimeSFEEval n wOut (fun u => F (u ++ tape)) x i := by
  rw [randCircuitEval, ← BitString.ofFn_ofList hlen, Cslib.Complexity.evalCircuitOutputs_code,
    BitString.listBlock_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [BitString.block_apply, hC, BitString.ofFn_ofList hlen, finProdFinEquiv_apply_val,
    Nat.add_comm, Nat.mul_comm]

/-- At security parameter `κ`, if the circuit `C κ` computes the padded output bits of `F (κ, ·)`,
then `fsfeRandCircuitFamily` for `C` and `fsfeRandPolyTime` for `F` have the same output law in
every execution at `κ`, regardless of circuits at `κ' ≠ κ`. Holds for every `n` (including `n = 0`),
with no computability assumption and for arbitrary adversaries and environments. The two
functionalities themselves differ on unreachable states with wrong-length inputs or tape. -/
theorem eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) :
    (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A Cset Z κ z).eval =
      (exec (fsfeRandPolyTime n wIn wRand wOut F).toProtocol A Cset Z κ z).eval := by
  let evalF (κ' : ℕ) (tape : List Bool) :=
    polyTimeSFEEval n (wOut κ') fun u => F (κ', u ++ tape)
  have hstep (i x) {s : RandSFEFamilyState n}
      (hs : s.base.Valid wIn κ ∧ s.tape.length = wRand κ) :
      RandSFEFamilyState.input wIn wRand wOut C i x s =
        RandSFEFamilyState.inputWith wIn evalF i x s := by
    cases x with
    | input _ => rfl
    | query =>
      have hq := congrArg Prod.fst (SFEFamilyState.inputWith_congr
        (eval₁ := fun κ' => randCircuitEval n (wIn κ') (wRand κ') (wOut κ') (C κ') s.tape)
        (eval₂ := fun κ' => evalF κ' s.tape)
        (fun x hx => randCircuitEval_eq_polyTimeSFEEval (C := C κ) (F := fun u => F (κ, u))
          (n := n) (wIn := wIn κ) (wRand := wRand κ) (wOut := wOut κ) (tape := s.tape) (x := x) hC
          (by simp [List.length_flatten, Function.comp_def, hx, hs.2]))
        i .query hs.1)
      exact congrArg (fun o => pure (o, s)) hq
  refine eval_exec_eq_of_kernel (π₁ := (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol)
    (π₂ := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) A Cset Z κ z
    (fun s : RandSFEFamilyState n => s.base.Valid wIn κ ∧ s.tape.length = wRand κ)
    (fun s : RandSFEFamilyState n => (PMF.pure s : PMF (RandSFEFamilyState n))) ?_ ?_ ?_ ?_
  · exact PMF.pure_bind _ _
  · intro s hs
    obtain rfl : s = (⟨{ secParam := κ }, List.replicate (wRand κ) false⟩ :
        RandSFEFamilyState n) := (PMF.mem_support_pure_iff _ _).mp hs
    exact ⟨⟨rfl, fun _ _ h => nomatch h⟩, List.length_replicate⟩
  · rintro (⟨i, x⟩ | q) (s : RandSFEFamilyState n) hs
    · change (Machine.closeEval (ProbOracleComp.sample
          (RandSFEFamilyState.input wIn wRand wOut C i x s))).bind
          (fun y => (PMF.pure y.2).map (y.1, ·)) =
        (PMF.pure s).bind fun s₂ => Machine.closeEval (ProbOracleComp.sample
          (RandSFEFamilyState.inputWith wIn evalF i x s₂))
      simp only [Machine.closeEval_sample, PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind,
        hstep i x hs]
    · change ((PMF.pure (RandSFEFamilyState.backdoor q s)).bind fun y =>
          (PMF.pure y.2).map (y.1, ·)) =
        (PMF.pure s).bind fun s₂ => PMF.pure (RandSFEFamilyState.backdoor q s₂)
      rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
  · rintro (⟨i, v | _⟩ | q) (s : RandSFEFamilyState n) hs
    · intro (y : Option (SFEOutput (List Bool)) × RandSFEFamilyState n) hy
      have hy' : y ∈ (RandSFEFamilyState.input wIn wRand wOut C i (.input v) s).eval.support :=
        (congrArg (y ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hy
      have hb : (s.base.submit wIn i v).Valid wIn κ := hs.1.inputWith _ i (.input v)
      dsimp only [RandSFEFamilyState.input, RandSFEFamilyState.inputWith] at hy'
      split_ifs at hy'
      · rw [ProbComp.eval_map, BitString.eval_uniformBits, PMF.mem_support_map_iff] at hy'
        obtain ⟨t, ht, rfl⟩ := hy'
        exact ⟨hb, (BitString.length_of_mem_support_uniformList ht).trans hs.2⟩
      · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
        exact ⟨hb, hs.2⟩
    · intro y hy
      obtain rfl : y = (_, s) := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs
    · intro y hy
      obtain rfl : y = RandSFEFamilyState.backdoor q s := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨hs.1.backdoor q, hs.2⟩

/-- At any security parameter `κ` with empty random tape (`wRand κ = 0`), `fsfeRandPolyTime` has the
exact same execution output law as deterministic `fsfePolyTime`, regardless of `wRand` at `κ' ≠ κ`.
Holds for every `n` (including `n = 0`), with no computability assumption and for arbitrary
adversaries and environments. -/
theorem eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero {n : ℕ}
    {wIn wRand wOut : ℕ → ℕ} (F : ℕ × List Bool → List Bool) {κ : ℕ}
    (hwRand : wRand κ = 0) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) :
    (exec (fsfeRandPolyTime n wIn wRand wOut F).toProtocol A Cset Z κ z).eval =
      (exec (fsfePolyTime n wIn wOut F).toProtocol A Cset Z κ z).eval := by
  let evalR (κ' : ℕ) (tape : List Bool) :=
    polyTimeSFEEval n (wOut κ') fun u => F (κ', u ++ tape)
  let evalD (κ' : ℕ) := polyTimeSFEEval n (wOut κ') fun u => F (κ', u)
  have hsub (i : Fin n) (v : List Bool) {s : RandSFEFamilyState n} (hs : s.tape = []) :
      (RandSFEFamilyState.inputWith wIn evalR i (.input v) s).eval =
        PMF.pure (none, ⟨s.base.submit wIn i v, []⟩) := by
    dsimp only [RandSFEFamilyState.inputWith]
    split_ifs <;> simp [hs]
  have hdet (i : Fin n) (v : List Bool) (b : SFEFamilyState n) :
      SFEFamilyState.inputWith wIn evalD i (.input v) b = (none, b.submit wIn i v) := by
    dsimp only [SFEFamilyState.submit, SFEFamilyState.inputWith, SFEState.input]
    split_ifs <;> rfl
  refine eval_exec_eq_of_kernel (π₁ := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
    (π₂ := (fsfePolyTime n wIn wOut F).toProtocol) A Cset Z κ z
    (fun s : RandSFEFamilyState n => s.tape = [])
    (fun s : RandSFEFamilyState n => (PMF.pure s.base : PMF (SFEFamilyState n))) ?_ ?_ ?_ ?_
  · exact PMF.pure_bind _ _
  · intro s hs
    obtain rfl : s = (⟨{ secParam := κ }, List.replicate (wRand κ) false⟩ :
        RandSFEFamilyState n) := (PMF.mem_support_pure_iff _ _).mp hs
    simp [hwRand]
  · rintro (⟨i, v | _⟩ | q) (s : RandSFEFamilyState n) hs
    · change (Machine.closeEval (ProbOracleComp.sample
          (RandSFEFamilyState.inputWith wIn evalR i (.input v) s))).bind
          (fun y => (PMF.pure y.2.base).map (y.1, ·)) =
        (PMF.pure s.base).bind fun b => PMF.pure (SFEFamilyState.inputWith wIn evalD i (.input v) b)
      rw [Machine.closeEval_sample, hsub i v hs, PMF.pure_bind, PMF.pure_map, PMF.pure_bind,
        hdet i v s.base]
    · change ((PMF.pure (s.base.sfe.partyOutput (evalR s.base.secParam s.tape) i, s)).bind
          fun y => (PMF.pure y.2.base).map (y.1, ·)) =
        (PMF.pure s.base).bind fun b => PMF.pure (b.sfe.partyOutput (evalD b.secParam) i, b)
      simp only [PMF.pure_bind, PMF.pure_map, evalR, evalD, hs, List.append_nil]
    · change ((PMF.pure (RandSFEFamilyState.backdoor q s)).bind
          fun y => (PMF.pure y.2.base).map (y.1, ·)) =
        (PMF.pure s.base).bind fun b => PMF.pure (SFEFamilyState.backdoor q b)
      rw [PMF.pure_bind, PMF.pure_map, PMF.pure_bind]
      rfl
  · rintro (⟨i, v | _⟩ | q) (s : RandSFEFamilyState n) hs
    · intro (y : Option (SFEOutput (List Bool)) × RandSFEFamilyState n) hy
      have hy' : y ∈ (RandSFEFamilyState.inputWith wIn evalR i (.input v) s).eval.support :=
        (congrArg (y ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hy
      rw [hsub i v hs, PMF.mem_support_pure_iff] at hy'
      exact hy' ▸ rfl
    · intro y hy
      obtain rfl : y = (_, s) := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs
    · intro y hy
      obtain rfl : y = RandSFEFamilyState.backdoor q s := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs

/-! ### Uniform strict PPT -/

/-- For every fixed `n ≥ 1`, `fsfeRandPolyTime n wIn wRand wOut F` is uniform strict PPT over the
word ports of `fsfeRandCircuitFamily` whenever `F` is computable in polynomial time from
`(1^κ, x ‖ r)`, `wIn` is computable in polynomial time from `1^κ` to binary `encNat`, and `wRand`
and `wOut` are computable in polynomial time from `1^κ` to unary `encUnary` (static-corruption,
pull-based word-port model; not ITM UC [Canetti2020]). -/
theorem fsfeRandPolyTime_isPPT (n : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    (fsfeRandPolyTime n wIn wRand wOut F).IsPPT (sfeFamilyPartyPort n) (sfeBackPort n) := by
  refine RandSFEFamilyState.isPPT_of_inputWith n hwIn hwRand fun i => ?_
  have hpair := ComputableInPolyTime.fst (encProd encUnary encBits) (encFinFn n encBits)
  have hx := ComputableInPolyTime.snd (encProd encUnary encBits) (encFinFn n encBits)
  have hsnoc : ComputableInPolyTime
      (fun ((_, tape), x) => Fin.snoc x tape)
      (encProd (encProd encUnary encBits) (encFinFn n encBits)) (encFinFn (n + 1) encBits) :=
    ComputableInPolyTime.finFn fun j => Fin.lastCases
      (hpair.snd'.of_enc_eq fun ⟨⟨_, _⟩, _⟩ => by simp only [Fin.snoc_last])
      (fun k => ((ComputableInPolyTime.finFn_apply encBits k).comp hx).of_enc_eq
        fun ⟨⟨_, _⟩, _⟩ => by simp only [Function.comp_apply, Fin.snoc_castSucc]) j
  refine ((computable_polyTimeSFEEval hwOut hF i.castSucc).comp
    (hpair.fst'.prod hsnoc)).of_enc_eq fun ⟨⟨κ, tape⟩, x⟩ => ?_
  simp only [encBits_apply, Function.comp_apply, polyTimeSFEEval, Fin.val_castSucc,
    List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.flatten_append,
    List.flatten_singleton]

/-! ### Transport of execution caps and witnesses -/

section Transport

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
  {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

/-- Reachable execution-cap transport from `fsfeRandCircuitFamily` to `fsfeRandPolyTime` whenever
`C` computes the padded output bits of `F` at every security parameter. Transfers reachable reply
caps via `RepliesFitOn.of_eval_run_eq` using `eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime`,
with no uniformity or width-bound premise. -/
theorem execCap_fsfeRandPolyTime_of_eval
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR} {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (h : Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol S Cset Z := by
  obtain ⟨hA, cap, hcap, hfit⟩ := h
  refine ⟨hA, cap, hcap, fun e σ oracle t s hs => ?_⟩
  apply RepliesFitOn.of_eval_run_eq (M₂ := corruptRouter Cset
    ((fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol e.secParam Cset)) _ hs
    (hfit e σ oracle t)
  intro p
  simpa only [exec_dummyAdversary] using
    (eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime e.secParam (hC e.secParam)
      (dummyAdversary n _ _) Cset (fun _ _ => p) []).symm

/-- Exact simulator-preserving execution-cut witness from `fsfeRandCircuitFamily` to
`fsfeRandPolyTime` whenever `C` computes the padded output bits of `F` at every security parameter.
Requires no uniformity or width-bound premise beyond pointwise circuit-function agreement and
eligibility (strict PPT) of `S`; reachable reply caps transfer via `RepliesFitOn.of_eval_run_eq`. -/
theorem witness_fsfeRandCircuitFamily_fsfeRandPolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : (randSFEExecCutTarget n wIn wRand wOut C ctl).Eligible ctl S) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol S S where
  eligible := hS
  carry _ _ hZ := hZ.imp_right (execCap_fsfeRandPolyTime_of_eval hC)
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ) S Cset Z

/-- Exact simulator-preserving `Computational.Profile.execCut` transport from `fsfeRandPolyTime` to
deterministic `fsfePolyTime` whenever `wRand κ = 0` for every security parameter `κ`. Reachable
reply caps transfer via `RepliesFitOn.of_eval_run_eq` using
`eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero`. -/
theorem witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero
    (hwRand : ∀ κ, wRand κ = 0)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) ctl) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol)
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      (fsfePolyTime n wIn wOut F).toProtocol S S where
  eligible := ⟨hS, trivial⟩
  carry Cset Z hZ := by
    obtain ⟨hZ, hA, cap, hcap, hfit⟩ := hZ
    refine ⟨hZ, hA, cap, hcap, fun e σ oracle t s hs => ?_⟩
    apply RepliesFitOn.of_eval_run_eq (M₂ := corruptRouter Cset
      ((fsfeRandPolyTime n wIn wRand wOut F).toProtocol e.secParam Cset)) _ hs (hfit e σ oracle t)
    intro p
    simpa only [exec_dummyAdversary] using
      (eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand e.secParam)
        (dummyAdversary n _ _) Cset (fun _ _ => p) []).symm
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand κ) S Cset Z

/-- Direct `dummyAdversary` execution-cut witness for `fsfeRandPolyTime` obtained from a strict-PPT
simulator `D`, a polynomially bounded output width `wOut`, a `HasPolyRequestCost` premise on tested
environments, and closeness of `π` against `dummyAdversary` to `fsfeRandCircuitFamily` with
`compSim D (dummyAdversary n _ _)`. Combines `execCap_fsfeRandCircuitFamily_of_cost`,
`absorbAdversary_dummy`, and `witness_fsfeRandCircuitFamily_fsfeRandPolyTime`. -/
theorem witness_dummy_fsfeRandPolyTime {NetQ NetR : Type}
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hwOut : PolynomiallyBounded wOut)
    {net : WordPort (RoutedNetQ n (SFEInput (List Bool)) NetQ)
      (RoutedNetR (SFEOutput (List Bool)) NetR)}
    {src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR)}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    {D : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR)}
    (hD : D.IsPPT (sfeFamilyIdealNetPort n) net)
    (hsrc : ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) net (dummyAdversary n _ _) Cset Z →
      HasPolyRequestCost (sfeFamilyPartyPort n) net Z)
    (hclose : ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) net (dummyAdversary n _ _) Cset Z →
      Computational.Close (exec π (dummyAdversary n _ _) Cset Z)
        (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim D (dummyAdversary n _ _)) Cset Z)) :
    Computational.Witness (sfeFamilyPartyPort n) net src
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
      π (fsfeRandPolyTime n wIn wRand wOut F).toProtocol (dummyAdversary n _ _) D := by
  refine Computational.Witness.trans ?_
    (witness_fsfeRandCircuitFamily_fsfeRandPolyTime (ctl := net) hC ⟨hD, trivial⟩)
  exact ⟨⟨hD, trivial⟩,
    fun Cset Z hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C hwOut hD Cset
      (hsrc Cset Z hZ)⟩,
    fun Cset Z hZ => (hclose Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

end Transport

/-! ### Protocols for randomized polynomial-time functions -/

section Protocols

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- Every polynomial-time `F` with unary-computable input, tape, and output widths has a uniform
polynomial-time family `C` of De Morgan circuits that computes the padded output bits of `F` and for
which `fsfeRandCircuitFamily` has the same execution output laws as `fsfeRandPolyTime`. This holds
for every `n`, including `n = 0`. -/
theorem exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime (n : ℕ)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR) (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A Cset Z κ z).eval =
          (exec (fsfeRandPolyTime n wIn wRand wOut F).toProtocol A Cset Z κ z).eval := by
  obtain ⟨C, hcode, hC⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    (by realize_ppt : ComputableInPolyTime (fun κ => n * wIn κ + wRand κ) encUnary encUnary)
    (by realize_ppt : ComputableInPolyTime (fun κ => n * wOut κ) encUnary encUnary) hF
  exact ⟨C, hcode, hC, fun A Cset Z κ =>
    eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ) A Cset Z⟩

/-- **Intermediate `n`-party step over ideal deterministic SFE** (`#1212`, `#5285`, `#10521`;
static corruption, one session, pull-based word ports, `SteadyAdversaryAdmissible` adversaries
`#5293`, `HasPolyRequestCost` environments for execution-cut profiles `#10521`; neither
`Computational.Realizes` nor `Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every fixed `n ≥ 1` and every polynomial-time `F` with unary-computable widths there is a
uniform circuit family `C` computing the padded bits of `F` such that
`randSFEProtocol n wIn wRand wOut C` (over ideal deterministic `fsfeCircuitFamily`, with no
synchronous barrier or implicit broadcast) is uniform strict PPT, matches
`fsfeRandPolyTime n wIn wRand wOut F` with `compSim (randSFESim n wIn wRand wOut C) A` identically
for every (possibly unbounded) adversary and environment, admits a direct `dummyAdversary` witness
with `randSFESim n wIn wRand wOut C` into `Computational.Profile.execCut`, emulates
`fsfeRandPolyTime` over every control port in both the uncapped and `Computational.Profile.execCut`
profiles with a zero-error `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness`
into `Computational.ConcreteProfile.ofRuntime` of `Computational.Profile.execCut` (reply-cap floor
`0`, bounding only the environment and sampler), and has uniform strict-PPT untruncated real and
ideal output laws for every strict-PPT `AdversaryRequestCostBounded` adversary (no steadiness
required) and strict-PPT `HasPolyRequestCost` environment. -/
theorem exists_randSFE_emulatesOn_fsfeRandPolyTime (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocol n wIn wRand wOut C
      let D := randSFESim n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFERealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (sfeFamilyIdealNetPort n)) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
          (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR)
        (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec π A Cset Z κ z).eval = (exec ideal (compSim D A) Cset Z κ z).eval) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFESource n ctl) (Computational.Profile.all (sfeFamilyIdealNetPort n)) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEExecCutSource n ctl) tgt π ideal ∧
        (∀ A, (randSFEExecCutSource n ctl).Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
              (randSFEExecCutSource n ctl) (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b) (fun _ _ => 0)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hD := randSFESim_isPPT n C hwIn hwRand hcode
  have heq {AdvQ AdvR : Type}
      (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ AdvQ AdvR)
      (Cset Z κ z) :=
    (eval_exec_randSFE_compSim_eq n wIn wRand wOut C A Cset Z κ z).trans (hexec _ Cset Z κ z)
  refine ⟨C, hcode, hC, randSFEProtocol_isPPT n C hwIn hwRand hcode, heq,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      (fun Cset Z _ => Computational.Close.of_eval_eq
        (eval_exec_randSFE_compSim_eq n wIn wRand wOut C (dummyAdversary n _ _) Cset Z)),
    fun ctl => ?_⟩
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFE_emulatesOn C hwIn hwRand hcode),
    (randSFE_emulatesOn_execCut C hwIn hwRand hcode).trans
      (fun _ hS => ⟨_, witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hS⟩),
    fun A hA => ?_,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFE_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFE_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr
          (hexec _ Cset Z)⟩⟩
  have cw := randSFE_execCut_concreteWitness C hwIn hwRand hcode hA
  exact Computational.ConcreteWitness.of_eval_eq cw.eligible
    (fun κ b Cset Z draw h =>
      let hc := cw.carry κ b Cset Z draw h
      ⟨execCap_fsfeRandPolyTime_of_eval hC hc.1, hc.2⟩)
    (heq A)

/-- **Intermediate `n`-party step toward `#1212` and `#5285` over local ideal bit OT** under the
module's model boundary (synchronous barriers, corruption-set branching, local ideal `fot Bool` in
both directions per unordered pair with inline authenticated channels, non-equivocating broadcast
modeled implicitly by shared transcripts rather than by a broadcast functionality, static
corruption, one session, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost`
environments `#10521`; neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]).

For every fixed `n ≥ 1` and every polynomial-time `F` with unary-computable input, tape, and output
widths there is a uniform circuit family `C` computing the padded bits of `F` such that
`randSFEProtocolOfBitOT n wIn wRand wOut C`, whose only ideal subroutine is local `fot Bool`,

1. is uniform strict PPT;
2. has negligible error `randSFEOfBitOTErr` at every polynomially bounded call schedule;
3. is simulated against `dummyAdversary` directly by `randSFESimOfBitOT n wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime n wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime n wIn wRand wOut F` over every control port and every static
   corruption set, both in the uncapped profile and into `Computational.Profile.execCut`;
5. pairs every eligible adversary `A` with the designated simulator
   `compSim (randSFESimOfBitOT n wIn wRand wOut C) A` as both an execution-cut
   `Computational.Witness` and a call-indexed `Computational.ConcreteWitness` with error
   `randSFEOfBitOTErr` (this concrete bound uses the uncapped target
   `maliciousGMWCircuitFamilyCallTarget`); and
6. has uniform strict-PPT output laws for both untruncated real and simulated executions for every
   strict-PPT `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFEOfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfBitOT n wIn wRand wOut C
      let D := randSFESimOfBitOT n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfBitOTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfBitOTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFEOfBitOTErr n wIn wRand wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfBitOTExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfBitOTExecCutSource n ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfBitOTSource n ctl) (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (randSFEOfBitOTCallSource n ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl)
            π ideal A (compSim D A) (fun _ q => q) (randSFEOfBitOTErr n wIn wRand wOut C)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap n
    (by realize_ppt : ComputableInPolyTime (fun κ => wIn κ + wRand κ) encUnary encUnary)
    (computableInPolyTime_xorRandCircuit n hwIn hwRand hcode)
  have hD := randSFESimOfBitOT_isPPT C hwIn hwRand hcode
  have hdComp := randSFEOfBitOT_execCut_witness_of_syncBarrier C hwIn hwRand hcode
    (ctl := randSFEOfBitOTRealNetPort n)
    ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩
  refine ⟨C, hcode, hC, randSFEProtocolOfBitOT_isPPT C hwIn hwRand hcode,
    fun _ hq => negligible_randSFEOfBitOTErr C hcap hq,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      hdComp.close, fun ctl => ?_⟩
  have hwit (A) (hA : (randSFEOfBitOTExecCutSource n ctl).Eligible ctl A) :=
    let w := randSFEOfBitOT_execCut_witness_of_syncBarrier C hwIn hwRand hcode hA
    w.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w.eligible)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFEOfBitOT_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    fun A hA => ⟨_, hwit A hA⟩,
    fun A hA => ⟨hwit A hA, ?_⟩,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFEOfBitOT_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFEOfBitOT_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr
          (hexec _ Cset Z)⟩⟩
  have cw := randSFEOfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
  exact ⟨cw.eligible, cw.carry, fun κ q Cset Z draw h => by
    simpa only [Computational.sampled, hexec] using cw.bound κ q Cset Z draw h⟩

end Protocols

end Cslib.Crypto.Protocols.UC
