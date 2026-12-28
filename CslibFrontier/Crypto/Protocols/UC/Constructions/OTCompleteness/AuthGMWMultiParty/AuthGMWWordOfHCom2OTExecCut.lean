/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Machine.Truncate
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen

/-!
# Execution-Capped UC Emulation for `n`-Party Authenticated GMW over `(fHCom2Word, fot Bool)`

`AuthGMWMultiParty.AuthGMWWordOfHCom2OT` emulates `fAuthGMWWord n cap` by
`authGMWWordProtocolOfHCom2OT n cap` over local ideal pairwise `fHCom2Word` and `fot Bool` into the
uncapped target `authGMWWordTarget`, which imposes no `Computational.ExecCap` on the untruncated
ideal execution (`#10521`). This module restates the emulation into the existing
`Computational.Profile.execCut` target `authGMWExecCutTarget` (publicly re-exported from
`AuthGMWMultiParty.AuthGMWExecCut`) and certifies that both untruncated closed executions have
uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `ProtocolCap`.** Every routed reply of `fAuthGMWWord n cap` encodes in at most
  `authGMWDummyReplyBound n` bits, so `protocolCap_fAuthGMWWord` (re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`) holds for every simulator and every environment, and
  `tests_authGMWExecCutTarget_iff` reduces `authGMWExecCutTarget` admission to `Environment.IsPPT`
  together with `Computational.AdversaryCap`.
* **Ideal `AdversaryCap` and `ExecCap`.** A strict-PPT certificate bounds a reply only relative to
  the incoming request and stored state, so an environment feeding replies back as requests can
  double their length in each round. `authGMWWordOfHCom2OTExecCutSource` therefore requires a
  polynomial-time computable unary bound on the environment's total `WordInterface.requestCost`
  (definitionally equal to `HasPolyRequestCost`, written out directly so `UC.PPT.Concrete` stays a
  private import rather than a public one, matching the expanded signatures of `AuthGMWExecCut`,
  `MultiHComWordOfBitOTExecCut`, and `MaliciousGMWWordOfHCom2ExecCut`). Under it, the ideal-side
  caps are inherited directly from `AuthGMWMultiParty.AuthGMWExecCut`:
  `execCap_fAuthGMWWord_of_cost` applied to `authGMWWordSimOfHCom2OT_isPPT` covers
  `authGMWWordSimOfHCom2OT n cap`, and
  `execCap_fAuthGMWWord_compSim_of_cost` (via `Computational.adversaryCap_compSim_of_cost`) covers
  `compSim (authGMWWordSimOfHCom2OT n cap) A` for any strict-PPT `AdversaryRequestCostBounded`
  adversary `A`, without requiring `SteadyAdversaryAdmissible`.
* **Real `ExecCap`.** Because the underlying `fHCom2Word` subroutines echo queried slot indices and
  index lists, `authGMWWordProtocolOfHCom2OT n cap` is not globally reply-bounded.
  `execCap_authGMWWordProtocolOfHCom2OT_of_cost` transports the environment's request-cost bound
  through any strict-PPT `AdversaryRequestCostBounded` adversary `A` via
  `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `authGMWWordProtocolOfHCom2OT_isPPT`, requiring neither `SteadyAdversaryAdmissible`, nor
  `Environment.IsPPT`, nor a call bound.
* **Closed strict-PPT output laws.** `isPPT_real_exec_authGMWWordOfHCom2OT_execCut` invokes
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut` absorbs `A`
  into `Z` via `exec_compSim`, `Environment.IsPPT.absorbAdversary_of_reachable`, and
  `hasPolyRequestCost_absorbAdversary`, then applies `isPPT_exec_of_reachable` to
  `authGMWWordSimOfHCom2OT n cap`. Neither theorem requires `SteadyAdversaryAdmissible`, a call
  bound, or `PolynomiallyBounded cap`.

## Request cost versus call bound

`WordInterface.requestCost` charges `0` for private uniform samples and `(request q).length + 1` for
each external oracle query, and the bound `B (κ, z)` in `authGMWWordOfHCom2OTExecCutSource` may
depend on the auxiliary word `z`. By contrast, `OracleComp.IsQueryBounded` (used in
`Environment.PolyBounded` and `advantage_authGMWWordProtocolOfHCom2OT_compSim_le`) charges `1` for
every step including private samples, ignores request-word lengths, and `Environment.PolyBounded`
requires a single polynomial in `κ` independent of `z`. The two conditions are therefore
incomparable:

* For downward-closed `C` (`∀ i j : Fin n, i < j → j ∈ C → i ∈ C`),
  `authGMWWordOfHCom2OTExecCutSource` restricts `authGMWOfHCom2OTSource` by excluding
  reply-feedback environments whose request lengths grow with arbitrary replies.
* For non-downward-closed `C`, `authGMWWordOfHCom2OTExecCutSource` is incomparable with
  `authGMWOfHCom2OTSource`: it excludes reply-feedback environments that happen to have a
  polynomial call bound, yet drops `authGMWOfHCom2OTSource`'s
  `∃ pZ, (absorbAdversary C A Z).PolyBounded pZ` requirement, so its `tester` predicate depends only
  on `Z` (not on `A`, `C`, `cap`, the protocol, or the simulator).

Closeness still follows from `advantage_authGMWWordProtocolOfHCom2OT_compSim_le` and
`negligible_authGMWOfHCom2OTErr` without a call bound: `hasPolyRequestCost_absorbAdversary` bounds
the external-query count (`ProbOracleComp.IsQueryBounded`) of `absorbAdversary C A Z κ z` by a
polynomial-time unary `B (κ, z)`. `Machine.advantage_run_le_of_extQueryBounded` (from
`UC.Machine.Truncate`, avoiding `ProbOracleComp.coinLaw`'s finite-reply requirement since
`AuthGMWOfHCom2OTRealR n` is infinite) fixes private samples to reduce to
`OracleComp.IsQueryBounded` programs of the same budget `B (κ, z)`. Against any uniform strict-PPT
auxiliary-input sampler,
`IsPPTOn.length_le` bounds `z.length` polynomially in `κ`, turning `B (κ, z)` into a
`PolynomiallyBounded` schedule in `κ`. The protocol, simulators, and pointwise error bounds
`authGMWOfHCom2OTBaseErr` and `authGMWOfHCom2OTErr` are unchanged.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port UC model, with no
computational hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020]
is claimed. The `_of_syncBarrier` suffix marks the inherited synchronous-barrier and
implicit-broadcast stand-ins:

* **Synchronous barriers and implicit broadcast (`#1212`):** inherits `authGMWHybridWord`'s
  monolithic `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers,
  direct corruption-set branching, implicit relay of the input owner's `mpGMWPairLinIn` check, and
  shared write-once public transcript (`AuthGMWHybridState.pub`), together with
  `multiHComHybridWord`'s implicit non-equivocating authenticated broadcast
  (`MultiHComHybridWordState.pub`, not an explicit broadcast subroutine) and `C.Nonempty`-gated
  synchronous abort (`MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`, no-op when
  `C = ∅`).
* **Local hybrid functionalities and inline channels (`#1212`):** `pairCount n` local ideal
  pairwise `fHCom2Word` sessions (inside `multiHComWordProtocol` on session `0`) and, on each of the
  `pairCount n` tail sessions, one local ideal `fHCom2Word` session (inside `comAndWordProtocol`)
  plus nested dynamic-SID local ideal `fot Bool` sessions (inside `dynStringOTWordProtocol`,
  oriented `pair0 e → pair1 e`). The authenticated ciphertext channel of `stringOTHybrid` and the
  authenticated proof announcement of `comAndHybridWord` are modeled inline, and challenge
  deliveries accept adversary-supplied bit lists.
* **Adversaries (`#5293`):** `authGMWWordOfHCom2OTExecCutSource` inherits
  `SteadyAdversaryAdmissible` from `authGMWOfHCom2OTSource` (so
  `authGMWOfHCom2OTSource_eligible_dummy` applies definitionally) in order to certify
  `isPPT_compSim_authGMWWordSimOfHCom2OT` for target eligibility in the witness and emulation
  theorems. The execution-cap and closed-execution `IsPPT` theorems require only `Adversary.IsPPT`
  and `AdversaryRequestCostBounded` (implied by `SteadyAdversaryAdmissible.requestCostBounded`,
  dropping `steady` and relaxing the budget in `sends` to `PolyBounded`).
* **Environments (`#10521`):** the uniform polynomial-time computable unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding some strict-PPT environments admitted by `authGMWOfHCom2OTSource`.
* **Ideal endpoint:** only the word-state `fAuthGMWWord n cap` endpoint is targeted here, matching
  `authGMWExecCutTarget`; abstract `fAuthGMW n cap` stores total functions on `ℕ` and carries no
  `WordCodec` or `IdealFunctionality.IsPPT` certificate.
* **Party count and capacity schedule:** `n ≥ 1` (`[NeZero n]`) is a fixed constant, not a function
  of `κ` (at `n = 0`, no total party `WordPort` exists; at `n = 1`, `pairCount 1 = 0`). The
  execution-cap and closed-execution `IsPPT` theorems assume
  `ComputableInPolyTime cap encUnary encNat` (inherited from `authGMWWordProtocolOfHCom2OT_isPPT`,
  `authGMWWordSimOfHCom2OT_isPPT`, and `fAuthGMWWord_isPPT`, admitting e.g. `cap κ = 2 ^ κ` without
  `PolynomiallyBounded cap`). The witness and emulation theorems additionally assume
  `PolynomiallyBounded cap`.
* **Auxiliary input and computability:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers (`IsPPTOn encUnary encBits`) rather than non-uniform advice.
  `authGMWWordOfHCom2OTExecCutSource` is `noncomputable` (inheriting from
  `authGMWOfHCom2OTSource` and `authGMWOfHCom2OTRealNetPort`), and `authGMWWordProtocolOfHCom2OT`
  and `authGMWWordSimOfHCom2OT` are declared inside a `noncomputable section` in
  `AuthGMWMultiParty.AuthGMWWordOfHCom2OT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OTExecCutSource`: `authGMWOfHCom2OTSource` with its
  `tester` replaced by a simulator-, adversary-, protocol-, and corruption-set-independent
  polynomial-time computable unary `WordInterface.requestCost` bound on the environment (paired with
  `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget`, re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`).

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_authGMWWordProtocolOfHCom2OT_of_cost`: real-side
  `Computational.ExecCap` under `Adversary.IsPPT` and `AdversaryRequestCostBounded` alone (reusing
  `Cslib.Crypto.Protocols.UC.execCap_fAuthGMWWord_of_cost` and
  `Cslib.Crypto.Protocols.UC.execCap_fAuthGMWWord_compSim_of_cost` from
  `AuthGMWMultiParty.AuthGMWExecCut` on the ideal side).
* `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier`, and
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into `authGMWExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut` and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_authGMWWordOfHCom2OT_execCut`: uniform closed
  strict-PPT output laws of the untruncated ideal and real executions under `Adversary.IsPPT`,
  `AdversaryRequestCostBounded`, `Environment.IsPPT`, and the request-cost bound.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and composition in the hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): execution-capped source profile for
`authGMWWordProtocolOfHCom2OT` over control port `control` (`#1212`, `#5293`, `#10521`). It keeps
the network port `authGMWOfHCom2OTRealNetPort n` and `SteadyAdversaryAdmissible` adversary condition
of `authGMWOfHCom2OTSource n control`, and replaces its `tester` by a polynomial-time computable
unary-encoded bound on the environment's total `WordInterface.requestCost` over all reply sequences
(definitionally `HasPolyRequestCost`, with no `Environment.PolyBounded` call bound). The `tester`
condition mentions neither the adversary, simulator, protocol, capacity schedule, nor corruption
set. -/
@[expose] noncomputable def authGMWWordOfHCom2OTExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R :=
  { authGMWOfHCom2OTSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (requiring neither `Environment.IsPPT` nor a call
bound), the untruncated real execution of `authGMWWordProtocolOfHCom2OT n cap` (with the
synchronous-barrier, implicit-broadcast, and `(fHCom2Word, fot Bool)` model boundary of `#1212`)
carries full `Computational.ExecCap` (`#10521`). `PolynomiallyBounded cap` is not required; `hcap`
feeds `authGMWWordProtocolOfHCom2OT_isPPT`. -/
theorem execCap_authGMWWordProtocolOfHCom2OT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2OTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2OTCompNetPort n) control
      (authGMWWordProtocolOfHCom2OT n cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((authGMWWordProtocolOfHCom2OT_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
        (authGMWOfHCom2OTRealNetPort n) control hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

private theorem close_authGMWWordOfHCom2OT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.Close (exec (authGMWWordProtocolOfHCom2OT n cap) A C Z)
      (exec (fAuthGMWWord n cap).toProtocol (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z) := by
  obtain ⟨B, hB, hZA⟩ := hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
    (authGMWOfHCom2OTRealNetPort n) control hcostA C Z hcost
  obtain ⟨cB, dB, hBle⟩ := hB.polyBounded_length.exists_le
  intro draw hdraw
  obtain ⟨cD, dD, hDle⟩ := hdraw.length_le
  let q (κ : ℕ) : ℕ := cB * (2 * κ + cD * (κ + 1) ^ dD + 3) ^ dB
  have hqPoly : PolynomiallyBounded q := by
    dsimp only [q]
    fun_prop
  refine negligible_of_le (negligible_authGMWOfHCom2OTErr n hcapPoly hqPoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hzLen : z.length ≤ cD * (κ + 1) ^ dD := by
    simpa only [encBits_apply, encUnary_apply, List.length_replicate] using hDle κ z hz
  have hBq : B (κ, z) ≤ q κ := by
    have h1 : B (κ, z) ≤ cB * ((encProd encUnary encBits (κ, z)).length + 1) ^ dB := by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hBle (κ, z)
    exact h1.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by enc_len) dB))
  have hext : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) (q κ) :=
    ((hZA κ z).mono hBq).of_le fun
      | .inl _ => le_rfl
      | .inr _ => Nat.le_add_left 1 _
  change advantage (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol A
    (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z κ z ≤ _
  rw [advantage_compSim]
  refine Machine.advantage_run_le_of_extQueryBounded
    (execMachine (authGMWWordProtocolOfHCom2OT n cap) (dummyAdversary n _ _) κ C)
    (execMachine (fAuthGMWWord n cap).toProtocol (authGMWWordSimOfHCom2OT n cap) κ C)
    hext fun p' hp' => ?_
  have h := advantage_authGMWWordProtocolOfHCom2OT_compSim_le n cap
    (dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n)) C
    (fun _ _ => p') κ (q κ) z (by rwa [absorbAdversary_dummy])
  rw [advantage, exec_compSim, absorbAdversary_dummy] at h
  exact h

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring, including inline authenticated
channels and the polynomial-time unary environment `WordInterface.requestCost` bound `#10521`;
neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`authGMWWordSimOfHCom2OT n cap` simulates `dummyAdversary` for every static corruption set `C` (with
no `Environment.PolyBounded` call bound even when `C` is not downward closed) and carries full
`Computational.ExecCap` into `authGMWExecCutTarget`. -/
theorem authGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfHCom2OTRealNetPort n)
      (authGMWWordOfHCom2OTExecCutSource n (authGMWOfHCom2OTRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWOfHCom2OTRealNetPort n))
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
      (authGMWWordSimOfHCom2OT n cap) where
  eligible := ⟨authGMWWordSimOfHCom2OT_isPPT n hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap (authGMWWordSimOfHCom2OT_isPPT n hcap) C Z hZ.2⟩
  close C Z hZ :=
    (close_authGMWWordOfHCom2OT_of_cost n hcapPoly
      (authGMWOfHCom2OTSource_eligible_dummy n).2.requestCostBounded C Z hZ.2).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring, including inline authenticated
channels, `SteadyAdversaryAdmissible` `#5293`, and the polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`compSim (authGMWWordSimOfHCom2OT n cap) A` simulates every
`authGMWWordOfHCom2OTExecCutSource`-eligible adversary `A` for every static corruption set `C` (with
no `Environment.PolyBounded` call bound even when `C` is not downward closed) and carries full
`Computational.ExecCap` into `authGMWExecCutTarget`. -/
theorem authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : (authGMWWordOfHCom2OTExecCutSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWWordOfHCom2OTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfHCom2OT n cap) A) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfHCom2OT n hcap hA.2, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_compSim_of_cost n cap (authGMWWordSimOfHCom2OT_isPPT n hcap) hA.1
      hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ := close_authGMWWordOfHCom2OT_of_cost n hcapPoly hA.2.requestCostBounded C Z hZ.2

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring, including inline authenticated
channels, `SteadyAdversaryAdmissible` `#5293`, and the polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fAuthGMWWord n cap).toProtocol` by `authGMWWordProtocolOfHCom2OT n cap` into the execution-capped
target `authGMWExecCutTarget`, for every fixed `n ≥ 1`, every static corruption set (including
non-downward-closed sets without an `Environment.PolyBounded` call bound), every control port, and
every polynomially bounded, polynomial-time computable `cap`. Unlike
`authGMWWordOfHCom2OT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`, the simulator must keep
the untruncated ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem authGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWWordOfHCom2OTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier n hcap hcapPoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible` or a call bound) and every strict-PPT environment `Z` of polynomially
bounded unary-computable `WordInterface.requestCost` (without requiring a call bound), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution
of `(fAuthGMWWord n cap).toProtocol` with `compSim (authGMWWordSimOfHCom2OT n cap) A` (`#1212`,
`#5293`, `#10521`). Proved by absorbing `A` into `Z` along `exec_compSim` and applying
`isPPT_exec_of_reachable` to `authGMWWordSimOfHCom2OT n cap`. `PolynomiallyBounded cap` is not
required. -/
theorem isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2OTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord n cap).toProtocol
        (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost
  have hZA := hZ.absorbAdversary_of_reachable hA C hcapA
  have hcostZA := hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
    (authGMWOfHCom2OTRealNetPort n) control hcostA C Z hcost
  have hcaps :=
    execCap_fAuthGMWWord_of_cost n cap (authGMWWordSimOfHCom2OT_isPPT n hcap) C _ hcostZA
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (fAuthGMWWord_isPPT n hcap).toProtocol (authGMWWordSimOfHCom2OT_isPPT n hcap) hZA C
    hcaps.1 hcaps.2).congr fun κ z => by rw [exec_compSim]

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible` or a call bound) and every strict-PPT environment `Z` of polynomially
bounded unary-computable `WordInterface.requestCost` (without requiring a call bound), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`authGMWWordProtocolOfHCom2OT n cap` with `A` (synchronous-barrier, implicit-broadcast,
`(fHCom2Word, fot Bool)` model boundary of `#1212`, `#5293`, `#10521`). `PolynomiallyBounded cap`
is not required. -/
theorem isPPT_real_exec_authGMWWordOfHCom2OT_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2OTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2OT n cap) A C Z κ z) :=
  have hcaps := execCap_authGMWWordProtocolOfHCom2OT_of_cost n hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfHCom2OT_isPPT n hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
