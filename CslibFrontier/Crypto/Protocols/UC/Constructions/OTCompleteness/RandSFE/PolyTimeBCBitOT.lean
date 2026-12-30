/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Polynomial-Time SFE over Explicit Broadcast and Bit OT

Original library step toward `#1212` and `#5285` (supporting `#5293`, `#10521`, and `#11047`; not a
registered textbook endpoint). Lifts `randSFEProtocolOfBCBitOT` (`RandSFE.OfBCBitOT`) directly to
the circuit-free ideal functionality `fsfeRandPolyTime n wIn wRand wOut F` by compiling `F` once
with `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` (which wraps
`eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime`) and reusing
`execCap_fsfeRandPolyTime_of_eval`, `witness_fsfeRandCircuitFamily_fsfeRandPolyTime`, and
`witness_dummy_fsfeRandPolyTime` from `RandSFE.PolyTime`.

The resulting protocol uses only two separate local instances of explicit ideal broadcast
`fMultiBCWord` and local bidirectional 1-out-of-2 bit OT `fot Bool` as ideal subroutines: no ideal
signature, no ideal commitment, and no shared broadcast transcript remain. When `wRand κ = 0` for
every `κ`, callers compose directly with `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero`
from `RandSFE.PolyTime` to reach deterministic `fsfePolyTime n wIn wOut F` in
`Computational.Profile.execCut` (illustrated inline below).

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285`, `#5293`, `#10521`, and
`#11047`), with zero computational hardness assumptions; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor equivalence with interactive Turing machine UC [Canetti2020] is
claimed. The circuit family `C` is chosen from `F` and the widths alone, before the control port,
adversary, corruption set, environment, and auxiliary-input sampler.

* **Explicit broadcast, local bit OT, and synchronous barriers (`#1212`).** Inherited from
  `AuthGMWWordOfBCBitOT` (via `maliciousGMWCircuitFamilyProtocolOfBCBitOT` and
  `randSFEProtocolOfBCBitOT`), neither shared broadcast transcript remains, and the only ideal
  subroutines are two separate local (non-global, simulator-emulated, not joint-state-merged)
  instances of `fMultiBCWord` with 1-bit payload caps (`multiBCBitMsgCap` and `multiHComBCMsgCap`)
  and local `fot Bool` in nested dynamic-SID sessions beneath each unordered pair (both directions,
  no OT reversal). Authenticated point-to-point channels are modeled inline, and challenge
  deliveries accept adversary-supplied bit lists. The `_of_syncBarrier` suffix marks the retained
  synchronous barriers: `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching and implicit
  input-owner relay), `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, and slot-`1`
  `Finset.Nonempty`-gated `MultiHComNetQ.abort`.
* **Uniform-tape one-shot functions, constant party count (`#1212`, `#5285`).** `F` is a
  deterministic polynomial-time function of `(1^κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` for a single uniform tape `r`
  of polynomial length `wRand κ` (`BitString.uniformBits`); reactive multi-round functionalities and
  non-dyadic distributions are not treated. The widths `wIn`, `wRand`, and `wOut` are
  polynomial-time unary-computable (`ComputableInPolyTime _ encUnary encUnary`). The party count `n`
  is a fixed constant (not `n(κ)`), with one session, static corruption (no corruption threshold),
  and pull-based binary word ports.
  Ports, profiles, strict-PPT certificates, execution caps, output laws, and emulation require
  `n ≥ 1` (`NeZero n`); `n = 0` exactness holds via
  `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` and `eval_exec_randSFEOfBCBitOT_eq_of_le_one`
  (demonstrated inline).
* **Adversaries, environments, and targets (`#5293`, `#10521`).** Emulation and concrete witnesses
  require strict-PPT `SteadyAdversaryAdmissible` adversaries (at `Finset.univ`,
  `randSFESimOfBCBitOT` runs the real protocol locally). Pointwise advantage bounds and exactness at
  `n ≤ 1` hold for arbitrary (possibly unbounded) adversaries and environments; closed untruncated
  strict-PPT output laws drop steadiness and require only strict PPT and
  `AdversaryRequestCostBounded`. Source profile `randSFEOfBCBitOTExecCutSource` requires
  `HasPolyRequestCost` (bounding total request cost over all reply sequences, excluding
  reply-feedback environments whose worst-case request cost grows super-polynomially), while the
  target `Computational.Profile.execCut` gates on `Z.IsPPT` and `ExecCap`; source profile
  `randSFEOfBCBitOTSource` requires a polynomial external-call bound after absorbing the adversary
  unless `Cset` is downward closed, while `maliciousGMWCircuitFamilyTarget` requires only `Z.IsPPT`.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice.
* **Computability.** `fsfeRandPolyTime`, `randSFEProtocolOfBCBitOT`, `randSFESimOfBCBitOT`,
  `randSFEOfBCBitOTCallSource`, and `randSFEOfBCBitOTExecCutCallSource` are computable; network
  ports, `randSFEOfBCBitOTErr`, and asymptotic `Computational.Profile` definitions inherit
  `noncomputable` from `RandSFE.OfBCBitOT` and `ℝ≥0`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  `n`-party randomized polynomial-time SFE over local explicit broadcast `fMultiBCWord` and local
  bit OT `fot Bool` into both uncapped and `Computational.Profile.execCut` targets.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: context for the
  UC execution, composition, and emulation model.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfeRandPolyTime`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares reducing randomized to deterministic functionalities.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Multiparty randomized polynomial-time SFE over explicit broadcast and bit OT -/

private theorem close_randSFEOfBCBitOT_of_cost {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded (randSFEOfBCBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.Close (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z) := fun draw hdraw => by
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) (randSFEOfBCBitOTRealNetPort n)
      ctl hcostA Cset Z hZ) hdraw
  exact negligible_of_le (negligible_randSFEOfBCBitOTErr C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      advantage_randSFEOfBCBitOT_compSim_le n wIn wRand wOut C A Cset Z κ (q κ) z (hcalls κ z hz)

/-- **Intermediate `n`-party step toward `#1212` and `#5285` over explicit broadcast and bit OT**
under the module's model boundary (`_of_syncBarrier` stand-ins inherited from `AuthGMWWordOfBCBitOT`
and `RandSFE.OfBCBitOT`; two local `fMultiBCWord` instances and local bidirectional `fot Bool`;
constant `n ≥ 1`, single session, static corruption with no threshold, `SteadyAdversaryAdmissible`
adversaries `#5293`, `HasPolyRequestCost` environments `#10521`; neither `Computational.Realizes`
nor `Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every fixed `n ≥ 1` and every polynomial-time `F` with unary-computable input, tape, and output
widths there is a uniform De Morgan circuit family `C` computing the padded bits of `F` such that
`randSFEProtocolOfBCBitOT n wIn wRand wOut C`:

1. is uniform strict PPT with negligible error `randSFEOfBCBitOTErr` at every polynomially bounded
   external-call schedule;
2. satisfies the call-indexed, downward-closed call-independent, and empty-corruption-set pointwise
   advantage bounds plus exact execution equality at `Finset.univ` and `n = 1` against
   `fsfeRandPolyTime n wIn wRand wOut F` for arbitrary (possibly unbounded) adversaries and
   environments;
3. is simulated directly against `dummyAdversary` by `randSFESimOfBCBitOT n wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime n wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime n wIn wRand wOut F` over every control port and static corruption set
   in both the uncapped and `Computational.Profile.execCut` profiles, with call-indexed
   `Computational.ConcreteWitness` bounds into both `maliciousGMWCircuitFamilyCallTarget` and the
   execution-cut call target; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfBCBitOT n wIn wRand wOut C
      let D := randSFESimOfBCBitOT n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfBCBitOTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfBCBitOTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFEOfBCBitOTErr n wIn wRand wOut C κ (q κ)) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
        (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ q : ℕ) (z : List Bool),
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
        advantage π ideal A (compSim D A) Cset Z κ z ≤
          randSFEOfBCBitOTErr n wIn wRand wOut C κ q) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
        {Cset : Finset (Fin n)}, (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
        ∀ (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool),
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit n wIn wRand wOut C)) κ) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        advantage π ideal A (compSim D A) ∅ Z κ z ≤
          (pairCount n : ℝ≥0) *
            ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
                (xorRandCircuit n wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec π A Finset.univ Z κ z).eval = (exec ideal (compSim D A) Finset.univ Z κ z).eval) ∧
      (n = 1 → ∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
        (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec π A Cset Z κ z).eval = (exec ideal (compSim D A) Cset Z κ z).eval) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfBCBitOTExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfBCBitOTExecCutSource n ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        let tgtCall : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
            (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ :=
          { adversary := tgt.Eligible ctl
            tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort n) ctl S Cset Z }
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfBCBitOTSource n ctl) (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (randSFEOfBCBitOTCallSource n ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl)
            π ideal A (compSim D A) (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) ∧
          Computational.ConcreteWitness (randSFEOfBCBitOTExecCutCallSource n ctl) tgtCall
            π ideal A (compSim D A) (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFESimOfBCBitOT_isPPT C hwIn hwRand hcode
  have hdA := randSFEOfBCBitOTSource_eligible_dummy n
  refine ⟨C, hcode, hC, randSFEProtocolOfBCBitOT_isPPT C hwIn hwRand hcode,
    fun _ hq => negligible_randSFEOfBCBitOTErr C hcap hq,
    fun A Cset Z κ q z hq => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFEOfBCBitOT_compSim_le n wIn wRand wOut C A Cset Z κ q z hq,
    fun A _ hdown Z κ z => by
      rw [advantage, ← hexec _ _ Z κ z]
      exact advantage_randSFEOfBCBitOT_compSim_le_of_exact n wIn wRand wOut C A hdown Z κ z,
    fun A Z κ z => by
      rw [advantage, ← hexec _ ∅ Z κ z]
      exact advantage_randSFEOfBCBitOT_compSim_le_of_empty n wIn wRand wOut C A Z κ z,
    fun A Z κ z =>
      (eval_exec_randSFEOfBCBitOT_eq_of_univ n wIn wRand wOut C A Z κ z).trans
        (hexec _ Finset.univ Z κ z),
    fun hn {AdvQ AdvR} A Cset Z κ z =>
      (eval_exec_randSFEOfBCBitOT_eq_of_le_one wIn wRand wOut C A hn.le Cset Z κ z).trans
        (hexec _ Cset Z κ z),
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      fun Cset Z hZ => close_randSFEOfBCBitOT_of_cost C hcap hdA.2.requestCostBounded Cset Z hZ.2,
    fun ctl => ?_⟩
  let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
    (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
  let src := randSFEOfBCBitOTExecCutSource n ctl
  let hcwP {A} (hA : src.Eligible ctl A) :=
    let cw := randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
    ({ eligible := cw.eligible
       carry := fun κ q Cset Z draw h =>
         (cw.carry κ q Cset Z draw h).imp_right (execCap_fsfeRandPolyTime_of_eval hC)
       bound := fun κ q Cset Z draw h => by
         simpa only [Computational.sampled, hexec] using cw.bound κ q Cset Z draw h } :
      Computational.ConcreteWitness (randSFEOfBCBitOTExecCutCallSource n ctl)
        { adversary := tgt.Eligible ctl
          tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort n) ctl S Cset Z }
        _ _ A _ (fun _ q => q) _)
  let hwitP {A} (hA : src.Eligible ctl A) := Computational.Witness.trans
    (⟨(hcwP hA).eligible,
      fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C hwOut.polynomiallyBounded
        (hcwP hA).eligible.1 Cset hZ.2⟩,
      fun Cset Z hZ => close_randSFEOfBCBitOT_of_cost C hcap hA.2.requestCostBounded Cset Z hZ.2⟩ :
      Computational.Witness (sfeFamilyPartyPort n) ctl src
        (randSFEExecCutTarget n wIn wRand wOut C ctl) _ _ A _)
    (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC (hcwP hA).eligible)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFEOfBCBitOT_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    fun _ hA => ⟨_, hwitP hA⟩,
    fun _ hA =>
      let cw := randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
      ⟨hwitP hA, ⟨cw.eligible, cw.carry, fun κ q Cset Z draw h => by
          simpa only [Computational.sampled, hexec] using cw.bound κ q Cset Z draw h⟩, hcwP hA⟩,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFEOfBCBitOT_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFEOfBCBitOT_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩

/-! ### Inline boundary and echo-doubling witnesses -/

section Witnesses

/-- Three-party growing-width XOR masked by a `(κ + 1)`-bit uniform tape, delivered to all. -/
private def xorRand3 (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let s := List.zipWith Bool.xor (p.2.take w) ((p.2.drop w).take w)
  let t := List.zipWith Bool.xor s ((p.2.drop (2 * w)).take w)
  let out := List.zipWith Bool.xor t ((p.2.drop (3 * w)).take w)
  out ++ out ++ out

/-- Three-party deterministic growing-width XOR (`wRand = 0`), delivered to all parties. -/
private def detXor3 (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let s := List.zipWith Bool.xor (p.2.take w) ((p.2.drop w).take w)
  let out := List.zipWith Bool.xor s ((p.2.drop (2 * w)).take w)
  out ++ out ++ out

private theorem computable_xorRand3 :
    ComputableInPolyTime xorRand3 (encProd encUnary encBits) encBits := by
  unfold xorRand3
  realize_ppt

-- Positive witness: growing-width `xorRand3` (strict tape sensitivity) at `n = 3` into
-- `Computational.Profile.execCut`, with negligible error, `dummyAdversary` witness, and
-- call-indexed `tgtCall` concrete witness across all corruption sets (including `{1, 2}`).
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 3 w w w xorRand3).toProtocol
    let port := randSFEOfBCBitOTRealNetPort 3
    let src := randSFEOfBCBitOTExecCutSource 3 port
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) port ideal
    polyTimeSFEEval 3 1 (fun u => xorRand3 (0, u ++ [false])) ![[true], [false], [false]] ≠
      polyTimeSFEEval 3 1 (fun u => xorRand3 (0, u ++ [true])) ![[true], [false], [false]] ∧
    ∃ C, (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFEOfBCBitOTErr 3 w w w C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort 3) port src tgt
        (randSFEProtocolOfBCBitOT 3 w w w C) ideal
        (dummyAdversary 3 _ _) (randSFESimOfBCBitOT 3 w w w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) port src tgt
        (randSFEProtocolOfBCBitOT 3 w w w C) ideal ∧
      Computational.ConcreteWitness (randSFEOfBCBitOTExecCutCallSource 3 port)
        { adversary := tgt.Eligible port
          tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort 3) port S Cset Z }
        (randSFEProtocolOfBCBitOT 3 w w w C) ideal (dummyAdversary 3 _ _)
        (compSim (randSFESimOfBCBitOT 3 w w w C) (dummyAdversary 3 _ _))
        (fun _ q => q) (randSFEOfBCBitOTErr 3 w w w C) := by
  intro w ideal port src tgt
  obtain ⟨C, -, -, -, herr, -, -, -, -, -, hdw, hall⟩ :=
    exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3
      .unary_succ .unary_succ .unary_succ computable_xorRand3
  exact ⟨by decide, C, herr, hdw, (hall port).2.1,
    ((hall port).2.2.1 _ (randSFEOfBCBitOTSource_eligible_dummy 3)).2.2⟩

-- Boundary witness (`wRand = 0`): composing with
-- `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero` lifts `randSFEProtocolOfBCBitOT` at
-- `n = 3` directly to deterministic `fsfePolyTime 3 w w detXor3` in `Profile.execCut`.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let w0 : ℕ → ℕ := fun _ => 0
    let idealD := (fsfePolyTime 3 w w detXor3).toProtocol
    let port := randSFEOfBCBitOTRealNetPort 3
    let src := randSFEOfBCBitOTExecCutSource 3 port
    let tgtD := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) port idealD
    ∃ C, Computational.Witness (sfeFamilyPartyPort 3) port src tgtD
        (randSFEProtocolOfBCBitOT 3 w w0 w C) idealD
        (dummyAdversary 3 _ _) (randSFESimOfBCBitOT 3 w w0 w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) port src tgtD
        (randSFEProtocolOfBCBitOT 3 w w0 w C) idealD := by
  intro w w0 idealD port src tgtD
  have hw : ComputableInPolyTime w encUnary encUnary := .unary_succ
  have hF : ComputableInPolyTime detXor3 (encProd encUnary encBits) encBits := by
    unfold detXor3
    realize_ppt
  obtain ⟨C, hcode, -, -, -, -, -, -, -, -, hdw, hall⟩ :=
    exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3 hw (.const 0) hw hF
  have hdet {S : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 3) (SFEBackdoorReply 3) _ _}
      (hS : S.IsPPT (sfeFamilyIdealNetPort 3) port) :=
    witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero (wIn := w) (wRand := w0) (wOut := w)
      (F := detXor3) (fun _ => rfl) hS
  exact ⟨C, hdw.trans (hdet (randSFESimOfBCBitOT_isPPT C hw (.const 0) hcode)),
    (hall port).2.1.trans fun _ hS => ⟨_, hdet hS.1⟩⟩

-- Boundary witness: exact `exec.eval` equality at `n = 0` and `n = 1` (all `Cset`), plus at
-- `n = 3` for `Finset.univ` and call-free `∅` committed-AND bound (arbitrary `A`, `Z`).
private example {Q0 R0 Q1 R1 Q3 R3 : Type}
    (A0 : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ Q0 R0)
    (C0set : Finset (Fin 0))
    (Z0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q0 R0)
    (A1 : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ Q1 R1)
    (C1set : Finset (Fin 1))
    (Z1 : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q1 R1)
    (A3 : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ Q3 R3)
    (Z3 : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q3 R3)
    (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun k => k + 1
    let ideal n := (fsfeRandPolyTime n w w w xorRand3).toProtocol
    (∃ C, (exec (randSFEProtocolOfBCBitOT 0 w w w C) A0 C0set Z0 κ z).eval =
        (exec (ideal 0) (compSim (randSFESimOfBCBitOT 0 w w w C) A0) C0set Z0 κ z).eval) ∧
    (∃ C, (exec (randSFEProtocolOfBCBitOT 1 w w w C) A1 C1set Z1 κ z).eval =
        (exec (ideal 1) (compSim (randSFESimOfBCBitOT 1 w w w C) A1) C1set Z1 κ z).eval) ∧
    (∃ C, (exec (randSFEProtocolOfBCBitOT 3 w w w C) A3 Finset.univ Z3 κ z).eval =
        (exec (ideal 3) (compSim (randSFESimOfBCBitOT 3 w w w C) A3) Finset.univ Z3 κ z).eval ∧
      advantage (randSFEProtocolOfBCBitOT 3 w w w C) (ideal 3)
          A3 (compSim (randSFESimOfBCBitOT 3 w w w C) A3) ∅ Z3 κ z ≤
        (pairCount 3 : ℝ≥0) * ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap 3
          (fun k => w k + w k) w (xorRandCircuit 3 w w w C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)) := by
  intro w ideal
  obtain ⟨C0, -, -, hexec0⟩ := exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 0
    .unary_succ .unary_succ .unary_succ computable_xorRand3
  obtain ⟨C1, -, -, -, -, -, -, -, -, heq1, -, -⟩ :=
    exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 1
      .unary_succ .unary_succ .unary_succ computable_xorRand3
  obtain ⟨C3, -, -, -, -, -, -, hempty3, huniv3, -, -, -⟩ :=
    exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3
      .unary_succ .unary_succ .unary_succ computable_xorRand3
  exact ⟨⟨C0, (eval_exec_randSFEOfBCBitOT_eq_of_le_one w w w C0 A0 (by decide) C0set Z0 κ z).trans
      (hexec0 _ C0set Z0 κ z)⟩,
    ⟨C1, heq1 rfl A1 C1set Z1 κ z⟩, ⟨C3, huniv3 A3 Z3 κ z, hempty3 A3 Z3 κ z⟩⟩

-- Negative witness (`#10521` echo-doubling separation at `n = 3`): uncapped source and target
-- admit `(dynDoublingAdv, dynFeedbackEnv)`, while `ExecCut` source, real `ExecCap`,
-- `Profile.execCut` of `fsfeRandPolyTime`, and any `Witness` for `(A, S)` from
-- `randSFEOfBCBitOTSource` into `Profile.execCut` reject them.
private example (Cset : Finset (Fin 3)) :
    let w := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 3 w w w xorRand3).toProtocol
    let ep := dynEchoBitsPort
    let A := dynDoublingAdv 3 (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR 3))
    let Z := dynFeedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let p := sfeFamilyPartyPort 3
    let tgt := Computational.Profile.execCut p (sfeBackPort 3) ep ideal
    ∃ C, let π := randSFEProtocolOfBCBitOT 3 w w w C
      let S := compSim (randSFESimOfBCBitOT 3 w w w C) A
      (randSFEOfBCBitOTSource 3 ep).Tests p ep A Cset Z ∧
      (maliciousGMWCircuitFamilyTarget 3 (List Bool) (List Bool)).Tests p ep S Cset Z ∧
      ¬ (randSFEOfBCBitOTExecCutSource 3 ep).Tests p ep A Cset Z ∧
      ¬ Computational.ExecCap p (randSFEOfBCBitOTNetPort 3) ep π A Cset Z ∧
      ¬ tgt.Tests p ep S Cset Z ∧
      ¬ Computational.Witness p ep (randSFEOfBCBitOTSource 3 ep) tgt π ideal A S := by
  intro w ideal ep A Z p tgt
  have hw : ComputableInPolyTime w encUnary encUnary := .unary_succ
  obtain ⟨C, -, -, -, -, -, -, -, -, -, -, hall⟩ :=
    exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3
      hw hw hw computable_xorRand3
  have hA : (randSFEOfBCBitOTExecCutSource 3 ep).Eligible ep A :=
    ⟨dynDoublingAdv_isPPT 3 (randSFEOfBCBitOTRealNetPort 3),
     dynDoublingAdv_steady 3 (randSFEOfBCBitOTRealNetPort 3)⟩
  have hZ := dynFeedbackEnv_isPPT (n := 3) p
  let S := compSim (randSFESimOfBCBitOT 3 w w w C) A
  have hnoS : ¬ tgt.Tests p ep S Cset Z := fun h =>
    not_adversaryCap_dynFeedbackEnv p (sfeFamilyIdealNetPort 3) (T := S) Cset (fun _ _ ⟨⟨⟩, sD⟩ =>
      ⟨(PUnit.unit, sD), by
        simp only [S, compSim, Machine.comp, A, dynDoublingAdv, StateT.run, Machine.runFrom_pure,
          map_pure]
        rfl⟩) h.2.1
  have hqZ : (randSFEOfBCBitOTSource 3 ep).tester A Cset Z :=
    Or.inr ⟨Polynomial.X + 1, fun κ z => by
      have hiter := OracleComp.IsCostBounded.iterate
        (fun u => ProbOracleComp.IsQueryBounded.query
          (spec := execSpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
            (List Bool) (List Bool)) (.inr u)) (κ + 1) [true]
      rw [Nat.mul_one] at hiter
      have hlink := Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight
        (partySpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool)))
        (M := A κ Cset) (qM := 0) fun _ _ => .pure _ 0) (hiter.bind fun _ => .pure true 0)
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rwa [Nat.max_eq_right (Nat.zero_le 1), Nat.one_mul] at hlink⟩
  exact ⟨C, ⟨hZ, hqZ⟩, ⟨hZ, trivial⟩,
    fun h => hnoS (((hall ep).2.2.1 A hA).1.carry Cset Z h),
    fun h => not_adversaryCap_dynFeedbackEnv p (randSFEOfBCBitOTRealNetPort 3) Cset
      (fun _ _ s => ⟨s, rfl⟩) h.1,
    hnoS, fun h => hnoS (h.carry Cset Z ⟨hZ, hqZ⟩)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
