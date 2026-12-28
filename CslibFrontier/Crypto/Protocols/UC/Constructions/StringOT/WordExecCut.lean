/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
-- upstream: candidate
module

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

import CslibFrontier.Tactic.Negligible

/-!
# `Profile.execCut` target hardening for fixed-length string OT

Intermediate `#1212` step module (falls short of unrestricted `Computational.Realizes`, of
`Computational.BoundedEmulation`, and of an explicit-`fauth` realization: `stringOTHybrid` models
sender `0`'s authenticated `0 → 1` ciphertext channel inline on `StringOTNetQ` via `readCipher` /
`deliverCipher` rather than factoring over `fauth`, and `stringOTWordExecCutSource` restricts
general adversaries to `AdversaryRequestCostBounded` and environments to `HasPolyRequestCost`;
unresolved scope is tracked under `#1212`, `#5293`, and `#10521`).

This module lifts the fixed-length word-state realization of 1-out-of-2 string oblivious transfer
(`fotFixedLen`, [BrassardCrepeauRobert1987; Crepeau1988; Canetti2020]) from the uncapped ideal
target profile `stringOTTarget` (`Computational.Profile.all`) to the execution-capped profile
`Computational.Profile.execCut` (`stringOTWordExecCutTarget`), matching the dynamic multi-session
hardening in `CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/DynExecCut.lean`.

## Model boundary

Every result lives in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model over unary security
parameters `ℕ` and `List Bool` message encodings, with zero computational hardness assumptions.
No equivalence to interactive Turing machine UC [Canetti2020] is claimed:

* **Inline authenticated `0 → 1` channel (`#1212`):** inherited from `stringOTHybrid`; sender
  `0`'s wire ciphertext is modeled inline on `StringOTNetQ` with separated `readCipher` (leak) and
  `deliverCipher` (deliver) activations rather than factored over `fauth`, so `UC.compose` with an
  `fauth` realization does not apply directly.
* **Adversaries (`#5293`):** `stringOTWordExecCutSource` restricts general adversaries to
  `AdversaryRequestCostBounded` (strictly weaker than the `SteadyAdversaryAdmissible` premise of
  `stringOTSource` in `StringOT.WordRealize`), used only to certify
  `isPPT_compSim_stringOTSimWord_of_cost`. The dummy-adversary witnesses use
  `Computational.Profile.all stringOTRoutedNetPort` and cover every strict-PPT environment, and
  `isPPT_ideal_exec_stringOTWord_execCut`, `isPPT_real_exec_stringOTWordProtocol_execCut`, and
  `isPPT_real_exec_stringOTProtocol_execCut` require only `Adversary.IsPPT`.
* **Environments (`#10521`):** `stringOTWordExecCutSource` requires `HasPolyRequestCost` on the
  environment, which discharges `Computational.AdversaryCap` for arbitrary strict-PPT adversaries;
  `stringOTSimWord` is globally reply-bounded (`stringOTSimWord_isReplyBounded`), so its own
  `Computational.ExecCap` (`execCap_fotFixedLen_stringOTSimWord`) holds for every environment.
* **Ideal `ProtocolCap`:** `protocolCap_fotFixedLen` (`StringOT.DynWordRealize`) requires only
  `Cslib.PolynomiallyBounded` on the message-length schedule, via a reachable-state length invariant
  on `FixedLenOTState`, since `(fotFixedLen len).toProtocol` is not globally reply-bounded on
  unreachable sender-message states.
* **Statistical error:** `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice; the concrete error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` from
  `advantage_stringOTSimWord_dummy_le` and `advantage_stringOTSimWord_compSim_le` is independent of
  the adversary, environment, and `len`.

## Main definitions

- `stringOTWordExecCutSource`: execution-capped admissible source profile requiring
  `AdversaryRequestCostBounded` on the adversary and `HasPolyRequestCost` on the environment.
- `stringOTWordExecCutTarget`: `Computational.Profile.execCut` target profile for `fotFixedLen`.

## Main results

- `tests_stringOTWordExecCutTarget_iff`: under `Cslib.PolynomiallyBounded len`, target admission
  reduces to strict PPT of the environment together with `Computational.AdversaryCap`.
- `stringOTWordExecCutSource_eligible_dummy`: eligibility of `dummyAdversary`.
- `isPPT_compSim_stringOTSimWord_of_cost`: `compSim (stringOTSimWord len) A` is PPT for every
  cost-bounded PPT adversary without `SteadyAdversaryAdmissible`.
- `execCap_fotFixedLen_of_cost`, `execCap_fotFixedLen_stringOTSimWord`,
  `execCap_fotFixedLen_compSim_of_cost`, `protocolCap_stringOTWordProtocol`,
  `execCap_stringOTWordProtocol_of_cost`: minimal-hypothesis `ProtocolCap` and `ExecCap` bounds
  under `Cslib.PolynomiallyBounded` message lengths.
- `stringOTWordProtocol_execCut_dummy_witness`, `stringOTProtocol_execCut_dummy_witness`,
  `stringOTWordProtocol_execCut_admissible_witness`, `stringOTProtocol_execCut_admissible_witness`,
  `stringOTWordProtocol_emulatesOn_execCut_admissible`,
  `stringOTProtocol_emulatesOn_execCut_admissible`: intermediate-step UC witnesses and
  `EmulatesOn` into `Computational.Profile.execCut`.
- `isPPT_ideal_exec_fotFixedLen_of_cost`, `isPPT_ideal_exec_stringOTWord_dummy_execCut`,
  `isPPT_ideal_exec_stringOTWord_execCut`, `isPPT_real_exec_stringOTWordProtocol_execCut`,
  `isPPT_real_exec_stringOTProtocol_execCut`: closed ideal and real `Cslib.Probability.IsPPT`
  output laws without `SteadyAdversaryAdmissible`.

## References

- [BrassardCrepeauRobert1987] for all-or-nothing disclosure of secrets / string OT.
- [Crepeau1988] for reducing string OT to bit OT.
- [Canetti2020] for the UC security framework.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Encoding Turing.MultiTapeTM

section

private theorem close_of_advantage_inv_two_pow {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
    {π : Protocol n In Out NQ₁ NR₁} {φ : Protocol n In Out NQ₂ NR₂}
    {A : ExecAdversary n In Out NQ₁ NR₁ Q R} {S : ExecAdversary n In Out NQ₂ NR₂ Q R}
    {C : Finset (Fin n)} {Z : Environment n In Out Q R}
    (hle : ∀ κ z, advantage π φ A S C Z κ z ≤ (2 : NNReal)⁻¹ ^ (κ + 1)) :
    Computational.Close (exec π A C Z) (exec φ S C Z) := by
  intro draw _
  have hneg : Cslib.Crypto.Negligible fun κ => (2 : NNReal)⁻¹ ^ (κ + 1) := by
    negligible
  exact Cslib.Crypto.negligible_of_le hneg fun κ =>
    Cslib.Crypto.Game.advantage_bind_le_of_support (draw κ).eval
      (fun z => (exec π A C Z κ z).eval) (fun z => (exec φ S C Z κ z).eval)
      fun z _ => hle κ z

end

public section

/-- Execution-capped admissible source profile for single-session fixed-length word-state string
OT, requiring `AdversaryRequestCostBounded` on adversaries and `HasPolyRequestCost` on
environments (with no `SteadyAdversaryAdmissible` restriction). -/
@[expose] noncomputable def stringOTWordExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R where
  network := stringOTRoutedNetPort
  adversary A := AdversaryRequestCostBounded stringOTRoutedNetPort control A
  tester _ _ Z := HasPolyRequestCost fotFixedLenPartyPort control Z

/-- Execution-capped `Computational.Profile.execCut` target profile for the fixed-length string OT
ideal functionality `fotFixedLen`. -/
@[expose] noncomputable def stringOTWordExecCutTarget (len : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R :=
  Computational.Profile.execCut fotFixedLenPartyPort fotBoolBackPort control
    (fotFixedLen len).toProtocol

/-- Under `Cslib.PolynomiallyBounded len`, test admission under `stringOTWordExecCutTarget` is
strict PPT of the environment together with `Computational.AdversaryCap`; the
`Computational.ProtocolCap` half of `Computational.ExecCap` is automatic by
`protocolCap_fotFixedLen`. -/
theorem tests_stringOTWordExecCutTarget_iff {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} (control : WordPort Q R)
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R) :
    (stringOTWordExecCutTarget len control).Tests fotFixedLenPartyPort control S C Z ↔
      Z.IsPPT fotFixedLenPartyPort control ∧
        Computational.AdversaryCap fotFixedLenPartyPort fotFixedLenIdealNetPort control S C Z :=
  (Computational.Profile.tests_execCut_iff _ _ _ _ S C Z).trans
    (and_congr_right fun _ => and_iff_left (protocolCap_fotFixedLen hlen S C Z))

/-- `dummyAdversary` is eligible for `stringOTWordExecCutSource` at `stringOTRoutedNetPort`. -/
theorem stringOTWordExecCutSource_eligible_dummy :
    (stringOTWordExecCutSource stringOTRoutedNetPort).Eligible stringOTRoutedNetPort
      (dummyAdversary 2
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 stringOTRoutedNetPort,
    adversaryRequestCostBounded_dummyAdversary 2 _⟩

/-- Composing `stringOTSimWord` with any cost-bounded PPT adversary preserves `Adversary.IsPPT`
without requiring `SteadyAdversaryAdmissible`. -/
theorem isPPT_compSim_stringOTSimWord_of_cost {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control)
    (hAcost : AdversaryRequestCostBounded stringOTRoutedNetPort control A) :
    (compSim (stringOTSimWord len) A).IsPPT fotFixedLenIdealNetPort control := by
  obtain ⟨budget, hbudget, hsends⟩ := hAcost
  exact hA.comp_of_replyBounded_cost (stringOTSimWord_isPPT hlen)
    (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded) budget hbudget
    fun p req s => hsends p req.2 s

/-- Ideal `ExecCap` for `fotFixedLen` under `Cslib.PolynomiallyBounded len`, arbitrary PPT ideal
adversary `S`, and `HasPolyRequestCost` on `Z`. -/
theorem execCap_fotFixedLen_of_cost {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT fotFixedLenIdealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort control
      (fotFixedLen len).toProtocol S C Z :=
  ⟨hS.liftAdversary.replyCapOn_of_cost C Z hZ, protocolCap_fotFixedLen hlen S C Z⟩

/-- Ideal `ExecCap` for `fotFixedLen` against `stringOTSimWord len` for every environment, under
`Cslib.PolynomiallyBounded len` alone (the simulator is globally reply-bounded). -/
theorem execCap_fotFixedLen_stringOTSimWord {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) :
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort stringOTRoutedNetPort
      (fotFixedLen len).toProtocol (stringOTSimWord len) C Z :=
  ⟨Computational.ReplyCap.of_global Z C (stringOTSimWord_isReplyBounded hlen).liftRight,
    protocolCap_fotFixedLen hlen _ C Z⟩

/-- Ideal `ExecCap` for `fotFixedLen` against `compSim (stringOTSimWord len) A`, requiring only
`Cslib.PolynomiallyBounded len`, `Adversary.IsPPT`, and `HasPolyRequestCost` on `Z` (with neither
`SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`). -/
theorem execCap_fotFixedLen_compSim_of_cost {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort control
      (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) A) C Z :=
  ⟨Computational.adversaryCap_compSim (stringOTSimWord_isReplyBounded hlen)
      (hA.liftAdversary.replyCapOn_of_cost C Z hZ),
    protocolCap_fotFixedLen hlen _ C Z⟩

/-- Unconditional real `ProtocolCap` for `stringOTWordProtocol` under `Cslib.PolynomiallyBounded`
message lengths alone. -/
theorem protocolCap_stringOTWordProtocol {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R) :
    Computational.ProtocolCap fotFixedLenPartyPort stringOTRealNetPort
      (stringOTWordProtocol len) A C Z :=
  Computational.ReplyCap.of_global _ C (stringOTWordProtocol_isReplyBounded hlen).routeCorrupt

/-- Real `ExecCap` for `stringOTWordProtocol` under `Cslib.PolynomiallyBounded len`,
`Adversary.IsPPT`, and `HasPolyRequestCost` on `Z` (without `AdversaryRequestCostBounded` or
`SteadyAdversaryAdmissible`). -/
theorem execCap_stringOTWordProtocol_of_cost {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Computational.ExecCap fotFixedLenPartyPort stringOTRealNetPort control
      (stringOTWordProtocol len) A C Z :=
  ⟨hA.liftAdversary.replyCapOn_of_cost C Z hZ, protocolCap_stringOTWordProtocol hlen A C Z⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`, of
`Computational.BoundedEmulation`, and of an explicit-`fauth` realization: `stringOTHybrid` models
sender `0`'s authenticated `0 → 1` ciphertext channel inline on `StringOTNetQ`; uniform strict-PPT
samplers, pull-based word-port model, not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212`, `#10521`): designated `dummyAdversary` witness realizing `fotFixedLen` in
`stringOTWordExecCutTarget` by `stringOTWordProtocol` via `stringOTSimWord`, for every strict-PPT
environment (`Computational.Profile.all`) and static corruption set. -/
theorem stringOTWordProtocol_execCut_dummy_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := stringOTRoutedNetPort
    Computational.Witness fotFixedLenPartyPort outer
      (Computational.Profile.all outer) (stringOTWordExecCutTarget len outer)
      (stringOTWordProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      (stringOTSimWord len) where
  eligible := ⟨stringOTSimWord_isPPT hlen, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fotFixedLen_stringOTSimWord hlen.polynomiallyBounded C Z⟩
  close C Z _ := close_of_advantage_inv_two_pow fun κ z => by
    dsimp only [advantage, stringOTWordProtocol]
    rw [exec_composeDynWord]
    exact advantage_stringOTSimWord_dummy_le len C Z κ z

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`, of
`Computational.BoundedEmulation`, and of an explicit-`fauth` realization: `stringOTHybrid` models
sender `0`'s authenticated `0 → 1` ciphertext channel inline on `StringOTNetQ`; uniform strict-PPT
samplers, pull-based word-port model, not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212`, `#10521`): designated `dummyAdversary` witness realizing `fotFixedLen` in
`stringOTWordExecCutTarget` by `stringOTProtocol` via `stringOTSimWord`, for every strict-PPT
environment (`Computational.Profile.all`) and static corruption set. -/
theorem stringOTProtocol_execCut_dummy_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := stringOTRoutedNetPort
    Computational.Witness fotFixedLenPartyPort outer
      (Computational.Profile.all outer) (stringOTWordExecCutTarget len outer)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      (stringOTSimWord len) where
  eligible := ⟨stringOTSimWord_isPPT hlen, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fotFixedLen_stringOTSimWord hlen.polynomiallyBounded C Z⟩
  close C Z _ := close_of_advantage_inv_two_pow (advantage_stringOTSimWord_dummy_le len C Z)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`, of
`Computational.BoundedEmulation`, and of an explicit-`fauth` realization: `stringOTHybrid` models
sender `0`'s authenticated `0 → 1` ciphertext channel inline on `StringOTNetQ`; restricts general
adversaries to `AdversaryRequestCostBounded`, `#5293`, and environments to `HasPolyRequestCost`,
`#10521`; uniform strict-PPT samplers, pull-based word-port model, not ITM UC [Canetti2020]):
general `Profile.execCut` UC witness for `stringOTWordProtocol` against any cost-bounded PPT
adversary, without requiring `SteadyAdversaryAdmissible`. -/
theorem stringOTWordProtocol_execCut_admissible_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTWordExecCutSource control).Eligible control A) :
    Computational.Witness fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTWordProtocol len) (fotFixedLen len).toProtocol A
      (compSim (stringOTSimWord len) A) where
  eligible := ⟨isPPT_compSim_stringOTSimWord_of_cost hlen hA.1 hA.2, trivial⟩
  carry C _ hZ := ⟨hZ.1, execCap_fotFixedLen_compSim_of_cost hlen.polynomiallyBounded hA.1 C hZ.2⟩
  close C Z _ := close_of_advantage_inv_two_pow fun κ z => by
    dsimp only [advantage, stringOTWordProtocol]
    rw [exec_composeDynWord]
    exact advantage_stringOTSimWord_compSim_le len A C Z κ z

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`, of
`Computational.BoundedEmulation`, and of an explicit-`fauth` realization: `stringOTHybrid` models
sender `0`'s authenticated `0 → 1` ciphertext channel inline on `StringOTNetQ`; restricts general
adversaries to `AdversaryRequestCostBounded`, `#5293`, and environments to `HasPolyRequestCost`,
`#10521`; uniform strict-PPT samplers, pull-based word-port model, not ITM UC [Canetti2020]):
general `Profile.execCut` UC witness for `stringOTProtocol` against any cost-bounded PPT
adversary, without requiring `SteadyAdversaryAdmissible`. -/
theorem stringOTProtocol_execCut_admissible_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTWordExecCutSource control).Eligible control A) :
    Computational.Witness fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTProtocol len) (fotFixedLen len).toProtocol A
      (compSim (stringOTSimWord len) A) where
  eligible := ⟨isPPT_compSim_stringOTSimWord_of_cost hlen hA.1 hA.2, trivial⟩
  carry C _ hZ := ⟨hZ.1, execCap_fotFixedLen_compSim_of_cost hlen.polynomiallyBounded hA.1 C hZ.2⟩
  close C Z _ := close_of_advantage_inv_two_pow (advantage_stringOTSimWord_compSim_le len A C Z)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`, of
`Computational.BoundedEmulation`, and of an explicit-`fauth` realization: inline authenticated
`0 → 1` channel on `StringOTNetQ`; `AdversaryRequestCostBounded` adversaries, `#5293`, and
`HasPolyRequestCost` environments, `#10521`; uniform strict-PPT samplers, not ITM UC
[Canetti2020]): execution-capped UC emulation of `fotFixedLen` by `stringOTWordProtocol` without
`SteadyAdversaryAdmissible`. -/
theorem stringOTWordProtocol_emulatesOn_execCut_admissible {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTWordProtocol len) (fotFixedLen len).toProtocol :=
  fun _ hA => ⟨_, stringOTWordProtocol_execCut_admissible_witness hlen control hA⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`, of
`Computational.BoundedEmulation`, and of an explicit-`fauth` realization: inline authenticated
`0 → 1` channel on `StringOTNetQ`; `AdversaryRequestCostBounded` adversaries, `#5293`, and
`HasPolyRequestCost` environments, `#10521`; uniform strict-PPT samplers, not ITM UC
[Canetti2020]): execution-capped UC emulation of `fotFixedLen` by `stringOTProtocol` without
`SteadyAdversaryAdmissible`. -/
theorem stringOTProtocol_emulatesOn_execCut_admissible {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTProtocol len) (fotFixedLen len).toProtocol :=
  fun _ hA => ⟨_, stringOTProtocol_execCut_admissible_witness hlen control hA⟩

/-- Closed ideal-world `Cslib.Probability.IsPPT` execution law for `fotFixedLen` with any PPT
simulator and cost-bounded PPT environment. -/
theorem isPPT_ideal_exec_fotFixedLen_of_cost {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT fotFixedLenIdealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : Z.IsPPT fotFixedLenPartyPort control)
    (hcost : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Cslib.Probability.IsPPT encBool fun κ z => exec (fotFixedLen len).toProtocol S C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex fotBitsIn)
    (fotFixedLen_isPPT hlen).toProtocol hS hZ C
    (hS.liftAdversary.replyCapOn_of_cost C Z hcost)
    (protocolCap_fotFixedLen hlen.polynomiallyBounded S C Z)

/-- Closed ideal-world `Cslib.Probability.IsPPT` execution law for `stringOTSimWord` against every
strict-PPT environment. -/
theorem isPPT_ideal_exec_stringOTWord_dummy_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)}
    (hZ : Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort) :
    Cslib.Probability.IsPPT encBool fun κ z =>
      exec (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z :=
  have hcap := execCap_fotFixedLen_stringOTSimWord hlen.polynomiallyBounded C Z
  isPPT_exec_of_reachable (WordPort.computable_partyIndex fotBitsIn)
    (fotFixedLen_isPPT hlen).toProtocol (stringOTSimWord_isPPT hlen) hZ C hcap.1 hcap.2

/-- Closed ideal-world `Cslib.Probability.IsPPT` execution law for `compSim (stringOTSimWord len)`
for every PPT adversary, without `SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded`,
proved via `exec_compSim`, `absorbAdversary_of_reachable`, and `isPPT_exec_of_reachable`. -/
theorem isPPT_ideal_exec_stringOTWord_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z =>
      exec (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) A) C Z κ z :=
  (isPPT_ideal_exec_stringOTWord_dummy_execCut hlen C
    (hZ.1.absorbAdversary_of_reachable hA C (hA.liftAdversary.replyCapOn_of_cost C Z hZ.2))).congr
    fun κ z => by rw [exec_compSim]

/-- Closed real-world `Cslib.Probability.IsPPT` execution law for `stringOTWordProtocol`,
requiring only `Adversary.IsPPT` and `Computational.Profile.Tests` (neither
`SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`). -/
theorem isPPT_real_exec_stringOTWordProtocol_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z => exec (stringOTWordProtocol len) A C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex fotBitsIn)
    (stringOTWordProtocol_isPPT hlen) hA hZ.1 C
    (hA.liftAdversary.replyCapOn_of_cost C Z hZ.2)
    (protocolCap_stringOTWordProtocol hlen.polynomiallyBounded A C Z)

/-- Closed real-world `Cslib.Probability.IsPPT` execution law for `stringOTProtocol`, requiring
only `Adversary.IsPPT` and `Computational.Profile.Tests` (neither `SteadyAdversaryAdmissible`
nor `AdversaryRequestCostBounded`). -/
theorem isPPT_real_exec_stringOTProtocol_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z => exec (stringOTProtocol len) A C Z κ z :=
  (isPPT_real_exec_stringOTWordProtocol_execCut hlen control hA C hZ).congr fun κ z => by
    dsimp only [stringOTWordProtocol, stringOTProtocol]
    rw [exec_composeDynWord]

end

end Cslib.Crypto.Protocols.UC
