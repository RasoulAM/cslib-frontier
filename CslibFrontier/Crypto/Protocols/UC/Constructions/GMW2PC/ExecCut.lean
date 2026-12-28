/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Certificates
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# `Profile.execCut` Target Hardening for Passive-OT Two-Party GMW

Intermediate fixed-circuit, semi-honest / passive-OT step toward `#1212` and `#10521` (both issues
remain open, together with growing-circuit-family uniformity `#5285`). All declarations here are
original library results (no cited theorem endpoint is claimed).

`CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/Concrete.lean` proves exact zero-error
statistical UC realization (`exec_gmwPassiveProtocol_eq`) of
`fsfe (MPC.circuitFunctionality 2 n k C_circ)` by `gmwPassiveProtocol C_circ` with simulator
`gmwPassiveSim C_circ` across all four static corruption sets `C : Finset (Fin 2)`. Combining the
total computable binary ports of `GMW2PC.Ports`, the fixed-circuit strict-PPT certificates and
reply bounds of `GMW2PC.Certificates`, and the reused ideal SFE certificates
`fsfe_circuitFunctionality_isPPT_of_fixedFinite` and `fsfe_circuitFunctionality_isReplyBounded`
from `MaliciousGMW.Certificates`, this module establishes:

* **Unconditional `ProtocolCap` and steadiness-free `ExecCap`:** constant reply bounds on both
  sides give unconditional `Computational.ProtocolCap`. Over finite-reply control ports
  `[Finite R]`, `Computational.ExecCap` is unconditional; over arbitrary control ports `ctl`,
  `Computational.ExecCap` follows from `Adversary.IsPPT` and any `PolyBounded`
  `WordInterface.requestCost` bound on `Z` (requiring neither `ComputableInPolyTime` on the bound,
  nor `SteadyAdversaryAdmissible`, nor `AdversaryRequestCostBounded`, nor `Environment.IsPPT`).
* **Zero-error concrete and asymptotic emulation and closed PPT laws:**
  `Computational.adversaryCap_compSim` transports `Computational.AdversaryCap` across
  `compSim (gmwPassiveSim C_circ) A`, yielding zero-error `Computational.RuntimeBudget`
  `ConcreteWitness` / `ConcreteEmulates`, `Profile.execCut` dummy and general `Witness` /
  `EmulatesOn`, full `Computational.BoundedEmulation`, and both ideal and real untruncated closed
  strict-PPT output laws (`IsPPT encBool`) under either `gmwPassiveExecCutSource` or a
  `PolyBounded` `WordInterface.requestCost` bound.

## Model boundary

* **Semi-honest / passive-OT protocol (not active `fot`):** `gmwPassiveProtocol C_circ` composes
  `gmwHybrid C_circ` (whose input sharing, local gates, and output reconstruction remain honest for
  corrupted parties while `GMWNetQ.readView` exposes corrupted-party views) with `2 * C_circ.size`
  honest `fot Bool` sessions via hardcoded `sessionRouter ∅` and `(fot Bool).toProtocol κ ∅`,
  rather than `UC.composeMulti` (`gmwFotProtocol C_circ`). Thus it models semi-honest / passive
  corruption with adversary-scheduled delivery and explicit abort, and cannot plug into
  `UC.Realizes.composeMulti` to instantiate `fot Bool` for `C ≠ ∅`. Under active `fot` routing
  (`gmwFotProtocol`), `CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/ActiveSeparation.lean`
  proves distinguishing advantage `1` at `C = {0}` on `andCircuit`
  (`advantage_gmwFot_andCircuit_eq_one`, `not_realizes_gmwFot_andCircuit`).
* **Fixed circuit (`#5285`, `#1212`):** `(n, k, C_circ)` is fixed outside every `.IsPPT` and
  emulation statement; uniformity is in `(κ, replyBound, C, req, state)` (and `(1^κ, z)` for closed
  executions), not `poly(n, k, C_circ.size)` across growing circuit families.
* **Pull-based word-port UC (`#10521`, `#1212`):** fixed two-party (`Fin 2`), single-session,
  static-corruption (`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC with local
  ideal `fot Bool` and zero computational hardness assumptions. `Computational.Close` quantifies
  over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice. No equivalence
  with interactive Turing machine UC [Canetti2020] is claimed. Both `#1212` and `#10521` remain
  open.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveExecCutSource`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveExecCutRuntimeTarget`: `Profile.execCut` ideal target,
  `AdversaryCap`-gated source profile, and `RuntimeBudget` concrete profile wrappers.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.protocolCap_gmwPassiveProtocol`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.protocolCap_fsfe`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.execCap_gmwPassiveProtocol_of_finiteControl`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.execCap_fsfe_of_finiteControl`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.execCap_gmwPassiveProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.execCap_fsfe_of_cost`: unconditional `ProtocolCap` and
  steadiness-free `ExecCap` theorems.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveExecCutSource_tests_dummy`: dummy-adversary admission
  under `gmwPassiveExecCutSource`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_execCut_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_boundedEmulation_of_fixedFinite`: zero-error concrete
  and asymptotic `Profile.execCut` emulation and `Computational.BoundedEmulation`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_ideal_exec_gmwPassive_execCut`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_real_exec_gmwPassive_execCut`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_ideal_exec_gmwPassive_of_cost`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_real_exec_gmwPassive_of_cost`: closed uniform strict-PPT
  output laws for untruncated ideal and real executions.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6,
  Sections 23.5.3 (pp. 1043–1044) and 23.5.7 (p. 1056), Exercises 23.4–23.5 (pp. 1093–1094):
  ideal SFE, ideal OT, and two-OT multiplication context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.4 (pp. 645–649; locator not verified): semi-honest GMW background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-! ### 1. Unconditional `ProtocolCap` and steadiness-free `ExecCap` -/

/-- `gmwPassiveProtocol C_circ` satisfies `Computational.ProtocolCap` unconditionally across all
control ports, adversaries, static corruption sets `C : Finset (Fin 2)`, and environments `Z`. -/
theorem protocolCap_gmwPassiveProtocol {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R) :
    Computational.ProtocolCap (sfePartyPort 2 n k) (gmwPassiveCompNetPort n k C_circ.size)
      (gmwPassiveProtocol C_circ) A C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C A Z) C
    (gmwPassiveProtocol_isReplyBounded C_circ).routeCorrupt

/-- `(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` satisfies `Computational.ProtocolCap`
unconditionally across all control ports, simulators, static corruption sets `C : Finset (Fin 2)`,
and environments `Z` (reusing `fsfe_circuitFunctionality_isReplyBounded`). -/
theorem protocolCap_fsfe {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type}
    (S : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R) :
    Computational.ProtocolCap (sfePartyPort 2 n k) (sfeBackPort 2)
      (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (fsfe_circuitFunctionality_isReplyBounded 2 n k C_circ).routeCorrupt

private theorem adversaryCap_of_finiteControl {n k : ℕ} {NQ NR Q R : Type} [Finite R]
    (net : WordPort NQ NR) (ctl : WordPort Q R)
    (A : Adversary 2 Q R NQ NR) (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R) :
    Computational.AdversaryCap (sfePartyPort 2 n k) net ctl A C Z := by
  let _ := Fintype.ofFinite R
  let bR : ℕ := Finset.univ.sup fun r : R => (ctl.reply r).length
  refine Computational.ReplyCap.of_global Z C
    ⟨fun _ => max (k + 2) bR, PolyBounded.const _, fun _ q _ x _ => ?_⟩
  rcases q with _ | _
  · exact (length_sfePartyPort_reply_le 2 n k x.1).trans (le_max_left _ _)
  · exact (Finset.le_sup (f := fun r : R => (ctl.reply r).length)
      (Finset.mem_univ x.1)).trans (le_max_right _ _)

/-- Over any finite-reply control port (`[Finite R]`, including `gmwPassiveRealNetPort`),
`gmwPassiveProtocol C_circ` satisfies `Computational.ExecCap` unconditionally across all `A`, `C`,
and `Z`. -/
theorem execCap_gmwPassiveProtocol_of_finiteControl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} [Finite R]
    (ctl : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R) :
    Computational.ExecCap (sfePartyPort 2 n k) (gmwPassiveCompNetPort n k C_circ.size) ctl
      (gmwPassiveProtocol C_circ) A C Z :=
  ⟨adversaryCap_of_finiteControl _ ctl A C Z, protocolCap_gmwPassiveProtocol C_circ A C Z⟩

/-- Over any finite-reply control port (`[Finite R]`),
`(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` satisfies `Computational.ExecCap`
unconditionally across all `S`, `C`, and `Z`. -/
theorem execCap_fsfe_of_finiteControl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} [Finite R]
    (ctl : WordPort Q R)
    (S : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R) :
    Computational.ExecCap (sfePartyPort 2 n k) (sfeBackPort 2) ctl
      (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol S C Z :=
  ⟨adversaryCap_of_finiteControl _ ctl S C Z, protocolCap_fsfe C_circ S C Z⟩

private theorem hasPolyRequestCost_of_polyBounded {n k : ℕ} {Q R : Type}
    (ctl : WordPort Q R)
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    {B : ℕ × List Bool → ℕ} (hB : PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) B)
    (hcost : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 n k) ctl).requestCost (Z κ z) (B (κ, z))) :
    HasPolyRequestCost (sfePartyPort 2 n k) ctl Z := by
  obtain ⟨c, d, hle⟩ := hB.exists_le
  exact ⟨fun p => c * (p.1 + p.2.length + 1) ^ d, by realize_ppt,
    fun κ z => (hcost κ z).mono (hle (κ, z))⟩

/-- Steadiness-free real-side `Computational.ExecCap` for `gmwPassiveProtocol C_circ` over an
arbitrary control port `ctl`: any strict-PPT adversary `A` and any environment `Z` with a
`PolyBounded` `WordInterface.requestCost` bound `B` (no `ComputableInPolyTime` on `B`, no
`SteadyAdversaryAdmissible`, no `AdversaryRequestCostBounded`, and no `Environment.IsPPT`) satisfy
`Computational.ExecCap` for every `C : Finset (Fin 2)` (`#10521`). -/
theorem execCap_gmwPassiveProtocol_of_cost {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : A.IsPPT (gmwPassiveRealNetPort n k C_circ.size) ctl) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    {B : ℕ × List Bool → ℕ} (hB : PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) B)
    (hcost : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 n k) ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 n k) (gmwPassiveCompNetPort n k C_circ.size) ctl
      (gmwPassiveProtocol C_circ) A C Z :=
  ⟨(hA.liftAdversary (party := sfePartyPort 2 n k)).replyCapOn_of_cost C Z
      (hasPolyRequestCost_of_polyBounded ctl hB hcost),
    protocolCap_gmwPassiveProtocol C_circ A C Z⟩

/-- Steadiness-free ideal-side `Computational.ExecCap` for
`(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` over an arbitrary control port `ctl`: any
strict-PPT simulator `S` and any environment `Z` with a `PolyBounded` `WordInterface.requestCost`
bound `B` (no `ComputableInPolyTime` on `B`, no `SteadyAdversaryAdmissible`, no
`AdversaryRequestCostBounded`, and no `Environment.IsPPT`) satisfy `Computational.ExecCap` for
every `C : Finset (Fin 2)` (`#10521`). -/
theorem execCap_fsfe_of_cost {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {S : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R}
    (hS : S.IsPPT (WordPort.sum (sfePartyPort 2 n k) (sfeBackPort 2)) ctl) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    {B : ℕ × List Bool → ℕ} (hB : PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) B)
    (hcost : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 n k) ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 n k) (sfeBackPort 2) ctl
      (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := sfePartyPort 2 n k)).replyCapOn_of_cost C Z
      (hasPolyRequestCost_of_polyBounded ctl hB hcost),
    protocolCap_fsfe C_circ S C Z⟩

/-! ### 2. `Profile.execCut` profiles, concrete & asymptotic emulation, and closed PPT laws -/

/-- `Computational.Profile.execCut`-hardened ideal target profile for
`(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` over `sfePartyPort 2 n k`, `sfeBackPort 2`,
and control port `ctl : WordPort Q R` (`#10521`). Enforces full ideal-side `Computational.ExecCap`
on every admitted test. -/
@[expose] def gmwPassiveExecCutTarget {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R :=
  Computational.Profile.execCut (sfePartyPort 2 n k) (sfeBackPort 2) ctl
    (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol

/-- Protocol-, circuit-, and simulator-independent execution-capped source profile over
`gmwPassiveRealNetPort n k gCount` and `ctl : WordPort Q R` (`#10521`). Adversaries satisfy plain
`Adversary.IsPPT` (neither `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`), and
tests enforce `Computational.AdversaryCap`. -/
@[expose] def gmwPassiveExecCutSource (n k gCount : ℕ) {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ gCount) (GMWPassiveCompNetR n k gCount) Q R :=
  (Computational.Profile.all (gmwPassiveRealNetPort n k gCount)).withAdversaryCap
    (sfePartyPort 2 n k) ctl

/-- Concrete `Computational.RuntimeBudget` source profile wrapping `gmwPassiveExecCutSource` with
reply-cap floor `0`. -/
@[expose] def gmwPassiveExecCutRuntimeSource (n k gCount : ℕ) {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ gCount) (GMWPassiveCompNetR n k gCount) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 n k) ctl
    (gmwPassiveExecCutSource n k gCount ctl) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget` ideal target profile wrapping `gmwPassiveExecCutTarget`
with reply-cap floor `0`. -/
@[expose] def gmwPassiveExecCutRuntimeTarget {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 n k) ctl
    (gmwPassiveExecCutTarget C_circ ctl) (fun _ => 0)

/-- The dummy adversary is eligible under
`gmwPassiveExecCutSource n k gCount (gmwPassiveRealNetPort n k gCount)`. -/
theorem gmwPassiveExecCutSource_eligible_dummy (n k gCount : ℕ) :
    (gmwPassiveExecCutSource n k gCount (gmwPassiveRealNetPort n k gCount)).Eligible
      (gmwPassiveRealNetPort n k gCount)
      (dummyAdversary 2 (GMWPassiveNetQ n gCount) (GMWPassiveNetR n k gCount)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (gmwPassiveRealNetPort n k gCount), trivial⟩

/-- Every uniform strict-PPT environment is admitted by
`gmwPassiveExecCutSource n k gCount (gmwPassiveRealNetPort n k gCount)` against `dummyAdversary`
across every static corruption set `C : Finset (Fin 2)`. -/
theorem gmwPassiveExecCutSource_tests_dummy (n k gCount : ℕ) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n gCount) (GMWPassiveNetR n k gCount)}
    (hZ : Z.IsPPT (sfePartyPort 2 n k) (gmwPassiveRealNetPort n k gCount)) :
    (gmwPassiveExecCutSource n k gCount (gmwPassiveRealNetPort n k gCount)).Tests
      (sfePartyPort 2 n k) (gmwPassiveRealNetPort n k gCount)
      (dummyAdversary 2 (GMWPassiveNetQ n gCount) (GMWPassiveNetR n k gCount)) C Z :=
  let _ := finite_gmwPassiveNetR n k gCount
  ⟨hZ, trivial, adversaryCap_of_finiteControl _ _ _ C Z⟩

private theorem eval_exec_gmwPassiveProtocol_compSim_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (gmwPassiveProtocol C_circ) A C Z κ z).eval =
      (exec (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (compSim (gmwPassiveSim C_circ) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy (gmwPassiveProtocol C_circ) A C Z κ z,
    exec_compSim (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) A C Z κ z,
    exec_gmwPassiveProtocol_eq]

/-- Intermediate fixed-circuit, semi-honest / passive-OT step of `#1212` / `#10521` (not uniform
across growing circuit families, `#5285`; hardcoded `sessionRouter ∅`, not ITM UC [Canetti2020]):
zero-error `Computational.RuntimeBudget` witness pairing any strict-PPT adversary `A` with
`compSim (gmwPassiveSim C_circ) A` across arbitrary control ports `ctl` and all static corruption
sets `C : Finset (Fin 2)`. -/
theorem gmwPassive_execCut_concreteWitness {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : (gmwPassiveExecCutSource n k C_circ.size ctl).Eligible ctl A) :
    Computational.ConcreteWitness (gmwPassiveExecCutRuntimeSource n k C_circ.size ctl)
      (gmwPassiveExecCutRuntimeTarget C_circ ctl) (gmwPassiveProtocol C_circ)
      (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      A (compSim (gmwPassiveSim C_circ) A) (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_gmwPassiveSim_of_fixedFinite C_circ ctl hA.1, trivial⟩
    (fun _ _ _ _ _ h =>
      ⟨⟨Computational.adversaryCap_compSim (gmwPassiveSim_isReplyBounded C_circ) h.1.2,
        protocolCap_fsfe C_circ _ _ _⟩, h.2⟩)
    (eval_exec_gmwPassiveProtocol_compSim_eq C_circ A)

/-- Intermediate fixed-circuit, semi-honest / passive-OT step of `#1212` / `#10521` (not uniform
across growing circuit families, `#5285`; hardcoded `sessionRouter ∅`, not ITM UC [Canetti2020]):
zero-error `Computational.RuntimeBudget` concrete emulation of
`(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` by `gmwPassiveProtocol C_circ` across
arbitrary control ports `ctl`. -/
theorem gmwPassive_execCut_concreteEmulates {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteEmulates (gmwPassiveExecCutRuntimeSource n k C_circ.size ctl)
      (gmwPassiveExecCutRuntimeTarget C_circ ctl) (gmwPassiveProtocol C_circ)
      (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, gmwPassive_execCut_concreteWitness C_circ ctl hA⟩

/-- Intermediate fixed-circuit, semi-honest / passive-OT step of `#1212` / `#10521` (not uniform
across growing circuit families, `#5285`; hardcoded `sessionRouter ∅`, not ITM UC [Canetti2020]):
`Profile.execCut`-hardened dummy-adversary witness pairing `dummyAdversary` directly with
`gmwPassiveSim C_circ` on `gmwPassiveRealNetPort n k C_circ.size` for every `C : Finset (Fin 2)`. -/
theorem gmwPassive_execCut_dummy_witness {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Computational.Witness (sfePartyPort 2 n k) (gmwPassiveRealNetPort n k C_circ.size)
      (gmwPassiveExecCutSource n k C_circ.size (gmwPassiveRealNetPort n k C_circ.size))
      (gmwPassiveExecCutTarget C_circ (gmwPassiveRealNetPort n k C_circ.size))
      (gmwPassiveProtocol C_circ) (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (dummyAdversary 2 _ _) (gmwPassiveSim C_circ) where
  eligible := ⟨gmwPassiveSim_isPPT_of_fixedFinite C_circ, trivial⟩
  carry C Z hZ :=
    let _ := finite_gmwPassiveNetR n k C_circ.size
    ⟨hZ.1, execCap_fsfe_of_finiteControl C_circ _ (gmwPassiveSim C_circ) C Z⟩
  close C Z _ := Computational.Close.of_eval_eq (exec_gmwPassiveProtocol_eq C_circ C Z)

/-- Intermediate fixed-circuit, semi-honest / passive-OT step of `#1212` / `#10521` (not uniform
across growing circuit families, `#5285`; hardcoded `sessionRouter ∅`, not ITM UC [Canetti2020]):
`Profile.execCut`-hardened asymptotic witness pairing any strict-PPT adversary `A` with
`compSim (gmwPassiveSim C_circ) A` across arbitrary control ports `ctl`. -/
theorem gmwPassive_execCut_witness {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : (gmwPassiveExecCutSource n k C_circ.size ctl).Eligible ctl A) :
    Computational.Witness (sfePartyPort 2 n k) ctl
      (gmwPassiveExecCutSource n k C_circ.size ctl) (gmwPassiveExecCutTarget C_circ ctl)
      (gmwPassiveProtocol C_circ) (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      A (compSim (gmwPassiveSim C_circ) A) :=
  (gmwPassive_execCut_concreteWitness C_circ ctl hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate fixed-circuit, semi-honest / passive-OT step of `#1212` / `#10521` (not uniform
across growing circuit families, `#5285`; hardcoded `sessionRouter ∅`, not ITM UC [Canetti2020]):
`Profile.execCut`-hardened asymptotic UC emulation of
`(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` by `gmwPassiveProtocol C_circ` across
arbitrary control ports `ctl`. -/
theorem gmwPassive_execCut_emulatesOn {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 n k) ctl
      (gmwPassiveExecCutSource n k C_circ.size ctl) (gmwPassiveExecCutTarget C_circ ctl)
      (gmwPassiveProtocol C_circ) (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol :=
  (gmwPassive_execCut_concreteEmulates C_circ ctl).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate fixed-circuit, semi-honest / passive-OT step of `#1212` / `#10521` / `#5285`
(hardcoded `sessionRouter ∅`, not uniform across growing circuit families, not ITM UC
[Canetti2020]): full `Computational.BoundedEmulation` of
`(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` by `gmwPassiveProtocol C_circ` over any
control port `ctl : WordPort Q R`, reusing `fsfe_circuitFunctionality_isPPT_of_fixedFinite`. -/
theorem gmwPassive_boundedEmulation_of_fixedFinite {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R) :
    Computational.BoundedEmulation (sfePartyPort 2 n k) ctl
      (gmwPassiveCompNetPort n k C_circ.size) (sfeBackPort 2)
      (gmwPassiveProtocol C_circ) (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol where
  routing := WordPort.computable_partyIndex (sfeInputPort n k)
  real := gmwPassiveProtocol_isPPT_of_fixedFinite C_circ
  ideal := (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 n k C_circ).toProtocol
  emulates := (gmwPassive_execCut_emulatesOn C_circ ctl).mono (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ h => ⟨h.1, trivial, h.2.1⟩) (fun _ _ _ _ _ _ _ h => h)

/-- Under `gmwPassiveExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the untruncated ideal execution output law of
`(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol` with `compSim (gmwPassiveSim C_circ) A`
for every `C : Finset (Fin 2)` (fixed `(n, k, C_circ)`, `#1212`, `#10521`, `#5285`). -/
theorem isPPT_ideal_exec_gmwPassive_execCut {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : (gmwPassiveExecCutSource n k C_circ.size ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    (hZ : (gmwPassiveExecCutSource n k C_circ.size ctl).Tests (sfePartyPort 2 n k) ctl A C Z) :
    IsPPT encBool fun κ z =>
      exec (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (compSim (gmwPassiveSim C_circ) A) C Z κ z :=
  (gmwPassive_execCut_witness C_circ ctl hA).isPPT_ideal_exec rfl
    (fun ht =>
      (Computational.Profile.tests_execCut_iff (sfePartyPort 2 n k) (sfeBackPort 2) ctl
        (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol _ C Z).mp ht |>.2)
    (WordPort.computable_partyIndex (sfeInputPort n k))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 n k C_circ).toProtocol hZ

/-- Under `gmwPassiveExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the untruncated real execution output law of `gmwPassiveProtocol C_circ` with `A` for every
`C : Finset (Fin 2)` (fixed `(n, k, C_circ)`, `#1212`, `#10521`, `#5285`). -/
theorem isPPT_real_exec_gmwPassive_execCut {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : (gmwPassiveExecCutSource n k C_circ.size ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    (hZ : (gmwPassiveExecCutSource n k C_circ.size ctl).Tests (sfePartyPort 2 n k) ctl A C Z) :
    IsPPT encBool fun κ z => exec (gmwPassiveProtocol C_circ) A C Z κ z :=
  (isPPT_ideal_exec_gmwPassive_execCut C_circ ctl hA C hZ).congr fun κ z =>
    (eval_exec_gmwPassiveProtocol_compSim_eq C_circ A C Z κ z).symm

/-- Steadiness-free closed strict-PPT ideal execution output law for
`compSim (gmwPassiveSim C_circ) A` against `(fsfe (circuitFunctionality 2 n k C_circ)).toProtocol`
under any `PolyBounded` `WordInterface.requestCost` bound `B` on `Z` (no `ComputableInPolyTime` on
`B`, no `SteadyAdversaryAdmissible`, and no `AdversaryRequestCostBounded`), for every
`C : Finset (Fin 2)` (fixed `(n, k, C_circ)`, `#1212`, `#10521`, `#5285`). -/
theorem isPPT_ideal_exec_gmwPassive_of_cost {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : A.IsPPT (gmwPassiveRealNetPort n k C_circ.size) ctl) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    (hZ : Z.IsPPT (sfePartyPort 2 n k) ctl)
    {B : ℕ × List Bool → ℕ} (hB : PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) B)
    (hcost : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 n k) ctl).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (compSim (gmwPassiveSim C_circ) A) C Z κ z :=
  isPPT_ideal_exec_gmwPassive_execCut C_circ ctl ⟨hA, trivial⟩ C
    ⟨hZ, trivial, (execCap_gmwPassiveProtocol_of_cost C_circ ctl hA C hB hcost).1⟩

/-- Steadiness-free closed strict-PPT real execution output law for `gmwPassiveProtocol C_circ` with
`A` under any `PolyBounded` `WordInterface.requestCost` bound `B` on `Z` (no `ComputableInPolyTime`
on `B`, no `SteadyAdversaryAdmissible`, and no `AdversaryRequestCostBounded`), for every
`C : Finset (Fin 2)` (fixed `(n, k, C_circ)`, `#1212`, `#10521`, `#5285`). -/
theorem isPPT_real_exec_gmwPassive_of_cost {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : A.IsPPT (gmwPassiveRealNetPort n k C_circ.size) ctl) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    (hZ : Z.IsPPT (sfePartyPort 2 n k) ctl)
    {B : ℕ × List Bool → ℕ} (hB : PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) B)
    (hcost : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 n k) ctl).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z => exec (gmwPassiveProtocol C_circ) A C Z κ z :=
  isPPT_real_exec_gmwPassive_execCut C_circ ctl ⟨hA, trivial⟩ C
    ⟨hZ, trivial, (execCap_gmwPassiveProtocol_of_cost C_circ ctl hA C hB hcost).1⟩

end Cslib.Crypto.Protocols.UC.GMW2PC

end
