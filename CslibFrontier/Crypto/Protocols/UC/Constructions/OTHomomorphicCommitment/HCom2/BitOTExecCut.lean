/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.BitOTWordRealize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Target Hardening (`Profile.execCut`) for `fHCom2Word` over 1-out-of-2 Bit OT

Mirrors `Cslib.Crypto.Protocols.UC.hComBitOTExecCutTarget` (from `HCom.BitOTExecCut`)
for the two-sided commitment ideal functionality `Cslib.Crypto.Protocols.UC.fHCom2Word`, replacing
the uncapped `Cslib.Crypto.Protocols.UC.hCom2Target` with
`Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` on
`Cslib.Crypto.Protocols.UC.hcomPartyPort` and `Cslib.Crypto.Protocols.UC.hcom2BackPort` for
`Cslib.Crypto.Protocols.UC.fHCom2Word`, and restricting environments in
`Cslib.Crypto.Protocols.UC.hCom2BitOTExecCutSource` to a unary-encoded polynomially bounded
`Cslib.Crypto.Protocols.UC.WordInterface.requestCost` bound (#10521, #1212). Reuses
`Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_hCom2BitOTSimWord` from
`HCom2.BitOTWordRealize` without duplicating simulator cost bounds.

## Main definitions

- `Cslib.Crypto.Protocols.UC.hCom2BitOTExecCutSource`: execution-capped computational source profile
  for `Cslib.Crypto.Protocols.UC.fHCom2Word` over `Cslib.Crypto.Protocols.UC.HCom2BitOTCompNetQ`,
  keeping the steady adversary class of `Cslib.Crypto.Protocols.UC.hCom2BitOTSource` and adding
  the unary `Cslib.Crypto.Protocols.UC.WordInterface.requestCost` polynomial bound on environments.
- `Cslib.Crypto.Protocols.UC.hCom2BitOTExecCutTarget`:
  `Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` target for
  `Cslib.Crypto.Protocols.UC.fHCom2Word`.

## Main results

- `Cslib.Crypto.Protocols.UC.execCap_hCom2BitOTWordProtocol_of_cost`: strict-PPT
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded`
  `Cslib.Crypto.Protocols.UC.Computational.ExecCap` theorem for
  `Cslib.Crypto.Protocols.UC.hCom2BitOTWordProtocol` without requiring
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible`.
- `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_execCut_admissible_witness`, and
  `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_emulatesOn_execCut_admissible`: exec-cut UC witnesses
  and emulation theorem.
- `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_hCom2BitOTWord_execCut` and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_hCom2BitOTWord_execCut`: closed untruncated ideal and
  real execution output PPT laws.

## Model boundaries

Every result is an intermediate step toward #1212, short of
`Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation` and
`Cslib.Crypto.Protocols.UC.Computational.Realizes`, in this library's two-party, single-session,
static-corruption (`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model with
no computational hardness assumption and standard Lean axioms only (propext, Classical.choice,
Quot.sound).

* **Call-indexed `ConcreteWitness` vs. ITM UC [Canetti2020]:** No equivalence with interactive
  Turing machine UC [Canetti2020] is claimed. Ideal functionalities return outputs synchronously
  without first activating the simulator, and honest-party setup/commit/open delivery runs
  sequentially via explicit network queries with inline authenticated channels rather than an
  explicit authenticated-channel functionality. Whereas `HCom2.BitOTWordRealize` gives
  call-indexed (`Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget`)
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness` and
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates` into uncapped
  `Cslib.Crypto.Protocols.UC.hCom2RuntimeTarget`,
  `Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` here enforces
  `Cslib.Crypto.Protocols.UC.Computational.ExecCap`
  (`Cslib.Crypto.Protocols.UC.Computational.AdversaryCap` and
  `Cslib.Crypto.Protocols.UC.Computational.ProtocolCap`) on untruncated ideal and real executions.
* **`#10521` `Profile.execCut` scope and environment assumption:**
  `Cslib.Crypto.Protocols.UC.hCom2BitOTExecCutTarget` retains
  `Cslib.Crypto.Protocols.UC.Computational.ProtocolCap` alongside
  `Cslib.Crypto.Protocols.UC.Computational.AdversaryCap` because
  `Cslib.Crypto.Protocols.UC.fHCom2Word` echoes queried indices and index lists (such as
  `.queryOpen ids`) and is not globally `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded`.
  `Cslib.Crypto.Protocols.UC.hCom2BitOTExecCutSource` restricts environments to a polynomial-time
  computable unary `Cslib.Crypto.Protocols.UC.WordInterface.requestCost` bound over all reply
  sequences (not only reachable ones), excluding environments with unbounded reply feedback that
  `Cslib.Crypto.Protocols.UC.hCom2BitOTSource` admits.
* **Adversary assumption (#5293):** `Cslib.Crypto.Protocols.UC.hCom2BitOTExecCutSource` inherits
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` from
  `Cslib.Crypto.Protocols.UC.hCom2BitOTSource`, whereas
  `Cslib.Crypto.Protocols.UC.execCap_hCom2BitOTWordProtocol_of_cost` requires only
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT` and
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded`.
* **Bit-OT orientation and hybrid functionality:** The remaining ideal subroutine is nested
  dynamic-SID `Cslib.Crypto.Protocols.UC.fot` on Booleans: session `0` (committer `0` to verifier
  `1`) uses `fot Bool` (`0 → 1` bit OT), while session `1` (committer `1` to verifier `0`) runs the
  party-swapped protocol using `(fot Bool).embedPair 1 0 _` (`1 → 0` bit OT; pairwise bidirectional
  bit OT, no OT reversal, and no string-OT hybrid remaining).
* **Static corruption, samplers, and capacity schedule:** Corruption `C : Finset (Fin 2)` is
  static (not adaptive), and `Cslib.Crypto.Protocols.UC.Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice. All theorems here assume
  `ComputableInPolyTime cap encUnary encUnary` for the capacity schedule `cap : ℕ → ℕ` (matching
  string width `cap κ + κ`) and reuse `Cslib.Crypto.Protocols.UC.hCom2BitOTWordProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTSimWord_isPPT`,
  `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_hCom2BitOTSimWord` (which itself needs no
  computability assumption on `cap`), and distinguishing error
  `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` directly from `HCom2.BitOTWordRealize`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  realization and composition in the hybrid model, adapted here to this library's
  static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `Cslib.Crypto.Protocols.UC.fHCom2`.
-/

open Cslib.OracleComp
open Turing.MultiTapeTM

namespace Cslib.Crypto.Protocols.UC

/-- Execution-capped computational source profile for `fHCom2Word` over `HCom2BitOTCompNetQ`.

Retains `hCom2BitOTSource`'s admissibility predicate on strict-PPT adversaries and constrains
environments via a unary-encoded polynomially bounded `WordInterface.requestCost` budget while
remaining agnostic to both `hCom2BitOTWordProtocol` and `hCom2BitOTSimWord`. -/
@[expose] public noncomputable def hCom2BitOTExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R :=
  { hCom2BitOTSource control with
    tester := fun _ _ Z =>
      ∃ B,
        ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
          ∀ (κ : ℕ) (z : List Bool),
            IsCostBounded (WordInterface.exec hcomPartyPort control).requestCost
              (Z κ z) (B (κ, z)) }

/-- Exec-cut target profile for `fHCom2Word` under `Computational.Profile.execCut`. -/
@[expose] public noncomputable def hCom2BitOTExecCutTarget (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R :=
  Computational.Profile.execCut hcomPartyPort hcom2BackPort control (fHCom2Word cap).toProtocol

private theorem execCap_fHCom2Word_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R}
    (hS : S.IsPPT hCom2IdealNetPort control)
    (hScost : AdversaryRequestCostBounded hCom2IdealNetPort control S)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcom2BackPort control (fHCom2Word cap).toProtocol S C Z :=
  ⟨Machine.IsPPTFamily.replyCapOn_of_cost hS.liftAdversary C Z hcost,
    Machine.IsPPTFamily.replyCapOn_of_cost
      ((IdealFunctionality.IsPPT.toProtocol
        (fHCom2Word_isPPT (ComputableInPolyTime.unary_to_binary.comp hcap))).corruptRouter
        (WordPort.computable_partyIndex hcomIn))
      C (absorbAdversary C S Z)
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hCom2IdealNetPort control hScost C Z hcost)⟩

private theorem execCap_fHCom2Word_compSim_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : SteadyAdversaryAdmissible hCom2BitOTRoutedNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcom2BackPort control (fHCom2Word cap).toProtocol
      (compSim (hCom2BitOTSimWord cap) A) C Z := by
  have hS := execCap_fHCom2Word_of_cost hcap (hCom2BitOTSimWord_isPPT hcap)
    (adversaryRequestCostBounded_hCom2BitOTSimWord cap) C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomPartyPort hCom2BitOTRoutedNetPort control
      hA.requestCostBounded C Z hcost)
  refine ⟨Machine.IsPPTFamily.replyCapOn_of_cost
      (isPPT_compSim_hCom2BitOTSimWord hcap hA).liftAdversary C Z hcost, ?_⟩
  rw [Computational.ProtocolCap, absorbAdversary_compSim]
  exact hS.right

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and an environment of polynomially
bounded `WordInterface.requestCost`, `hCom2BitOTWordProtocol cap` satisfies full
`Computational.ExecCap`. Does not require `SteadyAdversaryAdmissible`. -/
public theorem execCap_hCom2BitOTWordProtocol_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : A.IsPPT hCom2BitOTRoutedNetPort control)
    (hAcost : AdversaryRequestCostBounded hCom2BitOTRoutedNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort (hCom2CompNetPortOf hComBitOTRealNetPort) control
      (hCom2BitOTWordProtocol cap) A C Z :=
  ⟨Machine.IsPPTFamily.replyCapOn_of_cost hA.liftAdversary C Z hcost,
    Machine.IsPPTFamily.replyCapOn_of_cost
      ((hCom2BitOTWordProtocol_isPPT hcap).corruptRouter
        (WordPort.computable_partyIndex hcomIn))
      C (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hCom2BitOTRoutedNetPort control hAcost
        C Z hcost)⟩

/-- Intermediate step of `#1212` (asymptotic `Computational.Witness`, not unrestricted
`Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC [Canetti2020]; restricted to
`hCom2BitOTExecCutSource`'s `SteadyAdversaryAdmissible` adversary class #5293 specialized here to
`dummyAdversary`, environments with a uniform polynomial-time unary `WordInterface.requestCost`
bound #10521, and the pull-based word-port model directly over nested dynamic-SID `fot Bool` with
inline authenticated channels and static `C : Finset (Fin 2)`): `hCom2BitOTSimWord cap` simulates
`dummyAdversary` against `hCom2BitOTWordProtocol cap` for `(fHCom2Word cap).toProtocol` and carries
full `Computational.ExecCap` into `hCom2BitOTExecCutTarget`. -/
public theorem hCom2BitOTWord_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hCom2BitOTRoutedNetPort
      (hCom2BitOTExecCutSource hCom2BitOTRoutedNetPort)
      (hCom2BitOTExecCutTarget cap hCom2BitOTRoutedNetPort)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
        (RoutedNetR HComOutput HCom2BitOTCompNetR))
      (hCom2BitOTSimWord cap) :=
  { eligible := ⟨hCom2BitOTSimWord_isPPT hcap, trivial⟩
    carry := fun C Z hZ =>
      ⟨hZ.left, execCap_fHCom2Word_of_cost hcap (hCom2BitOTSimWord_isPPT hcap)
        (adversaryRequestCostBounded_hCom2BitOTSimWord cap) C Z hZ.right⟩
    close := fun C Z hZ => (hCom2BitOTWord_dummyWitness hcap).close C Z ⟨hZ.left, trivial⟩ }

/-- Intermediate step of `#1212` (asymptotic `Computational.Witness`, not unrestricted
`Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC [Canetti2020]; restricted to
`SteadyAdversaryAdmissible` adversaries #5293, environments with a uniform polynomial-time unary
`WordInterface.requestCost` bound #10521, and the pull-based word-port model directly over nested
dynamic-SID `fot Bool` with inline authenticated channels and static `C : Finset (Fin 2)`):
`compSim (hCom2BitOTSimWord cap) A` simulates every `hCom2BitOTExecCutSource`-eligible adversary `A`
for `(fHCom2Word cap).toProtocol` and carries full `Computational.ExecCap` into
`hCom2BitOTExecCutTarget`. -/
public theorem hCom2BitOTWord_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : (hCom2BitOTExecCutSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control
      (hCom2BitOTExecCutSource control) (hCom2BitOTExecCutTarget cap control)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
      A (compSim (hCom2BitOTSimWord cap) A) :=
  { eligible := ⟨isPPT_compSim_hCom2BitOTSimWord hcap hA.right, trivial⟩
    carry := fun C Z hZ =>
      ⟨hZ.left, execCap_fHCom2Word_compSim_of_cost hcap hA.right C Z hZ.right⟩
    close := fun C Z hZ =>
      (hCom2BitOTWord_admissibleWitness hcap control hA).close C Z ⟨hZ.left, trivial⟩ }

/-- Intermediate step of `#1212` proving asymptotic `Computational.EmulatesOn` (not unrestricted
`Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC [Canetti2020]; restricted to
`SteadyAdversaryAdmissible` adversaries #5293, environments with a uniform polynomial-time unary
`WordInterface.requestCost` bound #10521, and the pull-based word-port model directly over nested
dynamic-SID `fot Bool` with inline authenticated channels): uniform strict-PPT emulation of
`(fHCom2Word cap).toProtocol` by `hCom2BitOTWordProtocol cap` into `hCom2BitOTExecCutTarget`, for
every static corruption set `C : Finset (Fin 2)` and every control port. -/
public theorem hCom2BitOTWord_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control
      (hCom2BitOTExecCutSource control) (hCom2BitOTExecCutTarget cap control)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol :=
  fun _ hA => ⟨_, hCom2BitOTWord_execCut_admissible_witness hcap control hA⟩

/-- Closed untruncated ideal-world execution output law for `(fHCom2Word cap).toProtocol` and
`compSim (hCom2BitOTSimWord cap) A` under `hCom2BitOTExecCutSource` (#10521, #5293). -/
public theorem isPPT_ideal_exec_hCom2BitOTWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : (hCom2BitOTExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hCom2BitOTExecCutSource control).Tests hcomPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z =>
      exec (fHCom2Word cap).toProtocol (compSim (hCom2BitOTSimWord cap) A) C Z κ z :=
  have hcaps := execCap_fHCom2Word_compSim_of_cost hcap hA.right C Z hZ.right
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (IdealFunctionality.IsPPT.toProtocol
      (fHCom2Word_isPPT (ComputableInPolyTime.unary_to_binary.comp hcap)))
    (isPPT_compSim_hCom2BitOTSimWord hcap hA.right) hZ.left C hcaps.left hcaps.right

/-- Closed untruncated real-world execution output law for `hCom2BitOTWordProtocol cap` and
`A` under `hCom2BitOTExecCutSource` (#10521, #5293). -/
public theorem isPPT_real_exec_hCom2BitOTWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : (hCom2BitOTExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hCom2BitOTExecCutSource control).Tests hcomPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z =>
      exec (hCom2BitOTWordProtocol cap) A C Z κ z :=
  have hcaps :=
    execCap_hCom2BitOTWordProtocol_of_cost hcap hA.left hA.right.requestCostBounded C Z hZ.right
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (hCom2BitOTWordProtocol_isPPT hcap) hA.left hZ.left C hcaps.left hcaps.right

end Cslib.Crypto.Protocols.UC
