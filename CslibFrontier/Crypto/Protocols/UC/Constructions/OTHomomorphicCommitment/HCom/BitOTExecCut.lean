/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.WordExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `fHComWord` over Bit OT

`HCom.BitOTWordRealize` emulates `Cslib.Crypto.Protocols.UC.fHComWord 0 cap` directly over nested
dynamic-SID 1-out-of-2 bit OT (`Cslib.Crypto.Protocols.UC.fot` on Booleans) by
`Cslib.Crypto.Protocols.UC.hComBitOTWordProtocol cap` into the uncapped target
`Cslib.Crypto.Protocols.UC.hComTarget`, which imposes no
`Cslib.Crypto.Protocols.UC.Computational.ExecCap` on the untruncated ideal execution
(#10521). This module restates the emulation into the shared
`Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` target
`Cslib.Crypto.Protocols.UC.hComBitOTExecCutTarget` (publicly imported from `HCom.WordExecCut`) and
certifies that both untruncated closed executions have uniform strict-PPT output laws (#1212),
mirroring `JointStateSignature.Realize`.

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Reuses `protocolCap_fHComWord`,
  `execCap_fHComWord_of_cost`, and `execCap_fHComWord_compSim_of_cost` from `HCom.WordExecCut`
  (where every routed reply of `fHComWord` encodes in at most `2 * |q| + 7` bits of its query word
  `q`, independently of `sender`, `cap`, `κ`, `C`, and state).
* **Simulator request cost.** In `hComBitOTSimWord cap`, party queries and inner string-OT session
  queries `.inr (.sub sid sq)` make zero calls to `hComIdealNetPort`, and outer queries
  `.inr (.outer nq)` invoke `hComSim0Word cap`, whose `cap`-free ideal-network `requestCost` bound
  is supplied by `adversaryRequestCostBounded_hComSim0Word` (`HCom.SimWord.PPT`). Thus
  `adversaryRequestCostBounded_hComBitOTSimWord` holds for every `cap : ℕ → ℕ`.
* **Ideal `AdversaryCap` and `ExecCap`.** Because a strict-PPT certificate bounds a reply only
  relative to the request and stored state, an environment feeding replies back as requests can
  double their length per round. The simulator-independent source profile `hComBitOTExecCutSource`
  therefore adds a polynomial-time computable unary bound on the environment's total
  `WordInterface.requestCost`. Under it every strict-PPT, `AdversaryRequestCostBounded` simulator
  carries full `ExecCap` against `fHComWord` (again for any `cap : ℕ → ℕ`), and
  `hComBitOTWord_execCut_admissible_witness` lifts it to `compSim (hComBitOTSimWord cap) A` via
  `execCap_fHComWord_compSim_of_cost`.
* **Real `ExecCap`.** On the real side, `hComBitOTWordProtocol cap` echoes queried index lists as
  well, so `execCap_hComBitOTWordProtocol_of_cost` transports the environment's request-cost bound
  through any `AdversaryRequestCostBounded` strict-PPT adversary `A` via
  `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `hComBitOTWordProtocol_isPPT hcap`.

The simulators are unchanged from `HCom.BitOTWordRealize`, so the unconditional distinguishing
advantage bound remains `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` (and exact `0` when
`(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`).

## Model boundary

Every result is an intermediate step toward #1212, neither
`Cslib.Crypto.Protocols.UC.Computational.Realizes` nor
`Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation`, in this library's two-party,
single-session, static-corruption (`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port
UC model, with no computational hardness assumption. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed. The remaining restrictions are:

* **Adversaries (#5293):** `SteadyAdversaryAdmissible` in `hComBitOTExecCutSource`, inherited from
  `hComBitOTSource` (`execCap_hComBitOTWordProtocol_of_cost` requires only the weaker
  `AdversaryRequestCostBounded`).
* **Environments (#10521):** the uniform request-cost bound on `Z` holds over every sequence of
  replies, not only reachable ones, so it excludes some strict-PPT environments that
  `hComBitOTSource` admits.
* **Pull-based execution and inline authenticated channels:** executions are pull-based rather than
  ITM-scheduled (with sequential setup-before-commit/open delivery via explicit network queries),
  and honest-party messages on both `HCom.HComNetQ` and `StringOTNetQ` are authenticated inline
  rather than factored over an explicit `fauth` functionality.
* **Hybrid functionality:** `hComBitOTWordProtocol cap` sits directly over nested dynamic-SID
  `fot Bool` (no `fotFixedLen` string-OT hybrid remains).
* **Static corruption and auxiliary input:** `C : Finset (Fin 2)` is static (not adaptive), and
  `Computational.Close` quantifies over uniform strict-PPT samplers rather than non-uniform advice.
* **Capacity schedule:** `adversaryRequestCostBounded_hComBitOTSimWord` (along with the re-exported
  `fHComWord` cap theorems from `HCom.WordExecCut`) holds for an arbitrary `cap : ℕ → ℕ`. The
  real-side cap, witnesses, emulation, and closed-execution PPT theorems require
  `ComputableInPolyTime cap encUnary encUnary` (matching the string width `cap κ + κ`, which already
  implies polynomial growth; no separate `PolynomiallyBounded cap` hypothesis is added).

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComBitOTExecCutSource`: `hComBitOTSource` extended with a
  polynomial-time unary `WordInterface.requestCost` bound on the environment (paired with the
  shared `Cslib.Crypto.Protocols.UC.hComBitOTExecCutTarget` re-exported from `HCom.WordExecCut`).

## Main results

* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_hComBitOTSimWord`: simulator
  ideal-network request-cost bound (no assumption on `cap`).
* `Cslib.Crypto.Protocols.UC.execCap_hComBitOTWordProtocol_of_cost`: real-side execution cap.
* `Cslib.Crypto.Protocols.UC.hComBitOTWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWord_emulatesOn_execCut_admissible`: `Profile.execCut`
  witnesses and `Computational.EmulatesOn` for `(fHComWord 0 cap).toProtocol` over `fot Bool`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_hComBitOTWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_hComBitOTWord_execCut`: uniform closed strict-PPT
  output laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  UC realization and composition in the hybrid model, adapted here to this library's word-port
  framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `Cslib.Crypto.Protocols.UC.fHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM HCom

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `hComBitOTSource control` restricted to environments
whose total `WordInterface.requestCost` on `WordInterface.exec hcomPartyPort control` is at most a
polynomial-time computable unary function of `(1^κ, z)`, whatever replies they receive (#10521).
The condition is independent of the adversary, simulator, protocol, and corruption set. -/
@[expose] noncomputable def hComBitOTExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R :=
  { hComBitOTSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Request-cost bound for `hComBitOTSimWord` -/

private theorem isCostBounded_liftDynSubNet_zero {α : Type}
    (cost : RoutedNetQ 2 HComInput HComCompNetQ → ℕ) (sid : ℕ)
    (hsub : ∀ rq, cost (.inr (.sub sid rq)) = 0)
    (prog : ProbOracleComp StringOT.IdealNetSpec α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (liftDynSubNet (In := HComInput) (Out := HComOutput) (NetQ := HComNetQ) (NetR := HComNetR)
        sid prog) 0 :=
  (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) prog).interpret
    (cost' := Sum.elim (fun _ => 0) cost) fun
      | Sum.inl m => OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => 0) cost) (Sum.inl m)
      | Sum.inr rq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
            (Sum.inr (Sum.inr (DynNetQ.sub sid rq)))).mono (hsub rq).le)

/-- `hComBitOTSimWord cap` has polynomially bounded per-activation ideal-network `requestCost`,
independently of `cap`, `κ`, `C`, and state (party queries and nested string-OT subroutine queries
emit zero calls to `hComIdealNetPort`, and outer queries inherit the `cap`-free bound of
`adversaryRequestCostBounded_hComSim0Word`). -/
theorem adversaryRequestCostBounded_hComBitOTSimWord (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded hComIdealNetPort hComBitOTRoutedNetPort (hComBitOTSimWord cap) := by
  obtain ⟨simBudget, hsimBudget, hsimSends⟩ := adversaryRequestCostBounded_hComSim0Word cap
  obtain ⟨c, d, hcd⟩ := hsimBudget.exists_le
  let budget : PPTParam 2 → List Bool → ℕ := fun p req =>
    c * (2 * (encPPTParam 2 p).length +
      (hComBitOTRoutedNetPort.query (hComBitOTRoutedNetPort.queryDecoder.decode req)).length + 2) ^
      d
  have hB : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := hComBitOTRoutedNetPort.queryDecoder.computableInPolyTime.encoding_comp
    have _ := ComputableInPolyTime.encoding_length (encPPTParam 2)
    realize_ppt [budget]
  let outerCost (p : PPTParam 2) : RoutedNetQ 2 HComInput HComCompNetQ → ℕ
    | .inr (.outer nq) => simBudget p (hComRealNetPort.query (.inr (.outer nq)))
    | _ => 0
  have hsim0 (p : PPTParam 2) (q : RoutedNetQ 2 HComInput HComCompNetQ) (s : HComSimWordState) :
      OracleComp.IsCostBounded (WordInterface.net hComIdealNetPort).requestCost
        (((hComSim0Word cap p.secParam p.corrupted).handle q).run s) (outerCost p q) := by
    rcases q with _ | (nq | ⟨_, _⟩)
    · exact .pure _ _
    · have h := hsimSends p (hComRealNetPort.query (.inr (.outer nq))) s
      rwa [hComRealNetPort.queryDecoder.decode_enc] at h
    · dsimp only [hComSim0Word, outerCost]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_sample _ _)
      · exact .pure _ _
  refine ⟨budget, hB.polyBounded, fun p req ⟨tbl, sH⟩ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret (hsim0 p) ?_ sH)⟩
  dsimp only [budget]
  generalize hComBitOTRoutedNetPort.queryDecoder.decode req = q
  rcases q with pq | (nq | ⟨sid, sq⟩)
  · dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run_lift]
    exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (outerCost p))
        (Sum.inr (Sum.inl pq)))).bind_pure).mono (Nat.zero_le _)
  · dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run_lift]
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (outerCost p))
        (Sum.inr (Sum.inr (DynNetQ.outer nq))))).bind_pure).mono
      ((hcd (p, hComRealNetPort.query (.inr (.outer nq)))).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))
    have hq : (hComRealNetPort.query (.inr (.outer nq))).length =
        (hComBitOTRoutedNetPort.query (.inr (.outer nq))).length := rfl
    enc_len [hq]
  · refine (?_ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (outerCost p)) _ 0).mono
      (Nat.zero_le _)
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, stringOTSimWord, StateT.run]
    split
    · exact (OracleComp.IsCostBounded.pure _ 0).bind_zero_left fun _ =>
        isCostBounded_liftDynSubNet_zero (outerCost p) sid (fun _ => rfl) _
    · exact (ProbOracleComp.isCostBounded_sample _ _).bind_zero_left fun _ =>
        isCostBounded_liftDynSubNet_zero (outerCost p) sid (fun _ => rfl) _

/-! ### 3. Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and an environment of polynomially
bounded `requestCost`, the untruncated real execution of `hComBitOTWordProtocol cap` carries full
`Computational.ExecCap` (#10521). -/
theorem execCap_hComBitOTWordProtocol_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : A.IsPPT hComBitOTRoutedNetPort control)
    (hAcost : AdversaryRequestCostBounded hComBitOTRoutedNetPort control A) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hComBitOTRealNetPort control
      (hComBitOTWordProtocol cap) A C Z :=
  ⟨(hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost,
    ((hComBitOTWordProtocol_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex hcomIn)).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hComBitOTRoutedNetPort control
        hAcost C Z hcost)⟩

/-! ### 4. Emulation into the execution-capped target -/

/-- Intermediate step of `#1212` (not `Computational.BoundedEmulation`, `Computational.Realizes`, or
ITM UC [Canetti2020]; pull-based word-port model directly over nested dynamic-SID `fot Bool` with
inline authenticated channels and static `C : Finset (Fin 2)`): `hComBitOTSimWord cap` simulates
`dummyAdversary` against `hComBitOTWordProtocol cap` and carries full `Computational.ExecCap` into
`hComBitOTExecCutTarget` (#10521). -/
theorem hComBitOTWord_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hComBitOTRoutedNetPort
      (hComBitOTExecCutSource hComBitOTRoutedNetPort)
      (hComBitOTExecCutTarget cap hComBitOTRoutedNetPort)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
        (RoutedNetR HComOutput HComBitOTCompNetR))
      (hComBitOTSimWord cap) where
  eligible := ⟨hComBitOTSimWord_isPPT hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_of_cost 0 cap (hComBitOTSimWord_isPPT hcap)
    (adversaryRequestCostBounded_hComBitOTSimWord cap) C Z hZ.2⟩
  close C Z hZ := (hComBitOTWordDummyWitness hcap).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step of `#1212` (same restrictions as `hComBitOTWord_execCut_dummy_witness`, plus
`SteadyAdversaryAdmissible` #5293 and the environment `requestCost` bound #10521):
`compSim (hComBitOTSimWord cap) A` simulates every `hComBitOTExecCutSource`-eligible adversary `A`
for every static `C : Finset (Fin 2)` and carries full `Computational.ExecCap` into
`hComBitOTExecCutTarget`. -/
theorem hComBitOTWord_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control
      (hComBitOTExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
      A (compSim (hComBitOTSimWord cap) A) where
  eligible := ⟨isPPT_compSim_hComBitOTSimWord hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_compSim_of_cost 0 cap (hComBitOTSimWord_isPPT hcap)
    (adversaryRequestCostBounded_hComBitOTSimWord cap) hA.1 hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ := (hComBitOTWordWitness hcap control hA).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step of `#1212` (neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]; restricted to `SteadyAdversaryAdmissible` #5293
and environments with polynomial-time unary `requestCost` #10521): uniform strict-PPT emulation of
`(fHComWord 0 cap).toProtocol` by `hComBitOTWordProtocol cap` directly over nested dynamic-SID
`fot Bool` into `hComBitOTExecCutTarget`, for every static corruption set `C : Finset (Fin 2)` and
every control port. -/
theorem hComBitOTWord_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control
      (hComBitOTExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol :=
  fun _ hA => ⟨_, hComBitOTWord_execCut_admissible_witness hcap control hA⟩

/-! ### 5. Strict-PPT output laws of the untruncated executions -/

/-- Under `hComBitOTExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `(fHComWord 0 cap).toProtocol` with
`compSim (hComBitOTSimWord cap) A` (#10521, #5293). -/
theorem isPPT_ideal_exec_hComBitOTWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hComBitOTExecCutSource control).Tests hcomPartyPort control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fHComWord 0 cap).toProtocol (compSim (hComBitOTSimWord cap) A) C Z κ z) :=
  have hcaps := execCap_fHComWord_compSim_of_cost 0 cap (hComBitOTSimWord_isPPT hcap)
    (adversaryRequestCostBounded_hComBitOTSimWord cap) hA.1 hA.2.requestCostBounded C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol
    (isPPT_compSim_hComBitOTSimWord hcap hA.2) hZ.1 C hcaps.1 hcaps.2

/-- Under `hComBitOTExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `hComBitOTWordProtocol cap` with `A` (#10521,
#5293). -/
theorem isPPT_real_exec_hComBitOTWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hComBitOTExecCutSource control).Tests hcomPartyPort control A C Z) :
    IsPPT encBool (fun κ z => exec (hComBitOTWordProtocol cap) A C Z κ z) :=
  have hcaps := execCap_hComBitOTWordProtocol_of_cost hcap hA.1 hA.2.requestCostBounded C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (hComBitOTWordProtocol_isPPT hcap) hA.1 hZ.1 C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
