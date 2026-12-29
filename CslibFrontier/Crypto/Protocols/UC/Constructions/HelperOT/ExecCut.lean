/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Realization
import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# `Profile.execCut` Target Hardening and `C = {2}` Refutations for Helper-Assisted OT

Intermediate fixed-group, honest-helper step toward `#1212` and `#10521` (both issues remain open,
together with growing-parameter uniformity `#5285`). All declarations in this module are original
library results (no cited theorem endpoint is claimed).

Combining `CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Concrete.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Ports.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Certificates.lean`, this module proves:

* **Dyadic-free `ProtocolCap` and steadiness-free `ExecCap`:** unconditional
  `Computational.ProtocolCap` for both `helperOTProtocol M` and `(HelperOT.fot M).toProtocol` across
  all `C : Finset (Fin 3)` (including `2 ∈ C`). Over finite-reply control ports (`[Finite R]`),
  `Computational.ExecCap` is unconditional; over arbitrary control ports `ctl`,
  `Computational.ExecCap` follows from `Adversary.IsPPT` and `HasPolyRequestCost` (requiring
  neither `SteadyAdversaryAdmissible`, nor `AdversaryRequestCostBounded`, nor `Environment.IsPPT`).
* **Honest-helper `Profile.execCut` emulation and closed PPT laws:** `helperOTExecCutSource`
  restricts tests to `(2 : Fin 3) ∉ C` and `Computational.AdversaryCap` (with plain
  `Adversary.IsPPT` adversaries). Under `∃ k, Fintype.card M = 2 ^ k`,
  `Computational.adversaryCap_compSim` yields zero-error `Computational.RuntimeBudget`
  `ConcreteWitness` / `ConcreteEmulates` (for arbitrary reply-cap floor `minCap`) and asymptotic
  `Witness` / `EmulatesOn` into `helperOTExecCutTarget` (`Computational.Profile.execCut`).
  Untruncated closed strict-PPT output laws (`IsPPT encBool`) hold for both real and ideal
  executions across **all** `C : Finset (Fin 3)` (including `2 ∈ C`).
* **Single-session `UC.compose` transfer:** under `∃ k, Fintype.card M = 2 ^ k` and
  `(2 : Fin 3) ∉ C`, replacing `helperOTProtocol M` by `(HelperOT.fot M).toProtocol` inside any
  globally reply-bounded outer hybrid protocol `ρ` yields zero-error `RuntimeBudget` concrete and
  asymptotic emulation into `Computational.Profile.execCut` (without requiring `ρ.IsPPT`, outer
  party-index extraction, or steadiness/request-cost bounds on `A`).
* **Dyadic-free corrupted-helper (`C = {2}`) `1 / 2` refutations:** `corruptHelperEnv M b` is
  uniform strict PPT and satisfies `HasPolyRequestCost` (for every `[AddCommGroup M]`, without
  `[Finite M]`). Lifting `not_indistinguishableWithin_corruptHelper_of_within` refutes
  `Computational.ConcreteEmulates` at every error `< 1 / 2` along a single polynomial
  `Computational.RuntimeBudget` schedule (for every polynomially bounded `minCap` and every target
  `Computational.ConcreteProfile`), refutes `Computational.EmulatesOn` into every target
  `Computational.Profile` (even from `Computational.Profile.execCut` strengthened with
  `HasPolyRequestCost`), and refutes both `Computational.BoundedEmulation` and unrestricted
  `Computational.Realizes` for every backdoor port.

## Model boundary

* **Pull-based word-port UC (`#1212`, `#10521`):** fixed three-party (`Fin 3`: sender `0`, receiver
  `1`, helper `2`), single-session, static-corruption (`C : Finset (Fin 3)`), pull-based, uniform
  strict-PPT word-port UC with adversary-scheduled delivery, explicit abort, and zero computational
  hardness assumptions. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice. No equivalence with interactive Turing machine UC
  [Canetti2020] is claimed.
* **Fixed dyadic message group (`#5285`):** `(M, encM, decM)` is fixed outside every statement;
  uniformity is in `(κ, replyBound, C, req, state)` (and `(1^κ, z)` for closed executions), not in
  `Fintype.card M`. The emulation, closed-execution, and composition theorems require
  `∃ k, Fintype.card M = 2 ^ k` (sharp for exact strict PPT of `helperOTProtocol M` and
  `helperOTSim M` by `not_helperOTProtocol_isPPT_of_not_dyadic` and
  `not_helperOTSim_isPPT_of_not_dyadic`). All `ProtocolCap`/`ExecCap` bounds and all `C = {2}`
  refutations are dyadic-free.
* **Honest-helper boundary (`(2 : Fin 3) ∉ C`):** positive emulation holds only when helper `2` is
  honest (`∅`, `{0}`, `{1}`, `{0, 1}`). Both `Computational.BoundedEmulation` and
  `Computational.Realizes` quantify over `C = {2}` and are refuted in Section 4 (which rules out
  every error `< 1 / 2` on `corruptHelperEnv`; it does not construct a `1 / 2`-error simulator for
  `C = {2}`).
* **Composition scope:** Section 3 assumes global `Machine.IsReplyBounded` on the outer hybrid `ρ`
  to discharge the ideal composed `Computational.ProtocolCap` unconditionally.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTExecCutTarget`: `Computational.Profile.execCut` ideal
  target for `(HelperOT.fot M).toProtocol` over `(helperOTPartyPort decM, fotBoolBackPort)`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTExecCutSource`: protocol- and simulator-independent
  honest-helper (`(2 : Fin 3) ∉ C`), `Computational.AdversaryCap`-gated source profile over
  `helperOTRealNetPort decM`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTExecCutSource_tests_dummy`: dummy-adversary
  eligibility and honest-helper strict-PPT environment admission under `helperOTExecCutSource`.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.protocolCap_helperOTProtocol`,
  `Cslib.Crypto.Protocols.UC.HelperOT.protocolCap_fot`,
  `Cslib.Crypto.Protocols.UC.HelperOT.execCap_helperOTProtocol_of_finiteControl`,
  `Cslib.Crypto.Protocols.UC.HelperOT.execCap_fot_of_finiteControl`,
  `Cslib.Crypto.Protocols.UC.HelperOT.execCap_helperOTProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.HelperOT.execCap_fot_of_cost`: dyadic-free unconditional `ProtocolCap`
  and steadiness-free `ExecCap` bounds across all `C : Finset (Fin 3)`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_execCut_dummy_concreteWitness_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_execCut_concreteWitness_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_execCut_concreteEmulates_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_execCut_dummy_witness_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_execCut_witness_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_execCut_emulatesOn_of_helperHonest`: zero-error
  `RuntimeBudget` concrete and asymptotic honest-helper emulation into `helperOTExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.HelperOT.isPPT_ideal_exec_helperOT_dummy`,
  `Cslib.Crypto.Protocols.UC.HelperOT.isPPT_ideal_exec_helperOT_execCut`,
  `Cslib.Crypto.Protocols.UC.HelperOT.isPPT_real_exec_helperOT_execCut`: untruncated closed
  strict-PPT execution output laws across all `C : Finset (Fin 3)`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compose_execCut_concreteWitness_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compose_execCut_concreteEmulates_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compose_execCut_emulatesOn_of_helperHonest`:
  single-session `UC.compose` replacement into `Computational.Profile.execCut` for globally
  reply-bounded outer hybrid protocols under `(2 : Fin 3) ∉ C`.
* `Cslib.Crypto.Protocols.UC.HelperOT.corruptHelperEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.HelperOT.corruptHelperEnv_hasPolyRequestCost`,
  `Cslib.Crypto.Protocols.UC.HelperOT.exists_budget_not_helperOT_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_helperOT_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_helperOT_boundedEmulation`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_helperOT_realizes_comp`: dyadic-free corrupted-helper
  (`C = {2}`) `1 / 2` refutations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Dyadic-free `ProtocolCap` and steadiness-free `ExecCap` -/

section Caps

/-- `helperOTProtocol M` satisfies `Computational.ProtocolCap` unconditionally across all control
ports, adversaries, static corruption sets `C : Finset (Fin 3)` (including `2 ∈ C`), and
environments `Z` (dyadic-free). -/
theorem protocolCap_helperOTProtocol {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) {Q R : Type}
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R)
    (C : Finset (Fin 3)) (Z : Environment 3 (OTInput M) (OTOutput M) Q R) :
    Computational.ProtocolCap (helperOTPartyPort decM) (helperOTNetPort decM)
      (helperOTProtocol M) A C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C A Z) C
    (helperOTProtocol_isReplyBounded decM).routeCorrupt

/-- `(HelperOT.fot M).toProtocol` satisfies `Computational.ProtocolCap` unconditionally across all
control ports, simulators, static corruption sets `C : Finset (Fin 3)` (including `2 ∈ C`), and
environments `Z` (no `[AddCommGroup M]` or dyadic hypothesis). -/
theorem protocolCap_fot {M : Type} [Finite M] {encM : M ↪ List Bool} (decM : Decoder encM)
    {Q R : Type}
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply Q R)
    (C : Finset (Fin 3)) (Z : Environment 3 (OTInput M) (OTOutput M) Q R) :
    Computational.ProtocolCap (helperOTPartyPort decM) fotBoolBackPort
      (fot M).toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (fot_isReplyBounded decM).routeCorrupt

private theorem adversaryCap_helperOT_of_finiteControl {M : Type} [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM) {NQ NR Q R : Type} [Finite R]
    (net : WordPort NQ NR) (ctl : WordPort Q R) (A : Adversary 3 Q R NQ NR)
    (C : Finset (Fin 3)) (Z : Environment 3 (OTInput M) (OTOutput M) Q R) :
    Computational.AdversaryCap (helperOTPartyPort decM) net ctl A C Z := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun m : M => (encM m).length).bddAbove
  obtain ⟨bR, hbR⟩ := (Set.finite_range fun r : R => (ctl.reply r).length).bddAbove
  refine Computational.ReplyCap.of_global Z C
    ⟨fun _ => max (B + 2) bR, .const _, fun _ q _ x _ => ?_⟩
  rcases q with _ | _
  · exact (length_helperOTPartyPort_reply_le decM (fun m => hB ⟨m, rfl⟩) x.1).trans
      (le_max_left _ _)
  · exact (hbR ⟨x.1, rfl⟩).trans (le_max_right _ _)

/-- Over any finite-reply control port (`[Finite R]`, including `helperOTRealNetPort decM`),
`helperOTProtocol M` satisfies `Computational.ExecCap` unconditionally across all `A`, `C`
(including `2 ∈ C`), and `Z` (dyadic-free). -/
theorem execCap_helperOTProtocol_of_finiteControl {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) {Q R : Type} [Finite R] (ctl : WordPort Q R)
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R)
    (C : Finset (Fin 3)) (Z : Environment 3 (OTInput M) (OTOutput M) Q R) :
    Computational.ExecCap (helperOTPartyPort decM) (helperOTNetPort decM) ctl
      (helperOTProtocol M) A C Z :=
  ⟨adversaryCap_helperOT_of_finiteControl decM _ ctl A C Z,
    protocolCap_helperOTProtocol decM A C Z⟩

/-- Over any finite-reply control port (`[Finite R]`), `(HelperOT.fot M).toProtocol` satisfies
`Computational.ExecCap` unconditionally across all `S`, `C` (including `2 ∈ C`), and `Z` (no
`[AddCommGroup M]` or dyadic hypothesis). -/
theorem execCap_fot_of_finiteControl {M : Type} [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM) {Q R : Type} [Finite R] (ctl : WordPort Q R)
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply Q R)
    (C : Finset (Fin 3)) (Z : Environment 3 (OTInput M) (OTOutput M) Q R) :
    Computational.ExecCap (helperOTPartyPort decM) fotBoolBackPort ctl
      (fot M).toProtocol S C Z :=
  ⟨adversaryCap_helperOT_of_finiteControl decM _ ctl S C Z, protocolCap_fot decM S C Z⟩

/-- Steadiness-free real-side `Computational.ExecCap` for `helperOTProtocol M` over an arbitrary
control port `ctl`: holds for every strict-PPT adversary `A`, every `C : Finset (Fin 3)` (including
`2 ∈ C`), and every environment `Z` with `HasPolyRequestCost` (no `SteadyAdversaryAdmissible`, no
`AdversaryRequestCostBounded`, no `Environment.IsPPT`, and no dyadic hypothesis; `#10521`). -/
theorem execCap_helperOTProtocol_of_cost {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : A.IsPPT (helperOTRealNetPort decM) ctl) (C : Finset (Fin 3))
    {Z : Environment 3 (OTInput M) (OTOutput M) Q R}
    (hcost : HasPolyRequestCost (helperOTPartyPort decM) ctl Z) :
    Computational.ExecCap (helperOTPartyPort decM) (helperOTNetPort decM) ctl
      (helperOTProtocol M) A C Z :=
  ⟨(hA.liftAdversary (party := helperOTPartyPort decM)).replyCapOn_of_cost C Z hcost,
    protocolCap_helperOTProtocol decM A C Z⟩

/-- Steadiness-free ideal-side `Computational.ExecCap` for `(HelperOT.fot M).toProtocol` over an
arbitrary control port `ctl`: holds for every strict-PPT simulator `S`, every `C : Finset (Fin 3)`
(including `2 ∈ C`), and every environment `Z` with `HasPolyRequestCost` (no
`SteadyAdversaryAdmissible`, no `AdversaryRequestCostBounded`, no `Environment.IsPPT`, no
`[AddCommGroup M]`, and no dyadic hypothesis; `#10521`). -/
theorem execCap_fot_of_cost {M : Type} [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM) {Q R : Type} (ctl : WordPort Q R)
    {S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT (helperOTIdealNetPort decM) ctl) (C : Finset (Fin 3))
    {Z : Environment 3 (OTInput M) (OTOutput M) Q R}
    (hcost : HasPolyRequestCost (helperOTPartyPort decM) ctl Z) :
    Computational.ExecCap (helperOTPartyPort decM) fotBoolBackPort ctl
      (fot M).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := helperOTPartyPort decM)).replyCapOn_of_cost C Z hcost,
    protocolCap_fot decM S C Z⟩

end Caps

/-! ### 2. `Profile.execCut` profiles, honest-helper emulation, and closed PPT laws -/

section Emulation

/-- `Computational.Profile.execCut`-hardened ideal target profile for `(HelperOT.fot M).toProtocol`
over `helperOTPartyPort decM`, `fotBoolBackPort`, and control port `ctl : WordPort Q R` (`#10521`).
Enforces full ideal-side `Computational.ExecCap` on every admitted test. -/
@[expose] def helperOTExecCutTarget {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM)
    {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply Q R :=
  Computational.Profile.execCut (helperOTPartyPort decM) fotBoolBackPort ctl (fot M).toProtocol

/-- Protocol- and simulator-independent honest-helper, execution-capped source profile over
`helperOTRealNetPort decM` and `ctl : WordPort Q R` (`#10521`). Adversaries satisfy plain
`Adversary.IsPPT` (neither `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`), and
tests enforce `(2 : Fin 3) ∉ C` together with `Computational.AdversaryCap`. -/
@[expose] def helperOTExecCutSource {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM)
    {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R :=
  ((Computational.Profile.all (helperOTRealNetPort decM)).andTester
    fun _ C _ => (2 : Fin 3) ∉ C).withAdversaryCap (helperOTPartyPort decM) ctl

/-- The dummy adversary is eligible under
`helperOTExecCutSource decM (helperOTRealNetPort decM)`. -/
theorem helperOTExecCutSource_eligible_dummy {M : Type} {encM : M ↪ List Bool}
    (decM : Decoder encM) :
    (helperOTExecCutSource decM (helperOTRealNetPort decM)).Eligible (helperOTRealNetPort decM)
      (dummyAdversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
        (RoutedNetR (OTOutput M) (HelperOTNetR M))) :=
  ⟨Adversary.isPPT_dummyAdversary 3 (helperOTRealNetPort decM), trivial⟩

/-- Every uniform strict-PPT environment is admitted by
`helperOTExecCutSource decM (helperOTRealNetPort decM)` against `dummyAdversary` whenever helper
`2` is honest (`(2 : Fin 3) ∉ C`), with no `[Finite M]` or `[AddCommGroup M]` requirement. -/
theorem helperOTExecCutSource_tests_dummy {M : Type} {encM : M ↪ List Bool}
    (decM : Decoder encM) {C : Finset (Fin 3)} (h2 : (2 : Fin 3) ∉ C)
    {Z : Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))}
    (hZ : Z.IsPPT (helperOTPartyPort decM) (helperOTRealNetPort decM)) :
    (helperOTExecCutSource decM (helperOTRealNetPort decM)).Tests
      (helperOTPartyPort decM) (helperOTRealNetPort decM)
      (dummyAdversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
        (RoutedNetR (OTOutput M) (HelperOTNetR M))) C Z := by
  refine ⟨hZ, ⟨trivial, h2⟩, Computational.ReplyCap.of_global Z C ?_⟩
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id, execSpec, protocolSpec,
    Computational.Profile.andTester, Computational.Profile.all] using
    Machine.isReplyBounded_id (n := 3)
      (WordInterface.exec (helperOTPartyPort decM) (helperOTRealNetPort decM))

variable {M : Type} [AddCommGroup M] [Fintype M] {encM : M ↪ List Bool}
  (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
include hdyad

/-- Intermediate fixed-group, honest-helper (`(2 : Fin 3) ∉ C`) step of `#1212` / `#10521` (not
uniform in `Fintype.card M`, `#5285`; not ITM UC [Canetti2020]): zero-error
`Computational.RuntimeBudget` dummy-adversary witness pairing `dummyAdversary` directly with
`helperOTSim M` into `helperOTExecCutTarget` for any reply-cap floor `minCap`. -/
theorem helperOT_execCut_dummy_concreteWitness_of_helperHonest (minCap : ℕ → ℕ) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (helperOTPartyPort decM) (helperOTRealNetPort decM)
        (helperOTExecCutSource decM (helperOTRealNetPort decM)) minCap)
      (Computational.ConcreteProfile.ofRuntime (helperOTPartyPort decM) (helperOTRealNetPort decM)
        (helperOTExecCutTarget decM (helperOTRealNetPort decM)) minCap)
      (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) (helperOTSim M)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨helperOTSim_isPPT_of_fixedFinite decM hdyad, trivial⟩
  carry _ _ C Z _ h :=
    let _ := finite_helperOTRealNetR M
    ⟨execCap_fot_of_finiteControl decM (helperOTRealNetPort decM) (helperOTSim M) C Z, h.2⟩
  bound _ _ C Z _ h := by
    rcases h with ⟨⟨⟨_, h2⟩, _⟩, _⟩
    simp only [Computational.sampled, eval_exec_helperOT_dummy_eq M C h2 Z,
      Game.advantage_self, le_rfl]

/-- Intermediate fixed-group, honest-helper (`(2 : Fin 3) ∉ C`) step of `#1212` / `#10521` (not
uniform in `Fintype.card M`, `#5285`; not ITM UC [Canetti2020]): zero-error
`Computational.RuntimeBudget` witness pairing any strict-PPT adversary `A` with
`compSim (helperOTSim M) A` into `helperOTExecCutTarget` over any control port `ctl` and any
reply-cap floor `minCap`. -/
theorem helperOT_execCut_concreteWitness_of_helperHonest {Q R : Type} (ctl : WordPort Q R)
    (minCap : ℕ → ℕ)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : (helperOTExecCutSource decM ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (helperOTPartyPort decM) ctl
        (helperOTExecCutSource decM ctl) minCap)
      (Computational.ConcreteProfile.ofRuntime (helperOTPartyPort decM) ctl
        (helperOTExecCutTarget decM ctl) minCap)
      (helperOTProtocol M) (fot M).toProtocol A (compSim (helperOTSim M) A)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_helperOTSim_of_fixedFinite decM hdyad ctl hA.1, trivial⟩
  carry _ _ C Z _ h :=
    ⟨⟨Computational.adversaryCap_compSim (helperOTSim_isReplyBounded decM) h.1.2,
      protocolCap_fot decM _ C Z⟩, h.2⟩
  bound _ _ C Z _ h := by
    rcases h with ⟨⟨⟨_, h2⟩, _⟩, _⟩
    simp only [Computational.sampled, exec_eq_exec_dummy (helperOTProtocol M) A, exec_compSim,
      eval_exec_helperOT_dummy_eq M C h2 (absorbAdversary C A Z), Game.advantage_self, le_rfl]

/-- Intermediate fixed-group, honest-helper (`(2 : Fin 3) ∉ C`) step of `#1212` / `#10521` (not
uniform in `Fintype.card M`, `#5285`; not ITM UC [Canetti2020]): zero-error
`Computational.RuntimeBudget` concrete emulation of `(HelperOT.fot M).toProtocol` by
`helperOTProtocol M` into `helperOTExecCutTarget` over any control port `ctl` and any reply-cap
floor `minCap`. -/
theorem helperOT_execCut_concreteEmulates_of_helperHonest {Q R : Type} (ctl : WordPort Q R)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (helperOTPartyPort decM) ctl
        (helperOTExecCutSource decM ctl) minCap)
      (Computational.ConcreteProfile.ofRuntime (helperOTPartyPort decM) ctl
        (helperOTExecCutTarget decM ctl) minCap)
      (helperOTProtocol M) (fot M).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, helperOT_execCut_concreteWitness_of_helperHonest decM hdyad ctl minCap hA⟩

/-- Intermediate fixed-group, honest-helper (`(2 : Fin 3) ∉ C`) step of `#1212` / `#10521` (not
uniform in `Fintype.card M`, `#5285`; not ITM UC [Canetti2020]): asymptotic `Profile.execCut`
dummy-adversary witness pairing `dummyAdversary` directly with `helperOTSim M`. -/
theorem helperOT_execCut_dummy_witness_of_helperHonest :
    Computational.Witness (helperOTPartyPort decM) (helperOTRealNetPort decM)
      (helperOTExecCutSource decM (helperOTRealNetPort decM))
      (helperOTExecCutTarget decM (helperOTRealNetPort decM))
      (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) (helperOTSim M) :=
  (helperOT_execCut_dummy_concreteWitness_of_helperHonest decM hdyad
    (fun _ => 0)).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate fixed-group, honest-helper (`(2 : Fin 3) ∉ C`) step of `#1212` / `#10521` (not
uniform in `Fintype.card M`, `#5285`; not ITM UC [Canetti2020]): asymptotic `Profile.execCut`
witness pairing any strict-PPT adversary `A` with `compSim (helperOTSim M) A` over any control port
`ctl`. -/
theorem helperOT_execCut_witness_of_helperHonest {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : (helperOTExecCutSource decM ctl).Eligible ctl A) :
    Computational.Witness (helperOTPartyPort decM) ctl
      (helperOTExecCutSource decM ctl) (helperOTExecCutTarget decM ctl)
      (helperOTProtocol M) (fot M).toProtocol A (compSim (helperOTSim M) A) :=
  (helperOT_execCut_concreteWitness_of_helperHonest decM hdyad ctl (fun _ => 0)
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate fixed-group, honest-helper (`(2 : Fin 3) ∉ C`) step of `#1212` / `#10521` (not
uniform in `Fintype.card M`, `#5285`; not unrestricted `Computational.Realizes` or
`Computational.BoundedEmulation`, which fail at `C = {2}`; not ITM UC [Canetti2020]): asymptotic
`Computational.EmulatesOn` of `(HelperOT.fot M).toProtocol` by `helperOTProtocol M` from
`helperOTExecCutSource decM ctl` into `helperOTExecCutTarget decM ctl`. -/
theorem helperOT_execCut_emulatesOn_of_helperHonest {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn (helperOTPartyPort decM) ctl
      (helperOTExecCutSource decM ctl) (helperOTExecCutTarget decM ctl)
      (helperOTProtocol M) (fot M).toProtocol :=
  (helperOT_execCut_concreteEmulates_of_helperHonest decM hdyad ctl
    (fun _ => 0)).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

/-- Closed uniform strict-PPT output law in `(1^κ, z)` for the untruncated ideal execution of
`(HelperOT.fot M).toProtocol` with `helperOTSim M`, for every `C : Finset (Fin 3)` (including
`2 ∈ C`) and every strict-PPT environment `Z` (fixed dyadic `M`, `#10521`, `#5285`). -/
theorem isPPT_ideal_exec_helperOT_dummy (C : Finset (Fin 3))
    {Z : Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))}
    (hZ : Z.IsPPT (helperOTPartyPort decM) (helperOTRealNetPort decM)) :
    IsPPT encBool fun κ z => exec (fot M).toProtocol (helperOTSim M) C Z κ z :=
  isPPT_exec (WordPort.computable_partyIndex (helperOTInputPort decM))
    (fot_isPPT decM).toProtocol (fot_isReplyBounded decM)
    (helperOTSim_isPPT_of_fixedFinite decM hdyad) (helperOTSim_isReplyBounded decM) hZ C

/-- Closed uniform strict-PPT output law in `(1^κ, z)` for the untruncated ideal execution of
`(HelperOT.fot M).toProtocol` with `compSim (helperOTSim M) A` under `Computational.AdversaryCap`,
for every `C : Finset (Fin 3)` (including `2 ∈ C`; no `SteadyAdversaryAdmissible` or
`AdversaryRequestCostBounded`; fixed dyadic `M`, `#10521`, `#5285`). -/
theorem isPPT_ideal_exec_helperOT_execCut {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : A.IsPPT (helperOTRealNetPort decM) ctl) (C : Finset (Fin 3))
    {Z : Environment 3 (OTInput M) (OTOutput M) Q R}
    (hZ : Z.IsPPT (helperOTPartyPort decM) ctl)
    (hcap : Computational.AdversaryCap (helperOTPartyPort decM) (helperOTRealNetPort decM)
      ctl A C Z) :
    IsPPT encBool fun κ z => exec (fot M).toProtocol (compSim (helperOTSim M) A) C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (helperOTInputPort decM))
    (fot_isPPT decM).toProtocol
    (isPPT_compSim_helperOTSim_of_fixedFinite decM hdyad ctl hA) hZ C
    (Computational.adversaryCap_compSim (helperOTSim_isReplyBounded decM) hcap)
    (protocolCap_fot decM _ C Z)

/-- Closed uniform strict-PPT output law in `(1^κ, z)` for the untruncated real execution of
`helperOTProtocol M` with `A` under `Computational.AdversaryCap`, for every `C : Finset (Fin 3)`
(including `2 ∈ C`; no `SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded`; fixed dyadic
`M`, `#10521`, `#5285`). -/
theorem isPPT_real_exec_helperOT_execCut {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : A.IsPPT (helperOTRealNetPort decM) ctl) (C : Finset (Fin 3))
    {Z : Environment 3 (OTInput M) (OTOutput M) Q R}
    (hZ : Z.IsPPT (helperOTPartyPort decM) ctl)
    (hcap : Computational.AdversaryCap (helperOTPartyPort decM) (helperOTRealNetPort decM)
      ctl A C Z) :
    IsPPT encBool fun κ z => exec (helperOTProtocol M) A C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (helperOTInputPort decM))
    (helperOTProtocol_isPPT_of_fixedFinite decM hdyad) hA hZ C hcap
    (protocolCap_helperOTProtocol decM A C Z)

/-! ### 3. Single-session `UC.compose` transfer into `Profile.execCut` -/

/-- Zero-error `Computational.RuntimeBudget` single-session `UC.compose` witness replacing
`helperOTProtocol M` by `(HelperOT.fot M).toProtocol` inside any globally reply-bounded outer
hybrid protocol `ρ` into `Computational.Profile.execCut`, for honest-helper corruptions
`(2 : Fin 3) ∉ C`, any strict-PPT outer adversary `A`, and any reply-cap floor `minCap` (requires
neither `ρ.IsPPT`, outer party-index extraction, `SteadyAdversaryAdmissible`, nor
`AdversaryRequestCostBounded`; fixed dyadic `M`, `#1212`, `#10521`, `#5285`). -/
theorem helperOT_compose_execCut_concreteWitness_of_helperHonest
    {In Out NetQ NetR Q R : Type}
    (party : WordPort (Fin 3 × In) (Option Out)) (raw : WordPort NetQ NetR) (ctl : WordPort Q R)
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M))
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (helperOTPartyPort decM))
      (WordInterface.protocol party raw))
    (minCap : ℕ → ℕ)
    {A : ExecAdversary 3 In Out
      (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M)) Q R}
    (hA : A.IsPPT (Computational.outerNetPort party raw (helperOTPartyPort decM)
      (helperOTNetPort decM)) ctl) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime party ctl
        (((Computational.Profile.all (Computational.outerNetPort party raw
          (helperOTPartyPort decM) (helperOTNetPort decM))).andTester
            fun _ C _ => (2 : Fin 3) ∉ C).withAdversaryCap party ctl) minCap)
      (Computational.ConcreteProfile.ofRuntime party ctl
        (Computational.Profile.execCut party (WordPort.sum raw (helperOTIdealNetPort decM)) ctl
          (compose ρ (fot M).toProtocol)) minCap)
      (compose ρ (helperOTProtocol M)) (compose ρ (fot M).toProtocol)
      A (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (helperOTSim M)) A)
      (fun _ b => b) (fun _ _ => 0) where
  eligible :=
    ⟨isPPT_compSim_hybridSim_helperOTSim_of_fixedFinite decM hdyad party raw ctl hA, trivial⟩
  carry _ _ C Z _ h :=
    ⟨⟨Computational.adversaryCap_compSim
        ((helperOTSim_isReplyBounded decM).hybridSim party raw) h.1.2,
      Computational.ReplyCap.of_global _ C
        ((hρR.hybridWrap (nq := helperOTIdealNetPort decM)).comp
          (fot_isReplyBounded decM).routeCorrupt).routeCorrupt⟩, h.2⟩
  bound κ _ C Z draw h := by
    rcases h with ⟨⟨⟨_, h2⟩, _⟩, _⟩
    rw [Computational.real_endpoint, Computational.ideal_endpoint]
    simp only [Computational.sampled, eval_exec_helperOT_dummy_eq M C h2
      (Computational.innerTester ρ C A Z), Game.advantage_self, le_rfl]

/-- Zero-error `Computational.RuntimeBudget` single-session `UC.compose` emulation replacing
`helperOTProtocol M` by `(HelperOT.fot M).toProtocol` inside any globally reply-bounded outer
hybrid protocol `ρ` into `Computational.Profile.execCut` under `(2 : Fin 3) ∉ C` (fixed dyadic
`M`, `#1212`, `#10521`, `#5285`). -/
theorem helperOT_compose_execCut_concreteEmulates_of_helperHonest
    {In Out NetQ NetR Q R : Type}
    (party : WordPort (Fin 3 × In) (Option Out)) (raw : WordPort NetQ NetR) (ctl : WordPort Q R)
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M))
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (helperOTPartyPort decM))
      (WordInterface.protocol party raw))
    (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime party ctl
        (((Computational.Profile.all (Computational.outerNetPort party raw
          (helperOTPartyPort decM) (helperOTNetPort decM))).andTester
            fun _ C _ => (2 : Fin 3) ∉ C).withAdversaryCap party ctl) minCap)
      (Computational.ConcreteProfile.ofRuntime party ctl
        (Computational.Profile.execCut party (WordPort.sum raw (helperOTIdealNetPort decM)) ctl
          (compose ρ (fot M).toProtocol)) minCap)
      (compose ρ (helperOTProtocol M)) (compose ρ (fot M).toProtocol)
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, helperOT_compose_execCut_concreteWitness_of_helperHonest
    decM hdyad party raw ctl ρ hρR minCap hA.1⟩

/-- Asymptotic single-session `UC.compose` emulation replacing `helperOTProtocol M` by
`(HelperOT.fot M).toProtocol` inside any globally reply-bounded outer hybrid protocol `ρ` into
`Computational.Profile.execCut` under `(2 : Fin 3) ∉ C` (fixed dyadic `M`, `#1212`, `#10521`,
`#5285`). -/
theorem helperOT_compose_execCut_emulatesOn_of_helperHonest
    {In Out NetQ NetR Q R : Type}
    (party : WordPort (Fin 3 × In) (Option Out)) (raw : WordPort NetQ NetR) (ctl : WordPort Q R)
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M))
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (helperOTPartyPort decM))
      (WordInterface.protocol party raw)) :
    Computational.EmulatesOn party ctl
      (((Computational.Profile.all (Computational.outerNetPort party raw
        (helperOTPartyPort decM) (helperOTNetPort decM))).andTester
          fun _ C _ => (2 : Fin 3) ∉ C).withAdversaryCap party ctl)
      (Computational.Profile.execCut party (WordPort.sum raw (helperOTIdealNetPort decM)) ctl
        (compose ρ (fot M).toProtocol))
      (compose ρ (helperOTProtocol M)) (compose ρ (fot M).toProtocol) :=
  (helperOT_compose_execCut_concreteEmulates_of_helperHonest decM hdyad party raw ctl ρ hρR
    (fun _ => 0)).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

end Emulation

/-! ### 4. Dyadic-free corrupted-helper (`C = {2}`) `1 / 2` refutations -/

section CorruptHelperSeparation

private theorem corruptHelperEnv_eq {M : Type} [AddCommGroup M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (b : Bool) (κ : ℕ) (z : List Bool) :
    corruptHelperEnv M b κ z =
      (ProbOracleComp.query (.inl (0, .send ⟨0, 0⟩)) >>= fun _ =>
        ProbOracleComp.query (.inl (1, .choose b)) >>= fun _ =>
          ProbOracleComp.query (.inr (.inr (.corruptH2S ⟨0, 0⟩))) >>= fun _ =>
            ProbOracleComp.query (.inr (.inr (.corruptH2R ⟨false, 0⟩))) >>= fun _ =>
              ProbOracleComp.query (.inr (.inr .deliverR2S)) >>= fun r =>
                pure (decide ((helperOTRealNetPort decM).reply r =
                  (helperOTRealNetPort decM).reply (.inr (.bitMsg (some true)))))) := by
  dsimp only [corruptHelperEnv, corruptHelperTail, queryParty, queryNet, liftNet,
    Machine.liftRightProgram, ProbOracleComp.query]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext r
  have hinj := (helperOTRealNetPort decM).reply.injective.eq_iff
    (a := r) (b := .inr (.bitMsg (some true)))
  rcases r with _ | (_ | _ | _ | (_ | (_ | _)) | _) <;>
    simp [OracleComp.interpret_pure, hinj]

/-- `corruptHelperEnv M b` is uniform strict PPT over
`(helperOTPartyPort decM, helperOTRealNetPort decM)` for every additive commutative group `M` (no
`[Finite M]`, `[Fintype M]`, `[DecidableEq M]`, or dyadic hypothesis). -/
theorem corruptHelperEnv_isPPT {M : Type} [AddCommGroup M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (b : Bool) :
    (corruptHelperEnv M b).IsPPT (helperOTPartyPort decM) (helperOTRealNetPort decM) := by
  let iE := WordInterface.exec (helperOTPartyPort decM) (helperOTRealNetPort decM)
  let tgtW := (helperOTRealNetPort decM).reply (.inr (.bitMsg (some true)))
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hpost : ComputableInPolyTime (fun p : EnvParam × List Bool => decide (p.2 = tgtW))
      (encProd encEnvParam encBits) encBool :=
    (ComputableInPolyTime.snd encEnvParam encBits).decide_eq' (.const tgtW)
  let Q := (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)
  have hign (q : Q) {k : EnvParam → ProbOracleComp _ Bool}
      (hk : IsOraclePPTOn encEnvParam encBool fun e =>
        ProbOracleComp.lowerWith iE e.replyBound (k e)) :
      IsOraclePPTOn encEnvParam encBool fun e =>
        ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query q >>= fun _ => k e) :=
    iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => q) (.const _) (.const _) hlim hk
  have hlast := iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inr (.inr .deliverR2S) : Q))
    (k := fun _ w => pure (decide (w = tgtW))) (.const _) (.const _) hlim
    (iE.isOraclePPTOn_lowerWith_pure
      (lim := fun p : EnvParam × List Bool => p.1.replyBound) hpost)
  have hstep := hign (.inl (0, .send ⟨0, 0⟩)) (hign (.inl (1, .choose b))
    (hign (.inr (.inr (.corruptH2S ⟨0, 0⟩)))
      (hign (.inr (.inr (.corruptH2R ⟨false, 0⟩))) hlast)))
  exact hstep.congr fun e _ _ _ =>
    congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE e.replyBound m) _)
      (corruptHelperEnv_eq decM b e.secParam e.aux).symm

/-- `corruptHelperEnv M b` satisfies a constant `HasPolyRequestCost` bound over
`(helperOTPartyPort decM, helperOTRealNetPort decM)` for every additive commutative group `M` (no
`[Finite M]`, `[Fintype M]`, or dyadic hypothesis). -/
theorem corruptHelperEnv_hasPolyRequestCost {M : Type} [AddCommGroup M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (b : Bool) :
    HasPolyRequestCost (helperOTPartyPort decM) (helperOTRealNetPort decM)
      (corruptHelperEnv M b) := by
  let iE := WordInterface.exec (helperOTPartyPort decM) (helperOTRealNetPort decM)
  let c := iE.requestCost (.inr (.inl (0, .send ⟨0, 0⟩))) +
    (iE.requestCost (.inr (.inl (1, .choose b))) +
      (iE.requestCost (.inr (.inr (.inr (.corruptH2S ⟨0, 0⟩)))) +
        (iE.requestCost (.inr (.inr (.inr (.corruptH2R ⟨false, 0⟩)))) +
          (iE.requestCost (.inr (.inr (.inr .deliverR2S))) + 0))))
  refine ⟨fun _ => c, .const c, fun κ z => ?_⟩
  rw [corruptHelperEnv_eq decM b κ z]
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem not_both_sampled_adv_le {M : Type} [AddCommGroup M] [Fintype M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) {δ : ℝ≥0} (hδ : δ < 1 / 2)
    (hadv : ∀ b : Bool,
      Game.advantage
        (Computational.sampled (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {2}
          (corruptHelperEnv M b)) (fun _ => pure []) κ)
        (Computational.sampled (exec (fot M).toProtocol S {2}
          (corruptHelperEnv M b)) (fun _ => pure []) κ) ≤ δ) : False :=
  not_indistinguishableWithin_corruptHelper_of_within M S κ () []
    (Within := fun κ' _ test => κ' = κ ∧ test.corrupted = {2} ∧ test.aux = [] ∧
      ∃ b : Bool, test.env = corruptHelperEnv M b)
    (ε := fun _ _ => δ) (fun b => ⟨rfl, rfl, rfl, b, rfl⟩) hδ
    fun _ _ test ⟨hκ, hC, haux, b, henv⟩ => by
      subst hκ
      simpa only [ucDummyGame, ucGame, hC, haux, henv, Computational.sampled,
        ProbComp.eval_pure, PMF.pure_bind] using hadv b

/-- Concrete corrupted-helper (`C = {2}`) `1 / 2` refutation of `Computational.ConcreteEmulates`
over `Computational.RuntimeBudget`: for every polynomially bounded reply-cap floor `minCap`, there
is a single polynomial `RuntimeBudget` schedule `budget` along which `helperOTProtocol M` cannot
concretely emulate `(HelperOT.fot M).toProtocol` with error `< 1 / 2` into **any** target
`Computational.ConcreteProfile`, even from `Computational.Profile.execCut` strengthened with
`HasPolyRequestCost` (dyadic-free; lifts `not_indistinguishableWithin_corruptHelper_of_within`). -/
theorem exists_budget_not_helperOT_concreteEmulates {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM)
    (minCap : ℕ → ℕ) (hcap : PolynomiallyBounded minCap) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ {Res : Type*}
        (tgt : Computational.ConcreteProfile 3 (OTInput M) (OTOutput M)
          OTBackdoor OTBackdoorReply
          (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
          (RoutedNetR (OTOutput M) (HelperOTNetR M)) Res)
        (Φ : ℕ → Computational.RuntimeBudget → Res)
        (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ),
        ε κ (budget κ) < 1 / 2 →
        ¬ Computational.ConcreteEmulates
            (Computational.ConcreteProfile.ofRuntime (helperOTPartyPort decM)
              (helperOTRealNetPort decM)
              ((Computational.Profile.execCut (helperOTPartyPort decM) (helperOTNetPort decM)
                (helperOTRealNetPort decM) (helperOTProtocol M)).andTester fun _ _ Z =>
                  HasPolyRequestCost (helperOTPartyPort decM) (helperOTRealNetPort decM) Z)
              minCap)
            tgt (helperOTProtocol M) (fot M).toProtocol Φ ε := by
  let _ := finite_helperOTRealNetR M
  have hdraw : IsPPTOn encUnary encBits (fun _ => pure []) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨b₀, hp₀, hm₀, hr₀⟩ := Computational.exists_polyRuntimeSchedule
    (corruptHelperEnv_isPPT decM false) hdraw minCap hcap
  obtain ⟨b₁, hp₁, hm₁, hr₁⟩ := Computational.exists_polyRuntimeSchedule
    (corruptHelperEnv_isPPT decM true) hdraw minCap hcap
  let budget : ℕ → Computational.RuntimeBudget := fun κ =>
    { env := ⟨max (b₀ κ).env.tapes (b₁ κ).env.tapes,
        max (b₀ κ).env.states (b₁ κ).env.states,
        (b₀ κ).env.steps + (b₁ κ).env.steps⟩
      sampler := (b₀ κ).sampler
      replyCap := minCap κ
      auxLen := 0 }
  have hpoly : Computational.RuntimeBudget.IsPolynomial budget :=
    ⟨⟨fun κ => by simp only [budget, hp₀.env_poly.tapes_const κ, hp₁.env_poly.tapes_const κ],
      fun κ => by simp only [budget, hp₀.env_poly.states_const κ, hp₁.env_poly.states_const κ],
      hp₀.env_poly.steps_poly.add hp₁.env_poly.steps_poly⟩,
      hp₀.sampler_poly, hcap, .const 0⟩
  have haux (κ : ℕ) : Computational.WithinAuxLen κ 0 (fun _ => pure []) := fun z hz => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    simp [hz]
  have hrt (b : Bool) (κ : ℕ) : Computational.WithinRuntime (helperOTPartyPort decM)
      (helperOTRealNetPort decM) κ (budget κ) (corruptHelperEnv M b) (fun _ => pure []) := by
    cases b
    · obtain ⟨T, k, Ctrl, hfin, tm, hk, hst, hT, hrun⟩ := (hr₀ κ).1
      exact ⟨⟨T, k, Ctrl, hfin, tm, hk.trans (le_max_left _ _), hst.trans (le_max_left _ _),
        fun rc hrc z hz => (hT rc (hrc.trans (hm₀ κ)) z (hz.trans (Nat.zero_le _))).trans
          (Nat.le_add_right _ _), hrun⟩, (hr₀ κ).2.1, haux κ⟩
    · obtain ⟨T, k, Ctrl, hfin, tm, hk, hst, hT, hrun⟩ := (hr₁ κ).1
      exact ⟨⟨T, k, Ctrl, hfin, tm, hk.trans (le_max_right _ _), hst.trans (le_max_right _ _),
        fun rc hrc z hz => (hT rc (hrc.trans (hm₁ κ)) z (hz.trans (Nat.zero_le _))).trans
          (Nat.le_add_left _ _), hrun⟩, (hr₀ κ).2.1, haux κ⟩
  refine ⟨budget, hpoly, fun _ _ _ κ hlt hem => ?_⟩
  obtain ⟨S, w⟩ := hem (dummyAdversary 3 _ _)
    ⟨Adversary.isPPT_dummyAdversary 3 (helperOTRealNetPort decM), trivial⟩
  exact not_both_sampled_adv_le S κ hlt fun b =>
    w.bound κ (budget κ) {2} (corruptHelperEnv M b) (fun _ => pure [])
      ⟨⟨execCap_helperOTProtocol_of_finiteControl decM (helperOTRealNetPort decM) _ {2} _,
        corruptHelperEnv_hasPolyRequestCost decM b⟩, le_rfl, hrt b κ⟩

/-- Asymptotic corrupted-helper (`C = {2}`) refutation of `Computational.EmulatesOn`: for **every**
target profile `tgt` (including `helperOTExecCutTarget` and `Computational.Profile.all`),
`helperOTProtocol M` does not emulate `(HelperOT.fot M).toProtocol` once `C = {2}` is admitted,
even from `Computational.Profile.execCut` strengthened with `HasPolyRequestCost` (dyadic-free). -/
theorem not_helperOT_emulatesOn {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM)
    (tgt : Computational.Profile 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))) :
    ¬ Computational.EmulatesOn (helperOTPartyPort decM) (helperOTRealNetPort decM)
        ((Computational.Profile.execCut (helperOTPartyPort decM) (helperOTNetPort decM)
          (helperOTRealNetPort decM) (helperOTProtocol M)).andTester fun _ _ Z =>
            HasPolyRequestCost (helperOTPartyPort decM) (helperOTRealNetPort decM) Z)
        tgt (helperOTProtocol M) (fot M).toProtocol := by
  let _ := finite_helperOTRealNetR M
  intro hem
  obtain ⟨S, w⟩ := hem (dummyAdversary 3 _ _)
    ⟨Adversary.isPPT_dummyAdversary 3 (helperOTRealNetPort decM), trivial⟩
  have hdraw : IsPPTOn encUnary encBits (fun _ => pure []) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hev (b : Bool) : ∀ᶠ κ in Filter.atTop,
      Game.advantage
        (Computational.sampled (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {2}
          (corruptHelperEnv M b)) (fun _ => pure []) κ)
        (Computational.sampled (exec (fot M).toProtocol S {2}
          (corruptHelperEnv M b)) (fun _ => pure []) κ) < 1 / 4 := by
    have hneg := w.close {2} (corruptHelperEnv M b)
      ⟨corruptHelperEnv_isPPT decM b,
        execCap_helperOTProtocol_of_finiteControl decM (helperOTRealNetPort decM) _ {2} _,
        corruptHelperEnv_hasPolyRequestCost decM b⟩ (fun _ => pure []) hdraw 0
    simpa only [pow_zero, one_mul] using
      hneg.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 4)
  obtain ⟨κ, h0, h1⟩ := ((hev false).and (hev true)).exists
  exact not_both_sampled_adv_le S κ (δ := 1 / 4) (by norm_num) fun b => by
    cases b
    · exact h0.le
    · exact h1.le

/-- `helperOTProtocol M` does not satisfy `Computational.BoundedEmulation` of
`(HelperOT.fot M).toProtocol` at control port `helperOTRealNetPort decM` for any backdoor port
`back`, because `Computational.BoundedEmulation` admits `C = {2}` (dyadic-free). -/
theorem not_helperOT_boundedEmulation {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (back : WordPort OTBackdoor OTBackdoorReply) :
    ¬ Computational.BoundedEmulation (helperOTPartyPort decM) (helperOTRealNetPort decM)
        (helperOTNetPort decM) back (helperOTProtocol M) (fot M).toProtocol := fun h =>
  not_helperOT_emulatesOn decM _ <|
    h.emulates.mono (fun _ hA => hA) (fun _ hS => hS)
      (fun _ _ _ _ hZ => ⟨hZ.1, hZ.2.1⟩) (fun _ _ _ _ _ _ _ hT => hT)

/-- `helperOTProtocol M` does not satisfy unrestricted `Computational.Realizes` for
`HelperOT.fot M` at control port `helperOTRealNetPort decM` for any backdoor port `back`, because
`Computational.Realizes` admits `C = {2}` (dyadic-free). -/
theorem not_helperOT_realizes_comp {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (back : WordPort OTBackdoor OTBackdoorReply) :
    ¬ Computational.Realizes (helperOTProtocol M) (fot M)
        (helperOTPartyPort decM) (helperOTRealNetPort decM) (helperOTNetPort decM) back := fun h =>
  not_helperOT_emulatesOn decM _ <|
    (Computational.Realizes.iff_emulatesOn.mp h).2.mono
      (fun _ hA => hA) (fun _ hS => hS)
      (fun _ _ _ _ hZ => ⟨hZ.1, trivial⟩) (fun _ _ _ _ _ _ _ hT => hT)

end CorruptHelperSeparation

end Cslib.Crypto.Protocols.UC.HelperOT

end
