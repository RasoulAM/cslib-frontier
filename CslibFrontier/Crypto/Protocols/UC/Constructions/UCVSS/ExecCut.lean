/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Realization
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.ExecCut.Internal.NetCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped (`Profile.execCut`) Target Hardening for Feldman VSS

This module adds uniform strict-PPT certificates, polynomial reachable reply caps
(`Computational.ProtocolCap` and `Computational.ExecCap`), exact `0`-error
`Computational.Profile.execCut`-hardened concrete and asymptotic emulation of `fvssCommitted` by
the `(fsmt, fbc)`-hybrid Feldman VSS protocol `vssProtocol`, and the lifted `1 / 2` separation
against `fvssHiding` (`#10521`, `#8377`), over the binary word ports in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Ports.lean` (re-exported here).

It builds directly on `UCVSS.Protocol`, `UCVSS.Realize` (`vssSim`, `vssSim_isBounded`,
`eval_exec_vssProtocol_eq_ideal`), and `UCVSS.Concrete` (`commitLeakEnv`,
`advantage_vssProtocol_fvssHiding_commitLeakTest`), reusing `Computational.Profile.execCut`,
`Computational.Profile.andTester`, `Computational.adversaryCap_compSim_of_inv`,
`isPPT_exec_of_cost`, `SteadyAdversaryAdmissible.of_decoder`, and
`SteadyAdversaryAdmissible.isPPT_compSim` without duplicating `vssProtocol` or `vssSim`. Shared
`VSSNetState` encoding, channel-length bounds, and branch dispatchers live in the privately
imported `CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/ExecCut/Internal/NetCodec.lean`.

## Scope and model boundary

Every statement lives in this library's fixed-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model (`#6043`, `#11047`, `#5293`), with zero
computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Fixed-instance parameters (`#5285`).** `(n, dealer, F, G, params, g, codec)` are fixed rather
  than `κ`-indexed, and `shareDom codec _κ w = (codec.dec w).isSome` ignores `κ`. Assuming
  `[Fintype F]` and `[Finite G]`, the strict-PPT certificates are uniform in
  `(κ, replyBound, C, req, state)` and in the arbitrary-length `List Bool` words on the `fsmt`
  share channels (given polynomial-time `codec.dec`), while finite algebraic and broadcast tables
  use `ComputableInPolyTime.of_finite` and `IsOraclePPTOn.finite_cases`. No uniformity in `n`,
  `|F|`, or `|G|` is claimed.
* **Exact dyadic sampling (`∃ k, Fintype.card F ^ params.threshold = 2 ^ k`).** Both `vssProtocol`
  and `vssSim` draw uniformly from a set of size `Fintype.card F ^ params.threshold` (or `1` when
  `ctx.T = ∅`). Because closed fair-coin `Turing.MultiTapePTM` runs only produce dyadic output
  probabilities (`Turing.MultiTapePTM.eval_runClosed_apply_ne_inv`), exact `vssProtocol.IsPPT` and
  `vssSim.IsPPT` require `∃ k, Fintype.card F ^ params.threshold = 2 ^ k` (i.e.,
  `params.threshold = 0` or `F` of characteristic `2`, such as 𝔽₄). Odd-prime fields with
  `params.threshold ≥ 1` require an approximate modular-sampling variant outside this module.
  `fvss_isPPT` and all `fvss` reply caps (without `[Finite L]`),
  `adversaryRequestCostBounded_vssSim`, `protocolCap_vssProtocol_of_cost`, and
  `execCap_vssProtocol_of_cost` (all three without `[Finite G]`), the remaining
  `ProtocolCap`/`ExecCap` bounds (with `[Finite G]`), and the `fvssHiding` separations
  (`commitLeakEnv_isPPT` without `[Finite F]` or `[Finite G]`, separations without `[Finite G]`)
  hold for arbitrary finite `F` (and `G` where required) without the dyadic hypothesis and without
  polynomial-time `codec.dec`.
* **Threshold corruption (`Computational.Realizes` / `BoundedEmulation` not claimed).** Both
  `Computational.Realizes` and `Computational.BoundedEmulation` quantify over all
  `C : Finset (Fin n)`, including `Finset.univ`. `eval_exec_vssProtocol_eq_ideal` holds under
  `VSSCorruptAdmissible dealer params.threshold C`
  (`(dealer ∉ C → C.card ≤ t) ∧ (dealer ∈ C → t + C.card < n)`), which excludes `Finset.univ` and
  over-threshold coalitions. Accordingly, `vssExecCutSource` restricts admitted tests to
  `VSSCorruptAdmissible` via `Computational.Profile.andTester`, yielding `ConcreteWitness`,
  `ConcreteEmulates`, `Witness`, and `EmulatesOn` into `vssExecCutTarget` (`Profile.execCut`).
  Conversely, because `C = ∅` is always admissible, the `fvssHiding` separation refutes both
  `Computational.EmulatesOn` (for every target profile, including `Profile.execCut`) and
  unrestricted `Computational.Realizes`.
* **Adversary and environment restrictions (`#5293`, `#10521`).** Unreachable `VSSSimState` values
  may store arbitrarily long `List Bool` messages in `shareChan`, so `vssSim` is not globally
  `Machine.IsReplyBounded`. Thus `vssExecCutSource` requires `SteadyAdversaryAdmissible` to
  certify `(compSim vssSim A).IsPPT`, and `HasPolyRequestCost` on environments to exclude
  untruncated echo-doubling on unbounded control ports. By contrast, `execCap_vssProtocol_of_cost`,
  `execCap_fvssCommitted_compSim_vssSim_of_cost`, `isPPT_ideal_exec_vss_execCut`, and
  `isPPT_real_exec_vss_execCut` require only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (no
  `SteadyAdversaryAdmissible`), and hold for all `C : Finset (Fin n)` without `g ≠ 0`. When
  `codec.dec` accepts only words of length `≤ B`, `protocolCap_vssProtocol_of_dec_bound` holds
  unconditionally for all `A`, `C`, and `Z`. `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers.
* **Leakage and early-open caveat of `fvssCommitted` (`#11047`).** `fvssCommitted` leaks `s • g`
  during dealing (uniquely determining `s` when `g ≠ 0`, in constant time for fixed finite `F, G`)
  and unlocks `openedSecret` on the first single honest `.openReq` after `.deliverDeal` (tight
  during dealing and at `C.card = params.threshold`, weaker when `C.card < params.threshold`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.VSSCorruptAdmissible`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssExecCutSource`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssExecCutTarget`: threshold predicate, source profile, and
  `Computational.Profile.execCut` ideal target profile for `fvssCommitted`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.vssExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.UCVSS.fvss_isPPT`,
  `Cslib.Crypto.Protocols.UC.UCVSS.fvss_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.UCVSS.protocolCap_fvss`,
  `Cslib.Crypto.Protocols.UC.UCVSS.execCap_fvss_of_cost`: dummy eligibility, ideal `fvss` strict-PPT
  certificate, and `fvss` reply caps (covering `fvssCommitted` and `fvssHiding`).
* `Cslib.Crypto.Protocols.UC.UCVSS.adversaryRequestCostBounded_vssSim`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssSim_steadyAdversaryAdmissible`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_isPPT`: request-cost bound and strict-PPT
  certificates for `vssSim` and `vssProtocol`.
* `Cslib.Crypto.Protocols.UC.UCVSS.protocolCap_vssProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.UCVSS.execCap_vssProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.UCVSS.protocolCap_vssProtocol_of_dec_bound`,
  `Cslib.Crypto.Protocols.UC.UCVSS.execCap_fvssCommitted_vssSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.UCVSS.execCap_fvssCommitted_compSim_vssSim_of_cost`: dyadic-free
  `ProtocolCap` and `ExecCap` bounds (generalizing `Computational.execCap_of_cost` by dropping
  `hdyad` and `hdec`, and dropping `[Finite G]` on `protocolCap_vssProtocol_of_cost` and
  `execCap_vssProtocol_of_cost`).
* `Cslib.Crypto.Protocols.UC.UCVSS.isPPT_ideal_exec_vss_dummy_execCut`,
  `Cslib.Crypto.Protocols.UC.UCVSS.isPPT_ideal_exec_vss_execCut`,
  `Cslib.Crypto.Protocols.UC.UCVSS.isPPT_real_exec_vss_execCut`: uniform closed strict-PPT output
  laws for untruncated executions (via `isPPT_exec_of_cost`).
* `Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_emulatesOn`: exact `0`-error concrete
  (`RuntimeBudget`) and asymptotic emulation of `fvssCommitted` into `vssExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv_hasPolyRequestCost`,
  `Cslib.Crypto.Protocols.UC.UCVSS.exists_budget_not_vssProtocol_concreteEmulates_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_emulatesOn_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_realizes_fvssHiding_comp`: lifted `1 / 2`
  concrete and asymptotic separation against `fvssHiding`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and dummy-adversary
  framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Lemma 22.1, Corollary 22.2 (pp. 928–929) and Section 22.5.2
  (pp. 977–978).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.UCVSS.Internal Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.Protocols.UC.UCVSS.Internal NNReal

/-! ### 1. Threshold predicate and `Profile.execCut` profiles -/

/-- Exact static-corruption admissibility predicate for `eval_exec_vssProtocol_eq_ideal`: at most
`t` corrupted parties when `dealer ∉ C`, and `t + C.card < n` when `dealer ∈ C`. -/
@[expose] def VSSCorruptAdmissible {n : ℕ} (dealer : Fin n) (t : ℕ) (C : Finset (Fin n)) : Prop :=
  (dealer ∉ C → C.card ≤ t) ∧ (dealer ∈ C → t + C.card < n)

/-- Simulator-independent source profile for `vssProtocol` (`#10521`, `#5293`): requires
`SteadyAdversaryAdmissible`, `HasPolyRequestCost`, and `VSSCorruptAdmissible dealer t C` (via
`Computational.Profile.andTester`). -/
@[expose] def vssExecCutSource (n : ℕ) [NeZero n] (dealer : Fin n) (t : ℕ)
    {F G : Type} {encF : F ↪ List Bool} {encG : G ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G t) (VSSFullNetR n F G t) Q R :=
  Computational.Profile.andTester
    { network := vssRealNetPort n t decF decG
      adversary := SteadyAdversaryAdmissible (vssRealNetPort n t decF decG) control
      tester := fun _ _ Z => HasPolyRequestCost (vssPartyPort n decF) control Z }
    (fun _ C _ => VSSCorruptAdmissible dealer t C)

/-- `Computational.Profile.execCut`-hardened ideal target profile for
`(fvssCommitted n dealer F G g).toProtocol` (`#10521`). -/
@[expose] def vssExecCutTarget (n : ℕ) [NeZero n] (dealer : Fin n)
    {F G : Type} [SMul F G] (g : G) {encF : F ↪ List Bool} {encG : G ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (VSSInput F) (VSSOutput F)
      (VSSBackQ n F) (VSSBackR n F G) Q R :=
  Computational.Profile.execCut (vssPartyPort n decF) (vssBackPort n decF decG) control
    (fvssCommitted n dealer F G g).toProtocol

/-- `dummyAdversary` is eligible in `vssExecCutSource` at `vssRealNetPort`. -/
theorem vssExecCutSource_eligible_dummy (n : ℕ) [NeZero n] (dealer : Fin n) (t : ℕ)
    {F G : Type} {encF : F ↪ List Bool} {encG : G ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) :
    (vssExecCutSource n dealer t decF decG (vssRealNetPort n t decF decG)).Eligible
      (vssRealNetPort n t decF decG) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### 2. Ideal `fvss` strict-PPT certificate and reply caps -/

section IdealPPT

/-- For fixed finite `S` (and any `L`), `fvss n dealer S L leak` (covering `fvssCommitted` and
`fvssHiding`) is uniform strict PPT (fixed-instance in `(n, S, leak)`, `#5285`). -/
theorem fvss_isPPT (n : ℕ) [NeZero n] (dealer : Fin n) {S L : Type} [Finite S]
    (leak : S → L) {encS : S ↪ List Bool} {encL : L ↪ List Bool}
    (decS : Decoder encS) (decL : Decoder encL) :
    (fvss n dealer S L leak).IsPPT (vssPartyPort n decS) (vssBackPort n decS decL) := by
  have _ : Nonempty (VSSState n S) := ⟨{ corrupt := ∅ }⟩
  let dSt := Decoder.finite (VSSState n S)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin n) => ({ corrupt := p.2 } : VSSState n S))
      (encProd encUnary (encFinite (Finset (Fin n)))) (encFinite (VSSState n S)) :=
    (ComputableInPolyTime.of_finite fun C => ({ corrupt := C } : VSSState n S)).comp
      (.snd encUnary _)
  refine ⟨{
    stateCodec := WordCodec.ofDecoder dSt
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := IdealFunctionality.wordStep_isPPTOn dSt
      (fun (p : (Fin n × VSSInput S) × VSSState n S) =>
        let (i, x) := p.1
        VSSState.onInput dealer i x p.2)
      (fun q : Fin n × VSSInput S => (fvss n dealer S L leak).onInput q.1 q.2) (fun _ _ => rfl)
      (ComputableInPolyTime.of_finite _)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn dSt
      (fun p : VSSBackQ n S × VSSState n S => VSSState.onBackdoor dealer leak p.1 p.2)
      (fvss n dealer S L leak).onBackdoor (fun _ _ => rfl) (ComputableInPolyTime.of_finite _)
    normalize := dSt.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card (VSSState n S)
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ res hres => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact (length_encFinite_lt (α := VSSState n S) _).le.trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ res hres => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact (length_encFinite_lt (α := VSSState n S) _).le.trans (Nat.le_add_left _ _) }⟩

variable (n : ℕ) [NeZero n] (dealer : Fin n) {S L : Type} [Finite S]
  (leak : S → L) {encS : S ↪ List Bool} {encL : L ↪ List Bool}
  (decS : Decoder encS) (decL : Decoder encL)

/-- For finite `S` (and any `L`), `(fvss n dealer S L leak).toProtocol` is globally reply-bounded
by a constant on `(vssPartyPort n decS, vssBackPort n decS decL)`. -/
theorem fvss_isReplyBounded :
    Machine.IsReplyBounded (fvss n dealer S L leak).toProtocol WordInterface.empty
      (WordInterface.protocol (vssPartyPort n decS) (vssBackPort n decS decL)) := by
  let fP (r : Option (VSSOutput S)) := ((vssPartyPort n decS).reply r).length
  let fB (p : VSSBackQ n S × VSSState n S) :=
    ((vssBackPort n decS decL).reply (VSSState.onBackdoor dealer leak p.1 p.2).1).length
  refine ⟨fun _ => max (finSup fP) (finSup fB), PolyBounded.const _, fun _ q s x hx => ?_⟩
  rcases q with _ | bq
  · exact (le_finSup fP x.1).trans (le_max_left _ _)
  · supp_cases hx [IdealFunctionality.toProtocol, fvss, StateT.run, ProbOracleComp.sample_pure,
      ProbOracleComp.lowerWith_pure]
    exact (le_finSup fB (bq, s)).trans (le_max_right _ _)

/-- Unconditional `Computational.ProtocolCap` for `fvss n dealer S L leak` (covering
`fvssCommitted` and `fvssHiding`) for every `A`, `C`, and `Z`. -/
theorem protocolCap_fvss {Q R : Type}
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) Q R)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput S) (VSSOutput S) Q R) :
    Computational.ProtocolCap (vssPartyPort n decS) (vssBackPort n decS decL)
      (fvss n dealer S L leak).toProtocol A C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C A Z) C
    (fvss_isReplyBounded n dealer leak decS decL).routeCorrupt

/-- `Computational.ExecCap` for `fvss n dealer S L leak` against any strict-PPT simulator `A` and
`HasPolyRequestCost` environment `Z` (no `AdversaryRequestCostBounded` required on `A`). -/
theorem execCap_fvss_of_cost {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) Q R}
    (hA : A.IsPPT (vssIdealNetPort n decS decL) control)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput S) (VSSOutput S) Q R)
    (hZ : HasPolyRequestCost (vssPartyPort n decS) control Z) :
    Computational.ExecCap (vssPartyPort n decS) (vssBackPort n decS decL) control
      (fvss n dealer S L leak).toProtocol A C Z :=
  ⟨(hA.liftAdversary (party := vssPartyPort n decS)).replyCapOn_of_cost C Z hZ,
    protocolCap_fvss n dealer leak decS decL A C Z⟩

end IdealPPT

/-! ### 3. Dyadic lowering, closed-evaluation unrouting, and finite hybrid factoring -/

private theorem queriesSatisfy_uniform_dyadic {α : Type} [Fintype α] [Nonempty α] {k : ℕ}
    (hk : Fintype.card α = 2 ^ k) :
    OracleComp.QueriesSatisfy IsDyadicDraw (ProbComp.uniform α) := by
  simp only [ProbComp.uniform, PFunctor.FreeM.map_eq_map, OracleComp.QueriesSatisfy,
    OracleComp.isCostBounded_map_iff]
  exact OracleComp.QueriesSatisfy.query (hk ▸ isDyadicDraw_two_pow_sub_one k)

private theorem mem_support_of_eq {α : Type} {p₁ p₂ : PMF α} {a : α}
    (h : p₁ = p₂) (ha : a ∈ p₁.support) : a ∈ p₂.support :=
  h ▸ ha

private theorem pmf_eq_of_map_retract {α β : Type} (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) {p : PMF α} {q : PMF β} (h : p.map f = q) :
    p = q.map g := by
  have hm := congrArg (PMF.map g) h
  rw [PMF.map_comp, show g ∘ f = id from funext hgf, PMF.map_id] at hm
  exact hm

private def partyCheckFin {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G) (i : Fin n)
    (stH : VSSHybridState n F G params) (nf : VSSNetFin n F G params.threshold)
    (tag : Option (Option F)) : VSSHybridState n F G params × VSSNetFin n F G params.threshold :=
  let sendC (b : Bool) : VSSNetFin n F G params.threshold :=
    let cb := ((nf.complainBcast i).onInput i i (.broadcast b)).2
    { nf with complainBcast := Function.update nf.complainBcast i cb }
  match (nf.commitBcast.onInput dealer i .poll).1, tag with
  | some (.delivered (some C_vec)), some (some σ) =>
    if Shamir.Feldman.verifyShare params g C_vec i σ then
      ({ stH with
          checked := Function.update stH.checked i true
          partyShare := Function.update stH.partyShare i (some σ) }, sendC false)
    else ({ stH with checked := Function.update stH.checked i true }, sendC true)
  | some (.delivered (some _)), some none =>
    ({ stH with checked := Function.update stH.checked i true }, sendC true)
  | _, _ => (stH, nf)

private theorem stepPartyCheckPure_eq {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (nf : VSSNetFin n F G params.threshold) (ch : Fin n → SmtState) (hchk : stH.checked i = false) :
    stepPartyCheckPure dealer params g codec i stH (nf.withChan ch) =
      let r := partyCheckFin dealer params g i stH nf (recvTags codec ch i)
      (r.1, r.2.withChan ((ChanOp.recv i).apply codec ch)) := by
  dsimp only [stepPartyCheckPure, partyCheckFin, recvTags, ChanOp.apply, VSSNetState.onInput,
    SmtState.input, smtRecv, VSSNetFin.withChan]
  simp only [hchk, Bool.false_eq_true, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  rcases (nf.commitBcast.onInput dealer i .poll).1 with _ | ⟨_ | C_vec⟩ <;> try rfl
  rcases (if (ch i).delivered then (ch i).msg else none) with _ | w
  · rfl
  · dsimp only [Option.map_some]
    cases codec.dec w with
    | none => rfl
    | some σ =>
      dsimp only
      split_ifs <;> rfl

private theorem stepFinishDealPure_withChan {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (nf : VSSNetFin n F G params.threshold) (ch : Fin n → SmtState) :
    stepFinishDealPure dealer params g codec i stH (nf.withChan ch) =
      ((stepFinishDealPure dealer params g codec i stH (nf.withChan (dummyChan n))).1,
        nf.withChan ch) := by
  dsimp only [stepFinishDealPure, VSSNetState.onInput, pollComplainMap, VSSNetFin.withChan]
  by_cases h1 : (stH.dealOut i).isSome = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rcases (nf.commitBcast.onInput dealer i .poll).1 with _ | ⟨_ | C_vec⟩ <;> try rfl
    dsimp only [Option.map_some]
    by_cases h2 : ∀ j : Fin n,
        i ∈ (nf.complainBcast j).delivered ∧ (nf.complainBcast j).outcome.isSome = true
    · by_cases hc : hasComplaint (fun j => (nf.complainBcast j).outcome.getD none) = true <;>
        simp [h2, hc]
    · simp only [h2, ↓reduceIte]

/-! ### 4. Request-cost bound and strict-PPT certificates for `vssSim` and `vssProtocol` -/

section SimCost

private theorem isCostBounded_vssSim (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (κ : ℕ) (C : Finset (Fin n)) (q : VSSRealQ n F G params.threshold)
    (st : VSSSimState n F G params) :
    OracleComp.IsCostBounded (WordInterface.net (vssIdealNetPort n decF decG)).requestCost
      (simHandle ⟨dealer, params, g, codec, κ, C⟩ q st)
      (2 * (finSup (fun iq : RoutedNetQ n (VSSInput F) (VSSBackQ n F) =>
        ((vssIdealNetPort n decF decG).query iq).length) + 1)) := by
  refine ((vssSim_isBounded n dealer F G params g codec κ C).2 q st).mul_of_le ?_
  rintro (_ | iq)
  · exact Nat.zero_le _
  · dsimp only [WordInterface.requestCost, WordInterface.net, Sum.elim_inr]
    have hle := le_finSup (fun x : RoutedNetQ n (VSSInput F) (VSSBackQ n F) =>
      ((vssIdealNetPort n decF decG).query x).length) iq
    omega

/-- `vssSim` satisfies `AdversaryRequestCostBounded` with a constant per-activation budget (from
`vssSim_isBounded`; requires neither the dyadic hypothesis, `[Finite G]`, nor polynomial-time
`codec.dec`). -/
theorem adversaryRequestCostBounded_vssSim (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    AdversaryRequestCostBounded (vssIdealNetPort n decF decG)
      (vssRealNetPort n params.threshold decF decG) (vssSim n dealer F G params g codec) :=
  ⟨fun _ _ => 2 * (finSup (fun iq : RoutedNetQ n (VSSInput F) (VSSBackQ n F) =>
      ((vssIdealNetPort n decF decG).query iq).length) + 1),
    PolyBounded.const _,
    fun p w s => isCostBounded_vssSim n dealer params g codec decF decG p.secParam p.corrupted
      ((vssRealNetPort n params.threshold decF decG).queryDecoder.decode w) s⟩

end SimCost

section SimAndRealPPT

private abbrev VSSSimFin (n : ℕ) (F G : Type) [Field F] (params : Shamir.Params F (Fin n)) : Type :=
  VSSHybridState n F G params × Option (Fin n → F)

private def vssSimStateEquiv (n : ℕ) (F G : Type) [Field F] (params : Shamir.Params F (Fin n)) :
    VSSSimState n F G params ≃ VSSSimFin n F G params × VSSNetState n F G params.threshold where
  toFun s := ((s.hybrid, s.simTShares), s.net)
  invFun := fun ⟨⟨h, ts⟩, net⟩ => ⟨h, net, ts⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

private noncomputable abbrev encSimState (n : ℕ) (F G : Type) [Field F] [Finite F] [Finite G]
    (params : Shamir.Params F (Fin n)) : VSSSimState n F G params ↪ List Bool :=
  (vssSimStateEquiv n F G params).toEmbedding.trans
    (encProd (encFinite (VSSSimFin n F G params)) (encVSSNetState n F G params.threshold))

private noncomputable def simStateDecoder (n : ℕ) (F G : Type) [Field F] [Finite F] [Finite G]
    (params : Shamir.Params F (Fin n)) : Decoder (encSimState n F G params) :=
  ((Decoder.finite (VSSSimFin n F G params)).pair
    (vssNetStateDecoder n F G params.threshold)).mapEquiv (vssSimStateEquiv n F G params)

private theorem pollComplainMap_mk {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n)
    (cb ch ch' cpb rb ob) :
    pollComplainMap i (⟨cb, ch, cpb, rb, ob⟩ : VSSNetState n F G t) =
      pollComplainMap i ⟨cb, ch', cpb, rb, ob⟩ := rfl

private theorem pollOpenMap_mk {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n)
    (cb ch ch' cpb rb ob) :
    pollOpenMap i (⟨cb, ch, cpb, rb, ob⟩ : VSSNetState n F G t) =
      pollOpenMap i ⟨cb, ch', cpb, rb, ob⟩ := rfl

private abbrev VSSRealState (n : ℕ) (F G : Type) [Field F] (params : Shamir.Params F (Fin n)) :
    Type :=
  VSSHybridState n F G params × VSSNetState n F G params.threshold

private noncomputable abbrev encRealState (n : ℕ) (F G : Type) [Field F] [Finite F] [Finite G]
    (params : Shamir.Params F (Fin n)) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold ↪ List Bool :=
  encProd (encFinite (VSSHybridState n F G params)) (encVSSNetState n F G params.threshold)

private noncomputable def realStateDecoder (n : ℕ) (F G : Type) [Field F] [Finite F] [Finite G]
    (params : Shamir.Params F (Fin n)) : Decoder (encRealState n F G params) :=
  (Decoder.finite (VSSHybridState n F G params)).pair (vssNetStateDecoder n F G params.threshold)

private noncomputable def simDealRes {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (ctx0 : VSSCtx n F G) (sf : VSSSimFin n F G ctx0.params)
    (nf : VSSNetFin n F G ctx0.params.threshold) (C₀ : G) (σT : ↥ctx0.T → F) :
    VSSSimFin n F G ctx0.params × VSSNetFin n F G ctx0.params.threshold × ChanOp n F :=
  let C_vec := Shamir.Feldman.interpCoeffCommitOfShares ctx0.params ctx0.g ctx0.T C₀ σT
  let cb := (nf.commitBcast.onInput ctx0.dealer ctx0.dealer (.broadcast C_vec)).2
  let σD : Fin n → F := fun j => if hj : j ∈ ctx0.T then σT ⟨j, hj⟩ else 0
  (({ sf.1 with dealerSent := true }, some σD), { nf with commitBcast := cb }, .sendAll σD)

private noncomputable def simHybFin {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (sf : VSSSimFin n F G params)
    (nf : VSSNetFin n F G params.threshold) (tag : Fin n → Option (Option F))
    (hq : VSSHybridNetQ n) :
    ProbOracleComp (vssBackSpec n F G)
      (VSSSimFin n F G params × VSSNetFin n F G params.threshold × ChanOp n F) :=
  let ctx0 : VSSCtx n F G := ⟨dealer, params, g, codec, 0, C⟩
  let ofDummy (q : VSSHybridNetQ n) :=
    (fun r : ctx0.FullR × ctx0.SState =>
      ((r.2.hybrid, r.2.simTShares), VSSNetFin.ofNet r.2.net, ChanOp.id)) <$>
      simHandle ctx0 (.inr (.inl q)) ⟨sf.1, nf.withChan (dummyChan n), sf.2⟩
  match hq with
  | .stepDealer =>
    if dealer ∈ C then pure (sf, nf, .id)
    else if sf.1.dealerSent then pure (sf, nf, .flush)
    else ProbOracleComp.query (.inr .poll) >>= fun
      | .inr (.status stS) => match stS.submittedLeak with
        | none => pure (sf, nf, .id)
        | some C₀ => do
          let σT ← ProbOracleComp.sample (ProbComp.uniform (↥ctx0.T → F))
          pure (simDealRes ctx0 sf nf C₀ σT)
      | _ => pure (sf, nf, .id)
  | .stepPartyCheck i =>
    if i ∈ C || sf.1.checked i then pure (sf, nf, .id)
    else if dealer ∈ C then
      let r := partyCheckFin dealer params g i sf.1 nf (tag i)
      pure ((r.1, sf.2), r.2, .recv i)
    else match (nf.commitBcast.onInput dealer i .poll).1, tag i with
      | some (.delivered (some _)), some _ =>
        let cb := ((nf.complainBcast i).onInput i i (.broadcast false)).2
        pure (({ sf.1 with checked := Function.update sf.1.checked i true }, sf.2),
          { nf with complainBcast := Function.update nf.complainBcast i cb }, .recv i)
      | _, _ => pure (sf, nf, .recv i)
  | q => ofDummy q

private def simApplyRes {n : ℕ} {F G : Type} [Field F] {params : Shamir.Params F (Fin n)}
    (codec : ShareCodec F) (ch : Fin n → SmtState)
    (res : VSSSimFin n F G params × VSSNetFin n F G params.threshold × ChanOp n F) :
    VSSRealR n F G params.threshold × VSSSimState n F G params :=
  let (sf', nf', op) := res
  (.inr (.inl .ack), ⟨sf'.1, nf'.withChan (op.apply codec ch), sf'.2⟩)

private def simAck {n : ℕ} {F G : Type} [Field F] {params : Shamir.Params F (Fin n)}
    (h : VSSHybridState n F G params) (m : VSSNetState n F G params.threshold)
    (ts : Option (Fin n → F)) : ProbOracleComp (vssBackSpec n F G)
    (VSSRealR n F G params.threshold × VSSSimState n F G params) :=
  pure (.inr (.inl .ack), ⟨h, m, ts⟩)

private theorem simStepFinishDeal_withChan {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (stH : VSSHybridState n F G params)
    (nf : VSSNetFin n F G params.threshold) (ch : Fin n → SmtState)
    (simT : Option (Fin n → F)) :
    simHandle ⟨dealer, params, g, codec, κ, C⟩ (.inr (.inl (.stepFinishDeal i)))
        ⟨stH, nf.withChan ch, simT⟩ =
      simApplyRes codec ch <$>
        simHybFin dealer params g codec C (stH, simT) nf (recvTags codec ch)
          (.stepFinishDeal i) := by
  dsimp only [simHybFin, simHandle, simStepFinishDeal, VSSCtx.stepFin]
  by_cases h1 : (decide (i ∈ C) || (stH.dealOut i).isSome) = true
  · simp [h1, simApplyRes, ChanOp.apply, VSSNetFin.ofNet, VSSNetFin.withChan]
  · have hf := stepFinishDealPure_withChan dealer params g codec i stH nf ch
    have hfd := congrArg Prod.snd
      (stepFinishDealPure_withChan dealer params g codec i stH nf (dummyChan n))
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hf]
    cases (stepFinishDealPure dealer params g codec i stH
        (nf.withChan (dummyChan n))).1.dealOut i with
    | none =>
      simp only [map_pure, simApplyRes, ChanOp.apply, hfd]
      rfl
    | some b =>
      have hex : extractCorruptSecret ⟨dealer, params, g, codec, κ, C⟩ i stH (nf.withChan ch) =
          extractCorruptSecret ⟨dealer, params, g, codec, 0, C⟩ i stH
            (nf.withChan (dummyChan n)) := by
        dsimp only [extractCorruptSecret, honestShareAtDeal, VSSCtx.netIn, VSSNetState.onInput,
          VSSNetFin.withChan, pollComplainMap]
        rcases (BroadcastState.onInput dealer i .poll nf.resolveBcast).1 with _ | ⟨_ | _⟩ <;> simp
      simp only [sendDealBackdoor, map_bind, map_pure, simApplyRes, ChanOp.apply, hfd]
      exact congrArg (fun s => sendDealBackdoor ⟨dealer, params, g, codec, κ, C⟩
        (if b then if dealer ∈ C then .corruptDeal (some s) else .finalizeDeal
          else .corruptDeal none) i
        ⟨(stepFinishDealPure dealer params g codec i stH (nf.withChan (dummyChan n))).1,
          nf.withChan ch, simT⟩) hex

private theorem simHandle_hybrid_eq {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (ctx : VSSCtx n F G) (hq : VSSHybridNetQ n) (st : ctx.SState) :
    simHandle ctx (.inr (.inl hq)) st =
      simApplyRes ctx.codec st.net.shareChan <$>
        simHybFin ctx.dealer ctx.params ctx.g ctx.codec ctx.C (st.hybrid, st.simTShares)
          (VSSNetFin.ofNet st.net) (recvTags ctx.codec st.net.shareChan) hq := by
  rcases ctx with ⟨dealer, params, g, codec, κ, C⟩
  rcases st with ⟨stH, ⟨cb, ch, cpb, rb, ob⟩, simT⟩
  let nf : VSSNetFin n F G params.threshold := ⟨cb, cpb, rb, ob⟩
  cases hq with
  | stepDealer =>
    dsimp only [simHandle, simStepDealer, simHybFin, VSSNetFin.ofNet]
    split_ifs with hd hs
    · rfl
    · exact congrArg (simAck stH · simT) (flushSharesNet_withChan dealer codec _ nf ch)
    · simp only [map_bind]
      refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun rep => ?_)
      rcases rep with _ | (stS | _) <;> dsimp only [simStepDealerCont] <;> try rfl
      cases stS.submittedLeak <;> try rfl
      simp only [map_bind, map_pure, simApplyRes, simDealRes, ChanOp.apply, VSSCtx.netIn,
        VSSNetState.onInput]
      exact congrArg (ProbOracleComp.sample _ >>= ·) (funext fun _ =>
        congrArg (simAck _ · _) (sendSharesNet_withChan dealer codec _ _ ⟨_, cpb, rb, ob⟩ ch))
  | stepPartyCheck i =>
    dsimp only [simHandle, simStepPartyCheck, simHybFin, VSSNetFin.ofNet]
    split_ifs with h1 hd
    · rfl
    · exact congrArg (fun p => simAck p.1 p.2 simT) (stepPartyCheckPure_eq dealer params g codec i
        stH nf ch (by cases hc : stH.checked i <;> simp_all))
    · rcases hcb : (cb.onInput dealer i .poll).1 with _ | ⟨_ | _⟩ <;>
        cases hdl : (ch i).delivered <;> cases hm : (ch i).msg <;>
        simp [VSSCtx.netIn, VSSNetState.onInput, SmtState.input, recvTags, smtRecv, simApplyRes,
          ChanOp.apply, VSSNetFin.withChan, hcb, hdl, hm]
  | stepDealerResolve =>
    dsimp only [simHybFin, simHandle, simStepDealerResolve, VSSNetFin.ofNet, VSSNetFin.withChan]
    rw [pollComplainMap_mk dealer cb ch (dummyChan n) cpb rb ob]
    cases simT <;> cases pollComplainMap dealer ⟨cb, dummyChan n, cpb, rb, ob⟩ <;>
      dsimp only <;> split_ifs <;> rfl
  | stepFinishDeal i =>
    exact simStepFinishDeal_withChan dealer params g codec κ C i stH nf ch simT
  | stepOpen i =>
    dsimp only [simHybFin, simHandle, VSSNetFin.ofNet, VSSNetFin.withChan]
    split_ifs <;> try rfl
    simp only [Functor.map_map, map_bind]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun rep => ?_)
    rcases rep with _ | (stS | _) <;> dsimp only [simOpenCont, Function.comp_apply] <;> try rfl
    simp only [show VSSCtx.T ⟨dealer, params, g, codec, κ, C⟩ =
      VSSCtx.T ⟨dealer, params, g, codec, 0, C⟩ from rfl]
    split_ifs <;> try rfl
    · cases stH.partyShare i <;> rfl
    all_goals cases stS.openedSecret <;> cases simT <;> rfl
  | stepFinishOpen i =>
    dsimp only [simHybFin, simHandle, VSSNetFin.ofNet, VSSNetFin.withChan]
    split_ifs <;> try rfl
    rcases stH.dealOut i with _ | (_ | _) <;> try rfl
    rcases stH.dealCommit i with _ | C_vec <;> try rfl
    simp only [Functor.map_map, map_bind]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun rep => ?_)
    rcases rep with _ | (stS | _) <;> dsimp only [simFinishOpenCont, Function.comp_apply] <;>
      try rfl
    rw [pollOpenMap_mk i cb ch (dummyChan n) cpb rb ob]
    split_ifs <;> try rfl
    cases reconstructFromOpens params g C_vec (pollOpenMap i ⟨cb, dummyChan n, cpb, rb, ob⟩) <;>
      simp [Functor.map_map, simApplyRes, ChanOp.apply, VSSNetFin.withChan]

private theorem simHybFin_isOraclePPTOn {n : ℕ} [NeZero n] {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] [Finite G]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k)
    (C : Finset (Fin n)) (sf : VSSSimFin n F G params) (nf : VSSNetFin n F G params.threshold)
    (tag : Fin n → Option (Option F)) (hq : VSSHybridNetQ n) :
    IsOraclePPTOn (Operation := Unit) encUnary
      (encFinite (VSSSimFin n F G params × VSSNetFin n F G params.threshold × ChanOp n F))
      (fun lim => ProbOracleComp.lowerWith (WordInterface.net (vssIdealNetPort n decF decG)) lim
        (simHybFin dealer params g codec C sf nf tag hq)) := by
  let p := vssIdealNetPort n decF decG
  let eR := encFinite (VSSSimFin n F G params × VSSNetFin n F G params.threshold × ChanOp n F)
  have hP (x) : IsOraclePPTOn (Operation := Unit) encUnary eR
      (fun lim => ProbOracleComp.lowerWith (WordInterface.net p) lim (pure x)) :=
    p.lowerWith_pure (.const x)
  have hQ (q) (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → _)
      (hk : ∀ r, IsOraclePPTOn (Operation := Unit) encUnary eR
        (fun lim => ProbOracleComp.lowerWith (WordInterface.net p) lim (k r))) :=
    p.lowerWith_queryBind (lim := id) .id' (.const q) hk
  rcases hq with ⟨⟩ | _ | ⟨⟩ | i | i | i <;>
    dsimp only [simHybFin, simHandle, simStepFinishDeal, VSSCtx.stepFin]
  · split_ifs <;> try exact hP _
    refine hQ _ _ fun rep => ?_
    rcases rep with _ | (stS | _) <;> dsimp only <;> try exact hP _
    rcases stS.submittedLeak with _ | C₀ <;> dsimp only <;> try exact hP _
    let ctx0 : VSSCtx n F G := ⟨dealer, params, g, codec, 0, C⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card (↥ctx0.T → F) = 2 ^ m :=
      if hC : C.card ≤ params.threshold then hdyad.imp fun _ hk => by
        rw [Fintype.card_fun, Fintype.card_coe, (ctx0.T_spec hC).2, hk]
      else ⟨0, by simp [show ctx0.T = ∅ by simp [VSSCtx.T, ctx0, hC]]⟩
    refine p.lowerWith_sampleBind (lim := id) (isPPTOn_fixedDyadic encUnary
      (encFinite (↥ctx0.T → F)) _ (queriesSatisfy_uniform_dyadic hm)) ?_
    exact p.lowerWith_pure (lim := fun z : ℕ × (↥ctx0.T → F) => z.1)
      ((ComputableInPolyTime.of_finite (encOut := eR) (simDealRes ctx0 sf nf C₀)).comp
        (.snd encUnary _))
  · split_ifs <;> first | exact hP _ | (split <;> exact hP _)
  · exact hP _
  · by_cases h1 : (decide (i ∈ C) || (sf.1.dealOut i).isSome) = true <;>
      simp only [h1, Bool.false_eq_true, ↓reduceIte, map_pure]
    · exact hP _
    · cases (stepFinishDealPure dealer params g codec i sf.1 (nf.withChan (dummyChan n))).1.dealOut
        i <;> simp only [sendDealBackdoor, map_bind, map_pure] <;>
        first | exact hP _ | exact hQ _ _ fun _ => hQ _ _ fun _ => hP _
  · split_ifs <;> try exact hP _
    simp only [map_bind]
    refine hQ _ _ fun rep => ?_
    rcases rep with _ | (stS | _) <;> dsimp only [simOpenCont] <;> try exact hP _
    split_ifs <;> first | exact hP _ | (split <;> exact hP _)
  · split_ifs <;> try exact hP _
    rcases sf.1.dealOut i with _ | (_ | _) <;> rcases sf.1.dealCommit i with _ | Cv <;>
      try exact hP _
    simp only [map_bind]
    refine hQ _ _ fun rep => ?_
    rcases rep with _ | (stS | _) <;> dsimp only [simFinishOpenCont] <;> try exact hP _
    split_ifs <;> try exact hP _
    cases reconstructFromOpens params g Cv (pollOpenMap i (nf.withChan (dummyChan n))) <;>
      simp only [map_bind, map_pure] <;> first | exact hP _ | exact hQ _ _ fun _ => hP _

private theorem simHandle_step_bounds {n : ℕ} [NeZero n] {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] [Finite G]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (ctx : VSSCtx n F G) (q : ctx.FullQ) (st : ctx.SState) (y : ctx.FullR × ctx.SState)
    (hy : y ∈ OracleComp.support (simHandle ctx q st)) :
    NetStepOk decF decG ctx.codec (maxCommitLen ctx.params.threshold encG) q
      st.net y.2.net y.1 := by
  rcases q with _ | hq | subQ
  · supp_cases hy [simHandle]
    exact netStepOk_of_chanOp decF decG ctx.codec _ _ st.net (VSSNetFin.ofNet st.net) .id _
      (by simp) fun _ _ h => h
  · rw [simHandle_hybrid_eq] at hy
    obtain ⟨⟨_, nf', op⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    exact netStepOk_of_chanOp decF decG ctx.codec _ _ st.net nf' op _ (by simp [simApplyRes])
      fun _ hK _ => ⟨(le_maxCommitLen _ encG _).trans hK, (le_maxCommitLen _ encG _).trans hK⟩
  · supp_cases hy [simHandle]
    exact netStepOk_of_stepRouted decF decG ctx.dealer ctx.codec _ ctx.C subQ st.net

private def vssRealPartyStep {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (stH : VSSHybridState n F G params) : Option (VSSOutput F) × VSSHybridState n F G params :=
  if i ∈ C then (none, stH)
  else match x with
    | .deal s =>
      if i = dealer && stH.dealerInput.isNone && !stH.dealerSent then
        (none, { stH with dealerInput := some s })
      else (none, stH)
    | .openReq =>
      if stH.dealOut i = some true then
        (none, { stH with openReq := Function.update stH.openReq i true })
      else (none, stH)
    | .poll => (stH.partyView i, stH)

private noncomputable def realHybFin {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (stH : VSSHybridState n F G params)
    (nf : VSSNetFin n F G params.threshold) (tag : Fin n → Option (Option F)) :
    VSSHybridNetQ n → ProbComp (VSSHybridState n F G params ×
      VSSNetFin n F G params.threshold × ChanOp n F)
  | .stepDealer =>
    if dealer ∈ C then pure (stH, nf, .id)
    else if stH.dealerSent then pure (stH, nf, .flush)
    else match stH.dealerInput with
      | none => pure (stH, nf, .id)
      | some s => (fun r =>
          let cb := (nf.commitBcast.onInput dealer dealer
            (.broadcast (Shamir.Feldman.commit params g r s))).2
          ({ stH with dealerRand := some r, dealerSent := true }, { nf with commitBcast := cb },
            .sendAll (Shamir.share params r s))) <$> ProbComp.uniform (Shamir.Randomness params)
  | .stepPartyCheck i =>
    if i ∈ C || stH.checked i then pure (stH, nf, .id)
    else
      let r := partyCheckFin dealer params g i stH nf (tag i)
      pure (r.1, r.2, .recv i)
  | .stepDealerResolve =>
    let p := if dealer ∈ C then (stH, nf.withChan (dummyChan n))
      else stepDealerResolvePure dealer params codec stH (nf.withChan (dummyChan n))
    pure (p.1, VSSNetFin.ofNet p.2, .id)
  | .stepFinishDeal i =>
    let p := if i ∈ C then (stH, nf.withChan (dummyChan n))
      else stepFinishDealPure dealer params g codec i stH (nf.withChan (dummyChan n))
    pure (p.1, nf, .id)
  | .stepOpen i =>
    let p := if i ∈ C then (stH, nf.withChan (dummyChan n))
      else stepOpenPure dealer params codec i stH (nf.withChan (dummyChan n))
    pure (p.1, VSSNetFin.ofNet p.2, .id)
  | .stepFinishOpen i =>
    let p := if i ∈ C then (stH, nf.withChan (dummyChan n))
      else stepFinishOpenPure params g i stH (nf.withChan (dummyChan n))
    pure (p.1, nf, .id)

private noncomputable def vssRealNetProg {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (C : Finset (Fin n))
    (nq : VSSFullNetQ n F G params.threshold)
    (st : VSSHybridState n F G params × VSSNetState n F G params.threshold) :
    ProbComp (VSSFullNetR n F G params.threshold ×
      (VSSHybridState n F G params × VSSNetState n F G params.threshold)) :=
  nq.elim
    (fun hq => (fun res => (.inl .ack, (res.1, res.2.1.withChan
        (res.2.2.apply codec st.2.shareChan)))) <$>
      realHybFin dealer params g codec C st.1 (VSSNetFin.ofNet st.2)
        (recvTags codec st.2.shareChan) hq)
    (fun subQ =>
      let r := st.2.stepRouted dealer codec C subQ
      pure (.inr r.1, (st.1, r.2)))

private theorem closeEval_vssProtocol_inl {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (st : VSSHybridState n F G params × VSSNetState n F G params.threshold) :
    Machine.closeEval
        (((vssProtocol n dealer F G params g codec κ C).handle (.inl (i, x))).run st) =
      PMF.pure ((vssRealPartyStep dealer params C i x st.1).1,
        ((vssRealPartyStep dealer params C i x st.1).2, st.2)) := by
  let P := vssProtocol n dealer F G params g codec κ C
  rcases st with ⟨stH, stN⟩
  by_cases hi : i ∈ C
  · exact (pmf_eq_of_map_retract (fun p => (Sum.inl p.1, p.2))
      (fun p => (Sum.elim id (fun _ => none) p.1, p.2)) (fun _ => rfl)
      ((closeEval_corruptRouter_inr_inl_mem C P hi x (stH, stN)).symm.trans
        (closeEval_real_routed_party dealer params g codec κ C i x stH stN))).trans
      ((PMF.pure_map _ _).trans (by
        simp only [vssRealPartyStep, hi, ↓reduceIte]
        rfl))
  · refine ((congrArg (fun m => Machine.closeEval (m.run (stH, stN)))
      (corruptRouter_handle_inl_of_notMem C P hi x)).symm.trans
      (closeEval_real_party dealer params g codec κ C i x stH stN)).trans ?_
    simp only [vssRealPartyStep, hi, ↓reduceIte]
    cases x <;> dsimp only <;> split_ifs <;> rfl

private def unrouteNet {A B S : Type} (d : B) (p : (A ⊕ B) × S) : B × S :=
  (Sum.elim (fun _ => d) id p.1, p.2)

private theorem closeEval_vss_unroute {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {dealer : Fin n}
    {params : Shamir.Params F (Fin n)} {g : G} {codec : ShareCodec F} {κ : ℕ}
    {C : Finset (Fin n)} {nq : VSSFullNetQ n F G params.threshold}
    {s : VSSRealState n F G params}
    {μ : PMF (VSSRealR n F G params.threshold × VSSRealState n F G params)}
    (h : Machine.closeEval (((corruptRouter C
      (vssProtocol n dealer F G params g codec κ C)).handle (.inr (.inr nq))).run s) = μ) :
    Machine.closeEval (((vssProtocol n dealer F G params g codec κ C).handle (.inr nq)).run s) =
      μ.map (unrouteNet (.inl .ack)) :=
  pmf_eq_of_map_retract
    (fun p : VSSFullNetR n F G params.threshold × VSSRealState n F G params => (Sum.inr p.1, p.2))
    (unrouteNet (.inl .ack)) (fun _ => rfl)
    ((closeEval_corruptRouter_inr_inr C (vssProtocol n dealer F G params g codec κ C)
      nq s).symm.trans h)

private theorem closeEval_vss_unroute_pure {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {dealer : Fin n}
    {params : Shamir.Params F (Fin n)} {g : G} {codec : ShareCodec F} {κ : ℕ}
    {C : Finset (Fin n)} {nq : VSSFullNetQ n F G params.threshold}
    {s p q : VSSRealState n F G params} {r : VSSFullNetR n F G params.threshold}
    (h : Machine.closeEval (((corruptRouter C
      (vssProtocol n dealer F G params g codec κ C)).handle (.inr (.inr nq))).run s) =
      PMF.pure (.inr r, p)) (hpq : p = q) :
    Machine.closeEval (((vssProtocol n dealer F G params g codec κ C).handle (.inr nq)).run s) =
      (pure (r, q) : ProbComp _).eval :=
  (closeEval_vss_unroute h).trans ((PMF.pure_map _ _).trans
    (by simp only [ProbComp.eval_pure, hpq, unrouteNet, Sum.elim_inr, id_eq]))

private theorem closeEval_vssProtocol_inr {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (nq : VSSFullNetQ n F G params.threshold)
    (st : VSSHybridState n F G params × VSSNetState n F G params.threshold) :
    Machine.closeEval (((vssProtocol n dealer F G params g codec κ C).handle (.inr nq)).run st) =
      (vssRealNetProg dealer params g codec C nq st).eval := by
  rcases st with ⟨stH, ⟨cb, ch, cpb, rb, ob⟩⟩
  let nf : VSSNetFin n F G params.threshold := ⟨cb, cpb, rb, ob⟩
  rcases nq with (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ
  · refine (closeEval_vss_unroute
      (closeEval_real_stepDealer dealer params g codec κ C stH _)).trans ?_
    dsimp only [vssRealNetProg, Sum.elim_inl, realHybFin, VSSNetFin.ofNet]
    split_ifs
    · exact (PMF.pure_map _ _).trans (ProbComp.eval_pure _).symm
    · exact (PMF.pure_map _ _).trans ((congrArg (fun m =>
        PMF.pure (Sum.inl VSSHybridNetR.ack, (stH, m)))
        (flushSharesNet_withChan dealer codec _ nf ch)).trans (ProbComp.eval_pure _).symm)
    · cases hdi : stH.dealerInput with
      | none => exact (PMF.pure_map _ _).trans (ProbComp.eval_pure _).symm
      | some s =>
        refine (PMF.map_comp _ _ _).trans ?_
        simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, unrouteNet, Sum.elim_inr,
          id_eq, stepDealerWithRand, VSSNetState.onInput, ChanOp.apply, hdi]
        exact congrArg (PMF.map · (ProbComp.uniform (Shamir.Randomness params)).eval)
          (funext fun r => congrArg (fun m => (Sum.inl VSSHybridNetR.ack,
              ({ stH with dealerInput := some s, dealerRand := some r, dealerSent := true }, m)))
            (sendSharesNet_withChan dealer codec (Shamir.share params r s) (List.finRange n)
              ⟨(cb.onInput dealer dealer (.broadcast (Shamir.Feldman.commit params g r s))).2,
                cpb, rb, ob⟩ ch))
  · refine (closeEval_vss_unroute
      (closeEval_real_stepPartyCheck dealer params g codec κ C i stH _)).trans ?_
    dsimp only [vssRealNetProg, Sum.elim_inl, realHybFin, VSSNetFin.ofNet]
    by_cases hi : i ∈ C <;> cases hchk : stH.checked i <;>
      simp only [hi, decide_true, decide_false, Bool.true_or, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, map_pure, ProbComp.eval_pure] <;>
      try exact PMF.pure_map _ _
    · exact (PMF.pure_map _ _).trans (congrArg
        (fun p : VSSRealState n F G params => PMF.pure (Sum.inl VSSHybridNetR.ack, p))
        (stepPartyCheckPure_eq dealer params g codec i stH nf ch hchk))
    · simp only [stepPartyCheckPure, hchk, ↓reduceIte]
      exact PMF.pure_map _ _
  · refine closeEval_vss_unroute_pure
      (closeEval_real_stepDealerResolve dealer params g codec κ C stH _) ?_
    dsimp only [stepDealerResolvePure, VSSNetFin.ofNet, VSSNetFin.withChan, ChanOp.apply]
    rw [pollComplainMap_mk dealer cb ch (dummyChan n) cpb rb ob]
    cases stH.dealerInput <;> cases stH.dealerRand <;>
      cases pollComplainMap dealer ⟨cb, dummyChan n, cpb, rb, ob⟩ <;>
      dsimp only <;> split_ifs <;> rfl
  · refine closeEval_vss_unroute_pure
      (closeEval_real_stepFinishDeal dealer params g codec κ C i stH _) ?_
    split_ifs <;> first | rfl | exact stepFinishDealPure_withChan dealer params g codec i stH nf ch
  · refine closeEval_vss_unroute_pure
      (closeEval_real_stepOpen dealer params g codec κ C i stH _) ?_
    dsimp only [stepOpenPure, VSSNetFin.ofNet, VSSNetFin.withChan, ChanOp.apply]
    split_ifs <;> cases stH.partyShare i <;> rfl
  · refine closeEval_vss_unroute_pure
      (closeEval_real_stepFinishOpen dealer params g codec κ C i stH _) ?_
    dsimp only [stepFinishOpenPure, VSSNetFin.ofNet, VSSNetFin.withChan, ChanOp.apply]
    rw [pollOpenMap_mk i cb ch (dummyChan n) cpb rb ob]
    rcases stH.dealOut i with _ | (_ | _) <;> rcases stH.dealCommit i with _ | C_vec <;>
      split_ifs <;> try rfl
    dsimp only
    cases reconstructFromOpens params g C_vec (pollOpenMap i ⟨cb, dummyChan n, cpb, rb, ob⟩) <;> rfl
  · exact closeEval_vss_unroute_pure (closeEval_real_subNet dealer params g codec κ C subQ stH _)
      rfl

private noncomputable def maxHonestCommitLen {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (params : Shamir.Params F (Fin n)) (g : G)
    (encG : G ↪ List Bool) : ℕ :=
  finSup fun p : Shamir.Randomness params × F =>
    (encCommitOpt params.threshold encG (some (Shamir.Feldman.commit params g p.1 p.2))).length

private theorem vssRealNetProg_bounds {n : ℕ} [NeZero n] {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (C : Finset (Fin n)) (nq : VSSFullNetQ n F G params.threshold)
    (st : VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (y : VSSFullNetR n F G params.threshold ×
      (VSSHybridState n F G params × VSSNetState n F G params.threshold))
    (hy : y ∈ (vssRealNetProg dealer params g codec C nq st).eval.support) :
    NetStepOk decF decG codec (maxHonestCommitLen params g encG) (.inr nq)
      st.2 y.2.2 (.inr y.1) := by
  rcases nq with hq | subQ
  · simp only [vssRealNetProg, Sum.elim_inl, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨stH', nf', op⟩, hres, rfl⟩ := hy
    refine netStepOk_of_chanOp decF decG codec _ _ st.2 nf' op _ (by simp) fun B hK hcb => ?_
    cases hq with
    | stepDealer =>
      dsimp only [realHybFin] at hres
      split_ifs at hres
      · obtain ⟨_, rfl, _⟩ := by simpa [ProbComp.eval_pure] using hres
        exact hcb
      · obtain ⟨_, rfl, _⟩ := by simpa [ProbComp.eval_pure] using hres
        exact hcb
      · cases hdi : st.1.dealerInput <;> rw [hdi] at hres
        · obtain ⟨_, rfl, _⟩ := by simpa [ProbComp.eval_pure] using hres
          exact hcb
        · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hres
          obtain ⟨r, _, heq⟩ := hres
          obtain ⟨_, rfl, _⟩ := by simpa using heq
          exact hcb.onInput_broadcast dealer dealer _
            ((le_finSup (fun p : Shamir.Randomness params × F =>
              (encCommitOpt params.threshold encG
                (some (Shamir.Feldman.commit params g p.1 p.2))).length) (r, _)).trans hK)
    | stepPartyCheck i =>
      dsimp only [realHybFin, partyCheckFin] at hres
      split_ifs at hres
      · obtain ⟨_, rfl, _⟩ := by simpa [ProbComp.eval_pure] using hres
        exact hcb
      · obtain ⟨_, rfl, _⟩ := by simpa [ProbComp.eval_pure] using hres
        split <;> try split_ifs
        all_goals exact hcb
    | stepDealerResolve =>
      obtain ⟨_, rfl, _⟩ := by simpa [realHybFin, ProbComp.eval_pure] using hres
      dsimp only [stepDealerResolvePure]
      split_ifs <;> try exact hcb
      split <;> try split <;> try split_ifs
      all_goals exact hcb
    | stepOpen i =>
      obtain ⟨_, rfl, _⟩ := by simpa [realHybFin, ProbComp.eval_pure] using hres
      dsimp only [stepOpenPure]
      split_ifs <;> try exact hcb
      split <;> exact hcb
    | stepFinishDeal _ | stepFinishOpen _ =>
      obtain ⟨_, rfl, _⟩ := by simpa [realHybFin, ProbComp.eval_pure] using hres
      exact hcb
  · simp only [vssRealNetProg, Sum.elim_inr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    exact netStepOk_of_stepRouted decF decG dealer codec _ C subQ st.2

private theorem realHybFin_dyadic {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k)
    (C : Finset (Fin n)) (stH : VSSHybridState n F G params)
    (nf : VSSNetFin n F G params.threshold) (tag : Fin n → Option (Option F))
    (hq : VSSHybridNetQ n) :
    OracleComp.QueriesSatisfy IsDyadicDraw (realHybFin dealer params g codec C stH nf tag hq) := by
  cases hq <;> dsimp only [realHybFin] <;> try exact .pure _
  · split_ifs <;> try exact .pure _
    cases stH.dealerInput <;> try exact .pure _
    exact hdyad.elim fun _ hk => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (queriesSatisfy_uniform_dyadic (by rw [Fintype.card_fun, Fintype.card_fin, hk]))
  · split_ifs <;> exact .pure _

private theorem vssProtocol_init_eval {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) :
    (vssProtocol n dealer F G params g codec κ C).init.eval =
      PMF.pure (({} : VSSHybridState n F G params),
        VSSNetState.init n dealer F G params.threshold κ C) :=
  ProbComp.eval_pure _

private noncomputable def vssFinNetConst (n : ℕ) (F G H : Type) (t : ℕ) [Finite F]
    (codec : ShareCodec F) : ℕ :=
  4 + (n * (4 * (maxEncLen codec + 1)) + 2 * Nat.card H + 2 * Nat.card (VSSNetFin n F G t))

private theorem length_encFinNet_step_le {n : ℕ} {F G H : Type} {t : ℕ}
    [Finite F] [Finite G] [Finite H] (codec : ShareCodec F) (h h' : H)
    (s s' : VSSNetState n F G t) {w L : ℕ}
    (hch : chanEncLen s'.shareChan ≤ chanEncLen s.shareChan +
      (4 * (w + 1) + n * (4 * (maxEncLen codec + 1)))) (hw : w ≤ L) :
    (encProd (encFinite H) (encVSSNetState n F G t) (h', s')).length ≤
      (encProd (encFinite H) (encVSSNetState n F G t) (h, s)).length +
        (4 * L + vssFinNetConst n F G H t codec) := by
  refine (length_encFinNet_le h h' s s' hch).trans (Nat.add_le_add_left ?_ _)
  dsimp only [vssFinNetConst]
  omega

private theorem isOraclePPTOn_vssFullNet {n : ℕ} [NeZero n] {F G H S R Op : Type} {t : ℕ}
    [Finite F] [Finite G] [Finite H] [DecidableEq Op] [Finite Op]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} {eS : S ↪ List Bool} {eR : R ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) (dealer : Fin n) (codec : ShareCodec F)
    (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (toPair : S ≃ H × VSSNetState n F G t)
    (heS : ∀ s, eS s = encProd (encFinite H) (encVSSNetState n F G t) (toPair s))
    (ack : R) (injSub : VSSSubRoutedR n F G t → R)
    (hinj : ComputableInPolyTime injSub (vssSubRoutedPort n t decF decG).reply eR)
    (hyb : Finset (Fin n) → H → VSSNetFin n F G t → (Fin n → Option (Option F)) →
      VSSHybridNetQ n → ℕ → FunctionOracleComp Op (H × VSSNetFin n F G t × ChanOp n F))
    (hhyb : ∀ C h nf tag hq, IsOraclePPTOn encUnary
      (encFinite (H × VSSNetFin n F G t × ChanOp n F)) (hyb C h nf tag hq)) :
    IsOraclePPTOn (Operation := Op)
      (encProd (encProd (encPPTParam n) eS) (vssProtocolNetPort n t decF decG).query)
      (encProd eR eS) fun x => Sum.elim
        (fun hq => (fun res : H × VSSNetFin n F G t × ChanOp n F =>
            (ack, toPair.symm (res.1, res.2.1.withChan
              (res.2.2.apply codec (toPair x.1.2).2.shareChan)))) <$>
          hyb x.1.1.corrupted (toPair x.1.2).1 (VSSNetFin.ofNet (toPair x.1.2).2)
            (recvTags codec (toPair x.1.2).2.shareChan) hq x.1.1.replyBound)
        (fun subQ =>
          let r := (toPair x.1.2).2.stepRouted dealer codec x.1.1.corrupted subQ
          pure (injSub r.1, toPair.symm ((toPair x.1.2).1, r.2))) x.2 :=
  IsOraclePPTOn.sumElimSnd
    (isOraclePPTOn_vssHyb_dispatch codec hdec toPair heS ack hyb hhyb)
    (isOraclePPTOn_vssSub_dispatch decF decG dealer codec hdec toPair heS injSub hinj)

variable (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
  [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] [Finite G]
  (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
  {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)

/-- Under `[Finite G]`, polynomial-time `codec.dec`, and the exact dyadic-sampling condition
`∃ k, Fintype.card F ^ params.threshold = 2 ^ k`, `vssSim` satisfies `SteadyAdversaryAdmissible`
(fixed-instance in `(n, F, G, params, g, codec)`, `#5285`). -/
theorem vssSim_steadyAdversaryAdmissible
    (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k) :
    SteadyAdversaryAdmissible (vssIdealNetPort n decF decG)
      (vssRealNetPort n params.threshold decF decG) (vssSim n dealer F G params g codec) := by
  let idealP := vssIdealNetPort n decF decG
  let realP := vssRealNetPort n params.threshold decF decG
  let eS := encSimState n F G params
  let Kq := 2 * (finSup (fun iq : RoutedNetQ n (VSSInput F) (VSSBackQ n F) =>
    (idealP.query iq).length) + 1)
  let Kg := vssFinNetConst n F G (VSSSimFin n F G params) params.threshold codec
  have hparty := idealP.lowerWith_pure (lim := fun x : (PPTParam n × VSSSimState n F G params) ×
      (Fin n × VSSInput F) => x.1.1.replyBound)
    (show ComputableInPolyTime (fun x : (PPTParam n × VSSSimState n F G params) ×
        (Fin n × VSSInput F) => ((Sum.inl none : VSSRealR n F G params.threshold), x.1.2))
      (encProd (encProd (encPPTParam n) eS) (vssPartyPort n decF).query)
      (encProd realP.reply eS) by realize_ppt)
  have hfull := isOraclePPTOn_vssFullNet (eS := eS) (eR := realP.reply) decF decG dealer codec hdec
    (vssSimStateEquiv n F G params) (fun _ => rfl) (Sum.inr (Sum.inl VSSHybridNetR.ack)) _
    ((ComputableInPolyTime.sumInr (vssPartyPort n decF).reply _).comp
      (ComputableInPolyTime.sumInr (vssHybridNetPort n).reply
        (vssSubRoutedPort n params.threshold decF decG).reply))
    (fun C sf nf tag hq lim => ProbOracleComp.lowerWith (WordInterface.net idealP) lim
      (simHybFin dealer params g codec C sf nf tag hq))
    (simHybFin_isOraclePPTOn decF decG dealer params g codec hdyad)
  have hhandle := (IsOraclePPTOn.sumElimSnd hparty hfull).congr
    (program' := fun x : (PPTParam n × VSSSimState n F G params) ×
        VSSRealQ n F G params.threshold =>
      ProbOracleComp.lowerWith (WordInterface.net idealP) x.1.1.replyBound
        (simHandle ⟨dealer, params, g, codec, x.1.1.secParam, x.1.1.corrupted⟩ x.2 x.1.2))
    fun ⟨⟨_, _⟩, q⟩ _ _ _ => by
      rcases q with _ | _ | _
      · rfl
      · dsimp only [Sum.elim_inr, Sum.elim_inl]
        rw [simHandle_hybrid_eq, ProbOracleComp.lowerWith_map]
        rfl
      · dsimp only [Sum.elim_inr, simHandle, VSSCtx.stepNet, vssSimStateEquiv]
        rw [ProbOracleComp.lowerWith_pure]
        rfl
  refine SteadyAdversaryAdmissible.of_decoder (simStateDecoder n F G params)
    (((ComputableInPolyTime.const (encOut := encFinite (VSSSimFin n F G params)) ({}, none)).prod
      (computable_net_init n dealer F G params.threshold)).of_enc_eq fun _ => rfl) hhandle
    (max Kg Kq) 1 (fun κ C q s y hy => ?_) (fun κ C q s =>
      (isCostBounded_vssSim n dealer params g codec decF decG κ C q s).mono (by
        simpa only [pow_one] using (le_max_right Kg Kq).trans
          (Nat.le_mul_of_pos_right _ (by omega))))
  refine (length_encFinNet_step_le codec (s.hybrid, s.simTShares) (y.2.hybrid, y.2.simTShares)
    s.net y.2.net (simHandle_step_bounds decF decG ⟨dealer, params, g, codec, κ, C⟩ q s y hy).1
    (realQWordLen_le_realNet n params.threshold decF decG q)).trans (Nat.add_le_add_left ?_ _)
  have h4 : 4 ≤ max Kg Kq := (Nat.le_add_right 4 _).trans (le_max_left Kg Kq)
  rw [pow_one]
  nlinarith [le_max_left Kg Kq]

/-- Uniform strict-PPT certificate for `vssSim` under `[Finite G]`, polynomial-time `codec.dec`,
and `∃ k, Fintype.card F ^ params.threshold = 2 ^ k` (fixed-instance, `#5285`). -/
theorem vssSim_isPPT (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k) :
    (vssSim n dealer F G params g codec).IsPPT (vssIdealNetPort n decF decG)
      (vssRealNetPort n params.threshold decF decG) :=
  let ⟨cert, _⟩ := (vssSim_steadyAdversaryAdmissible n dealer params g codec decF decG hdec
    hdyad).steady
  ⟨cert⟩

private theorem vssProtocol_party_isOraclePPTOn :
    IsOraclePPTOn (Operation := WordInterface.empty.Channel)
      (encProd (encProd (encPPTParam n) (encRealState n F G params)) (vssPartyPort n decF).query)
      (encProd (vssPartyPort n decF).reply (encRealState n F G params)) fun x =>
        ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
          (((vssProtocol n dealer F G params g codec x.1.1.secParam x.1.1.corrupted).handle
            (.inl x.2)).run x.1.2) := by
  let eH := encFinite (VSSHybridState n F G params)
  let eN := encVSSNetState n F G params.threshold
  let eIn := encProd (encProd (encPPTParam n) (encProd eH eN)) (vssPartyPort n decF).query
  have hfin := (ComputableInPolyTime.of_finite
    (encIn := encProd (encFinite (Finset (Fin n))) (encProd (vssPartyPort n decF).query eH))
    (encOut := encProd (vssPartyPort n decF).reply eH)
    fun ⟨C, ⟨i, x⟩, stH⟩ => vssRealPartyStep dealer params C i x stH).comp
    (show ComputableInPolyTime (fun x : (PPTParam n × VSSRealState n F G params) ×
        (Fin n × VSSInput F) => (x.1.1.corrupted, (x.2, x.1.2.1))) eIn _ by realize_ppt [eIn])
  have hN : ComputableInPolyTime (fun x : (PPTParam n × VSSRealState n F G params) ×
      (Fin n × VSSInput F) => x.1.2.2) eIn eN := by realize_ppt [eIn]
  refine (((ComputableInPolyTime.fst _ _).comp hfin).prod
    (((ComputableInPolyTime.snd _ _).comp hfin).prod hN)).isOraclePPTOn.congr
    fun ⟨⟨p, st⟩, ⟨i, x⟩⟩ _ o sO => (ProbOracleComp.runWith_pure _ _ _).trans
      ((runWith_lowerWith_empty p.replyBound o _ sO).trans ((congrArg (PMF.map _)
        (closeEval_vssProtocol_inl dealer params g codec p.secParam p.corrupted i x st)).trans
        (PMF.pure_map _ _))).symm

/-- Uniform strict-PPT certificate for `vssProtocol` under `[Finite G]`, polynomial-time
`codec.dec`, and `∃ k, Fintype.card F ^ params.threshold = 2 ^ k` (fixed-instance, `#5285`). -/
theorem vssProtocol_isPPT (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k) :
    (vssProtocol n dealer F G params g codec).IsPPT (vssPartyPort n decF)
      (vssProtocolNetPort n params.threshold decF decG) := by
  let partyP := vssPartyPort n decF
  let netP := vssProtocolNetPort n params.threshold decF decG
  let dS := realStateDecoder n F G params
  let iE := WordInterface.protocol partyP netP
  let K := vssFinNetConst n F G (VSSHybridState n F G params) params.threshold codec
  have hnet := (isOraclePPTOn_vssFullNet (Op := WordInterface.empty.Channel)
    (eS := encRealState n F G params) (eR := netP.reply) decF decG dealer codec hdec
    (Equiv.refl _) (fun _ => rfl) (Sum.inl VSSHybridNetR.ack) Sum.inr
    (ComputableInPolyTime.sumInr (vssHybridNetPort n).reply _)
    (fun C stH nf tag hq _ => ProbOracleComp.sample
      (realHybFin dealer params g codec C stH nf tag hq))
    fun C stH nf tag hq => (isPPTOn_fixedDyadic encUnary _ _
      (realHybFin_dyadic dealer params g codec hdyad C stH nf tag hq)).isOraclePPTOn).congr
    (program' := fun x : (PPTParam n × VSSRealState n F G params) ×
        VSSFullNetQ n F G params.threshold =>
      ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
        (((vssProtocol n dealer F G params g codec x.1.1.secParam x.1.1.corrupted).handle
          (.inr x.2)).run x.1.2)) fun ⟨⟨p, st⟩, nq⟩ _ o sO => by
    let pr := fun a : VSSFullNetR n F G params.threshold × VSSRealState n F G params => (a, sO)
    refine Eq.trans ?_ ((runWith_lowerWith_empty p.replyBound o _ sO).trans (congrArg (PMF.map pr)
      (closeEval_vssProtocol_inr dealer params g codec p.secParam p.corrupted nq st))).symm
    cases nq <;> simp [pr, vssRealNetProg, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map_comp, PMF.pure_map, Function.comp_def]
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder dS
    init := (isPPTOn_iff_encoded.mp (((ComputableInPolyTime.const
      (encOut := encFinite (VSSHybridState n F G params)) {}).prod
      (computable_net_init n dealer F G params.threshold)).isPPTOn)).congr fun _ => by
        rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_pure, vssProtocol_init_eval]
        rfl
    normalize := WordCodec.computable_normalize_ofDecoder dS
    growth := fun _ w => 4 * (netP.query (netP.queryDecoder.decode w)).length + K
    growth_poly := ((PolyBounded.const 4).mul
      (netP.queryDecoder.computableInPolyTime.polyBounded_length.comp (g := Prod.snd)
        (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)).add (.const K)
    handle := IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
      (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun c x => wordHandle (vssProtocol n dealer F G params g codec)
        WordInterface.empty iE (fun _ _ => WordCodec.ofDecoder dS) x.1 (c, x.2.1.2) x.2.2)
      (by realize_ppt [encHandlerCall]) fun
        | .inl () => (PPTCertificate.ofDecoder_branch dS partyP
            (vssProtocol_party_isOraclePPTOn n dealer params g codec decF)).congr fun _ _ _ _ => rfl
        | .inr () => (PPTCertificate.ofDecoder_branch dS netP hnet).congr fun _ _ _ _ => rfl
    preserve := fun p req (s : VSSRealState n F G params) _ hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      have hcl := mem_support_of_eq (congrArg (fun t : VSSRealState n F G params =>
        Machine.closeEval (((vssProtocol n dealer F G params g codec p.secParam p.corrupted).handle
          (iE.decodeQuery req.1 req.2)).run t)) (dS.decode_enc s))
        (mem_closeEval_of_mem_lowerWith_empty hy)
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
      · obtain rfl := (PMF.mem_support_pure_iff _ _).mp (mem_support_of_eq
          (closeEval_vssProtocol_inl dealer params g codec p.secParam p.corrupted
            (partyP.queryDecoder.decode w).1 (partyP.queryDecoder.decode w).2 s) hcl)
        exact length_encFinNet_step_le codec s.1 _ s.2 s.2 (Nat.le_add_right _ _) (Nat.zero_le _)
      · exact length_encFinNet_step_le (H := VSSHybridState n F G params) codec s.1 y.2.1 s.2 y.2.2
          (vssRealNetProg_bounds decF decG dealer params g codec p.corrupted _ s y
            (mem_support_of_eq (closeEval_vssProtocol_inr dealer params g codec p.secParam
              p.corrupted (netP.queryDecoder.decode w) s) hcl)).1
          (realQWordLen_inr_le_protocolNet n params.threshold decF decG _) }⟩

end SimAndRealPPT

/-! ### 5. Real- and ideal-side `ProtocolCap` / `ExecCap` and closed `IsPPT` execution laws -/

section RealCapsOfCost

variable (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
  [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
  {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)

private theorem real_routed_step_bounded (κ : ℕ) (C : Finset (Fin n)) {B : ℕ}
    (hmax : maxEncLen codec ≤ B) (hcom : maxHonestCommitLen params g encG ≤ B)
    (q : (Fin n × VSSInput F) ⊕ VSSRealQ n F G params.threshold)
    (hq : ∀ subQ, q = .inr (.inr (.inr subQ)) → SubQAdmits codec encG B subQ)
    (st : VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (hst : NetBounded encG B st.2)
    (r : execSpec n (VSSInput F) (VSSOutput F) (VSSRealQ n F G params.threshold)
      (VSSRealR n F G params.threshold) q)
    (st' : VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (hcl : (r, st') ∈ (Machine.closeEval (((corruptRouter C
      (vssProtocol n dealer F G params g codec κ C)).handle q).run st)).support) :
    ((WordInterface.exec (vssPartyPort n decF)
        (vssRealNetPort n params.threshold decF decG)).reply q r).length ≤
      4 * B + vssReplyConst n decF ∧ NetBounded encG B st'.2 := by
  rcases st with ⟨stH, stN⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · have h1 := mem_support_of_eq (closeEval_real_party dealer params g codec κ C i x stH stN) hcl
    have hr := length_vssParty_reply_le n decF r
    refine ⟨?_, ?_⟩
    · change ((vssPartyPort n decF).reply r).length ≤ _
      omega
    · split_ifs at h1 <;> obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h1) <;>
        cases x <;> exact hst
  · have h1 := mem_support_of_eq
      (closeEval_real_routed_party dealer params g codec κ C i x stH stN) hcl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h1)
    exact ⟨length_vssRealNet_reply_le n _ decF decG _ (by simp) (by simp) (by simp), hst⟩
  · have h1 := mem_support_of_eq ((closeEval_corruptRouter_inr_inr C
      (vssProtocol n dealer F G params g codec κ C) nq (stH, stN)).trans
      (congrArg (PMF.map _) (closeEval_vssProtocol_inr dealer params g codec κ C nq (stH, stN))))
      hcl
    obtain ⟨⟨r0, st0⟩, hy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact (vssRealNetProg_bounds decF decG dealer params g codec C nq (stH, stN) (r0, st0) hy).2
      B hmax hcom hst fun subQ hs => hq subQ (by rw [hs])

omit [NeZero n] in
private theorem vssProtocol_init_bounded (κ : ℕ) (C : Finset (Fin n)) (B : ℕ)
    {s0 : VSSHybridState n F G params × VSSNetState n F G params.threshold}
    (hs0 : s0 ∈ (corruptRouter C (vssProtocol n dealer F G params g codec κ C)).init.eval.support) :
    NetBounded encG B s0.2 := by
  have heq : s0 = ({}, VSSNetState.init n dealer F G params.threshold κ C) :=
    (PMF.mem_support_pure_iff _ _).mp
      ((vssProtocol_init_eval dealer params g codec κ C) ▸ hs0)
  exact heq ▸ netBounded_init n dealer F G params.threshold κ C encG B

/-- Real-side `Computational.ProtocolCap` for `vssProtocol` for an arbitrary `ShareCodec F` and
arbitrary `G` (no `[Finite G]`, domain-length bound, dyadic hypothesis, polytime `codec.dec`,
`A.IsPPT`, or steadiness). -/
theorem protocolCap_vssProtocol_of_cost {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hACost : AdversaryRequestCostBounded (vssRealNetPort n params.threshold decF decG) control A)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput F) (VSSOutput F) Q R)
    (hZ : HasPolyRequestCost (vssPartyPort n decF) control Z) :
    Computational.ProtocolCap (vssPartyPort n decF)
      (vssProtocolNetPort n params.threshold decF decG)
      (vssProtocol n dealer F G params g codec) A C Z := by
  obtain ⟨B, hB, hAZ⟩ := hasPolyRequestCost_absorbAdversary (vssPartyPort n decF)
    (vssRealNetPort n params.threshold decF decG) control hACost C Z hZ
  let K := max (maxEncLen codec) (maxHonestCommitLen params g encG)
  let R0 := vssReplyConst n decF
  let M (e : EnvParam) := B (e.secParam, e.aux) + K
  let iE := WordInterface.exec (vssPartyPort n decF) (vssRealNetPort n params.threshold decF decG)
  refine ⟨fun e => 4 * M e + R0, by realize_ppt [M, K, R0], fun e _ oracle sO s0 hs0 => ?_⟩
  refine repliesFitOn_of_queriesSatisfy_inv
    (m := corruptRouter C (vssProtocol n dealer F G params g codec e.secParam C))
    oracle (fun q => (iE.request q).length ≤ M e)
    (fun s : VSSHybridState n F G params × VSSNetState n F G params.threshold =>
      NetBounded encG (M e) s.2)
    (fun q s _ r s' _ hq hs hx =>
      real_routed_step_bounded n dealer params g codec decF decG e.secParam C
        ((le_max_left _ _).trans (Nat.le_add_left K _))
        ((le_max_right _ _).trans (Nat.le_add_left K _)) q
        (fun _ hsq => subQAdmits_of_realNet_le n params.threshold decF decG codec
          (by
            subst hsq
            exact hq))
        s hs r s'
        (mem_closeEval_of_mem_lowerWith_empty (ProbOracleComp.mem_support_of_mem oracle hx)))
    _ ((queriesSatisfy_of_cost iE (hAZ e.secParam e.aux)).mono fun _ h =>
      h.trans (Nat.le_add_right _ _))
    s0 (vssProtocol_init_bounded n dealer params g codec e.secParam C (M e) hs0) sO

/-- Real-side `Computational.ExecCap` for `vssProtocol` under `A.IsPPT`,
`AdversaryRequestCostBounded`, and `HasPolyRequestCost` (generalizing
`Computational.execCap_of_cost` by dropping `[Finite G]`, the dyadic hypothesis, and polytime
`codec.dec`, without `SteadyAdversaryAdmissible`). -/
theorem execCap_vssProtocol_of_cost {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hA : A.IsPPT (vssRealNetPort n params.threshold decF decG) control)
    (hACost : AdversaryRequestCostBounded (vssRealNetPort n params.threshold decF decG) control A)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput F) (VSSOutput F) Q R)
    (hZ : HasPolyRequestCost (vssPartyPort n decF) control Z) :
    Computational.ExecCap (vssPartyPort n decF)
      (vssProtocolNetPort n params.threshold decF decG) control
      (vssProtocol n dealer F G params g codec) A C Z :=
  ⟨(hA.liftAdversary (party := vssPartyPort n decF)).replyCapOn_of_cost C Z hZ,
    protocolCap_vssProtocol_of_cost n dealer params g codec decF decG control hACost C Z hZ⟩

end RealCapsOfCost

section CapsAndExec

variable (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
  [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] [Finite G]
  (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
  {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)

/-- Unconditional real-side `Computational.ProtocolCap` for `vssProtocol` under `[Finite G]`
whenever every word accepted by `codec.dec` has length at most `B` (all `A`, `C`, `Z`; no dyadic,
polytime-`codec.dec`, or request-cost hypothesis; since `shareDom codec` ignores `κ`, a
`PolynomiallyBounded` cap reduces to `B = cap 0`). -/
theorem protocolCap_vssProtocol_of_dec_bound (B : ℕ)
    (hB : ∀ w : List Bool, (codec.dec w).isSome = true → w.length ≤ B) {Q R : Type}
    (A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput F) (VSSOutput F) Q R) :
    Computational.ProtocolCap (vssPartyPort n decF)
      (vssProtocolNetPort n params.threshold decF decG)
      (vssProtocol n dealer F G params g codec) A C Z := by
  let M := max B (max (maxEncLen codec)
    (max (maxHonestCommitLen params g encG) (maxCommitLen params.threshold encG)))
  have hMC : maxCommitLen params.threshold encG ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨fun _ => 4 * M + vssReplyConst n decF, .const _,
    fun e _ oracle sO s0 hs0 => ?_⟩
  exact RepliesFitOn.of_inv (corruptRouter C (vssProtocol n dealer F G params g codec e.secParam C))
    _ _ _ _
    (fun s : VSSHybridState n F G params × VSSNetState n F G params.threshold =>
      NetBounded encG M s.2)
    (fun q s y hs hy => real_routed_step_bounded n dealer params g codec decF decG e.secParam C
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) q
      (fun _ _ => ⟨fun _ _ w _ hd => (hB w hd).trans (le_max_left _ _),
        fun _ c _ => (le_maxCommitLen _ encG (some c)).trans hMC,
        fun m _ => (le_maxCommitLen _ encG m).trans hMC⟩)
      s hs y.1 y.2 (mem_closeEval_of_mem_lowerWith_empty hy))
    oracle _ s0 (vssProtocol_init_bounded n dealer params g codec e.secParam C M hs0) sO

/-- Ideal-side `Computational.ExecCap` for `(fvssCommitted, vssSim)` against any
`HasPolyRequestCost` environment `Z` (no dyadic hypothesis, polytime `codec.dec`, or `g ≠ 0`). -/
theorem execCap_fvssCommitted_vssSim_of_cost (C : Finset (Fin n))
    (Z : Environment n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)))
    (hZ : HasPolyRequestCost (vssPartyPort n decF)
      (vssRealNetPort n params.threshold decF decG) Z) :
    Computational.ExecCap (vssPartyPort n decF) (vssBackPort n decF decG)
      (vssRealNetPort n params.threshold decF decG) (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) C Z := by
  refine ⟨?_, protocolCap_fvss n dealer (fun s => s • g) decF decG _ C Z⟩
  obtain ⟨B, hB, hZB⟩ := hZ
  let K := max (maxEncLen codec) (maxCommitLen params.threshold encG)
  let R0 := vssReplyConst n decF
  let M (e : EnvParam) := B (e.secParam, e.aux) + K
  let partyP := vssPartyPort n decF
  let realP := vssRealNetPort n params.threshold decF decG
  let idealP := vssIdealNetPort n decF decG
  let iE := WordInterface.exec partyP realP
  refine ⟨fun e => 4 * M e + R0, by realize_ppt [M, K, R0], fun e _ oracle sO s0 hs0 => ?_⟩
  have hs0' : NetBounded encG (M e) s0.net :=
    (show s0 = { net := VSSNetState.init n dealer F G params.threshold e.secParam C } from
      (PMF.mem_support_pure_iff _ _).mp hs0) ▸
      netBounded_init n dealer F G params.threshold e.secParam C encG (M e)
  refine repliesFitOn_of_queriesSatisfy_inv
    (m := liftAdversary (vssSim n dealer F G params g codec e.secParam C))
    oracle (fun q => (iE.request q).length ≤ M e)
    (fun s : VSSSimState n F G params => NetBounded encG (M e) s.net)
    (fun q s _ r s' _ hq hs hx => ?_)
    _ ((queriesSatisfy_of_cost iE (hZB e.secParam e.aux)).mono fun _ h =>
      h.trans (Nat.le_add_right _ _)) s0 hs0' sO
  have hy := ProbOracleComp.mem_support_of_mem oracle hx
  rcases q with pq | q
  · obtain ⟨w, hw⟩ := mem_support_lowerWith_liftAdversary_inl partyP idealP
      (vssSim n dealer F G params g codec e.secParam C) e.replyBound pq s hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have hr := length_vssParty_reply_le n decF
      (partyP.replyDecoder.decode (w.take e.replyBound))
    refine ⟨?_, hs⟩
    change ((vssPartyPort n decF).reply _).length ≤ 4 * M e + vssReplyConst n decF
    omega
  · have hm := (support_lowerWith_liftRightProgram (WordInterface.net partyP)
      (WordInterface.net idealP) e.replyBound
      (((vssSim n dealer F G params g codec e.secParam C).handle q).run s)).subset hy
    exact (simHandle_step_bounds decF decG ⟨dealer, params, g, codec, e.secParam, C⟩ q s (r, s')
      (ProbOracleComp.support_lowerWith_subset _ _ _ hm)).2 (M e)
      ((le_max_left _ _).trans (Nat.le_add_left K _))
      ((le_max_right _ _).trans (Nat.le_add_left K _)) hs
      fun _ hsq => subQAdmits_of_realNet_le n params.threshold decF decG codec (hsq ▸ hq)

/-- Ideal-side `Computational.ExecCap` for `(fvssCommitted, compSim vssSim A)` via
`Computational.adversaryCap_compSim_of_inv` (no `SteadyAdversaryAdmissible`, dyadic hypothesis,
polytime `codec.dec`, or `g ≠ 0`). -/
theorem execCap_fvssCommitted_compSim_vssSim_of_cost {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hA : A.IsPPT (vssRealNetPort n params.threshold decF decG) control)
    (hACost : AdversaryRequestCostBounded (vssRealNetPort n params.threshold decF decG) control A)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput F) (VSSOutput F) Q R)
    (hZ : HasPolyRequestCost (vssPartyPort n decF) control Z) :
    Computational.ExecCap (vssPartyPort n decF) (vssBackPort n decF decG) control
      (fvssCommitted n dealer F G g).toProtocol
      (compSim (vssSim n dealer F G params g codec) A) C Z := by
  refine ⟨?_, protocolCap_fvss n dealer (fun s => s • g) decF decG _ C Z⟩
  obtain ⟨B, hB, hZB⟩ := hZ
  obtain ⟨budget, hpoly, hsends⟩ := hACost
  obtain ⟨cM, dM, hcdM⟩ := hpoly.exists_le
  let KC := Nat.card (Finset (Fin n))
  let K := max (maxEncLen codec) (maxCommitLen params.threshold encG)
  let R0 := vssReplyConst n decF
  let M (e : EnvParam) := cM * (4 * e.secParam + (2 * KC + 6) + B (e.secParam, e.aux)) ^ dM + K
  let realP := vssRealNetPort n params.threshold decF decG
  refine Computational.adversaryCap_compSim_of_inv (vssPartyPort n decF) realP
    (vssIdealNetPort n decF decG) control hA C Z hB hZB
    (fun e sD => NetBounded encG (M e) sD.net) (fun e q => (realP.query q).length ≤ M e)
    (fun e => 4 * M e + R0) (by realize_ppt [M, KC, K, R0])
    (fun e sD hsD =>
      (show sD = { net := VSSNetState.init n dealer F G params.threshold e.secParam C } from
        (PMF.mem_support_pure_iff _ _).mp hsD) ▸
        netBounded_init n dealer F G params.threshold e.secParam C encG (M e))
    (fun e q sD y hsD hq hy =>
      (simHandle_step_bounds decF decG ⟨dealer, params, g, codec, e.secParam, C⟩ q sD y
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2 (M e)
        ((le_max_left _ _).trans (Nat.le_add_left K _))
        ((le_max_right _ _).trans (Nat.le_add_left K _)) hsD
        fun _ hsq => subQAdmits_of_realNet_le n params.threshold decF decG codec (hsq ▸ hq))
    fun e q sA hq => ?_
  have hst := hsends ⟨e.secParam, 0, C⟩ (control.query q) sA
  rw [control.queryDecoder.decode_enc] at hst
  have hcor : (encFinite (Finset (Fin n)) C).length < KC := length_encFinite_lt C
  exact queriesSatisfy_of_cost (WordInterface.net realP) (hst.mono
    (((hcdM (⟨e.secParam, 0, C⟩, control.query q)).trans (Nat.mul_le_mul_left cM
      (Nat.pow_le_pow_left (by enc_len [encPPTParam_apply, encPPTParamFields]) dM))).trans
      (Nat.le_add_right _ K)))

/-- Uniform closed strict-PPT output law for untruncated ideal execution
`exec (fvssCommitted ...).toProtocol (vssSim ...) C Z` (via `isPPT_exec_of_cost`; all `C`, no
`g ≠ 0`). -/
theorem isPPT_ideal_exec_vss_dummy_execCut
    (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k) (C : Finset (Fin n))
    {Z : Environment n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))}
    (hZ : Z.IsPPT (vssPartyPort n decF) (vssRealNetPort n params.threshold decF decG))
    (hZCost : HasPolyRequestCost (vssPartyPort n decF)
      (vssRealNetPort n params.threshold decF decG) Z) :
    IsPPT encBool (fun κ z => exec (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) C Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex (vssInputPort decF))
    (fvss_isPPT n dealer (fun s => s • g) decF decG).toProtocol
    (vssSim_isPPT n dealer params g codec decF decG hdec hdyad)
    (adversaryRequestCostBounded_vssSim n dealer params g codec decF decG) C hZ hZCost

/-- Uniform closed strict-PPT output law for untruncated ideal execution
`exec (fvssCommitted ...).toProtocol (compSim vssSim A) C Z` (all `C`, no `g ≠ 0`, no
`SteadyAdversaryAdmissible`). -/
theorem isPPT_ideal_exec_vss_execCut
    (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hA : A.IsPPT (vssRealNetPort n params.threshold decF decG) control)
    (hACost : AdversaryRequestCostBounded (vssRealNetPort n params.threshold decF decG) control A)
    (C : Finset (Fin n)) {Z : Environment n (VSSInput F) (VSSOutput F) Q R}
    (hZ : Z.IsPPT (vssPartyPort n decF) control)
    (hZCost : HasPolyRequestCost (vssPartyPort n decF) control Z) :
    IsPPT encBool (fun κ z => exec (fvssCommitted n dealer F G g).toProtocol
      (compSim (vssSim n dealer F G params g codec) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := vssPartyPort n decF)).replyCapOn_of_cost C Z hZCost
  have hAZ := hZ.absorbAdversary_of_reachable hA C hcapA
  have hcostAZ := hasPolyRequestCost_absorbAdversary (vssPartyPort n decF)
    (vssRealNetPort n params.threshold decF decG) control hACost C Z hZCost
  exact (isPPT_ideal_exec_vss_dummy_execCut n dealer params g codec decF decG hdec hdyad C
    hAZ hcostAZ).congr fun κ z => by rw [exec_compSim]

/-- Uniform closed strict-PPT output law for untruncated real execution
`exec (vssProtocol ...) A C Z` (via `isPPT_exec_of_cost`; all `C`, no `g ≠ 0`, no
`SteadyAdversaryAdmissible`). -/
theorem isPPT_real_exec_vss_execCut
    (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hA : A.IsPPT (vssRealNetPort n params.threshold decF decG) control)
    (hACost : AdversaryRequestCostBounded (vssRealNetPort n params.threshold decF decG) control A)
    (C : Finset (Fin n)) {Z : Environment n (VSSInput F) (VSSOutput F) Q R}
    (hZ : Z.IsPPT (vssPartyPort n decF) control)
    (hZCost : HasPolyRequestCost (vssPartyPort n decF) control Z) :
    IsPPT encBool (fun κ z => exec (vssProtocol n dealer F G params g codec) A C Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex (vssInputPort decF))
    (vssProtocol_isPPT n dealer params g codec decF decG hdec hdyad) hA hACost C hZ hZCost

end CapsAndExec

/-! ### 6. Exact `0`-error `Profile.execCut` concrete and asymptotic emulation -/

section Emulation

private theorem advantage_sampled_le_zero {x y : Computational.Run}
    (draw : Computational.Sampler) (κ : ℕ) (h : ∀ z, (x κ z).eval = (y κ z).eval) :
    Game.advantage (Computational.sampled x draw κ) (Computational.sampled y draw κ) ≤ 0 := by
  have heq : Computational.sampled x draw κ = Computational.sampled y draw κ :=
    congrArg (PMF.bind _) (funext h)
  rw [heq, Game.advantage_self]

variable (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
  [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] [Finite G]
  (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
  {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
  (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
  (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k)

include hg hdec hdyad

/-- Exact `0`-error `RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing
`dummyAdversary` with `vssSim` from `vssExecCutSource` into `vssExecCutTarget` (`Profile.execCut`)
at any reply-cap floor `minCap` (`#10521`, `#8377`). Fixed-instance, dyadic-sampling,
`VSSCorruptAdmissible`, and `HasPolyRequestCost`; not unrestricted `Computational.Realizes` or ITM
UC [Canetti2020]. -/
theorem vss_execCut_dummy_concreteWitness (minCap : ℕ → ℕ) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (vssPartyPort n decF)
        (vssRealNetPort n params.threshold decF decG)
        (vssExecCutSource n dealer params.threshold decF decG
          (vssRealNetPort n params.threshold decF decG)) minCap)
      (Computational.ConcreteProfile.ofRuntime (vssPartyPort n decF)
        (vssRealNetPort n params.threshold decF decG)
        (vssExecCutTarget n dealer g decF decG
          (vssRealNetPort n params.threshold decF decG)) minCap)
      (vssProtocol n dealer F G params g codec) (fvssCommitted n dealer F G g).toProtocol
      (dummyAdversary n _ _) (vssSim n dealer F G params g codec)
      (fun _ r => r) (fun _ _ => 0) where
  eligible := ⟨vssSim_isPPT n dealer params g codec decF decG hdec hdyad, trivial⟩
  carry _ _ C Z _ := fun ⟨⟨hcost, _⟩, hmin, hrt⟩ =>
    ⟨execCap_fvssCommitted_vssSim_of_cost n dealer params g codec decF decG C Z hcost, hmin, hrt⟩
  bound κ _ C Z draw := fun ⟨⟨_, hC, hSum⟩, _⟩ =>
    advantage_sampled_le_zero draw κ fun z => by
      rw [exec_dummyAdversary]
      exact eval_exec_vssProtocol_eq_ideal dealer params hg codec κ C hC hSum (Z κ z)

/-- Exact `0`-error `RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any
`vssExecCutSource`-eligible (`SteadyAdversaryAdmissible`) adversary `A` with `compSim vssSim A`
into `vssExecCutTarget` (`Profile.execCut`) at any reply-cap floor `minCap` (`#10521`, `#8377`,
`#5293`). Same model boundary as `vss_execCut_dummy_concreteWitness`. -/
theorem vss_execCut_concreteWitness {Q R : Type} (control : WordPort Q R) (minCap : ℕ → ℕ)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hA : (vssExecCutSource n dealer params.threshold decF decG control).Eligible control A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (vssPartyPort n decF) control
        (vssExecCutSource n dealer params.threshold decF decG control) minCap)
      (Computational.ConcreteProfile.ofRuntime (vssPartyPort n decF) control
        (vssExecCutTarget n dealer g decF decG control) minCap)
      (vssProtocol n dealer F G params g codec) (fvssCommitted n dealer F G g).toProtocol
      A (compSim (vssSim n dealer F G params g codec) A)
      (fun _ r => r) (fun _ _ => 0) where
  eligible := ⟨hA.2.isPPT_compSim (vssSim_isPPT n dealer params g codec decF decG hdec hdyad),
    trivial⟩
  carry _ _ C Z _ := fun ⟨⟨hcost, _⟩, hmin, hrt⟩ =>
    ⟨execCap_fvssCommitted_compSim_vssSim_of_cost n dealer params g codec decF decG control
      hA.1 hA.2.requestCostBounded C Z hcost, hmin, hrt⟩
  bound κ _ C Z draw := fun ⟨⟨_, hC, hSum⟩, _⟩ =>
    advantage_sampled_le_zero draw κ fun z => by
      rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim]
      exact eval_exec_vssProtocol_eq_ideal dealer params hg codec κ C hC hSum
        (absorbAdversary C A Z κ z)

/-- Exact `0`-error `RuntimeBudget`-indexed `Computational.ConcreteEmulates` of `fvssCommitted` by
`vssProtocol` from `vssExecCutSource` into `vssExecCutTarget` (`Profile.execCut`) with identity
cost transformer (`#10521`, `#8377`, `#5293`). -/
theorem vss_execCut_concreteEmulates {Q R : Type} (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (vssPartyPort n decF) control
        (vssExecCutSource n dealer params.threshold decF decG control) minCap)
      (Computational.ConcreteProfile.ofRuntime (vssPartyPort n decF) control
        (vssExecCutTarget n dealer g decF decG control) minCap)
      (vssProtocol n dealer F G params g codec) (fvssCommitted n dealer F G g).toProtocol
      (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, vss_execCut_concreteWitness n dealer params hg codec decF decG hdec hdyad
    control minCap hA⟩

/-- Asymptotic `Computational.Witness` pairing `dummyAdversary` with `vssSim` into
`vssExecCutTarget` (`Profile.execCut`), recovered from `vss_execCut_dummy_concreteWitness`. -/
theorem vss_execCut_dummy_witness :
    Computational.Witness (vssPartyPort n decF) (vssRealNetPort n params.threshold decF decG)
      (vssExecCutSource n dealer params.threshold decF decG
        (vssRealNetPort n params.threshold decF decG))
      (vssExecCutTarget n dealer g decF decG (vssRealNetPort n params.threshold decF decG))
      (vssProtocol n dealer F G params g codec) (fvssCommitted n dealer F G g).toProtocol
      (dummyAdversary n _ _) (vssSim n dealer F G params g codec) :=
  (vss_execCut_dummy_concreteWitness n dealer params hg codec decF decG hdec hdyad
    (fun _ => 0)).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Asymptotic `Computational.Witness` pairing any `vssExecCutSource`-eligible adversary `A` with
`compSim vssSim A` into `vssExecCutTarget` (`Profile.execCut`), recovered from
`vss_execCut_concreteWitness`. -/
theorem vss_execCut_witness {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hA : (vssExecCutSource n dealer params.threshold decF decG control).Eligible control A) :
    Computational.Witness (vssPartyPort n decF) control
      (vssExecCutSource n dealer params.threshold decF decG control)
      (vssExecCutTarget n dealer g decF decG control)
      (vssProtocol n dealer F G params g codec) (fvssCommitted n dealer F G g).toProtocol
      A (compSim (vssSim n dealer F G params g codec) A) :=
  (vss_execCut_concreteWitness n dealer params hg codec decF decG hdec hdyad control
    (fun _ => 0) hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Asymptotic `Computational.EmulatesOn` of `fvssCommitted` by `vssProtocol` from
`vssExecCutSource` into `vssExecCutTarget` (`Profile.execCut`), recovered from
`vss_execCut_concreteEmulates` (`#10521`, `#8377`, `#5293`). Not unrestricted
`Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC [Canetti2020]. -/
theorem vss_execCut_emulatesOn {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (vssPartyPort n decF) control
      (vssExecCutSource n dealer params.threshold decF decG control)
      (vssExecCutTarget n dealer g decF decG control)
      (vssProtocol n dealer F G params g codec) (fvssCommitted n dealer F G g).toProtocol :=
  (vss_execCut_concreteEmulates n dealer params hg codec decF decG hdec hdyad control
    (fun _ => 0)).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

end Emulation

/-! ### 7. Lifted `1 / 2` separation against `fvssHiding` -/

section HidingSeparation

private def commitLeakPred {n : ℕ} {F G : Type} [DecidableEq G] {t : ℕ} (g : G) :
    VSSRealR n F G t → Bool
  | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
  | _ => false

/-- `commitLeakEnv` is uniform strict PPT on `(vssPartyPort n decF, vssRealNetPort n t decF decG)`
for any `F` and `G` (no finiteness, dyadic hypothesis, or `ShareCodec`; fixed-instance in
`(n, t, F, G, g)`). -/
theorem commitLeakEnv_isPPT (n : ℕ) [NeZero n] (dealer : Fin n) (t : ℕ) {F G : Type}
    [Field F] [DecidableEq G] (g : G)
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    (commitLeakEnv n dealer F G t g).IsPPT (vssPartyPort n decF)
      (vssRealNetPort n t decF decG) := by
  let realP := vssRealNetPort n t decF decG
  let iE := WordInterface.exec (vssPartyPort n decF) realP
  let eVec := encFinFn (t + 1) encG
  let eCom := (broadcastBackPort n (Decoder.finFn (t + 1) decG)).reply
  let eStat := encProd (encSilentOption eVec)
    (encProd (encSilentOption (encSilentOption eVec)) (encBroadcastPartySet n))
  have hpred : ComputableInPolyTime (commitLeakPred (n := n) (F := F) (t := t) g)
      realP.reply encBool :=
    (ComputableInPolyTime.sumElim (.const false) (.sumElim (.const false) (.sumElim (.const false)
      ((ComputableInPolyTime.sumElim (encB := encSum smtBack.reply
          (encSum (broadcastBackPort n .bool).reply
            (encSum (broadcastBackPort n (Decoder.finFn n decF.option)).reply
              (broadcastBackPort n decF).reply)))
        (((ComputableInPolyTime.of_eq (f := BroadcastBackR.equivOption n (Fin (t + 1) → G))
          fun _ => rfl).optionElimWithInput (fallback := fun _ => false) (.const false)
          (body := fun _ st => st.1.elim false fun C_vec => decide (C_vec 0 = g))
          (((ComputableInPolyTime.fst _ _).comp (.snd eCom eStat)).optionElimWithInput
            (body := fun _ C_vec => decide (C_vec 0 = g)) (.const false)
            (ComputableInPolyTime.decide_eq'
              ((ComputableInPolyTime.finFn_apply encG 0).comp (.snd (encProd eCom eStat) eVec))
              (.const g)))))
        (.const false)).comp
        (ComputableInPolyTime.of_eq (f := fun (br : VSSNetBackR n F G t) => match br with
          | .commitR r => .inl r | .shareR r => .inr (.inl r)
          | .complainR r => .inr (.inr (.inl r)) | .resolveR r => .inr (.inr (.inr (.inl r)))
          | .openR r => .inr (.inr (.inr (.inr r)))) fun br => by cases br <;> rfl))))).of_enc_eq
      fun r => by
        rcases r with _ | _ | _ | (_ | _ | _ | _ | _)
        all_goals try rfl
        rename_i cr
        cases cr with | ack => rfl | status c _ _ => cases c <;> rfl
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  let body (k : Fin 2) : ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F)
      (VSSRealQ n F G t) (VSSRealR n F G t)) Bool := do
    let _ ← queryParty dealer (.deal (if decide (k.val = 0) then 1 else 0))
    let _ ← queryAdv (.inr (.inl .stepDealer))
    pure (decide (commitLeakPred g (← queryAdv (.inr (.inr (.inr (.commitB .poll))))) =
      decide (k.val = 0)))
  have hcont := IsOraclePPTOn.finite_cases (ComputableInPolyTime.snd encEnvParam (encFinite _))
    (branch := fun (k : Fin 2) (z : EnvParam × Fin 2) =>
      ProbOracleComp.lowerWith iE z.1.replyBound (body k)) fun k => by
    have hb := iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun _ : EnvParam => .inl (dealer, .deal (if decide (k.val = 0) then 1 else 0)))
      (.const _) (.const _) hlim
      (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ : EnvParam => .inr (.inr (.inl .stepDealer)))
        (.const _) (.const _) hlim
        (iE.isOraclePPTOn_lowerWith_queryBind
          (q := fun _ : EnvParam => .inr (.inr (.inr (.inr (.commitB .poll)))))
          (k := fun _ w => pure (decide
            (commitLeakPred g (realP.replyDecoder.decode w) = decide (k.val = 0))))
          (.const _) (.const _) hlim (iE.isOraclePPTOn_lowerWith_pure (eb := encBool)
            (lim := fun p : EnvParam × List Bool => p.1.replyBound) (.decide_eq'
            (hpred.comp (realP.replyDecoder.computableInPolyTime.comp (.snd _ _))) (.const _)))))
    refine (hb.preprocess (.fst encEnvParam _)).congr fun _ _ _ _ => ?_
    simp [body, queryParty, queryAdv, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      realP.replyDecoder.decode_enc]
  exact (iE.isOraclePPTOn_lowerWith_sampleBind (lim := EnvParam.replyBound)
    (k := fun _ k => body k) (isPPTOn_fixedDyadicDraw encEnvParam 1 isDyadicDraw_one) hcont).congr
    fun _ _ _ _ => rfl

/-- `commitLeakEnv` has a constant `HasPolyRequestCost` bound. -/
theorem commitLeakEnv_hasPolyRequestCost (n : ℕ) [NeZero n] (dealer : Fin n) (t : ℕ)
    {F G : Type} [Field F] [DecidableEq G] (g : G)
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    HasPolyRequestCost (vssPartyPort n decF) (vssRealNetPort n t decF decG)
      (commitLeakEnv n dealer F G t g) := by
  let iE := WordInterface.exec (vssPartyPort n decF) (vssRealNetPort n t decF decG)
  let c1 := max (iE.requestCost (.inr (.inl (dealer, .deal (1 : F)))))
    (iE.requestCost (.inr (.inl (dealer, .deal (0 : F)))))
  let c2 := iE.requestCost (.inr (.inr (.inr (.inl .stepDealer))))
  let c3 := iE.requestCost (.inr (.inr (.inr (.inr (.inr (.commitB .poll))))))
  refine ⟨fun _ => c1 + c2 + c3, .const _, fun _ _ => ?_⟩
  dsimp only [commitLeakEnv, queryParty, queryAdv, ProbOracleComp.sample, ProbComp.unifFin,
    ProbOracleComp.query]
  rw [OracleComp.substitute_query]
  refine ((OracleComp.IsCostBounded.query (cost := iE.requestCost) (Sum.inl 1)).bind fun k =>
    ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).mono (m := c1) (by
      cases decide (k.val = 0)
      · exact le_max_right _ _
      · exact le_max_left _ _)).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  dsimp only [iE, WordInterface.requestCost, Sum.elim_inl, c1, c2, c3]
  omega

private theorem advantage_sampled_commitLeakEnv (n : ℕ) (dealer : Fin n) {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (S : ExecAdversary n (VSSInput F) (VSSOutput F) (VSSBackQ n F) (VSSBackR n F Unit)
      (VSSRealQ n F G params.threshold) (VSSRealR n F G params.threshold)) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (vssProtocol n dealer F G params g codec)
        (dummyAdversary n _ _) ∅ (commitLeakEnv n dealer F G params.threshold g))
        (fun _ => pure []) κ)
      (Computational.sampled (exec (fvssHiding n dealer F).toProtocol S ∅
        (commitLeakEnv n dealer F G params.threshold g)) (fun _ => pure []) κ) = 1 / 2 := by
  simpa [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind, ucDummyGame, ucGame,
    commitLeakTest] using
    advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ

variable (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
  [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
  {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)

include hg

/-- Concrete `1 / 2` separation against `fvssHiding` over `RuntimeBudget` (for every polynomially
bounded `minCap` and every target `ConcreteProfile`, including `Profile.execCut` lifted via
`ConcreteProfile.ofRuntime`). Requires neither the dyadic hypothesis nor polytime `codec.dec`. -/
theorem exists_budget_not_vssProtocol_concreteEmulates_fvssHiding
    (minCap : ℕ → ℕ) (hcap : PolynomiallyBounded minCap) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ {Res : Type*}
        (tgt : Computational.ConcreteProfile n (VSSInput F) (VSSOutput F)
          (VSSBackQ n F) (VSSBackR n F Unit)
          (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
          (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) Res)
        (Φ : ℕ → Computational.RuntimeBudget → Res)
        (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ),
        ε κ (budget κ) < 1 / 2 →
        ¬ Computational.ConcreteEmulates
            (Computational.ConcreteProfile.ofRuntime (vssPartyPort n decF)
              (vssRealNetPort n params.threshold decF decG)
              (vssExecCutSource n dealer params.threshold decF decG
                (vssRealNetPort n params.threshold decF decG)) minCap)
            tgt (vssProtocol n dealer F G params g codec)
            (fvssHiding n dealer F).toProtocol Φ ε := by
  obtain ⟨budget, hpoly, hmin, hrt⟩ := Computational.exists_polyRuntimeSchedule
    (commitLeakEnv_isPPT n dealer params.threshold g decF decG)
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn minCap hcap
  refine ⟨budget, hpoly, fun _ _ _ κ hlt hem => ?_⟩
  obtain ⟨S, w⟩ := hem _ (vssExecCutSource_eligible_dummy n dealer params.threshold decF decG)
  have hle := w.bound κ (budget κ) ∅ (commitLeakEnv n dealer F G params.threshold g)
    (fun _ => pure []) ⟨⟨commitLeakEnv_hasPolyRequestCost n dealer params.threshold g decF decG,
      ⟨fun _ => Nat.zero_le _, fun h => (Finset.notMem_empty _ h).elim⟩⟩, hmin κ, hrt κ⟩
  rw [advantage_sampled_commitLeakEnv n dealer params hg codec S κ] at hle
  exact not_lt_of_ge hle hlt

/-- Asymptotic separation against `fvssHiding`: for `g ≠ 0` and every target profile `tgt`
(including `Computational.Profile.execCut ... (fvssHiding n dealer F).toProtocol` and
`Computational.Profile.all`), `vssProtocol` does not `Computational.EmulatesOn` `fvssHiding` from
`vssExecCutSource`. Requires neither the dyadic hypothesis nor polytime `codec.dec`. -/
theorem not_vssProtocol_emulatesOn_fvssHiding
    (tgt : Computational.Profile n (VSSInput F) (VSSOutput F)
      (VSSBackQ n F) (VSSBackR n F Unit)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) :
    ¬ Computational.EmulatesOn (vssPartyPort n decF)
        (vssRealNetPort n params.threshold decF decG)
        (vssExecCutSource n dealer params.threshold decF decG
          (vssRealNetPort n params.threshold decF decG))
        tgt (vssProtocol n dealer F G params g codec) (fvssHiding n dealer F).toProtocol := by
  intro hem
  obtain ⟨S, w⟩ := hem _ (vssExecCutSource_eligible_dummy n dealer params.threshold decF decG)
  have hclose := w.close ∅ (commitLeakEnv n dealer F G params.threshold g)
    ⟨commitLeakEnv_isPPT n dealer params.threshold g decF decG,
      commitLeakEnv_hasPolyRequestCost n dealer params.threshold g decF decG,
      ⟨fun _ => Nat.zero_le _, fun h => (Finset.notMem_empty _ h).elim⟩⟩
  have hneg := hclose (fun _ => pure [])
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have ht : Filter.Tendsto (fun _ : ℕ => (1 / 2 : ℝ≥0)) Filter.atTop (nhds 0) := by
    simpa [advantage_sampled_commitLeakEnv n dealer params hg codec S] using hneg 0
  obtain ⟨_, hκ⟩ := (ht.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2)).exists
  exact lt_irrefl _ hκ

/-- `vssProtocol` does not satisfy unrestricted `Computational.Realizes` for `fvssHiding` at
control port `vssRealNetPort` whenever `g ≠ 0` (no dyadic hypothesis or polytime `codec.dec`). -/
theorem not_vssProtocol_realizes_fvssHiding_comp :
    ¬ Computational.Realizes (vssProtocol n dealer F G params g codec)
        (fvssHiding n dealer F) (vssPartyPort n decF)
        (vssRealNetPort n params.threshold decF decG)
        (vssProtocolNetPort n params.threshold decF decG) (vssBackPort n decF .unit) := by
  intro hreal
  have hem := (Computational.Realizes.iff_emulatesOn.mp hreal).2
  refine not_vssProtocol_emulatesOn_fvssHiding n dealer params hg codec decF decG
    (Computational.Profile.all (vssIdealNetPort n decF .unit)) fun A hA => ?_
  obtain ⟨S, w⟩ := hem A ⟨hA.1, trivial⟩
  exact ⟨S, w.mono id (fun _ _ hZ => ⟨hZ.1, trivial⟩) (fun _ _ _ hT => hT)⟩

end HidingSeparation

end Cslib.Crypto.Protocols.UC.UCVSS

end
