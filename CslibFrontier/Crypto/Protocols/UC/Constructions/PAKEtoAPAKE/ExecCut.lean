/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimClean
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.IdealCap
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.IdealCertificate
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealCap
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealCertificate
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimCertificate
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls

/-!
# Execution-Capped UC Emulation for `(fpake, RO)`-Hybrid `PAKE-to-aPAKE`

This module combines the word ports (`WordPorts.lean`, `PortBounds.lean`), strict-PPT certificates
for the sanitized ideal, real, and simulator proxies (`IdealCertificate.lean`,
`RealCertificate.lean`, `SimCertificate.lean`), minimal-hypothesis `Computational.ProtocolCap`
theorems (`IdealCap.lean`, `RealCap.lean`), and the call-bounded statistical realization bounds in
`Realize.lean` into steadiness-free `Computational.ExecCap` and closed `IsPPT` execution laws, and
`Computational.Profile.execCut`-hardened computational UC emulation for the local programmable-RO
`(fpakeBundle, froBits)`-hybrid `PAKE-to-aPAKE` compiler (`#10521`, `#8377`, `#5293`).

## Main results and hypothesis minimality

* **Steadiness-free `ExecCap` and closed `IsPPT` execution laws:**
  `execCap_selectFapake_of_cost` (only `PolynomiallyBounded keyLen`, no
  `AdversaryRequestCostBounded` on `S`), `execCap_selectFapake_compSim_pakeToApakeSimClean_of_cost`
  (via `Computational.adversaryCap_compSim_of_cost`), `execCap_pakeToApakeLocal_of_cost` (only
  `PolynomiallyBounded` length schedules), `isPPT_ideal_exec_selectFapake_of_cost` (no
  `AdversaryRequestCostBounded` on `S`), `isPPT_ideal_exec_pakeToApake_of_cost`,
  `isPPT_ideal_exec_pakeToApakeSim_of_cost`, and `isPPT_real_exec_pakeToApake_of_cost` require
  neither `SteadyAdversaryAdmissible` nor the eventual lower bounds `κ ≤ saltLen κ`, `κ ≤ outLen κ`,
  `κ ≤ kcLen κ`.
* **`Profile.execCut` emulation:** `pakeToApakeStatic_execCut_dummy_witness`,
  `pakeToApakeStatic_execCut_witness`, and `pakeToApakeStatic_emulatesOn_execCut` emulate
  `(fapakeStaticUniform keyLen).toProtocol` across all four static corruption sets
  `C : Finset (Fin 2)` under `PAKEtoAPAKEParamsEfficient` and eventual lower bounds `κ ≤ saltLen κ`,
  `κ ≤ outLen κ`, `κ ≤ kcLen κ` (no lower bound on `keyLen`). Because `pakeToApakeLocalProtocol`
  (`allowEnvCompromise = true`) does not realize unmodified `fapakeUniform` on `C = {1}` with
  `compromiseFile` (`not_realizes_pakeToApakeLocal_fapake` in `StolenVerifier.lean`),
  `pakeToApakeLocal_execCut_corruptServer_dummy_witness`,
  `pakeToApakeLocal_execCut_corruptServer_witness`, and
  `pakeToApakeLocal_emulatesOn_execCut_corruptServer` separately cover the sound corrupt-server
  regime `0 ∈ C` (`C = {0}` and `C = {0, 1}`) directly against `(fapakeUniform keyLen).toProtocol`.

## Why sanitized proxies are used and `BoundedEmulation` is omitted

* `PPTCertificate.preserve` quantifies over all (including unreachable) states, whereas
  `selectFapake`, `pakeToApakeStaticProtocol`, and `pakeToApakeSim` store `secParam` in state and
  copy stored words (`outcome`, `(salt, rw)`, `.fresh` `PAKEKeyBundle`). The strict-PPT certificates
  therefore live on the sanitized proxies `fapakeCleanProto`, `pakeToApakeLocalClean`, and
  `pakeToApakeSimClean`, which match the original machines in exact evaluated `exec` output law.
* `Computational.BoundedEmulation` is intentionally omitted: `pakeToApakeSimClean` is not globally
  `Machine.IsReplyBounded` (it stores and echoes arbitrary-length `uid` and compromised `kcS`/`kcC`
  words), so certifying `(compSim (pakeToApakeSimClean ...) A).IsPPT` uses
  `SteadyAdversaryAdmissible` (`#5293`) rather than arbitrary `Profile.execCut`-eligible `A`, and
  the strict-PPT protocol certificates hold on the sanitized proxies rather than the unsanitized
  endpoints. All results live in this library's fixed-two-party, static-corruption, pull-based,
  uniform strict-PPT word-port UC model (no equivalence to ITM UC [Canetti2020] is claimed, and no
  computational hardness assumption is used).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeExecCutSource`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeExecCutTarget`: execution-capped source and
  `Profile.execCut` target profiles for `pakeToApakeStaticProtocol` and `fapakeStaticUniform`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeCorruptServerExecCutSource`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeExecCutTarget`: corrupt-server (`0 ∈ C`) source and
  `Profile.execCut` target profiles for `pakeToApakeLocalProtocol` and `fapakeUniform`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeExecCutSource_eligible_dummy`
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.execCap_selectFapake_of_cost`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.execCap_selectFapake_compSim_pakeToApakeSimClean_of_cost`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.execCap_pakeToApakeLocal_of_cost`
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeStatic_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeStatic_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeStatic_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocal_execCut_corruptServer_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocal_execCut_corruptServer_witness`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocal_emulatesOn_execCut_corruptServer`
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isPPT_ideal_exec_selectFapake_of_cost`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isPPT_ideal_exec_pakeToApake_of_cost`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isPPT_ideal_exec_pakeToApakeSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isPPT_real_exec_pakeToApake_of_cost`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Execution-capped profiles -/

/-- Source profile for the `(fpakeBundle, froBits)`-hybrid `PAKE-to-aPAKE` compiler over control
port `control` (`#10521`, `#5293`, `#8377`): `SteadyAdversaryAdmissible` adversaries on
`pakeToApakeRealNetPort` and `HasPolyRequestCost` environments, across all `C : Finset (Fin 2)`. -/
@[expose] noncomputable def pakeToApakeExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R where
  network := pakeToApakeRealNetPort
  adversary A := SteadyAdversaryAdmissible pakeToApakeRealNetPort control A
  tester _ _ Z := HasPolyRequestCost apakePartyPort control Z

/-- `Computational.Profile.execCut`-hardened ideal target profile for
`(fapakeStaticUniform keyLen).toProtocol` over control port `control` (`#10521`). -/
@[expose] def pakeToApakeExecCutTarget (keyLen : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR Q R :=
  Computational.Profile.execCut apakePartyPort apakeBackPort control
    (fapakeStaticUniform keyLen).toProtocol

/-- Corrupt-server (`0 ∈ C`) restriction of `pakeToApakeExecCutSource` for emulating unmodified
`fapakeUniform` with `pakeToApakeLocalProtocol`. -/
@[expose] noncomputable def pakeToApakeCorruptServerExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R :=
  (pakeToApakeExecCutSource control).andTester fun _ C _ => (0 : Fin 2) ∈ C

/-- `Computational.Profile.execCut`-hardened ideal target profile for unmodified
`(fapakeUniform keyLen).toProtocol` over control port `control` (`#10521`). -/
@[expose] def fapakeExecCutTarget (keyLen : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR Q R :=
  Computational.Profile.execCut apakePartyPort apakeBackPort control
    (fapakeUniform keyLen).toProtocol

/-- `dummyAdversary` is eligible under `pakeToApakeExecCutSource pakeToApakeRealNetPort`. -/
theorem pakeToApakeExecCutSource_eligible_dummy :
    (pakeToApakeExecCutSource pakeToApakeRealNetPort).Eligible pakeToApakeRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 pakeToApakeRealNetPort,
    steadyAdversaryAdmissible_dummy 2 pakeToApakeRealNetPort⟩

/-! ### 2. Steadiness-free `ExecCap` theorems -/

/-- Steadiness-free ideal `Computational.ExecCap` for `selectFapake` and any strict-PPT ideal
adversary `S` (no `AdversaryRequestCostBounded` on `S`). -/
theorem execCap_selectFapake_of_cost (allowEnvCompromise : Bool) {keyLen : ℕ → ℕ}
    (hKey : PolynomiallyBounded keyLen) {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR Q R}
    (hS : S.IsPPT apakeIdealNetPort control)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost apakePartyPort control Z) :
    Computational.ExecCap apakePartyPort apakeBackPort control
      (selectFapake allowEnvCompromise keyLen).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := apakePartyPort)).replyCapOn_of_cost C Z hZ,
    protocolCap_selectFapake allowEnvCompromise hKey control S C Z hZ⟩

/-- Steadiness-free ideal `Computational.ExecCap` for `selectFapake` with
`compSim (pakeToApakeSimClean ...) A` for any strict-PPT, `AdversaryRequestCostBounded` adversary
`A` (no `SteadyAdversaryAdmissible` required). -/
theorem execCap_selectFapake_compSim_pakeToApakeSimClean_of_cost (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : A.IsPPT pakeToApakeRealNetPort control)
    (hA_cost : AdversaryRequestCostBounded pakeToApakeRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost apakePartyPort control Z) :
    Computational.ExecCap apakePartyPort apakeBackPort control
      (selectFapake allowEnvCompromise keyLen).toProtocol
      (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost apakePartyPort pakeToApakeRealNetPort
      apakeIdealNetPort control (pakeToApakeSimClean_isPPT hP) hA hA_cost C Z hZ,
    protocolCap_selectFapake allowEnvCompromise
      hP.keyLen_poly.polynomiallyBounded control _ C Z hZ⟩

/-- Steadiness-free real `Computational.ExecCap` for the composed `(fpakeBundle, froBits)`-hybrid
protocol assuming only `PolynomiallyBounded` length schedules, `A.IsPPT`,
`AdversaryRequestCostBounded`, and `HasPolyRequestCost`. -/
theorem execCap_pakeToApakeLocal_of_cost (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : PolynomiallyBounded saltLen) (hOut : PolynomiallyBounded outLen)
    (hKey : PolynomiallyBounded keyLen) (hKc : PolynomiallyBounded kcLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : A.IsPPT pakeToApakeRealNetPort control)
    (hA_cost : AdversaryRequestCostBounded pakeToApakeRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost apakePartyPort control Z) :
    Computational.ExecCap apakePartyPort pakeToApakeLocalNetPort control
      (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen)) A C Z :=
  ⟨(hA.liftAdversary (party := apakePartyPort)).replyCapOn_of_cost C Z hZ,
    protocolCap_pakeToApakeLocal allowEnvCompromise hSalt hOut hKey hKc control hA_cost C Z hZ⟩

/-! ### 3. `Profile.execCut`-hardened UC emulation -/

private theorem close_of_dummy_error {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
    {X : Protocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR}
    {F : Protocol 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR}
    {C : Finset (Fin 2)}
    {Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)}
    (hZ : HasPolyRequestCost apakePartyPort pakeToApakeRealNetPort Z)
    (hadv : ∀ κ z qZ, (Z κ z).IsQueryBounded qZ →
      Game.advantage (exec X (dummyAdversary 2 _ _) C Z κ z).eval
        (exec F (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z).eval ≤
        pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ) :
    Computational.Close (exec X (dummyAdversary 2 _ _) C Z)
      (exec F (pakeToApakeSimClean saltLen outLen keyLen kcLen) C Z) := by
  intro draw hdraw
  obtain ⟨q, hqPoly, hq⟩ := exists_polynomiallyBounded_calls_of_requestCost hZ hdraw
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hqPoly
  let pZ : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  refine negligible_of_le (negligible_pakeToApakeLocalDummyError hSalt hOut hKc pZ) fun κ => ?_
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  rw [eval_exec_pakeToApakeSimClean_eq]
  have hpZ : q κ ≤ pZ.eval κ := by simpa [pZ] using hcd κ
  exact hadv κ z (pZ.eval κ) ((hq κ z hz).mono hpZ)

/-- `Profile.execCut`-hardened dummy-adversary witness for `pakeToApakeStaticProtocol` realizing
`(fapakeStaticUniform keyLen).toProtocol` via `pakeToApakeSimClean` across all `C : Finset (Fin 2)`
(no lower bound on `keyLen`). -/
theorem pakeToApakeStatic_execCut_dummy_witness {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ) :
    Computational.Witness apakePartyPort pakeToApakeRealNetPort
      (pakeToApakeExecCutSource pakeToApakeRealNetPort)
      (pakeToApakeExecCutTarget keyLen pakeToApakeRealNetPort)
      (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (pakeToApakeSimClean saltLen outLen keyLen kcLen) :=
  ⟨⟨pakeToApakeSimClean_isPPT hP, trivial⟩,
    fun C Z hZ => ⟨hZ.1, execCap_selectFapake_of_cost false
      hP.keyLen_poly.polynomiallyBounded pakeToApakeRealNetPort
      (pakeToApakeSimClean_isPPT hP) C Z hZ.2⟩,
    fun C Z hZ => close_of_dummy_error hSalt hOut hKc hZ.2 fun κ z _ hq =>
      advantage_pakeToApakeStatic_dummy_le saltLen outLen keyLen kcLen C Z κ z hq⟩

/-- `Profile.execCut`-hardened witness pairing any `pakeToApakeExecCutSource`-eligible adversary `A`
with `compSim (pakeToApakeSimClean ...) A` across all `C : Finset (Fin 2)` and any control port. -/
theorem pakeToApakeStatic_execCut_witness {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : (pakeToApakeExecCutSource control).Eligible control A) :
    Computational.Witness apakePartyPort control
      (pakeToApakeExecCutSource control) (pakeToApakeExecCutTarget keyLen control)
      (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen).toProtocol
      A (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) :=
  (pakeToApakeStatic_execCut_dummy_witness hP hSalt hOut hKc).of_dummy
    ⟨isPPT_compSim_pakeToApakeSimClean hP hA.2, trivial⟩
    (fun C Z hZ =>
      ⟨hZ.1.absorbAdversary_of_reachable hA.1 C
          ((hA.1.liftAdversary (party := apakePartyPort)).replyCapOn_of_cost C Z hZ.2),
        hasPolyRequestCost_absorbAdversary apakePartyPort pakeToApakeRealNetPort control
          hA.2.requestCostBounded C Z hZ.2⟩)
    (fun C Z hZ _ =>
      ⟨hZ.1, execCap_selectFapake_compSim_pakeToApakeSimClean_of_cost false hP control
        hA.1 hA.2.requestCostBounded C Z hZ.2⟩)

/-- `Profile.execCut`-hardened computational UC emulation of `(fapakeStaticUniform keyLen)` by
`pakeToApakeStaticProtocol` across all four static corruption sets `C : Finset (Fin 2)` and every
control port `control` (`#10521`, `#8377`, `#5293`, no lower bound on `keyLen`). -/
theorem pakeToApakeStatic_emulatesOn_execCut {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn apakePartyPort control
      (pakeToApakeExecCutSource control) (pakeToApakeExecCutTarget keyLen control)
      (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen).toProtocol :=
  fun _ hA => ⟨_, pakeToApakeStatic_execCut_witness hP hSalt hOut hKc control hA⟩

/-- `Profile.execCut`-hardened dummy-adversary witness for `pakeToApakeLocalProtocol` directly
against unmodified `(fapakeUniform keyLen).toProtocol` in the corrupt-server regime `0 ∈ C`. -/
theorem pakeToApakeLocal_execCut_corruptServer_dummy_witness {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ) :
    Computational.Witness apakePartyPort pakeToApakeRealNetPort
      (pakeToApakeCorruptServerExecCutSource pakeToApakeRealNetPort)
      (fapakeExecCutTarget keyLen pakeToApakeRealNetPort)
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (pakeToApakeSimClean saltLen outLen keyLen kcLen) := by
  refine ⟨⟨pakeToApakeSimClean_isPPT hP, trivial⟩,
    fun C Z hZ => ⟨hZ.1, execCap_selectFapake_of_cost true
      hP.keyLen_poly.polynomiallyBounded pakeToApakeRealNetPort
      (pakeToApakeSimClean_isPPT hP) C Z hZ.2.1⟩,
    fun C Z hZ => close_of_dummy_error hSalt hOut hKc hZ.2.1 fun κ z _ hq => ?_⟩
  have h0 : (0 : Fin 2) ∈ C := hZ.2.2
  by_cases h1 : (1 : Fin 2) ∈ C
  · have hC : C = {0, 1} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hC
    exact (advantage_pakeToApakeLocal_fapake_corruptBoth saltLen outLen keyLen kcLen Z κ z).le.trans
      zero_le
  · have hC : C = {0} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hC
    exact advantage_pakeToApakeLocal_fapake_corruptServer saltLen outLen keyLen kcLen Z κ z hq

/-- `Profile.execCut`-hardened witness for `pakeToApakeLocalProtocol` against unmodified
`(fapakeUniform keyLen).toProtocol` in the corrupt-server regime `0 ∈ C`. -/
theorem pakeToApakeLocal_execCut_corruptServer_witness {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : (pakeToApakeCorruptServerExecCutSource control).Eligible control A) :
    Computational.Witness apakePartyPort control
      (pakeToApakeCorruptServerExecCutSource control) (fapakeExecCutTarget keyLen control)
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol
      A (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) :=
  (pakeToApakeLocal_execCut_corruptServer_dummy_witness hP hSalt hOut hKc).of_dummy
    ⟨isPPT_compSim_pakeToApakeSimClean hP hA.2, trivial⟩
    (fun C Z hZ =>
      ⟨hZ.1.absorbAdversary_of_reachable hA.1 C
          ((hA.1.liftAdversary (party := apakePartyPort)).replyCapOn_of_cost C Z hZ.2.1),
        hasPolyRequestCost_absorbAdversary apakePartyPort pakeToApakeRealNetPort control
          hA.2.requestCostBounded C Z hZ.2.1, hZ.2.2⟩)
    (fun C Z hZ _ =>
      ⟨hZ.1, execCap_selectFapake_compSim_pakeToApakeSimClean_of_cost true hP control
        hA.1 hA.2.requestCostBounded C Z hZ.2.1⟩)

/-- `Profile.execCut`-hardened computational UC emulation of unmodified `(fapakeUniform keyLen)` by
`pakeToApakeLocalProtocol` in the corrupt-server regime `0 ∈ C` (`#10521`, `#8377`, `#5293`). -/
theorem pakeToApakeLocal_emulatesOn_execCut_corruptServer {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn apakePartyPort control
      (pakeToApakeCorruptServerExecCutSource control) (fapakeExecCutTarget keyLen control)
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol :=
  fun _ hA => ⟨_, pakeToApakeLocal_execCut_corruptServer_witness hP hSalt hOut hKc control hA⟩

/-! ### 4. Closed steadiness-free `IsPPT` execution laws -/

/-- Closed steadiness-free strict-PPT output law for untruncated ideal execution of `selectFapake`
with any strict-PPT adversary `S` (no `AdversaryRequestCostBounded` on `S`, no steadiness, no lower
bound on `keyLen`). -/
theorem isPPT_ideal_exec_selectFapake_of_cost (allowEnvCompromise : Bool) {keyLen : ℕ → ℕ}
    (hKey : ComputableInPolyTime keyLen encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR Q R}
    (hS : S.IsPPT apakeIdealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT apakePartyPort control)
    (hZ_cost : HasPolyRequestCost apakePartyPort control Z) :
    IsPPT encBool (fun κ z =>
      exec (selectFapake allowEnvCompromise keyLen).toProtocol S C Z κ z) :=
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex apakeIOPort)
    (fapakeCleanProto_isPPT allowEnvCompromise hKey) hS hZ C
    ((hS.liftAdversary (party := apakePartyPort)).replyCapOn_of_cost C Z hZ_cost)
    (protocolCap_fapakeCleanProto allowEnvCompromise
      hKey.polynomiallyBounded control S C Z hZ_cost)).congr
    (eval_exec_fapakeCleanProto_eq allowEnvCompromise keyLen S C Z)

/-- Closed steadiness-free strict-PPT output law for untruncated ideal execution of `selectFapake`
with `compSim (pakeToApakeSimClean ...) A` (no `SteadyAdversaryAdmissible`, no eventual lower
bounds on the length schedules). -/
theorem isPPT_ideal_exec_pakeToApake_of_cost (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : A.IsPPT pakeToApakeRealNetPort control)
    (hA_cost : AdversaryRequestCostBounded pakeToApakeRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT apakePartyPort control)
    (hZ_cost : HasPolyRequestCost apakePartyPort control Z) :
    IsPPT encBool (fun κ z =>
      exec (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z κ z) :=
  (isPPT_ideal_exec_selectFapake_of_cost allowEnvCompromise hP.keyLen_poly pakeToApakeRealNetPort
    (pakeToApakeSimClean_isPPT hP) C
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := apakePartyPort)).replyCapOn_of_cost C Z hZ_cost))
    (hasPolyRequestCost_absorbAdversary apakePartyPort pakeToApakeRealNetPort control
      hA_cost C Z hZ_cost)).congr
    fun κ z => congrArg ProbComp.eval (exec_compSim _ _ A C Z κ z).symm

/-- Closed steadiness-free strict-PPT output law for untruncated ideal execution of `selectFapake`
with the unsanitized composed simulator `compSim (pakeToApakeSim ...) A`. -/
theorem isPPT_ideal_exec_pakeToApakeSim_of_cost (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : A.IsPPT pakeToApakeRealNetPort control)
    (hA_cost : AdversaryRequestCostBounded pakeToApakeRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT apakePartyPort control)
    (hZ_cost : HasPolyRequestCost apakePartyPort control Z) :
    IsPPT encBool (fun κ z =>
      exec (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) C Z κ z) :=
  (isPPT_ideal_exec_pakeToApake_of_cost allowEnvCompromise hP control hA hA_cost C hZ
    hZ_cost).congr fun κ z => by
    rw [exec_compSim, exec_compSim, eval_exec_pakeToApakeSimClean_eq]

/-- Closed steadiness-free strict-PPT output law for untruncated real execution of the composed
`(fpakeBundle, froBits)`-hybrid protocol (`false` = `pakeToApakeStaticProtocol`, `true` =
`pakeToApakeLocalProtocol`, no `SteadyAdversaryAdmissible`, no eventual lower bounds). -/
theorem isPPT_real_exec_pakeToApake_of_cost (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : A.IsPPT pakeToApakeRealNetPort control)
    (hA_cost : AdversaryRequestCostBounded pakeToApakeRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT apakePartyPort control)
    (hZ_cost : HasPolyRequestCost apakePartyPort control Z) :
    IsPPT encBool (fun κ z =>
      exec (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen)) A C Z κ z) :=
  (isPPT_exec_of_cost (WordPort.computable_partyIndex apakeIOPort)
    (pakeToApakeLocalClean_isPPT allowEnvCompromise hP) hA hA_cost C hZ hZ_cost).congr
    (eval_exec_pakeToApakeLocalClean_eq allowEnvCompromise saltLen outLen keyLen kcLen A C Z)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
