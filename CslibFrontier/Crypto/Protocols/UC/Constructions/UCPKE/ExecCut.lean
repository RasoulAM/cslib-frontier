/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for UC Public-Key Encryption (`Profile.execCut`)

Advancing `#10521` (still subject to `#5293` and `#8377`; see the model boundary below).

In `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize`,
`boundedEmulation_pkeProtocol_of_outputBounded` (instantiated for multiplicative
Cramer-Shoup over `schnorrDecodableGroups` in `boundedEmulation_cramerShoup`) already proves full
`Computational.BoundedEmulation` with matched `Computational.Profile.execCut` profiles whenever the
scheme satisfies `WordPKEScheme.OutputBounded`. For *general* (not necessarily `OutputBounded`)
`WordPKEScheme`s—including arbitrary-length `Encryption.WordINDCCA2` schemes targeting `fpkeWord`
and Cramer-Shoup over an arbitrary `DecodablePrimeOrderGroupFamily`—`Realize.lean` only targets
the uncapped profile `pkeTargetProfile := Computational.Profile.all pkeIdealNetPort`. Because
`pkeTargetProfile` imposes no `Computational.ExecCap` on untruncated `exec`, it does not exclude
environment–simulator echo-doubling loops on unbounded control ports or self-echoing ideal
simulators against `fpke`, and does not supply `Computational.Witness.isPPT_ideal_exec` (`#10521`).

This leaf module introduces `Computational.Profile.execCut` target hardening for arbitrary
strict-PPT `WordPKEScheme`s without `WordPKEScheme.OutputBounded`:

* `pkeExecCutSource control`: scheme-, protocol-, simulator-, adversary-(on `tester`)-, and
  corruption-set-independent source profile requiring `AdversaryRequestCostBounded pkeRealNetPort
  control` on adversaries (no `SteadyAdversaryAdmissible` needed because `compSim_pkeSim_isPPT`
  holds for every strict-PPT adversary) and `HasPolyRequestCost pkePartyPort control` on
  environments.
* `pkeExecCutTarget validMsg dummy control`: `Computational.Profile.execCut`-hardened ideal target
  profile over `(fpke validMsg dummy).toProtocol` on `(pkePartyPort, pkeBackPort)`.
* Minimal-hypothesis `Computational.ExecCap` theorems (no `WordPKEScheme.OutputBounded`,
  `WordPKEScheme.Correct`, `Encryption.INDCCA2On`, or `Environment.IsPPT`):
  - `execCap_fpke_of_cost`, `execCap_fpke_pkeSim_of_cost`, and
    `execCap_fpke_compSim_pkeSim_of_cost` (requiring polynomial-time `dummy` only when `0 ∉ C`,
    dropping `validMsg` computability and `dummy` validity/idempotence, and reusing
    `pkeSim_isReplyBounded` via `Computational.ReplyCap.of_global` and
    `Computational.adversaryCap_compSim`);
  - `execCap_pkeProtocol_of_cost` (proved via a direct `RealPKEState` length invariant from
    `WordPKEScheme.IsPPT` alone, dropping `WordPKEScheme.validMsg` and `WordPKEScheme.dummy`
    computability).
* Hardened asymptotic `Computational.Witness` and `Computational.EmulatesOn` theorems into
  `pkeExecCutTarget` for general `INDCCA2On` (`witness_pkeProtocol_execCut_dummy`,
  `witness_pkeProtocol_execCut`, `emulatesOn_pkeProtocol_execCut`), bit-word `WordINDCCA2` /
  `fpkeWord` (`witness_pkeProtocol_wordINDCCA2_execCut`,
  `emulatesOn_pkeProtocol_wordINDCCA2_execCut`), and multiplicative Cramer-Shoup over an arbitrary
  `DecodablePrimeOrderGroupFamily` (`witness_cramerShoup_execCut`,
  `emulatesOn_cramerShoup_execCut`).
* Hardened concrete `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` theorems:
  - unconditional `0`-error corrupt-decryptor (`0 ∈ C`) witnesses over
    `pkeExecCutCorruptConcreteSource` / `pkeExecCutConcreteTarget` (`Computational.RuntimeBudget`),
    requiring only `WordPKEScheme.IsPPT` (no `validMsg` or `dummy` computability);
  - conditional algebraic 1CCA transfer steps (suffixed `_of_reduction_within`, matching
    `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Concrete`) over
    `pkeExecCutSavedCoinSource` / `pkeExecCutIdealConcreteTarget`, inheriting `PKESavedCoinWithin`
    and dropping `WordPKEScheme.validMsg` computability on the three general theorems.
* Uniform closed strict-PPT output-law theorems (`IsPPT encBool`) for untruncated ideal and real
  executions (`isPPT_ideal_exec_pkeProtocol_dummy_execCut`, `isPPT_ideal_exec_pkeProtocol_execCut`,
  `isPPT_real_exec_pkeProtocol_execCut`), without assuming `WordPKEScheme.Correct`,
  `Encryption.INDCCA2On`, or `dummy` validity/idempotence.

## Why `pkeSim E` uses a reachable invariant instead of `AdversaryRequestCostBounded`

`pkeSim E` does not satisfy universal-state `AdversaryRequestCostBounded pkeIdealNetPort
pkeRealNetPort` because (1) its state holds an arbitrary `Option (List Bool × List Bool)` whose
secret key `sk` is fed into `WordPKEScheme.decrypt` on `.deliver0`, and (2)
`OracleComp.IsCostBounded` quantifies over arbitrary untruncated oracle replies to `readPending0`
and `readPending1`, whereas `pkeSim E` forwards `E.decrypt κ sk c` and `E.encrypt κ pk' m'` back
to `fpke`. Against `corruptRouter C ((fpke validMsg dummy).toProtocol κ C)` driven by a
`HasPolyRequestCost` environment, however, `pkeSim E`'s key pair comes from `E.keyGen κ`, pending
ciphertexts and `(pk', m)` pairs come from bounded incoming requests, and `dummy κ m` is only
consulted when `0 ∉ C`, where it is polynomially bounded in `(κ, m.length)`. The reachable invariant
`PKEStateCostInv` tracks `PKEState.decryptorCorrupt = decide (0 ∈ C)` and therefore caps every
`fpke` reply in polynomial time without `WordPKEScheme.OutputBounded` (and with no hypothesis on
`dummy` when `0 ∈ C`).

## Scope and model boundary (`#5293`, `#8377`, `#10521`)

All statements live in this library's two-party (`Fin 2`), single-session, static-corruption,
pull-based, adversary-scheduled, uniform strict-PPT word-port UC model. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed, and these theorems do not establish
unrestricted `Computational.Realizes` or `Computational.BoundedEmulation` for non-`OutputBounded`
schemes.

* **Functionality variant (`fpke` vs. Canetti–Herzog Figure 14):** inherits all four observable
  differences documented in `CslibFrontier.Crypto.Protocols.UC.Functionality.PKE` (first-write-wins
  ciphertext collisions, recording only honest-owner encryptions matching the current registered
  key, per-request backdoor delivery where `pkeSim E` serves misses via `sk`, and corrupt-encryptor
  `C = {1}` masking/recording under an honest decryptor).
* **Sealed-coin black-box port corruption (`0 ∈ C` and `C = {1}`):** `pkeProtocol E` ignores `C`,
  seals `(pk, sk)` inside `RealPKEState`, and discards both key-generation and encryption coins
  without exposing them on any port. A corrupted decryptor (`0 ∈ C`) neither learns `sk`/coins nor
  chooses `pk`, and a corrupted encryptor (`C = {1}`) only invokes `WordPKEScheme.encrypt`
  black-box through party `1`'s port while `fpke` still masks/records its honest-key encryptions
  (strictly weaker than Canetti–Herzog Byzantine corruption with key and coin exposure).
  Consequently, the `0 ∈ C` concrete `0`-error theorems hold unconditionally for any
  `WordPKEScheme.IsPPT` scheme, with no `WordPKEScheme.validMsg` or `WordPKEScheme.dummy`
  computability hypothesis.
* **Adversary and environment restrictions (`#5293`, `#10521`):** `pkeExecCutSource` restricts
  adversaries to `AdversaryRequestCostBounded` (strictly weaker than `SteadyAdversaryAdmissible`;
  `dummyAdversary` satisfies it via `pkeExecCutSource_eligible_dummy`) and environments to
  `HasPolyRequestCost` (a uniform polynomial-time unary bound on total per-run
  `WordInterface.requestCost` over all, possibly untruncated, oracle replies), excluding strict-PPT
  environments whose outgoing request lengths depend on untruncated oracle replies.
* **Concrete 1CCA transfer caveat (`#5293`, `#8377`):** when `0 ∉ C`, `pkeExecCutSavedCoinSource`
  embeds `PKESavedCoinWithin`, which assumes the concrete CCA2 resource predicate on the
  proof-constructed `pkeCCA2Adversary` and `RepliesFitOn` with respect to `pkeSim E`, while
  `pkeExecCutIdealConcreteTarget` discards the concrete resource index and auxiliary-input sampler
  and enforces only `pkeExecCutTarget` test membership; thus the five `_of_reduction_within`
  concrete theorems are conditional algebraic transfer steps, not standalone concrete security
  theorems.
* **Closed execution laws and auxiliary input:** `isPPT_ideal_exec_pkeProtocol_*` and
  `isPPT_real_exec_pkeProtocol_execCut` certify that the untruncated output law (`ProbComp.eval`)
  is realized by one uniform closed strict-PPT machine in `(1^κ, z)` for each fixed tuple of
  parameters. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeExecCutSource`, `Cslib.Crypto.Protocols.UC.pkeExecCutTarget`:
  scheme-independent `HasPolyRequestCost` source profile and `Computational.Profile.execCut` ideal
  target profile for `fpke`.
* `Cslib.Crypto.Protocols.UC.pkeExecCutCorruptConcreteSource`,
  `Cslib.Crypto.Protocols.UC.pkeExecCutConcreteTarget`: `Computational.RuntimeBudget`-indexed
  concrete profiles for unconditional `0`-error corrupt-decryptor (`0 ∈ C`) emulation.
* `Cslib.Crypto.Protocols.UC.pkeExecCutSavedCoinSource`,
  `Cslib.Crypto.Protocols.UC.pkeExecCutIdealConcreteTarget`: `PKESavedCoinWithin`-indexed concrete
  profiles for conditional 1CCA-to-UC `Profile.execCut` transfer steps (the target ignores the
  resource index and sampler, enforcing only `pkeExecCutTarget` test membership).

## Main results

* `Cslib.Crypto.Protocols.UC.pkeExecCutSource_eligible_dummy`: eligibility of `dummyAdversary` in
  `pkeExecCutSource pkeRealNetPort`.
* `Cslib.Crypto.Protocols.UC.execCap_fpke_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fpke_pkeSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fpke_compSim_pkeSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_pkeProtocol_of_cost`: minimal-hypothesis `ExecCap` theorems.
* `Cslib.Crypto.Protocols.UC.witness_pkeProtocol_execCut_dummy`,
  `Cslib.Crypto.Protocols.UC.witness_pkeProtocol_execCut`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_pkeProtocol_execCut`,
  `Cslib.Crypto.Protocols.UC.witness_pkeProtocol_wordINDCCA2_execCut`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_pkeProtocol_wordINDCCA2_execCut`,
  `Cslib.Crypto.Protocols.UC.witness_cramerShoup_execCut`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_cramerShoup_execCut`: `Profile.execCut`-hardened
  asymptotic witnesses and `Computational.EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.concreteWitness_pkeProtocol_corruptDecryptor_execCut_dummy`,
  `Cslib.Crypto.Protocols.UC.concreteWitness_pkeProtocol_corruptDecryptor_execCut`,
  `Cslib.Crypto.Protocols.UC.concreteEmulates_pkeProtocol_corruptDecryptor_execCut`,
  `Cslib.Crypto.Protocols.UC.concreteWitness_pkeProtocol_execCut_dummy_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.concreteWitness_pkeProtocol_execCut_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.concreteEmulates_pkeProtocol_execCut_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.concreteWitness_pkeProtocol_wordINDCCA2_execCut_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.concreteEmulates_pkeProtocol_wordINDCCA2_execCut_of_reduction_within`:
  concrete `Profile.execCut`-hardened witnesses and `Computational.ConcreteEmulates` (unconditional
  for `0 ∈ C`; conditional on `PKESavedCoinWithin` for the five `_of_reduction_within` theorems).
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_pkeProtocol_dummy_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_pkeProtocol_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_pkeProtocol_execCut`: uniform closed strict-PPT
  output laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 12.1 and 12.5, and Exercise 12.27.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped source and target profiles -/

/-- Library construction (no cited definition; `#10521`, `#5293`): scheme-, protocol-, simulator-,
adversary-(on `tester`)-, and corruption-set-independent source profile for UC PKE at control port
`control`. Adversaries satisfy `AdversaryRequestCostBounded` (no steadiness premise), and
environments satisfy `HasPolyRequestCost` (a uniform polynomial-time unary bound on total per-run
`WordInterface.requestCost` over all, possibly untruncated, oracle replies). -/
@[expose] def pkeExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 PKEInput PKEOutput PKENetQ Unit Q R where
  network := pkeRealNetPort
  adversary A := AdversaryRequestCostBounded pkeRealNetPort control A
  tester _ _ Z := HasPolyRequestCost pkePartyPort control Z

/-- Library construction (no cited definition; `#10521`): `Computational.Profile.execCut`-hardened
ideal target profile for `(fpke validMsg dummy).toProtocol` at control port `control` on
`(pkePartyPort, pkeBackPort)`. Unlike `pkeTargetProfile`, every admitted test carries ideal-side
`Computational.ExecCap` (`AdversaryCap` and `ProtocolCap`). -/
@[expose] def pkeExecCutTarget (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R :=
  Computational.Profile.execCut pkePartyPort pkeBackPort control (fpke validMsg dummy).toProtocol

/-- `dummyAdversary` is eligible in `pkeExecCutSource pkeRealNetPort`. -/
theorem pkeExecCutSource_eligible_dummy :
    (pkeExecCutSource pkeRealNetPort).Eligible pkeRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort,
    adversaryRequestCostBounded_dummyAdversary 2 pkeRealNetPort⟩

/-! ### 2. Port bit-length helpers and `fpke` reachable state invariant -/

private theorem length_pkePartyInput_le {i : Fin 2} {x : PKEInput} {B : ℕ}
    (h : (pkePartyPort.query (i, x)).length ≤ B) :
    match x with
    | .keyGen | .poll => True
    | .encrypt pk m => pk.length ≤ B ∧ m.length ≤ B
    | .decrypt c => c.length ≤ B := by
  have h1 : (pkeInputPort.query x).length ≤ (pkePartyPort.query (i, x)).length := by
    simp only [pkePartyPort, WordPort.party]
    enc_len
  cases x with
  | keyGen | poll => trivial
  | encrypt pk m =>
    have h2 : (pkeInputPort.query (.encrypt pk m)).length =
        (encProd encBits encBits (pk, m)).length + 2 := rfl
    enc_len at h2
  | decrypt c =>
    have h2 : (pkeInputPort.query (.decrypt c)).length = c.length + 3 := rfl
    omega

private theorem length_pkePartyReply_le {r : Option PKEOutput} {outC : ℕ}
    (hr : ∀ o, r = some o → match o with
      | .publicKey pk => pk.length ≤ outC
      | .ciphertext c => c.length ≤ outC
      | .plaintext none => True
      | .plaintext (some m) => m.length ≤ outC) :
    (pkePartyPort.reply r).length ≤ outC + 4 := by
  rcases r with _ | (pk | c | _ | m)
  · change ([] : List Bool).length ≤ _
    simp
  · have := hr _ rfl
    change (true :: false :: pk).length ≤ _
    simp
    omega
  · have := hr _ rfl
    change (true :: true :: false :: c).length ≤ _
    simp
    omega
  · change [true, true, true].length ≤ _
    simp
  · have := hr _ rfl
    change (true :: true :: true :: true :: m).length ≤ _
    simp
    omega

private theorem length_pkeBackReply_le {br : PKEBackR} {cap : ℕ}
    (hbr : match br with
      | .ack | .pending0 none | .pending0 (some .keyGen) | .pending0 (some .decryptRecorded)
      | .pending1 none => True
      | .pending0 (some (.decrypt c)) => c.length ≤ cap
      | .pending1 (some (pk, m)) => pk.length ≤ cap ∧ m.length ≤ cap) :
    (pkeBackPort.reply br).length ≤ 3 * cap + 5 := by
  rcases br with (_ | (_ | c | _)) | (_ | ⟨pk, m⟩) | _
  · exact le_trans (by decide : (pkeBackPort.reply (.pending0 none)).length ≤ 5) (by omega)
  · exact le_trans (by decide : (pkeBackPort.reply (.pending0 (some .keyGen))).length ≤ 5)
      (by omega)
  · have : (pkeBackPort.reply (.pending0 (some (.decrypt c)))).length = c.length + 4 := rfl
    omega
  · exact le_trans
      (by decide : (pkeBackPort.reply (.pending0 (some .decryptRecorded))).length ≤ 5) (by omega)
  · exact le_trans (by decide : (pkeBackPort.reply (.pending1 none)).length ≤ 5) (by omega)
  · have h1 : (pkeBackPort.reply (.pending1 (some (pk, m)))).length =
        (encProd encBits encBits (pk, m)).length + 3 := rfl
    enc_len [h1]
  · exact le_trans (by decide : (pkeBackPort.reply .ack).length ≤ 5) (by omega)

private def PKEBackQBounded (outC : ℕ) : PKEBackQ → Prop
  | .readPending0 | .readPending1 | .deliverDecrypt none => True
  | .deliverKeyGen pk => pk.length ≤ outC
  | .deliverEncrypt c => c.length ≤ outC
  | .deliverDecrypt (some m) => m.length ≤ outC

private theorem pkeBackQBounded_of_len {bq : PKEBackQ} {B : ℕ}
    (h : (pkeBackPort.query bq).length ≤ B) : PKEBackQBounded B bq := by
  rcases bq with _ | _ | pk | c | (_ | m)
  · trivial
  · trivial
  · have : (pkeBackPort.query (.deliverKeyGen pk)).length = pk.length + 3 := rfl
    exact show pk.length ≤ B by omega
  · have : (pkeBackPort.query (.deliverEncrypt c)).length = c.length + 4 := rfl
    exact show c.length ≤ B by omega
  · trivial
  · have : (pkeBackPort.query (.deliverDecrypt (some m))).length = m.length + 5 := rfl
    exact show m.length ≤ B by omega

private def PKEOutBounded (outC : ℕ) : PKEOutput → Prop
  | .publicKey pk => pk.length ≤ outC
  | .ciphertext c => c.length ≤ outC
  | .plaintext none => True
  | .plaintext (some m) => m.length ≤ outC

private structure PKEStateCostInv (κ inC outC : ℕ) (C : Finset (Fin 2)) (s : PKEState) : Prop where
  sec : s.secParam = κ
  decCorrupt : s.decryptorCorrupt = decide ((0 : Fin 2) ∈ C)
  pk_le : ∀ pk, s.pk = some pk → pk.length ≤ outC
  p0_le : ∀ c, s.pending0 = some (.decrypt c) → c.length ≤ inC
  r0_le : ∀ r0, s.ready0 = some r0 → match r0 with
    | .publicKey pk => pk.length ≤ outC
    | .decryptTable c => c.length ≤ inC
    | .plaintext none => True
    | .plaintext (some m) => m.length ≤ outC
  p1_le : ∀ pk' m, s.pending1 = some (pk', m) → pk'.length ≤ inC ∧ m.length ≤ inC
  r1_le : ∀ r1, s.ready1 = some r1 → PKEOutBounded outC r1
  tbl_le : ∀ e ∈ s.table, e.1.length ≤ outC ∧ e.2.length ≤ inC

private theorem pkeStateCostInv_init (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (inC outC : ℕ)
    {s : (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)).State}
    (hs : s ∈ (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)).init.eval.support) :
    PKEStateCostInv κ inC outC C s := by
  obtain rfl : s = { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) } :=
    (PMF.mem_support_pure_iff _ _).mp (by
      simpa only [corruptRouter, IdealFunctionality.toProtocol, fpke, ProbComp.eval_pure] using hs)
  exact ⟨rfl, rfl, by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩,
    by rintro _ _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩

private theorem pkeInput_costInv (validMsg : ℕ → List Bool → Bool)
    {κ inC outC : ℕ} {C : Finset (Fin 2)} (hle : inC ≤ outC) (i : Fin 2) (x : PKEInput)
    {s : PKEState} (hs : PKEStateCostInv κ inC outC C s)
    (hx : (pkePartyPort.query (i, x)).length ≤ inC) :
    let res := PKEState.input validMsg i x s
    PKEStateCostInv κ inC outC C res.2 ∧ (pkePartyPort.reply res.1).length ≤ outC + 4 := by
  have hqx := length_pkePartyInput_le hx
  have hnone : (pkePartyPort.reply none).length ≤ outC + 4 :=
    length_pkePartyReply_le fun _ h => nomatch h
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases x with
    | keyGen =>
      simp only [PKEState.input, ↓reduceIte]
      split_ifs
      · exact ⟨{ hs with p0_le := fun _ h => nomatch h }, hnone⟩
      · exact ⟨hs, hnone⟩
    | decrypt c =>
      simp only [PKEState.input, ↓reduceIte]
      split_ifs
      · exact ⟨{ hs with p0_le := fun _ h => PKEPending0.decrypt.inj (Option.some.inj h) ▸ hqx },
          hnone⟩
      · exact ⟨hs, hnone⟩
    | encrypt _ _ => exact ⟨hs, hnone⟩
    | poll =>
      rcases hr : s.ready0 with _ | (pk | c | m?) <;> simp only [PKEState.input, ↓reduceIte, hr]
      · exact ⟨hs, hnone⟩
      · exact ⟨hs, length_pkePartyReply_le fun _ ho => Option.some.inj ho ▸ hs.r0_le _ hr⟩
      · refine ⟨hs, length_pkePartyReply_le fun _ ho => ?_⟩
        rw [← Option.some.inj ho]
        rcases hlu : List.lookup c s.table with _ | m
        · trivial
        · obtain ⟨_, _, ht, _⟩ := List.lookup_eq_some_iff.mp hlu
          exact (hs.tbl_le (c, m) (ht ▸ List.mem_append_right _ List.mem_cons_self)).2.trans hle
      · exact ⟨hs, length_pkePartyReply_le fun _ ho => by
          rw [← Option.some.inj ho]
          cases m? <;> exact hs.r0_le _ hr⟩
  · cases x with
    | encrypt pk' m =>
      simp only [PKEState.input, one_ne_zero, ↓reduceIte]
      split_ifs
      · exact ⟨{ hs with p1_le := fun _ _ h => (by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact hqx) }, hnone⟩
      · exact ⟨hs, hnone⟩
    | poll =>
      simp only [PKEState.input, one_ne_zero, ↓reduceIte]
      exact ⟨hs, length_pkePartyReply_le fun o ho => by simpa [PKEOutBounded] using hs.r1_le o ho⟩
    | keyGen | decrypt _ => exact ⟨hs, hnone⟩

private theorem pkeBackdoor_read_costInv (dummy : ℕ → List Bool → List Bool)
    {κ inC outC dumC : ℕ} {C : Finset (Fin 2)} (hle : inC ≤ outC)
    (hdm : (0 : Fin 2) ∉ C → ∀ m, m.length ≤ inC → (dummy κ m).length ≤ dumC)
    {s : PKEState} (hs : PKEStateCostInv κ inC outC C s) :
    ((PKEState.backdoor dummy .readPending0 s).2 = s ∧
      (pkeBackPort.reply (PKEState.backdoor dummy .readPending0 s).1).length ≤
        3 * max outC dumC + 5 ∧
      ∀ c, (PKEState.backdoor dummy .readPending0 s).1 = .pending0 (some (.decrypt c)) →
        c.length ≤ inC) ∧
    ((PKEState.backdoor dummy .readPending1 s).2 = s ∧
      (pkeBackPort.reply (PKEState.backdoor dummy .readPending1 s).1).length ≤
        3 * max outC dumC + 5 ∧
      ∀ pk m, (PKEState.backdoor dummy .readPending1 s).1 = .pending1 (some (pk, m)) →
        pk.length ≤ inC ∧ m.length ≤ max inC dumC) := by
  constructor
  · rcases hp : s.pending0 with _ | (_ | c) <;>
      dsimp only [PKEState.backdoor] <;> rw [hp] <;> dsimp only
    · exact ⟨rfl, length_pkeBackReply_le trivial, fun _ h => nomatch h⟩
    · exact ⟨rfl, length_pkeBackReply_le trivial, fun _ h => nomatch h⟩
    · split_ifs
      · exact ⟨rfl, length_pkeBackReply_le trivial, fun _ h => nomatch h⟩
      · exact ⟨rfl, length_pkeBackReply_le (((hs.p0_le c hp).trans hle).trans (le_max_left _ _)),
          fun _ h => PKEBackPending0.decrypt.inj
            (Option.some.inj (PKEBackR.pending0.inj h)) ▸ hs.p0_le c hp⟩
  · rcases hp : s.pending1 with _ | ⟨pk', m⟩ <;>
      dsimp only [PKEState.backdoor] <;> rw [hp] <;> dsimp only
    · exact ⟨rfl, length_pkeBackReply_le trivial, fun _ _ h => nomatch h⟩
    · obtain ⟨hpk', hm⟩ := hs.p1_le pk' m hp
      rw [hs.sec, hs.decCorrupt]
      split_ifs with hcond
      · have hdm' := hdm (by simpa using (Bool.and_eq_true_iff.mp hcond).1) m hm
        exact ⟨rfl, length_pkeBackReply_le ⟨(hpk'.trans hle).trans (le_max_left _ _),
            hdm'.trans (le_max_right _ _)⟩,
          fun _ _ h => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (PKEBackR.pending1.inj h))
            exact ⟨hpk', hdm'.trans (le_max_right _ _)⟩⟩
      · exact ⟨rfl, length_pkeBackReply_le ⟨(hpk'.trans hle).trans (le_max_left _ _),
            (hm.trans hle).trans (le_max_left _ _)⟩,
          fun _ _ h => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (PKEBackR.pending1.inj h))
            exact ⟨hpk', hm.trans (le_max_left _ _)⟩⟩

private theorem pkeBackdoor_deliver_costInv (dummy : ℕ → List Bool → List Bool)
    {κ inC outC dumC : ℕ} {C : Finset (Fin 2)} (bq : PKEBackQ) {s : PKEState}
    (hs : PKEStateCostInv κ inC outC C s) (hbq : PKEBackQBounded outC bq)
    (hn0 : bq ≠ .readPending0) (hn1 : bq ≠ .readPending1) :
    PKEStateCostInv κ inC outC C (PKEState.backdoor dummy bq s).2 ∧
      (pkeBackPort.reply (PKEState.backdoor dummy bq s).1).length ≤ 3 * max outC dumC + 5 := by
  have hack : (pkeBackPort.reply .ack).length ≤ 3 * max outC dumC + 5 :=
    length_pkeBackReply_le trivial
  cases bq with
  | readPending0 => exact absurd rfl hn0
  | readPending1 => exact absurd rfl hn1
  | deliverKeyGen pk =>
    dsimp only [PKEState.backdoor]
    split_ifs
    · exact ⟨{ hs with
        pk_le := fun _ h => by
          cases h
          exact hbq
        p0_le := fun _ h => nomatch h
        r0_le := fun _ h => by
          cases h
          exact hbq }, hack⟩
    · exact ⟨hs, hack⟩
  | deliverEncrypt c =>
    rcases hp : s.pending1 with _ | ⟨pk', m⟩ <;> simp only [PKEState.backdoor, hp]
    · exact ⟨hs, hack⟩
    · refine ⟨{ hs with
        p1_le := fun _ _ h => nomatch h
        r1_le := fun _ h => by
          cases h
          exact hbq
        tbl_le := fun e he => by
          dsimp only at he
          split_ifs at he
          · unfold insertTableIfAbsent at he
            split_ifs at he
            · exact hs.tbl_le e he
            · rcases List.mem_cons.mp he with rfl | ht
              · exact ⟨hbq, (hs.p1_le pk' m hp).2⟩
              · exact hs.tbl_le e ht
          · exact hs.tbl_le e he }, hack⟩
  | deliverDecrypt m? =>
    rcases hp : s.pending0 with _ | (_ | c) <;> simp only [PKEState.backdoor, hp]
    · exact ⟨hs, hack⟩
    · exact ⟨hs, hack⟩
    · refine ⟨{ hs with
        p0_le := fun _ h => nomatch h
        r0_le := fun _ h => by
          cases h
          split_ifs
          · exact hs.p0_le c hp
          · cases m?
            · trivial
            · exact hbq }, hack⟩

private def PKEIdealQueryBounded (inC outC : ℕ) :
    (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKEBackQ → Prop
  | .inl pq | .inr (.inl pq) => (pkePartyPort.query pq).length ≤ inC
  | .inr (.inr bq) => PKEBackQBounded outC bq

private theorem corruptRouter_fpke_handle (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ inC outC dumC : ℕ} (C : Finset (Fin 2))
    (hle : inC ≤ outC) (hdm : (0 : Fin 2) ∉ C → ∀ m, m.length ≤ inC → (dummy κ m).length ≤ dumC)
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKEBackQ)
    {s : (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)).State}
    (hs : PKEStateCostInv κ inC outC C s) (hq : PKEIdealQueryBounded inC outC q) :
    ∃ r s', ((corruptRouter C ((fpke validMsg dummy).toProtocol κ C)).handle q).run s =
        Pure.pure (r, s') ∧
      PKEStateCostInv κ inC outC C s' ∧
      ((WordInterface.exec pkePartyPort pkeIdealNetPort).reply q r).length ≤
        3 * max outC dumC + 6 ∧
      match q, r with
      | .inr (.inr bq), r => r = .inr (PKEState.backdoor dummy bq s).1
      | _, _ => True := by
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | bq
  · by_cases hi : i ∈ C
    · exact ⟨none, s, by simp [corruptRouter_handle_inl_of_mem C _ hi], hs, by
        change ([] : List Bool).length ≤ _
        simp, trivial⟩
    · have hp := pkeInput_costInv validMsg hle i req hs hq
      exact ⟨(PKEState.input validMsg i req s).1, (PKEState.input validMsg i req s).2,
        by uc_norm [corruptRouter_handle_inl_of_notMem C _ hi,
          IdealFunctionality.toProtocol, fpke, StateT.run, ProbOracleComp.sample_pure],
        hp.1, hp.2.trans (by omega), trivial⟩
  · by_cases hi : i ∈ C
    · have hp := pkeInput_costInv validMsg hle i req hs hq
      exact ⟨.inl (PKEState.input validMsg i req s).1, (PKEState.input validMsg i req s).2,
        by uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi, IdealFunctionality.toProtocol,
          fpke, StateT.run, StateT.run_map, ProbOracleComp.sample_pure, map_pure],
        hp.1, by
          change (pkePartyPort.reply _).length + 1 ≤ _
          omega, trivial⟩
    · exact ⟨.inl none, s, by simp [corruptRouter_handle_inr_inl_of_notMem C _ hi], hs, by
        change 1 ≤ _
        omega, trivial⟩
  · have hb : PKEStateCostInv κ inC outC C (PKEState.backdoor dummy bq s).2 ∧
        (pkeBackPort.reply (PKEState.backdoor dummy bq s).1).length ≤ 3 * max outC dumC + 5 := by
      cases bq with
      | readPending0 =>
        have hr := (pkeBackdoor_read_costInv dummy hle hdm hs).1
        exact ⟨hr.1.symm ▸ hs, hr.2.1⟩
      | readPending1 =>
        have hr := (pkeBackdoor_read_costInv dummy hle hdm hs).2
        exact ⟨hr.1.symm ▸ hs, hr.2.1⟩
      | deliverKeyGen _ | deliverEncrypt _ | deliverDecrypt _ =>
        exact pkeBackdoor_deliver_costInv dummy _ hs hq (fun h => nomatch h) (fun h => nomatch h)
    exact ⟨.inr (PKEState.backdoor dummy bq s).1, (PKEState.backdoor dummy bq s).2,
      by uc_norm [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fpke, StateT.run,
        StateT.run_map, ProbOracleComp.sample_pure, map_pure],
      hb.1, by
        change (pkeBackPort.reply _).length + 1 ≤ _
        omega, rfl⟩

private theorem dummy_length_bound {dummy : ℕ → List Bool → List Bool} {C : Finset (Fin 2)}
    (hdummy : (0 : Fin 2) ∉ C → ComputableInPolyTime (fun p : ℕ × List Bool => dummy p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ∃ cd dd : ℕ, (0 : Fin 2) ∉ C →
      ∀ κ m cap, m.length ≤ cap → (dummy κ m).length ≤ cd * (2 * κ + cap + 2) ^ dd := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact ⟨0, 0, fun hn => absurd h0 hn⟩
  · obtain ⟨cd, dd, hcd⟩ := (hdummy h0).polyBounded_length.exists_le
    refine ⟨cd, dd, fun _ κ m cap hm => (hcd (κ, m)).trans
      (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left ?_ dd))⟩
    enc_len [encUnary_apply, List.length_replicate]

private theorem pkeScheme_length_bounds {E : WordPKEScheme} (hE : E.IsPPT) :
    ∃ (keyB : ℕ → ℕ) (outB : ℕ × ℕ × ℕ → ℕ),
      ComputableInPolyTime outB (encProd encUnary (encProd encUnary encUnary)) encUnary ∧
      ∀ κ inC msgC : ℕ,
        inC ≤ outB (κ, inC, msgC) ∧ keyB κ ≤ outB (κ, inC, msgC) ∧
        (∀ ks ∈ (E.keyGen κ).eval.support, ks.1.length ≤ keyB κ ∧ ks.2.length ≤ keyB κ) ∧
        (∀ pk m c, pk.length ≤ inC → m.length ≤ msgC →
          c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ outB (κ, inC, msgC)) ∧
        (∀ sk c m, sk.length ≤ keyB κ → c.length ≤ inC →
          E.decrypt κ sk c = some m → m.length ≤ outB (κ, inC, msgC)) := by
  obtain ⟨ck, dk, hkey⟩ := hE.keyGen.length_le
  obtain ⟨ce, de, henc⟩ := hE.encrypt.length_le
  obtain ⟨cdec, ddec, hdec⟩ := hE.decrypt.polyBounded_length.exists_le
  let keyB (κ : ℕ) := ck * (κ + 1) ^ dk
  let outB (p : ℕ × ℕ × ℕ) := p.2.1 + keyB p.1 +
    ce * (2 * p.1 + 2 * p.2.1 + p.2.2 + 3) ^ de +
    cdec * (2 * p.1 + 2 * keyB p.1 + p.2.1 + 3) ^ ddec
  have h1 {a b c d : ℕ} : c ≤ a + b + c + d ∧ d ≤ a + b + c + d := ⟨by omega, by omega⟩
  have hmp {c d x y z : ℕ} (hz : c * y ^ d ≤ z) (h : x ≤ y) :=
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)).trans hz
  refine ⟨keyB, outB, by realize_ppt [outB, keyB], fun κ inC msgC => ?_⟩
  dsimp only [outB, keyB]
  refine ⟨by omega, by omega, fun ks hks => ?_, fun pk m c hpk hm hc => ?_,
    fun sk c m hsk hc hd => ?_⟩
  · have hk := hkey κ ks hks
    enc_len [encUnary_apply, List.length_replicate] at hk ⊢
  · exact (henc (κ, pk, m) c hc).trans <| hmp h1.1
      (by enc_len [encKeyedInput, encUnary_apply, List.length_replicate])
  · exact (Nat.le_of_succ_le (by
      simpa [hd, encOption] using hdec (κ, sk, c))).trans <| hmp h1.2 (by omega)

/-! ### 3. Minimal-hypothesis `Computational.ExecCap` theorems -/

private theorem repliesFitOn_fpke_of_cost (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ inC dumC b : ℕ} (C : Finset (Fin 2))
    (hdm : (0 : Fin 2) ∉ C → ∀ m, m.length ≤ inC → (dummy κ m).length ≤ dumC) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
    {prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) α}
    {k : ℕ} (hk : k ≤ inC)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec pkePartyPort pkeIdealNetPort).requestCost
      prog k)
    {s : (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)).State}
    (hs : PKEStateCostInv κ inC inC C s) :
    RepliesFitOn (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec pkePartyPort pkeIdealNetPort) b (3 * max inC dumC + 6) oracle
      prog s sO := by
  induction hprog generalizing s with
  | pure a _ => exact .pure a s sO
  | liftBind op cont m _ ih =>
    have hm : m ≤ inC := le_trans (Nat.le_add_right m _) hk
    rcases op with _ | q
    · exact .coin fun u => ih u hm hs
    · have hq : ((WordInterface.exec pkePartyPort pkeIdealNetPort).request q).length ≤ inC :=
        Nat.le_of_succ_le (le_trans (Nat.le_add_left _ m) hk)
      have hqb : PKEIdealQueryBounded inC inC q := by
        rcases q with pq | pq | bq
        · exact hq
        · exact (Nat.le_succ _).trans hq
        · exact pkeBackQBounded_of_len ((Nat.le_succ _).trans hq)
      obtain ⟨r, s', heq, hs', hr, _⟩ := corruptRouter_fpke_handle validMsg dummy C le_rfl hdm q
        hs hqb
      exact RepliesFitOn.query_of_run_eq_pure q s s' heq hr (ih r hm hs')

/-- Minimal-hypothesis `Computational.ExecCap` for `fpke validMsg dummy` paired with any strict-PPT
simulator `S` satisfying `AdversaryRequestCostBounded` (`#10521`, `#5293`). Requires
polynomial-time `dummy` only when `0 ∉ C` (no `validMsg` computability, `dummy`
validity/idempotence, scheme, or `Environment.IsPPT` hypotheses; when `0 ∈ C`, `dummy` is never
called on any reachable `fpke` state). -/
theorem execCap_fpke_of_cost {validMsg : ℕ → List Bool → Bool}
    {dummy : ℕ → List Bool → List Bool} (C : Finset (Fin 2))
    (hdummy : (0 : Fin 2) ∉ C → ComputableInPolyTime (fun p : ℕ × List Bool => dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R}
    (hS : S.IsPPT pkeIdealNetPort control)
    (hScost : AdversaryRequestCostBounded pkeIdealNetPort control S)
    (Z : Environment 2 PKEInput PKEOutput Q R)
    (hCost : HasPolyRequestCost pkePartyPort control Z) :
    Computational.ExecCap pkePartyPort pkeBackPort control (fpke validMsg dummy).toProtocol
      S C Z := by
  refine ⟨(hS.liftAdversary (party := pkePartyPort)).replyCapOn_of_cost C Z hCost, ?_⟩
  obtain ⟨B, hB, hAbs⟩ := hasPolyRequestCost_absorbAdversary pkePartyPort pkeIdealNetPort control
    hScost C Z hCost
  obtain ⟨cd, dd, hdm⟩ := dummy_length_bound hdummy
  let dm (e : EnvParam) := cd * (2 * e.secParam + B (e.secParam, e.aux) + 2) ^ dd
  refine ⟨fun e => 3 * max (B (e.secParam, e.aux)) (dm e) + 6, by realize_ppt [dm],
    fun e _ oracle sO s0 hs0 => repliesFitOn_fpke_of_cost validMsg dummy C
      (fun h0 m hm => hdm h0 e.secParam m _ hm) oracle sO le_rfl (hAbs e.secParam e.aux)
      (pkeStateCostInv_init validMsg dummy e.secParam C _ _ hs0)⟩

private theorem pkeSim_deliver_fit (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {E : WordPKEScheme} {κ inC keyC outC dumC b : ℕ}
    (C : Finset (Fin 2)) (hleQ : inC ≤ outC) (hleK : keyC ≤ outC)
    (hdm : (0 : Fin 2) ∉ C → ∀ m, m.length ≤ inC → (dummy κ m).length ≤ dumC)
    (hkey : ∀ ks ∈ (E.keyGen κ).eval.support, ks.1.length ≤ keyC ∧ ks.2.length ≤ keyC)
    (henc : ∀ pk m c, pk.length ≤ inC → m.length ≤ max inC dumC →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ outC)
    (hdec : ∀ sk c m, sk.length ≤ keyC → c.length ≤ inC →
      E.decrypt κ sk c = some m → m.length ≤ outC)
    (nq : PKENetQ) {sS : Option (List Bool × List Bool)}
    (hsS : ∀ p, sS = some p → p.1.length ≤ keyC ∧ p.2.length ≤ keyC)
    {sP : (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)).State}
    (hsP : PKEStateCostInv κ inC outC C sP) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
    {post : RoutedNetR PKEOutput Unit × Option (List Bool × List Bool) → ProbOracleComp
      (execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKEBackQ)
        (RoutedNetR PKEOutput PKEBackR)) α}
    (hpost : ∀ sS' sP', (∀ p, sS' = some p → p.1.length ≤ keyC ∧ p.2.length ≤ keyC) →
      PKEStateCostInv κ inC outC C sP' →
      RepliesFitOn (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)) WordInterface.empty
        (WordInterface.exec pkePartyPort pkeIdealNetPort) b (3 * max outC dumC + 6) oracle
        (post (.inr (), sS')) sP' sO) :
    RepliesFitOn (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec pkePartyPort pkeIdealNetPort) b (3 * max outC dumC + 6) oracle
      (Machine.liftRightProgram (partySpec 2 PKEInput PKEOutput)
        (((pkeSim E κ C).handle (.inr nq)).run sS) >>= post) sP sO := by
  let hstep (s : PKEState) (hs : PKEStateCostInv κ inC outC C s) (bq : PKEBackQ) hq sS' hsS' :=
    let ⟨_, s', heq, hs', hr, _⟩ :=
      corruptRouter_fpke_handle validMsg dummy C hleQ hdm (.inr (.inr bq)) hs hq
    RepliesFitOn.query_of_run_eq_pure _ _ s' heq hr (hpost sS' s' hsS' hs')
  let hread bq hq := corruptRouter_fpke_handle validMsg dummy C hleQ hdm (.inr (.inr bq)) hsP hq
  cases nq with
  | deliver0 =>
    obtain ⟨_, sP0, heq0, hsP0, hr0, rfl⟩ := hread .readPending0 trivial
    uc_norm [pkeSim, StateT.run, queryNet]
    refine RepliesFitOn.query_of_run_eq_pure _ _ sP0 heq0 hr0 ?_
    rcases hr : (PKEState.backdoor dummy .readPending0 sP).1 with (_ | (_ | c | _)) | _ | _ <;>
      uc_norm <;> try exact hpost sS sP0 hsS hsP0
    · exact RepliesFitOn.bind_sample_iff.mpr fun ks hks => hstep sP0 hsP0 (.deliverKeyGen ks.1)
        ((hkey ks hks).1.trans hleK) (some ks) (fun _ h => Option.some.inj h ▸ hkey ks hks)
    · refine hstep sP0 hsP0 (.deliverDecrypt _) ?_ sS hsS
      rcases sS with _ | ⟨_, sk⟩
      · trivial
      · dsimp only
        rcases hm : E.decrypt κ sk c with _ | _
        exacts [trivial, hdec sk c _ (hsS _ rfl).2
          ((pkeBackdoor_read_costInv dummy hleQ hdm hsP).1.2.2 c hr) hm]
    · exact hstep sP0 hsP0 (.deliverDecrypt none) trivial sS hsS
  | deliver1 =>
    obtain ⟨_, sP0, heq0, hsP0, hr0, rfl⟩ := hread .readPending1 trivial
    uc_norm [pkeSim, StateT.run, queryNet]
    refine RepliesFitOn.query_of_run_eq_pure _ _ sP0 heq0 hr0 ?_
    rcases hr : (PKEState.backdoor dummy .readPending1 sP).1 with _ | (_ | ⟨pk', m'⟩) | _ <;>
      uc_norm <;> try exact hpost sS sP0 hsS hsP0
    have hpm := (pkeBackdoor_read_costInv dummy hleQ hdm hsP).2.2.2 pk' m' hr
    exact RepliesFitOn.bind_sample_iff.mpr fun c hc =>
      hstep sP0 hsP0 (.deliverEncrypt c) (henc pk' m' c hpm.1 hpm.2 hc) sS hsS

private theorem pkeSim_runFrom_fit (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {E : WordPKEScheme} {κ inC keyC outC dumC b : ℕ}
    (C : Finset (Fin 2)) (hleQ : inC ≤ outC) (hleK : keyC ≤ outC)
    (hdm : (0 : Fin 2) ∉ C → ∀ m, m.length ≤ inC → (dummy κ m).length ≤ dumC)
    (hkey : ∀ ks ∈ (E.keyGen κ).eval.support, ks.1.length ≤ keyC ∧ ks.2.length ≤ keyC)
    (henc : ∀ pk m c, pk.length ≤ inC → m.length ≤ max inC dumC →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ outC)
    (hdec : ∀ sk c m, sk.length ≤ keyC → c.length ≤ inC →
      E.decrypt κ sk c = some m → m.length ≤ outC)
    {α β State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
    {prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) α}
    {k : ℕ} (hk : k ≤ inC)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec pkePartyPort pkeRealNetPort).requestCost
      prog k)
    (sS : (liftAdversary (pkeSim E κ C)).State)
    (hsS : ∀ p : List Bool × List Bool, sS = some p → p.1.length ≤ keyC ∧ p.2.length ≤ keyC)
    (sP : (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)).State)
    (hsP : PKEStateCostInv κ inC outC C sP)
    (post : α × (liftAdversary (pkeSim E κ C)).State → ProbOracleComp
      (execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKEBackQ)
        (RoutedNetR PKEOutput PKEBackR)) β)
    (hpost : ∀ y sP', PKEStateCostInv κ inC outC C sP' →
      RepliesFitOn (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)) WordInterface.empty
        (WordInterface.exec pkePartyPort pkeIdealNetPort) b (3 * max outC dumC + 6) oracle
        (post y) sP' sO) :
    RepliesFitOn (corruptRouter C ((fpke validMsg dummy).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec pkePartyPort pkeIdealNetPort) b (3 * max outC dumC + 6) oracle
      ((liftAdversary (pkeSim E κ C)).runFrom prog sS >>= post) sP sO := by
  induction hprog generalizing sS sP with
  | pure a _ => simpa only [Machine.runFrom_pure, pure_bind] using hpost (a, sS) sP hsP
  | liftBind op cont m _ ih =>
    have hm : m ≤ inC := le_trans (Nat.le_add_right m _) hk
    have hq : _ ≤ inC := le_trans (Nat.le_add_left _ m) hk
    let hp q h := corruptRouter_fpke_handle validMsg dummy C hleQ hdm q hsP h
    rcases op with coin | q
    · change RepliesFitOn _ _ _ _ _ _ ((liftAdversary _).runFrom
        (ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont) sS >>= post) sP sO
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc]
      exact .coin fun u => ih u hm sS hsS sP hsP
    · change RepliesFitOn _ _ _ _ _ _
        ((liftAdversary _).runFrom (ProbOracleComp.query q >>= cont) sS >>= post) sP sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc]
      rcases q with pq | pq | nq
      · obtain ⟨r, sP', heq, hsP', hr, _⟩ := hp (.inl pq) (Nat.le_of_succ_le hq)
        simp only [show ((liftAdversary (pkeSim E κ C)).handle (Sum.inl pq)).run sS =
          ProbOracleComp.query (Sum.inl pq) >>= fun r => pure (r, sS) from rfl,
          bind_assoc, pure_bind]
        refine RepliesFitOn.query_of_run_eq_pure (.inl pq) sP sP' heq hr ?_
        exact ih r hm sS hsS sP' hsP'
      · obtain ⟨r, sP', heq, hsP', hr, _⟩ :=
          hp (.inr (.inl pq)) (Nat.le_of_succ_le (Nat.le_of_succ_le hq))
        simp only [show ((liftAdversary (pkeSim E κ C)).handle (.inr (.inl pq))).run sS =
          ProbOracleComp.query (Sum.inr (Sum.inl pq)) >>= fun res => pure (match res with
            | .inl o? => .inl o? | .inr _ => .inl none, sS) from by
          uc_norm [liftAdversary, Machine.liftRight, pkeSim, StateT.run, queryNet]
          exact congrArg (_ >>= ·) (funext fun res => by cases res <;> rfl),
          bind_assoc, pure_bind]
        exact RepliesFitOn.query_of_run_eq_pure _ sP sP' heq hr (ih _ hm sS hsS sP' hsP')
      · exact pkeSim_deliver_fit validMsg dummy C hleQ hleK hdm hkey henc hdec nq hsS hsP oracle sO
          (post := fun p => (liftAdversary (pkeSim E κ C)).runFrom (cont p.1) p.2 >>= post)
          fun sS' sP' hsS' hsP' => ih (.inr ()) hm sS' hsS' sP' hsP'

/-- Minimal-hypothesis `Computational.ExecCap` for `fpke validMsg dummy` paired with `pkeSim E`
against any `HasPolyRequestCost` environment `Z` (`#10521`). Requires `E.IsPPT` and polynomial-time
`dummy` only when `0 ∉ C` (no `validMsg` computability, `dummy` validity/idempotence,
`WordPKEScheme.Correct`, `Encryption.INDCCA2On`, `WordPKEScheme.OutputBounded`, or
`Environment.IsPPT`). -/
theorem execCap_fpke_pkeSim_of_cost {validMsg : ℕ → List Bool → Bool}
    {dummy : ℕ → List Bool → List Bool} (C : Finset (Fin 2))
    (hdummy : (0 : Fin 2) ∉ C → ComputableInPolyTime (fun p : ℕ × List Bool => dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    {E : WordPKEScheme} (hE : E.IsPPT)
    (Z : Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
    (hCost : HasPolyRequestCost pkePartyPort pkeRealNetPort Z) :
    Computational.ExecCap pkePartyPort pkeBackPort pkeRealNetPort (fpke validMsg dummy).toProtocol
      (pkeSim E) C Z := by
  refine ⟨Computational.ReplyCap.of_global Z C
      ((pkeSim_isReplyBounded E).liftRight (iL := WordInterface.net pkePartyPort)), ?_⟩
  obtain ⟨B, hB, hZ⟩ := hCost
  obtain ⟨cd, dd, hdm⟩ := dummy_length_bound hdummy
  obtain ⟨_, outB, houtB, hbd⟩ := pkeScheme_length_bounds hE
  let qm (e : EnvParam) := B (e.secParam, e.aux)
  let dm (e : EnvParam) := cd * (2 * e.secParam + qm e + 2) ^ dd
  let om (e : EnvParam) := outB (e.secParam, qm e, max (qm e) (dm e))
  refine ⟨fun e => 3 * max (om e) (dm e) + 6, by realize_ppt [om, dm, qm],
    fun e _ oracle sO s0 hs0 => ?_⟩
  dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, pkeSim]
  rw [ProbOracleComp.sample_pure, pure_bind, map_eq_bind_pure_comp]
  obtain ⟨hleQ, hleK, hkey, henc, hdec⟩ := hbd e.secParam (qm e) (max (qm e) (dm e))
  exact pkeSim_runFrom_fit validMsg dummy C hleQ hleK (fun h0 m hm => hdm h0 e.secParam m _ hm)
    hkey henc hdec oracle sO le_rfl (hZ e.secParam e.aux) none (fun _ h => nomatch h) s0
    (pkeStateCostInv_init validMsg dummy e.secParam C _ _ hs0) (fun p => pure p.1)
    fun _ _ _ => .pure _ _ _

/-- Minimal-hypothesis `Computational.ExecCap` for `fpke validMsg dummy` paired with
`compSim (pkeSim E) A` for any strict-PPT `AdversaryRequestCostBounded` adversary `A` and
`HasPolyRequestCost` environment `Z` (`#10521`, `#5293`). Requires polynomial-time `dummy` only when
`0 ∉ C`. Reuses `Computational.adversaryCap_compSim` with `pkeSim_isReplyBounded` and reduces
`ProtocolCap` to `execCap_fpke_pkeSim_of_cost` via `absorbAdversary_compSim`. -/
theorem execCap_fpke_compSim_pkeSim_of_cost {validMsg : ℕ → List Bool → Bool}
    {dummy : ℕ → List Bool → List Bool} (C : Finset (Fin 2))
    (hdummy : (0 : Fin 2) ∉ C → ComputableInPolyTime (fun p : ℕ × List Bool => dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    {E : WordPKEScheme} (hE : E.IsPPT) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    (hA : A.IsPPT pkeRealNetPort control)
    (hAcost : AdversaryRequestCostBounded pkeRealNetPort control A)
    (Z : Environment 2 PKEInput PKEOutput Q R)
    (hCost : HasPolyRequestCost pkePartyPort control Z) :
    Computational.ExecCap pkePartyPort pkeBackPort control (fpke validMsg dummy).toProtocol
      (compSim (pkeSim E) A) C Z := by
  refine ⟨Computational.adversaryCap_compSim (pkeSim_isReplyBounded E)
    ((hA.liftAdversary (party := pkePartyPort)).replyCapOn_of_cost C Z hCost), ?_⟩
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (pkeSim E) A) Z)
  rw [absorbAdversary_compSim]
  exact (execCap_fpke_pkeSim_of_cost C hdummy hE (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary pkePartyPort pkeRealNetPort control hAcost C Z hCost)).2

private structure RealPKEStateCostInv (inC keyC outC : ℕ) (s : RealPKEState) : Prop where
  keys_le : ∀ ks, s.keys = some ks → ks.1.length ≤ keyC ∧ ks.2.length ≤ keyC
  p0_le : ∀ p0, s.pending0 = some p0 → match p0 with
    | .keyGen ks => ks.1.length ≤ keyC ∧ ks.2.length ≤ keyC
    | .decrypt c => c.length ≤ inC
  r0_le : ∀ c, s.ready0 = some (.decrypt c) → c.length ≤ inC
  p1_le : ∀ c, s.pending1 = some c → c.length ≤ outC
  r1_le : ∀ o, s.ready1 = some o → PKEOutBounded outC o

private theorem realPKE_party_costInv {E : WordPKEScheme} {κ inC keyC outC : ℕ}
    (hleK : keyC ≤ outC)
    (hkey : ∀ ks ∈ (E.keyGen κ).eval.support, ks.1.length ≤ keyC ∧ ks.2.length ≤ keyC)
    (henc : ∀ pk m c, pk.length ≤ inC → m.length ≤ inC →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ outC)
    (hdec : ∀ sk c m, sk.length ≤ keyC → c.length ≤ inC →
      E.decrypt κ sk c = some m → m.length ≤ outC)
    (C : Finset (Fin 2)) (i : Fin 2) (x : PKEInput) {s : RealPKEState}
    (hs : RealPKEStateCostInv inC keyC outC s) (hx : (pkePartyPort.query (i, x)).length ≤ inC)
    {y : Option PKEOutput × RealPKEState}
    (hy : y ∈ (Machine.closeEval (((pkeProtocol E κ C).handle (.inl (i, x))).run s)).support) :
    (pkePartyPort.reply y.1).length ≤ outC + 4 ∧ RealPKEStateCostInv inC keyC outC y.2 := by
  have hqx := length_pkePartyInput_le hx
  have hnone : (pkePartyPort.reply none).length ≤ outC + 4 :=
    length_pkePartyReply_le fun _ h => nomatch h
  have hnoop (h : y ∈ (Machine.closeEval (pure (none, s))).support) :
      (pkePartyPort.reply y.1).length ≤ outC + 4 ∧ RealPKEStateCostInv inC keyC outC y.2 :=
    ((PMF.mem_support_pure_iff _ _).mp h).symm ▸ ⟨hnone, hs⟩
  by_cases hi : i = 0 <;> rcases x with _ | ⟨pk', m⟩ | c | _ <;>
    simp only [pkeProtocol, hi, ↓reduceIte, StateT.run] at hy <;> try exact hnoop hy
  · split_ifs at hy <;> try exact hnoop hy
    supp_cases hy [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure]
      with ⟨ks, hks, rfl⟩
    exact ⟨hnone, { hs with p0_le := fun _ h => Option.some.inj h ▸ hkey ks hks }⟩
  · split_ifs at hy <;> try exact hnoop hy
    supp_cases hy [Machine.closeEval_pure]
    exact ⟨hnone, { hs with p0_le := fun _ h => Option.some.inj h ▸ hqx }⟩
  · rcases hr0 : s.ready0 with _ | _ | c <;> simp only [hr0] at hy <;> try exact hnoop hy
    · supp_cases hy [Machine.closeEval_pure]
      refine ⟨length_pkePartyReply_le fun _ ho => ?_, hs⟩
      rcases hks : s.keys with _ | ks <;> simp only [hks, Option.map_none, Option.map_some] at ho
      · cases ho
      · exact Option.some.inj ho ▸ (hs.keys_le ks hks).1.trans hleK
    · rcases hks : s.keys with _ | ⟨_, sk⟩ <;> simp only [hks] at hy <;> try exact hnoop hy
      supp_cases hy [Machine.closeEval_pure]
      refine ⟨length_pkePartyReply_le fun _ ho => ?_, hs⟩
      rw [← Option.some.inj ho]
      rcases hd : E.decrypt κ sk c with _ | m
      exacts [trivial, hdec sk c m (hs.keys_le _ hks).2 (hs.r0_le c hr0) hd]
  · split_ifs at hy <;> try exact hnoop hy
    supp_cases hy [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure]
      with ⟨c, hc, rfl⟩
    exact ⟨hnone, { hs with p1_le := fun _ h => Option.some.inj h ▸ henc pk' m c hqx.1 hqx.2 hc }⟩
  · supp_cases hy [Machine.closeEval_pure]
    exact ⟨length_pkePartyReply_le fun o ho => by simpa [PKEOutBounded] using hs.r1_le o ho, hs⟩

private theorem repliesFitOn_pkeProtocol_of_cost {E : WordPKEScheme} {κ inC keyC outC b : ℕ}
    (hleK : keyC ≤ outC)
    (hkey : ∀ ks ∈ (E.keyGen κ).eval.support, ks.1.length ≤ keyC ∧ ks.2.length ≤ keyC)
    (henc : ∀ pk m c, pk.length ≤ inC → m.length ≤ inC →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ outC)
    (hdec : ∀ sk c m, sk.length ≤ keyC → c.length ≤ inC →
      E.decrypt κ sk c = some m → m.length ≤ outC)
    (C : Finset (Fin 2)) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
    {prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) α}
    {k : ℕ} (hk : k ≤ inC)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec pkePartyPort pkeRealNetPort).requestCost
      prog k)
    {s : (corruptRouter C (pkeProtocol E κ C)).State}
    (hs : RealPKEStateCostInv inC keyC outC s) :
    RepliesFitOn (corruptRouter C (pkeProtocol E κ C)) WordInterface.empty
      (WordInterface.exec pkePartyPort pkeRealNetPort) b (outC + 5) oracle prog s sO := by
  induction hprog generalizing s with
  | pure a _ => exact .pure a s sO
  | liftBind op cont m _ ih =>
    have hm : m ≤ inC := le_trans (Nat.le_add_right m _) hk
    rcases op with _ | q
    · exact .coin fun u => ih u hm hs
    · have hq : ((WordInterface.exec pkePartyPort pkeRealNetPort).request q).length ≤ inC :=
        Nat.le_of_succ_le (le_trans (Nat.le_add_left _ m) hk)
      have hstep (y) (hy : y ∈ (Machine.closeEval
          (((corruptRouter C (pkeProtocol E κ C)).handle q).run s)).support) :
          ((WordInterface.exec pkePartyPort pkeRealNetPort).reply q y.1).length ≤ outC + 5 ∧
            RealPKEStateCostInv inC keyC outC y.2 := by
        rcases q with ⟨i, req⟩ | ⟨i, req⟩ | nq
        · by_cases hi : i ∈ C
          · supp_cases hy [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure,
              Machine.closeEval_pure]
            exact ⟨Nat.zero_le _, hs⟩
          · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
            have hp := realPKE_party_costInv hleK hkey henc hdec C i req hs hq hy
            exact ⟨hp.1.trans (Nat.le_succ _), hp.2⟩
        · by_cases hi : i ∈ C
          · rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at hy
            change y ∈ (Machine.closeEval (((pkeProtocol E κ C).handle (.inl (i, req))).run s >>=
              fun z => pure (Sum.inl z.1, z.2))).support at hy
            supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure] with ⟨z, hz, rfl⟩
            have hp := realPKE_party_costInv hleK hkey henc hdec C i req hs
              ((Nat.le_succ _).trans hq) hz
            exact ⟨Nat.succ_le_succ hp.1, hp.2⟩
          · supp_cases hy [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure,
              Machine.closeEval_pure]
            exact ⟨show 1 ≤ outC + 5 by omega, hs⟩
        · change y ∈ (Machine.closeEval (((pkeProtocol E κ C).handle (.inr nq)).run s >>=
            fun z => pure (Sum.inr z.1, z.2))).support at hy
          supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure] with ⟨z, hz, rfl⟩
          refine ⟨show 1 ≤ outC + 5 by omega, ?_⟩
          cases nq with
          | deliver0 =>
            rcases hp : s.pending0 with _ | (ks | c) <;>
              supp_cases hz [pkeProtocol, StateT.run, hp, Machine.closeEval_pure]
            · exact hs
            · exact ⟨fun _ h => Option.some.inj h ▸ hs.p0_le _ hp, by rintro _ ⟨⟩, by rintro _ ⟨⟩,
                hs.p1_le, hs.r1_le⟩
            · exact ⟨hs.keys_le, by rintro _ ⟨⟩, fun _ h =>
                RealReady0.decrypt.inj (Option.some.inj h) ▸ hs.p0_le _ hp, hs.p1_le, hs.r1_le⟩
          | deliver1 =>
            rcases hp : s.pending1 with _ | c <;>
              supp_cases hz [pkeProtocol, StateT.run, hp, Machine.closeEval_pure]
            · exact hs
            · exact ⟨hs.keys_le, hs.p0_le, hs.r0_le, by rintro _ ⟨⟩,
                fun _ h => Option.some.inj h ▸ hs.p1_le c hp⟩
      refine .query (fun x hx => ?_) (fun x hx => ?_) <;>
        supp_cases hx [runWith_lowerWith_empty] with ⟨y, hy, rfl⟩
      exacts [(hstep y hy).1, ih y.1 hm (hstep y hy).2]

/-- Minimal-hypothesis real-side `Computational.ExecCap` for `pkeProtocol E` paired with any
strict-PPT `AdversaryRequestCostBounded` adversary `A` and `HasPolyRequestCost` environment `Z`
(`#10521`, `#5293`). Proved via a direct `RealPKEState` length invariant from `hE` alone (no
`WordPKEScheme.validMsg` or `WordPKEScheme.dummy` computability, `WordPKEScheme.OutputBounded`,
`WordPKEScheme.Correct`, `Encryption.INDCCA2On`, or `Environment.IsPPT` hypotheses). -/
theorem execCap_pkeProtocol_of_cost {E : WordPKEScheme} (hE : E.IsPPT)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    (hA : A.IsPPT pkeRealNetPort control)
    (hAcost : AdversaryRequestCostBounded pkeRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 PKEInput PKEOutput Q R)
    (hCost : HasPolyRequestCost pkePartyPort control Z) :
    Computational.ExecCap pkePartyPort pkeNetPort control (pkeProtocol E) A C Z := by
  refine ⟨(hA.liftAdversary (party := pkePartyPort)).replyCapOn_of_cost C Z hCost, ?_⟩
  obtain ⟨B, hB, hAbs⟩ := hasPolyRequestCost_absorbAdversary pkePartyPort pkeRealNetPort control
    hAcost C Z hCost
  obtain ⟨_, outB, houtB, hbd⟩ := pkeScheme_length_bounds hE
  let qm (e : EnvParam) := B (e.secParam, e.aux)
  refine ⟨fun e => outB (e.secParam, qm e, qm e) + 5, by realize_ppt [qm],
    fun e _ oracle sO s0 hs0 => ?_⟩
  supp_cases hs0 [corruptRouter, pkeProtocol, ProbComp.eval_pure]
  obtain ⟨_, hleK, hkey, henc, hdec⟩ := hbd e.secParam (qm e) (qm e)
  exact repliesFitOn_pkeProtocol_of_cost hleK hkey henc hdec C oracle sO le_rfl
    (hAbs e.secParam e.aux)
    ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩

/-! ### 4. Hardened asymptotic `Profile.execCut` witnesses and emulation -/

private theorem exec_compSim_pkeSim_dummy (E : WordPKEScheme) (C : Finset (Fin 2))
    (Z : Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) :
    exec (fpke E.validMsg E.dummy).toProtocol
        (compSim (pkeSim E) (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ)
          (RoutedNetR PKEOutput Unit))) C Z =
      exec (fpke E.validMsg E.dummy).toProtocol (pkeSim E) C Z := by
  funext κ z
  rw [exec_compSim, absorbAdversary_dummy]

private theorem wordPKEScheme_default_leakagePPT
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) :
    ({ keyGen, encrypt, decrypt } : WordPKEScheme).LeakagePPT :=
  ⟨.const true, by realize_ppt, fun _ _ _ => rfl, fun _ m _ => by simp⟩

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; two-party static-corruption pull-based
word-port UC with sealed-coin black-box port corruption for `0 ∈ C` and `C = {1}`, `dummyAdversary`
only, and `HasPolyRequestCost` on environments): `Profile.execCut`-hardened designated witness
pairing `dummyAdversary` directly with `pkeSim E` (without `compSim`) for any perfectly correct,
strict-PPT, `INDCCA2On`-secure `WordPKEScheme` `E` with `E.LeakagePPT` (no
`WordPKEScheme.OutputBounded` required). -/
theorem witness_pkeProtocol_execCut_dummy {E : WordPKEScheme}
    (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt) :
    Computational.Witness pkePartyPort pkeRealNetPort (pkeExecCutSource pkeRealNetPort)
      (pkeExecCutTarget E.validMsg E.dummy pkeRealNetPort) (pkeProtocol E)
      (fpke E.validMsg E.dummy).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      (pkeSim E) := by
  have hD := pkeExecCutSource_eligible_dummy
  have w := witness_pkeProtocol hPPT hLeak hCorr hCCA pkeRealNetPort _ ⟨hD.1, trivial⟩
  refine ⟨⟨pkeSim_isPPT hPPT, trivial⟩,
    fun C Z hZ => ⟨hZ.1, execCap_fpke_pkeSim_of_cost C (fun _ => hLeak.dummy) hPPT Z hZ.2⟩,
    fun C Z hZ => (w.close C Z ⟨hZ.1, fun _ =>
      execCap_pkeProtocol_of_cost hPPT hD.1 hD.2 C Z hZ.2⟩).trans
        (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim_pkeSim_dummy])⟩

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; two-party static-corruption pull-based
word-port UC with sealed-coin black-box port corruption for `0 ∈ C` and `C = {1}`,
`AdversaryRequestCostBounded` `#5293`, and `HasPolyRequestCost` on environments):
`Profile.execCut`-hardened witness pairing any `pkeExecCutSource`-eligible adversary `A` with
`compSim (pkeSim E) A` for any general (not necessarily `OutputBounded`) `WordPKEScheme` `E`. -/
theorem witness_pkeProtocol_execCut {E : WordPKEScheme}
    (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A) :
    Computational.Witness pkePartyPort control (pkeExecCutSource control)
      (pkeExecCutTarget E.validMsg E.dummy control) (pkeProtocol E)
      (fpke E.validMsg E.dummy).toProtocol A (compSim (pkeSim E) A) :=
  (witness_pkeProtocol hPPT hLeak hCorr hCCA control A ⟨hA.1, trivial⟩).mono
    (fun h => ⟨h.1, trivial⟩)
    (fun C Z hZ => ⟨hZ.1, fun _ =>
      execCap_pkeProtocol_of_cost hPPT hA.1 hA.2 C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1,
      execCap_fpke_compSim_pkeSim_of_cost C (fun _ => hLeak.dummy) hPPT hA.1 hA.2 Z hZ.2⟩)

/-- Library construction advancing `#10521` (same model boundary as `witness_pkeProtocol_execCut`;
not unrestricted `Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC
[Canetti2020]): `pkeProtocol E` emulates `(fpke E.validMsg E.dummy).toProtocol` from the
scheme-independent profile `pkeExecCutSource control` into `pkeExecCutTarget E.validMsg E.dummy
control` at every control port `control` (no `WordPKEScheme.OutputBounded` required). -/
theorem emulatesOn_pkeProtocol_execCut {E : WordPKEScheme}
    (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn pkePartyPort control (pkeExecCutSource control)
      (pkeExecCutTarget E.validMsg E.dummy control) (pkeProtocol E)
      (fpke E.validMsg E.dummy).toProtocol :=
  fun A hA => ⟨compSim (pkeSim E) A, witness_pkeProtocol_execCut hPPT hLeak hCorr hCCA control A hA⟩

/-- Library construction advancing `#10521` (same model boundary as `witness_pkeProtocol_execCut`):
specializes `witness_pkeProtocol_execCut` to `Encryption.WordINDCCA2` and `fpkeWord` (all bit
strings valid, length-only leakage; no `OutputBounded` required). -/
theorem witness_pkeProtocol_wordINDCCA2_execCut
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    (hCCA : Encryption.WordINDCCA2 keyGen encrypt decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.Witness pkePartyPort control (pkeExecCutSource control)
      (pkeExecCutTarget E.validMsg E.dummy control) (pkeProtocol E) fpkeWord.toProtocol
      A (compSim (pkeSim E) A) :=
  witness_pkeProtocol_execCut ⟨hKeyGen, hEncrypt, hDecrypt⟩
    (wordPKEScheme_default_leakagePPT keyGen encrypt decrypt) hCorr
    ((wordPKEScheme_validPair (keyGen := keyGen) (encrypt := encrypt) (decrypt := decrypt)) ▸ hCCA)
    control A hA

/-- Library construction advancing `#10521` (same model boundary as `witness_pkeProtocol_execCut`):
specializes `emulatesOn_pkeProtocol_execCut` to `Encryption.WordINDCCA2` and `fpkeWord`. -/
theorem emulatesOn_pkeProtocol_wordINDCCA2_execCut
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    (hCCA : Encryption.WordINDCCA2 keyGen encrypt decrypt)
    {Q R : Type} (control : WordPort Q R) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.EmulatesOn pkePartyPort control (pkeExecCutSource control)
      (pkeExecCutTarget E.validMsg E.dummy control) (pkeProtocol E) fpkeWord.toProtocol :=
  fun A hA => ⟨compSim (pkeSim _) A,
    witness_pkeProtocol_wordINDCCA2_execCut hKeyGen hEncrypt hDecrypt hCorr hCCA control A hA⟩

/-- Library construction advancing `#10521` (same model boundary as `witness_cramerShoup` and
`witness_pkeProtocol_execCut`): hardens `witness_cramerShoup` into `pkeExecCutTarget` for any
`DecodablePrimeOrderGroupFamily` `F` (not requiring `OutputBounded`; for `schnorrDecodableGroups`,
`boundedEmulation_cramerShoup` gives full `Computational.BoundedEmulation`). -/
theorem witness_cramerShoup_execCut {F : DecodablePrimeOrderGroupFamily}
    {H : (F.Desc × List Bool) × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd F.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
      (fun _ p => F.toPrimeOrderGroupFamily.isCramerShoupHashInput false F.isElem p.1))
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A) :
    let E := cramerShoupWordPKEScheme F H d keyLen
    Computational.Witness pkePartyPort control (pkeExecCutSource control)
      (pkeExecCutTarget (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n))) control) (pkeProtocol E)
      (fpke (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n)))).toProtocol A (compSim (pkeSim E) A) :=
  let hPPT := cramerShoupWordPKEScheme_isPPT hH hd hkeyLen
  let hLeak := cramerShoupWordPKEScheme_leakagePPT H keyLen hd
  (witness_cramerShoup hH hd hkeyLen hDDH hCR control A ⟨hA.1, trivial⟩).mono
    (fun h => ⟨h.1, trivial⟩)
    (fun C Z hZ => ⟨hZ.1, fun _ =>
      execCap_pkeProtocol_of_cost hPPT hA.1 hA.2 C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1,
      execCap_fpke_compSim_pkeSim_of_cost C (fun _ => hLeak.dummy) hPPT hA.1 hA.2 Z hZ.2⟩)

/-- Library construction advancing `#10521` (same model boundary as `witness_cramerShoup_execCut`):
`Computational.EmulatesOn` for multiplicative Cramer-Shoup over an arbitrary
`DecodablePrimeOrderGroupFamily` into `pkeExecCutTarget`. -/
theorem emulatesOn_cramerShoup_execCut {F : DecodablePrimeOrderGroupFamily}
    {H : (F.Desc × List Bool) × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd F.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
      (fun _ p => F.toPrimeOrderGroupFamily.isCramerShoupHashInput false F.isElem p.1))
    {Q R : Type} (control : WordPort Q R) :
    let E := cramerShoupWordPKEScheme F H d keyLen
    Computational.EmulatesOn pkePartyPort control (pkeExecCutSource control)
      (pkeExecCutTarget (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n))) control) (pkeProtocol E)
      (fpke (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n)))).toProtocol :=
  fun A hA => ⟨compSim (pkeSim _) A,
    witness_cramerShoup_execCut hH hd hkeyLen hDDH hCR control A hA⟩

/-! ### 5. Concrete `Profile.execCut` profiles, witnesses, and emulation -/

/-- Library construction (`#10521`, `#5293`): scheme- and protocol-independent concrete source
profile restricting `Computational.ConcreteProfile.ofRuntime` of `pkeExecCutSource control` to
corrupted-decryptor sessions (`0 ∈ C`). -/
@[expose] def pkeExecCutCorruptConcreteSource {Q R : Type} (control : WordPort Q R)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 PKEInput PKEOutput PKENetQ Unit Q R
      Computational.RuntimeBudget where
  adversary := (pkeExecCutSource control).Eligible control
  tester κ b A C Z draw :=
    (0 : Fin 2) ∈ C ∧ (Computational.ConcreteProfile.ofRuntime pkePartyPort control
      (pkeExecCutSource control) minCap).tester κ b A C Z draw

/-- Library construction (`#10521`, `#5293`): `Computational.RuntimeBudget`-indexed ideal target
profile wrapping `pkeExecCutTarget validMsg dummy control`. -/
@[expose] def pkeExecCutConcreteTarget (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {Q R : Type} (control : WordPort Q R)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime pkePartyPort control
    (pkeExecCutTarget validMsg dummy control) minCap

/-- Unconditional `0`-error concrete witness pairing `dummyAdversary` directly with `pkeSim E`
whenever the decryptor is corrupted (`0 ∈ C`), requiring only `E.IsPPT` (no `E.validMsg` or
`E.dummy` computability, since `0 ∈ C` fixes `PKEState.decryptorCorrupt = true` on every reachable
`fpke` state; under `pkeProtocol E`'s sealed-key corruption model; `#10521`, `#5293`, `#8377`). -/
theorem concreteWitness_pkeProtocol_corruptDecryptor_execCut_dummy (E : WordPKEScheme)
    (hPPT : E.IsPPT)
    {minCap₁ minCap₂ : ℕ → ℕ} (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteWitness
      (pkeExecCutCorruptConcreteSource pkeRealNetPort minCap₁)
      (pkeExecCutConcreteTarget E.validMsg E.dummy pkeRealNetPort minCap₂)
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) (pkeSim E)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨pkeSim_isPPT hPPT, trivial⟩
  carry _ _ C Z _ h := ⟨execCap_fpke_pkeSim_of_cost C (fun h0 => absurd h.1 h0) hPPT Z h.2.1,
    (hmin _).trans h.2.2.1, h.2.2.2⟩
  bound κ b C Z draw h := by
    simpa only [exec_compSim_pkeSim_dummy] using
      pkeProtocol_corruptDecryptor_indistinguishableWithin E
        (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
        h.1 draw (fun _ (_ : Computational.RuntimeBudget) _ => True) κ b Z trivial

/-- Unconditional `0`-error concrete witness pairing any `pkeExecCutSource`-eligible adversary `A`
with `compSim (pkeSim E) A` whenever `0 ∈ C`, requiring only `E.IsPPT` (no `E.validMsg` or `E.dummy`
computability; under `pkeProtocol E`'s sealed-key corruption model; `#10521`, `#5293`, `#8377`). -/
theorem concreteWitness_pkeProtocol_corruptDecryptor_execCut (E : WordPKEScheme)
    (hPPT : E.IsPPT)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A)
    {minCap₁ minCap₂ : ℕ → ℕ} (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteWitness
      (pkeExecCutCorruptConcreteSource control minCap₁)
      (pkeExecCutConcreteTarget E.validMsg E.dummy control minCap₂)
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol A (compSim (pkeSim E) A)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨compSim_pkeSim_isPPT hPPT hA.1, trivial⟩
  carry _ _ C Z _ h :=
    ⟨execCap_fpke_compSim_pkeSim_of_cost C (fun h0 => absurd h.1 h0) hPPT hA.1 hA.2 Z h.2.1,
      (hmin _).trans h.2.2.1, h.2.2.2⟩
  bound κ b _ Z draw h :=
    pkeProtocol_corruptDecryptor_indistinguishableWithin E A h.1 draw
      (fun _ (_ : Computational.RuntimeBudget) _ => True) κ b Z trivial

/-- Unconditional `0`-error `Computational.ConcreteEmulates` whenever `0 ∈ C`, requiring only
`E.IsPPT` (no `E.validMsg` or `E.dummy` computability; under `pkeProtocol E`'s sealed-key corruption
model; `#10521`, `#5293`, `#8377`). -/
theorem concreteEmulates_pkeProtocol_corruptDecryptor_execCut (E : WordPKEScheme)
    (hPPT : E.IsPPT)
    {Q R : Type} (control : WordPort Q R)
    {minCap₁ minCap₂ : ℕ → ℕ} (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (pkeExecCutCorruptConcreteSource control minCap₁)
      (pkeExecCutConcreteTarget E.validMsg E.dummy control minCap₂)
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨compSim (pkeSim E) A,
    concreteWitness_pkeProtocol_corruptDecryptor_execCut E hPPT control A hA hmin⟩

/-- Library construction (`#5293`, `#8377`, `#10521`): conditional saved-coin concrete source
profile combining `pkeExecCutSource control` with `PKESavedCoinWithin`. For `0 ∉ C`,
`PKESavedCoinWithin` embeds `WithinCCA` on the proof-constructed `pkeCCA2Adversary` and
`RepliesFitOn` with respect to `pkeSim E`. -/
@[expose] def pkeExecCutSavedCoinSource (E : WordPKEScheme) {Q R : Type} (control : WordPort Q R)
    {Res UCRes : Type*} (WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    Computational.ConcreteProfile 2 PKEInput PKEOutput PKENetQ Unit Q R UCRes where
  adversary := (pkeExecCutSource control).Eligible control
  tester κ r A C Z draw :=
    (pkeExecCutSource control).Tests pkePartyPort control A C Z ∧
      PKESavedCoinWithin E C A draw WithinCCA mapRes hops κ r Z

/-- Library construction (`#10521`): concrete target profile enforcing `pkeExecCutTarget.Tests`
(including `Environment.IsPPT` and ideal-side `Computational.ExecCap`), discarding the security
parameter `κ`, resource index `r : UCRes`, and auxiliary-input sampler `draw`. -/
@[expose] def pkeExecCutIdealConcreteTarget (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {Q R : Type} (control : WordPort Q R)
    (UCRes : Type*) :
    Computational.ConcreteProfile 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R UCRes where
  adversary := (pkeExecCutTarget validMsg dummy control).Eligible control
  tester _ _ S C Z _ :=
    (pkeExecCutTarget validMsg dummy control).Tests pkePartyPort control S C Z

/-- Conditional algebraic transfer step (not a standalone concrete security theorem; `#5293`,
`#8377`, `#10521`): `ConcreteWitness` pairing `dummyAdversary` directly with `pkeSim E` across all
static corruption sets `C ⊆ Fin 2` with error `dyadicSize (hops κ r) * εCCA κ (mapRes κ r)`
(tightened to `0` for `0 ∈ C` by `concreteWitness_pkeProtocol_corruptDecryptor_execCut_dummy`).
Requires no `E.validMsg` computability. Inherits `PKESavedCoinWithin`'s `pkeSim`-dependent
`RepliesFitOn` and `WithinCCA` premises when `0 ∉ C`, and targets `pkeExecCutIdealConcreteTarget`
(which drops `UCRes` and `draw`). -/
theorem concreteWitness_pkeProtocol_execCut_dummy_of_reduction_within {E : WordPKEScheme}
    (hPPT : E.IsPPT)
    (hdum : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hdummyValid : ∀ κ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ κ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hCorr : E.Correct)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval)
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    Computational.ConcreteWitness
      (pkeExecCutSavedCoinSource E pkeRealNetPort WithinCCA mapRes hops)
      (pkeExecCutIdealConcreteTarget E.validMsg E.dummy pkeRealNetPort UCRes)
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) (pkeSim E)
      (fun _ r => r) (fun κ r => dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) where
  eligible := ⟨pkeSim_isPPT hPPT, trivial⟩
  carry _ _ C Z _ h := ⟨h.1.1, execCap_fpke_pkeSim_of_cost C (fun _ => hdum) hPPT Z h.1.2⟩
  bound κ r C Z draw h := by
    have hle := pkeProtocol_indistinguishableWithin_of_reduction_within hdummyValid
      hdummyIdem hCorr
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      C draw hCCA mapRes hops κ r Z h.2
    simp only [exec_compSim_pkeSim_dummy] at hle
    exact hle.trans (by
      split_ifs
      · exact zero_le
      · exact le_rfl)

/-- Conditional algebraic transfer step (not a standalone concrete security theorem; `#5293`,
`#8377`, `#10521`): `ConcreteWitness` pairing any `pkeExecCutSource`-eligible adversary `A` with
`compSim (pkeSim E) A` across all `C ⊆ Fin 2` with error
`dyadicSize (hops κ r) * εCCA κ (mapRes κ r)`. Requires no `E.validMsg` computability. Inherits
`PKESavedCoinWithin` when `0 ∉ C`, and targets `pkeExecCutIdealConcreteTarget` (which drops `UCRes`
and `draw`). -/
theorem concreteWitness_pkeProtocol_execCut_of_reduction_within {E : WordPKEScheme}
    (hPPT : E.IsPPT)
    (hdum : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hdummyValid : ∀ κ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ κ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hCorr : E.Correct)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval)
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    Computational.ConcreteWitness
      (pkeExecCutSavedCoinSource E control WithinCCA mapRes hops)
      (pkeExecCutIdealConcreteTarget E.validMsg E.dummy control UCRes)
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol A (compSim (pkeSim E) A)
      (fun _ r => r) (fun κ r => dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) where
  eligible := ⟨compSim_pkeSim_isPPT hPPT hA.1, trivial⟩
  carry _ _ C Z _ h :=
    ⟨h.1.1, execCap_fpke_compSim_pkeSim_of_cost C (fun _ => hdum) hPPT hA.1 hA.2 Z h.1.2⟩
  bound κ r C Z draw h :=
    (pkeProtocol_indistinguishableWithin_of_reduction_within hdummyValid hdummyIdem
      hCorr A C draw hCCA mapRes hops κ r Z h.2).trans (by
        split_ifs
        · exact zero_le
        · exact le_rfl)

/-- Conditional algebraic transfer step (same caveat as
`concreteWitness_pkeProtocol_execCut_of_reduction_within`): `Computational.ConcreteEmulates` into
`pkeExecCutIdealConcreteTarget`, without requiring `E.validMsg` computability. -/
theorem concreteEmulates_pkeProtocol_execCut_of_reduction_within {E : WordPKEScheme}
    (hPPT : E.IsPPT)
    (hdum : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hdummyValid : ∀ κ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ κ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hCorr : E.Correct)
    {Q R : Type} (control : WordPort Q R)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval)
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    Computational.ConcreteEmulates
      (pkeExecCutSavedCoinSource E control WithinCCA mapRes hops)
      (pkeExecCutIdealConcreteTarget E.validMsg E.dummy control UCRes)
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol
      (fun _ r => r) (fun κ r => dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) :=
  fun A hA => ⟨compSim (pkeSim E) A,
    concreteWitness_pkeProtocol_execCut_of_reduction_within hPPT hdum hdummyValid hdummyIdem hCorr
      control A hA hCCA mapRes hops⟩

/-- Conditional algebraic transfer step (same caveat as
`concreteWitness_pkeProtocol_execCut_of_reduction_within`): specializes
`concreteWitness_pkeProtocol_execCut_of_reduction_within` to `fpkeWord`. -/
theorem concreteWitness_pkeProtocol_wordINDCCA2_execCut_of_reduction_within
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.ConcreteWitness
      (pkeExecCutSavedCoinSource E control WithinCCA mapRes hops)
      (pkeExecCutIdealConcreteTarget E.validMsg E.dummy control UCRes)
      (pkeProtocol E) fpkeWord.toProtocol A (compSim (pkeSim E) A)
      (fun _ r => r) (fun κ r => dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) :=
  let hLeak := wordPKEScheme_default_leakagePPT keyGen encrypt decrypt
  concreteWitness_pkeProtocol_execCut_of_reduction_within ⟨hKeyGen, hEncrypt, hDecrypt⟩
    hLeak.dummy hLeak.dummy_valid hLeak.dummy_idem hCorr control A hA
    ((wordPKEScheme_validPair (keyGen := keyGen) (encrypt := encrypt) (decrypt := decrypt)) ▸ hCCA)
    mapRes hops

/-- Conditional algebraic transfer step (same caveat as
`concreteWitness_pkeProtocol_execCut_of_reduction_within`): specializes
`concreteEmulates_pkeProtocol_execCut_of_reduction_within` to `fpkeWord`. -/
theorem concreteEmulates_pkeProtocol_wordINDCCA2_execCut_of_reduction_within
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    {Q R : Type} (control : WordPort Q R)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.ConcreteEmulates
      (pkeExecCutSavedCoinSource E control WithinCCA mapRes hops)
      (pkeExecCutIdealConcreteTarget E.validMsg E.dummy control UCRes)
      (pkeProtocol E) fpkeWord.toProtocol
      (fun _ r => r) (fun κ r => dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) :=
  fun A hA => ⟨compSim (pkeSim _) A,
    concreteWitness_pkeProtocol_wordINDCCA2_execCut_of_reduction_within hKeyGen hEncrypt hDecrypt
      hCorr control A hA hCCA mapRes hops⟩

/-! ### 6. Uniform closed strict-PPT execution output laws -/

/-- Under `pkeExecCutSource pkeRealNetPort`, one uniform closed strict-PPT machine in `(1^κ, z)`
realizes the output law (`ProbComp.eval`) of the untruncated ideal execution against `pkeSim E`
(`#10521`, `#5293`). Requires no `WordPKEScheme.OutputBounded`, `WordPKEScheme.Correct`,
`Encryption.INDCCA2On`, or `dummy` validity/idempotence. -/
theorem isPPT_ideal_exec_pkeProtocol_dummy_execCut {E : WordPKEScheme}
    (hPPT : E.IsPPT)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => E.validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hdum : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    (C : Finset (Fin 2))
    {Z : Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)}
    (hZ : (pkeExecCutSource pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) C Z) :
    IsPPT encBool (exec (fpke E.validMsg E.dummy).toProtocol (pkeSim E) C Z) :=
  have hcap := execCap_fpke_pkeSim_of_cost C (fun _ => hdum) hPPT Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex pkeInputPort)
    (fpke_isPPT E.validMsg E.dummy hvalid hdum).toProtocol (pkeSim_isPPT hPPT) hZ.1 C hcap.1 hcap.2

/-- Under `pkeExecCutSource control`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law (`ProbComp.eval`) of the untruncated ideal execution against `compSim (pkeSim E) A`
(`#10521`, `#5293`). Requires no `WordPKEScheme.OutputBounded`, `WordPKEScheme.Correct`,
`Encryption.INDCCA2On`, or `dummy` validity/idempotence. -/
theorem isPPT_ideal_exec_pkeProtocol_execCut {E : WordPKEScheme}
    (hPPT : E.IsPPT)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => E.validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hdum : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
      (encProd encUnary encBits) encBits)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    (hA : (pkeExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 PKEInput PKEOutput Q R}
    (hZ : (pkeExecCutSource control).Tests pkePartyPort control A C Z) :
    IsPPT encBool (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) :=
  have hcap := execCap_fpke_compSim_pkeSim_of_cost C (fun _ => hdum) hPPT hA.1 hA.2 Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex pkeInputPort)
    (fpke_isPPT E.validMsg E.dummy hvalid hdum).toProtocol (compSim_pkeSim_isPPT hPPT hA.1) hZ.1 C
    hcap.1 hcap.2

/-- Under `pkeExecCutSource control`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law (`ProbComp.eval`) of the untruncated real execution of `pkeProtocol E` with `A`
(`#10521`, `#5293`). Requires no `WordPKEScheme.OutputBounded`, `WordPKEScheme.Correct`,
`Encryption.INDCCA2On`, or `dummy` computability. -/
theorem isPPT_real_exec_pkeProtocol_execCut {E : WordPKEScheme}
    (hPPT : E.IsPPT)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => E.validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    (hA : (pkeExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 PKEInput PKEOutput Q R}
    (hZ : (pkeExecCutSource control).Tests pkePartyPort control A C Z) :
    IsPPT encBool (exec (pkeProtocol E) A C Z) :=
  have hcap := execCap_pkeProtocol_of_cost hPPT hA.1 hA.2 C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex pkeInputPort)
    (pkeProtocol_isPPT hPPT hvalid) hA.1 hZ.1 C hcap.1 hcap.2

end Cslib.Crypto.Protocols.UC

end
