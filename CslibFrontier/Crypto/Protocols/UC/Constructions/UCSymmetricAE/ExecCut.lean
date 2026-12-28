/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for UC Symmetric Authenticated Encryption

This module lifts the symmetric authenticated encryption UC realization in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSymmetricAE.lean` from the uncapped target
profile `aeTargetProfile` to `Computational.Profile.execCut` and full
`Computational.BoundedEmulation` (#10521, #5293, #8377). All definitions and theorems here are
original library results in this library's fixed-party (`Fin 2`), single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model (motivated by [Canetti2020],
[KatzLindell2020] §5.2.1 Definition 5.4, and [BonehShoup2023] Theorem 9.2).

## Why both `ProtocolCap`s hold unconditionally

Neither `faeFixedLen.toProtocol` nor `aeProtocol E` is globally `Machine.IsReplyBounded`, because
that predicate quantifies over arbitrary unreachable states holding oversized stored keys or
plaintexts. Along reachable states, however, both endpoints never echo candidate ciphertexts `c`
from `deliverRecv`:

* In `fae validMsg`, every plaintext accepted into `pending0`, `table`, or corrupted-mode `ready1`
  passes `validMsg κ`. Whenever `validMsg κ m = true → m.length ≤ msgBound κ` for a
  `PolynomiallyBounded` length bound (no computability of the bound or of `validMsg` is
  needed), every reachable routed reply fits in `c * (κ + 1) ^ d + 4` bits
  (`protocolCap_fae_of_length`). Specializing to `faeFixedLen` (`msgBound = id`) gives
  `protocolCap_faeFixedLen` unconditionally for every simulator, corruption set, and environment.
* In `aeProtocol E`, the initial key lies in `(E.keyGen κ).eval.support`, `pending0` accepts only
  `κ`-bit plaintexts, `deliverSend` encrypts only `pending0` (bounded by
  `SymmetricCipher.exists_ciphertext_length_bound_of_length_eq`), `poll` returns
  `SymmetricCipher.decryptChecked` (at most `κ` bits), and `getKey` returns at most the initial
  key. Hence `protocolCap_aeProtocol` holds unconditionally for every `SymmetricCipher` `E` (with
  no extra output-length bound hypothesis on `E`), every adversary, every corruption set, and every
  environment.

Consequently, `Computational.ExecCap` collapses to `Computational.AdversaryCap` on both sides
(`execCap_aeProtocol_iff`, `execCap_faeFixedLen_iff`). Because `aeSim E` is globally reply-bounded
(`aeSim_isReplyBounded`) and `compSim_aeSim_isPPT` holds for every strict-PPT adversary,
`Computational.adversaryCap_compSim` carries `Computational.AdversaryCap` from `A` to
`compSim (aeSim E) A` with neither `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`.

## Scope and model boundary

* **Word-port UC model (#5293, #8377, #10521):** two-party (`Fin 2`), single-session,
  static-corruption (`C : Finset (Fin 2)`), pull-based, adversary-scheduled, uniform strict-PPT
  word-port UC with uniform strict-PPT auxiliary-input samplers (not non-uniform advice). No
  equivalence with [Canetti2020]'s cumulative-import ITM model is claimed.
* **Source and target profiles (#10521):** `aeSourceProfile` enforces `Computational.AdversaryCap`
  only when `C = ∅`, and `aeTargetProfile` imposes no `Computational.ExecCap` at all, so both
  admit environment–adversary echo-doubling loops on unbounded control ports when `C` is nonempty
  (and `aeTargetProfile` admits them for `C = ∅` as well). `aeExecCutSource` is scheme-, protocol-,
  and simulator-independent, and uniform across all static corruption sets (no `C = ∅` split): it
  admits every strict-PPT adversary and requires `Computational.AdversaryCap` at every
  `C : Finset (Fin 2)`, matching `Computational.Profile.execCut` on `aeProtocol E` via
  `execCap_aeProtocol_iff`. For
  `dummyAdversary` (and every globally reply-bounded adversary), every strict-PPT environment is
  admitted (`aeExecCutSource_tests_dummy`), including environments that forward untruncated
  ciphertexts from `deliverSend` into `deliverRecv`. For arbitrary strict-PPT adversaries,
  `execCap_aeProtocol_of_cost` supplies `Computational.ExecCap` from a polynomial-time unary bound
  on total per-run `WordInterface.requestCost` (written inline so `PPT.Concrete` stays a private
  import).
* **Fixed-length plaintexts and key compromise:** `aeProtocol E` and `faeFixedLen` retain the
  `κ`-bit plaintext domain, single pending/ready slots, poll-time table lookup, and
  post-key-exchange key exposure (`AENetQ.getKey` returns `some k` iff `C` is nonempty) of
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSymmetricAE.lean`. No claim is made about key
  exchange, forward secrecy, or adaptive corruption.
* **Hardness assumptions:** `faeFixedLen_isPPT`, all `Computational.ProtocolCap` and
  `Computational.ExecCap` theorems, and both closed strict-PPT output-law theorems are
  unconditional (no `SymmetricCipher.RealIdealAE` or `PseudorandomFunction`). Emulation and
  `Computational.BoundedEmulation` assume `SymmetricCipher.RealIdealAE` for a general cipher `E`,
  or `PseudorandomFunction` for `prfEncryptThenMAC`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.aeExecCutSource`: scheme- and simulator-independent source profile
  requiring `Computational.AdversaryCap` across all static corruption sets.
* `Cslib.Crypto.Protocols.UC.aeExecCutTarget`: `Computational.Profile.execCut`-hardened ideal
  target profile for `faeFixedLen.toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.aeExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.aeExecCutSource_tests_dummy`: eligibility of `dummyAdversary` and
  admission of every strict-PPT environment against it.
* `Cslib.Crypto.Protocols.UC.faeFixedLen_isPPT`: uniform strict-PPT certificate for `faeFixedLen`.
* `Cslib.Crypto.Protocols.UC.protocolCap_fae_of_length`,
  `Cslib.Crypto.Protocols.UC.protocolCap_faeFixedLen`,
  `Cslib.Crypto.Protocols.UC.protocolCap_aeProtocol`: reachable `Computational.ProtocolCap` bounds
  with no adversary or environment efficiency or cost hypotheses.
* `Cslib.Crypto.Protocols.UC.execCap_aeProtocol_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_aeProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_faeFixedLen_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_faeFixedLen_aeSim`,
  `Cslib.Crypto.Protocols.UC.execCap_faeFixedLen_compSim_aeSim`: real- and ideal-side
  `Computational.ExecCap` characterizations and certificates.
* `Cslib.Crypto.Protocols.UC.witness_aeProtocol_execCut_dummy`,
  `Cslib.Crypto.Protocols.UC.witness_aeProtocol_execCut`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_aeProtocol_execCut`,
  `Cslib.Crypto.Protocols.UC.boundedEmulation_aeProtocol`: `Computational.Profile.execCut`-hardened
  witnesses, emulation, and full `Computational.BoundedEmulation` from
  `SymmetricCipher.RealIdealAE`.
* `Cslib.Crypto.Protocols.UC.emulatesOn_prfEncryptThenMAC_execCut`,
  `Cslib.Crypto.Protocols.UC.boundedEmulation_prfEncryptThenMAC`: end-to-end PRF instantiations via
  `prfEncryptThenMAC`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_aeProtocol_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_aeProtocol_execCut`: unconditional uniform closed
  strict-PPT output laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1,
  Definition 5.4 and Theorem 5.5 (real/ideal authenticated encryption).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Attack Game 4.2, Definition 4.2, and Theorem 9.2 (PRFs and Encrypt-then-MAC).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped profiles and `faeFixedLen` strict PPT -/

/-- Library definition (no cited definition): scheme-, protocol-, and simulator-independent source
profile for `aeProtocol E` at control port `control`, uniform across all static corruption sets
(#10521). Admits every uniform strict-PPT adversary (no `SteadyAdversaryAdmissible` or
`AdversaryRequestCostBounded`) and requires `Computational.AdversaryCap` for every static
corruption set `C : Finset (Fin 2)`, matching `Computational.Profile.execCut` on `aeProtocol E` via
`execCap_aeProtocol_iff`. -/
@[expose] def aeExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AEInput AEOutput AENetQ AENetR Q R :=
  (Computational.Profile.all aeRealNetPort).withAdversaryCap aePartyPort control

/-- Library definition (no cited definition): `Computational.Profile.execCut`-hardened ideal target
profile for `faeFixedLen.toProtocol` at control port `control` (#10521), on
`(aePartyPort, aeBackPort)` (whose routed network port is `aeIdealNetPort`). Enforces full
ideal-side `Computational.ExecCap` on every admitted test and supplies the target premise of
`Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def aeExecCutTarget {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AEInput AEOutput AEBackQ AEBackR Q R :=
  Computational.Profile.execCut aePartyPort aeBackPort control faeFixedLen.toProtocol

/-- `dummyAdversary` is eligible in `aeExecCutSource aeRealNetPort`. -/
theorem aeExecCutSource_eligible_dummy :
    (aeExecCutSource aeRealNetPort).Eligible aeRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 aeRealNetPort, trivial⟩

/-- Every uniform strict-PPT environment is admitted by `aeExecCutSource aeRealNetPort` against
`dummyAdversary` for every static corruption set `C : Finset (Fin 2)`, including environments whose
outgoing requests forward untruncated oracle replies. -/
theorem aeExecCutSource_tests_dummy (C : Finset (Fin 2))
    {Z : Environment 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)}
    (hZ : Z.IsPPT aePartyPort aeRealNetPort) :
    (aeExecCutSource aeRealNetPort).Tests aePartyPort aeRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)) C Z :=
  ⟨hZ, trivial, Computational.ReplyCap.of_global Z C
    ((Machine.isReplyBounded_id (n := 2) (WordInterface.net aeRealNetPort)).liftRight
      (iL := WordInterface.net aePartyPort))⟩

/-- The fixed-length ideal symmetric AE functionality `faeFixedLen` is uniform strict PPT over
`(aePartyPort, aeBackPort)` (specialization of `fae_isPPT`). -/
theorem faeFixedLen_isPPT : faeFixedLen.IsPPT aePartyPort aeBackPort :=
  fae_isPPT (fun κ m => m.length == κ) (by realize_ppt)

/-! ### Shared reachable-reply helpers -/

private theorem length_aePartyPort_reply_le {L : ℕ} (o : Option AEOutput)
    (ho : ∀ m, o = some (.received (some m)) → m.length ≤ L) :
    (aePartyPort.reply o).length ≤ L + 2 := by
  rcases o with _ | ⟨_ | m⟩
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact Nat.add_le_add_right (ho m rfl) 2

private theorem corruptRouter_ae_step {NQ NR : Type} (net : WordPort NQ NR)
    (C : Finset (Fin 2)) (π : Machine OracleSpec.empty (protocolSpec 2 AEInput AEOutput NQ NR))
    (inv : π.State → Prop) {b L : ℕ}
    (hstep : ∀ q s (y : protocolSpec 2 AEInput AEOutput NQ NR q × π.State), inv s →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b ((π.handle q).run s)) →
      ((WordInterface.protocol aePartyPort net).reply q y.1).length ≤ L ∧ inv y.2)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput NQ) (s : π.State)
    (x : execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput NQ) (RoutedNetR AEOutput NR) q × π.State)
    (hs : inv s)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C π).handle q).run s))) :
    ((WordInterface.exec aePartyPort (WordPort.sum aePartyPort net)).reply q x.1).length ≤ L + 1 ∧
      inv x.2 := by
  have hmap : ∀ {α : Type} (f : α → RoutedNetR AEOutput NR)
      (t : StateT π.State (ProbOracleComp OracleSpec.empty) α)
      {z : RoutedNetR AEOutput NR × π.State},
      z ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b ((f <$> t).run s)) →
      ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b (t.run s)),
        Prod.map f id y = z := by
    intro α f t z hz
    rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hz
    exact OracleComp.mem_supportWith_map_iff.mp hz
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C π hi inp] at hx
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
      exact ⟨Nat.zero_le (L + 1), hs⟩
    · rw [corruptRouter_handle_inl_of_notMem C π hi inp] at hx
      obtain ⟨hl, hs'⟩ := hstep (.inl (i, inp)) s x hs hx
      exact ⟨hl.trans (Nat.le_succ L), hs'⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C π hi inp] at hx
      obtain ⟨y, hy, rfl⟩ := hmap Sum.inl (π.handle (.inl (i, inp))) hx
      obtain ⟨hl, hs'⟩ := hstep (.inl (i, inp)) s y hs hy
      exact ⟨Nat.succ_le_succ hl, hs'⟩
    · rw [corruptRouter_handle_inr_inl_of_notMem C π hi inp] at hx
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
      exact ⟨Nat.succ_le_succ (Nat.zero_le L), hs⟩
  · rw [corruptRouter_handle_inr_inr C π nq] at hx
    obtain ⟨y, hy, rfl⟩ := hmap Sum.inr (π.handle (.inr nq)) hx
    obtain ⟨hl, hs'⟩ := hstep (.inr nq) s y hs hy
    exact ⟨Nat.succ_le_succ hl, hs'⟩

/-! ### Ideal-side and real-side `ProtocolCap` and `ExecCap` -/

/-- Reachable plaintext-length invariant on `AEState` for `fae validMsg`. -/
private structure AEStateBounded (κ L : ℕ) (s : AEState) : Prop where
  secParam : s.secParam = κ
  pending0 : ∀ m, s.pending0 = some m → m.length ≤ L
  ready1 : ∀ m, s.ready1 = some (.plaintext (some m)) → m.length ≤ L
  table : ∀ c m, s.table.lookup c = some m → m.length ≤ L

private theorem aeState_input_bounded {validMsg : ℕ → List Bool → Bool} {κ L : ℕ}
    (hlen : ∀ m, validMsg κ m = true → m.length ≤ L)
    (i : Fin 2) (inp : AEInput) {s : AEState} (hs : AEStateBounded κ L s) :
    (aePartyPort.reply (AEState.input validMsg i inp s).1).length ≤ L + 3 ∧
      AEStateBounded κ L (AEState.input validMsg i inp s).2 := by
  dsimp only [AEState.input]
  split_ifs <;> cases inp with
  | poll =>
    first
    | exact ⟨Nat.zero_le _, hs⟩
    | cases hr : s.ready1 with
      | none => exact ⟨Nat.zero_le _, hs⟩
      | some r =>
        refine ⟨(length_aePartyPort_reply_le _ fun m hm => ?_).trans (Nat.le_succ _),
          hs.secParam, hs.pending0, (fun _ h => nomatch h), hs.table⟩
        simp only [Option.some.injEq, AEOutput.received.injEq] at hm
        cases r with
        | tableRef c => exact hs.table c m hm
        | plaintext m? => exact hs.ready1 m (hr.trans (congrArg (some ∘ AEReady1.plaintext) hm))
  | send m =>
    dsimp only
    first
    | exact ⟨Nat.zero_le _, hs⟩
    | split_ifs with hok
      · simp only [Bool.and_eq_true, hs.secParam] at hok
        exact ⟨Nat.zero_le _, hs.secParam,
          fun _ hm' => Option.some.inj hm' ▸ hlen m hok.2, hs.ready1, hs.table⟩
      · exact ⟨Nat.zero_le _, hs⟩

private theorem aeState_backdoor_bounded {validMsg : ℕ → List Bool → Bool} {κ L : ℕ}
    (hlen : ∀ m, validMsg κ m = true → m.length ≤ L)
    (q : AEBackQ) {s : AEState} (hs : AEStateBounded κ L s) :
    (aeBackPort.reply (AEState.backdoor validMsg q s).1).length ≤ L + 3 ∧
      AEStateBounded κ L (AEState.backdoor validMsg q s).2 := by
  have hack : (aeBackPort.reply .ack).length ≤ L + 3 := Nat.succ_le_succ (Nat.zero_le _)
  cases q with
  | readPendingSend =>
    refine ⟨?_, hs⟩
    dsimp only [AEState.backdoor]
    cases hp : s.pending0 with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some m =>
      cases s.anyCorrupt
      · exact Nat.add_le_add_right (List.length_replicate.le.trans (hs.pending0 m hp)) 3
      · exact Nat.add_le_add_right (hs.pending0 m hp) 3
  | deliverSend c =>
    dsimp only [AEState.backdoor]
    cases hp : s.pending0 with
    | none => exact ⟨hack, hs⟩
    | some m =>
      refine ⟨hack, hs.secParam, (fun _ h => nomatch h), hs.ready1, fun c' m' hlu => ?_⟩
      cases hc : s.anyCorrupt <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, lookup_insertTableIfAbsent] at hlu
      · split_ifs at hlu
        · exact hs.table c' m' hlu
        · exact Option.some.inj hlu ▸ hs.pending0 m hp
        · exact hs.table c' m' hlu
      · exact hs.table c' m' hlu
  | deliverRecv c m? =>
    refine ⟨hack, hs.secParam, hs.pending0, fun m hm => ?_, hs.table⟩
    dsimp only [AEState.backdoor] at hm
    split_ifs at hm
    · simp only [Option.some.injEq, AEReady1.plaintext.injEq, Option.filter_eq_some_iff,
        hs.secParam] at hm
      exact hlen m hm.2
    · cases hm

/-- Library theorem (no cited result): whenever every plaintext accepted by `validMsg κ` has length
at most `msgBound κ` for a `PolynomiallyBounded` function `msgBound`, `(fae validMsg).toProtocol`
satisfies `Computational.ProtocolCap` unconditionally for every ideal adversary `S`, static
corruption set `C : Finset (Fin 2)`, and environment `Z` (#10521). Requires no computability of
`msgBound` or `validMsg` and no efficiency or request-cost hypothesis on `S` or `Z`. -/
theorem protocolCap_fae_of_length {Q R : Type}
    {validMsg : ℕ → List Bool → Bool} {msgBound : ℕ → ℕ}
    (hpoly : PolynomiallyBounded msgBound)
    (hlen : ∀ κ m, validMsg κ m = true → m.length ≤ msgBound κ)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R) :
    Computational.ProtocolCap aePartyPort aeBackPort (fae validMsg).toProtocol S C Z := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hpoly
  let cap : EnvParam → ℕ := fun e => c * (e.secParam + 1) ^ d + 3 + 1
  refine ⟨cap, by realize_ppt [cap], fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs0
  have hL : ∀ m, validMsg e.secParam m = true → m.length ≤ c * (e.secParam + 1) ^ d :=
    fun m hm => (hlen e.secParam m hm).trans (hcd e.secParam)
  refine RepliesFitOn.of_inv _ WordInterface.empty _ e.replyBound (cap e)
    (AEStateBounded e.secParam (c * (e.secParam + 1) ^ d))
    (corruptRouter_ae_step aeBackPort C ((fae validMsg).toProtocol e.secParam C) _
      fun q s y hs hy => ?_)
    oracle _ _ ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩ sO
  rcases q with ⟨i, inp⟩ | bq <;>
    (dsimp only [IdealFunctionality.toProtocol, fae, StateT.run] at hy
     rw [ProbOracleComp.sample_pure] at hy
     obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy)
  · exact aeState_input_bounded hL i inp hs
  · exact aeState_backdoor_bounded hL bq hs

/-- Library theorem (no cited result): `faeFixedLen.toProtocol` satisfies
`Computational.ProtocolCap` unconditionally for every ideal adversary `S`, static corruption set
`C : Finset (Fin 2)`, and environment `Z` (#10521), with no efficiency or request-cost
hypotheses. -/
theorem protocolCap_faeFixedLen {Q R : Type}
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R) :
    Computational.ProtocolCap aePartyPort aeBackPort faeFixedLen.toProtocol S C Z :=
  protocolCap_fae_of_length PolynomiallyBounded.id (fun _ _ h => (beq_iff_eq.mp h).le) S C Z

/-- Reachable state invariant on `RealAEState` for `aeProtocol E`. -/
private structure RealAEStateBounded (E : SymmetricCipher) (κ : ℕ) (s : RealAEState) : Prop where
  key : s.key ∈ (E.keyGen κ).eval.support
  pending0 : ∀ m, s.pending0 = some m → m.length = κ

/-- Library theorem (no cited result): `aeProtocol E` satisfies `Computational.ProtocolCap`
unconditionally for every `SymmetricCipher` `E`, adversary `A`, static corruption set
`C : Finset (Fin 2)`, and environment `Z` (#10521). Requires no `SymmetricCipher.RealIdealAE`, no
extra output-length bound on `E`, and no efficiency or request-cost hypothesis on `A` or `Z`. -/
theorem protocolCap_aeProtocol {Q R : Type} (E : SymmetricCipher)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R) :
    Computational.ProtocolCap aePartyPort aeNetPort (aeProtocol E) A C Z := by
  obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨ck, dk, hck⟩ := E.keyGen_ppt.length_le
  let inner : ℕ → ℕ := fun κ => ctBound κ + ck * (κ + 1) ^ dk + (κ + 2)
  refine ⟨fun e => inner e.secParam + 1, by realize_ppt [inner], fun e _ oracle sO s0 hs0 => ?_⟩
  supp_cases hs0 [corruptRouter, aeProtocol] with ⟨k, hk, rfl⟩
  refine RepliesFitOn.of_inv _ WordInterface.empty _ e.replyBound (inner e.secParam + 1)
    (RealAEStateBounded E e.secParam)
    (corruptRouter_ae_step aeNetPort C (aeProtocol E e.secParam C) _ fun q s y hs hy => ?_)
    oracle _ _ ⟨hk, fun _ h => nomatch h⟩ sO
  rcases q with ⟨i, inp⟩ | nq
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    dsimp only [RealAEState.partyStep, WordInterface.protocol, WordInterface.sum, WordInterface.net]
    split_ifs
    · cases inp with
      | poll => exact ⟨Nat.zero_le _, hs⟩
      | send m =>
        dsimp only
        split_ifs with hok
        · simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact ⟨Nat.zero_le _, hs.key, fun _ hm => Option.some.inj hm ▸ hok.2⟩
        · exact ⟨Nat.zero_le _, hs⟩
    · cases inp with
      | send _ => exact ⟨Nat.zero_le _, hs⟩
      | poll =>
        cases s.ready1 with
        | none => exact ⟨Nat.zero_le _, hs⟩
        | some c =>
          refine ⟨(length_aePartyPort_reply_le (L := e.secParam) _ fun m hm =>
              (E.decryptChecked_length_eq e.secParam s.key c m
                (by simpa only [Option.some.injEq, AEOutput.received.injEq] using hm)).le).trans
              (Nat.le_add_left _ _), hs.key, hs.pending0⟩
  · dsimp only [aeProtocol, StateT.run, RealAEState.netStep] at hy
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample] at hy
    cases nq with
    | deliverSend =>
      cases hp : s.pending0 with
      | none =>
        supp_cases hy [hp]
        exact ⟨Nat.zero_le _, hs⟩
      | some m =>
        supp_cases hy [hp] with ⟨c, hc, rfl⟩
        have hcl := hct e.secParam s.key hs.key m (hs.pending0 m hp) c hc
        exact ⟨(Nat.succ_le_succ hcl).trans (by enc_len [inner]), hs.key, fun _ h => nomatch h⟩
    | deliverRecv _ =>
      supp_cases hy
      exact ⟨Nat.zero_le _, hs.key, hs.pending0⟩
    | getKey =>
      supp_cases hy
      refine ⟨?_, hs⟩
      split_ifs
      · have hkl : s.key.length ≤ ck * (e.secParam + 1) ^ dk := by
          simpa only [encUnary_apply, List.length_replicate, encBits_apply] using
            hck e.secParam s.key hs.key
        exact (Nat.succ_le_succ hkl).trans (by enc_len [inner])
      · exact Nat.zero_le _

/-- Because `protocolCap_aeProtocol` holds unconditionally, real-side `Computational.ExecCap` for
`aeProtocol E` is equivalent to `Computational.AdversaryCap` alone (#10521). -/
theorem execCap_aeProtocol_iff {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R) :
    Computational.ExecCap aePartyPort aeNetPort control (aeProtocol E) A C Z ↔
      Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z :=
  ⟨And.left, fun h => ⟨h, protocolCap_aeProtocol E A C Z⟩⟩

/-- Real-side `Computational.ExecCap` for `aeProtocol E` from a strict-PPT adversary `A` and a
uniform polynomial-time computable unary bound on `Z`'s total per-run `WordInterface.requestCost`
(#10521). Requires no `AdversaryRequestCostBounded`, `SteadyAdversaryAdmissible`, `Z.IsPPT`, or
`SymmetricCipher.RealIdealAE`. -/
theorem execCap_aeProtocol_of_cost {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    {A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R}
    (hA : A.IsPPT aeRealNetPort control)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec aePartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap aePartyPort aeNetPort control (aeProtocol E) A C Z :=
  (execCap_aeProtocol_iff E control A C Z).mpr
    ((hA.liftAdversary (party := aePartyPort)).replyCapOn_of_cost C Z hCost)

/-- Because `protocolCap_faeFixedLen` holds unconditionally, ideal-side `Computational.ExecCap` for
`faeFixedLen.toProtocol` is equivalent to `Computational.AdversaryCap` alone (#10521). -/
theorem execCap_faeFixedLen_iff {Q R : Type} (control : WordPort Q R)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R) :
    Computational.ExecCap aePartyPort aeBackPort control faeFixedLen.toProtocol S C Z ↔
      Computational.AdversaryCap aePartyPort aeIdealNetPort control S C Z :=
  ⟨And.left, fun h => ⟨h, protocolCap_faeFixedLen S C Z⟩⟩

/-- Ideal-side `Computational.ExecCap` for `faeFixedLen.toProtocol` paired with the canonical
simulator `aeSim E`, holding unconditionally for every `SymmetricCipher` `E`, static corruption set
`C : Finset (Fin 2)`, and environment `Z` (#10521). -/
theorem execCap_faeFixedLen_aeSim (E : SymmetricCipher) (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)) :
    Computational.ExecCap aePartyPort aeBackPort aeRealNetPort
      faeFixedLen.toProtocol (aeSim E) C Z :=
  (execCap_faeFixedLen_iff aeRealNetPort (aeSim E) C Z).mpr
    (Computational.ReplyCap.of_global Z C
      ((aeSim_isReplyBounded E).liftRight (iL := WordInterface.net aePartyPort)))

/-- Ideal-side `Computational.ExecCap` for `faeFixedLen.toProtocol` paired with
`compSim (aeSim E) A`, carried from `Computational.AdversaryCap` on `A` via
`Computational.adversaryCap_compSim` and `aeSim_isReplyBounded` (#10521). Requires no `A.IsPPT`,
`Z.IsPPT`, `SteadyAdversaryAdmissible`, `AdversaryRequestCostBounded`, or
`SymmetricCipher.RealIdealAE`. -/
theorem execCap_faeFixedLen_compSim_aeSim {Q R : Type} (E : SymmetricCipher)
    (control : WordPort Q R)
    {A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R}
    {C : Finset (Fin 2)} {Z : Environment 2 AEInput AEOutput Q R}
    (hcapA : Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z) :
    Computational.ExecCap aePartyPort aeBackPort control
      faeFixedLen.toProtocol (compSim (aeSim E) A) C Z :=
  (execCap_faeFixedLen_iff control (compSim (aeSim E) A) C Z).mpr
    (Computational.adversaryCap_compSim (aeSim_isReplyBounded E) hcapA)

/-! ### `Profile.execCut`-hardened emulation and `BoundedEmulation` -/

/-- `Computational.Profile.execCut`-hardened designated simulator witness lifting
`witness_aeProtocol` (#10521) in this library's two-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model (not [Canetti2020] ITM UC): for every strict-PPT
adversary `A`, `aeProtocol E` emulates `faeFixedLen.toProtocol` via `compSim (aeSim E) A` from
`aeExecCutSource control` into `aeExecCutTarget control` whenever `E.RealIdealAE`. -/
theorem witness_aeProtocol_execCut {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (hAE : E.RealIdealAE)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : (aeExecCutSource control).Eligible control A) :
    Computational.Witness aePartyPort control (aeExecCutSource control) (aeExecCutTarget control)
      (aeProtocol E) faeFixedLen.toProtocol A (compSim (aeSim E) A) :=
  (witness_aeProtocol E control hAE A ⟨hA.1, trivial⟩).mono id
    (fun _ _ hZ => ⟨hZ.1, fun _ => hZ.2.2⟩)
    (fun _ _ hZ _ => ⟨hZ.1, execCap_faeFixedLen_compSim_aeSim E control hZ.2.2⟩)

/-- `Computational.Profile.execCut`-hardened dummy-adversary witness pairing `dummyAdversary`
directly with `aeSim E` (#10521), in this library's two-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model (not [Canetti2020] ITM UC). Every strict-PPT
environment is admitted via `aeExecCutSource_tests_dummy`. -/
theorem witness_aeProtocol_execCut_dummy (E : SymmetricCipher) (hAE : E.RealIdealAE) :
    Computational.Witness aePartyPort aeRealNetPort
      (aeExecCutSource aeRealNetPort) (aeExecCutTarget aeRealNetPort)
      (aeProtocol E) faeFixedLen.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
      (aeSim E) where
  eligible := ⟨aeSim_isPPT E, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_faeFixedLen_aeSim E C Z⟩
  close C Z hZ :=
    ((witness_aeProtocol_execCut E aeRealNetPort hAE _
      aeExecCutSource_eligible_dummy).close C Z hZ).trans
      (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])

/-- `Computational.Profile.execCut`-hardened computational UC emulation lifting
`emulatesOn_aeProtocol` (#10521) in this library's two-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model (not [Canetti2020] ITM UC): any
`SymmetricCipher.RealIdealAE`-secure cipher ([KatzLindell2020], §5.2.1, Definition 5.4) yields
`Computational.EmulatesOn` from `aeExecCutSource control` into `aeExecCutTarget control`. -/
theorem emulatesOn_aeProtocol_execCut {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (hAE : E.RealIdealAE) :
    Computational.EmulatesOn aePartyPort control
      (aeExecCutSource control) (aeExecCutTarget control)
      (aeProtocol E) faeFixedLen.toProtocol :=
  fun A hA => ⟨compSim (aeSim E) A, witness_aeProtocol_execCut E control hAE A hA⟩

/-- Full execution-bounded computational UC emulation (`Computational.BoundedEmulation`) for
`aeProtocol E` realizing `faeFixedLen.toProtocol` between matched `Computational.Profile.execCut`
profiles (#10521), in this library's two-party, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model (not [Canetti2020] ITM UC). Requires only
`SymmetricCipher.RealIdealAE` (no extra output-length bound on `E` and no
`SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded` on adversaries). -/
theorem boundedEmulation_aeProtocol {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (hAE : E.RealIdealAE) :
    Computational.BoundedEmulation aePartyPort control aeNetPort aeBackPort
      (aeProtocol E) faeFixedLen.toProtocol where
  routing := WordPort.computable_partyIndex aeInputPort
  real := aeProtocol_isPPT E
  ideal := faeFixedLen_isPPT.toProtocol
  emulates A hA :=
    ⟨compSim (aeSim E) A,
      (witness_aeProtocol_execCut E control hAE A ⟨hA.1, trivial⟩).mono id
        (fun _ _ hZ => ⟨hZ.1, trivial, hZ.2.1⟩) (fun _ _ _ hT => hT)⟩

/-- `Computational.Profile.execCut`-hardened end-to-end PRF instantiation lifting
`emulatesOn_prfEncryptThenMAC` (#10521): for any `PseudorandomFunction family`
([BonehShoup2023], Attack Game 4.2, Definition 4.2, and Theorem 9.2),
`aeProtocol (prfEncryptThenMAC ...)` emulates `faeFixedLen.toProtocol` from
`aeExecCutSource control` into `aeExecCutTarget control` in this library's word-port UC model. -/
theorem emulatesOn_prfEncryptThenMAC_execCut {Q R : Type}
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (control : WordPort Q R) :
    Computational.EmulatesOn aePartyPort control
      (aeExecCutSource control) (aeExecCutTarget control)
      (aeProtocol (prfEncryptThenMAC family hprf.polyTime hprf.length_eq))
      faeFixedLen.toProtocol :=
  emulatesOn_aeProtocol_execCut _ control hprf.authenticatedEncryption_prfEncryptThenMAC.realIdealAE

/-- Full `Computational.BoundedEmulation` for the PRF-based Encrypt-then-MAC instantiation
`aeProtocol (prfEncryptThenMAC ...)` realizing `faeFixedLen.toProtocol` between matched
`Computational.Profile.execCut` profiles (#10521), in this library's word-port UC model (not
[Canetti2020] ITM UC). -/
theorem boundedEmulation_prfEncryptThenMAC {Q R : Type}
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (control : WordPort Q R) :
    Computational.BoundedEmulation aePartyPort control aeNetPort aeBackPort
      (aeProtocol (prfEncryptThenMAC family hprf.polyTime hprf.length_eq))
      faeFixedLen.toProtocol :=
  boundedEmulation_aeProtocol _ control hprf.authenticatedEncryption_prfEncryptThenMAC.realIdealAE

/-! ### Uniform closed strict-PPT execution output laws -/

/-- For every strict-PPT adversary `A` and every `aeExecCutSource`-admitted test `(C, Z)`, the
output law (`ProbComp.eval`) of the untruncated ideal execution of `faeFixedLen.toProtocol` with
`compSim (aeSim E) A` is realized by one uniform closed strict-PPT machine in `(1^κ, z)` (#10521;
no `SymmetricCipher.RealIdealAE`, `SteadyAdversaryAdmissible`, or `AdversaryRequestCostBounded`
required; not [Canetti2020] ITM UC). Proved via `exec_compSim`,
`Environment.IsPPT.absorbAdversary_of_reachable`, and `isPPT_exec_of_reachable`. -/
theorem isPPT_ideal_exec_aeProtocol_execCut {Q R : Type} (E : SymmetricCipher)
    (control : WordPort Q R)
    {A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R}
    (hA : A.IsPPT aeRealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 AEInput AEOutput Q R}
    (hZ : (aeExecCutSource control).Tests aePartyPort control A C Z) :
    IsPPT encBool (fun κ z => exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ z) := by
  have hAZ := hZ.1.absorbAdversary_of_reachable hA C hZ.2.2
  have hcapI := execCap_faeFixedLen_aeSim E C (absorbAdversary C A Z)
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex aeInputPort)
    faeFixedLen_isPPT.toProtocol (aeSim_isPPT E) hAZ C hcapI.1 hcapI.2).congr
    fun κ z => by rw [exec_compSim]

/-- For every strict-PPT adversary `A` and every `aeExecCutSource`-admitted test `(C, Z)`, the
output law (`ProbComp.eval`) of the untruncated real execution of `aeProtocol E` with `A` is
realized by one uniform closed strict-PPT machine in `(1^κ, z)` (#10521; no
`SymmetricCipher.RealIdealAE`, `SteadyAdversaryAdmissible`, or `AdversaryRequestCostBounded`
required; not [Canetti2020] ITM UC). -/
theorem isPPT_real_exec_aeProtocol_execCut {Q R : Type} (E : SymmetricCipher)
    (control : WordPort Q R)
    {A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R}
    (hA : A.IsPPT aeRealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 AEInput AEOutput Q R}
    (hZ : (aeExecCutSource control).Tests aePartyPort control A C Z) :
    IsPPT encBool (fun κ z => exec (aeProtocol E) A C Z κ z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex aeInputPort)
    (aeProtocol_isPPT E) hA hZ.1 C hZ.2.2 (protocolCap_aeProtocol E A C Z)

end Cslib.Crypto.Protocols.UC
