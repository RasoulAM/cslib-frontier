/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionRealize
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordState
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Truncate
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Word-State Dynamic Multi-Session String OT over `fot Bool`

Intermediate `#1212` step module (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization: `stringOTHybrid` models sender `0`'s authenticated `0 → 1` ciphertext
channel inline on `StringOTNetQ`, `dynStringOTSource` restricts adversaries and testers via
`dynComposeSource`, and `dynStringOTForward` exposes a `Unit` outer network port; unresolved scope
is tracked under `#1212`, `#5293`, `#10521`, and `#11047`).

Combines the single-session word-state bit-OT-to-string-OT certificates and statistical simulation
bounds (`Constructions.StringOT.{WordState,SimWord.PPT,WordRealize}`) with the word-state lazy
session-table composition layer (`PPT.DynamicMultiSessionRealize`) over an arbitrary decidable
session-identifier type `SID` equipped with a total polynomial-time decoder `dSID : Decoder encSID`:

1. **Single-session word-state protocol (`stringOTWordProtocol`):** replaces the function-state
   `composeDyn` of `stringOTProtocol len` with `composeDynWord (stringOTHybrid len)
   (fot Bool).toProtocol`, proving uniform strict PPT (`stringOTWordProtocol_isPPT`), global reply
   boundedness (`stringOTWordProtocol_isReplyBounded`), and polynomial call budget
   (`stringOTWordProtocol_polyBounded`). Exact program-level execution equality with
   `stringOTProtocol len` holds directly via `exec_composeDynWord`.
2. **Dynamic multi-session router and word-state endpoints:** defines the stateless `1`-call
   pass-through `DynHybridProtocol` `dynStringOTForward SID` and
   `dynStringOTWordProtocol SID len := composeDynWord (dynStringOTForward SID)
   (stringOTWordProtocol len)`, certifying uniform strict PPT for both `dynStringOTWordProtocol`
   (via `composeDynWord_isPPT_of_replyBounded`) and the word-state ideal endpoint
   `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` (via
   `composeDynWord_isPPT_of_stepPolyBounded` and `fotFixedLen_exists_stepPolyBounded`).
3. **Concrete and asymptotic emulation of the word-state ideal endpoint:** instantiates
   `composeDyn_concreteWitness_runtime_of_uniform` (with explicit reply-cap floor
   `dynStringOTReplyCap len`) and `composeDynWord_emulatesOn_of_uniform` with the unconditional
   single-session bound `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`, and refines the target to
   `Computational.Profile.execCut` via `RepliesFitOn.of_inv`.
4. **Exact zero-error bridge to `(fotFixedLen len).multiSession SID`:** composes
   `dynHybridSimWord (stringOTSimWord len)` with a stateless `Unit`-state port-adapter simulator
   into the computable strict-PPT, globally reply-bounded, call-bounded simulator
   `dynStringOTWordSim SID len`, giving unconditional exact `0`-error simulation for
   `0 ∈ C ∨ 1 ∉ C`, pointwise call-bounded advantage bounds, `RuntimeBudget`-indexed
   `Computational.ConcreteWitness` / `Computational.ConcreteEmulates`, and asymptotic
   `Computational.EmulatesOn` into `Computational.Profile.execCut` on
   `(dynStringOTPartyPort dSID, dynStringOTBackPort dSID)`.

## Reachable-state reply bounds on `fotFixedLen`

`FixedLenOTState` stores `ot : OTState (List Bool)` without a type-level length invariant, so an
unreachable state may hold arbitrarily long `senderMsgs` and `(fotFixedLen len).toProtocol` is
neither globally `Machine.IsReplyBounded` nor globally `Machine.RepliesWithin` (witnessed by a
checked boundary example below). Every reachable state created by `fotFixedLen.init κ C` satisfies
`msgLen = len κ` and stores only `len κ`-bit sender messages (rejecting off-length `OTInput.send`
pairs as no-ops). Internally, the
`RuntimeBudget` theorems apply `composeDyn_concreteWitness_runtime_of_uniform` to a private
subtype-restricted copy of `(fotFixedLen len).toProtocol` with identical `exec` programs, and the
`Profile.execCut` theorems discharge `Computational.ProtocolCap` via `RepliesFitOn.of_inv`.

## Model boundary

* **UC model scope:** pull-based, fixed-two-party, depth-1 dynamic-SID (nested once over
  `stringOTWordProtocol`'s inner `ℕ`-indexed `fot Bool` sessions), static-corruption, uniform
  strict-PPT word-port UC model with separate call-budget (`PolyBounded` / `Machine.IsBounded`) and
  strict-PPT (`PPTCertificate`) premises, and zero computational hardness assumptions. No
  equivalence to Canetti's interactive Turing machine UC composition theorem ([Canetti2020],
  Theorem 22) is claimed (`#1212`, `#5293`, `#11047`).
* **Inline authenticated `0 → 1` channel:** inherited from `stringOTHybrid`, sender `0`'s wire
  ciphertext is modeled inline on `StringOTNetQ` (`readCipher` / `deliverCipher`) rather than
  factored over `fauth`.
* **Profile restrictions:** `dynStringOTSource` instantiates `dynComposeSource`, restricting
  strict-PPT adversaries to `AdversaryRequestCostBounded` (without requiring
  `SteadyAdversaryAdmissible.steady`) plus `PolyBounded`, and restricting testers to
  `Computational.AdversaryCap` plus `PolyBounded`. The asymptotic theorems conclude
  `Computational.EmulatesOn` (targeting `dynStringOTTarget` or `Computational.Profile.execCut`), not
  unrestricted `Computational.Realizes` over `Computational.Profile.all` (`#5293`, `#10521`).
* **Inhabited outer network port:** `WordPort.dynNet` requires a total `WordPort` on the outer
  network interface (hence inhabited `NetQ` and `NetR`), so `dynStringOTForward` uses `Unit` with
  `WordPort.ofDecoder Decoder.unit Decoder.unit` rather than `Empty`.
* **Runtime profile and uniform auxiliary input:** `dynStringOTRuntimeSource` instantiates
  `dynComposeRuntimeSource` with an explicit adversary call schedule `qA`, network-reply cap
  netCap, and reply-cap floor `minCap` (admitting adversaries whose `control` replies fit in
  `minCap κ` bits whenever network replies fit in netCap κ bits, and requiring both netCap and
  `minCap` to sit at or above `dynStringOTReplyCap len`). `Computational.Close` quantifies over
  uniform strict-PPT samplers (`IsPPTOn encUnary encBits`), not non-uniform advice sequences.
* **Ideal endpoint representations and `fMulOTWord`:** for infinite `SID`,
  `((fotFixedLen len).multiSession SID).toProtocol` stores a function `SID → Option FixedLenOTState`
  and carries no `WordCodec`; `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol`
  is the strict-PPT word-state ideal endpoint on `dynStringOTIdealNetPort dSID`. Specializing
  `SID` to `MulOTSID` and transferring across `fMulOTWord` in the AuthGMWFromHComAnd constructions
  is outside this module (keeping `StringOT` independent of them); unresolved scope is tracked
  under `#1212`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stringOTWordProtocol`: single-session word-state `fot Bool`-hybrid
  string-OT protocol `composeDynWord (stringOTHybrid len) (fot Bool).toProtocol`.
* `Cslib.Crypto.Protocols.UC.dynStringOTPartyPort`, `Cslib.Crypto.Protocols.UC.dynStringOTBackPort`,
  `Cslib.Crypto.Protocols.UC.dynStringOTMultiIdealNetPort`,
  `Cslib.Crypto.Protocols.UC.dynStringOTRealNetPort`,
  `Cslib.Crypto.Protocols.UC.dynStringOTIdealNetPort`,
  `Cslib.Crypto.Protocols.UC.dynStringOTRoutedNetPort`: `SID`-polymorphic binary word ports.
* `Cslib.Crypto.Protocols.UC.DynStringOTCompNetQ`, `Cslib.Crypto.Protocols.UC.DynStringOTCompNetR`:
  composed network query and reply types.
* `Cslib.Crypto.Protocols.UC.dynStringOTForward`: stateless `Unit`-outer-network pass-through
  `DynHybridProtocol` routing `(i, ⟨sid, x⟩)` to session `sid`.
* `Cslib.Crypto.Protocols.UC.dynStringOTWordProtocol`: dynamic multi-session word-state string-OT
  protocol over `fot Bool`.
* `Cslib.Crypto.Protocols.UC.dynStringOTSource`, `Cslib.Crypto.Protocols.UC.dynStringOTTarget`,
  `Cslib.Crypto.Protocols.UC.dynStringOTRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.dynStringOTRuntimeTarget`,
  `Cslib.Crypto.Protocols.UC.dynStringOTMultiRuntimeTarget`: asymptotic and runtime UC profiles.
* `Cslib.Crypto.Protocols.UC.dynStringOTReplyCap`: explicit polynomial reply-cap floor.
* `Cslib.Crypto.Protocols.UC.dynStringOTWordSim`: computable word-state straight-line dummy
  simulator targeting `((fotFixedLen len).multiSession SID).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.stringOTWordProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.stringOTWordProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.stringOTWordProtocol_polyBounded`: strict-PPT, global reply-bound, and
  call-budget certificates for `stringOTWordProtocol len`.
* `Cslib.Crypto.Protocols.UC.dynStringOTForward_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dynStringOTForward_isPPT`,
  `Cslib.Crypto.Protocols.UC.dynStringOTForward_isReplyBounded`: call-budget, strict-PPT, and global
  reply-bound certificates for `dynStringOTForward SID`.
* `Cslib.Crypto.Protocols.UC.dynStringOTWordProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWordProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWordProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_fotFixedLen_isPPT`: strict-PPT, reply-bound, and
  call-budget certificates for the dynamic multi-session real and word-state ideal endpoints.
* `Cslib.Crypto.Protocols.UC.dynStringOTReplyCap_polynomiallyBounded`: polynomial growth of
  `dynStringOTReplyCap len`.
* `Cslib.Crypto.Protocols.UC.forwardWrap_comp_inl`,
  `Cslib.Crypto.Protocols.UC.forwardWrap_comp_sub`: reduction lemmas for `dynHybridWrap
  (dynStringOTForward SID)` composed with a dynamic-session router.
* `Cslib.Crypto.Protocols.UC.protocolCap_fotFixedLen`,
  `Cslib.Crypto.Protocols.UC.protocolCap_composeDynWord_fotFixedLen`,
  `Cslib.Crypto.Protocols.UC.protocolCap_multiSession_fotFixedLen`: single-session,
  dynamic-session, and multi-session ideal `Computational.ProtocolCap` under
  `Cslib.PolynomiallyBounded len` alone.
* `Cslib.Crypto.Protocols.UC.dynStringOTWord_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_concreteEmulates_runtime`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_emulatesOn_admissible`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_emulatesOn_execCut`: concrete `RuntimeBudget` and
  asymptotic `EmulatesOn` (including `Profile.execCut`) emulation of
  `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol`.
* `Cslib.Crypto.Protocols.UC.eval_exec_dynStringOTWordSim_eq`: exact `0`-error execution equality
  between `((fotFixedLen len).multiSession SID).toProtocol` with `dynStringOTWordSim SID len`
  and `composeDyn (dynStringOTForward SID) (fotFixedLen len).toProtocol` with
  `dynHybridSimWord (stringOTSimWord len)` across all `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.dynStringOTWordSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWordSim_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWordSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_dynStringOTWordSim`: strict-PPT, global reply-bound,
  call-budget, and `compSim`-closure certificates for `dynStringOTWordSim SID len`.
* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_dynStringOTWordSim`: `dynStringOTWordSim` is
  itself `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.advantage_dynStringOTWord_multiSession_dummy_le`,
  `Cslib.Crypto.Protocols.UC.eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver`
  — pointwise call-bounded statistical bound and unconditional exact `0`-error simulation when
  `0 ∈ C ∨ 1 ∉ C`.
* `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_concreteEmulates_runtime`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_emulatesOn_execCut`: concrete
  `RuntimeBudget` and asymptotic `Profile.execCut` emulation of
  `((fotFixedLen len).multiSession SID).toProtocol`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987] and
  [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 6.1 (Theorem 22): context
  for dynamic multi-session UC composition; adapted here to this library's pull-based strict-PPT
  word-port framework.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], Section 3:
  multi-session extension `IdealFunctionality.multiSession`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc mem_upsertAssoc_cases)
open scoped NNReal

/-! ### 1. Single-session word-state protocol `stringOTWordProtocol` -/

section SingleSessionWord

/-- Single-session word-state counterpart of `stringOTProtocol len`, storing lazily initialized
`ℕ`-indexed `fot Bool` sessions in a finite association list via `composeDynWord`. Agrees
program-level with `stringOTProtocol len` in every UC execution by `exec_composeDynWord`. -/
abbrev stringOTWordProtocol (len : ℕ → ℕ) :=
  composeDynWord (stringOTHybrid len) (fot Bool).toProtocol

private noncomputable abbrev bitOTReqCost : ℕ ⊕ DynSessionCall ℕ 2 (OTInput Bool) → ℕ :=
  (WordInterface.net (WordPort.dynParty Decoder.nat fotBoolPartyPort)).requestCost

private theorem length_fotBoolPartyPort_query_le (q : Fin 2 × OTInput Bool) :
    (fotBoolPartyPort.query q).length ≤ 8 := by
  rcases q with ⟨i, ⟨_ | _, _ | _⟩ | (_ | _) | _⟩ <;> fin_cases i <;> decide

private theorem bitOTReqCost_step {α β : Type} {N k : ℕ} (hk : k < N)
    {prev : ProbOracleComp BitOTDynSpec α}
    (hprev : OracleComp.IsCostBounded bitOTReqCost prev (k * (2 * N + 10)))
    (i : Fin 2) (x : OTInput Bool) (f : α → Option (OTOutput Bool) → β) :
    OracleComp.IsCostBounded bitOTReqCost (prev >>= fun a =>
        ProbOracleComp.query (spec := BitOTDynSpec) ⟨k, i, x⟩ >>= fun r => pure (f a r))
      ((k + 1) * (2 * N + 10)) := by
  have hnat : (encNat k).length ≤ N :=
    (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans hk.le
  have hq := length_fotBoolPartyPort_query_le (i, x)
  have hcall : bitOTReqCost (.inr ⟨k, i, x⟩) ≤ 2 * N + 10 := by
    change (encProd encNat fotBoolPartyPort.query (k, (i, x))).length + 1 ≤ 2 * N + 10
    enc_len
  exact (hprev.bind fun a => ((OracleComp.IsCostBounded.query (cost := bitOTReqCost)
    (.inr ⟨k, i, x⟩)).bind_pure (f := f a)).mono hcall).mono (Nat.succ_mul k _).ge

private theorem isCostBounded_sendBitOTLoop (r₀ r₁ : List Bool) (N : ℕ) :
    ∀ k, k ≤ N → OracleComp.IsCostBounded bitOTReqCost (sendBitOTLoop r₀ r₁ k) (k * (2 * N + 10))
  | 0, _ => .pure _ _
  | k + 1, hk => bitOTReqCost_step (Nat.lt_of_succ_le hk)
      (isCostBounded_sendBitOTLoop r₀ r₁ N k (Nat.le_of_succ_le hk))
      0 (.send ⟨r₀.getD k false, r₁.getD k false⟩) (fun _ _ => ())

private theorem isCostBounded_chooseBitOTLoop (b : Bool) (N : ℕ) :
    ∀ k, k ≤ N → OracleComp.IsCostBounded bitOTReqCost (chooseBitOTLoop b k) (k * (2 * N + 10))
  | 0, _ => .pure _ _
  | k + 1, hk => bitOTReqCost_step (Nat.lt_of_succ_le hk)
      (isCostBounded_chooseBitOTLoop b N k (Nat.le_of_succ_le hk)) 1 (.choose b) (fun _ _ => ())

private theorem isCostBounded_pollBitOTLoop (N : ℕ) :
    ∀ k, k ≤ N → OracleComp.IsCostBounded bitOTReqCost (pollBitOTLoop k) (k * (2 * N + 10))
  | 0, _ => .pure _ _
  | k + 1, hk => by
    let stepFn (acc : OTPollResult) (o : Option (OTOutput Bool)) : OTPollResult :=
      match acc, o with
      | .aborted, _ | _, some .aborted => .aborted
      | .ready bits, some (.delivered bit) => .ready (bits ++ [bit])
      | _, _ => .pending
    have heq : pollBitOTLoop (k + 1) = pollBitOTLoop k >>= fun acc =>
        ProbOracleComp.query (spec := BitOTDynSpec) ⟨k, 1, .query⟩ >>= fun o =>
          pure (stepFn acc o) := by
      dsimp only [pollBitOTLoop]
      exact bind_congr fun acc => bind_congr fun o => by
        cases acc <;> rcases o with _ | (_ | _) <;> rfl
    rw [heq]
    exact bitOTReqCost_step (Nat.lt_of_succ_le hk)
      (isCostBounded_pollBitOTLoop N k (Nat.le_of_succ_le hk)) 1 .query stepFn

private theorem isCostBounded_stringOTHybrid (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput (List Bool)) ⊕ StringOTNetQ) (s : StringOTState) :
    let N := stringOTCount len κ
    OracleComp.IsCostBounded bitOTReqCost (((stringOTHybrid len κ C).handle q).run s)
      (N * (2 * N + 10)) := by
  intro N
  have hpoll := isCostBounded_pollBitOTLoop N N le_rfl
  rcases q with ⟨_, _ | b | _⟩ | (_ | _ | _ | _) <;>
    dsimp only [stringOTHybrid, StateT.run] <;> split_ifs
  all_goals first
    | exact .pure _ _
    | exact (isCostBounded_chooseBitOTLoop b N N le_rfl).bind_pure
    | exact hpoll.bind_zero_right fun r => by
        cases r <;> cases s.receiver.choice <;> cases s.receiver.recvCipher <;> exact .pure _ 0
    | (cases s.sender.msgs
       · dsimp only
         split_ifs
         · exact ProbOracleComp.isCostBounded_sample_bind fun r0 =>
             ProbOracleComp.isCostBounded_sample_bind fun r1 =>
               (isCostBounded_sendBitOTLoop r0 r1 N N le_rfl).bind_pure
         · exact .pure _ _
       · exact .pure _ _)
    | (rcases s.sender.msgs with _ | _ <;> rcases s.sender.masks with _ | ⟨_, _⟩ <;>
        first
        | exact .pure _ _
        | exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _)
    | (cases s.sender.sentCipher <;> exact .pure _ _)

/-- `stringOTWordProtocol len` is uniform strict PPT over
`(fotFixedLenPartyPort, stringOTRealNetPort)` whenever `len` is computable in polynomial time from
unary `κ` to unary `len κ`. -/
theorem stringOTWordProtocol_isPPT {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (stringOTWordProtocol len).IsPPT fotFixedLenPartyPort stringOTRealNetPort := by
  let budget (p : PPTParam 2) (_ : List Bool) : ℕ :=
    stringOTCount len p.secParam * (2 * stringOTCount len p.secParam + 10)
  have hB : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt [budget, stringOTCount, stringOTHashInput]
  exact composeDynWord_isPPT_of_replyBounded Decoder.nat
    (WordPort.computable_partyIndex _)
    (stringOTHybrid_isPPT hlen) fotBool_isPPT.toProtocol fotBool_isReplyBounded
    budget hB.polyBounded (fun p req s => isCostBounded_stringOTHybrid len p.secParam p.corrupted
      ((WordInterface.protocol fotFixedLenPartyPort stringOTNetPort).decodeQuery req.1 req.2) s)

/-- `stringOTWordProtocol len` is globally reply-bounded over
`(fotFixedLenPartyPort, stringOTRealNetPort)` whenever `len` is polynomially bounded. -/
theorem stringOTWordProtocol_isReplyBounded {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len) :
    Machine.IsReplyBounded (stringOTWordProtocol len) WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort stringOTRealNetPort) :=
  (stringOTHybrid_isReplyBounded hlen).composeDynWord Decoder.nat fotBool_isReplyBounded

/-- Polynomial call-budget bound for `stringOTWordProtocol len` when `len κ ≤ pLen.eval κ`. -/
theorem stringOTWordProtocol_polyBounded {len : ℕ → ℕ} {pLen : Polynomial ℕ}
    (hlen : ∀ κ, len κ ≤ pLen.eval κ) :
    (stringOTWordProtocol len).PolyBounded (8 * pLen + 3 * Polynomial.X + 6) :=
  (composeDynWord_polyBounded (stringOTHybrid_polyBounded hlen)
    (fot_polyBounded Bool)).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_zero, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega

end SingleSessionWord

/-! ### 2. `SID`-polymorphic ports, pass-through router, and profiles -/

section PortsAndDefs

variable {SID : Type} {encSID : SID ↪ List Bool}

/-- Two-party word port for `SID`-indexed dynamic multi-session fixed-length string OT, wrapping
`fotBitsIn` via `subSessionInputPort` and `WordPort.party`. -/
abbrev dynStringOTPartyPort (dSID : Decoder encSID) :
    WordPort (Fin 2 × SubSessionInput SID (OTInput (List Bool))) (Option (OTOutput (List Bool))) :=
  WordPort.party (subSessionInputPort dSID fotBitsIn)

/-- Backdoor word port for `(fotFixedLen len).multiSession SID`, wrapping `fotBoolBackPort` via
`subSessionBackdoorPort`. -/
abbrev dynStringOTBackPort (dSID : Decoder encSID) :
    WordPort (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply :=
  subSessionBackdoorPort dSID fotBoolBackPort

/-- Statically routed ideal network word port for `(fotFixedLen len).multiSession SID`. -/
abbrev dynStringOTMultiIdealNetPort (dSID : Decoder encSID) :
    WordPort (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool)))
        (SubSessionBackdoor SID OTBackdoor)) (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  WordPort.sum (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID)

/-- Unrouted composed network query type of `dynStringOTWordProtocol SID len`. -/
abbrev DynStringOTCompNetQ (SID : Type) : Type :=
  DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)

/-- Unrouted composed network reply type of `dynStringOTWordProtocol SID len`. -/
abbrev DynStringOTCompNetR : Type := Unit ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR

/-- Unrouted network word port of `dynStringOTWordProtocol SID len`, pairing the `Unit` outer
network port with dynamically indexed `stringOTRoutedNetPort` sessions. -/
noncomputable abbrev dynStringOTRealNetPort (dSID : Decoder encSID) :
    WordPort (DynStringOTCompNetQ SID) DynStringOTCompNetR :=
  WordPort.dynNet dSID (WordPort.ofDecoder Decoder.unit Decoder.unit) stringOTRoutedNetPort

/-- Unrouted network word port of the word-state ideal endpoint
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol`. -/
noncomputable abbrev dynStringOTIdealNetPort (dSID : Decoder encSID) :
    WordPort (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  WordPort.dynNet dSID (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenIdealNetPort

/-- Statically routed real-world network word port of `dynStringOTWordProtocol SID len`. -/
noncomputable abbrev dynStringOTRoutedNetPort (dSID : Decoder encSID) :
    WordPort (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR) :=
  dynOuterNetPort dSID (dynStringOTPartyPort dSID) (WordPort.ofDecoder Decoder.unit Decoder.unit)
    fotFixedLenPartyPort stringOTRealNetPort

/-- Stateless `1`-call pass-through `DynHybridProtocol` forwarding each party request
`(i, ⟨sid, x⟩)` to dynamic string-OT session `sid` at party port `i`, with a trivial `Unit` outer
network port (required because `WordPort.dynNet` expects a total, hence inhabited, `WordPort`). -/
@[expose] def dynStringOTForward (SID : Type) :
    DynHybridProtocol SID 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      Unit Unit (OTInput (List Bool)) (OTOutput (List Bool)) := fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, req) => StateT.lift <|
            ProbOracleComp.query
              (spec := dynPartySpec SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
              ⟨req.ssid, i, req.input⟩
        | .inr () => pure () }

/-- Dynamic multi-session word-state fixed-length string-OT protocol over `fot Bool`, storing both
the outer `SID`-indexed string-OT table and each inner `ℕ`-indexed `fot Bool` table as finite
association lists via `composeDynWord`. -/
abbrev dynStringOTWordProtocol (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :=
  composeDynWord (dynStringOTForward SID) (stringOTWordProtocol len)

/-- Asymptotic source `Computational.Profile` for `dynStringOTWordProtocol SID len`, instantiating
`dynComposeSource` on `dynStringOTRoutedNetPort dSID`. -/
noncomputable abbrev dynStringOTSource {AdvQ AdvR : Type} (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR) :=
  dynComposeSource dSID (dynStringOTPartyPort dSID) (WordPort.ofDecoder Decoder.unit Decoder.unit)
    fotFixedLenPartyPort stringOTRealNetPort control

/-- Asymptotic target `Computational.Profile` for
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol`, instantiating
`dynComposeTarget`. -/
noncomputable abbrev dynStringOTTarget {AdvQ AdvR : Type} (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR) :=
  dynComposeTarget dSID (dynStringOTPartyPort dSID) (WordPort.ofDecoder Decoder.unit Decoder.unit)
    fotFixedLenPartyPort fotBoolBackPort control

/-- `RuntimeBudget`-indexed concrete source profile for `dynStringOTWordProtocol SID len` at
adversary call schedule `qA`, network-reply cap `netCap`, and reply-cap floor `minCap`. -/
noncomputable abbrev dynStringOTRuntimeSource {AdvQ AdvR : Type} (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR) (qA netCap minCap : ℕ → ℕ) :=
  dynComposeRuntimeSource dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort stringOTRealNetPort
    control qA netCap minCap

/-- `RuntimeBudget`-indexed concrete target profile for
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` above reply-cap floor
`minCap`. -/
noncomputable abbrev dynStringOTRuntimeTarget {AdvQ AdvR : Type} (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ) :=
  dynComposeRuntimeTarget dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort fotBoolBackPort
    control minCap

/-- `RuntimeBudget`-indexed concrete target profile for `((fotFixedLen len).multiSession SID)` on
`dynStringOTMultiIdealNetPort dSID` above reply-cap floor `minCap`. -/
abbrev dynStringOTMultiRuntimeTarget {AdvQ AdvR : Type} (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ) :=
  Computational.ConcreteProfile.ofRuntime (dynStringOTPartyPort dSID) control
    (Computational.Profile.all (dynStringOTMultiIdealNetPort dSID)) minCap

/-- Explicit reply-cap floor (in bits) covering all composed real, reachable ideal, and simulated
network and party replies of `dynStringOTWordProtocol` at security parameter `κ`. -/
@[expose] def dynStringOTReplyCap (len : ℕ → ℕ) (κ : ℕ) : ℕ :=
  8 * (len κ * stringOTHashInput len κ) + 6 * len κ + 30

/-- `dynStringOTReplyCap len` is polynomially bounded whenever `len` is polynomially bounded. -/
theorem dynStringOTReplyCap_polynomiallyBounded {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) :
    Cslib.PolynomiallyBounded (dynStringOTReplyCap len) := by
  unfold dynStringOTReplyCap stringOTHashInput
  fun_prop

end PortsAndDefs

/-! ### 3. Router and dynamic multi-session endpoint certificates -/

section Certificates

variable {SID : Type} {encSID : SID ↪ List Bool}

private noncomputable def unitCodecCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    (step : ℕ → Finset (Fin 2) → (q : ιE) → StateT Unit (ProbOracleComp I) (E q))
    (hhandle : IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun (p, req, sw) => wordHandle (fun κ C => ⟨Unit, pure (), step κ C⟩) iI iE
        (fun _ _ => WordCodec.ofDecoder Decoder.unit) p req sw)) :
    PPTCertificate (fun κ C => ⟨Unit, pure (), step κ C⟩) iI iE where
  codec _ _ := WordCodec.ofDecoder Decoder.unit
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (encUnit ())).isPPTOn.congr fun _ => by simp only [map_pure]
  handle := hhandle
  normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve := fun _ _ ⟨⟩ _ hres =>
    (OracleComp.mem_supportWith_map_iff.mp hres).choose_spec.2 ▸ le_rfl

private theorem oppt_unitQuery {Q R Ch : Type} [Finite Ch] (port : WordPort Q R)
    (qf : WordCodec.Call 2 Ch → Q) (post : List Bool → List Bool)
    (hqf : ComputableInPolyTime (fun c => port.query (qf c)) (WordCodec.callEnc 2) encBits)
    (hpost : ComputableInPolyTime post encBits encBits) :
    IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc (ch := Ch) 2) (encProd encBits encBits)
      (fun c => (fun rw => (post rw, encUnit ())) <$>
        (port.reply <$> ProbOracleComp.lowerWith (WordInterface.net port) c.param.replyBound
          (ProbOracleComp.query (qf c)))) := by
  have hparam := WordCodec.call_param_pt (n := 2) (ch := Ch)
  exact ((WordInterface.net port).isOraclePPTOn_lowerWith_query
    (ComputableInPolyTime.const (encOut := encFinite Unit) ()) hqf (by realize_ppt)).map
    (by realize_ppt)

private theorem lowerWith_query_post {Q R R' : Type} (port : WordPort Q R) (lim : ℕ) (q : Q)
    (post : List Bool → List Bool) (encR' : R' → List Bool) (g : R → R' × Unit)
    (hg : ∀ r, (post (port.reply r), encUnit ()) = (encR' (g r).1, encUnit (g r).2)) :
    (fun rw => (post rw, encUnit ())) <$>
        (port.reply <$> ProbOracleComp.lowerWith (WordInterface.net port) lim
          (ProbOracleComp.query (spec := netSpec Q R) q)) =
      (fun x : R' × Unit => (encR' x.1, encUnit x.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net port) lim
          (ProbOracleComp.query (spec := netSpec Q R) q >>= fun r => pure (g r)) := by
  let m : FunctionOracleComp Unit R :=
    ProbOracleComp.lowerWith (WordInterface.net port) lim (ProbOracleComp.query q)
  rw [ProbOracleComp.lowerWith_bind, map_bind]
  change (fun rw => (post rw, encUnit ())) <$> ((port.reply : R → List Bool) <$> m) = m >>= _
  rw [Functor.map_map, map_eq_bind_pure_comp]
  exact bind_congr fun r => by
    rw [ProbOracleComp.lowerWith_pure, map_pure]
    exact congrArg pure (hg r)

private theorem dynStringOTForward_isBounded (SID : Type) (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTForward SID κ C).IsBounded 1 := ⟨.pure _ _, fun
  | .inl (_, _), _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  | .inr (), _ => .pure _ _⟩

/-- `dynStringOTForward SID` makes at most `1` subroutine call per activation. -/
theorem dynStringOTForward_polyBounded (SID : Type) : (dynStringOTForward SID).PolyBounded 1 :=
  fun κ C => (Polynomial.eval_one : (1 : Polynomial ℕ).eval κ = 1) ▸
    dynStringOTForward_isBounded SID κ C

private def forwardCall (dSID : Decoder encSID) (w : List Bool) :
    DynSessionCall SID 2 (OTInput (List Bool)) :=
  let q := (dynStringOTPartyPort dSID).queryDecoder.decode w
  ⟨q.2.ssid, q.1, q.2.input⟩

private theorem computable_forwardCall_req (dSID : Decoder encSID) : ComputableInPolyTime
    (fun w : List Bool => (WordPort.dynParty dSID fotFixedLenPartyPort).query (forwardCall dSID w))
    encBits encBits := by
  have hdec := (dynStringOTPartyPort dSID).queryDecoder.computableInPolyTime
  have hswap : ComputableInPolyTime
      (fun q : Fin 2 × SubSessionInput SID (OTInput (List Bool)) => (q.2.ssid, (q.1, q.2.input)))
      (dynStringOTPartyPort dSID).query (encProd encSID fotFixedLenPartyPort.query) := by
    dsimp only [dynStringOTPartyPort, fotFixedLenPartyPort, WordPort.party, subSessionInputPort]
    realize_ppt
  exact (hswap.comp hdec).encoding_comp.of_enc_eq fun _ => rfl

private theorem dynStringOTForward_handle_ppt (dSID : Decoder encSID) :
    let iIn := WordInterface.net (WordPort.dynParty dSID fotFixedLenPartyPort)
    let iOut := WordInterface.protocol (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits)
      (encProd encBits encBits)
      (fun (p, req, sw) => wordHandle (dynStringOTForward SID) iIn iOut
        (fun _ _ => WordCodec.ofDecoder Decoder.unit) p req sw) := by
  intro iIn iOut
  let eC := WordCodec.callEnc (ch := iOut.Channel) 2
  have hpay := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
  have hparty := oppt_unitQuery (Ch := iOut.Channel) (WordPort.dynParty dSID fotFixedLenPartyPort)
    (fun c => forwardCall dSID c.request.payload) id
    ((computable_forwardCall_req dSID).comp hpay) ComputableInPolyTime.id'
  have hnet := (ComputableInPolyTime.const (encIn := eC) (encOut := encProd encBits encBits)
    (encUnit (), encUnit ())).isOraclePPTOn (Operation := Unit)
  exact (IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
    (tagEncoding := encFinite iOut.Channel)
    (tag := fun c : WordCodec.Call 2 iOut.Channel => c.request.channel)
    (branch := fun ch c => wordHandle (dynStringOTForward SID) iIn iOut
      (fun _ _ => WordCodec.ofDecoder Decoder.unit) c.param (ch, c.request.payload) c.stateWord)
    (WordCodec.call_ch_pt (n := 2) (ch := iOut.Channel))
    (fun
      | .inl () => hparty.of_eq fun c =>
          lowerWith_query_post (WordPort.dynParty dSID fotFixedLenPartyPort) c.param.replyBound
            (forwardCall dSID c.request.payload) id (dynStringOTPartyPort dSID).reply
            (fun r => (r, ())) fun _ => rfl
      | .inr () => hnet.of_eq fun _ => rfl)).preprocess
      (WordCodec.callEnc_of_handler 2)

private noncomputable def dynStringOTForwardCert (dSID : Decoder encSID) :
    PPTCertificate (dynStringOTForward SID)
      (WordInterface.net (WordPort.dynParty dSID fotFixedLenPartyPort))
      (WordInterface.protocol (dynStringOTPartyPort dSID)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) :=
  unitCodecCert (fun κ C => (dynStringOTForward SID κ C).handle)
    (dynStringOTForward_handle_ppt dSID)

/-- `dynStringOTForward SID` is uniform strict PPT for every total polynomial-time session-ID
decoder `dSID : Decoder encSID`. -/
theorem dynStringOTForward_isPPT (dSID : Decoder encSID) :
    (dynStringOTForward SID).IsPPT dSID (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort :=
  ⟨dynStringOTForwardCert dSID⟩

/-- `dynStringOTForward SID` is globally reply-bounded: party replies forward a single truncated
subroutine reply and outer `Unit` network replies have constant length. -/
theorem dynStringOTForward_isReplyBounded (dSID : Decoder encSID) :
    Machine.IsReplyBounded (dynStringOTForward SID)
      (WordInterface.net (WordPort.dynParty dSID fotFixedLenPartyPort))
      (WordInterface.protocol (dynStringOTPartyPort dSID)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) := by
  let iIn := WordInterface.net (WordPort.dynParty dSID fotFixedLenPartyPort)
  obtain ⟨bound, hpoly, hle⟩ := iIn.exists_polyBounded_reply_take (n := 2)
  refine ⟨fun p => bound p + (encUnit ()).length, hpoly.add (.const _), fun p q s x hx => ?_⟩
  rcases q with ⟨i, req⟩ | ⟨⟩
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure
      iIn p.replyBound ⟨req.ssid, i, req.input⟩ s hx
    exact (show ((dynStringOTPartyPort dSID).reply x.1).length ≤ bound p from
      hw ▸ hle p ⟨req.ssid, i, req.input⟩ w).trans (Nat.le_add_right _ _)
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
    exact Nat.le_add_left _ _

private noncomputable def forwardBudget (dSID : Decoder encSID) (_ : PPTParam 2)
    (w : List Bool) : ℕ :=
  ((WordPort.dynParty dSID fotFixedLenPartyPort).query (forwardCall dSID w)).length + 1

private theorem forwardBudget_poly (dSID : Decoder encSID) :
    PolyBounded (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => forwardBudget dSID x.1 x.2) :=
  ((computable_forwardCall_req dSID).polyBounded_length.comp
    (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length).add
    (.const 1)

private theorem dynStringOTForward_sends (dSID : Decoder encSID) (p : PPTParam 2)
    (req : (WordInterface.protocol (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)).Channel × List Bool) (s : Unit) :
    OracleComp.IsCostBounded
      (WordInterface.net (WordPort.dynParty dSID fotFixedLenPartyPort)).requestCost
      (((dynStringOTForward SID p.secParam p.corrupted).handle
        ((WordInterface.protocol (dynStringOTPartyPort dSID)
          (WordPort.ofDecoder Decoder.unit Decoder.unit)).decodeQuery req.1 req.2)).run s)
      (forwardBudget dSID p req.2) :=
  match req with
  | ⟨.inl (), w⟩ => (OracleComp.IsCostBounded.query
      (cost := (WordInterface.net (WordPort.dynParty dSID fotFixedLenPartyPort)).requestCost)
      (.inr (forwardCall dSID w))).bind_pure (f := fun r => (r, s))
  | ⟨.inr (), _⟩ => .pure _ _

/-- `dynStringOTWordProtocol SID len` is uniform strict PPT over
`(dynStringOTPartyPort dSID, dynStringOTRealNetPort dSID)` for every `[DecidableEq SID]`, total
decoder `dSID : Decoder encSID`, and unary-to-unary polynomial-time length schedule `len`. -/
theorem dynStringOTWordProtocol_isPPT [DecidableEq SID] (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (dynStringOTWordProtocol SID len).IsPPT (dynStringOTPartyPort dSID)
      (dynStringOTRealNetPort dSID) :=
  composeDynWord_isPPT_of_replyBounded dSID (WordPort.computable_partyIndex fotBitsIn)
    (dynStringOTForward_isPPT dSID) (stringOTWordProtocol_isPPT hlen)
    (stringOTWordProtocol_isReplyBounded hlen.polynomiallyBounded)
    (forwardBudget dSID) (forwardBudget_poly dSID) (dynStringOTForward_sends dSID)

/-- `dynStringOTWordProtocol SID len` is globally reply-bounded over
`(dynStringOTPartyPort dSID, dynStringOTRealNetPort dSID)` whenever `len` is polynomially
bounded. -/
theorem dynStringOTWordProtocol_isReplyBounded [DecidableEq SID] (dSID : Decoder encSID)
    {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len) :
    Machine.IsReplyBounded (dynStringOTWordProtocol SID len) WordInterface.empty
      (WordInterface.protocol (dynStringOTPartyPort dSID) (dynStringOTRealNetPort dSID)) :=
  (dynStringOTForward_isReplyBounded dSID).composeDynWord dSID
    (stringOTWordProtocol_isReplyBounded hlen)

/-- Polynomial call-budget bound for `dynStringOTWordProtocol SID len` when
`len κ ≤ pLen.eval κ`. -/
theorem dynStringOTWordProtocol_polyBounded (SID : Type) [DecidableEq SID]
    {len : ℕ → ℕ} {pLen : Polynomial ℕ} (hlen : ∀ κ, len κ ≤ pLen.eval κ) :
    (dynStringOTWordProtocol SID len).PolyBounded (48 * pLen + 18 * Polynomial.X + 38) :=
  (composeDynWord_polyBounded (dynStringOTForward_polyBounded SID)
    (stringOTWordProtocol_polyBounded hlen)).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      omega

/-- The word-state dynamic multi-session ideal endpoint
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` is uniform strict PPT over
`(dynStringOTPartyPort dSID, dynStringOTIdealNetPort dSID)` whenever `len` is computable in
polynomial time from unary `κ` to unary `len κ`. -/
theorem composeDynWord_fotFixedLen_isPPT [DecidableEq SID] (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol).IsPPT
      (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID) := by
  obtain ⟨_, hstep⟩ := fotFixedLen_exists_stepPolyBounded hlen
  exact composeDynWord_isPPT_of_stepPolyBounded dSID (WordPort.computable_partyIndex fotBitsIn)
    (dynStringOTForwardCert dSID) (fun _ _ _ => le_rfl)
    (forwardBudget dSID) (forwardBudget_poly dSID) (dynStringOTForward_sends dSID) hstep

end Certificates

/-! ### 4. Reachable-state reply bounds and `composeDynWord` emulation -/

section WordIdealRealize

private def FixedLenOTWf (l : ℕ) (s : FixedLenOTState) : Prop :=
  s.msgLen = l ∧ ∀ msgs ∈ s.ot.senderMsgs, msgs.m₀.length = l ∧ msgs.m₁.length = l

private theorem fixedLenOTWf_init (l : ℕ) : FixedLenOTWf l { msgLen := l } := ⟨rfl, by simp⟩

private theorem fixedLenOTWf_input {l : ℕ} (i : Fin 2) (x : OTInput (List Bool))
    {s : FixedLenOTState} (hs : FixedLenOTWf l s) :
    FixedLenOTWf l (fotFixedLenInput i x s).2 ∧
      (fotFixedLenPartyPort.reply (fotFixedLenInput i x s).1).length ≤ l + 2 := by
  have hnone : (fotFixedLenPartyPort.reply none).length ≤ l + 2 := by
    rw [length_fotFixedLenPartyPort_reply]
    exact Nat.zero_le _
  dsimp only [fotFixedLenInput]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    cases x with
    | send msgs =>
      cases hm : s.ot.senderMsgs with
      | none =>
        by_cases hl : (msgs.m₀.length == s.msgLen && msgs.m₁.length == s.msgLen) = true
        · have hlen : msgs.m₀.length = l ∧ msgs.m₁.length = l := by
            simpa only [Bool.and_eq_true, beq_iff_eq, hs.1] using hl
          simp only [Option.isNone_none, Bool.true_and, hl, ↓reduceIte]
          refine ⟨⟨hs.1, fun m hmem => ?_⟩, hnone⟩
          simp only [Option.mem_def, Option.some.injEq] at hmem
          exact hmem ▸ hlen
        · simp only [Option.isNone_none, Bool.true_and, hl, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hs, hnone⟩
      | some _ => exact ⟨hs, hnone⟩
    | choose _ | query => exact ⟨hs, hnone⟩
  · rw [ite_eq_right hi]
    cases x with
    | send _ => exact ⟨hs, hnone⟩
    | choose b => split_ifs <;> exact ⟨hs, hnone⟩
    | query =>
      refine ⟨hs, ?_⟩
      dsimp only [OTState.receiverOutput]
      split_ifs
      · simp [length_fotFixedLenPartyPort_reply]
      · cases hm : s.ot.senderMsgs with
        | none => exact hnone
        | some msgs =>
          cases s.ot.receiverChoice with
          | none => exact hnone
          | some b =>
            obtain ⟨h0, h1⟩ := hs.2 msgs hm
            rw [length_fotFixedLenPartyPort_reply]
            cases b <;> simp [OTMessages.select, h0, h1]
      · exact hnone

private theorem fixedLenOTWf_backdoor {l : ℕ} (q : OTBackdoor)
    {s : FixedLenOTState} (hs : FixedLenOTWf l s) :
    FixedLenOTWf l (fotFixedLenBackdoor q s).2 ∧
      (fotBoolBackPort.reply (fotFixedLenBackdoor q s).1).length ≤ 11 := by
  refine ⟨?_, length_fotBoolBackPort_reply_le _⟩
  cases q <;> dsimp only [fotFixedLenBackdoor] <;> (try split_ifs) <;> exact hs

/-- Private subtype-restricted copy of `(fotFixedLen len).toProtocol` ruling out unreachable states
with un-normalized `senderMsgs`, used solely to discharge `DynComposeReplyCaps.ideal`. -/
private def fotFixedLenBounded (len : ℕ → ℕ) :
    Protocol 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTBackdoor OTBackdoorReply :=
  fun κ _ =>
    { State := { s : FixedLenOTState // FixedLenOTWf (len κ) s }
      init := pure ⟨{ msgLen := len κ }, fixedLenOTWf_init (len κ)⟩
      handle
        | .inl (i, x) => fun s =>
            pure ((fotFixedLenInput i x s.val).1,
              ⟨(fotFixedLenInput i x s.val).2, (fixedLenOTWf_input i x s.property).1⟩)
        | .inr bq => fun s =>
            pure ((fotFixedLenBackdoor bq s.val).1,
              ⟨(fotFixedLenBackdoor bq s.val).2, (fixedLenOTWf_backdoor bq s.property).1⟩) }

private theorem fotFixedLenBounded_handle_map (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput (List Bool)) ⊕ OTBackdoor)
    (s : { s : FixedLenOTState // FixedLenOTWf (len κ) s }) :
    (((fotFixedLen len).toProtocol κ C).handle q).run s.val =
      Prod.map _root_.id Subtype.val <$> ((fotFixedLenBounded len κ C).handle q).run s := by
  rcases q with ⟨i, x⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, fotFixedLen, fotFixedLenBounded, StateT.run,
      ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]

private theorem exec_fotFixedLenBounded (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fotFixedLenBounded len) A C Z κ z = exec (fotFixedLen len).toProtocol A C Z κ z :=
  exec_eq_of_protocol_map_state _ _ A C Z κ z Subtype.val
    (by simp [IdealFunctionality.toProtocol, fotFixedLen, fotFixedLenBounded])
    (fotFixedLenBounded_handle_map len κ C)

private theorem exec_composeDyn_fotFixedLenBounded {SID : Type} [DecidableEq SID]
    (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (composeDyn (dynStringOTForward SID) (fotFixedLenBounded len)) A C Z κ z =
      exec (composeDyn (dynStringOTForward SID) (fotFixedLen len).toProtocol) A C Z κ z := by
  let S := { s : FixedLenOTState // FixedLenOTWf (len κ) s }
  let lt (f : SID → Option S) (k : SID) : Option FixedLenOTState := (f k).map Subtype.val
  let P₁ := corruptRouter C ((fotFixedLen len).toProtocol κ C)
  let P₂ := corruptRouter C (fotFixedLenBounded len κ C)
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z (Prod.map _root_.id lt) rfl
    (Machine.comp_handle_map_state (dynHybridWrap (dynStringOTForward SID κ C))
      (dynSessionRouter C ((fotFixedLen len).toProtocol κ C))
      (dynSessionRouter C (fotFixedLenBounded len κ C)) lt fun ⟨sid, e⟩ (f : SID → Option S) => ?_)
  have hstep := handle_corruptRouter_map_state C ((fotFixedLen len).toProtocol κ C)
    (fotFixedLenBounded len κ C) Subtype.val (fotFixedLenBounded_handle_map len κ C) e
  have hu (t : S) : Function.update (lt f) sid (some t.val) = lt (Function.update f sid (some t)) :=
    funext fun k => by
      by_cases hk : k = sid <;> simp only [lt, Function.update_apply, hk, ↓reduceIte,
        Option.map_some]
  have hgo (st : S) : ((P₁.handle e).run st.val >>=
        fun x => pure (x.1, Function.update (lt f) sid (some x.2))) = Prod.map _root_.id lt <$>
        ((P₂.handle e).run st >>= fun x => pure (x.1, Function.update f sid (some x.2))) := by
    rw [show (P₁.handle e).run st.val = _ from hstep st]
    exact (bind_map_left (Prod.map _root_.id Subtype.val) _ _).trans <| (bind_congr fun ⟨r, t⟩ =>
      (congrArg (pure ∘ Prod.mk r) (hu t)).trans (map_pure _ _).symm).trans (map_bind _ _ _).symm
  dsimp only [dynSessionRouter, SSP.parFinLazy, StateT.run]
  rcases hf : f sid with _ | st
  · rw [show lt f sid = none by simp only [lt, hf, Option.map_none]]
    exact hgo ⟨{ msgLen := len κ }, fixedLenOTWf_init (len κ)⟩
  · rw [show lt f sid = some st.val by simp only [lt, hf, Option.map_some]]
    exact hgo st

private abbrev stringOTWordSubCap (len : ℕ → ℕ) (κ : ℕ) : ℕ :=
  4 * (len κ * stringOTHashInput len κ) + 3 * len κ + 13

private theorem repliesWithin_stringOTWordProtocol (len : ℕ → ℕ) :
    Machine.RepliesWithin (stringOTWordProtocol len) WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort stringOTRealNetPort) (fun _ => 0)
      (stringOTWordSubCap len) := by
  let iBit := WordInterface.net (WordPort.dynParty Decoder.nat fotBoolPartyPort)
  let sess := WordInterface.dynSession Decoder.nat (.protocol fotBoolPartyPort fotBoolIdealNetPort)
  have hhyb : Machine.RepliesWithin (stringOTHybrid len) iBit
      (.protocol fotFixedLenPartyPort stringOTNetPort) (fun _ => 12)
      (fun κ => 4 * (len κ * stringOTHashInput len κ) + 3 * len κ + 5) := fun κ C q s x hx => by
    refine length_stringOTHybrid_reply_le len ⟨κ, 3, C⟩ q s ?_
    let prog : ProbOracleComp (netSpec _ _) _ := ((stringOTHybrid len κ C).handle q).run s
    change x ∈ OracleComp.support (ProbOracleComp.lowerWith iBit 3 prog)
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.support,
      OracleComp.supportWith_substitute]
    exact OracleComp.supportWith_mono (fun
      | .inl _ => fun _ _ => by
          change _ ∈ OracleComp.support (ProbOracleComp.sample (ProbComp.unifFin _))
          simp [PMF.uniformOfFintype_apply]
      | .inr c => fun r _ => by
          simpa only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query] using
            iBit.mem_support_lowerWith_query c r 3 (length_fotBoolPartyPort_reply_le r)) prog hx
  refine Machine.RepliesWithin.comp (iJ := sess) (midCap := fun _ => 12)
    (fun κ C q s x hx => ?_) (fun _ _ ⟨_, e⟩ _ x _ => ?_)
  · have hlift {α} {p : ProbOracleComp BitOTDynSpec α} {y}
        (h : y ∈ OracleComp.supportWith (sess.fittingReplies 12) (liftDynParty p)) :=
      mem_supportWith_fittingReplies_of_interpret (iI := iBit)
        (fun _ _ hr => by rwa [ProbOracleComp.supportWith_query] at hr) h
    rcases q with qp | nq | ⟨_, _⟩
    · exact (hhyb κ C (.inl qp) s x (hlift hx)).trans (Nat.add_le_add_left (by omega) _)
    · have hrun := StateT.run_map (Sum.inl (β := RoutedNetR (OTOutput Bool) OTBackdoorReply))
        ((stringOTHybrid len κ C).handle (.inr nq)) s
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hrun ▸ hlift hx)
      exact (Nat.succ_le_succ (hhyb κ C (.inr nq) s y hy)).trans
        (Nat.add_le_add_left (show 6 ≤ 13 by omega) _)
    · dsimp only [dynHybridWrap, StateT.run, StateT.lift] at hx
      supp_cases hx [ProbOracleComp.supportWith_query] with ⟨_, ⟨r, hr', rfl⟩, rfl⟩
      exact (Nat.succ_le_succ hr').trans (Nat.le_add_left 13 _)
  · rcases e with _ | _
    · exact (length_fotBoolPartyPort_reply_le x.1).trans (show 3 ≤ 12 by omega)
    · rcases x.1 with o | br
      · exact Nat.succ_le_succ ((length_fotBoolPartyPort_reply_le o).trans (by omega))
      · exact Nat.succ_le_succ (length_fotBoolBackPort_reply_le br)

private theorem dynStringOT_replyCaps {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) (len : ℕ → ℕ) {netCap minCap : ℕ → ℕ}
    (hnet : ∀ κ, dynStringOTReplyCap len κ ≤ netCap κ)
    (hmin : ∀ κ, dynStringOTReplyCap len κ ≤ minCap κ) :
    DynComposeReplyCaps dSID (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort
      stringOTRealNetPort fotBoolBackPort
      (dynStringOTForward SID) (stringOTWordProtocol len) (fotFixedLenBounded len)
      (stringOTSimWord len) (fun κ => stringOTWordSubCap len κ + 1) (stringOTWordSubCap len)
      (StringOTSimWord.Internal.simReplyBound len) netCap minCap := by
  have hnone : (fotFixedLenPartyPort.reply none).length = 0 := length_fotFixedLenPartyPort_reply _
  have hcap (κ : ℕ) : dynComposeReplyCap (dynStringOTPartyPort dSID) fotFixedLenPartyPort
      (fun κ => stringOTWordSubCap len κ + 1) (stringOTWordSubCap len) κ =
      dynStringOTReplyCap len κ := by
    dsimp only [dynComposeReplyCap, dynStringOTReplyCap, stringOTWordSubCap]
    rw [show ((dynStringOTPartyPort dSID).reply none).length = 0 from hnone, hnone]
    omega
  refine ⟨fun κ _ q ⟨⟩ x hx => ?_, repliesWithin_stringOTWordProtocol len, fun κ _ q s x hx => ?_,
    fun κ C q s x hx => (StringOTSimWord.Internal.bounds_simHandleWord len κ C q s x
      (OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _ hx)).1,
    fun κ => (max_le (hcap κ).le (by
      dsimp only [StringOTSimWord.Internal.simReplyBound, dynStringOTReplyCap]
      omega)).trans (hnet κ), fun κ => (hcap κ).le.trans (hmin κ)⟩
  · rcases q with ⟨i, req⟩ | ⟨⟩
    · obtain ⟨r, hr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp (by exact hx)
      rw [OracleComp.eq_of_mem_supportWith_pure hret]
      exact (show (fotFixedLenPartyPort.reply r).length ≤ _ from (ProbOracleComp.supportWith_query
        ((WordInterface.net (WordPort.dynParty dSID fotFixedLenPartyPort)).fittingReplies _)
        ⟨req.ssid, i, req.input⟩).subset hr).trans_eq (by rw [hnone, Nat.add_zero])
    · exact OracleComp.eq_of_mem_supportWith_pure hx ▸ Nat.zero_le _
  · dsimp only [stringOTWordSubCap]
    rcases q with ⟨i, xq⟩ | bq <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    · exact (fixedLenOTWf_input i xq s.property).2.trans (by omega)
    · exact (fixedLenOTWf_backdoor bq s.property).2.trans (by omega)

private theorem advantage_stringOTWord_dummy_le (len : ℕ → ℕ) (C : Finset (Fin 2))
    (D : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (stringOTWordProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2 _ _) (stringOTSimWord len) C D κ z ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  simpa only [advantage, stringOTWordProtocol, exec_composeDynWord] using
    advantage_stringOTSimWord_dummy_le len C D κ z

private theorem fotFixedLen_routed_step {len : ℕ → ℕ} (κ : ℕ) (C : Finset (Fin 2))
    (e : (Fin 2 × OTInput (List Bool)) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    {st : FixedLenOTState} (hst : FixedLenOTWf (len κ) st) :
    ∃ (r : protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) e) (st' : FixedLenOTState),
      ((corruptRouter C ((fotFixedLen len).toProtocol κ C)).handle e).run st = pure (r, st') ∧
      ((WordInterface.protocol fotFixedLenPartyPort fotFixedLenIdealNetPort).reply e r).length ≤
        len κ + 12 ∧
      FixedLenOTWf (len κ) st' := by
  have hnone : (fotFixedLenPartyPort.reply none).length = 0 := length_fotFixedLenPartyPort_reply _
  rcases e with ⟨i, x⟩ | ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · refine ⟨none, st, ?_, show (fotFixedLenPartyPort.reply none).length ≤ _ by omega, hst⟩
      rw [corruptRouter_handle_inl_of_mem _ _ hi]
      rfl
    · obtain ⟨hwf, hlen⟩ := fixedLenOTWf_input i x hst
      refine ⟨_, _, ?_, hlen.trans (by omega), hwf⟩
      rw [corruptRouter_handle_inl_of_notMem _ _ hi]
      rfl
  · by_cases hi : i ∈ C
    · obtain ⟨hwf, hlen⟩ := fixedLenOTWf_input i x hst
      refine ⟨.inl _, _, ?_, Nat.succ_le_succ (hlen.trans (by omega)), hwf⟩
      rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
      rfl
    · refine ⟨.inl none, st, ?_,
        Nat.succ_le_succ (show (fotFixedLenPartyPort.reply none).length ≤ _ by omega), hst⟩
      rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · obtain ⟨hwf, hlen⟩ := fixedLenOTWf_backdoor bq hst
    exact ⟨.inr _, _, rfl, Nat.succ_le_succ (hlen.trans (by omega)), hwf⟩

/-- Single-session `(fotFixedLen len).toProtocol` satisfies `Computational.ProtocolCap` whenever
`len` is polynomially bounded, via the reachable-state length invariant on `FixedLenOTState` (the
functionality is not globally reply-bounded on unreachable sender-message states). -/
theorem protocolCap_fotFixedLen {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R) :
    Computational.ProtocolCap fotFixedLenPartyPort fotBoolBackPort (fotFixedLen len).toProtocol
      S C Z := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hlen
  refine ⟨fun e => c * (e.secParam + 1) ^ d + 12, by realize_ppt,
    fun e _ oracle sO s0 hs0 => ?_⟩
  have hinit : s0 = { msgLen := len e.secParam } := (PMF.mem_support_pure_iff _ _).mp (by
    simpa only [corruptRouter, IdealFunctionality.toProtocol, fotFixedLen, ProbComp.eval_pure]
      using hs0)
  refine RepliesFitOn.of_inv (corruptRouter C ((fotFixedLen len).toProtocol e.secParam C)) _ _
    e.replyBound _ (FixedLenOTWf (len e.secParam)) (fun q s x hs hx => ?_) oracle _ s0
    (hinit ▸ fixedLenOTWf_init _) sO
  obtain ⟨r, s', heq, hr, hs'⟩ := fotFixedLen_routed_step e.secParam C q hs
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure
    (heq ▸ ProbOracleComp.support_lowerWith_subset _ _ _ hx)
  exact ⟨hr.trans (Nat.add_le_add_right (hcd e.secParam) 12), hs'⟩

private theorem corruptRouter_run_inr_inl_mem {In Out NQ NR : Type} (C : Finset (Fin 2))
    (P : Machine OracleSpec.empty (protocolSpec 2 In Out NQ NR)) {i : Fin 2} (hi : i ∈ C)
    (x : In) (s : (corruptRouter C P).State) :
    ((corruptRouter C P).handle (.inr (.inl (i, x)))).run s =
      (fun p : Option Out × P.State => (Sum.inl (β := NR) p.1, p.2)) <$>
        (P.handle (.inl (i, x))).run s := by
  rw [corruptRouter_handle_inr_inl_of_mem C P hi x]
  exact StateT.run_map (Sum.inl (β := NR)) (P.handle (.inl (i, x))) s

private theorem corruptRouter_run_inr_inl_notMem {In Out NQ NR : Type} (C : Finset (Fin 2))
    (P : Machine OracleSpec.empty (protocolSpec 2 In Out NQ NR)) {i : Fin 2} (hi : i ∉ C)
    (x : In) (s : (corruptRouter C P).State) :
    ((corruptRouter C P).handle (.inr (.inl (i, x)))).run s = pure (.inl none, s) := by
  rw [corruptRouter_handle_inr_inl_of_notMem C P hi x]
  rfl

private theorem corruptRouter_run_inr_inr {In Out NQ NR : Type} (C : Finset (Fin 2))
    (P : Machine OracleSpec.empty (protocolSpec 2 In Out NQ NR)) (q : NQ)
    (s : (corruptRouter C P).State) :
    ((corruptRouter C P).handle (.inr (.inr q))).run s =
      (fun p : NR × P.State => (Sum.inr (α := Option Out) p.1, p.2)) <$>
        (P.handle (.inr q)).run s :=
  StateT.run_map (Sum.inr (α := Option Out)) (P.handle (.inr q)) s

/-- Unfolds one party-port step of `dynHybridWrap (dynStringOTForward SID κ C)` composed with a
dynamic-session router `R` into a direct query on `(req.ssid, .inl (i, req.input))`. -/
theorem forwardWrap_comp_inl {SID NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    (R : Machine OracleSpec.empty (SSP.dynSessionSpec SID
      (protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR)))
    (i : Fin 2) (req : SubSessionInput SID (OTInput (List Bool))) (tbl : R.State) :
    (((dynHybridWrap (dynStringOTForward SID κ C)).comp R).handle (.inl (i, req))).run ((), tbl) =
      (fun x : Option (OTOutput (List Bool)) × R.State => (x.1, ((), x.2))) <$>
        (R.handle (req.ssid, .inl (i, req.input))).run tbl := by
  change Equiv.prodAssoc _ Unit R.State <$> R.runFrom (liftDynParty (ProbOracleComp.query
    (spec := dynPartySpec SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
    ⟨req.ssid, i, req.input⟩ >>= fun a => pure (a, ()))) tbl = _
  rw [liftDynParty_bind, liftDynParty_query]
  change Equiv.prodAssoc _ Unit R.State <$> R.runFrom (ProbOracleComp.query
    (spec := SSP.dynSessionSpec SID (protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      NQ NR)) (req.ssid, .inl (i, req.input)) >>= fun a => pure (a, ())) tbl = _
  rw [Machine.runFrom_bind, Machine.runFrom_query, map_bind, map_eq_bind_pure_comp]
  exact bind_congr fun ⟨_, _⟩ => (congrArg _ (Machine.runFrom_pure _ _ _)).trans (map_pure _ _)

/-- Unfolds one sub-session network step of `dynHybridWrap (dynStringOTForward SID κ C)` composed
with a dynamic-session router `R` into a direct query on `(sid, .inr rq)`. -/
theorem forwardWrap_comp_sub {SID NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    (R : Machine OracleSpec.empty (SSP.dynSessionSpec SID
      (protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR)))
    (sid : SID) (rq : NQ) (tbl : R.State) :
    (((dynHybridWrap (dynStringOTForward SID κ C)).comp R).handle (.inr (.sub sid rq))).run
        ((), tbl) =
      (fun x : NR × R.State => (Sum.inr (α := Unit) x.1, ((), x.2))) <$>
        (R.handle (sid, .inr rq)).run tbl := by
  change Equiv.prodAssoc _ Unit R.State <$> R.runFrom ((Sum.inr <$> ProbOracleComp.query
    (spec := SSP.dynSessionSpec SID (protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      NQ NR)) (sid, .inr rq)) >>= fun a => pure (a, ())) tbl = _
  rw [bind_map_left, Machine.runFrom_bind, Machine.runFrom_query, map_bind, map_eq_bind_pure_comp]
  exact bind_congr fun ⟨_, _⟩ => (congrArg _ (Machine.runFrom_pure _ _ _)).trans (map_pure _ _)

private theorem protocolCap_of_pure_inv {SID NQ NR AdvQ AdvR : Type}
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID) (net : WordPort NQ NR)
    {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len) (slack : ℕ)
    (F : Protocol 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) NQ NR)
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      NQ NR AdvQ AdvR) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (inv : ∀ κ, (F κ C).State → Prop) (hinit : ∀ κ s, s ∈ (F κ C).init.eval.support → inv κ s)
    (hstep : ∀ κ q s, inv κ s → ∃ r s', ((F κ C).handle q).run s = pure (r, s') ∧
      ((WordInterface.protocol (dynStringOTPartyPort dSID) net).reply q r).length ≤
        len κ + slack ∧ inv κ s') :
    Computational.ProtocolCap (dynStringOTPartyPort dSID) net F S C Z := by
  have hnone : ((dynStringOTPartyPort dSID).reply none).length = 0 :=
    length_fotFixedLenPartyPort_reply none
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hlen
  refine ⟨fun e => c * (e.secParam + 1) ^ d + slack + 1, by realize_ppt,
    fun e _ oracle sO s0 hs0 => ?_⟩
  refine RepliesFitOn.of_inv (corruptRouter C (F e.secParam C)) _ _ e.replyBound
    (c * (e.secParam + 1) ^ d + slack + 1) (inv e.secParam) (fun q s x hs hx => ?_) oracle _ s0
    (hinit e.secParam s0 hs0) sO
  have hx' := ProbOracleComp.support_lowerWith_subset _ _ _ hx
  have hle := hcd e.secParam
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | nq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      exact ⟨show ((dynStringOTPartyPort dSID).reply none).length ≤ _ by omega, hs⟩
    · obtain ⟨r, s', heq, hr, hs'⟩ := hstep e.secParam (.inl (i, req)) s hs
      rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure (heq ▸ hx')
      exact ⟨hr.trans (by omega), hs'⟩
  · by_cases hi : i ∈ C
    · obtain ⟨r, s', heq, hr, hs'⟩ := hstep e.secParam (.inl (i, req)) s hs
      have h : ((corruptRouter C (F e.secParam C)).handle (.inr (.inl (i, req)))).run s =
          pure (.inl r, s') :=
        (corruptRouter_run_inr_inl_mem C (F e.secParam C) hi req s).trans (heq ▸ map_pure _ _)
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure (h ▸ hx')
      exact ⟨Nat.succ_le_succ (hr.trans (by omega)), hs'⟩
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      exact ⟨Nat.succ_le_succ (show ((dynStringOTPartyPort dSID).reply none).length ≤ _ by omega),
        hs⟩
  · obtain ⟨r, s', heq, hr, hs'⟩ := hstep e.secParam (.inr nq) s hs
    have h : ((corruptRouter C (F e.secParam C)).handle (.inr (.inr nq))).run s =
        pure (.inr r, s') :=
      (corruptRouter_run_inr_inr C (F e.secParam C) nq s).trans (heq ▸ map_pure _ _)
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (h ▸ hx')
    exact ⟨Nat.succ_le_succ (hr.trans (by omega)), hs'⟩

/-- `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` satisfies
`Computational.ProtocolCap` whenever `len` is polynomially bounded (no `ComputableInPolyTime len`,
adversary cost bound, or environment cost bound is needed). -/
theorem protocolCap_composeDynWord_fotFixedLen {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      AdvQ AdvR) :
    Computational.ProtocolCap (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) S C Z := by
  refine protocolCap_of_pure_inv dSID (dynStringOTIdealNetPort dSID) hlen 13 _ S C Z
    (fun κ (s : Unit × List (SID × FixedLenOTState)) => ∀ p ∈ s.2, FixedLenOTWf (len κ) p.2)
    (fun _ s hs => by
      have h : s = ((), []) := (PMF.mem_support_pure_iff _ _).mp (by
        simpa only [composeDynWord, Machine.comp, dynHybridWrap, dynStringOTForward,
          dynSessionRouterWord, parFinLazyWord, pure_bind, ProbComp.eval_pure] using hs)
      exact h ▸ fun _ hp => nomatch hp) fun κ q ⟨⟨⟩, (tbl : List (SID × FixedLenOTState))⟩ ht => ?_
  have hsess : ∀ (sid : SID) e, ∃ (r : _) (tbl' : List (SID × FixedLenOTState)),
      ((dynSessionRouterWord C ((fotFixedLen len).toProtocol κ C)).handle (sid, e)).run tbl =
        pure (r, tbl') ∧
      ((WordInterface.protocol fotFixedLenPartyPort fotFixedLenIdealNetPort).reply e r).length ≤
        len κ + 12 ∧ (∀ p ∈ tbl', FixedLenOTWf (len κ) p.2) := fun sid e => by
    have hwf : FixedLenOTWf (len κ) ((tbl.lookup sid).getD { msgLen := len κ }) := by
      cases hl : tbl.lookup sid with
      | none => exact fixedLenOTWf_init (len κ)
      | some st =>
        obtain ⟨_, _, htbl, _⟩ := List.lookup_eq_some_iff.mp hl
        exact ht (sid, st) (by simp [htbl])
    obtain ⟨r, st', heq, hr, hst'⟩ := fotFixedLen_routed_step κ C e hwf
    refine ⟨r, upsertAssoc sid st' tbl, ?_, hr, fun p hp =>
      (mem_upsertAssoc_cases hp).elim (fun h => h ▸ hst') (ht p)⟩
    cases hl : tbl.lookup sid <;> simp only [dynSessionRouterWord, parFinLazyWord, StateT.run, hl,
      Option.getD_some, Option.getD_none, corruptRouter, IdealFunctionality.toProtocol, fotFixedLen,
      ProbOracleComp.sample_pure, pure_bind] at heq ⊢ <;> rw [heq, pure_bind]
  rcases q with ⟨i, req⟩ | ⟨⟩ | ⟨sid, rq⟩
  · obtain ⟨r, tbl', heq, hr, ht'⟩ := hsess req.ssid (.inl (i, req.input))
    refine ⟨r, ((), tbl'), ?_, hr.trans (Nat.le_succ _), ht'⟩
    exact (forwardWrap_comp_inl κ C
      (dynSessionRouterWord C ((fotFixedLen len).toProtocol κ C)) i req tbl).trans
      (heq ▸ map_pure _ _)
  · exact ⟨.inl (), ((), tbl), rfl, show 1 ≤ len κ + 13 by omega, ht⟩
  · obtain ⟨r, tbl', heq, hr, ht'⟩ := hsess sid (.inr rq)
    refine ⟨.inr r, ((), tbl'), ?_, Nat.succ_le_succ hr, ht'⟩
    exact (forwardWrap_comp_sub κ C
      (dynSessionRouterWord C ((fotFixedLen len).toProtocol κ C)) sid rq tbl).trans
      (heq ▸ map_pure _ _)

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization; uses `dynStringOTRuntimeSource` with `AdversaryRequestCostBounded`,
explicit adversary call schedule `qA`, and reply caps at least `dynStringOTReplyCap len`, and a
`Unit` outer network port; unresolved scope tracked under `#1212`, `#5293`, `#10521`, `#11047`):
`RuntimeBudget`-indexed `Computational.ConcreteWitness` for `dynStringOTWordProtocol SID len`
emulating `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` via
`compSim (dynHybridSimWord (stringOTSimWord len)) A`. -/
theorem dynStringOTWord_concreteWitness_runtime (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {qA netCap minCap₁ minCap₂ : ℕ → ℕ}
    (hnet : ∀ κ, dynStringOTReplyCap len κ ≤ netCap κ)
    (hmin₁ : ∀ κ, dynStringOTReplyCap len κ ≤ minCap₁ κ) (hmin₂ : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTRuntimeSource dSID control qA netCap minCap₁).adversary A) :
    Computational.ConcreteWitness (dynStringOTRuntimeSource dSID control qA netCap minCap₁)
      (dynStringOTRuntimeTarget dSID control minCap₂) (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)
      A (compSim (dynHybridSimWord (stringOTSimWord len)) A) (fun _ b => b)
      (fun κ b => ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) 1 + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  have w := composeDyn_concreteWitness_runtime_of_uniform dSID (dynStringOTForward_isBounded SID)
    (stringOTSimWord_isPPT hlen) (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded)
    hA (dynStringOT_replyCaps dSID len hnet hmin₁) hmin₂ fun C D κ z => by
      simpa only [advantage, exec_fotFixedLenBounded] using
        advantage_stringOTWord_dummy_le len C D κ z
  exact ⟨w.eligible, w.carry, fun κ b C Z draw ht => by
    simpa only [Computational.sampled, dynStringOTWordProtocol, exec_composeDynWord,
      exec_composeDyn_fotFixedLenBounded] using w.bound κ b C Z draw ht⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization; restricts adversaries via `dynStringOTRuntimeSource` with explicit
`qA`, `netCap`, and `minCap₁` at least `dynStringOTReplyCap len`, and uses a `Unit` outer network
port; unresolved scope tracked under `#1212`, `#5293`, `#10521`, `#11047`): `RuntimeBudget`-indexed
`Computational.ConcreteEmulates` for `dynStringOTWordProtocol SID len` targeting
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol`. -/
theorem dynStringOTWord_concreteEmulates_runtime (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {qA netCap minCap₁ minCap₂ : ℕ → ℕ}
    (hnet : ∀ κ, dynStringOTReplyCap len κ ≤ netCap κ)
    (hmin₁ : ∀ κ, dynStringOTReplyCap len κ ≤ minCap₁ κ) (hmin₂ : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates (dynStringOTRuntimeSource dSID control qA netCap minCap₁)
      (dynStringOTRuntimeTarget dSID control minCap₂) (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) (fun _ b => b)
      (fun κ b => ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) 1 + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨compSim (dynHybridSimWord (stringOTSimWord len)) _,
    dynStringOTWord_concreteWitness_runtime dSID hlen control hnet hmin₁ hmin₂ hA⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization; restricts adversaries and testers via `dynStringOTSource`, leaves
`dynStringOTTarget` without `ProtocolCap`, and uses a `Unit` outer network port; unresolved scope
tracked under `#1212`, `#5293`, `#10521`, `#11047`): asymptotic uniform strict-PPT
`Computational.EmulatesOn` of `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol`
by `dynStringOTWordProtocol SID len` across all static corruption sets `C : Finset (Fin 2)`. -/
theorem dynStringOTWord_emulatesOn_admissible (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (dynStringOTPartyPort dSID) control
      (dynStringOTSource dSID control) (dynStringOTTarget dSID control)
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) :=
  composeDynWord_emulatesOn_of_uniform dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) control
    (dynStringOTForward_polyBounded SID)
    (by simpa only [one_div, inv_pow] using Crypto.negligible_inv_two_pow_of_le Nat.le_succ)
    (stringOTSimWord_isPPT hlen) (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded)
    (advantage_stringOTWord_dummy_le len)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization; restricts adversaries and testers via `dynStringOTSource` and uses a
`Unit` outer network port; unresolved scope tracked under `#1212`, `#5293`, `#11047`): refines
`dynStringOTWord_emulatesOn_admissible` to the execution-capped target
`Computational.Profile.execCut` (`#10521`) using the reachable-state width invariant on
`fotFixedLen len` (since `FixedLenOTState` is not globally `Machine.IsReplyBounded` on unreachable
states). Together with `composeDynWord_fotFixedLen_isPPT`, `Witness.isPPT_ideal_exec` certifies that
every admitted untruncated ideal execution has a strict-PPT output law. -/
theorem dynStringOTWord_emulatesOn_execCut (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (dynStringOTPartyPort dSID) control
      (dynStringOTSource dSID control)
      (Computational.Profile.execCut (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)
        control (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol))
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) :=
  (dynStringOTWord_emulatesOn_admissible dSID hlen control).mono
    (fun _ hA => hA) (fun _ hS => ⟨hS.1, trivial⟩) (fun _ _ _ _ hz => hz)
    (fun _ S _ _ C Z _ ⟨hZ, ⟨_, hcapS⟩, _⟩ =>
      ⟨hZ, hcapS, protocolCap_composeDynWord_fotFixedLen dSID hlen.polynomiallyBounded S C Z⟩)

end WordIdealRealize

/-! ### 5. Exact zero-error bridge to `(fotFixedLen len).multiSession SID` -/

section MultiSessionBridge

private abbrev DynOTIdealRoutedQ (SID : Type) : Type :=
  RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool)))
    (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))

private abbrev DynOTIdealRoutedR : Type :=
  RoutedNetR (OTOutput (List Bool)) (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)

private abbrev MultiOTRoutedQ (SID : Type) : Type :=
  RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (SubSessionBackdoor SID OTBackdoor)

private abbrev MultiOTRoutedR : Type :=
  RoutedNetR (OTOutput (List Bool)) OTBackdoorReply

private def adapterPartyReply : MultiOTRoutedR → DynOTIdealRoutedR × Unit
  | .inl out => (.inr (.inr (.inl out)), ())
  | .inr _ => (.inr (.inr (.inl none)), ())

private def adapterBackReply : MultiOTRoutedR → DynOTIdealRoutedR × Unit
  | .inr out => (.inr (.inr (.inr out)), ())
  | .inl _ => (.inr (.inr (.inr .ack)), ())

private def dynStringOTAdapterSim (SID : Type) :
    Adversary 2 (DynOTIdealRoutedQ SID) DynOTIdealRoutedR
      (MultiOTRoutedQ SID) MultiOTRoutedR := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => pure (.inl none)
      | .inr (.outer ()) => pure (.inr (.inl ()))
      | .inr (.sub sid (.inl (i, x))) => fun _ =>
          ProbOracleComp.query (spec := netSpec (MultiOTRoutedQ SID) MultiOTRoutedR)
            (.inl (i, ⟨sid, x⟩)) >>= fun r => pure (adapterPartyReply r)
      | .inr (.sub sid (.inr bq)) => fun _ =>
          ProbOracleComp.query (spec := netSpec (MultiOTRoutedQ SID) MultiOTRoutedR)
            (.inr ⟨sid, bq⟩) >>= fun r => pure (adapterBackReply r) }

private theorem dynStringOTAdapterSim_polyBounded (SID : Type) :
    (dynStringOTAdapterSim SID).PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨.pure _ _, fun q _ => ?_⟩
  rcases q with _ | ⟨⟩ | ⟨_, ⟨_, _⟩ | _⟩
  · exact .pure _ _
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure
  · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure

private theorem dynStringOTAdapterSim_isReplyBounded {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) :
    Machine.IsReplyBounded (dynStringOTAdapterSim SID)
      (WordInterface.net (dynStringOTMultiIdealNetPort dSID))
      (WordInterface.net (dynOuterNetPort dSID (dynStringOTPartyPort dSID)
        (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort fotBoolBackPort)) := by
  let iIn := WordInterface.net (dynStringOTMultiIdealNetPort dSID)
  obtain ⟨bound, hpoly, hle⟩ := iIn.exists_polyBounded_reply_take (n := 2)
  have hnone : (fotFixedLenPartyPort.reply none).length = 0 :=
    length_fotFixedLenPartyPort_reply none
  have hack : (fotBoolBackPort.reply .ack).length = 0 := by decide
  refine ⟨fun p => bound p + 3, hpoly.add (.const 3), fun p q _ x hx => ?_⟩
  have hq (mq : MultiOTRoutedQ SID) (r : MultiOTRoutedR)
      (hr : r ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound (.query mq))) :
      ((dynStringOTMultiIdealNetPort dSID).reply r).length ≤ bound p := by
    obtain ⟨u, hu, rfl⟩ := iIn.exists_word_of_mem_support_lowerWith_query p.replyBound mq hr
    simpa only [List.take_of_length_le hu, iIn, WordInterface.net] using hle p mq u
  rcases q with _ | ⟨⟩ | ⟨sid, ⟨i, inp⟩ | bq⟩
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
    change (false :: fotFixedLenPartyPort.reply none).length ≤ _
    simp [hnone]
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
    change (true :: false :: encUnit ()).length ≤ _
    simp only [List.length_cons]
    exact show 2 ≤ bound p + 3 by omega
  · obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
    have hrl := hq (.inl (i, ⟨sid, inp⟩)) r hr
    cases r with
    | inl out =>
      change (true :: true :: (dynStringOTMultiIdealNetPort dSID).reply (.inl out)).length ≤ _
      simp only [List.length_cons]
      omega
    | inr _ =>
      change (true :: true :: false :: fotFixedLenPartyPort.reply none).length ≤ _
      simp [hnone]
  · obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
    have hrl := hq (.inr ⟨sid, bq⟩) r hr
    cases r with
    | inl _ =>
      change (true :: true :: true :: fotBoolBackPort.reply .ack).length ≤ _
      simp [hack]
    | inr br =>
      change (true :: true :: (dynStringOTMultiIdealNetPort dSID).reply (.inr br)).length ≤ _
      simp only [List.length_cons]
      omega

private theorem adapter_wordHandle_eq {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) (p : PPTParam 2) (w sw : List Bool) (q : DynOTIdealRoutedQ SID)
    (hq : (if w.headD false then Sum.inr (if w.tail.headD false then
        DynNetQ.sub (dSID.decode (undelimit w.tail.tail))
          (if (dropDelimited w.tail.tail).headD false then
            .inr (fotBoolBackPort.queryDecoder.decode (dropDelimited w.tail.tail).tail)
          else .inl (fotFixedLenPartyPort.queryDecoder.decode (dropDelimited w.tail.tail).tail))
        else .outer ())
      else .inl ((dynStringOTPartyPort dSID).queryDecoder.decode w.tail)) = q) :
    let outPort := dynOuterNetPort dSID (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort fotBoolBackPort
    wordHandle (dynStringOTAdapterSim SID) (WordInterface.net (dynStringOTMultiIdealNetPort dSID))
        (WordInterface.net outPort) (fun _ _ => WordCodec.ofDecoder Decoder.unit) p ((), w) sw =
    (fun x : DynOTIdealRoutedR × Unit => (outPort.reply x.1, encUnit x.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net (dynStringOTMultiIdealNetPort dSID)) p.replyBound
        (((dynStringOTAdapterSim SID p.secParam p.corrupted).handle q).run ()) := by
  intro outPort
  have hd : outPort.queryDecoder.decode w = q := Eq.trans (by
    dsimp only [outPort, dynOuterNetPort, WordPort.sum, WordPort.dynNet, WordPort.ofEquiv,
      WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.pair,
      Equiv.coe_fn_symm_mk]
    cases w.headD false <;> cases w.tail.headD false <;>
      cases (dropDelimited w.tail.tail).headD false <;> rfl) hq
  subst hd
  rfl

private theorem dynStringOTAdapterSim_isPPT {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) :
    (dynStringOTAdapterSim SID).IsPPT
      (dynStringOTMultiIdealNetPort dSID)
      (dynOuterNetPort dSID (dynStringOTPartyPort dSID)
        (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort fotBoolBackPort) := by
  let inPort := dynStringOTMultiIdealNetPort dSID
  let eC := WordCodec.callEnc (ch := Unit) 2
  have hpay := WordCodec.call_pay_pt (n := 2) (ch := Unit)
  have hsidD := dSID.computableInPolyTime
  have hsubD := fotFixedLenPartyPort.queryDecoder.computableInPolyTime
  have hbkD := fotBoolBackPort.queryDecoder.computableInPolyTime
  let qParty (w : List Bool) : MultiOTRoutedQ SID :=
    let p := fotFixedLenPartyPort.queryDecoder.decode (dropDelimited w.tail.tail).tail
    .inl (p.1, ⟨dSID.decode (undelimit w.tail.tail), p.2⟩)
  let qBack (w : List Bool) : MultiOTRoutedQ SID := .inr ⟨dSID.decode (undelimit w.tail.tail),
    fotBoolBackPort.queryDecoder.decode (dropDelimited w.tail.tail).tail⟩
  have hqP : ComputableInPolyTime (fun c => qParty c.request.payload) eC inPort.query := by
    dsimp only [qParty, inPort, dynStringOTMultiIdealNetPort, dynStringOTPartyPort,
      dynStringOTBackPort, fotFixedLenPartyPort, WordPort.sum, WordPort.party, subSessionInputPort,
      subSessionBackdoorPort] at hsubD ⊢
    realize_ppt
  have hqB : ComputableInPolyTime (fun c => qBack c.request.payload) eC inPort.query := by
    dsimp only [qBack, inPort, dynStringOTMultiIdealNetPort, dynStringOTBackPort, WordPort.sum,
      subSessionBackdoorPort]
    realize_ppt
  let postP (rw : List Bool) := if rw.headD false then [true, true, false] else [true, true] ++ rw
  let postB (rw : List Bool) := if rw.headD false then [true, true] ++ rw else [true, true, true]
  have hbrP := oppt_unitQuery inPort (fun c => qParty c.request.payload) postP
    hqP.encoding_comp (by realize_ppt [postP])
  have hbrB := oppt_unitQuery inPort (fun c => qBack c.request.payload) postB
    hqB.encoding_comp (by realize_ppt [postB])
  have hc (w : List Bool) := (ComputableInPolyTime.const (encIn := eC)
    (encOut := encProd encBits encBits) (w, encUnit ())).isOraclePPTOn (Operation := Unit)
  have hprog := IsOraclePPTOn.cond
    (condition := fun c : WordCodec.Call 2 Unit => c.request.payload.headD false) (by realize_ppt)
    (IsOraclePPTOn.cond
      (condition := fun c => c.request.payload.tail.headD false) (by realize_ppt)
      (IsOraclePPTOn.cond
        (condition := fun c => (dropDelimited c.request.payload.tail.tail).headD false)
        (by realize_ppt) hbrB hbrP) (hc [true, false])) (hc [false])
  refine ⟨unitCodecCert (fun κ C => (dynStringOTAdapterSim SID κ C).handle)
    ((hprog.preprocess (WordCodec.callEnc_of_handler 2)).of_eq fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ => ?_)⟩
  let outPort := dynOuterNetPort dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort fotBoolBackPort
  let sid := dSID.decode (undelimit w.tail.tail)
  let u := (dropDelimited w.tail.tail).tail
  cases h1 : w.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (adapter_wordHandle_eq dSID p w sw (.inl ((dynStringOTPartyPort dSID).queryDecoder.decode
      w.tail)) (by rw [h1, ite_eq_right Bool.false_ne_true])).symm
  · cases h2 : w.tail.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (adapter_wordHandle_eq dSID p w sw (.inr (.outer ()))
        (by rw [h1, h2, ite_eq_left rfl, ite_eq_right Bool.false_ne_true])).symm
    · cases h3 : (dropDelimited w.tail.tail).headD false <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (lowerWith_query_post inPort p.replyBound (qParty w) postP outPort.reply
          adapterPartyReply fun r => by cases r <;> rfl).trans (adapter_wordHandle_eq dSID p w sw
          (.inr (.sub sid (.inl (fotFixedLenPartyPort.queryDecoder.decode u))))
          (by rw [h1, h2, h3, ite_eq_left rfl, ite_eq_left rfl,
            ite_eq_right Bool.false_ne_true])).symm
      · exact (lowerWith_query_post inPort p.replyBound (qBack w) postB outPort.reply
          adapterBackReply fun r => by cases r <;> rfl).trans (adapter_wordHandle_eq dSID p w sw
          (.inr (.sub sid (.inr (fotBoolBackPort.queryDecoder.decode u))))
          (by rw [h1, h2, h3, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl])).symm

private theorem lazySessionStep_fot_pure {SID S α : Type} [DecidableEq SID] (st0 : FixedLenOTState)
    (f : FixedLenOTState → α × FixedLenOTState) (sid : SID) (tbl : SID → Option FixedLenOTState)
    (wrap : (SID → Option FixedLenOTState) → S) :
    lazySessionStep (pure st0) (fun st => pure (f st)) sid tbl wrap = pure ((f ((tbl sid).getD
      st0)).1, wrap (Function.update tbl sid (some (f ((tbl sid).getD st0)).2))) := by
  dsimp only [lazySessionStep, StateT.run]
  cases tbl sid <;> simp

private theorem multiSessionProtocol_fot_inl {SID : Type} [DecidableEq SID]
    (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput SID (OTInput (List Bool))) (tbl : SID → Option FixedLenOTState) :
    (((fotFixedLen len).multiSessionProtocol SID κ C).handle (.inl (i, req))).run tbl =
      pure ((fotFixedLenInput i req.input ((tbl req.ssid).getD { msgLen := len κ })).1,
        Function.update tbl req.ssid
          (some (fotFixedLenInput i req.input ((tbl req.ssid).getD { msgLen := len κ })).2)) := by
  change ProbOracleComp.sample (lazySessionStep (pure { msgLen := len κ })
    (fun s => pure (fotFixedLenInput i req.input s)) req.ssid tbl id) = _
  rw [lazySessionStep_fot_pure, ProbOracleComp.sample_pure, id_eq]

private theorem multiSessionProtocol_fot_routed_inl {SID : Type} [DecidableEq SID]
    (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∈ C)
    (req : SubSessionInput SID (OTInput (List Bool))) (tbl : SID → Option FixedLenOTState) :
    ((corruptRouter C ((fotFixedLen len).multiSessionProtocol SID κ C)).handle
        (.inr (.inl (i, req)))).run tbl =
      pure (.inl (fotFixedLenInput i req.input ((tbl req.ssid).getD { msgLen := len κ })).1,
        Function.update tbl req.ssid
          (some (fotFixedLenInput i req.input ((tbl req.ssid).getD { msgLen := len κ })).2)) :=
  (corruptRouter_run_inr_inl_mem C ((fotFixedLen len).multiSessionProtocol SID κ C)
    hi req tbl).trans ((multiSessionProtocol_fot_inl len κ C i req tbl) ▸ map_pure _ _)

private theorem multiSessionProtocol_fot_routed_inr {SID : Type} [DecidableEq SID]
    (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : SID) (bq : OTBackdoor)
    (tbl : SID → Option FixedLenOTState) :
    ((corruptRouter C ((fotFixedLen len).multiSessionProtocol SID κ C)).handle
        (.inr (.inr ⟨sid, bq⟩))).run tbl =
      pure (.inr (fotFixedLenBackdoor bq ((tbl sid).getD { msgLen := len κ })).1,
        Function.update tbl sid
          (some (fotFixedLenBackdoor bq ((tbl sid).getD { msgLen := len κ })).2)) := by
  refine (corruptRouter_run_inr_inr C ((fotFixedLen len).multiSessionProtocol SID κ C)
    ⟨sid, bq⟩ tbl).trans ?_
  have hb : (((fotFixedLen len).multiSessionProtocol SID κ C).handle (.inr ⟨sid, bq⟩)).run tbl =
      pure ((fotFixedLenBackdoor bq ((tbl sid).getD { msgLen := len κ })).1,
        Function.update tbl sid
          (some (fotFixedLenBackdoor bq ((tbl sid).getD { msgLen := len κ })).2)) := by
    change ProbOracleComp.sample (lazySessionStep (pure { msgLen := len κ })
      (fun s => pure (fotFixedLenBackdoor bq s)) sid tbl id) = _
    rw [lazySessionStep_fot_pure, ProbOracleComp.sample_pure, id_eq]
  exact hb ▸ map_pure _ _

private theorem execMachine_adapter_query {SID : Type}
    (P : Protocol 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply)
    (κ : ℕ) (C : Finset (Fin 2)) (q : DynOTIdealRoutedQ SID) (mq : MultiOTRoutedQ SID)
    (k : MultiOTRoutedR → DynOTIdealRoutedR × Unit)
    (s s' : (corruptRouter C (P κ C)).State) (r : MultiOTRoutedR)
    (hq : ((dynStringOTAdapterSim SID κ C).handle q).run () =
      ProbOracleComp.query (spec := netSpec (MultiOTRoutedQ SID) MultiOTRoutedR) mq >>=
        fun x => pure (k x))
    (hr : ((corruptRouter C (P κ C)).handle (.inr mq)).run s = pure (r, s')) :
    ((execMachine P (dynStringOTAdapterSim SID) κ C).handle (.inr q)).run ((), s) =
      pure ((k r).1, ((k r).2, s')) := by
  refine (execMachine_handle_inr P (dynStringOTAdapterSim SID) κ C q ((), s)).trans ?_
  have hrun : (corruptRouter C (P κ C)).runFrom
      (liftNet (((dynStringOTAdapterSim SID κ C).handle q).run ())) s = pure (k r, s') := by
    rw [hq]
    change (corruptRouter C (P κ C)).runFrom (Machine.liftRightProgram (partySpec 2 _ _)
      (ProbOracleComp.query (spec := netSpec (MultiOTRoutedQ SID) MultiOTRoutedR) mq >>=
        fun x => pure (k x))) s = _
    rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
      Machine.runFrom_query, hr, pure_bind, Machine.liftRightProgram_pure, Machine.runFrom_pure]
  exact hrun ▸ map_pure _ _

private theorem pure_update_getD {SID α : Type} [DecidableEq SID] (st0 : FixedLenOTState)
    (tbl : SID → Option FixedLenOTState) (a : α) (sid : SID) (st : FixedLenOTState) :
    (pure (a, ((), Function.update (fun k => (tbl k).getD st0) sid st)) :
        ProbOracleComp OracleSpec.empty (α × Unit × (SID → FixedLenOTState))) =
      pure (a, ((), fun k => (Function.update tbl sid (some st) k).getD st0)) :=
  congrArg (fun f => pure (a, ((), f))) (funext fun k => by by_cases hk : k = sid <;> simp [hk])

private theorem eval_exec_composeDyn_fotFixedLen_eq_multiSession {SID : Type} [DecidableEq SID]
    (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynOTIdealRoutedQ SID) DynOTIdealRoutedR) (κ : ℕ) (z : List Bool) :
    (exec (composeDyn (dynStringOTForward SID) (fotFixedLen len).toProtocol)
        (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec ((fotFixedLen len).multiSession SID).toProtocol
        (dynStringOTAdapterSim SID) C Z κ z).eval := by
  rw [← exec_multiSessionProtocol_eq, exec_dummyAdversary,
    eval_run_corruptRouter_composeDyn_eq_eager (dynStringOTForward SID) (fotFixedLen len) κ C
      rfl (fun _ _ _ => rfl) (fun _ _ => rfl)]
  let st0 : FixedLenOTState := { msgLen := len κ }
  let rep (s : Unit × (SID → Option FixedLenOTState)) := ((), fun sid => (s.2 sid).getD st0)
  let E := eagerDynSessionRouter (SID := SID) C st0 fotFixedLenInput fotFixedLenBackdoor
  let M₁ := (dynHybridWrap (dynStringOTForward SID κ C)).comp E
  let P := (fotFixedLen len).multiSessionProtocol SID
  have hEin (sid i x g) := (Machine.runFrom_query E (sid, .inl (i, x)) g).symm.trans
    (runFrom_eagerDynSessionRouter_query_inl C st0 fotFixedLenInput fotFixedLenBackdoor sid i x g)
  have hEsub (sid rq g) := (Machine.runFrom_query E (sid, .inr rq) g).symm.trans
    (runFrom_eagerDynSessionRouter_query_inr C st0 fotFixedLenInput fotFixedLenBackdoor sid rq g)
  refine Machine.eval_run_map_state (corruptRouter C M₁)
    (execMachine P (dynStringOTAdapterSim SID) κ C) rep (by
      change (pure ((), fun _ : SID => st0) : ProbComp _).eval =
        (pure ((), fun _ : SID => (none : Option FixedLenOTState)) : ProbComp _).eval.map rep
      rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
      rfl) (fun q ⟨⟨⟩, (tbl : SID → Option FixedLenOTState)⟩ => ?_) (Z κ z)
  let g : E.State := fun sid => (tbl sid).getD st0
  let stepR (q : DynOTIdealRoutedQ SID) (mq : MultiOTRoutedQ SID) k tbl' r hq hr :=
    (congrArg (Prod.map _root_.id rep <$> ·)
      (execMachine_adapter_query P κ C q mq k tbl tbl' r hq hr)).symm
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | ⟨⟩ | ⟨sid, ⟨i, x⟩ | bq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi]
      rfl
    · have hR := (execMachine_handle_inl_of_notMem P (dynStringOTAdapterSim SID) κ C hi req
        ((), tbl)).trans (congrArg _ (multiSessionProtocol_fot_inl len κ C i req tbl))
      refine Eq.trans ?_ (congrArg (Prod.map _root_.id rep <$> ·) hR).symm
      rw [corruptRouter_handle_inl_of_notMem _ _ hi]
      refine (forwardWrap_comp_inl κ C E i req g).trans ?_
      rw [hEin, ite_eq_right hi]
      exact pure_update_getD st0 tbl _ req.ssid _
  · by_cases hi : i ∈ C
    · refine (corruptRouter_run_inr_inl_mem C M₁ hi req ((), g)).trans ?_
      rw [forwardWrap_comp_inl κ C E i req g, hEin, ite_eq_left hi]
      rfl
    · exact corruptRouter_run_inr_inl_notMem C M₁ hi req ((), g)
  · rfl
  · refine (corruptRouter_run_inr_inr C M₁ (.sub sid (.inl (i, x))) ((), g)).trans ?_
    rw [forwardWrap_comp_sub κ C E sid (.inl (i, x)) g, hEsub, routedPure_inl]
    by_cases hi : i ∈ C
    · refine Eq.trans ?_ (stepR (.inr (.sub sid (.inl (i, x)))) (.inl (i, ⟨sid, x⟩))
        adapterPartyReply _ _ rfl (multiSessionProtocol_fot_routed_inl len κ C hi ⟨sid, x⟩ tbl))
      rw [ite_eq_left hi]
      exact pure_update_getD st0 tbl _ sid _
    · refine Eq.trans ?_ (stepR (.inr (.sub sid (.inl (i, x)))) (.inl (i, ⟨sid, x⟩))
        adapterPartyReply tbl (.inl none) rfl
        (corruptRouter_run_inr_inl_notMem C (P κ C) hi ⟨sid, x⟩ tbl))
      rw [ite_eq_right hi]
      exact congrArg (fun f => (pure (.inr (.inr (.inl none)), ((), f)) :
        ProbOracleComp OracleSpec.empty (DynOTIdealRoutedR × Unit × (SID → FixedLenOTState))))
        (Function.update_eq_self sid fun k => (tbl k).getD st0)
  · refine (corruptRouter_run_inr_inr C M₁ (.sub sid (.inr bq)) ((), g)).trans <| Eq.trans ?_
      (stepR (.inr (.sub sid (.inr bq))) (.inr ⟨sid, bq⟩) adapterBackReply _ _ rfl
        (multiSessionProtocol_fot_routed_inr len κ C sid bq tbl))
    rw [forwardWrap_comp_sub κ C E sid (.inr bq) g, hEsub, routedPure_inr]
    exact pure_update_getD st0 tbl _ sid _

/-- `((fotFixedLen len).multiSession SID).toProtocol` satisfies `Computational.ProtocolCap`
whenever `len` is polynomially bounded (no `ComputableInPolyTime len`, adversary cost bound, or
environment cost bound is needed). -/
theorem protocolCap_multiSession_fotFixedLen {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      AdvQ AdvR) :
    Computational.ProtocolCap (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID)
      ((fotFixedLen len).multiSession SID).toProtocol S C Z := by
  refine protocolCap_of_pure_inv dSID (dynStringOTBackPort dSID) hlen 11 _ S C Z
    (fun κ s => s.secParam = κ ∧ ∀ sid st, s.sessions sid = some st → FixedLenOTWf (len κ) st)
    (fun κ s hs => by
      have h : s = { secParam := κ, corrupted := C, sessions := fun _ => none } :=
        (PMF.mem_support_pure_iff _ _).mp (by
          simpa only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession,
            ProbComp.eval_pure] using hs)
      subst h
      exact ⟨rfl, by simp⟩) fun κ q s hs => ?_
  have hget : ∀ sid, FixedLenOTWf (len κ) ((s.sessions sid).getD { msgLen := len κ }) := fun sid =>
    match h : s.sessions sid with
    | none => fixedLenOTWf_init (len κ)
    | some st => hs.2 sid st h
  have hput : ∀ sid st', FixedLenOTWf (len κ) st' →
      ∀ k v, Function.update s.sessions sid (some st') k = some v → FixedLenOTWf (len κ) v :=
    fun sid st' hst k v hv => by
      by_cases hk : k = sid
      · subst hk
        rw [Function.update_self] at hv
        exact Option.some.inj hv ▸ hst
      · rw [Function.update_of_ne hk] at hv
        exact hs.2 k v hv
  rcases q with ⟨i, req⟩ | req
  · obtain ⟨hwf, hr⟩ := fixedLenOTWf_input i req.input (hget req.ssid)
    refine ⟨_, { s with sessions := Function.update s.sessions req.ssid (some _) }, ?_,
      hr.trans (by omega), hs.1, hput req.ssid _ hwf⟩
    simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
      StateT.run, hs.1, lazySessionStep_fot_pure, ProbOracleComp.sample_pure]
  · obtain ⟨hwf, hr⟩ := fixedLenOTWf_backdoor req.query (hget req.ssid)
    refine ⟨_, { s with sessions := Function.update s.sessions req.ssid (some _) }, ?_,
      hr.trans (by omega), hs.1, hput req.ssid _ hwf⟩
    simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
      StateT.run, hs.1, lazySessionStep_fot_pure, ProbOracleComp.sample_pure]

/-- Computable word-state straight-line dummy simulator for `dynStringOTWordProtocol SID len`
targeting `((fotFixedLen len).multiSession SID).toProtocol`, composing
`dynHybridSimWord (stringOTSimWord len)` with a stateless port adapter stripping the `Unit` outer
network arm and inner `RoutedNetQ` wrapper. -/
def dynStringOTWordSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool)))
        (SubSessionBackdoor SID OTBackdoor))
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  compSim (dynStringOTAdapterSim SID) (dynHybridSimWord (stringOTSimWord len))

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

/-- Exact `0`-error execution equality between `((fotFixedLen len).multiSession SID).toProtocol`
with `dynStringOTWordSim SID len` and `composeDyn (dynStringOTForward SID)
(fotFixedLen len).toProtocol` with `dynHybridSimWord (stringOTSimWord len)` across all four static
corruption sets `C : Finset (Fin 2)`. -/
theorem eval_exec_dynStringOTWordSim_eq (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)) (κ : ℕ) (z : List Bool) :
    (exec ((fotFixedLen len).multiSession SID).toProtocol
        (dynStringOTWordSim SID len) C Z κ z).eval =
      (exec (composeDyn (dynStringOTForward SID) (fotFixedLen len).toProtocol)
        (dynHybridSimWord (stringOTSimWord len)) C Z κ z).eval := by
  rw [dynStringOTWordSim, exec_compSim,
    ← eval_exec_composeDyn_fotFixedLen_eq_multiSession, ← exec_eq_exec_dummy]

/-- `dynStringOTWordSim SID len` is uniform strict PPT over
`(dynStringOTMultiIdealNetPort dSID, dynStringOTRoutedNetPort dSID)` whenever `len` is computable
in polynomial time from unary `κ` to unary `len κ`. -/
theorem dynStringOTWordSim_isPPT (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (dynStringOTWordSim SID len).IsPPT
      (dynStringOTMultiIdealNetPort dSID) (dynStringOTRoutedNetPort dSID) :=
  ((stringOTSimWord_isPPT hlen).dynHybridSimWord dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)).comp_of_replyBounded_subsingleton
    (dynStringOTAdapterSim_isPPT dSID) (dynStringOTAdapterSim_isReplyBounded dSID)
    (fun _ _ => inferInstanceAs (Subsingleton Unit))

/-- `dynStringOTWordSim SID len` is globally reply-bounded over
`(dynStringOTMultiIdealNetPort dSID, dynStringOTRoutedNetPort dSID)` whenever `len` is polynomially
bounded. -/
theorem dynStringOTWordSim_isReplyBounded (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) :
    Machine.IsReplyBounded (dynStringOTWordSim SID len)
      (WordInterface.net (dynStringOTMultiIdealNetPort dSID))
      (WordInterface.net (dynStringOTRoutedNetPort dSID)) :=
  ((stringOTSimWord_isReplyBounded hlen).dynHybridSimWord dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)).comp
    (dynStringOTAdapterSim_isReplyBounded dSID)

/-- `dynStringOTWordSim SID len` has constant per-activation call budget `35`, uniformly in `SID`,
`len`, `κ`, and `C`. -/
theorem dynStringOTWordSim_polyBounded (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :
    (dynStringOTWordSim SID len).PolyBounded 35 :=
  (compSim_polyBounded (dynStringOTAdapterSim_polyBounded SID)
    (dynHybridSimWord_polyBounded (stringOTSimWord_polyBounded len))).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      omega

/-- Composing `dynStringOTWordSim SID len` with any strict-PPT adversary `A` satisfying
`AdversaryRequestCostBounded` (without requiring `SteadyAdversaryAdmissible.steady`, `#5293`)
yields a uniform strict-PPT simulator over `(dynStringOTMultiIdealNetPort dSID, control)`. -/
theorem isPPT_compSim_dynStringOTWordSim (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control)
    (hAcost : AdversaryRequestCostBounded (dynStringOTRoutedNetPort dSID) control A) :
    (compSim (dynStringOTWordSim SID len) A).IsPPT (dynStringOTMultiIdealNetPort dSID) control :=
  hA.comp_of_replyBounded_cost (dynStringOTWordSim_isPPT dSID hlen)
    (dynStringOTWordSim_isReplyBounded dSID hlen.polynomiallyBounded)
    hAcost.choose hAcost.choose_spec.1 (fun p req s => hAcost.choose_spec.2 p req.2 s)

omit [DecidableEq SID] in
private theorem steadyAdversaryAdmissible_dynStringOTAdapterSim (dSID : Decoder encSID) :
    SteadyAdversaryAdmissible (dynStringOTMultiIdealNetPort dSID)
      (dynOuterNetPort dSID (dynStringOTPartyPort dSID)
        (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort fotBoolBackPort)
      (dynStringOTAdapterSim SID) := by
  obtain ⟨cert⟩ := dynStringOTAdapterSim_isPPT dSID
  let ctrl := dynOuterNetPort dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort fotBoolBackPort
  have hq := ctrl.queryDecoder.computableInPolyTime.encoding_comp
  refine ⟨cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton Unit),
    fun _ w => 2 * (ctrl.query (ctrl.queryDecoder.decode w)).length + 8, by realize_ppt,
    fun _ w _ => ?_⟩
  change OracleComp.IsCostBounded _ _ (2 * (ctrl.query (ctrl.queryDecoder.decode w)).length + 8)
  rcases ctrl.queryDecoder.decode w with _ | ⟨⟩ | ⟨sid, ⟨i, x⟩ | bq⟩
  · exact .pure _ _
  · exact .pure _ _
  · refine ((OracleComp.IsCostBounded.query _).bind_pure).mono ?_
    change (false :: (dynStringOTPartyPort dSID).query (i, ⟨sid, x⟩)).length + 1 ≤
      2 * (true :: true :: encProd encSID encBits
        (sid, false :: fotFixedLenPartyPort.query (i, x))).length + 8
    enc_len [dynStringOTPartyPort, fotFixedLenPartyPort, WordPort.party, subSessionInputPort,
      encSubSessionInput_apply]
  · refine ((OracleComp.IsCostBounded.query _).bind_pure).mono ?_
    change (true :: (dynStringOTBackPort dSID).query ⟨sid, bq⟩).length + 1 ≤
      2 * (true :: true :: encProd encSID encBits
        (sid, true :: fotBoolBackPort.query bq)).length + 8
    enc_len [dynStringOTBackPort, subSessionBackdoorPort, encSubSessionBackdoor_apply]

/-- `dynStringOTWordSim SID len` is itself `SteadyAdversaryAdmissible`, so an outer simulator can be
composed with it. -/
theorem steadyAdversaryAdmissible_dynStringOTWordSim (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    SteadyAdversaryAdmissible (dynStringOTMultiIdealNetPort dSID) (dynStringOTRoutedNetPort dSID)
      (dynStringOTWordSim SID len) :=
  ((steadyAdversaryAdmissible_stringOTSimWord hlen).dynHybridSimWord dSID
    (dynStringOTPartyPort dSID) (WordPort.ofDecoder Decoder.unit Decoder.unit)).compSim
    (steadyAdversaryAdmissible_dynStringOTAdapterSim dSID)

/-- Pointwise call-bounded statistical distinguishing bound for `dynStringOTWordProtocol SID len`
against `((fotFixedLen len).multiSession SID).toProtocol` with `dynStringOTWordSim SID len`, across
all static corruption sets `C : Finset (Fin 2)` and any `qZ`-call-bounded environment activation
(zero hardness or complexity assumptions on `len`). -/
theorem advantage_dynStringOTWord_multiSession_dummy_le (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR))
    (κ qZ : ℕ) (z : List Bool) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    advantage (dynStringOTWordProtocol SID len) ((fotFixedLen len).multiSession SID).toProtocol
        (dummyAdversary 2 _ _) (dynStringOTWordSim SID len) C Z κ z ≤
      ((ucAbsorbBound qZ 1 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  have hb := isQueryBounded_absorbDynHybrid_concrete C (dynStringOTForward_isBounded SID κ C) hZ
  have hsum := advantage_composeDyn_le_sum (dynStringOTForward SID) (stringOTWordProtocol len)
    (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z hb
  calc advantage (dynStringOTWordProtocol SID len) ((fotFixedLen len).multiSession SID).toProtocol
          (dummyAdversary 2 _ _) (dynStringOTWordSim SID len) C Z κ z
      = advantage (composeDyn (dynStringOTForward SID) (stringOTWordProtocol len))
          (composeDyn (dynStringOTForward SID) (fotFixedLen len).toProtocol)
          (dummyAdversary 2 _ _) (dynHybridSim (stringOTSimWord len)) C Z κ z := by
        simp only [advantage, dynStringOTWordProtocol, exec_composeDynWord,
          eval_exec_dynStringOTWordSim_eq, exec_dynHybridSimWord]
    _ ≤ ∑ _j : Fin (ucAbsorbBound qZ 1 + 1), (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
        hsum.trans (Finset.sum_le_sum fun _ _ => advantage_stringOTWord_dummy_le len C _ κ z)
    _ = ((ucAbsorbBound qZ 1 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Exact `0`-error execution equality between `dynStringOTWordProtocol SID len` (with
`dummyAdversary`) and `((fotFixedLen len).multiSession SID).toProtocol` (with
`dynStringOTWordSim SID len`) whenever `0 ∈ C ∨ 1 ∉ C` (`C = ∅`, `{0}`, `{0, 1}`), for every
environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver
    (len : ℕ → ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)) (κ : ℕ) (z : List Bool) :
    (exec (dynStringOTWordProtocol SID len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec ((fotFixedLen len).multiSession SID).toProtocol
        (dynStringOTWordSim SID len) C Z κ z).eval := by
  refine Machine.eval_run_eq_of_queryBounded
    (execMachine _ _ κ C) (execMachine _ _ κ C) (Z κ z) fun n q hq => ?_
  let Zₙ : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR) :=
    fun _ _ => q
  have hle := advantage_composeDyn_le_sum (dynStringOTForward SID) (stringOTWordProtocol len)
    (fotFixedLen len).toProtocol (stringOTSimWord len) C Zₙ κ z
    (isQueryBounded_absorbDynHybrid_concrete C (dynStringOTForward_isBounded SID κ C)
      (Z := Zₙ) (z := z) hq)
  have hzero : ∑ j : Fin (ucAbsorbBound n 1 + 1), advantage (stringOTWordProtocol len)
      (fotFixedLen len).toProtocol (dummyAdversary 2 _ _) (stringOTSimWord len) C
      (dynSessionHopEnv C (dynStringOTForward SID) (stringOTWordProtocol len)
        (fotFixedLen len).toProtocol (stringOTSimWord len) Zₙ κ z (ucAbsorbBound n 1) j) κ z = 0 :=
    Finset.sum_eq_zero fun _ _ => by
      simp only [advantage, stringOTWordProtocol, exec_composeDynWord]
      rw [eval_exec_stringOTSimWord_dummy_eq_of_not_corruptReceiver len hC, Game.advantage_self]
  change (exec (dynStringOTWordProtocol SID len) (dummyAdversary 2 _ _) C Zₙ κ z).eval =
    (exec ((fotFixedLen len).multiSession SID).toProtocol
      (dynStringOTWordSim SID len) C Zₙ κ z).eval
  rw [dynStringOTWordProtocol, exec_composeDynWord, eval_exec_dynStringOTWordSim_eq,
    exec_dynHybridSimWord]
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (hzero ▸ hle))

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization; restricts adversaries via `dynStringOTRuntimeSource` with explicit
`qA`, `netCap`, and `minCap₁` at least `dynStringOTReplyCap len`, and uses a `Unit` outer network
port; unresolved scope tracked under `#1212`, `#5293`, `#10521`, `#11047`): `RuntimeBudget`-indexed
`Computational.ConcreteWitness` for `dynStringOTWordProtocol SID len` targeting
`((fotFixedLen len).multiSession SID).toProtocol` via `compSim (dynStringOTWordSim SID len) A`. -/
theorem dynStringOTWord_multiSession_concreteWitness_runtime (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {qA netCap minCap₁ minCap₂ : ℕ → ℕ}
    (hnet : ∀ κ, dynStringOTReplyCap len κ ≤ netCap κ)
    (hmin₁ : ∀ κ, dynStringOTReplyCap len κ ≤ minCap₁ κ) (hmin₂ : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTRuntimeSource dSID control qA netCap minCap₁).adversary A) :
    Computational.ConcreteWitness (dynStringOTRuntimeSource dSID control qA netCap minCap₁)
      (dynStringOTMultiRuntimeTarget dSID control minCap₂) (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol A (compSim (dynStringOTWordSim SID len) A)
      (fun _ b => b) (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) 1 + 1 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  have w := dynStringOTWord_concreteWitness_runtime dSID hlen control hnet hmin₁ hmin₂ hA
  refine ⟨⟨isPPT_compSim_dynStringOTWordSim dSID hlen hA.1 hA.2.1, trivial⟩, w.carry,
    fun κ b C Z draw ht => ?_⟩
  have hR : Computational.sampled (exec ((fotFixedLen len).multiSession SID).toProtocol
        (compSim (dynStringOTWordSim SID len) A) C Z) draw κ =
      Computational.sampled (exec (composeDynWord (dynStringOTForward SID)
        (fotFixedLen len).toProtocol) (compSim (dynHybridSimWord (stringOTSimWord len)) A)
        C Z) draw κ :=
    congrArg (PMF.bind _) (funext fun z => by
      rw [exec_compSim, eval_exec_dynStringOTWordSim_eq, exec_composeDynWord, exec_compSim])
  exact hR ▸ w.bound κ b C Z draw ht

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization; restricts adversaries via `dynStringOTRuntimeSource` with explicit
`qA`, `netCap`, and `minCap₁` at least `dynStringOTReplyCap len`, and uses a `Unit` outer network
port; unresolved scope tracked under `#1212`, `#5293`, `#10521`, `#11047`): `RuntimeBudget`-indexed
`Computational.ConcreteEmulates` for `dynStringOTWordProtocol SID len` targeting
`((fotFixedLen len).multiSession SID).toProtocol`. -/
theorem dynStringOTWord_multiSession_concreteEmulates_runtime (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {qA netCap minCap₁ minCap₂ : ℕ → ℕ}
    (hnet : ∀ κ, dynStringOTReplyCap len κ ≤ netCap κ)
    (hmin₁ : ∀ κ, dynStringOTReplyCap len κ ≤ minCap₁ κ) (hmin₂ : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates (dynStringOTRuntimeSource dSID control qA netCap minCap₁)
      (dynStringOTMultiRuntimeTarget dSID control minCap₂) (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol (fun _ b => b)
      (fun κ b => ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) 1 + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := fun _ hA =>
  ⟨compSim (dynStringOTWordSim SID len) _,
    dynStringOTWord_multiSession_concreteWitness_runtime dSID hlen control hnet hmin₁ hmin₂ hA⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization; restricts adversaries and testers via `dynStringOTSource`, uses a
`Unit` outer network port, and targets the function-state `IdealFunctionality.multiSession` whose
state carries no `WordCodec` for infinite `SID`; unresolved scope tracked under `#1212`, `#5293`,
`#11047`): asymptotic uniform strict-PPT `Computational.EmulatesOn` of
`((fotFixedLen len).multiSession SID).toProtocol` by `dynStringOTWordProtocol SID len` into the
execution-capped target `Computational.Profile.execCut` (`#10521`), chained via
`composeDynWord_emulatesOn_trans`. -/
theorem dynStringOTWord_multiSession_emulatesOn_execCut (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (dynStringOTPartyPort dSID) control
      (dynStringOTSource dSID control)
      (Computational.Profile.execCut (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID)
        control ((fotFixedLen len).multiSession SID).toProtocol)
      (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol := by
  have hstep := (emulatesOn_composeDynWord_iff (dynStringOTForward SID) (stringOTWordProtocol len)
    (fotFixedLen len).toProtocol).mp (dynStringOTWord_emulatesOn_admissible dSID hlen control)
  refine composeDynWord_emulatesOn_trans hstep fun B hB => ⟨compSim (dynStringOTAdapterSim SID) B,
    ⟨hB.1.comp_of_replyBounded_subsingleton (dynStringOTAdapterSim_isPPT dSID)
      (dynStringOTAdapterSim_isReplyBounded dSID) (fun _ _ => inferInstanceAs (Subsingleton Unit)),
      trivial⟩,
    fun C Z ⟨hZ, ⟨_, hcapB⟩, _⟩ => ⟨hZ, Computational.adversaryCap_compSim
      (dynStringOTAdapterSim_isReplyBounded dSID) hcapB,
      protocolCap_multiSession_fotFixedLen dSID hlen.polynomiallyBounded _ C Z⟩,
    fun C Z _ => Computational.Close.of_eval_eq fun κ z => by
      rw [exec_eq_exec_dummy, exec_compSim, eval_exec_composeDyn_fotFixedLen_eq_multiSession]⟩

end MultiSessionBridge

/-! ### 6. Checked non-vacuity, interleaved multi-SID, and boundary witnesses -/

-- Scaling non-vacuity witness at `SID = ℕ`, `dSID = Decoder.nat`, `len κ = κ`, across every static
-- corruption set `C : Finset (Fin 2)`: certifies all word-state endpoints and `dynStringOTWordSim`,
-- exercises `dummyAdversary` and a query-issuing strict-PPT environment `Z` on a scaling sampler,
-- extracts a strict-PPT untruncated ideal execution via `Witness.isPPT_ideal_exec`, and obtains a
-- polynomial `RuntimeBudget` schedule on which the concrete error is eventually strictly below `1`.
private example (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun κ => κ
    let outer := dynStringOTRoutedNetPort Decoder.nat
    let D := dummyAdversary 2
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR)
    let Z : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
        (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR) := fun _ z =>
      (fun _ => z.headD false) <$> ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let cap := dynStringOTReplyCap len
    let qA : ℕ → ℕ := fun κ => κ + 1
    let rSrc := dynStringOTRuntimeSource Decoder.nat outer qA cap cap
    let err (κ : ℕ) (b : Computational.RuntimeBudget) : ℝ≥0 :=
      ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) 1 + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)
    (dynStringOTWordProtocol ℕ len).IsPPT (dynStringOTPartyPort Decoder.nat)
        (dynStringOTRealNetPort Decoder.nat) ∧
      (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol).IsPPT
        (dynStringOTPartyPort Decoder.nat) (dynStringOTIdealNetPort Decoder.nat) ∧
      (dynStringOTWordSim ℕ len).IsPPT (dynStringOTMultiIdealNetPort Decoder.nat) outer ∧
      (∃ S, Computational.Close (exec (dynStringOTWordProtocol ℕ len) D C Z)
          (exec (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol) S C Z) ∧
        IsPPT encBool (fun κ z =>
          exec (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol) S C Z κ z)) ∧
      (∃ S, Computational.Close (exec (dynStringOTWordProtocol ℕ len) D C Z)
          (exec ((fotFixedLen len).multiSession ℕ).toProtocol S C Z)) ∧
      rSrc.adversary D ∧
      (∃ budget : ℕ → Computational.RuntimeBudget, Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, rSrc.tester κ (budget κ) D C Z draw ∧
          Game.advantage (Computational.sampled (exec (dynStringOTWordProtocol ℕ len) D C Z) draw κ)
            (Computational.sampled (exec ((fotFixedLen len).multiSession ℕ).toProtocol
              (compSim (dynStringOTWordSim ℕ len) D) C Z) draw κ) ≤ err κ (budget κ)) ∧
        ∃ N₀, ∀ κ ≥ N₀, err κ (budget κ) < 1) := by
  intro len outer D Z draw cap qA rSrc err
  have hlen : ComputableInPolyTime len encUnary encUnary := ComputableInPolyTime.id'
  let iE := WordInterface.exec (dynStringOTPartyPort Decoder.nat) outer
  have hZ : Z.IsPPT (dynStringOTPartyPort Decoder.nat) outer := by
    have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ => .inl (1, ⟨0, .query⟩)) (limit := fun e => e.replyBound)
      (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
    exact (hq.map_with (f := fun e _ => e.aux.headD false) (by realize_ppt)).of_eq fun _ => by
      dsimp only [Z]
      rw [ProbOracleComp.lowerWith_map, Functor.map_map]
  have hZq : Z.PolyBounded 1 := fun _ _ => by
    rw [Polynomial.eval_one]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hElig := dynComposeSource_eligible_dummy Decoder.nat (dynStringOTPartyPort Decoder.nat)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort stringOTRealNetPort
  have hTests := dynComposeSource_tests_dummy Decoder.nat (dynStringOTPartyPort Decoder.nat)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) fotFixedLenPartyPort stringOTRealNetPort C hZ hZq
  obtain ⟨S₁, w₁⟩ := dynStringOTWord_emulatesOn_execCut Decoder.nat hlen outer D hElig
  obtain ⟨S₂, w₂⟩ := dynStringOTWord_multiSession_emulatesOn_execCut Decoder.nat hlen outer D hElig
  have hIdealPPT := composeDynWord_fotFixedLen_isPPT Decoder.nat hlen
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ hdraw cap
    (dynStringOTReplyCap_polynomiallyBounded hlen.polynomiallyBounded)
  have hDA : rSrc.adversary D := ⟨Adversary.isPPT_dummyAdversary 2 outer,
    (steadyAdversaryAdmissible_dummy 2 outer).requestCostBounded,
    fun κ C' => (show (D κ C').IsBounded 1 by
      simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C').mono
      (Nat.le_add_left 1 κ), Machine.repliesWithin_id _ _⟩
  have wC := dynStringOTWord_multiSession_concreteWitness_runtime Decoder.nat hlen outer
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hDA
  have hfac : Cslib.PolynomiallyBounded
      (fun κ => ucAbsorbBound (ucAbsorbBound (2 * (budget κ).env.steps) (qA κ)) 1 + 1) := by
    have hs := hpoly.env_poly.steps_poly
    unfold ucAbsorbBound qA
    fun_prop
  have hneg : Negligible (fun κ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
    simpa only [one_div, inv_pow] using Crypto.negligible_inv_two_pow_of_le Nat.le_succ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((hneg.polynomiallyBounded_mul hfac) 0).eventually_lt_const zero_lt_one)
  exact ⟨dynStringOTWordProtocol_isPPT Decoder.nat hlen, hIdealPPT,
    dynStringOTWordSim_isPPT Decoder.nat hlen,
    ⟨S₁, w₁.close C Z hTests, w₁.isPPT_ideal_exec rfl (fun ht => ht.2)
      (WordPort.computable_partyIndex _) hIdealPPT hTests⟩,
    ⟨S₂, w₂.close C Z hTests⟩, hDA, ⟨budget, hpoly, fun κ => ⟨⟨trivial, hcap κ, hrun κ⟩,
      wC.bound κ (budget κ) C Z draw ⟨trivial, hcap κ, hrun κ⟩⟩,
      ⟨N₀, fun κ hκ => by simpa only [pow_zero, one_mul] using hN₀ κ hκ⟩⟩⟩

-- Interleaved two-SID execution witness at `SID = ℕ`, `len = 2`, `C = ∅`: distinct message pairs
-- and opposite choice bits on `sid = 0` and `sid = 1` remain isolated under `upsertAssoc` in
-- `composeDynWord (dynStringOTForward ℕ) (fotFixedLen (fun _ => 2)).toProtocol`.
private example :
    let Z : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (DynOTIdealRoutedQ ℕ) DynOTIdealRoutedR := fun _ _ => do
      let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨[true, false], [false, false]⟩⟩))
      let _ ← ProbOracleComp.query (.inl (0, ⟨1, .send ⟨[false, true], [true, true]⟩⟩))
      let _ ← ProbOracleComp.query (.inl (1, ⟨1, .choose true⟩))
      let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
      let _ ← ProbOracleComp.query (.inr (.inr (.sub 0 (.inr .deliver))))
      let _ ← ProbOracleComp.query (.inr (.inr (.sub 1 (.inr .deliver))))
      let o0 ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
      let o1 ← ProbOracleComp.query (.inl (1, ⟨1, .query⟩))
      return decide (o0 = some (.delivered [true, false]) ∧ o1 = some (.delivered [true, true]))
    exec (composeDynWord (dynStringOTForward ℕ) (fotFixedLen fun _ => 2).toProtocol)
        (dummyAdversary 2 _ _) ∅ Z 0 [] = pure true := by
  intro Z
  rw [exec_dummyAdversary]
  dsimp only [Machine.run, Machine.link, Z]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  exact congrArg (pure : Bool → ProbComp Bool) (decide_eq_true ⟨rfl, rfl⟩)

-- Boundary and rejection witnesses: `len κ = 0`, `κ = 0`, `z = []`, exact `0`-error at `C = ∅`,
-- rejection of a zero-state `RuntimeBudget`, rejection of an over-cap constant-reply adversary, and
-- refutation of global `Machine.RepliesWithin` on `(fotFixedLen (fun _ => 0)).toProtocol` (due to
-- unreachable states holding un-normalized `senderMsgs`).
private example (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun _ => 0
    let cap := dynStringOTReplyCap len
    let rSrc := dynStringOTRuntimeSource Decoder.nat
      (dynStringOTRoutedNetPort Decoder.nat) (fun _ => 1) cap cap
    let D := dummyAdversary 2 _ _
    let Z : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        _ _ := fun _ z => pure (z.headD false)
    let big : List Bool := List.replicate (cap 0 + 1) false
    let overCapAdv : ExecAdversary 2 _ _ _ _ _ _ := fun _ _ =>
      { State := Unit, init := pure ()
        handle := fun _ _ => pure (.inl (some (.delivered big)), ()) }
    (exec (dynStringOTWordProtocol ℕ len) D ∅ Z 0 []).eval =
        (exec ((fotFixedLen len).multiSession ℕ).toProtocol
          (dynStringOTWordSim ℕ len) ∅ Z 0 []).eval ∧
      ¬ rSrc.tester 0 ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, cap 0, 0⟩ D C Z (fun _ => pure []) ∧
      ¬ rSrc.adversary overCapAdv ∧
      ∀ subCap : ℕ → ℕ, ¬ Machine.RepliesWithin (fotFixedLen len).toProtocol WordInterface.empty
        (WordInterface.protocol fotFixedLenPartyPort fotBoolBackPort) (fun _ => 0) subCap := by
  intro len cap rSrc D Z big overCapAdv
  refine ⟨eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver len
      (Or.inr (by simp)) Z 0 [],
    fun ⟨_, _, hEnv, _, _⟩ => Computational.not_withinEnvControlTime_zero_states hEnv,
    fun ⟨_, _, _, hcap⟩ => ?_, fun subCap hrep => ?_⟩
  · have hle := hcap 0 ∅ (.inr (.outer ())) () (.inl (some (.delivered big)), ()) rfl
    change (false :: fotFixedLenPartyPort.reply (some (.delivered big))).length ≤ cap 0 at hle
    simp only [List.length_cons, length_fotFixedLenPartyPort_reply, big,
      List.length_replicate] at hle
    omega
  · let r := List.replicate (subCap 0 + 1) false
    let bad : FixedLenOTState :=
      { msgLen := 0, ot :=
        { senderMsgs := some ⟨r, []⟩, receiverChoice := some false,
          delivered := true, aborted := false } }
    have hle := hrep 0 ∅ (.inl (1, .query)) bad (some (.delivered r), bad) rfl
    change (fotFixedLenPartyPort.reply (some (.delivered r))).length ≤ subCap 0 at hle
    simp only [length_fotFixedLenPartyPort_reply, r, List.length_replicate] at hle
    omega

-- Negative and positive boundary witnesses for off-length `OTInput.send` rejection on
-- `composeDynWord (dynStringOTForward ℕ) (fotFixedLen _).toProtocol`: overlong inputs
-- (`[true, false]` vs `[true, true]` at `len = 1`) and short/empty inputs (`[]` at `len = 2`) are
-- rejected without truncating, colliding, or zero-padding, while a subsequent exact-length `send`
-- on the same sub-session succeeds.
private example :
    let Z_over : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (DynOTIdealRoutedQ ℕ) DynOTIdealRoutedR := fun _ _ => do
      let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨[true, false], [true, true]⟩⟩))
      let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
      let _ ← ProbOracleComp.query (.inr (.inr (.sub 0 (.inr .deliver))))
      let oRej ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
      let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨[false], [true]⟩⟩))
      let _ ← ProbOracleComp.query (.inr (.inr (.sub 0 (.inr .deliver))))
      let oOk ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
      return decide (oRej = none ∧ oOk = some (.delivered [false]))
    let Z_short : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (DynOTIdealRoutedQ ℕ) DynOTIdealRoutedR := fun _ _ => do
      let _ ← ProbOracleComp.query (.inl (0, ⟨0, .send ⟨[], []⟩⟩))
      let _ ← ProbOracleComp.query (.inl (1, ⟨0, .choose false⟩))
      let _ ← ProbOracleComp.query (.inr (.inr (.sub 0 (.inr .deliver))))
      let oRej ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
      return decide (oRej = none)
    exec (composeDynWord (dynStringOTForward ℕ) (fotFixedLen fun _ => 1).toProtocol)
        (dummyAdversary 2 _ _) ∅ Z_over 0 [] = pure true ∧
      exec (composeDynWord (dynStringOTForward ℕ) (fotFixedLen fun _ => 2).toProtocol)
        (dummyAdversary 2 _ _) ∅ Z_short 0 [] = pure true := by
  intro Z_over Z_short
  refine ⟨?_, ?_⟩
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, Z_over]
    simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
    exact congrArg (pure : Bool → ProbComp Bool) (decide_eq_true ⟨rfl, rfl⟩)
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, Z_short]
    simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
    exact congrArg (pure : Bool → ProbComp Bool) (decide_eq_true rfl)

-- Positive (`C = {0}`) vs negative (`C = ∅`) outer-abort boundary witnesses on
-- `dynStringOTWordProtocol ℕ (fun _ => 1)`: when `C = ∅`, pre-choice
-- `.sub 0 (.inr (.outer .abort))` is a no-op leaving party `1`'s `.query` equal to `none`,
-- whereas when `C = {0}`, it aborts sub-session `0` so party `1` observes `some .aborted`.
private example :
    let Z : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
        (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR) := fun _ _ => do
      let _ ← ProbOracleComp.query (.inr (.inr (.sub 0 (.inr (.outer .abort)))))
      let out ← ProbOracleComp.query (.inl (1, ⟨0, .query⟩))
      return decide (out = some .aborted)
    (exec (dynStringOTWordProtocol ℕ fun _ => 1) (dummyAdversary 2 _ _) ∅ Z 0 []).eval =
        PMF.pure false ∧
      (exec (dynStringOTWordProtocol ℕ fun _ => 1) (dummyAdversary 2 _ _) {0} Z 0 []).eval =
        PMF.pure true := by
  intro Z
  refine ⟨?_, ?_⟩
  · rw [eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver _
        (Or.inr (Finset.notMem_empty 1))]
    rw [show exec ((fotFixedLen fun _ => 1).multiSession ℕ).toProtocol
        (dynStringOTWordSim ℕ fun _ => 1) ∅ Z 0 [] = pure false by
      dsimp only [exec, Machine.run, Machine.link, Z]
      simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
      exact congrArg (pure : Bool → ProbComp Bool) (by decide), ProbComp.eval_pure]
  · rw [eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver _
        (Or.inl (by decide))]
    rw [show exec ((fotFixedLen fun _ => 1).multiSession ℕ).toProtocol
        (dynStringOTWordSim ℕ fun _ => 1) {0} Z 0 [] = pure true by
      dsimp only [exec, Machine.run, Machine.link, Z]
      simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
      exact congrArg (pure : Bool → ProbComp Bool) (decide_eq_true rfl), ProbComp.eval_pure]

end Cslib.Crypto.Protocols.UC

end
