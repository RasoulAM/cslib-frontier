/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Association-List Word State and Execution Equivalence for `comAndWordProtocol`

Defines the prepend-only association-list state `ComAndHybridWordState`, the word-state hybrid
protocol `comAndHybridWord cap`, and the composed protocol
`comAndWordProtocol cap := compose (comAndHybridWord cap) (fHCom2Word (extCap cap)).toProtocol`
mirroring `comAndHybrid cap` and `comAndProtocol cap` from `ComAnd.Protocol.Hybrid`, and proves
exact UC execution equivalence `eval_exec_comAndWordProtocol_eq` for every capacity schedule,
adversary, static corruption set `C : Finset (Fin 2)`, environment, security parameter, and
auxiliary input.

## State representation

`ComAndHybridState` stores `ℕ`-indexed total functions and therefore cannot carry a total
`WordCodec`. `ComAndHybridWordState` replaces each directional table with a prepend-only
association list (head wins). The readers `ComAndHybridWordState.bitAt`,
`ComAndHybridWordState.proverAt`, and `ComAndHybridWordState.verifierAt` filter out entries whose
slot indices are not strictly below `c` (and, for `.challenged`, whose challenge length differs
from `κ`). On every state reachable from `{}` these filters are vacuous; on arbitrary decoded state
words they ensure that every stored slot index referenced by `deliverChallenge`, `finishVerify`,
`readProof`, or `queryAnd` lies strictly below `cap κ` and every replayed challenge has length `κ`,
enabling state-independent additive growth, request-cost, and hybrid reply-length bounds.

The three `κ`-repetition subroutine loops (`senderPairLoopWord`, `checkAuxComLoopWord`,
`verifyAuxLoopWord`) are expressed through `OracleComp.iterate` over a counter-paired step
`ComAndProtocolWord.indexedStep` so both execution semantics and downstream strict oracle-PPT
certification share a single loop form.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComAndHybridWordState`: prepend-only association-list state mirroring
  `ComAndHybridState`, with bounds-filtered readers `bitAt`, `proverAt`, and `verifierAt`.
* `Cslib.Crypto.Protocols.UC.comAndHybridWord`: word-state hybrid protocol counterpart of
  `comAndHybrid`.
* `Cslib.Crypto.Protocols.UC.comAndWordProtocol`: composed `fHCom2Word`-hybrid word-state protocol
  counterpart of `comAndProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.bitAt_lt`,
  `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.proverAt_inBounds`,
  `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.verifierAt_inBounds`: unconditional slot-index and
  challenge-length bounds on the filtered readers, including on arbitrary decoded states.
* `Cslib.Crypto.Protocols.UC.eval_exec_comAndWordProtocol_eq`: exact UC execution equivalence
  between `comAndWordProtocol cap` and `comAndProtocol cap` for all static corruption sets
  `C : Finset (Fin 2)`.

## Scope and guarantees

All definitions and theorems hold in this library's two-party, static-corruption, pull-based UC
model (`Execution.lean`, `Composition.lean`). Like `comAndHybrid`, `comAndHybridWord` models an
authenticated proof-announcement channel from honest provers via the `authOk` check in
`sendChallenge` and an unauthenticated challenge channel in `deliverChallenge`. This module
defines the word-state protocol and proves exact execution equivalence of `comAndWordProtocol cap`
(composed over `fHCom2Word (extCap cap)`) against `comAndProtocol cap` only; it does not prove
`HybridProtocol.IsPPT`, `Protocol.IsPPT`, or `Machine.IsReplyBounded` certificates, nor equivalence
of `comAndHybridWord` composed over an arbitrary subroutine protocol. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

namespace ComAndProtocolWord

/-- Subroutine party-port oracle specification imported by `comAndHybridWord`. -/
abbrev HCom2PartySpec := partySpec 2 HComInput HComOutput

/-- Whether all operand slot indices stored in a `ProverProofState` lie strictly below `c`. -/
@[expose] def proverInBounds (c : ℕ) : ProverProofState → Bool
  | .idle => true
  | .committed idA idB _ | .responded idA idB => decide (idA < c) && decide (idB < c)

/-- Whether all operand slot indices stored in a `VerifierProofState` lie strictly below `c` and
any stored challenge vector has length `κ`. -/
@[expose] def verifierInBounds (c κ : ℕ) : VerifierProofState → Bool
  | .idle | .aborted => true
  | .verified idA idB => decide (idA < c) && decide (idB < c)
  | .challenged idA idB es => decide (idA < c) && decide (idB < c) && decide (es.length = κ)

/-- Extract the opened bit from a `some (.openedLin _ v)` reply, returning `none` otherwise. -/
@[expose] def openedBit? : Option HComOutput → Option Bool
  | some (.openedLin _ v) => some v
  | _ => none

end ComAndProtocolWord

/-! ### Association-list hybrid word state and bounds-filtered readers -/

/-- Prepend-only association-list word state mirroring `ComAndHybridState`. Honest party `0` and
party `1` store disjoint lists; the first matching key wins on lookup. -/
structure ComAndHybridWordState : Type where
  /-- Party `0`'s local copy of committed user bits `(id, b)`. -/
  bits0 : List (ℕ × Bool) := []
  /-- Party `1`'s local copy of committed user bits `(id, b)`. -/
  bits1 : List (ℕ × Bool) := []
  /-- Party `0`'s per-target-slot AND-proof states `(idD, st)`. -/
  prover0 : List (ℕ × ProverProofState) := []
  /-- Party `1`'s per-target-slot AND-proof states `(idD, st)`. -/
  prover1 : List (ℕ × ProverProofState) := []
  /-- Verifier `1`'s per-target-slot verification states for `sender = 0`. -/
  verifier0 : List (ℕ × VerifierProofState) := []
  /-- Verifier `0`'s per-target-slot verification states for `sender = 1`. -/
  verifier1 : List (ℕ × VerifierProofState) := []
  deriving DecidableEq, Repr

/-- Project party `i`'s committed-bit association list. -/
@[expose] def ComAndHybridWordState.bitsList (s : ComAndHybridWordState) (i : Fin 2) :
    List (ℕ × Bool) :=
  if i = 0 then s.bits0 else s.bits1

/-- Prepend `(id, b)` to party `i`'s committed-bit association list. -/
@[expose] def ComAndHybridWordState.setBit (s : ComAndHybridWordState) (i : Fin 2)
    (id : ℕ) (b : Bool) : ComAndHybridWordState :=
  if i = 0 then { s with bits0 := (id, b) :: s.bits0 }
  else { s with bits1 := (id, b) :: s.bits1 }

/-- Look up party `i`'s committed bit at `id`, returning `none` when `¬ id < c`. -/
@[expose] def ComAndHybridWordState.bitAt (c : ℕ) (s : ComAndHybridWordState)
    (i : Fin 2) (id : ℕ) : Option Bool :=
  if id < c then (s.bitsList i).lookup id else none

/-- Project party `i`'s prover-proof association list. -/
@[expose] def ComAndHybridWordState.proverList (s : ComAndHybridWordState) (i : Fin 2) :
    List (ℕ × ProverProofState) :=
  if i = 0 then s.prover0 else s.prover1

/-- Prepend `(idD, st)` to party `i`'s prover-proof association list. -/
@[expose] def ComAndHybridWordState.setProver (s : ComAndHybridWordState) (i : Fin 2)
    (idD : ℕ) (st : ProverProofState) : ComAndHybridWordState :=
  if i = 0 then { s with prover0 := (idD, st) :: s.prover0 }
  else { s with prover1 := (idD, st) :: s.prover1 }

/-- Look up party `i`'s prover-proof state at `idD`, returning `.idle` if `idD` or any stored
operand slot is not strictly below `c`. -/
@[expose] def ComAndHybridWordState.proverAt (c : ℕ) (s : ComAndHybridWordState)
    (i : Fin 2) (idD : ℕ) : ProverProofState :=
  let st := ((s.proverList i).lookup idD).getD .idle
  if decide (idD < c) && ComAndProtocolWord.proverInBounds c st then st else .idle

/-- Project the verifier-proof association list for `sender`. -/
@[expose] def ComAndHybridWordState.verifierList (s : ComAndHybridWordState) (sender : Fin 2) :
    List (ℕ × VerifierProofState) :=
  if sender = 0 then s.verifier0 else s.verifier1

/-- Prepend `(idD, st)` to the verifier-proof association list for `sender`. -/
@[expose] def ComAndHybridWordState.setVerifier (s : ComAndHybridWordState) (sender : Fin 2)
    (idD : ℕ) (st : VerifierProofState) : ComAndHybridWordState :=
  if sender = 0 then { s with verifier0 := (idD, st) :: s.verifier0 }
  else { s with verifier1 := (idD, st) :: s.verifier1 }

/-- Look up the verifier-proof state for `(sender, idD)`, returning `.idle` if `idD` or any stored
operand slot is not strictly below `c` or if a stored challenge does not have length `κ`. -/
@[expose] def ComAndHybridWordState.verifierAt (c κ : ℕ) (s : ComAndHybridWordState)
    (sender : Fin 2) (idD : ℕ) : VerifierProofState :=
  let st := ((s.verifierList sender).lookup idD).getD .idle
  if decide (idD < c) && ComAndProtocolWord.verifierInBounds c κ st then st else .idle

namespace ComAndProtocolWord

/-- Any slot with a `some` entry under `ComAndHybridWordState.bitAt c` lies strictly below `c`. -/
theorem bitAt_lt {c id : ℕ} {s : ComAndHybridWordState} {i : Fin 2} {b : Bool}
    (h : s.bitAt c i id = some b) : id < c := by
  dsimp only [ComAndHybridWordState.bitAt] at h
  split_ifs at h with hlt
  exact hlt

/-- Any non-idle result of `ComAndHybridWordState.proverAt c` has `idD < c` and satisfies
`proverInBounds c`. -/
theorem proverAt_inBounds {c idD : ℕ} {s : ComAndHybridWordState} {i : Fin 2}
    (hne : s.proverAt c i idD ≠ .idle) :
    idD < c ∧ proverInBounds c (s.proverAt c i idD) = true := by
  dsimp only [ComAndHybridWordState.proverAt] at hne ⊢
  split_ifs at hne ⊢ with hok
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using hok
  · exact (hne rfl).elim

/-- Any non-idle result of `ComAndHybridWordState.verifierAt c κ` has `idD < c` and satisfies
`verifierInBounds c κ`. -/
theorem verifierAt_inBounds {c κ idD : ℕ} {s : ComAndHybridWordState} {sender : Fin 2}
    (hne : s.verifierAt c κ sender idD ≠ .idle) :
    idD < c ∧ verifierInBounds c κ (s.verifierAt c κ sender idD) = true := by
  dsimp only [ComAndHybridWordState.verifierAt] at hne ⊢
  split_ifs at hne ⊢ with hok
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using hok
  · exact (hne rfl).elim

/-! ### Counter-indexed subroutine loops and word-state handlers -/

/-- Advance a repetition counter alongside an accumulator by running `body k acc`. -/
@[expose] def indexedStep {α : Type} (body : ℕ → α → ProbOracleComp HCom2PartySpec α)
    (st : ℕ × α) : ProbOracleComp HCom2PartySpec (ℕ × α) :=
  (fun a' => (st.1 + 1, a')) <$> body st.1 st.2

/-- Run `body 0`, ..., `body (m - 1)` sequentially from `init` via `OracleComp.iterate`. -/
@[expose] def indexedLoop {α : Type} (body : ℕ → α → ProbOracleComp HCom2PartySpec α)
    (init : α) (m : ℕ) : ProbOracleComp HCom2PartySpec α :=
  Prod.snd <$> OracleComp.iterate m (indexedStep body) (0, init)

/-- Issue a single `fHCom2` party query and lift its optional output with `HComOutput.toAnd`. -/
@[expose] def pollHComWord (i : Fin 2) (q : HComInput) (s : ComAndHybridWordState) :
    ProbOracleComp HCom2PartySpec (Option HComAndOutput × ComAndHybridWordState) := do
  let out ← ProbOracleComp.query (spec := HCom2PartySpec) (i, q)
  pure (out.map HComOutput.toAnd, s)

/-- Single repetition of `senderPairLoopWord`: issue `(p, q₁ k)` then `(p, q₂ k)`. -/
@[expose] def senderPairBody (p : Fin 2) (q₁ q₂ : ℕ → HComInput) (k : ℕ) (_ : Unit) :
    ProbOracleComp HCom2PartySpec Unit := do
  let _ ← ProbOracleComp.query (spec := HCom2PartySpec) (p, q₁ k)
  let _ ← ProbOracleComp.query (spec := HCom2PartySpec) (p, q₂ k)
  pure ()

/-- Issue `m` pairs of committer-side `fHCom2` queries for repetitions `0, ..., m - 1`. -/
@[expose] def senderPairLoopWord (p : Fin 2) (q₁ q₂ : ℕ → HComInput) (m : ℕ) :
    ProbOracleComp HCom2PartySpec Unit :=
  indexedLoop (senderPairBody p q₁ q₂) () m

/-- Single repetition of `checkAuxComLoopWord`: poll `[r]` and `[u]` delivery if still `true`. -/
@[expose] def checkAuxComBody (v : Fin 2) (c κ idD k : ℕ) (ok : Bool) :
    ProbOracleComp HCom2PartySpec Bool :=
  if !ok then pure false
  else do
    let o1 ← ProbOracleComp.query (spec := HCom2PartySpec)
      (v, .queryCommit (andRSlot c κ idD k))
    let o2 ← ProbOracleComp.query (spec := HCom2PartySpec)
      (v, .queryCommit (andUSlot c κ idD k))
    pure (o1 == some (.committed (andRSlot c κ idD k)) &&
      o2 == some (.committed (andUSlot c κ idD k)))

/-- Check delivery of all `m` auxiliary `[r]` and `[u]` commitment pairs for `idD`. -/
@[expose] def checkAuxComLoopWord (v : Fin 2) (c κ idD m : ℕ) :
    ProbOracleComp HCom2PartySpec Bool :=
  indexedLoop (checkAuxComBody v c κ idD) true m

/-- Single repetition of `verifyAuxLoopWord`: poll `andLin1` and, if opened, `andLin2`. -/
@[expose] def verifyAuxBody (v : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool)
    (k : ℕ) (st : VerifyStatus) : ProbOracleComp HCom2PartySpec VerifyStatus :=
  if st == .rejected then pure .rejected
  else do
    let e := es.getD k false
    let o1 ← ProbOracleComp.query (spec := HCom2PartySpec)
      (v, .queryOpen (andLin1 c κ idD idA k e))
    match openedBit? o1 with
    | some t => do
      let o2 ← ProbOracleComp.query (spec := HCom2PartySpec)
        (v, .queryOpen (andLin2 c κ idD idB k e t))
      pure (match openedBit? o2 with
        | some false => st
        | some true => .rejected
        | none => .waiting)
    | none => pure .waiting

/-- Verify `m` repetitions of the AND proof for `(idA, idB, idD)` under challenge `es`. -/
@[expose] def verifyAuxLoopWord (v : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) (m : ℕ) :
    ProbOracleComp HCom2PartySpec VerifyStatus :=
  indexedLoop (verifyAuxBody v c κ idD idA idB es) .accepted m

/-- Party-port activation handler of `comAndHybridWord cap`. -/
@[expose] def partyHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (s : ComAndHybridWordState) :
    ProbOracleComp HCom2PartySpec (Option HComAndOutput × ComAndHybridWordState) :=
  let c := cap κ
  let sentinel := extCap cap κ
  if i ∈ C then pure (none, s)
  else match x with
    | .commit id b =>
      if id < c && (s.bitAt c i id).isNone then do
        let _ ← ProbOracleComp.query (spec := HCom2PartySpec) (i, .commit id b)
        pure (none, s.setBit i id b)
      else pure (none, s)
    | .openLin ids =>
      if ids.all (· < c) then do
        let _ ← ProbOracleComp.query (spec := HCom2PartySpec) (i, .openLin ids)
        pure (none, s)
      else pure (none, s)
    | .queryCommit id => pollHComWord i (.queryCommit (if id < c then id else sentinel)) s
    | .queryOpen ids =>
      pollHComWord i (if ids.all (· < c) then .queryOpen ids else .queryCommit sentinel) s
    | .proveAnd idA idB idD =>
      if decide (s.proverAt c i idD = .idle) && bitsAndHolds (s.bitAt c i) idA idB idD then do
        let b := (s.bitAt c i idB).getD false
        let rBits ← ProbOracleComp.sample (sampleBits κ)
        senderPairLoopWord i
          (fun k => .commit (andRSlot c κ idD k) (rBits.getD k false))
          (fun k => .commit (andUSlot c κ idD k) (rBits.getD k false && b)) κ
        pure (none, s.setProver i idD (.committed idA idB rBits))
      else pure (none, s)
    | .queryAnd idA idB idD =>
      let sender := 1 - i
      match s.verifierAt c κ sender idD with
      | .verified idA' idB' =>
        if idA' = idA && idB' = idB then pure (some (.andVerified sender idA idB idD), s)
        else pollHComWord i (.queryCommit sentinel) s
      | .aborted => pure (some .aborted, s)
      | .idle | .challenged _ _ _ => pollHComWord i (.queryCommit sentinel) s

/-- Outer-network activation handler of `comAndHybridWord cap`. -/
@[expose] def netHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : ComAndNetQ) (s : ComAndHybridWordState) :
    ProbOracleComp HCom2PartySpec (ComAndNetR × ComAndHybridWordState) :=
  let c := cap κ
  let sentinel := extCap cap κ
  match nq with
  | .readProof sender idD =>
    if sender ∈ C then pure (.proofAnn none, s)
    else pure (.proofAnn (s.proverAt c sender idD).ann?, s)
  | .sendChallenge sender idA idB idD =>
    let v := 1 - sender
    if v ∈ C then pure (.challenge none, s)
    else match s.verifierAt c κ sender idD with
      | .challenged idA' idB' es =>
        if idA' = idA && idB' = idB then pure (.challenge (some es), s)
        else pure (.challenge none, s)
      | .idle =>
        let authOk := if sender ∈ C then true
          else (s.proverAt c sender idD).ann? == some (idA, idB)
        if idA < c && idB < c && idD < c && authOk then do
          let ab ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit sentinel)
          if ab == some .aborted then pure (.challenge none, s)
          else do
            let oA ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit idA)
            let oB ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit idB)
            let oD ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit idD)
            let auxOk ← checkAuxComLoopWord v c κ idD κ
            if oA == some (.committed idA) && oB == some (.committed idB) &&
                oD == some (.committed idD) && auxOk then do
              let es ← ProbOracleComp.sample (sampleBits κ)
              pure (.challenge (some es), s.setVerifier sender idD (.challenged idA idB es))
            else pure (.challenge none, s)
        else pure (.challenge none, s)
      | .verified _ _ | .aborted => pure (.challenge none, s)
  | .deliverChallenge sender idD es =>
    if sender ∈ C then pure (.ack, s)
    else match s.proverAt c sender idD with
      | .committed idA idB rBits =>
        if es.length = κ then do
          let a := (s.bitAt c sender idA).getD false
          senderPairLoopWord sender
            (fun k => .openLin (andLin1 c κ idD idA k (es.getD k false)))
            (fun k => .openLin (andLin2 c κ idD idB k (es.getD k false)
              (rBits.getD k false ^^ (es.getD k false && a)))) κ
          pure (.ack, s.setProver sender idD (.responded idA idB))
        else pure (.ack, s)
      | .idle | .responded _ _ => pure (.ack, s)
  | .finishVerify sender idD =>
    let v := 1 - sender
    if v ∈ C then pure (.ack, s)
    else match s.verifierAt c κ sender idD with
      | .challenged idA idB es => do
        let ab ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit sentinel)
        if ab == some .aborted then pure (.ack, s)
        else do
          let st ← verifyAuxLoopWord v c κ idD idA idB es κ
          pure (.ack, match st with
            | .accepted => s.setVerifier sender idD (.verified idA idB)
            | .rejected => s.setVerifier sender idD .aborted
            | .waiting => s)
      | .idle | .verified _ _ | .aborted => pure (.ack, s)

end ComAndProtocolWord

/-- Word-state counterpart of `comAndHybrid cap` storing prepend-only association lists in
`ComAndHybridWordState` with bounds-filtered lookups. Like `comAndHybrid`, `sendChallenge` enforces
an authenticated proof-announcement channel from honest provers, whereas `deliverChallenge` is
unauthenticated. -/
@[expose] def comAndHybridWord (cap : ℕ → ℕ) :
    HybridProtocol 2 HComAndInput HComAndOutput ComAndNetQ ComAndNetR HComInput HComOutput :=
  fun κ C =>
  { State := ComAndHybridWordState
    init := pure {}
    handle := fun
      | .inl (i, x) => ComAndProtocolWord.partyHandleWord cap κ C i x
      | .inr nq => ComAndProtocolWord.netHandleWord cap κ C nq }

/-- Composed word-state committed-AND protocol
`compose (comAndHybridWord cap) (fHCom2Word (extCap cap)).toProtocol`. -/
@[expose] def comAndWordProtocol (cap : ℕ → ℕ) :
    Protocol 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR :=
  compose (comAndHybridWord cap) (fHCom2Word (extCap cap)).toProtocol

/-! ### State abstraction and exact UC execution equivalence -/

section Equiv

open ComAndProtocolWord

private def toHybridState (c κ : ℕ) (s : ComAndHybridWordState) : ComAndHybridState where
  proverBits := s.bitAt c
  proverProof := s.proverAt c
  verifierProof := s.verifierAt c κ

private theorem toHybridState_init (c κ : ℕ) : toHybridState c κ {} = {} := by
  dsimp only [toHybridState]
  congr 1 <;> funext i k <;> fin_cases i <;>
    simp [ComAndHybridWordState.bitAt, ComAndHybridWordState.bitsList,
      ComAndHybridWordState.proverAt, ComAndHybridWordState.proverList,
      ComAndHybridWordState.verifierAt, ComAndHybridWordState.verifierList]

private theorem toHybridState_setBit {c κ id : ℕ} (s : ComAndHybridWordState) (i : Fin 2)
    (b : Bool) (hid : id < c) :
    toHybridState c κ (s.setBit i id b) = (toHybridState c κ s).setBit i id b := by
  dsimp only [toHybridState, ComAndHybridState.setBit]
  congr 1
  · funext j k
    fin_cases i <;> fin_cases j <;> by_cases hk : k = id <;>
      simp [ComAndHybridWordState.bitAt, ComAndHybridWordState.setBit,
        ComAndHybridWordState.bitsList, List.lookup_cons_eq_ite, Function.update, hk, hid]
  · funext j k
    fin_cases i <;> fin_cases j <;> rfl
  · funext j k
    fin_cases i <;> fin_cases j <;> rfl

private theorem toHybridState_setProver {c κ idD : ℕ} (s : ComAndHybridWordState) (i : Fin 2)
    {st : ProverProofState} (hD : idD < c) (hst : proverInBounds c st = true) :
    toHybridState c κ (s.setProver i idD st) = (toHybridState c κ s).setProver i idD st := by
  dsimp only [toHybridState, ComAndHybridState.setProver]
  congr 1
  · funext j k
    fin_cases i <;> fin_cases j <;> rfl
  · funext j k
    fin_cases i <;> fin_cases j <;> by_cases hk : k = idD <;>
      simp [ComAndHybridWordState.proverAt, ComAndHybridWordState.setProver,
        ComAndHybridWordState.proverList, List.lookup_cons_eq_ite, Function.update, hk, hD, hst]
  · funext j k
    fin_cases i <;> fin_cases j <;> rfl

private theorem toHybridState_setVerifier {c κ idD : ℕ} (s : ComAndHybridWordState)
    (sender : Fin 2) {st : VerifierProofState} (hD : idD < c)
    (hst : verifierInBounds c κ st = true) :
    toHybridState c κ (s.setVerifier sender idD st) =
      (toHybridState c κ s).setVerifier sender idD st := by
  dsimp only [toHybridState, ComAndHybridState.setVerifier]
  congr 1
  · funext j k
    fin_cases sender <;> fin_cases j <;> rfl
  · funext j k
    fin_cases sender <;> fin_cases j <;> rfl
  · funext j k
    fin_cases sender <;> fin_cases j <;> by_cases hk : k = idD <;>
      simp [ComAndHybridWordState.verifierAt, ComAndHybridWordState.setVerifier,
        ComAndHybridWordState.verifierList, List.lookup_cons_eq_ite, Function.update, hk, hD, hst]

private def SentinelFree (m : ℕ) (s : HCom2State) : Prop :=
  ∀ i : Fin 2, (s.bank i).cap = m ∧ (s.bank i).bits m = none ∧ (s.bank i).comDelivered m = false

private theorem sentinelFree_stepSender {m : ℕ} {b : HComState}
    (hb : b.cap = m ∧ b.bits m = none ∧ b.comDelivered m = false) (x : HComInput) :
    let b' := (b.stepSender x).2
    b'.cap = m ∧ b'.bits m = none ∧ b'.comDelivered m = false := by
  rcases hb with ⟨hcap, hbits, hdel⟩
  cases x with
  | commit id v =>
    dsimp only [HComState.stepSender]
    split_ifs with h
    · have hne : m ≠ id := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, hcap] at h; omega
      exact ⟨hcap, by simp [Function.update_of_ne hne, hbits], hdel⟩
    · exact ⟨hcap, hbits, hdel⟩
  | openLin _ =>
    dsimp only [HComState.stepSender]
    split_ifs <;> exact ⟨hcap, hbits, hdel⟩
  | queryCommit _ | queryOpen _ => exact ⟨hcap, hbits, hdel⟩

private theorem sentinelFree_stepInput {m : ℕ} {s : HCom2State} (hs : SentinelFree m s)
    (i : Fin 2) (x : HComInput) : SentinelFree m (s.stepInput i x).2 := by
  cases x with
  | commit _ _ | openLin _ =>
    intro j; dsimp only [HCom2State.stepInput]
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using sentinelFree_stepSender (hs j) _
    · simpa only [Function.update_of_ne hj] using hs j
  | queryCommit _ | queryOpen _ => exact hs

private theorem sentinelFree_stepBackdoor {m : ℕ} {s : HCom2State} (hs : SentinelFree m s)
    (q : HCom2Backdoor) : SentinelFree m (s.stepBackdoor q).2 := by
  intro j; dsimp only [HCom2State.stepBackdoor]
  by_cases hj : j = q.sender
  · subst hj; simp only [Function.update_self]
    rcases hs q.sender with ⟨hcap, hbits, hdel⟩
    cases q.cmd with
    | deliverCommit id =>
      dsimp only [HComState.stepBackdoor]
      split_ifs with h
      · have hne : m ≠ id := fun heq => by
          subst heq; simp [hbits] at h
        exact ⟨hcap, hbits, by simp [Function.update_of_ne hne, hdel]⟩
      · exact ⟨hcap, hbits, hdel⟩
    | deliverOpen _ =>
      dsimp only [HComState.stepBackdoor]; split_ifs <;> exact ⟨hcap, hbits, hdel⟩
    | queryCommit _ | queryOpen _ | abort => exact ⟨hcap, hbits, hdel⟩
  · simpa only [Function.update_of_ne hj] using hs j

private theorem sentinelFree_query {m : ℕ} {s : HCom2State} (hs : SentinelFree m s)
    (sender : Fin 2) :
    (HComState.stepReceiver (.queryCommit m) (s.bank sender)).1 =
      if (s.bank sender).aborted then some .aborted else none := by
  simp only [HComState.stepReceiver, (hs sender).2.2, Bool.false_eq_true, ↓reduceIte]

private abbrev subMach (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)

private noncomputable abbrev subOracle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : Fin 2 × HComInput) (s : HCom2State) : PMF (Option HComOutput × HCom2State) :=
  Machine.closeEval (((subMach cap κ C).handle (.inl q)).run s)

private theorem subOracle_eq (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : Fin 2 × HComInput) (s : HCom2State) :
    subOracle cap κ C q s =
      PMF.pure (if q.1 ∈ C then (none, s) else s.stepInput q.1 q.2) :=
  (congrArg Machine.closeEval
    (IdealFunctionality.corruptRouter_handle_inl_run_pure (fHCom2 (extCap cap)) κ C
      (fun _ _ _ => rfl) q.1 q.2 s)).trans (Machine.closeEval_pure _)

private theorem subOracle_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComInput) (s : HCom2State) :
    subOracle cap κ C (i, x) s = PMF.pure (s.stepInput i x) := by
  rw [subOracle_eq]
  simp only [hi, ↓reduceIte]

private theorem sentinelFree_runWith {α : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (prog : ProbOracleComp HCom2PartySpec α) {s : HCom2State}
    (hs : SentinelFree (extCap cap κ) s) {y : α × HCom2State}
    (hy : y ∈ (ProbOracleComp.runWith (subOracle cap κ C) prog s).support) :
    SentinelFree (extCap cap κ) y.2 := by
  induction prog generalizing s with
  | pure a =>
    change y ∈ (ProbOracleComp.runWith (subOracle cap κ C) (pure a) s).support at hy
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hy
    exact hy ▸ hs
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change y ∈ (ProbOracleComp.runWith (subOracle cap κ C)
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s).support at hy
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
        PMF.mem_support_bind_iff] at hy
      obtain ⟨u, _, hu⟩ := hy
      exact ih u hs hu
    | inr q =>
      change y ∈ (ProbOracleComp.runWith (subOracle cap κ C)
        (ProbOracleComp.query q >>= cont) s).support at hy
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, subOracle_eq,
        PMF.pure_bind] at hy
      split_ifs at hy
      · exact ih none hs hy
      · exact ih _ (sentinelFree_stepInput hs q.1 q.2) hy

private theorem runWith_indexedLoop {α : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (body : ℕ → α → ProbOracleComp HCom2PartySpec α)
    (spec : ℕ → α × HCom2State)
    (hstep : ∀ k, ProbOracleComp.runWith (subOracle cap κ C)
        (body k (spec k).1) (spec k).2 = PMF.pure (spec (k + 1)))
    (m : ℕ) :
    ProbOracleComp.runWith (subOracle cap κ C)
      (indexedLoop body (spec 0).1 m) (spec 0).2 = PMF.pure (spec m) := by
  have hiter : ∀ k, ProbOracleComp.runWith (subOracle cap κ C)
      (OracleComp.iterate k (indexedStep body) (0, (spec 0).1)) (spec 0).2 =
      PMF.pure ((k, (spec k).1), (spec k).2) := by
    intro k
    induction k with
    | zero => exact ProbOracleComp.runWith_pure _ _ _
    | succ k ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih, PMF.pure_bind]
      dsimp only [indexedStep]
      rw [ProbOracleComp.runWith_map, hstep k, PMF.pure_map]
      rfl
  dsimp only [indexedLoop]
  rw [ProbOracleComp.runWith_map, hiter m, PMF.pure_map]
  rfl

private theorem runWith_senderPairLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {p : Fin 2} (hp : p ∉ C) (q₁ q₂ : ℕ → HComInput) (f : ℕ → HComState)
    (s : HCom2State) (h0 : f 0 = s.bank p)
    (hq₁ : ∀ k (t : HCom2State), (t.stepInput p (q₁ k)).2 =
      { bank := Function.update t.bank p ((t.bank p).stepSender (q₁ k)).2 })
    (hq₂ : ∀ k (t : HCom2State), (t.stepInput p (q₂ k)).2 =
      { bank := Function.update t.bank p ((t.bank p).stepSender (q₂ k)).2 })
    (hf : ∀ k, f (k + 1) = (((f k).stepSender (q₁ k)).2.stepSender (q₂ k)).2) (m : ℕ) :
    ProbOracleComp.runWith (subOracle cap κ C) (senderPairLoopWord p q₁ q₂ m) s =
      PMF.pure ((), { bank := Function.update s.bank p (f m) }) := by
  have h := runWith_indexedLoop (cap := cap) (κ := κ) (C := C) (senderPairBody p q₁ q₂)
    (fun k => ((), { bank := Function.update s.bank p (f k) })) (fun k => by
      simp only [senderPairBody, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        subOracle_honest hp, PMF.pure_bind, ProbOracleComp.runWith_pure, hq₁, hq₂,
        Function.update_self, Function.update_idem, hf]) m
  simp only [h0, Function.update_eq_self] at h
  exact h

private theorem runWith_checkAuxComLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {v : Fin 2} (hv : v ∉ C) (c idD : ℕ) (s : HCom2State)
    (hab : (s.bank (1 - v)).aborted = false) (m : ℕ) :
    ProbOracleComp.runWith (subOracle cap κ C) (checkAuxComLoopWord v c κ idD m) s =
      PMF.pure (evalCheckAuxCom (s.bank (1 - v)) c κ idD m, s) :=
  runWith_indexedLoop (checkAuxComBody v c κ idD)
    (fun k => (evalCheckAuxCom (s.bank (1 - v)) c κ idD k, s)) (fun k => by
      dsimp only [checkAuxComBody, evalCheckAuxCom]
      cases evalCheckAuxCom (s.bank (1 - v)) c κ idD k
      · simp [ProbOracleComp.runWith_pure]
      · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, subOracle_honest hv,
          PMF.pure_bind, ProbOracleComp.runWith_pure, HCom2State.stepInput,
          HComState.stepReceiver, hab]
        cases (s.bank (1 - v)).comDelivered (andRSlot c κ idD k) <;>
          cases (s.bank (1 - v)).comDelivered (andUSlot c κ idD k) <;> simp) m

private theorem runWith_verifyAuxLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {v : Fin 2} (hv : v ∉ C) (c idD idA idB : ℕ) (es : List Bool) (s : HCom2State)
    (hab : (s.bank (1 - v)).aborted = false) (m : ℕ) :
    ProbOracleComp.runWith (subOracle cap κ C) (verifyAuxLoopWord v c κ idD idA idB es m) s =
      PMF.pure (evalVerifyAux (s.bank (1 - v)) c κ idD idA idB es m, s) :=
  runWith_indexedLoop (verifyAuxBody v c κ idD idA idB es)
    (fun k => (evalVerifyAux (s.bank (1 - v)) c κ idD idA idB es k, s)) (fun k => by
      dsimp only [verifyAuxBody, evalVerifyAux]
      by_cases hrej : evalVerifyAux (s.bank (1 - v)) c κ idD idA idB es k = .rejected
      · simp [hrej, ProbOracleComp.runWith_pure]
      · simp only [beq_iff_eq, hrej, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, subOracle_honest hv, PMF.pure_bind,
          HCom2State.stepInput, HComState.stepReceiver, hab]
        cases (s.bank (1 - v)).openDelivered (andLin1 c κ idD idA k (es.getD k false)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, openedBit?, ProbOracleComp.runWith_pure]
        rcases (s.bank (1 - v)).opened (andLin1 c κ idD idA k (es.getD k false)) with _ | t
        · simp [ProbOracleComp.runWith_pure]
        · simp only [Option.map_some, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, subOracle_honest hv, PMF.pure_bind,
            ProbOracleComp.runWith_pure, HCom2State.stepInput, HComState.stepReceiver, hab]
          cases (s.bank (1 - v)).openDelivered (andLin2 c κ idD idB k (es.getD k false) t) <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
          rcases (s.bank (1 - v)).opened (andLin2 c κ idD idB k (es.getD k false) t) with
            _ | (_ | _) <;> rfl) m

private abbrev wordMid (cap : ℕ → ℕ) :=
  compose (comAndHybridWord cap) (fHCom2 (extCap cap)).toProtocol

private abbrev repPair (cap : ℕ → ℕ) (κ : ℕ) (st : ComAndHybridWordState × HCom2State) :
    ComAndHybridState × HCom2State :=
  (toHybridState (cap κ) κ st.1, st.2)

private abbrev FullQ :=
  (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ

private abbrev FullSpec :=
  protocolSpec 2 HComAndInput HComAndOutput
    (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (RoutedNetR HComAndOutput ComAndFullNetR)

private noncomputable def wordStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : FullQ) (st : ComAndHybridWordState × HCom2State) :
    PMF (FullSpec q × (ComAndHybridWordState × HCom2State)) :=
  Machine.closeEval (((corruptRouter C (wordMid cap κ C)).handle q).run st)

private noncomputable def realStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : FullQ) (st : ComAndHybridState × HCom2State) :
    PMF (FullSpec q × (ComAndHybridState × HCom2State)) :=
  Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle q).run st)

private theorem wordStep_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    wordStep cap κ C (.inl (i, x)) (sρ, sσ) =
      (ProbOracleComp.runWith (subOracle cap κ C) (partyHandleWord cap κ C i x sρ) sσ).map
        fun ((r, sρ'), sσ') => (r, (sρ', sσ')) :=
  closeEval_corruptHybrid_inl C (M := comAndHybridWord cap κ C) (P := subMach cap κ C)
    hi x (sA := sρ) (sP := sσ)

private theorem wordStep_net {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComAndNetQ) (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    wordStep cap κ C (.inr (.inr (.inl nq))) (sρ, sσ) =
      (ProbOracleComp.runWith (subOracle cap κ C) (netHandleWord cap κ C nq sρ) sσ).map
        fun ((r, sρ'), sσ') => (.inr (.inl r), (sρ', sσ')) :=
  closeEval_corruptHybrid_inr_inr_inl C (M := comAndHybridWord cap κ C) (P := subMach cap κ C)
    nq (sA := sρ) (sP := sσ)

private theorem map_wordStep_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    (wordStep cap κ C (.inl (i, x)) (sρ, sσ)).map (Prod.map id (repPair cap κ)) =
      (ProbOracleComp.runWith (subOracle cap κ C) (partyHandleWord cap κ C i x sρ) sσ).map
        fun ((r, sρ'), sσ') => (r, (toHybridState (cap κ) κ sρ', sσ')) :=
  (congrArg (PMF.map _) (wordStep_inl hi x sρ sσ)).trans (PMF.map_comp ..)

private theorem map_wordStep_net {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComAndNetQ) (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    (wordStep cap κ C (.inr (.inr (.inl nq))) (sρ, sσ)).map (Prod.map id (repPair cap κ)) =
      (ProbOracleComp.runWith (subOracle cap κ C) (netHandleWord cap κ C nq sρ) sσ).map
        fun ((r, sρ'), sσ') =>
          ((.inr (.inl r) : RoutedNetR HComAndOutput ComAndFullNetR),
            (toHybridState (cap κ) κ sρ', sσ')) :=
  (congrArg (PMF.map _) (wordStep_net nq sρ sσ)).trans (PMF.map_comp ..)

private theorem runWith_pollHComWord {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (q : HComInput) (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    ProbOracleComp.runWith (subOracle cap κ C) (pollHComWord i q sρ) sσ =
      PMF.pure (((sσ.stepInput i q).1.map HComOutput.toAnd, sρ), (sσ.stepInput i q).2) := by
  simp only [pollHComWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    subOracle_honest hi, PMF.pure_bind, ProbOracleComp.runWith_pure]

private theorem step_party_proveAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (idA idB idD : ℕ) (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    (wordStep cap κ C (.inl (i, .proveAnd idA idB idD)) (sρ, sσ)).map
        (Prod.map id (repPair cap κ)) =
      realStep cap κ C (.inl (i, .proveAnd idA idB idD)) (toHybridState (cap κ) κ sρ, sσ) := by
  refine (map_wordStep_inl hi (.proveAnd idA idB idD) sρ sσ).trans ?_
  dsimp only [partyHandleWord]
  simp only [hi, ↓reduceIte]
  by_cases hgo : sρ.proverAt (cap κ) i idD = .idle ∧
      bitsAndHolds (sρ.bitAt (cap κ) i) idA idB idD = true
  · obtain ⟨hidle, hand⟩ := hgo
    obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hand
    refine Eq.trans ?_ (closeEval_real_proveAnd_go (cap := cap) (κ := κ)
      (sρ := toHybridState (cap κ) κ sρ) (sσ := sσ) hi hidle ha hb hd).symm
    simp only [hidle, hand, decide_true, Bool.and_self, ↓reduceIte, hb, Option.getD_some,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, eval_sampleBits,
      PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun rVec => ?_)
    dsimp only [Function.comp_apply]
    rw [runWith_senderPairLoop hi _ _
      (applyCommitAux (sσ.bank i) (cap κ) κ idD b (List.ofFn rVec)) sσ rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) κ,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    have hset := toHybridState_setProver (κ := κ) sρ i
      (st := .committed idA idB (List.ofFn rVec)) (bitAt_lt hd)
      (by simp [proverInBounds, bitAt_lt ha, bitAt_lt hb])
    simp only [hset]
    rfl
  · refine Eq.trans ?_ (closeEval_real_proveAnd_noop (cap := cap) (κ := κ)
      (sρ := toHybridState (cap κ) κ sρ) (sσ := sσ) hi hgo).symm
    have hf : (decide (sρ.proverAt (cap κ) i idD = .idle) &&
        bitsAndHolds (sρ.bitAt (cap κ) i) idA idB idD) = false := by
      rw [Bool.eq_false_iff]
      simpa [Bool.and_eq_true] using hgo
    simp [hf, ProbOracleComp.runWith_pure]

private theorem step_party_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput) (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    (wordStep cap κ C (.inl (i, x)) (sρ, sσ)).map (Prod.map id (repPair cap κ)) =
      realStep cap κ C (.inl (i, x)) (toHybridState (cap κ) κ sρ, sσ) := by
  cases x with
  | proveAnd idA idB idD => exact step_party_proveAnd hi idA idB idD sρ sσ
  | commit id b =>
    refine (map_wordStep_inl hi _ sρ sσ).trans
      (Eq.trans ?_ (closeEval_real_commit hi id b (toHybridState (cap κ) κ sρ) sσ).symm)
    dsimp only [partyHandleWord]
    simp only [hi, ↓reduceIte,
      show (toHybridState (cap κ) κ sρ).proverBits = sρ.bitAt (cap κ) from rfl]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, subOracle_honest hi,
        PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map,
        toHybridState_setBit sρ i b h.1]
    · simp [ProbOracleComp.runWith_pure]
  | openLin ids =>
    refine (map_wordStep_inl hi _ sρ sσ).trans
      (Eq.trans ?_ (closeEval_real_openLin hi ids (toHybridState (cap κ) κ sρ) sσ).symm)
    dsimp only [partyHandleWord]
    simp only [hi, ↓reduceIte]
    split_ifs <;> simp [ProbOracleComp.runWith_query,
      subOracle_honest hi, ProbOracleComp.runWith_pure]
  | queryCommit id =>
    refine (map_wordStep_inl hi _ sρ sσ).trans
      (Eq.trans ?_ (closeEval_real_queryCommit hi id (toHybridState (cap κ) κ sρ) sσ).symm)
    simp [partyHandleWord, hi, runWith_pollHComWord hi]
  | queryOpen ids =>
    refine (map_wordStep_inl hi _ sρ sσ).trans
      (Eq.trans ?_ (closeEval_real_queryOpen hi ids (toHybridState (cap κ) κ sρ) sσ).symm)
    simp [partyHandleWord, hi, runWith_pollHComWord hi]
  | queryAnd idA idB idD =>
    refine (map_wordStep_inl hi _ sρ sσ).trans
      (Eq.trans ?_ (closeEval_real_queryAnd hi idA idB idD (toHybridState (cap κ) κ sρ) sσ).symm)
    dsimp only [partyHandleWord]
    simp only [hi, ↓reduceIte,
      show (toHybridState (cap κ) κ sρ).verifierProof = sρ.verifierAt (cap κ) κ from rfl]
    cases sρ.verifierAt (cap κ) κ (1 - i) idD <;> dsimp only <;> (try split_ifs) <;>
      simp only [runWith_pollHComWord hi, ProbOracleComp.runWith_pure, PMF.pure_map,
        HCom2State.stepInput] <;> rfl

private theorem step_net_sendChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idA idB idD : ℕ) (sρ : ComAndHybridWordState) (sσ : HCom2State)
    (hinv : SentinelFree (extCap cap κ) sσ) :
    (wordStep cap κ C (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) (sρ, sσ)).map
        (Prod.map id (repPair cap κ)) =
      realStep cap κ C (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))
        (toHybridState (cap κ) κ sρ, sσ) := by
  have hsent := sentinelFree_query hinv sender
  refine (map_wordStep_net _ sρ sσ).trans (Eq.trans ?_
    (closeEval_real_sendChallenge sender idA idB idD
      (toHybridState (cap κ) κ sρ) sσ hsent).symm)
  dsimp only [netHandleWord]
  by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte]
  · simp [ProbOracleComp.runWith_pure]
  simp only [show (toHybridState (cap κ) κ sρ).verifierProof = sρ.verifierAt (cap κ) κ from rfl,
    show (toHybridState (cap κ) κ sρ).proverProof = sρ.proverAt (cap κ) from rfl]
  cases sρ.verifierAt (cap κ) κ sender idD with
  | verified _ _ | aborted => simp [ProbOracleComp.runWith_pure]
  | challenged _ _ _ =>
    dsimp only
    split_ifs <;> simp [ProbOracleComp.runWith_pure]
  | idle =>
    have hsub : 1 - (1 - sender) = sender := sub_sub_cancel (1 : Fin 2) sender
    dsimp only
    by_cases hpre : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
        if sender ∈ C then true else (sρ.proverAt (cap κ) sender idD).ann? == some (idA, idB)) =
        true
    · obtain ⟨⟨⟨hA, hB⟩, hD⟩, _⟩ := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hpre
      simp only [hpre, Bool.true_and, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, subOracle_honest hv, PMF.pure_bind,
        HCom2State.stepInput, hsub, hsent]
      cases hab : (sσ.bank sender).aborted
      · have hite (b : Bool) (id : ℕ) :
            ((if b = true then some (HComOutput.committed id) else none) ==
              some (HComOutput.committed id)) = b := by cases b <;> simp
        simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, beq_iff_eq,
          reduceCtorEq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          subOracle_honest hv, PMF.pure_bind, HCom2State.stepInput,
          runWith_checkAuxComLoop hv (cap κ) idD sσ (by rwa [hsub]) κ]
        simp only [HComState.stepReceiver, hsub, hab, Bool.false_eq_true, ↓reduceIte, hite]
        split_ifs
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, eval_sampleBits,
            PMF.bind_map, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.map_comp]
          refine congrArg _ (funext fun f => ?_)
          have hset := toHybridState_setVerifier (c := cap κ) (κ := κ) sρ sender
            (st := .challenged idA idB (List.ofFn f)) hD (by simp [verifierInBounds, hA, hB])
          simp [Function.comp_apply, hset]
        · simp [ProbOracleComp.runWith_pure]
      · simp [ProbOracleComp.runWith_pure]
    · simp only [Bool.eq_false_iff.mpr hpre, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp [ProbOracleComp.runWith_pure]

private theorem pure_ack_congr {t₁ t₂ : ComAndHybridState} (h : t₁ = t₂) (sσ : HCom2State) :
    PMF.pure ((.inr (.inl .ack) : RoutedNetR HComAndOutput ComAndFullNetR), (t₁, sσ)) =
      PMF.pure (.inr (.inl .ack), (t₂, sσ)) :=
  h ▸ rfl

private theorem step_net_deliverChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (es : List Bool)
    (sρ : ComAndHybridWordState) (sσ : HCom2State) :
    (wordStep cap κ C (.inr (.inr (.inl (.deliverChallenge sender idD es)))) (sρ, sσ)).map
        (Prod.map id (repPair cap κ)) =
      realStep cap κ C (.inr (.inr (.inl (.deliverChallenge sender idD es))))
        (toHybridState (cap κ) κ sρ, sσ) := by
  refine (map_wordStep_net _ sρ sσ).trans (Eq.trans ?_
    (closeEval_real_deliverChallenge sender idD es (toHybridState (cap κ) κ sρ) sσ).symm)
  dsimp only [netHandleWord]
  by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte]
  · simp [ProbOracleComp.runWith_pure]
  simp only [show (toHybridState (cap κ) κ sρ).proverProof = sρ.proverAt (cap κ) from rfl,
    show (toHybridState (cap κ) κ sρ).proverBits = sρ.bitAt (cap κ) from rfl]
  cases hpr : sρ.proverAt (cap κ) sender idD with
  | idle | responded _ _ => simp [ProbOracleComp.runWith_pure]
  | committed idA idB rBits =>
    obtain ⟨hD, hAB⟩ := proverAt_inBounds
      (show sρ.proverAt (cap κ) sender idD ≠ .idle by simp [hpr])
    simp only [hpr, proverInBounds, Bool.and_eq_true, decide_eq_true_eq] at hAB
    dsimp only
    split_ifs
    · rw [ProbOracleComp.runWith_bind, runWith_senderPairLoop hm _ _
        (applyOpenAux (sσ.bank sender) (cap κ) κ idD idA idB
          ((sρ.bitAt (cap κ) sender idA).getD false) rBits es) sσ rfl
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) κ,
        PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
      have hset := toHybridState_setProver (κ := κ) sρ sender (st := .responded idA idB) hD
        (by simp [proverInBounds, hAB.1, hAB.2])
      exact pure_ack_congr hset _
    · simp [ProbOracleComp.runWith_pure]

private theorem step_net_finishVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (sρ : ComAndHybridWordState) (sσ : HCom2State)
    (hinv : SentinelFree (extCap cap κ) sσ) :
    (wordStep cap κ C (.inr (.inr (.inl (.finishVerify sender idD)))) (sρ, sσ)).map
        (Prod.map id (repPair cap κ)) =
      realStep cap κ C (.inr (.inr (.inl (.finishVerify sender idD))))
        (toHybridState (cap κ) κ sρ, sσ) := by
  have hsent := sentinelFree_query hinv sender
  refine (map_wordStep_net _ sρ sσ).trans (Eq.trans ?_
    (closeEval_real_finishVerify sender idD (toHybridState (cap κ) κ sρ) sσ hsent).symm)
  dsimp only [netHandleWord]
  by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte]
  · simp [ProbOracleComp.runWith_pure]
  simp only [show (toHybridState (cap κ) κ sρ).verifierProof = sρ.verifierAt (cap κ) κ from rfl]
  cases hvf : sρ.verifierAt (cap κ) κ sender idD with
  | idle | verified _ _ | aborted => simp [ProbOracleComp.runWith_pure]
  | challenged idA idB es =>
    obtain ⟨hD, hAB⟩ := verifierAt_inBounds
      (show sρ.verifierAt (cap κ) κ sender idD ≠ .idle by simp [hvf])
    simp only [hvf, verifierInBounds, Bool.and_eq_true, decide_eq_true_eq] at hAB
    rcases hAB with ⟨⟨hA, hB⟩, _⟩
    have hsub : 1 - (1 - sender) = sender := sub_sub_cancel (1 : Fin 2) sender
    dsimp only
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, subOracle_honest hv,
      PMF.pure_bind, HCom2State.stepInput, hsub, hsent]
    cases hab : (sσ.bank sender).aborted
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq,
        ProbOracleComp.runWith_bind,
        runWith_verifyAuxLoop hv (cap κ) idD idA idB es sσ (by rwa [hsub]) κ,
        PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map, hsub]
      cases evalVerifyAux (sσ.bank sender) (cap κ) κ idD idA idB es κ with
      | waiting => rfl
      | accepted =>
        exact pure_ack_congr (toHybridState_setVerifier (κ := κ) sρ sender
          (st := .verified idA idB) hD (by simp [verifierInBounds, hA, hB])) sσ
      | rejected =>
        exact pure_ack_congr (toHybridState_setVerifier (κ := κ) sρ sender
          (st := .aborted) hD rfl) sσ
    · simp [ProbOracleComp.runWith_pure]

private theorem step_net {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComAndNetQ) (sρ : ComAndHybridWordState) (sσ : HCom2State)
    (hinv : SentinelFree (extCap cap κ) sσ) :
    (wordStep cap κ C (.inr (.inr (.inl nq))) (sρ, sσ)).map (Prod.map id (repPair cap κ)) =
      realStep cap κ C (.inr (.inr (.inl nq))) (toHybridState (cap κ) κ sρ, sσ) := by
  cases nq with
  | sendChallenge sender idA idB idD =>
    exact step_net_sendChallenge sender idA idB idD sρ sσ hinv
  | deliverChallenge sender idD es =>
    exact step_net_deliverChallenge sender idD es sρ sσ
  | finishVerify sender idD =>
    exact step_net_finishVerify sender idD sρ sσ hinv
  | readProof sender idD =>
    refine (map_wordStep_net _ sρ sσ).trans (Eq.trans ?_
      (closeEval_real_readProof sender idD (toHybridState (cap κ) κ sρ) sσ).symm)
    by_cases hm : sender ∈ C <;> simp [netHandleWord, hm, ProbOracleComp.runWith_pure,
      show (toHybridState (cap κ) κ sρ).proverProof = sρ.proverAt (cap κ) from rfl]

private theorem closeEval_corrupt_inl_mem (C : Finset (Fin 2))
    (M : Machine OracleSpec.empty (protocolSpec 2 HComAndInput HComAndOutput
      ComAndFullNetQ ComAndFullNetR)) {i : Fin 2} (hi : i ∈ C) (x : HComAndInput)
    (st : M.State) :
    Machine.closeEval (((corruptRouter C M).handle (.inl (i, x))).run st) =
      PMF.pure (none, st) := by
  rw [corruptRouter_handle_inl_of_mem C M hi]
  exact Machine.closeEval_pure (none, st)

private theorem wordMid_step_and_keep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : FullQ) (st : ComAndHybridWordState × HCom2State)
    (hinv : SentinelFree (extCap cap κ) st.2) :
    ((wordStep cap κ C q st).map (Prod.map id (repPair cap κ)) =
      realStep cap κ C q (repPair cap κ st)) ∧
    ∀ y ∈ (wordStep cap κ C q st).support, SentinelFree (extCap cap κ) y.2.2 := by
  rcases st with ⟨sρ, sσ⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (nq | subQ)⟩
  · by_cases hi : i ∈ C
    · have hW : wordStep cap κ C (.inl (i, x)) (sρ, sσ) = PMF.pure (none, (sρ, sσ)) :=
        closeEval_corrupt_inl_mem C (wordMid cap κ C) hi x (sρ, sσ)
      have hR : realStep cap κ C (.inl (i, x)) (repPair cap κ (sρ, sσ)) =
          PMF.pure (none, repPair cap κ (sρ, sσ)) :=
        closeEval_corrupt_inl_mem C (comAndProtocol cap κ C) hi x (repPair cap κ (sρ, sσ))
      rw [hW, hR]
      exact ⟨by simp, fun _ hy => (PMF.mem_support_pure_iff _ _).mp hy ▸ hinv⟩
    · refine ⟨step_party_honest hi x sρ sσ, fun y hy => ?_⟩
      rw [wordStep_inl hi, PMF.mem_support_map_iff] at hy
      obtain ⟨⟨⟨r, sρ'⟩, sσ'⟩, hz, rfl⟩ := hy
      exact sentinelFree_runWith (y := ((r, sρ'), sσ')) _ hinv hz
  · have hW : wordStep cap κ C (.inr (.inl (i, x))) (sρ, sσ) = PMF.pure (.inl none, (sρ, sσ)) :=
      closeEval_corruptRouter_compose_routed_party (comAndHybridWord cap)
        (fHCom2 (extCap cap)).toProtocol κ C i x sρ sσ
        (fun hi => by simp [comAndHybridWord, partyHandleWord, StateT.run, hi])
    have hR : realStep cap κ C (.inr (.inl (i, x))) (repPair cap κ (sρ, sσ)) =
        PMF.pure (.inl none, repPair cap κ (sρ, sσ)) :=
      closeEval_corruptRouter_compose_routed_party (comAndHybrid cap)
        (fHCom2 (extCap cap)).toProtocol κ C i x (toHybridState (cap κ) κ sρ) sσ
        (fun hi => comAndHybrid_handle_corruptParty cap κ C hi x _)
    rw [hW, hR]
    exact ⟨by simp, fun _ hy => (PMF.mem_support_pure_iff _ _).mp hy ▸ hinv⟩
  · refine ⟨step_net nq sρ sσ hinv, fun y hy => ?_⟩
    rw [wordStep_net, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨⟨r, sρ'⟩, sσ'⟩, hz, rfl⟩ := hy
    exact sentinelFree_runWith (y := ((r, sρ'), sσ')) _ hinv hz
  · let res := routedPure C HCom2State.stepInput HCom2State.stepBackdoor subQ sσ
    have hW : wordStep cap κ C (.inr (.inr (.inr subQ))) (sρ, sσ) =
        PMF.pure (.inr (.inr res.1), (sρ, res.2)) :=
      closeEval_corruptRouter_compose_subNet_routedPure (comAndHybridWord cap)
        (fHCom2 (extCap cap)) κ C HCom2State.stepInput HCom2State.stepBackdoor
        (fun _ _ _ => rfl) (fun _ _ => rfl) subQ sρ sσ
    have hR : realStep cap κ C (.inr (.inr (.inr subQ))) (repPair cap κ (sρ, sσ)) =
        PMF.pure (.inr (.inr res.1), (toHybridState (cap κ) κ sρ, res.2)) :=
      closeEval_comAndProtocol_subNet cap κ C subQ (toHybridState (cap κ) κ sρ, sσ)
    rw [hW, hR]
    refine ⟨by simp [repPair], fun _ hy => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    rcases subQ with ⟨i, x⟩ | bq
    · dsimp only [res, routedPure, routeNet]
      split_ifs
      · exact sentinelFree_stepInput hinv i x
      · exact hinv
    · exact sentinelFree_stepBackdoor hinv bq

end Equiv

/-- Exact UC execution equivalence between `comAndWordProtocol cap` and `comAndProtocol cap` for
every capacity schedule `cap`, adversary `A`, static corruption set `C : Finset (Fin 2)`,
environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_comAndWordProtocol_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (comAndWordProtocol cap) A C Z κ z).eval =
      (exec (comAndProtocol cap) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (comAndWordProtocol cap), exec_eq_exec_dummy (comAndProtocol cap)]
  have hsub : (exec (comAndWordProtocol cap) (dummyAdversary 2 _ _) C
        (absorbAdversary C A Z) κ z).eval =
      (exec (wordMid cap) (dummyAdversary 2 _ _) C (absorbAdversary C A Z) κ z).eval := by
    unfold comAndWordProtocol wordMid
    rw [exec_compose_dummy, eval_exec_fHCom2Word_eq, ← exec_compose_dummy]
  rw [hsub, exec_dummyAdversary, exec_dummyAdversary]
  let w0 : ComAndHybridWordState × HCom2State := ({}, HCom2State.init (extCap cap κ))
  have hinitW : ((corruptRouter C (wordMid cap κ C)).init.eval :
      PMF (ComAndHybridWordState × HCom2State)) = PMF.pure w0 := by
    simp only [w0, corruptRouter, wordMid, compose, Machine.comp, comAndHybridWord, fHCom2,
      IdealFunctionality.toProtocol, hybridWrap, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
  let kern : ComAndHybridWordState × HCom2State → PMF (ComAndHybridState × HCom2State) :=
    fun st => PMF.pure (repPair cap κ st)
  refine (Machine.eval_run_eq_of_kernel (corruptRouter C (comAndProtocol cap κ C))
    (corruptRouter C (wordMid cap κ C)) (fun st => SentinelFree (extCap cap κ) st.2)
    kern (fun q st hinv => ?_)
    (fun q st hinv => (wordMid_step_and_keep cap κ C q st hinv).2)
    ?_ ?_ (absorbAdversary C A Z κ z)).symm
  · refine (PMF.pure_bind (repPair cap κ st) (realStep cap κ C q)).trans ?_
    refine (wordMid_step_and_keep cap κ C q st hinv).1.symm.trans ?_
    exact congrArg (PMF.bind (wordStep cap κ C q st))
      (funext fun y => (PMF.pure_map (fun s₁ => (y.1, s₁)) (repPair cap κ y.2)).symm)
  · refine (realMachine_init_eval cap κ C).trans ?_
    refine Eq.trans ?_ (congrArg (fun p => p.bind kern) hinitW).symm
    refine Eq.trans ?_ (PMF.pure_bind w0 kern).symm
    simp only [kern, w0, repPair, toHybridState_init]
    rfl
  · intro st hst
    have hst' : (st : ComAndHybridWordState × HCom2State) ∈ (PMF.pure w0).support := by
      rwa [← hinitW]
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'
    exact fun _ => ⟨rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC

end
