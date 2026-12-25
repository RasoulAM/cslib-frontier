/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.MultiOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulReal
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.SuppCases

/-!
# Association-List Word State and UC Equivalence for `hComMulWordProtocol`

Defines the isolated prepend-only association-list party states `MulP0WordState` and
`MulP1WordState`, the combined state `HComMulHybridWordState`, the heterogeneous two-session
word-state hybrid protocol `hComMulHybridWord cap`, the word-state ideal subroutine family
`hComMulWordIdealSubs cap` (`fHComAndWord (mulExtCap cap)` on session `0`, `fMulOTWord mulOTLen` on
session `1`), and the composed protocol
`hComMulWordProtocol cap := composeHetFamily (hComMulHybridWord cap) (hComMulWordIdealSubs cap)`
(#1212), together with exact UC execution equivalence against `hComMulHybrid` and
`hComMulProtocol`.

All six subroutine query loops (`commitListLoop`, `pollCommitsLoop`, `openCheckPairLoop`,
`checkRecvLoop`, `openB2Loop`, `verifyB2Loop`), `qHComAnd`, `qOT`, `unifBool`, `uniformBits`,
`allNat`, and `xorRange` are reused directly from `AuthGMWFromHComAnd.HComMulProtocol` and
`AuthGMWFromHComAnd.HComMulLayout`, and `lookupMulReq` / `lookupMulReq_inBounds` are reused from
`AuthGMWFromHComAnd.MulOTWord`.

## Off-invariant request sanitization (`lookupMulReq`)

Because downstream strict-PPT state-growth certificates quantify over all decoded states (including
unreachable ones), network handlers read stored multiplication requests through `lookupMulReq c`,
filtering `List.lookup` by `MulSpec.inBounds c`. This guarantees every stored slot index `sp.idA`,
`sp.idB`, `sp.idU`, `sp.idV` read during a network step is strictly below `c = cap κ` (avoiding
prepaid framing credits and bounding both state growth and subroutine request cost independently of
reply-bound parameters). On reachable states, the internal invariant `HComMulHybridWordState.WF`
holds because only `reqMul` prepends to `req` after checking `sp.inBounds c`, so `lookupMulReq`
agrees identically with `List.lookup`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MulP0WordState`, `MulP1WordState`, `HComMulHybridWordState`:
  prepend-only association-list states mirroring `MulP0State`, `MulP1State`, and
  `HComMulHybridState`.
* `Cslib.Crypto.Protocols.UC.p0XorUWord`, `p1XorCWord`, `p1XorVWord`:
  XOR-accumulation helpers for `MulP0WordState` and `MulP1WordState`.
* `Cslib.Crypto.Protocols.UC.hComMulPartyHandleWord`, `hComMulNetP0Word`, `hComMulNetP1Word`,
  `hComMulNetHandleWord`: isolated word-state party and outer-network handlers (with per-branch
  helpers `mulNet*Word`).
* `Cslib.Crypto.Protocols.UC.hComMulHybridWord`, `hComMulWordIdealSubs`, `hComMulWordProtocol`:
  word-state hybrid protocol, ideal subroutine family, and composed protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_composeHetFamily_hComMulHybridWord_eq`: exact UC execution
  equivalence when replacing `hComMulHybrid cap` by `hComMulHybridWord cap` over any subroutine
  family `σ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComMulWordProtocol_eq`: exact UC execution equivalence
  between `hComMulWordProtocol cap` and `hComMulProtocol cap`.

## Scope and guarantees

All definitions and theorems operate in this library's two-party, static-corruption, pull-based UC
model (`UC.Execution`, `UC.HetMultiSession`). This module covers the word-state hybrid definition,
composed protocol, and exact UC execution equivalence against `hComMulHybrid` and
`hComMulProtocol`; uniform strict-PPT certificates for `hComMulHybridWord`,
`hComMulWordIdealSubs`, and `hComMulWordProtocol` follow in downstream strict-PPT modules under
#1212. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString
open Cslib.ForMathlib.List
  (lookup_cons_eq_functionUpdate contains_cons_eq_functionUpdate
    lookup_pair_cons_eq_functionUpdate contains_pair_cons_eq_functionUpdate)

/-! ### Association-list party states and lookup helpers -/

/-- Prepend-only association-list state of honest party `0`, mirroring `MulP0State`. -/
structure MulP0WordState : Type where
  /-- Committed user bits (`< cap κ`), updated on `.commit` and `commitU`. -/
  bits : List (ℕ × Bool) := []
  /-- Write-once multiplication requests indexed by `mId`. -/
  req : List (ℕ × MulSpec) := []
  /-- Shared random mask `R` committed at `slotR` for `mId`. -/
  rBit : List (ℕ × Bool) := []
  /-- Per-session OT randomness `(rMasks, uMasks)` indexed by `(mId, j)`. -/
  otData : List ((ℕ × ℕ) × (List Bool × List Bool)) := []
  /-- Pairs `(mId, j)` for which party `0` responded to Sub-check 1. -/
  chal1Done : List (ℕ × ℕ) := []
  /-- Party `0`'s Sub-check 2 challenge vectors indexed by `(mId, j)`. -/
  chal2 : List ((ℕ × ℕ) × List Bool) := []
  /-- Sub-check 2 verification outcomes indexed by `(mId, j)`. -/
  sessOk : List ((ℕ × ℕ) × Bool) := []
  /-- Opened Beaver masks `d = a ^^ R` indexed by `mId`. -/
  beaverD : List (ℕ × Bool) := []
  /-- Committed Beaver output shares `u` indexed by `mId`. -/
  beaverU : List (ℕ × Bool) := []
  /-- Final delivered output shares `u` indexed by `mId`. -/
  outShare : List (ℕ × Bool) := []
  /-- Aborted multiplication session indices for party `0`. -/
  aborted : List ℕ := []
  deriving DecidableEq, Repr

/-- Prepend-only association-list state of honest party `1`, mirroring `MulP1State`. -/
structure MulP1WordState : Type where
  /-- Committed user bits (`< cap κ`), updated on `.commit` and `commitV`. -/
  bits : List (ℕ × Bool) := []
  /-- Write-once multiplication requests indexed by `mId`. -/
  req : List (ℕ × MulSpec) := []
  /-- Uniform choice bits `c^{(j)}` indexed by `(mId, j)`. -/
  choice : List ((ℕ × ℕ) × Bool) := []
  /-- Received OT output vectors indexed by `(mId, j)`. -/
  recvV : List ((ℕ × ℕ) × List Bool) := []
  /-- Pairs `(mId, j)` for which party `1` verified party `0`'s commitments. -/
  ready0 : List (ℕ × ℕ) := []
  /-- Party `1`'s Sub-check 1 challenge vectors indexed by `(mId, j)`. -/
  chal1 : List ((ℕ × ℕ) × List Bool) := []
  /-- Sub-check 1 verification outcomes indexed by `(mId, j)`. -/
  check1Ok : List ((ℕ × ℕ) × Bool) := []
  /-- Sub-check 2 verification outcomes indexed by `(mId, j)`. -/
  check2Ok : List ((ℕ × ℕ) × Bool) := []
  /-- Opened Beaver masks `e = b ^^ C` indexed by `mId`. -/
  beaverE : List (ℕ × Bool) := []
  /-- Committed Beaver output shares `v` indexed by `mId`. -/
  beaverV : List (ℕ × Bool) := []
  /-- Final delivered output shares `v` indexed by `mId`. -/
  outShare : List (ℕ × Bool) := []
  /-- Aborted multiplication session indices for party `1`. -/
  aborted : List ℕ := []
  deriving DecidableEq, Repr

/-- Combined word state of `hComMulHybridWord`, pairing isolated party-`0` and party-`1` states. -/
structure HComMulHybridWordState : Type where
  /-- Local word state of party `0`. -/
  p0 : MulP0WordState := {}
  /-- Local word state of party `1`. -/
  p1 : MulP1WordState := {}
  deriving DecidableEq, Repr

/-- XOR of party `0`'s `u_0^{(j)}` masks across `j < K` on `MulP0WordState`. -/
@[expose] def p0XorUWord (p0 : MulP0WordState) (mId K : ℕ) : Bool :=
  xorRange (fun j => ((p0.otData.lookup (mId, j)).map fun p => p.2.getD 0 false).getD false) K

/-- XOR of party `1`'s choice bits `c^{(j)}` across `j < K` on `MulP1WordState`. -/
@[expose] def p1XorCWord (p1 : MulP1WordState) (mId K : ℕ) : Bool :=
  xorRange (fun j => (p1.choice.lookup (mId, j)).getD false) K

/-- XOR of party `1`'s received bits `v_0^{(j)}` across `j < K` on `MulP1WordState`. -/
@[expose] def p1XorVWord (p1 : MulP1WordState) (mId K : ℕ) : Bool :=
  xorRange (fun j => ((p1.recvV.lookup (mId, j)).map fun vs => vs.getD 0 false).getD false) K

/-! ### Word-state party and outer-network handlers -/

/-- Party-port handler of `hComMulHybridWord` (isolated to party `i`). -/
@[expose] def hComMulPartyHandleWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComMulInput)
    (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (Option HComMulOutput × HComMulHybridWordState) :=
  if i ∈ C then pure (none, s)
  else match x with
    | .commit id b =>
      let cur := if i = 0 then s.p0.bits.lookup id else s.p1.bits.lookup id
      if id < c && cur.isNone then do
        let _ ← qHComAnd i (.commit id b)
        if i = 0 then
          return (none, { s with p0 := { s.p0 with bits := (id, b) :: s.p0.bits } })
        else
          return (none, { s with p1 := { s.p1 with bits := (id, b) :: s.p1.bits } })
      else pure (none, s)
    | .openLin ids =>
      let bits := if i = 0 then s.p0.bits else s.p1.bits
      if ids.all (fun id => id < c && (bits.lookup id).isSome) then do
        let _ ← qHComAnd i (.openLin ids)
        return (none, s)
      else pure (none, s)
    | .queryCommit id =>
      if id < c then do
        let out ← qHComAnd i (.queryCommit id)
        return (out.map HComAndOutput.toMul, s)
      else pure (none, s)
    | .queryOpen ids =>
      if ids.all (· < c) then do
        let out ← qHComAnd i (.queryOpen ids)
        return (out.map HComAndOutput.toMul, s)
      else pure (none, s)
    | .proveAnd idA idB idD =>
      let bits := if i = 0 then s.p0.bits else s.p1.bits
      if idA < c && idB < c && idD < c &&
          (bits.lookup idA).isSome && (bits.lookup idB).isSome && (bits.lookup idD).isSome then do
        let _ ← qHComAnd i (.proveAnd idA idB idD)
        return (none, s)
      else pure (none, s)
    | .queryAnd idA idB idD =>
      if idA < c && idB < c && idD < c then do
        let out ← qHComAnd i (.queryAnd idA idB idD)
        return (out.map HComAndOutput.toMul, s)
      else pure (none, s)
    | .reqMul mId sp =>
      if mId < c && sp.inBounds c then
        if i = 0 then
          if (s.p0.req.lookup mId).isNone then
            pure (none, { s with p0 := { s.p0 with req := (mId, sp) :: s.p0.req } })
          else pure (none, s)
        else
          if (s.p1.req.lookup mId).isNone then
            pure (none, { s with p1 := { s.p1 with req := (mId, sp) :: s.p1.req } })
          else pure (none, s)
      else pure (none, s)
    | .queryMul mId =>
      if mId < c then
        if i = 0 then
          match s.p0.outShare.lookup mId with
          | some u => pure (some (.mulShare mId u), s)
          | none => pure (if s.p0.aborted.contains mId then some .aborted else none, s)
        else
          match s.p1.outShare.lookup mId with
          | some v => pure (some (.mulShare mId v), s)
          | none => pure (if s.p1.aborted.contains mId then some .aborted else none, s)
      else pure (none, s)

/-- Honest party-`0` `initR` step on `HComMulHybridWordState`. -/
@[expose] def mulNetInitRWord (c κ mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  if mId < c && (lookupMulReq c s.p0.req mId).isSome && (s.p0.rBit.lookup mId).isNone &&
      !s.p0.aborted.contains mId then do
    let R ← ProbOracleComp.sample unifBool
    let _ ← qHComAnd 0 (.commit (slotR c κ mId) R)
    return (.ack, { s with p0 := { s.p0 with rBit := (mId, R) :: s.p0.rBit } })
  else pure (.ack, s)

/-- Honest party-`0` `startOT0` step on `HComMulHybridWordState`. -/
@[expose] def mulNetStartOT0Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if mId < c && j < K && (s.p0.otData.lookup (mId, j)).isNone && !s.p0.aborted.contains mId then
    match lookupMulReq c s.p0.req mId, s.p0.rBit.lookup mId with
    | some sp, some R => do
      let rMasks ← ProbOracleComp.sample (uniformBits (2 * K))
      let uMasks ← ProbOracleComp.sample (uniformBits L)
      commitListLoop 0 (slotMaskR c κ mId j) rMasks (2 * K)
      commitListLoop 0 (slotMaskU c κ mId j) uMasks L
      let m1 := List.zipWith (· ^^ ·) uMasks (R :: rMasks)
      let _ ← qOT 0 ⟨sp, mId, j⟩ (.send ⟨uMasks, m1⟩)
      return (.ack, { s with p0 := { s.p0 with
        otData := ((mId, j), (rMasks, uMasks)) :: s.p0.otData } })
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`0` `respondChal1` step on `HComMulHybridWordState`. -/
@[expose] def mulNetRespondChal1Word (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && j < K && (s.p0.otData.lookup (mId, j)).isSome &&
      !s.p0.chal1Done.contains (mId, j) && es.length = K && !s.p0.aborted.contains mId then do
    openCheckPairLoop (linY1 c κ mId j) (linA1 c κ mId j) es K
    return (.ack, { s with p0 := { s.p0 with chal1Done := (mId, j) :: s.p0.chal1Done } })
  else pure (.ack, s)

/-- Honest party-`0` `sendChal2` step on `HComMulHybridWordState`. -/
@[expose] def mulNetSendChal2Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if mId < c && j < K && !s.p0.aborted.contains mId then
    match s.p0.chal2.lookup (mId, j) with
    | some es => pure (.challenge (some es), s)
    | none =>
      if (s.p0.otData.lookup (mId, j)).isSome then do
        let oc ← qHComAnd 0 (.queryCommit (slotChoiceC c κ mId j))
        let ov ← pollCommitsLoop 0 (slotRecvV c κ mId j) L
        if oc == some (.committed (slotChoiceC c κ mId j)) && ov then do
          let es ← ProbOracleComp.sample (uniformBits K)
          openCheckPairLoop (linY2 c κ mId j) (linA2 c κ mId j) es K
          return (.challenge (some es),
            { s with p0 := { s.p0 with chal2 := ((mId, j), es) :: s.p0.chal2 } })
        else return (.challenge none, s)
      else pure (.challenge none, s)
  else pure (.challenge none, s)

/-- Honest party-`0` `verifyChal2` step on `HComMulHybridWordState`. -/
@[expose] def mulNetVerifyChal2Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && j < K && (s.p0.sessOk.lookup (mId, j)).isNone && !s.p0.aborted.contains mId then
    match s.p0.rBit.lookup mId, s.p0.otData.lookup (mId, j), s.p0.chal2.lookup (mId, j) with
    | some R, some (rMasks, uMasks), some es => do
      match ← verifyB2Loop c κ mId j R rMasks uMasks es K with
      | .waiting => return (.ack, s)
      | .passed _ =>
        return (.ack, { s with p0 := { s.p0 with sessOk := ((mId, j), true) :: s.p0.sessOk } })
      | .failed =>
        return (.ack, { s with p0 := { s.p0 with
          sessOk := ((mId, j), false) :: s.p0.sessOk
          aborted := mId :: s.p0.aborted } })
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`0` `openD` step on `HComMulHybridWordState`. -/
@[expose] def mulNetOpenDWord (c κ mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && (s.p0.beaverD.lookup mId).isNone && !s.p0.aborted.contains mId &&
      allNat (fun j => s.p0.sessOk.lookup (mId, j) == some true) K then
    match lookupMulReq c s.p0.req mId, s.p0.rBit.lookup mId with
    | some sp, some R =>
      match s.p0.bits.lookup sp.idA with
      | some a => do
        let _ ← qHComAnd 0 (.openLin (linD c κ mId sp.idA))
        return (.ack, { s with p0 := { s.p0 with beaverD := (mId, a ^^ R) :: s.p0.beaverD } })
      | none => pure (.ack, s)
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`0` `commitU` step on `HComMulHybridWordState`. -/
@[expose] def mulNetCommitUWord (c κ mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && (s.p0.beaverU.lookup mId).isNone && !s.p0.aborted.contains mId then
    match lookupMulReq c s.p0.req mId, s.p0.rBit.lookup mId, s.p0.beaverD.lookup mId with
    | some sp, some R, some d =>
      if (s.p0.bits.lookup sp.idU).isNone then do
        let oe ← qHComAnd 0 (.queryOpen (linE c κ mId sp.idB))
        match oe with
        | some (.openedLin _ e) =>
          let u := ((p0XorUWord s.p0 mId K ^^ (e && R)) ^^ (d && e))
          let _ ← qHComAnd 0 (.commit sp.idU u)
          let _ ← qHComAnd 0 (.openLin (linCheckU c κ mId sp.idU e))
          return (.ack, { s with p0 := { s.p0 with
            bits := (sp.idU, u) :: s.p0.bits
            beaverU := (mId, u) :: s.p0.beaverU } })
        | some .aborted =>
          return (.ack, { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } })
        | _ => return (.ack, s)
      else pure (.ack, s)
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`0` `finish0` step on `HComMulHybridWordState`. -/
@[expose] def mulNetFinish0Word (c κ mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  if mId < c && (s.p0.outShare.lookup mId).isNone && !s.p0.aborted.contains mId then
    match lookupMulReq c s.p0.req mId, s.p0.beaverD.lookup mId, s.p0.beaverU.lookup mId with
    | some sp, some d, some u => do
      let ov ← qHComAnd 0 (.queryOpen (linCheckV c κ mId sp.idV d))
      match ov with
      | some (.openedLin _ false) =>
        return (.ack, { s with p0 := { s.p0 with outShare := (mId, u) :: s.p0.outShare } })
      | some (.openedLin _ true) | some .aborted =>
        return (.ack, { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } })
      | _ => return (.ack, s)
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`0` `abortParty` step on `HComMulHybridWordState`. -/
@[expose] def mulNetAbort0Word (c mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  if mId < c && (s.p0.outShare.lookup mId).isNone then
    if (s.p0.req.lookup mId).isSome then
      pure (.ack, { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } })
    else pure (.ack, s)
  else pure (.ack, s)

/-- Party-`0` outer network handler on `HComMulHybridWordState`. -/
@[expose] def hComMulNetP0Word (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  if (0 : Fin 2) ∈ C then
    match q with
    | .sendChal2 _ _ => pure (.challenge none, s)
    | _ => pure (.ack, s)
  else match q with
    | .initR mId => mulNetInitRWord c κ mId s
    | .startOT0 mId j => mulNetStartOT0Word c κ mId j s
    | .respondChal1 mId j es => mulNetRespondChal1Word c κ mId j es s
    | .sendChal2 mId j => mulNetSendChal2Word c κ mId j s
    | .verifyChal2 mId j => mulNetVerifyChal2Word c κ mId j s
    | .openD mId => mulNetOpenDWord c κ mId s
    | .commitU mId => mulNetCommitUWord c κ mId s
    | .finish0 mId => mulNetFinish0Word c κ mId s
    | .abortParty mId _ => mulNetAbort0Word c mId s
    | _ => pure (.ack, s)

/-- Honest party-`1` `startOT1` step on `HComMulHybridWordState`. -/
@[expose] def mulNetStartOT1Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && j < K && (s.p1.choice.lookup (mId, j)).isNone && !s.p1.aborted.contains mId then
    match lookupMulReq c s.p1.req mId with
    | some sp => do
      let ch ← ProbOracleComp.sample unifBool
      let _ ← qOT 1 ⟨sp, mId, j⟩ (.choose ch)
      return (.ack, { s with p1 := { s.p1 with choice := ((mId, j), ch) :: s.p1.choice } })
    | none => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `commitOT1` step on `HComMulHybridWordState`. -/
@[expose] def mulNetCommitOT1Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if mId < c && j < K && (s.p1.recvV.lookup (mId, j)).isNone && !s.p1.aborted.contains mId then
    match lookupMulReq c s.p1.req mId, s.p1.choice.lookup (mId, j) with
    | some sp, some ch => do
      let out ← qOT 1 ⟨sp, mId, j⟩ .query
      match out with
      | some (.delivered vs) =>
        if vs.length = L then do
          let _ ← qHComAnd 1 (.commit (slotChoiceC c κ mId j) ch)
          commitListLoop 1 (slotRecvV c κ mId j) vs L
          return (.ack, { s with p1 := { s.p1 with recvV := ((mId, j), vs) :: s.p1.recvV } })
        else return (.ack, s)
      | some .aborted =>
        return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
      | none => return (.ack, s)
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `check0Com` step on `HComMulHybridWordState`. -/
@[expose] def mulNetCheck0ComWord (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if mId < c && j < K && (s.p1.recvV.lookup (mId, j)).isSome && !s.p1.ready0.contains (mId, j) &&
      !s.p1.aborted.contains mId then do
    let oR ← qHComAnd 1 (.queryCommit (slotR c κ mId))
    let okR ← pollCommitsLoop 1 (slotMaskR c κ mId j) (2 * K)
    let okU ← pollCommitsLoop 1 (slotMaskU c κ mId j) L
    if oR == some (.committed (slotR c κ mId)) && okR && okU then
      return (.ack, { s with p1 := { s.p1 with ready0 := (mId, j) :: s.p1.ready0 } })
    else return (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `sendChal1` step on `HComMulHybridWordState`. -/
@[expose] def mulNetSendChal1Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && j < K && !s.p1.aborted.contains mId then
    match s.p1.chal1.lookup (mId, j) with
    | some es => pure (.challenge (some es), s)
    | none =>
      if allNat (fun j' => s.p1.ready0.contains (mId, j')) K then do
        let es ← ProbOracleComp.sample (uniformBits K)
        return (.challenge (some es),
          { s with p1 := { s.p1 with chal1 := ((mId, j), es) :: s.p1.chal1 } })
      else pure (.challenge none, s)
  else pure (.challenge none, s)

/-- Honest party-`1` `verifyChal1` step on `HComMulHybridWordState`. -/
@[expose] def mulNetVerifyChal1Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && j < K && (s.p1.check1Ok.lookup (mId, j)).isNone && !s.p1.aborted.contains mId then
    match s.p1.choice.lookup (mId, j), s.p1.recvV.lookup (mId, j), s.p1.chal1.lookup (mId, j) with
    | some ch, some vs, some es => do
      match ← checkRecvLoop (linY1 c κ mId j) (linA1 c κ mId j) 0 es vs ch K with
      | .waiting => return (.ack, s)
      | .passed _ =>
        return (.ack, { s with p1 := { s.p1 with check1Ok := ((mId, j), true) :: s.p1.check1Ok } })
      | .failed =>
        return (.ack, { s with p1 := { s.p1 with
          check1Ok := ((mId, j), false) :: s.p1.check1Ok
          aborted := mId :: s.p1.aborted } })
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `respondChal2` step on `HComMulHybridWordState`. -/
@[expose] def mulNetRespondChal2Word (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && j < K && s.p1.check1Ok.lookup (mId, j) == some true &&
      (s.p1.check2Ok.lookup (mId, j)).isNone && es.length = K && !s.p1.aborted.contains mId then
    match s.p1.choice.lookup (mId, j), s.p1.recvV.lookup (mId, j) with
    | some ch, some vs => do
      match ← checkRecvLoop (linY2 c κ mId j) (linA2 c κ mId j) K es vs ch K with
      | .waiting => return (.ack, s)
      | .passed ys => do
        openB2Loop c κ mId j es ys K
        return (.ack, { s with p1 := { s.p1 with check2Ok := ((mId, j), true) :: s.p1.check2Ok } })
      | .failed =>
        return (.ack, { s with p1 := { s.p1 with
          check2Ok := ((mId, j), false) :: s.p1.check2Ok
          aborted := mId :: s.p1.aborted } })
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `openE` step on `HComMulHybridWordState`. -/
@[expose] def mulNetOpenEWord (c κ mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && (s.p1.beaverE.lookup mId).isNone && !s.p1.aborted.contains mId &&
      allNat (fun j => s.p1.check2Ok.lookup (mId, j) == some true) K then
    match lookupMulReq c s.p1.req mId with
    | some sp =>
      match s.p1.bits.lookup sp.idB with
      | some b => do
        let _ ← qHComAnd 1 (.openLin (linE c κ mId sp.idB))
        return (.ack, { s with p1 := { s.p1 with
          beaverE := (mId, b ^^ p1XorCWord s.p1 mId K) :: s.p1.beaverE } })
      | none => pure (.ack, s)
    | none => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `commitV` step on `HComMulHybridWordState`. -/
@[expose] def mulNetCommitVWord (c κ mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  let K := mulCheckReps κ
  if mId < c && (s.p1.beaverV.lookup mId).isNone && !s.p1.aborted.contains mId then
    match lookupMulReq c s.p1.req mId, s.p1.beaverE.lookup mId with
    | some sp, some _ =>
      if (s.p1.bits.lookup sp.idV).isNone then do
        let od ← qHComAnd 1 (.queryOpen (linD c κ mId sp.idA))
        match od with
        | some (.openedLin _ d) =>
          let v := p1XorVWord s.p1 mId K ^^ (d && p1XorCWord s.p1 mId K)
          let _ ← qHComAnd 1 (.commit sp.idV v)
          let _ ← qHComAnd 1 (.openLin (linCheckV c κ mId sp.idV d))
          return (.ack, { s with p1 := { s.p1 with
            bits := (sp.idV, v) :: s.p1.bits
            beaverV := (mId, v) :: s.p1.beaverV } })
        | some .aborted =>
          return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
        | _ => return (.ack, s)
      else pure (.ack, s)
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `finish1` step on `HComMulHybridWordState`. -/
@[expose] def mulNetFinish1Word (c κ mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  if mId < c && (s.p1.outShare.lookup mId).isNone && !s.p1.aborted.contains mId then
    match lookupMulReq c s.p1.req mId, s.p1.beaverE.lookup mId, s.p1.beaverV.lookup mId with
    | some sp, some e, some v => do
      let od ← qHComAnd 1 (.queryOpen (linD c κ mId sp.idA))
      let ou ← qHComAnd 1 (.queryOpen (linCheckU c κ mId sp.idU e))
      match od, ou with
      | some (.openedLin _ d), some (.openedLin _ w) =>
        if w == (d && e) then
          return (.ack, { s with p1 := { s.p1 with outShare := (mId, v) :: s.p1.outShare } })
        else
          return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
      | some .aborted, _ | _, some .aborted =>
        return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
      | _, _ => return (.ack, s)
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Honest party-`1` `abortParty` step on `HComMulHybridWordState`. -/
@[expose] def mulNetAbort1Word (c mId : ℕ) (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  if mId < c && (s.p1.outShare.lookup mId).isNone then
    if (s.p1.req.lookup mId).isSome then
      pure (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
    else pure (.ack, s)
  else pure (.ack, s)

/-- Party-`1` outer network handler on `HComMulHybridWordState`. -/
@[expose] def hComMulNetP1Word (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  if (1 : Fin 2) ∈ C then
    match q with
    | .sendChal1 _ _ => pure (.challenge none, s)
    | _ => pure (.ack, s)
  else match q with
    | .startOT1 mId j => mulNetStartOT1Word c κ mId j s
    | .commitOT1 mId j => mulNetCommitOT1Word c κ mId j s
    | .check0Com mId j => mulNetCheck0ComWord c κ mId j s
    | .sendChal1 mId j => mulNetSendChal1Word c κ mId j s
    | .verifyChal1 mId j => mulNetVerifyChal1Word c κ mId j s
    | .respondChal2 mId j es => mulNetRespondChal2Word c κ mId j es s
    | .openE mId => mulNetOpenEWord c κ mId s
    | .commitV mId => mulNetCommitVWord c κ mId s
    | .finish1 mId => mulNetFinish1Word c κ mId s
    | .abortParty mId _ => mulNetAbort1Word c mId s
    | _ => pure (.ack, s)

/-- Outer network dispatch of `hComMulHybridWord`, routing every `MulNetQ` to its owning party. -/
@[expose] def hComMulNetHandleWord (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) :=
  match q with
  | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ | .sendChal2 _ _ | .verifyChal2 _ _
  | .openD _ | .commitU _ | .finish0 _ | .abortParty _ 0 =>
    hComMulNetP0Word c κ C q s
  | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ | .sendChal1 _ _ | .verifyChal1 _ _
  | .respondChal2 _ _ _ | .openE _ | .commitV _ | .finish1 _ | .abortParty _ 1 =>
    hComMulNetP1Word c κ C q s

/-- Association-list word-state counterpart of `hComMulHybrid cap`. -/
@[expose] def hComMulHybridWord (cap : ℕ → ℕ) :
    HetMultiHybridProtocol 2 2 HComMulInput HComMulOutput MulNetQ MulNetR
      HComMulSubIn HComMulSubOut :=
  fun κ C =>
    { State := HComMulHybridWordState
      init := pure {}
      handle
        | .inl (i, x) => hComMulPartyHandleWord (cap κ) C i x
        | .inr q => hComMulNetHandleWord (cap κ) κ C q }

/-- Word-state ideal subroutine protocols instantiated by `hComMulWordProtocol cap`:
`fHComAndWord (mulExtCap cap)` on session `0` and `fMulOTWord mulOTLen` on session `1`. -/
@[expose] def hComMulWordIdealSubs (cap : ℕ → ℕ) :
    (j : Fin 2) → Protocol 2 (HComMulSubIn j) (HComMulSubOut j)
      (HComMulIdealNQ j) (HComMulIdealNR j)
  | 0 => (fHComAndWord (mulExtCap cap)).toProtocol
  | 1 => (fMulOTWord mulOTLen).toProtocol

/-- Composed `(fHComAndWord, fMulOTWord)`-hybrid word-state protocol matching
`hComMulProtocol cap`. -/
abbrev hComMulWordProtocol (cap : ℕ → ℕ) :=
  composeHetFamily (hComMulHybridWord cap) (hComMulWordIdealSubs cap)

/-! ### Simulation map, reachable request invariant, and step equivalence -/

private def MulP0WordState.toState (p : MulP0WordState) : MulP0State where
  bits id := p.bits.lookup id
  req m := p.req.lookup m
  rBit m := p.rBit.lookup m
  otData m j := p.otData.lookup (m, j)
  chal1Done m j := p.chal1Done.contains (m, j)
  chal2 m j := p.chal2.lookup (m, j)
  sessOk m j := p.sessOk.lookup (m, j)
  beaverD m := p.beaverD.lookup m
  beaverU m := p.beaverU.lookup m
  outShare m := p.outShare.lookup m
  aborted m := p.aborted.contains m

private def MulP1WordState.toState (p : MulP1WordState) : MulP1State where
  bits id := p.bits.lookup id
  req m := p.req.lookup m
  choice m j := p.choice.lookup (m, j)
  recvV m j := p.recvV.lookup (m, j)
  ready0 m j := p.ready0.contains (m, j)
  chal1 m j := p.chal1.lookup (m, j)
  check1Ok m j := p.check1Ok.lookup (m, j)
  check2Ok m j := p.check2Ok.lookup (m, j)
  beaverE m := p.beaverE.lookup m
  beaverV m := p.beaverV.lookup m
  outShare m := p.outShare.lookup m
  aborted m := p.aborted.contains m

private def HComMulHybridWordState.toState (s : HComMulHybridWordState) : HComMulHybridState where
  p0 := s.p0.toState
  p1 := s.p1.toState

private def ReqWF (c : ℕ) (l : List (ℕ × MulSpec)) : Prop :=
  ∀ e ∈ l, e.2.inBounds c = true

private def HComMulHybridWordState.WF (c : ℕ) (s : HComMulHybridWordState) : Prop :=
  ReqWF c s.p0.req ∧ ReqWF c s.p1.req

private theorem lookupMulReq_eq_lookup {c : ℕ} {l : List (ℕ × MulSpec)} (hwf : ReqWF c l)
    (mId : ℕ) : lookupMulReq c l mId = l.lookup mId := by
  dsimp only [lookupMulReq]
  cases hl : l.lookup mId with
  | none => rfl
  | some sp =>
    have hb : sp.inBounds c = true := hwf (mId, sp) (List.mem_of_lookup_eq_some hl)
    simp [hb]

private structure MapToState {α : Type}
    (p : ProbOracleComp MulPartySpec (α × HComMulHybridWordState))
    (q : ProbOracleComp MulPartySpec (α × HComMulHybridState)) : Prop where
  eq : Prod.map id HComMulHybridWordState.toState <$> p = q

private theorem MapToState.pure {α : Type} (r : α) {s : HComMulHybridWordState}
    {t : HComMulHybridState} (h : s.toState = t) :
    MapToState (Pure.pure (r, s)) (Pure.pure (r, t)) :=
  ⟨by simp only [map_pure, Prod.map_apply, id_eq, h]⟩

private theorem MapToState.bind {α β : Type} (m : ProbOracleComp MulPartySpec β)
    {f : β → ProbOracleComp MulPartySpec (α × HComMulHybridWordState)}
    {g : β → ProbOracleComp MulPartySpec (α × HComMulHybridState)}
    (h : ∀ b, MapToState (f b) (g b)) :
    MapToState (m >>= f) (m >>= g) :=
  ⟨by
    simp only [map_bind]
    exact congrArg (m >>= ·) (funext fun b => (h b).eq)⟩

private theorem MapToState.ite {α : Type} {P : Prop} [Decidable P]
    {p₁ p₂ : ProbOracleComp MulPartySpec (α × HComMulHybridWordState)}
    {q₁ q₂ : ProbOracleComp MulPartySpec (α × HComMulHybridState)}
    (h₁ : MapToState p₁ q₁) (h₂ : MapToState p₂ q₂) :
    MapToState (if P then p₁ else p₂) (if P then q₁ else q₂) := by
  by_cases h : P <;> simp only [h, ↓reduceIte] <;> assumption

private theorem toState_partyHandle (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComMulInput)
    (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> hComMulPartyHandleWord c C i x s =
      hComMulPartyHandle c C i x s.toState := by
  by_cases hiC : i ∈ C
  · simp [hComMulPartyHandleWord, hComMulPartyHandle, hiC]
  refine MapToState.eq ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [hComMulPartyHandleWord, hComMulPartyHandle, HComMulHybridWordState.toState,
    MulP0WordState.toState, MulP1WordState.toState]
  simp only [hiC, ↓reduceIte]
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte]
     cases x with
     | commit _ _ =>
       exact .ite (.bind _ fun _ => .pure _ (by
         simp only [HComMulHybridWordState.toState, MulP0WordState.toState, MulP1WordState.toState,
           lookup_cons_eq_functionUpdate])) (.pure _ rfl)
     | reqMul _ _ =>
       exact .ite (.ite (.pure _ (by
         simp only [HComMulHybridWordState.toState, MulP0WordState.toState, MulP1WordState.toState,
           lookup_cons_eq_functionUpdate])) (.pure _ rfl)) (.pure _ rfl)
     | queryMul mId =>
       refine .ite ?_ (.pure _ rfl)
       first
       | (cases s.p0.outShare.lookup mId <;> exact .pure _ rfl)
       | (cases s.p1.outShare.lookup mId <;> exact .pure _ rfl)
     | _ => exact .ite (.bind _ fun _ => .pure _ rfl) (.pure _ rfl))

private theorem toState_p0_abort (s : HComMulHybridWordState) (mId : ℕ) :
    ({ s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } } :
      HComMulHybridWordState).toState =
      { p0 := { s.p0.toState with aborted := Function.update s.p0.toState.aborted mId true }
        p1 := s.p1.toState } := by
  simp only [HComMulHybridWordState.toState, MulP0WordState.toState,
    contains_cons_eq_functionUpdate]

private theorem MapToState.pureP0 {α : Type} (r : α) (s : HComMulHybridWordState)
    {p0' : MulP0WordState} {t0 : MulP0State} (h : p0'.toState = t0) :
    MapToState (Pure.pure (r, { s with p0 := p0' }))
      (Pure.pure (r, { p0 := t0, p1 := s.p1.toState })) :=
  MapToState.pure r (congrArg (fun x => ({ p0 := x, p1 := s.p1.toState } : HComMulHybridState)) h)

private theorem MapToState.pureP1 {α : Type} (r : α) (s : HComMulHybridWordState)
    {p1' : MulP1WordState} {t1 : MulP1State} (h : p1'.toState = t1) :
    MapToState (Pure.pure (r, { s with p1 := p1' }))
      (Pure.pure (r, { p0 := s.p0.toState, p1 := t1 })) :=
  MapToState.pure r (congrArg (fun x => ({ p0 := s.p0.toState, p1 := x } : HComMulHybridState)) h)

private theorem toState_p1_abort (s : HComMulHybridWordState) (mId : ℕ) :
    ({ s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } } :
      HComMulHybridWordState).toState =
      { p0 := s.p0.toState
        p1 := { s.p1.toState with aborted := Function.update s.p1.toState.aborted mId true } } := by
  simp only [HComMulHybridWordState.toState, MulP1WordState.toState,
    contains_cons_eq_functionUpdate]

private theorem toState_mulNetInitRWord (c κ mId : ℕ) (s : HComMulHybridWordState) (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetInitRWord c κ mId s =
      hComMulNetP0 c κ ∅ (.initR mId) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetInitRWord, hComMulNetP0, HComMulHybridWordState.toState, MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.1]
  exact .ite (.bind _ fun _ => .bind _ fun _ => .pureP0 _ s (by
    simp only [MulP0WordState.toState, lookup_cons_eq_functionUpdate]))
    (.pure _ rfl)

private theorem toState_mulNetStartOT0Word (c κ mId j : ℕ) (s : HComMulHybridWordState)
    (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetStartOT0Word c κ mId j s =
      hComMulNetP0 c κ ∅ (.startOT0 mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetStartOT0Word, hComMulNetP0, HComMulHybridWordState.toState,
    MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.1]
  refine .ite ?_ (.pure _ rfl)
  cases s.p0.req.lookup mId <;> cases s.p0.rBit.lookup mId <;> try exact .pure _ rfl
  exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
    .pureP0 _ s (by
      simp only [MulP0WordState.toState, lookup_pair_cons_eq_functionUpdate])

private theorem toState_mulNetRespondChal1Word (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetRespondChal1Word c κ mId j es s =
      hComMulNetP0 c κ ∅ (.respondChal1 mId j es) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetRespondChal1Word, hComMulNetP0, HComMulHybridWordState.toState,
    MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  exact .ite (.bind _ fun _ => .pureP0 _ s (by
    simp only [MulP0WordState.toState, contains_pair_cons_eq_functionUpdate]))
    (.pure _ rfl)

private theorem toState_mulNetSendChal2Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetSendChal2Word c κ mId j s =
      hComMulNetP0 c κ ∅ (.sendChal2 mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetSendChal2Word, hComMulNetP0, HComMulHybridWordState.toState,
    MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  refine .ite ?_ (.pure _ rfl)
  cases s.p0.chal2.lookup (mId, j) with
  | some _ => exact .pure _ rfl
  | none =>
    exact .ite (.bind _ fun _ => .bind _ fun _ => .ite
      (.bind _ fun _ => .bind _ fun _ => .pureP0 _ s (by
        simp only [MulP0WordState.toState, lookup_pair_cons_eq_functionUpdate]))
      (.pure _ rfl)) (.pure _ rfl)

private theorem toState_mulNetVerifyChal2Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetVerifyChal2Word c κ mId j s =
      hComMulNetP0 c κ ∅ (.verifyChal2 mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetVerifyChal2Word, hComMulNetP0, HComMulHybridWordState.toState,
    MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  refine .ite ?_ (.pure _ rfl)
  cases s.p0.rBit.lookup mId <;> rcases s.p0.otData.lookup (mId, j) with _ | ⟨_, _⟩ <;>
    cases s.p0.chal2.lookup (mId, j) <;> try exact .pure _ rfl
  refine .bind _ fun r => ?_
  cases r with
  | waiting => exact .pure _ rfl
  | passed _ => exact .pureP0 _ s (by
      simp only [MulP0WordState.toState, lookup_pair_cons_eq_functionUpdate])
  | failed => exact .pureP0 _ s (by
      simp only [MulP0WordState.toState, lookup_pair_cons_eq_functionUpdate,
        contains_cons_eq_functionUpdate])

private theorem toState_mulNetOpenDWord (c κ mId : ℕ) (s : HComMulHybridWordState) (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetOpenDWord c κ mId s =
      hComMulNetP0 c κ ∅ (.openD mId) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetOpenDWord, hComMulNetP0, HComMulHybridWordState.toState, MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.1]
  refine .ite ?_ (.pure _ rfl)
  rcases s.p0.req.lookup mId with _ | sp
  · exact .pure _ rfl
  · cases s.p0.rBit.lookup mId <;> dsimp only <;>
      cases s.p0.bits.lookup sp.idA <;> try exact .pure _ rfl
    exact .bind _ fun _ => .pureP0 _ s (by
      simp only [MulP0WordState.toState, lookup_cons_eq_functionUpdate])

private theorem toState_mulNetCommitUWord (c κ mId : ℕ) (s : HComMulHybridWordState)
    (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetCommitUWord c κ mId s =
      hComMulNetP0 c κ ∅ (.commitU mId) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetCommitUWord, hComMulNetP0, p0XorUWord, p0XorU, HComMulHybridWordState.toState,
    MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.1]
  refine .ite ?_ (.pure _ rfl)
  cases s.p0.req.lookup mId <;> cases s.p0.rBit.lookup mId <;>
    cases s.p0.beaverD.lookup mId <;> try exact .pure _ rfl
  refine .ite (.bind _ fun oe => ?_) (.pure _ rfl)
  rcases oe with _ | (_ | _ | _ | _) <;> try exact .pure _ rfl
  · exact .bind _ fun _ => .bind _ fun _ => .pureP0 _ s (by
      simp only [MulP0WordState.toState, lookup_cons_eq_functionUpdate])
  · exact .pure _ (toState_p0_abort s mId)

private theorem toState_mulNetFinish0Word (c κ mId : ℕ) (s : HComMulHybridWordState)
    (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetFinish0Word c κ mId s =
      hComMulNetP0 c κ ∅ (.finish0 mId) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetFinish0Word, hComMulNetP0, HComMulHybridWordState.toState,
    MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.1]
  refine .ite ?_ (.pure _ rfl)
  cases s.p0.req.lookup mId <;> cases s.p0.beaverD.lookup mId <;>
    cases s.p0.beaverU.lookup mId <;> try exact .pure _ rfl
  refine .bind _ fun ov => ?_
  rcases ov with _ | (_ | ⟨_, _ | _⟩ | _ | _) <;> try exact .pure _ rfl
  · exact .pureP0 _ s (by
      simp only [MulP0WordState.toState, lookup_cons_eq_functionUpdate])
  · exact .pure _ (toState_p0_abort s mId)
  · exact .pure _ (toState_p0_abort s mId)

private theorem toState_mulNetAbort0Word (c κ mId : ℕ) (p : Fin 2) (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetAbort0Word c mId s =
      hComMulNetP0 c κ ∅ (.abortParty mId p) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetAbort0Word, hComMulNetP0, HComMulHybridWordState.toState,
    MulP0WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  exact .ite (.ite (.pure _ (toState_p0_abort s mId)) (.pure _ rfl)) (.pure _ rfl)

private theorem toState_netP0 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> hComMulNetP0Word c κ C q s =
      hComMulNetP0 c κ C q s.toState := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · dsimp only [hComMulNetP0Word, hComMulNetP0]
    simp only [h0, ↓reduceIte]
    cases q <;> simp
  · simp only [hComMulNetP0Word, hComMulNetP0, h0, ↓reduceIte]
    cases q with
    | initR mId => exact toState_mulNetInitRWord c κ mId s hwf
    | startOT0 mId j => exact toState_mulNetStartOT0Word c κ mId j s hwf
    | respondChal1 mId j es => exact toState_mulNetRespondChal1Word c κ mId j es s
    | sendChal2 mId j => exact toState_mulNetSendChal2Word c κ mId j s
    | verifyChal2 mId j => exact toState_mulNetVerifyChal2Word c κ mId j s
    | openD mId => exact toState_mulNetOpenDWord c κ mId s hwf
    | commitU mId => exact toState_mulNetCommitUWord c κ mId s hwf
    | finish0 mId => exact toState_mulNetFinish0Word c κ mId s hwf
    | abortParty mId p => exact toState_mulNetAbort0Word c κ mId p s
    | _ => simp

private theorem toState_mulNetStartOT1Word (c κ mId j : ℕ) (s : HComMulHybridWordState)
    (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetStartOT1Word c κ mId j s =
      hComMulNetP1 c κ ∅ (.startOT1 mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetStartOT1Word, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.2]
  refine .ite ?_ (.pure _ rfl)
  cases s.p1.req.lookup mId <;> try exact .pure _ rfl
  exact .bind _ fun _ => .bind _ fun _ => .pureP1 _ s (by
    simp only [MulP1WordState.toState, lookup_pair_cons_eq_functionUpdate])

private theorem toState_mulNetCommitOT1Word (c κ mId j : ℕ) (s : HComMulHybridWordState)
    (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetCommitOT1Word c κ mId j s =
      hComMulNetP1 c κ ∅ (.commitOT1 mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetCommitOT1Word, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.2]
  refine .ite ?_ (.pure _ rfl)
  cases s.p1.req.lookup mId <;> cases s.p1.choice.lookup (mId, j) <;> try exact .pure _ rfl
  refine .bind _ fun out => ?_
  rcases out with _ | (_ | _) <;> try exact .pure _ rfl
  · exact .ite (.bind _ fun _ => .bind _ fun _ => .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_pair_cons_eq_functionUpdate]))
      (.pure _ rfl)
  · exact .pure _ (toState_p1_abort s mId)

private theorem toState_mulNetCheck0ComWord (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetCheck0ComWord c κ mId j s =
      hComMulNetP1 c κ ∅ (.check0Com mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetCheck0ComWord, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  exact .ite (.bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .ite (.pureP1 _ s (by
    simp only [MulP1WordState.toState, contains_pair_cons_eq_functionUpdate]))
    (.pure _ rfl)) (.pure _ rfl)

private theorem toState_mulNetSendChal1Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetSendChal1Word c κ mId j s =
      hComMulNetP1 c κ ∅ (.sendChal1 mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetSendChal1Word, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  refine .ite ?_ (.pure _ rfl)
  cases s.p1.chal1.lookup (mId, j) with
  | some _ => exact .pure _ rfl
  | none =>
    exact .ite (.bind _ fun _ => .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_pair_cons_eq_functionUpdate]))
      (.pure _ rfl)

private theorem toState_mulNetVerifyChal1Word (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetVerifyChal1Word c κ mId j s =
      hComMulNetP1 c κ ∅ (.verifyChal1 mId j) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetVerifyChal1Word, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  refine .ite ?_ (.pure _ rfl)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
    cases s.p1.chal1.lookup (mId, j) <;> try exact .pure _ rfl
  refine .bind _ fun r => ?_
  cases r with
  | waiting => exact .pure _ rfl
  | passed _ => exact .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_pair_cons_eq_functionUpdate])
  | failed => exact .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_pair_cons_eq_functionUpdate,
        contains_cons_eq_functionUpdate])

private theorem toState_mulNetRespondChal2Word (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetRespondChal2Word c κ mId j es s =
      hComMulNetP1 c κ ∅ (.respondChal2 mId j es) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetRespondChal2Word, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  refine .ite ?_ (.pure _ rfl)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;> try exact .pure _ rfl
  refine .bind _ fun r => ?_
  cases r with
  | waiting => exact .pure _ rfl
  | passed _ => exact .bind _ fun _ => .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_pair_cons_eq_functionUpdate])
  | failed => exact .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_pair_cons_eq_functionUpdate,
        contains_cons_eq_functionUpdate])

private theorem toState_mulNetOpenEWord (c κ mId : ℕ) (s : HComMulHybridWordState) (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetOpenEWord c κ mId s =
      hComMulNetP1 c κ ∅ (.openE mId) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetOpenEWord, hComMulNetP1, p1XorCWord, p1XorC, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.2]
  refine .ite ?_ (.pure _ rfl)
  rcases s.p1.req.lookup mId with _ | sp <;> dsimp only
  · exact .pure _ rfl
  · cases s.p1.bits.lookup sp.idB <;> dsimp only <;> try exact .pure _ rfl
    exact .bind _ fun _ => .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_cons_eq_functionUpdate])

private theorem toState_mulNetCommitVWord (c κ mId : ℕ) (s : HComMulHybridWordState)
    (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetCommitVWord c κ mId s =
      hComMulNetP1 c κ ∅ (.commitV mId) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetCommitVWord, hComMulNetP1, p1XorCWord, p1XorC, p1XorVWord, p1XorV,
    HComMulHybridWordState.toState, MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.2]
  refine .ite ?_ (.pure _ rfl)
  cases s.p1.req.lookup mId <;> cases s.p1.beaverE.lookup mId <;> try exact .pure _ rfl
  refine .ite (.bind _ fun od => ?_) (.pure _ rfl)
  rcases od with _ | (_ | _ | _ | _) <;> try exact .pure _ rfl
  · exact .bind _ fun _ => .bind _ fun _ => .pureP1 _ s (by
      simp only [MulP1WordState.toState, lookup_cons_eq_functionUpdate])
  · exact .pure _ (toState_p1_abort s mId)

private theorem toState_mulNetFinish1Word (c κ mId : ℕ) (s : HComMulHybridWordState)
    (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetFinish1Word c κ mId s =
      hComMulNetP1 c κ ∅ (.finish1 mId) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetFinish1Word, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte, lookupMulReq_eq_lookup hwf.2]
  refine .ite ?_ (.pure _ rfl)
  cases s.p1.req.lookup mId <;> cases s.p1.beaverE.lookup mId <;>
    cases s.p1.beaverV.lookup mId <;> try exact .pure _ rfl
  refine .bind _ fun od => .bind _ fun ou => ?_
  have hab := MapToState.pure MulNetR.ack (toState_p1_abort s mId)
  rcases od with _ | (_ | _ | _ | _) <;> rcases ou with _ | (_ | _ | _ | _) <;>
    first
    | exact hab
    | exact .ite (.pureP1 _ s (by
        simp only [MulP1WordState.toState, lookup_cons_eq_functionUpdate]))
        hab
    | exact .pure _ rfl

private theorem toState_mulNetAbort1Word (c κ mId : ℕ) (p : Fin 2) (s : HComMulHybridWordState) :
    Prod.map id HComMulHybridWordState.toState <$> mulNetAbort1Word c mId s =
      hComMulNetP1 c κ ∅ (.abortParty mId p) s.toState := by
  refine MapToState.eq ?_
  dsimp only [mulNetAbort1Word, hComMulNetP1, HComMulHybridWordState.toState,
    MulP1WordState.toState]
  simp only [Finset.notMem_empty, ↓reduceIte]
  exact .ite (.ite (.pure _ (toState_p1_abort s mId)) (.pure _ rfl)) (.pure _ rfl)

private theorem toState_netP1 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> hComMulNetP1Word c κ C q s =
      hComMulNetP1 c κ C q s.toState := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · dsimp only [hComMulNetP1Word, hComMulNetP1]
    simp only [h1, ↓reduceIte]
    cases q <;> simp
  · simp only [hComMulNetP1Word, hComMulNetP1, h1, ↓reduceIte]
    cases q with
    | startOT1 mId j => exact toState_mulNetStartOT1Word c κ mId j s hwf
    | commitOT1 mId j => exact toState_mulNetCommitOT1Word c κ mId j s hwf
    | check0Com mId j => exact toState_mulNetCheck0ComWord c κ mId j s
    | sendChal1 mId j => exact toState_mulNetSendChal1Word c κ mId j s
    | verifyChal1 mId j => exact toState_mulNetVerifyChal1Word c κ mId j s
    | respondChal2 mId j es => exact toState_mulNetRespondChal2Word c κ mId j es s
    | openE mId => exact toState_mulNetOpenEWord c κ mId s hwf
    | commitV mId => exact toState_mulNetCommitVWord c κ mId s hwf
    | finish1 mId => exact toState_mulNetFinish1Word c κ mId s hwf
    | abortParty mId p => exact toState_mulNetAbort1Word c κ mId p s
    | _ => simp

private theorem toState_netHandle (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) (hwf : s.WF c) :
    Prod.map id HComMulHybridWordState.toState <$> hComMulNetHandleWord c κ C q s =
      hComMulNetHandle c κ C q s.toState := by
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
  | openD _ | commitU _ | finish0 _ =>
    dsimp only [hComMulNetHandleWord, hComMulNetHandle]
    exact toState_netP0 c κ C _ s hwf
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
  | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
    dsimp only [hComMulNetHandleWord, hComMulNetHandle]
    exact toState_netP1 c κ C _ s hwf
  | abortParty mId p =>
    fin_cases p
    · exact toState_netP0 c κ C (.abortParty mId 0) s hwf
    · exact toState_netP1 c κ C (.abortParty mId 1) s hwf

/-! ### Preservation of `HComMulHybridWordState.WF` across `runFrom` -/

private structure RunWF (c : ℕ) {α : Type}
    (prog : ProbOracleComp MulPartySpec (α × HComMulHybridWordState)) : Prop where
  run : ∀ (NQ NR : Fin 2 → Type)
    (M : Machine OracleSpec.empty (hetSessionSpec 2 HComMulSubIn HComMulSubOut NQ NR))
    (sub : M.State) (r : α) (sw' : HComMulHybridWordState) (sub' : M.State),
    ((r, sw'), sub') ∈ (Machine.closeEval (M.runFrom (liftHetMultiParty prog) sub)).support →
      sw'.WF c

private theorem RunWF.pure {c : ℕ} {α : Type} {r : α} {s : HComMulHybridWordState}
    (hs : s.WF c) : RunWF c (Pure.pure (r, s)) :=
  ⟨fun _ _ M sub r' sw' sub' hx => by
    change ((r', sw'), sub') ∈
      (Machine.closeEval (M.runFrom (Pure.pure (r, s)) sub)).support at hx
    rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hx
    obtain ⟨h1, _⟩ := Prod.mk.inj hx
    exact (Prod.mk.inj h1).2 ▸ hs⟩

private theorem RunWF.bind {c : ℕ} {α β : Type}
    {m : ProbOracleComp MulPartySpec β}
    {k : β → ProbOracleComp MulPartySpec (α × HComMulHybridWordState)}
    (hk : ∀ b, RunWF c (k b)) : RunWF c (m >>= k) :=
  ⟨fun NQ NR M sub r' sw' sub' hx => by
    rw [liftHetMultiParty_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨⟨b, subMid⟩, _, hx'⟩ := hx
    exact (hk b).run NQ NR M subMid r' sw' sub' hx'⟩

private theorem RunWF.ite {c : ℕ} {α : Type} {P : Prop} [Decidable P]
    {p₁ p₂ : ProbOracleComp MulPartySpec (α × HComMulHybridWordState)}
    (h₁ : RunWF c p₁) (h₂ : RunWF c p₂) : RunWF c (if P then p₁ else p₂) := by
  by_cases h : P <;> simp only [h, ↓reduceIte] <;> assumption

private theorem ReqWF.cons {c : ℕ} {l : List (ℕ × MulSpec)} {mId : ℕ} {sp : MulSpec}
    (hl : ReqWF c l) (hsp : sp.inBounds c = true) : ReqWF c ((mId, sp) :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hmem
  · exact hsp
  · exact hl e hmem

private theorem allOut_partyHandle_wf (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComMulInput)
    {s : HComMulHybridWordState} (hwf : s.WF c) :
    RunWF c (hComMulPartyHandleWord c C i x s) := by
  dsimp only [hComMulPartyHandleWord]
  by_cases hiC : i ∈ C
  · simp only [hiC, ↓reduceIte]
    exact .pure hwf
  simp only [hiC, ↓reduceIte]
  cases x with
  | reqMul mId sp =>
    dsimp only
    by_cases hcond : (decide (mId < c) && sp.inBounds c) = true
    · have hsp : sp.inBounds c = true := ((Bool.and_eq_true _ _).mp hcond).2
      simp only [hcond, ↓reduceIte]
      exact .ite (.ite (.pure ⟨hwf.1.cons hsp, hwf.2⟩) (.pure hwf))
        (.ite (.pure ⟨hwf.1, hwf.2.cons hsp⟩) (.pure hwf))
    · simp only [hcond]
      exact .pure hwf
  | _ =>
    dsimp only
    repeat' (first
      | refine RunWF.ite ?_ ?_ | refine RunWF.bind fun _ => ?_ | exact RunWF.pure hwf | split)

private theorem allOut_netP0_wf (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    {s : HComMulHybridWordState} (hwf : s.WF c) :
    RunWF c (hComMulNetP0Word c κ C q s) := by
  dsimp only [hComMulNetP0Word, mulNetInitRWord, mulNetStartOT0Word, mulNetRespondChal1Word,
    mulNetSendChal2Word, mulNetVerifyChal2Word, mulNetOpenDWord, mulNetCommitUWord,
    mulNetFinish0Word, mulNetAbort0Word]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    cases q <;> exact .pure hwf
  simp only [h0, ↓reduceIte]
  cases q <;> dsimp only <;>
    repeat' (first
      | refine RunWF.ite ?_ ?_
      | refine RunWF.bind fun _ => ?_
      | exact RunWF.pure hwf
      | split)

private theorem allOut_netP1_wf (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    {s : HComMulHybridWordState} (hwf : s.WF c) :
    RunWF c (hComMulNetP1Word c κ C q s) := by
  dsimp only [hComMulNetP1Word, mulNetStartOT1Word, mulNetCommitOT1Word, mulNetCheck0ComWord,
    mulNetSendChal1Word, mulNetVerifyChal1Word, mulNetRespondChal2Word, mulNetOpenEWord,
    mulNetCommitVWord, mulNetFinish1Word, mulNetAbort1Word]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte]
    cases q <;> exact .pure hwf
  simp only [h1, ↓reduceIte]
  cases q <;> dsimp only <;>
    repeat' (first
      | refine RunWF.ite ?_ ?_
      | refine RunWF.bind fun _ => ?_
      | exact RunWF.pure hwf
      | split)

private theorem allOut_netHandle_wf (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    {s : HComMulHybridWordState} (hwf : s.WF c) :
    RunWF c (hComMulNetHandleWord c κ C q s) := by
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
  | openD _ | commitU _ | finish0 _ =>
    dsimp only [hComMulNetHandleWord]
    exact allOut_netP0_wf c κ C _ hwf
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
  | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
    dsimp only [hComMulNetHandleWord]
    exact allOut_netP1_wf c κ C _ hwf
  | abortParty mId p =>
    fin_cases p
    · exact allOut_netP0_wf c κ C (.abortParty mId 0) hwf
    · exact allOut_netP1_wf c κ C (.abortParty mId 1) hwf

/-! ### Exact UC execution equivalence -/

private theorem pkgWrap_hComMulHybridWord_handle_map (cap : ℕ → ℕ)
    {NQ NR : Fin 2 → Type} {OuterR : Type} (inj : (j : Fin 2) → NR j → OuterR)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComMulInput) ⊕ HetMultiNetQ 2 MulNetQ NQ)
    (s : HComMulHybridWordState) (hwf : s.WF (cap κ)) :
    ((pkgMultiHybridWrap inj (hComMulHybrid cap κ C)).handle q).run s.toState =
      Prod.map id HComMulHybridWordState.toState <$>
        ((pkgMultiHybridWrap inj (hComMulHybridWord cap κ C)).handle q).run s := by
  rcases q with ⟨i, x⟩ | (nq | ⟨j, sq⟩)
  · dsimp only [pkgMultiHybridWrap, hComMulHybrid, hComMulHybridWord, StateT.run]
    rw [← toState_partyHandle (cap κ) C i x s, liftHetMultiParty_map]
  · dsimp only [pkgMultiHybridWrap]
    simp only [StateT.run_map]
    dsimp only [hComMulHybrid, hComMulHybridWord, StateT.run]
    rw [← toState_netHandle (cap κ) κ C nq s hwf, liftHetMultiParty_map, liftHetMultiParty_map,
      liftHetMultiParty_map, ← LawfulFunctor.comp_map, ← LawfulFunctor.comp_map]
    rfl
  · dsimp only [pkgMultiHybridWrap, StateT.run, StateT.lift]
    simp only [bind_pure_comp, Functor.map_map]
    rfl

private theorem composeHetFamily_keep_wf (cap : ℕ → ℕ) {NQ NR : Fin 2 → Type}
    (σ : (j : Fin 2) → Protocol 2 (HComMulSubIn j) (HComMulSubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComMulInput) ⊕
      HetMultiNetQ 2 MulNetQ fun j => RoutedNetQ 2 (HComMulSubIn j) (NQ j))
    (s : (composeHetFamily (hComMulHybridWord cap) σ κ C).State)
    (hwf : HComMulHybridWordState.WF (cap κ) s.1)
    {rOut : _} {swOut : HComMulHybridWordState}
    {subOut : (hetSessionRouter C fun j => σ j κ C).State}
    (hy : (rOut, (swOut, subOut)) ∈ (Machine.closeEval
      (((composeHetFamily (hComMulHybridWord cap) σ κ C).handle q).run s)).support) :
    HComMulHybridWordState.WF (cap κ) swOut := by
  rcases s with ⟨sw, sub⟩
  dsimp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, StateT.run] at hwf hy ⊢
  rw [Machine.closeEval_map] at hy
  obtain ⟨⟨⟨r', sw'⟩, sub'⟩, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨_, hst⟩ := Prod.mk.inj heq
  obtain ⟨rfl, _⟩ := Prod.mk.inj hst
  rcases q with ⟨i, x⟩ | (nq | ⟨j, sq⟩)
  · exact (allOut_partyHandle_wf (cap κ) C i x hwf).run _ _ _ sub r' sw' sub' hmem
  · have houter :
        (pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut NR).inj
          (hComMulHybridWord cap κ C)).handle (.inr (.outer nq)) sw =
          (fun a => (Sum.inl a.1, a.2)) <$>
            liftHetMultiParty (hComMulNetHandleWord (cap κ) κ C nq sw) := by
      change (((pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut NR).inj
        (hComMulHybridWord cap κ C)).handle (.inr (.outer nq))).run sw) = _
      dsimp only [pkgMultiHybridWrap]
      simp only [StateT.run_map]
      dsimp only [hComMulHybridWord, StateT.run]
      rw [liftHetMultiParty_map]
    rw [houter] at hmem
    obtain ⟨r1, hmem0⟩ := Machine.mem_runFrom_map_fst _ Sum.inl _ sub hmem
    exact (allOut_netHandle_wf (cap κ) κ C nq hwf).run _ _ _ sub r1 sw' sub' hmem0
  · simp only [pkgMultiHybridWrap, StateT.lift, bind_pure_comp, Machine.runFrom_map,
      Machine.closeEval_map] at hmem
    obtain ⟨⟨w1, w2⟩, _, heq0⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    obtain ⟨h1, _⟩ := Prod.mk.inj heq0
    exact (Prod.mk.inj h1).2 ▸ hwf

/-- Exact UC execution equivalence when replacing `hComMulHybrid cap` by `hComMulHybridWord cap`
over any two-session subroutine protocol family `σ`. -/
theorem eval_exec_composeHetFamily_hComMulHybridWord_eq (cap : ℕ → ℕ)
    {NQ NR : Fin 2 → Type} {AdvQ AdvR : Type}
    (σ : (j : Fin 2) → Protocol 2 (HComMulSubIn j) (HComMulSubOut j) (NQ j) (NR j))
    (A : ExecAdversary 2 HComMulInput HComMulOutput
      (HetMultiNetQ 2 MulNetQ fun j => RoutedNetQ 2 (HComMulSubIn j) (NQ j))
      (MulNetR ⊕ ((j : Fin 2) × RoutedNetR (HComMulSubOut j) (NR j))) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (hComMulHybridWord cap) σ) A C Z κ z).eval =
      (exec (composeHetFamily (hComMulHybrid cap) σ) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (composeHetFamily (hComMulHybridWord cap) σ),
    exec_eq_exec_dummy (composeHetFamily (hComMulHybrid cap) σ)]
  have hInd := kernel_ucDummy_exact_indistinguishableWithin
    (π₁ := composeHetFamily (hComMulHybridWord cap) σ)
    (π₂ := composeHetFamily (hComMulHybrid cap) σ)
    (fun κ _ s => HComMulHybridWordState.WF (cap κ) s.1)
    (fun _ _ s => PMF.pure (HComMulHybridWordState.toState s.1, s.2))
    (fun κ C => by
      simp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap,
        hComMulHybridWord, hComMulHybrid, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_bind]
      rfl)
    (fun κ C s hs => by
      dsimp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap,
        hComMulHybridWord] at s hs
      supp_cases hs
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
    (fun κ C q s hwf => by
      rcases s with ⟨sw, sub⟩
      have hs1 := pkgWrap_hComMulHybridWord_handle_map cap
        (hetReplyPkg 2 HComMulSubOut NR).inj κ C q sw hwf
      dsimp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, StateT.run] at hs1 ⊢
      rw [PMF.pure_bind]
      exact Machine.comp_step_map (hetSessionRouter C fun j => σ j κ C)
        HComMulHybridWordState.toState hs1 sub)
    (fun κ C q s hwf ⟨_, _, _⟩ hy => composeHetFamily_keep_wf cap σ κ C q s hwf hy)
    (fun _ (_ : Unit) _ => True)
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
    (hInd κ () ⟨C, absorbAdversary C A Z, z⟩ trivial))

/-- Exact UC execution equivalence between `hComMulWordProtocol cap` and `hComMulProtocol cap` for
every adversary, static corruption set, environment, security parameter, and auxiliary input. -/
theorem eval_exec_hComMulWordProtocol_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (hComMulWordProtocol cap) A C Z κ z).eval =
      (exec (hComMulProtocol cap) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (hComMulWordProtocol cap), exec_eq_exec_dummy (hComMulProtocol cap)]
  unfold hComMulWordProtocol hComMulProtocol
  rw [eval_exec_composeHetFamily_hComMulHybridWord_eq, exec_composeHetFamily_dummy,
    exec_composeHetFamily_dummy]
  apply Game.advantage_eq_zero_iff.mp
  apply nonpos_iff_eq_zero.mp
  let real := fun j => corruptRouter C (hComMulWordIdealSubs cap j κ C)
  let ideal := fun j => corruptRouter C (hComMulIdealSubs cap j κ C)
  let D := absorbHetMultiHybrid C (hComMulHybrid cap) (absorbAdversary C A Z) κ z
  refine (SSP.advantage_parFinDep_le_sum real ideal D).trans_eq ?_
  rw [Fin.sum_univ_two]
  have h0 : SSP.advantage (SSP.hybridDistinguisherDep real ideal D 0) (real 0) (ideal 0) = 0 := by
    apply Game.advantage_eq_zero_iff.mpr
    let Z0 : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput HComAndBackdoor)
        (RoutedNetR HComAndOutput (Option HComAndOutput)) :=
      fun _ _ => SSP.hybridDistinguisherDep real ideal D 0
    have he := eval_exec_fHComAndWord_eq (mulExtCap cap) (dummyAdversary 2 _ _) C Z0 κ []
    rw [exec_dummyAdversary, exec_dummyAdversary] at he
    exact he
  have h1 : SSP.advantage (SSP.hybridDistinguisherDep real ideal D 1) (real 1) (ideal 1) = 0 := by
    apply Game.advantage_eq_zero_iff.mpr
    let Z1 : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
        (OTOutput (List Bool))
        (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
          (SubSessionBackdoor MulOTSID OTBackdoor))
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
      fun _ _ => SSP.hybridDistinguisherDep real ideal D 1
    have he := eval_exec_fMulOTWord_eq mulOTLen (dummyAdversary 2 _ _) C Z1 κ []
    rw [exec_dummyAdversary, exec_dummyAdversary] at he
    exact he
  rw [h0, h1, add_zero]

/-! ### Checked boundary and sanitization witnesses -/

/- `lookupMulReq` passes in-bounds specifications, drops out-of-bounds, aliased, and head-shadowed
ones (including at the zero-capacity boundary `c = 0`), and `p0XorUWord`/`p1XorCWord`/`p1XorVWord`
respect head-shadowing on association lists. -/
private example :
    let p0 : MulP0WordState :=
      { otData := [((0, 0), ([], [true])), ((0, 0), ([], [false])), ((0, 1), ([], [false]))] }
    let p1 : MulP1WordState :=
      { choice := [((0, 0), true), ((0, 1), true), ((0, 0), false)]
        recvV := [((0, 0), [true]), ((0, 1), []), ((0, 1), [true])] }
    lookupMulReq 4 [(0, ⟨0, 1, 2, 3⟩)] 0 = some ⟨0, 1, 2, 3⟩ ∧
      lookupMulReq 4 [(0, ⟨0, 1, 4, 3⟩)] 0 = none ∧
      lookupMulReq 4 [(0, ⟨0, 1, 0, 3⟩)] 0 = none ∧
      lookupMulReq 4 [(0, ⟨0, 1, 4, 3⟩), (0, ⟨0, 1, 2, 3⟩)] 0 = none ∧
      lookupMulReq 0 [(0, ⟨0, 0, 0, 0⟩)] 0 = none ∧
      p0XorUWord p0 0 2 = true ∧
      p1XorCWord p1 0 2 = false ∧
      p1XorVWord p1 0 2 = true := by
  decide

end Cslib.Crypto.Protocols.UC

end
