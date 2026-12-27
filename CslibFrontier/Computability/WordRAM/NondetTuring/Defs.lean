/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.NondetTuring.Prefilter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Domain records, trace checking, memory events, and verifier definitions

Defines the query and trace records (`AdditiveExecQuery`, `AdditiveExecListQuery`, `TraceSnap`,
`RawSnap`, `RawAddInstr`, `MemEvent`), shared raw/typed snapshot decoders and per-instruction
transition/event checkers (`decodeRawSnap`, `decodeTraceSnap`, `rawCheckInstr`, `checkInstr`,
`rawStepMemEvents`, `stepMemEvents`, `rawHaltOutputReg`, `checkTraceAndHalt`), memory-event
streams and radix-sort keys (`memBlockEvents`, `traceMemEvents`, `memEventKey`, `sortMemEvents`,
`checkMemSorted`), and the unified additive Word-RAM trace verifier (`verifyAdditiveCore`,
`verifyAdditiveExec`, `verifyAdditiveExecList`).

## Main definitions

* `Cslib.WordRAM.AdditiveExecQuery`, `Cslib.WordRAM.AdditiveExecListQuery`: word-output and
  list-output verification query records and their `enc_structure` encodings.
* `Cslib.WordRAM.MemEvent`, `Cslib.WordRAM.memEventKey`, `Cslib.WordRAM.sortMemEvents`:
  memory access events and stable LSB radix sort on `(addr, time)`.
* `Cslib.WordRAM.additiveTraceSnapBound`, `Cslib.WordRAM.additiveCertLen`: snapshot and total
  certificate bit-length bounds.
* `Cslib.WordRAM.verifyAdditiveExec`, `Cslib.WordRAM.verifyAdditiveExecList`: total deterministic
  trace-sort verifiers for `WordRAM.Executes` and `WordRAM.ExecutesList` over `Basis.additive`.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encBool encNat encUnary encProd encList encOption encFinFn
  encFinFn_apply length_encFinFn_le undelimit dropDelimited frames ofBits ofBits_encNat evalBits
  radixSortLSB ComputableInDegree length_encProd length_encNat_eq_size length_encNat_ofBits_le
  length_encNat_le_of_lt_two_pow length_undelimit_le length_dropDelimited_le
  undelimit_delimit_append dropDelimited_delimit_append frames_encList frames_of_ne_nil
  computableInPolyTime_frames evalBits_append evalBits_bits padBits length_padBits
  evalBits_padBits_bits encProd_apply)

/-! ### 1. Fixed-width register-vector polynomial-time helpers -/

section Helpers

private abbrev TMPoly {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

private theorem finVec_update_polyTime {α : Type} {encIn : α ↪ List Bool} {r : ℕ}
    {vals : α → Fin r → ℕ} {val : α → ℕ} (hvals : TMPoly vals encIn (encFinFn r encNat))
    (hval : TMPoly val encIn encNat) (d : Fin r) :
    TMPoly (fun a => Function.update (vals a) d (val a)) encIn (encFinFn r encNat) :=
  MultiTapeTM.ComputableInPolyTime.finFn fun j =>
    if hjd : j = d then hjd ▸ hval.of_enc_eq fun _ => by simp
    else ((MultiTapeTM.ComputableInPolyTime.finFn_apply encNat j).comp hvals).of_enc_eq fun _ => by
      simp [Function.update_of_ne hjd]

private theorem length_getD_frames_le (w : List Bool) (i : ℕ) :
    ((frames w).getD i []).length ≤ w.length := by
  induction hn : w.length using Nat.strong_induction_on generalizing w i with
  | ind n ih =>
    subst hn
    by_cases hne : w = []
    · subst hne; simp
    · rw [frames_of_ne_nil hne]
      cases i with
      | zero => exact length_undelimit_le w
      | succ i =>
        exact (ih (dropDelimited w).length
          (Turing.MultiTapeTM.length_dropDelimited_lt hne) _ i rfl).trans
          (length_dropDelimited_le w)

end Helpers

/-! ### 2. Domain structures and `enc_structure` declarations -/

/-- Query record for verifying a word-output (`WordRAM.Executes`) execution of a fixed additive
word-RAM program: word width `w`, input word list `input`, claimed output word `outVal`, and
instruction budget `stepBound`. -/
public structure AdditiveExecQuery where
  /-- Word width `w` (machine words are below `2 ^ w`). -/
  w : ℕ
  /-- Initial input words (`mem[0] = input.length`, `mem[j + 1] = input[j]`). -/
  input : List ℕ
  /-- Claimed halting output word. -/
  outVal : ℕ
  /-- Instruction count upper bound (including the final `halt`). -/
  stepBound : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `AdditiveExecQuery`: binary width, framed binary input list, binary
output word, and binary step budget. -/
public enc_structure encAdditiveExecQuery : AdditiveExecQuery where
  w : encNat, input : (encList encNat), outVal : encNat, stepBound : encNat

/-- Query record for verifying a list-output (`WordRAM.ExecutesList`) execution of a fixed additive
word-RAM program: word width `w`, input word list `input`, claimed output word list `outList`, and
instruction budget `stepBound`. -/
public structure AdditiveExecListQuery where
  /-- Word width `w` (machine words and output array addresses lie below `2 ^ w`). -/
  w : ℕ
  /-- Initial input words. -/
  input : List ℕ
  /-- Claimed halting output list `outputList mem v`. -/
  outList : List ℕ
  /-- Instruction count upper bound (including the final `halt`). -/
  stepBound : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `AdditiveExecListQuery`: binary width, framed binary input list,
framed binary output list, and binary step budget. -/
public enc_structure encAdditiveExecListQuery : AdditiveExecListQuery where
  w : encNat, input : (encList encNat), outList : (encList encNat), stepBound : encNat

/-- Paired encoding of an `AdditiveExecQuery` with a raw bitstring certificate `List Bool`. -/
public abbrev encAdditiveExecQueryCert : (AdditiveExecQuery × List Bool) ↪ List Bool :=
  encProd encAdditiveExecQuery encBits

/-- Paired encoding of an `AdditiveExecListQuery` with a raw bitstring certificate `List Bool`. -/
public abbrev encAdditiveExecListQueryCert : (AdditiveExecListQuery × List Bool) ↪ List Bool :=
  encProd encAdditiveExecListQuery encBits

/-- Register-and-PC snapshot of a word-RAM execution state (omitting memory). -/
public structure TraceSnap (r : ℕ) where
  /-- Control label `pc`. -/
  pc : ℕ
  /-- Register file values. -/
  regs : Fin r → ℕ

/-- Framed tuple encoding of `TraceSnap r`. -/
public enc_structure encTraceSnap (r : ℕ) : TraceSnap r where
  pc : encNat, regs : (encFinFn r encNat)

/-- A single memory access event at address `addr` and timestamp `time`. -/
public structure MemEvent where
  /-- Accessed memory address. -/
  addr : ℕ
  /-- Chronological timestamp of the access. -/
  time : ℕ
  /-- `true` for a write event, `false` for a read event. -/
  isWrite : Bool
  /-- Value written or read. -/
  val : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `MemEvent`. -/
public enc_structure encMemEvent : MemEvent where
  addr : encNat, time : encNat, isWrite : encBool, val : encNat

/-- Snapshot bit-length upper-bound kernel parameterized by program-counter bit-width `pcSize`,
register count `r`, and word width `w`. -/
@[expose] public def additiveTraceSnapBoundOfSize (pcSize r w : ℕ) : ℕ :=
  2 * pcSize + r * (2 * w + 1) + 4

/-- Bit-length upper bound on a single encoded `TraceSnap r` with `pc ≤ pLen` and `w`-bit words. -/
@[expose] public def additiveTraceSnapBound (pLen r w : ℕ) : ℕ :=
  additiveTraceSnapBoundOfSize (Nat.size pLen) r w

/-- Padded certificate bit-length kernel parameterized by program-counter bit-width `pcSize`,
register count `r`, word width `w`, and step budget `stepBound`. -/
@[expose] public def additiveCertLenOfSize (pcSize r w stepBound : ℕ) : ℕ :=
  2 * stepBound * (2 * additiveTraceSnapBoundOfSize pcSize r w + 1) + 1

/-- Exact padded bit-length bound for a valid trace certificate of at most `stepBound` snapshots
at word width `w` for a program of length `pLen` with `r` registers. -/
@[expose] public def additiveCertLen (pLen r w stepBound : ℕ) : ℕ :=
  additiveCertLenOfSize (Nat.size pLen) r w stepBound

/-- Binary polynomial-time computability of `additiveTraceSnapBoundOfSize` in
`((pcSize, r), w)`. -/
public theorem additiveTraceSnapBoundOfSize_polyTime :
    MultiTapeTM.ComputableInPolyTime
      (fun ⟨⟨pcSize, r⟩, w⟩ => additiveTraceSnapBoundOfSize pcSize r w)
      (encProd (encProd encNat encNat) encNat) encNat := by
  unfold additiveTraceSnapBoundOfSize
  fun_prop

/-- Binary polynomial-time computability of `additiveCertLenOfSize` in
`((pcSize, r), (w, stepBound))` (matching `additiveCertLen pLen r w stepBound` at
`pcSize = Nat.size pLen`). -/
public theorem additiveCertLen_polyTime :
    MultiTapeTM.ComputableInPolyTime
      (fun ⟨⟨pcSize, r⟩, ⟨w, stepBound⟩⟩ => additiveCertLenOfSize pcSize r w stepBound)
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat := by
  let encQ := encProd (encProd encNat encNat) (encProd encNat encNat)
  have h1 : MultiTapeTM.ComputableInPolyTime
      (fun ⟨snap, sb⟩ => 2 * sb * (2 * snap + 1) + 1) (encProd encNat encNat) encNat := by
    fun_prop
  have h2 : MultiTapeTM.ComputableInPolyTime
      (fun ⟨⟨pcSize, r⟩, ⟨w, _⟩⟩ => ((pcSize, r), w))
      encQ (encProd (encProd encNat encNat) encNat) := by fun_prop
  have h3 : MultiTapeTM.ComputableInPolyTime
      (fun ⟨⟨_, _⟩, ⟨_, sb⟩⟩ => sb) encQ encNat := by fun_prop
  exact (h1.comp ((additiveTraceSnapBoundOfSize_polyTime.comp h2).prod h3)).of_enc_eq
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

/-- Encoded bit-length bound on a valid `TraceSnap r`. -/
public theorem length_encTraceSnap_le {pLen r w : ℕ} (snap : TraceSnap r)
    (hpc : snap.pc ≤ pLen) (hregs : ∀ i, snap.regs i < 2 ^ w) :
    (encTraceSnap r snap).length ≤ additiveTraceSnapBound pLen r w := by
  have hpc_len : (encNat snap.pc).length ≤ Nat.size pLen := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hpc
  have hregs_len : (encFinFn r encNat snap.regs).length ≤ r * (2 * w + 1) :=
    length_encFinFn_le r encNat snap.regs fun i => length_encNat_le_of_lt_two_pow (hregs i)
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  dsimp only [additiveTraceSnapBound, additiveTraceSnapBoundOfSize]
  omega

/-! ### 3. Snapshot decoding, additive transitions, and trace validation -/

section TraceSteps

/-- Program- and register-count-independent raw snapshot representation `(pc, regs)`. -/
public structure RawSnap where
  /-- Control label `pc`. -/
  pc : ℕ
  /-- Register values stored as a list. -/
  regs : List ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `RawSnap` (bit-identical to `encTraceSnap r` on `toRawSnap`). -/
public enc_structure encRawSnap : RawSnap where
  pc : encNat, regs : (encList encNat)

/-- Convert a typed `TraceSnap r` into a `RawSnap`. -/
@[expose] public def toRawSnap {r : ℕ} (s : TraceSnap r) : RawSnap :=
  ⟨s.pc, List.ofFn s.regs⟩

/-- `encRawSnap (toRawSnap s)` is bit-identical to `encTraceSnap r s`. -/
public theorem encRawSnap_toRawSnap {r : ℕ} (s : TraceSnap r) :
    encRawSnap (toRawSnap s) = encTraceSnap r s := by
  rw [encRawSnap_apply, encRawSnapFields, MultiTapeTM.encProd_apply,
    encTraceSnap_apply, encTraceSnapFields, MultiTapeTM.encProd_apply, toRawSnap, encFinFn_apply]

/-- `encList encRawSnap` on `snaps.map toRawSnap` is bit-identical to `encList (encTraceSnap r)`.
-/
public theorem encList_toRawSnap {r : ℕ} (snaps : List (TraceSnap r)) :
    encList encRawSnap (snaps.map toRawSnap) = encList (encTraceSnap r) snaps := by
  induction snaps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, MultiTapeTM.encList_cons, encRawSnap_toRawSnap, ih]

/-- Shared total decoder for a raw snapshot of `r` registers from a framed bitstring. -/
@[expose] public def decodeRawSnap (r : ℕ) (bs : List Bool) : RawSnap :=
  ⟨ofBits (undelimit bs),
    (List.range r).map fun i => ofBits ((frames (dropDelimited bs)).getD i [])⟩

/-- Total decoder for a single `TraceSnap r`, projecting from `decodeRawSnap`. -/
@[expose] public def decodeTraceSnap (r : ℕ) (bs : List Bool) : TraceSnap r :=
  let raw := decodeRawSnap r bs
  ⟨raw.pc, fun i => raw.regs.getD i.val 0⟩

/-- Converting a decoded `TraceSnap r` to `RawSnap` agrees with `decodeRawSnap`. -/
public theorem toRawSnap_decodeTraceSnap (r : ℕ) (bs : List Bool) :
    toRawSnap (decodeTraceSnap r bs) = decodeRawSnap r bs := by
  simp only [toRawSnap, decodeTraceSnap, decodeRawSnap, RawSnap.mk.injEq, true_and]
  apply List.ext_getElem (by simp)
  intro _ _ _
  simp

/-- Decoding an encoded `TraceSnap r` recovers it exactly. -/
public theorem decodeTraceSnap_encTraceSnap (r : ℕ) (snap : TraceSnap r) :
    decodeTraceSnap r (encTraceSnap r snap) = snap := by
  rcases snap with ⟨pc, regs⟩
  dsimp only [decodeTraceSnap, decodeRawSnap]
  rw [encTraceSnap_apply, encTraceSnapFields, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, encFinFn_apply, frames_encList]
  have hpc : ofBits (encNat pc) = pc := ofBits_encNat pc
  congr 1
  funext i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  exact ofBits_encNat (regs i)

/-- Re-encoding a decoded `TraceSnap r` is linear in the raw frame length. -/
public theorem length_encTraceSnap_decode_le (r : ℕ) (bs : List Bool) :
    (encTraceSnap r (decodeTraceSnap r bs)).length ≤ (2 * r + 2) * bs.length + r + 1 := by
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  have hpc : (encNat (ofBits (undelimit bs))).length ≤ bs.length :=
    (length_encNat_ofBits_le _).trans (length_undelimit_le bs)
  have hregs : (encFinFn r encNat (decodeTraceSnap r bs).regs).length ≤ r * (2 * bs.length + 1) :=
    length_encFinFn_le r encNat _ fun i => by
      simp only [decodeTraceSnap, decodeRawSnap, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      exact (length_encNat_ofBits_le _).trans
        ((length_getD_frames_le (dropDelimited bs) i.val).trans (length_dropDelimited_le bs))
  dsimp only [decodeTraceSnap, decodeRawSnap] at hregs ⊢
  nlinarith

/-- `decodeTraceSnap r` is computable in polynomial time. -/
public theorem decodeTraceSnap_polyTime (r : ℕ) :
    MultiTapeTM.ComputableInPolyTime (decodeTraceSnap r) encBits (encTraceSnap r) := by
  open MultiTapeTM.ComputableInPolyTime in
  have hfr := computableInPolyTime_frames.comp
    (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
      fun _ => rfl).computableInPolyTime
  exact (encTraceSnap_mk_polyTime r
    (bitsToNat.comp (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
      fun _ => rfl).computableInPolyTime)
    (finFn fun i => bitsToNat.comp (listGetDWithInput hfr (const i.val) []))).of_enc_eq
    fun bs => congrArg (encTraceSnap r) (by
      dsimp only [decodeTraceSnap, decodeRawSnap]
      congr 1
      funext i
      simp [List.getD_eq_getElem?_getD, i.isLt])

/-- Every primitive operation in `Basis.additive` has arity `2`. -/
public theorem additiveOp_arity (f : Basis.additive.Op) : Basis.additive.Arity f = 2 := by
  rcases f with ⟨op, hop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> rfl

/-- Evaluate an additive ALU instruction on register values. -/
@[expose] public def additiveOpEval {r : ℕ} (f : Basis.additive.Op)
    (args : Fin (Basis.additive.Arity f) → Fin r) (regs : Fin r → ℕ) : ℕ :=
  let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
  let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
  if f.val = .bin .add then regs (args i0) + regs (args i1) else regs (args i0) - regs (args i1)

/-- Canonical `Basis.additive.interp` agrees with `additiveOpEval`. -/
public theorem additiveOp_interp_eq {r : ℕ} (w : ℕ) (f : Basis.additive.Op)
    (args : Fin (Basis.additive.Arity f) → Fin r) (regs : Fin r → ℕ) :
    Basis.additive.interp w f (regs ∘ args) = some (additiveOpEval f args regs) := by
  rcases f with ⟨op, hop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> rfl

/-- Tag-encoded, register-count-independent representation of an additive Word-RAM instruction. -/
public structure RawAddInstr where
  /-- Instruction opcode tag (`0`..`9` for valid additive ops, `10` for `rand`/out-of-bounds). -/
  tag : ℕ
  /-- Primary register index (destination or branch/store left operand). -/
  reg1 : ℕ
  /-- Secondary register index (source, address, or branch/ALU first operand). -/
  reg2 : ℕ
  /-- Tertiary register index (ALU second operand). -/
  reg3 : ℕ
  /-- Immediate constant or jump/branch target label. -/
  imm : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `RawAddInstr` (with unary register indices for list indexing). -/
public enc_structure encRawAddInstr : RawAddInstr where
  tag : encNat, reg1 : encUnary, reg2 : encUnary, reg3 : encUnary, imm : encNat

/-- Encode a typed `Instr .additive r` into a `RawAddInstr`. -/
@[expose] public def toRawInstr {r : ℕ} : Instr .additive r → RawAddInstr
  | .op (.const d v) => ⟨0, d.val, 0, 0, v⟩
  | .op (.copy d s) => ⟨1, d.val, s.val, 0, 0⟩
  | .op (.alu f d args) =>
    let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
    let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
    ⟨if f.val = .bin .add then 2 else 3, d.val, (args i0).val, (args i1).val, 0⟩
  | .op (.load d a) => ⟨4, d.val, a.val, 0, 0⟩
  | .op (.store a s) => ⟨5, a.val, s.val, 0, 0⟩
  | .jump t => ⟨6, 0, 0, 0, t⟩
  | .branch (.eq i j) t => ⟨7, i.val, j.val, 0, t⟩
  | .branch (.lt i j) t => ⟨8, i.val, j.val, 0, t⟩
  | .halt i => ⟨9, i.val, 0, 0, 0⟩
  | .rand _ _ => ⟨10, 0, 0, 0, 0⟩

/-- Look up an instruction in a raw program list at `pc`.
Admissible inputs have `pc < prog.length`; when `prog.length ≤ pc`, returns the sentinel invalid
instruction `⟨10, 0, 0, 0, 0⟩` (tag `10`). The typed verifier bridges `p[pc]?` to this lookup via
`rawProgLookup_map`. -/
@[expose] public def rawProgLookup (prog : List RawAddInstr) (pc : ℕ) : RawAddInstr :=
  prog.getD pc ⟨10, 0, 0, 0, 0⟩

/-- Looking up `pc` in `p.map toRawInstr` matches `p[pc]?`. -/
public theorem rawProgLookup_map {r : ℕ} (p : Program .additive r) (pc : ℕ) :
    rawProgLookup (p.map toRawInstr) pc =
      match p[pc]? with | none => ⟨10, 0, 0, 0, 0⟩ | some ins => toRawInstr ins := by
  rw [rawProgLookup, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[pc]? <;> rfl

/-- Shared raw register-writing instruction check for tags `0`..`4` (`0`: `const`, `1`: `copy`,
`2`: `add`, `3`: `sub`, `4`: `load`).

Input contract:
* Admissible opcode tags are `0`..`4`; tags `≥ 5` fall through to the `load` (`else`) branch, so
  general callers should dispatch through `rawCheckInstr` (which guards `ins.tag < 5`).
* Intended for bounded register indices `ins.reg1, ins.reg2, ins.reg3 < r` and exact-length
  snapshots `prev.regs.length = cur.regs.length = r`.
* Out-of-range behavior: `List.getD ... 0` returns `0` when an index is at least `regs.length`, and
  `prev.regs.set ins.reg1 newVal` leaves `prev.regs` unchanged when `prev.regs.length ≤ ins.reg1`.
* Typed verifier bridge: `checkInstr`, `checkInstr_const`, `checkInstr_copy`, `checkInstr_alu`,
  `checkInstr_load`, and `rawCheckInstr_eq_checkInstrAt` supply bounded `Fin r` indices and
  exact-length snapshots via `toRawInstr` and `toRawSnap`. -/
@[expose] public def rawCheckWrite (w : ℕ) (ins : RawAddInstr) (prev cur : RawSnap) : Bool :=
  let v2 := prev.regs.getD ins.reg2 0
  let v3 := prev.regs.getD ins.reg3 0
  let newVal :=
    if ins.tag = 0 then ins.imm
    else if ins.tag = 1 then v2
    else if ins.tag = 2 then v2 + v3
    else if ins.tag = 3 then v2 - v3
    else cur.regs.getD ins.reg1 0
  let fitsOk :=
    if ins.tag = 0 then decide (Fits w ins.imm)
    else if ins.tag = 1 then true
    else if ins.tag = 2 then decide (Fits w (v2 + v3))
    else if ins.tag = 3 then decide (Fits w (v2 - v3))
    else decide (Fits w v2)
  fitsOk && decide (cur.pc = prev.pc + 1) && decide (cur.regs = prev.regs.set ins.reg1 newVal)

/-- Shared raw control and store instruction check for tags `5`..`8` (`5`: `store`, `6`: `jump`,
`7`: `branch eq`, `8`: `branch lt`).

Input contract:
* Admissible opcode tags are `5`..`8`; all other tags (including `9` for `halt`, `10` for
  `rand`/out-of-bounds, and tags `< 5` or `> 10`) return `false`.
* Intended for bounded register indices `ins.reg1, ins.reg2 < r` and exact-length snapshots
  `prev.regs.length = cur.regs.length = r`.
* Out-of-range behavior: `List.getD ... 0` returns `0` when `ins.reg1` or `ins.reg2` is at least
  `prev.regs.length`.
* Typed verifier bridge: `checkInstr`, `checkInstr_store`, `checkInstr_jump`,
  `checkInstr_branch_eq`, `checkInstr_branch_lt`, `checkInstr_halt`, `checkInstr_rand`, and
  `rawCheckInstr_eq_checkInstrAt` supply bounded `Fin r` indices and exact-length snapshots via
  `toRawInstr` and `toRawSnap`. -/
@[expose] public def rawCheckCtrl (w : ℕ) (ins : RawAddInstr) (prev cur : RawSnap) : Bool :=
  let v1 := prev.regs.getD ins.reg1 0
  let v2 := prev.regs.getD ins.reg2 0
  let stepOk :=
    if ins.tag = 5 then decide (Fits w v1) && decide (cur.pc = prev.pc + 1)
    else if ins.tag = 6 then decide (cur.pc = ins.imm)
    else if ins.tag = 7 then decide (cur.pc = if v1 = v2 then ins.imm else prev.pc + 1)
    else if ins.tag = 8 then decide (cur.pc = if v1 < v2 then ins.imm else prev.pc + 1)
    else false
  stepOk && decide (cur.regs = prev.regs)

/-- Shared raw single-instruction transition check between `prev` and `cur`.

Input contract:
* Dispatches `ins.tag < 5` to `rawCheckWrite` (`0`..`4`: `const`, `copy`, `add`, `sub`, `load`) and
  `5 ≤ ins.tag` to `rawCheckCtrl` (`5`..`8`: `store`, `jump`, `branch eq`, `branch lt`; tag `9`
  `halt`, tag `10` `rand`/out-of-bounds, and any tag `> 10` return `false`).
* Intended for bounded register indices `ins.reg1, ins.reg2, ins.reg3 < r` and exact-length
  snapshots `prev.regs.length = cur.regs.length = r`.
* Out-of-range behavior: out-of-range `List.getD ... 0` reads return `0`, and out-of-range
  `List.set` leaves `prev.regs` unchanged.
* Typed verifier bridge: `checkInstr` and `rawCheckInstr_eq_checkInstrAt` supply bounded `Fin r`
  indices and exact-length snapshots via `toRawInstr` and `toRawSnap`. -/
@[expose] public def rawCheckInstr (w : ℕ) (ins : RawAddInstr) (prev cur : RawSnap) : Bool :=
  if ins.tag < 5 then rawCheckWrite w ins prev cur else rawCheckCtrl w ins prev cur

/-- Shared raw memory-event extractor for `load` (tag `4`) and `store` (tag `5`).

Input contract:
* Admissible memory-access tags are `4` (`load`, read event) and `5` (`store`, write event); all
  other tags return `[]`.
* Intended for bounded register indices `ins.reg1, ins.reg2 < r` and exact-length snapshots
  `prev.regs.length = cur.regs.length = r`.
* Out-of-range behavior: out-of-range `List.getD ... 0` reads return `0`.
* Typed verifier bridge: `stepMemEvents`, `stepMemEvents_load`, `stepMemEvents_store`, and
  `rawStepMemEvents_eq` supply bounded `Fin r` indices and exact-length snapshots via `toRawInstr`
  and `toRawSnap`. -/
@[expose] public def rawStepMemEvents (time : ℕ) (ins : RawAddInstr) (prev cur : RawSnap) :
    List MemEvent :=
  if ins.tag = 4 then [⟨prev.regs.getD ins.reg2 0, time, false, cur.regs.getD ins.reg1 0⟩]
  else if ins.tag = 5 then [⟨prev.regs.getD ins.reg1 0, time, true, prev.regs.getD ins.reg2 0⟩]
  else []

/-- Shared raw halt output-register extractor for tag `9` (`halt`).

Input contract:
* Returns `some (last.regs.getD ins.reg1 0)` when `ins.tag = 9`, and `none` for every other tag
  (including `10` for `rand`/out-of-bounds).
* Intended for a bounded register index `ins.reg1 < r` and exact-length snapshot
  `last.regs.length = r`.
* Out-of-range behavior: when `ins.tag = 9` and `last.regs.length ≤ ins.reg1`, `List.getD ... 0`
  defaults to `0` so the result is `some 0`.
* Typed verifier bridge: `haltOutputRegAt`, `haltOutputRegAt_eq`, and `rawHaltOutputReg_eq` supply
  bounded `Fin r` indices and exact-length snapshots via `toRawInstr` and `toRawSnap`. -/
@[expose] public def rawHaltOutputReg (ins : RawAddInstr) (last : RawSnap) : Option ℕ :=
  if ins.tag = 9 then some (last.regs.getD ins.reg1 0) else none

/-- Check local register-and-PC consistency of one instruction between `prev` and `cur`,
delegating to the shared raw instruction checker `rawCheckInstr`. -/
@[expose] public def checkInstr {r : ℕ} (w : ℕ) (ins : Instr .additive r)
    (prev cur : TraceSnap r) : Bool :=
  rawCheckInstr w (toRawInstr ins) (toRawSnap prev) (toRawSnap cur)

/-- Memory event emitted by a single `load` or `store` instruction at timestamp `time`,
delegating to the shared raw extractor `rawStepMemEvents`. -/
@[expose] public def stepMemEvents {r : ℕ} (time : ℕ) (ins : Instr .additive r)
    (prev cur : TraceSnap r) : List MemEvent :=
  rawStepMemEvents time (toRawInstr ins) (toRawSnap prev) (toRawSnap cur)

/-- Typed equation for `checkInstr` on `const`. -/
@[simp] public theorem checkInstr_const {r : ℕ} (w : ℕ) (d : Fin r) (v : ℕ)
    (prev cur : TraceSnap r) :
    checkInstr w (.op (.const d v)) prev cur =
      (decide (Fits w v) && decide (cur.pc = prev.pc + 1) &&
        decide (cur.regs = Function.update prev.regs d v)) := by
  rw [Bool.eq_iff_iff]
  dsimp only [checkInstr, rawCheckInstr, rawCheckWrite, toRawInstr, toRawSnap]
  simp [List.set_ofFn]

/-- Typed equation for `checkInstr` on `copy`. -/
@[simp] public theorem checkInstr_copy {r : ℕ} (w : ℕ) (d s : Fin r)
    (prev cur : TraceSnap r) :
    checkInstr w (.op (.copy d s)) prev cur =
      (decide (cur.pc = prev.pc + 1) &&
        decide (cur.regs = Function.update prev.regs d (prev.regs s))) := by
  rw [Bool.eq_iff_iff]
  dsimp only [checkInstr, rawCheckInstr, rawCheckWrite, toRawInstr, toRawSnap]
  simp [List.set_ofFn]

/-- Typed equation for `checkInstr` on `alu`. -/
@[simp] public theorem checkInstr_alu {r : ℕ} (w : ℕ) (f : Basis.additive.Op) (d : Fin r)
    (args : Fin (Basis.additive.Arity f) → Fin r) (prev cur : TraceSnap r) :
    checkInstr w (.op (.alu f d args)) prev cur =
      (decide (Fits w (additiveOpEval f args prev.regs)) && decide (cur.pc = prev.pc + 1) &&
        decide (cur.regs = Function.update prev.regs d (additiveOpEval f args prev.regs))) := by
  rw [Bool.eq_iff_iff]
  dsimp only [checkInstr, rawCheckInstr, rawCheckWrite, toRawInstr, toRawSnap, additiveOpEval]
  by_cases hadd : f.val = .bin .add <;> simp [hadd, List.set_ofFn]

/-- Typed equation for `checkInstr` on `load`. -/
@[simp] public theorem checkInstr_load {r : ℕ} (w : ℕ) (d a : Fin r)
    (prev cur : TraceSnap r) :
    checkInstr w (.op (.load d a)) prev cur =
      (decide (Fits w (prev.regs a)) && decide (cur.pc = prev.pc + 1) &&
        decide (cur.regs = Function.update prev.regs d (cur.regs d))) := by
  rw [Bool.eq_iff_iff]
  dsimp only [checkInstr, rawCheckInstr, rawCheckWrite, toRawInstr, toRawSnap]
  simp [List.set_ofFn]

/-- Typed equation for `checkInstr` on `store`. -/
@[simp] public theorem checkInstr_store {r : ℕ} (w : ℕ) (a s : Fin r)
    (prev cur : TraceSnap r) :
    checkInstr w (.op (.store a s)) prev cur =
      (decide (Fits w (prev.regs a)) && decide (cur.pc = prev.pc + 1) &&
        decide (cur.regs = prev.regs)) := by
  rw [Bool.eq_iff_iff]
  dsimp only [checkInstr, rawCheckInstr, rawCheckCtrl, toRawInstr, toRawSnap]
  simp

/-- Typed equation for `checkInstr` on `jump`. -/
@[simp] public theorem checkInstr_jump {r : ℕ} (w t : ℕ) (prev cur : TraceSnap r) :
    checkInstr w (.jump t) prev cur = (decide (cur.pc = t) && decide (cur.regs = prev.regs)) := by
  rw [Bool.eq_iff_iff]
  dsimp only [checkInstr, rawCheckInstr, rawCheckCtrl, toRawInstr, toRawSnap]
  simp

/-- Typed equation for `checkInstr` on `branch (.eq i j) t`. -/
@[simp] public theorem checkInstr_branch_eq {r : ℕ} (w : ℕ) (i j : Fin r) (t : ℕ)
    (prev cur : TraceSnap r) :
    checkInstr w (.branch (.eq i j) t) prev cur =
      (decide (cur.pc = if prev.regs i = prev.regs j then t else prev.pc + 1) &&
        decide (cur.regs = prev.regs)) := by
  rw [Bool.eq_iff_iff]
  simp [checkInstr, rawCheckInstr, rawCheckCtrl, toRawInstr, toRawSnap]

/-- Typed equation for `checkInstr` on `branch (.lt i j) t`. -/
@[simp] public theorem checkInstr_branch_lt {r : ℕ} (w : ℕ) (i j : Fin r) (t : ℕ)
    (prev cur : TraceSnap r) :
    checkInstr w (.branch (.lt i j) t) prev cur =
      (decide (cur.pc = if prev.regs i < prev.regs j then t else prev.pc + 1) &&
        decide (cur.regs = prev.regs)) := by
  rw [Bool.eq_iff_iff]
  simp [checkInstr, rawCheckInstr, rawCheckCtrl, toRawInstr, toRawSnap]

/-- Typed equation for `checkInstr` on `halt`. -/
@[simp] public theorem checkInstr_halt {r : ℕ} (w : ℕ) (i : Fin r) (prev cur : TraceSnap r) :
    checkInstr w (.halt i) prev cur = false := rfl

/-- Typed equation for `checkInstr` on `rand`. -/
@[simp] public theorem checkInstr_rand {r : ℕ} (w : ℕ) (d s : Fin r) (prev cur : TraceSnap r) :
    checkInstr w (.rand d s) prev cur = false := rfl

/-- Typed equation for `stepMemEvents` on `load`. -/
@[simp] public theorem stepMemEvents_load {r : ℕ} (time : ℕ) (d a : Fin r)
    (prev cur : TraceSnap r) :
    stepMemEvents time (.op (.load d a)) prev cur = [⟨prev.regs a, time, false, cur.regs d⟩] := by
  simp [stepMemEvents, rawStepMemEvents, toRawInstr, toRawSnap]

/-- Typed equation for `stepMemEvents` on `store`. -/
@[simp] public theorem stepMemEvents_store {r : ℕ} (time : ℕ) (a s : Fin r)
    (prev cur : TraceSnap r) :
    stepMemEvents time (.op (.store a s)) prev cur = [⟨prev.regs a, time, true, prev.regs s⟩] := by
  simp [stepMemEvents, rawStepMemEvents, toRawInstr, toRawSnap]

/-- Typed equation for `stepMemEvents` on `const`. -/
@[simp] public theorem stepMemEvents_const {r : ℕ} (time : ℕ) (d : Fin r) (v : ℕ)
    (prev cur : TraceSnap r) : stepMemEvents time (.op (.const d v)) prev cur = [] := rfl

/-- Typed equation for `stepMemEvents` on `copy`. -/
@[simp] public theorem stepMemEvents_copy {r : ℕ} (time : ℕ) (d s : Fin r)
    (prev cur : TraceSnap r) : stepMemEvents time (.op (.copy d s)) prev cur = [] := rfl

/-- Typed equation for `stepMemEvents` on `alu`. -/
@[simp] public theorem stepMemEvents_alu {r : ℕ} (time : ℕ) (f : Basis.additive.Op) (d : Fin r)
    (args : Fin (Basis.additive.Arity f) → Fin r) (prev cur : TraceSnap r) :
    stepMemEvents time (.op (.alu f d args)) prev cur = [] := by
  by_cases hadd : f.val = .bin .add <;> simp [stepMemEvents, rawStepMemEvents, toRawInstr, hadd]

/-- Typed equation for `stepMemEvents` on `jump`. -/
@[simp] public theorem stepMemEvents_jump {r : ℕ} (time t : ℕ) (prev cur : TraceSnap r) :
    stepMemEvents time (.jump t) prev cur = [] := rfl

/-- Typed equation for `stepMemEvents` on `branch`. -/
@[simp] public theorem stepMemEvents_branch {r : ℕ} (time : ℕ) (c : Cond r) (t : ℕ)
    (prev cur : TraceSnap r) : stepMemEvents time (.branch c t) prev cur = [] := by
  cases c <;> rfl

/-- Typed equation for `stepMemEvents` on `halt`. -/
@[simp] public theorem stepMemEvents_halt {r : ℕ} (time : ℕ) (i : Fin r)
    (prev cur : TraceSnap r) : stepMemEvents time (.halt i) prev cur = [] := rfl

/-- Typed equation for `stepMemEvents` on `rand`. -/
@[simp] public theorem stepMemEvents_rand {r : ℕ} (time : ℕ) (d s : Fin r)
    (prev cur : TraceSnap r) : stepMemEvents time (.rand d s) prev cur = [] := rfl

/-- Dispatch `f` on the instruction of `p` at index `pc - idx`, or return `dflt`. -/
@[expose] public def dispatchInstrAt {r : ℕ} {β : Type} (pc : ℕ) (dflt : β)
    (f : Instr .additive r → β) : ℕ → List (Instr .additive r) → β
  | _, [] => dflt
  | idx, ins :: rest => if pc = idx then f ins else dispatchInstrAt pc dflt f (idx + 1) rest

private theorem dispatchInstrAt_eq {r : ℕ} {β : Type} (pc : ℕ) (dflt : β)
    (f : Instr .additive r → β) : ∀ (idx : ℕ) (p : List (Instr .additive r)),
    dispatchInstrAt pc dflt f idx p =
      if idx ≤ pc then match p[pc - idx]? with | none => dflt | some ins => f ins else dflt
  | _, [] => by simp [dispatchInstrAt]
  | idx, ins :: rest => by
    unfold dispatchInstrAt
    by_cases hpc : pc = idx
    · subst hpc
      simp
    · simp only [hpc, ↓reduceIte, dispatchInstrAt_eq pc dflt f (idx + 1) rest]
      by_cases hle : idx ≤ pc
      · have : idx + 1 ≤ pc := by omega
        have hsub : pc - idx = (pc - (idx + 1)) + 1 := by omega
        simp [hle, this, hsub]
      · simp [hle, show ¬ (idx + 1 ≤ pc) by omega]

private theorem dispatchInstrAt_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {r : ℕ} {pc : α → ℕ}
    (hpc : MultiTapeTM.ComputableInPolyTime pc encIn encNat) (dflt : β)
    {f : Instr .additive r → α → β}
    (hf : ∀ ins, MultiTapeTM.ComputableInPolyTime (f ins) encIn encOut) (idx : ℕ)
    (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime
      (fun a => dispatchInstrAt (pc a) dflt (fun ins => f ins a) idx p) encIn encOut := by
  induction p generalizing idx with
  | nil => exact MultiTapeTM.ComputableInPolyTime.const dflt
  | cons ins rest ih =>
    exact ((MultiTapeTM.ComputableInPolyTime.decide_eq' hpc
      (MultiTapeTM.ComputableInPolyTime.const idx)).ite' (hf ins) (ih (idx + 1))).of_enc_eq
      fun a => congrArg encOut
        (by rw [dispatchInstrAt.eq_def]; by_cases h : pc a = idx <;> simp [h])

/-- Dispatch `checkInstr` at `prev.pc`. -/
public abbrev checkInstrAt {r : ℕ} (w : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : Bool :=
  dispatchInstrAt prev.pc false (fun ins => checkInstr w ins prev cur) idx p

/-- Dispatch `stepMemEvents` at `prev.pc`. -/
public abbrev stepMemEventsAt {r : ℕ} (time : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : List MemEvent :=
  dispatchInstrAt prev.pc [] (fun ins => stepMemEvents time ins prev cur) idx p

/-- Extract the halted output register value if `last.pc` points to a `.halt i` instruction,
delegating to the shared raw extractor `rawHaltOutputReg`. -/
public abbrev haltOutputRegAt {r : ℕ} (last : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : Option ℕ :=
  dispatchInstrAt last.pc none
    (fun ins => rawHaltOutputReg (toRawInstr ins) (toRawSnap last)) idx p

public theorem checkInstrAt_eq {r : ℕ} (w : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : checkInstrAt w prev cur idx p =
      if idx ≤ prev.pc then match p[prev.pc - idx]? with
        | none => false | some ins => checkInstr w ins prev cur else false :=
  dispatchInstrAt_eq prev.pc false _ idx p

public theorem stepMemEventsAt_eq {r : ℕ} (time : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : stepMemEventsAt time prev cur idx p =
      if idx ≤ prev.pc then match p[prev.pc - idx]? with
        | none => [] | some ins => stepMemEvents time ins prev cur else [] :=
  dispatchInstrAt_eq prev.pc [] _ idx p

private theorem rawHaltOutputReg_toRaw {r : ℕ} (ins : Instr .additive r) (last : TraceSnap r) :
    rawHaltOutputReg (toRawInstr ins) (toRawSnap last) =
      match ins with | .halt i => some (last.regs i) | _ => none := by
  rcases ins with (o | _ | c | i | _) <;> try rfl
  · rcases o with (_ | _ | ⟨f, _, _⟩ | _ | _) <;> try rfl
    by_cases hadd : f.val = .bin .add <;> simp [rawHaltOutputReg, toRawInstr, hadd]
  · cases c <;> rfl
  · simp [rawHaltOutputReg, toRawInstr, toRawSnap]

public theorem haltOutputRegAt_eq {r : ℕ} (last : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : haltOutputRegAt last idx p =
      if idx ≤ last.pc then match p[last.pc - idx]? with
        | some (.halt i) => some (last.regs i) | _ => none else none := by
  rw [haltOutputRegAt, dispatchInstrAt_eq]
  split_ifs with h
  · cases p[last.pc - idx]? with
    | none => rfl
    | some ins =>
      dsimp only
      rw [rawHaltOutputReg_toRaw]
      cases ins <;> rfl
  · rfl

/-- Raw instruction check at `prev.pc` agrees with `checkInstrAt`. -/
public theorem rawCheckInstr_eq_checkInstrAt {r : ℕ} (p : Program .additive r)
    (w : ℕ) (prev cur : TraceSnap r) :
    rawCheckInstr w (rawProgLookup (p.map toRawInstr) prev.pc)
      (toRawSnap prev) (toRawSnap cur) = checkInstrAt w prev cur 0 p := by
  rw [checkInstrAt_eq, rawProgLookup_map]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases p[prev.pc]? <;> rfl

/-- Raw memory-event extraction at `prev.pc` agrees with `stepMemEventsAt`. -/
public theorem rawStepMemEvents_eq {r : ℕ} (p : Program .additive r)
    (time : ℕ) (prev cur : TraceSnap r) :
    rawStepMemEvents time (rawProgLookup (p.map toRawInstr) prev.pc)
      (toRawSnap prev) (toRawSnap cur) = stepMemEventsAt time prev cur 0 p := by
  rw [stepMemEventsAt_eq, rawProgLookup_map]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases p[prev.pc]? <;> rfl

/-- Raw halt-register extraction at `last.pc` agrees with `haltOutputRegAt`. -/
public theorem rawHaltOutputReg_eq {r : ℕ} (p : Program .additive r) (last : TraceSnap r) :
    rawHaltOutputReg (rawProgLookup (p.map toRawInstr) last.pc) (toRawSnap last) =
      haltOutputRegAt last 0 p := by
  rw [haltOutputRegAt, dispatchInstrAt_eq, rawProgLookup_map]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases p[last.pc]? <;> rfl

private theorem checkInstr_polyTime {r : ℕ} (ins : Instr .additive r) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => checkInstr q.1 ins q.2.1 q.2.2)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) encBool := by
  open MultiTapeTM.ComputableInPolyTime in
  have hw := fst encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hps := snd encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hprev := (fst (encTraceSnap r) (encTraceSnap r)).comp hps
  have hcur := (snd (encTraceSnap r) (encTraceSnap r)).comp hps
  have hppc := encTraceSnap_pc_polyTime r hprev
  have hpregs := encTraceSnap_regs_polyTime r hprev
  have hcpc := encTraceSnap_pc_polyTime r hcur
  have hcregs := encTraceSnap_regs_polyTime r hcur
  have hpc_succ := decide_eq' hcpc (binary_add' hppc (const 1))
  have hreg_eq := decide_eq' hcregs hpregs
  let getP (i : Fin r) := (finFn_apply encNat i).comp hpregs
  cases ins with
  | op o =>
    cases o with
    | const d v =>
      simp only [checkInstr_const]
      exact bool_and' (bool_and' (nat_fits_polyTime hw (const v)) hpc_succ)
        (decide_eq' hcregs (finVec_update_polyTime hpregs (const v) d))
    | copy d s =>
      simp only [checkInstr_copy]
      exact bool_and' hpc_succ (decide_eq' hcregs (finVec_update_polyTime hpregs (getP s) d))
    | alu f d args =>
      simp only [checkInstr_alu]
      have hval : TMPoly
          (fun q : ℕ × (TraceSnap r × TraceSnap r) => additiveOpEval f args q.2.1.regs)
          (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) encNat := by
        by_cases hadd : f.val = .bin .add
        · simp only [additiveOpEval, hadd, ↓reduceIte]
          exact binary_add' (getP (args _)) (getP (args _))
        · simp only [additiveOpEval, hadd, ↓reduceIte]
          exact binary_sub' (getP (args _)) (getP (args _))
      exact bool_and' (bool_and' (nat_fits_polyTime hw hval) hpc_succ)
        (decide_eq' hcregs (finVec_update_polyTime hpregs hval d))
    | load d a =>
      simp only [checkInstr_load]
      exact bool_and' (bool_and' (nat_fits_polyTime hw (getP a)) hpc_succ)
        (decide_eq' hcregs
          (finVec_update_polyTime hpregs ((finFn_apply encNat d).comp hcregs) d))
    | store a _ =>
      simp only [checkInstr_store]
      exact bool_and' (bool_and' (nat_fits_polyTime hw (getP a)) hpc_succ) hreg_eq
  | jump t =>
    simp only [checkInstr_jump]
    exact bool_and' (decide_eq' hcpc (const t)) hreg_eq
  | branch c t =>
    cases c with
    | eq i j =>
      simp only [checkInstr_branch_eq]
      exact bool_and' (decide_eq' hcpc (((decide_eq' (getP i) (getP j)).ite' (const t)
        (binary_add' hppc (const 1))).of_enc_eq fun _ => congrArg encNat (by simp))) hreg_eq
    | lt i j =>
      simp only [checkInstr_branch_lt]
      exact bool_and' (decide_eq' hcpc (((binary_lt' (getP i) (getP j)).ite' (const t)
        (binary_add' hppc (const 1))).of_enc_eq fun _ => congrArg encNat (by simp))) hreg_eq
  | halt _ | rand _ _ => exact const false

public theorem checkInstrAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => checkInstrAt q.1 q.2.1 q.2.2 idx p)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) encBool :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r (by fun_prop)) false checkInstr_polyTime
    idx p

private theorem stepMemEvents_polyTime {r : ℕ} (ins : Instr .additive r) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => stepMemEvents q.1 ins q.2.1 q.2.2)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) (encList encMemEvent) := by
  open MultiTapeTM.ComputableInPolyTime in
  have ht := fst encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hpregs := encTraceSnap_regs_polyTime r ((fst (encTraceSnap r) (encTraceSnap r)).comp
    (snd encNat (encProd (encTraceSnap r) (encTraceSnap r))))
  have hcregs := encTraceSnap_regs_polyTime r ((snd (encTraceSnap r) (encTraceSnap r)).comp
    (snd encNat (encProd (encTraceSnap r) (encTraceSnap r))))
  cases ins with
  | op o =>
    cases o with
    | load d a =>
      simp only [stepMemEvents_load]
      exact (encMemEvent_mk_polyTime ((finFn_apply encNat a).comp hpregs) ht
        (const false) ((finFn_apply encNat d).comp hcregs)).cons' (const [])
    | store a s =>
      simp only [stepMemEvents_store]
      exact (encMemEvent_mk_polyTime ((finFn_apply encNat a).comp hpregs) ht
        (const true) ((finFn_apply encNat s).comp hpregs)).cons' (const [])
    | alu _ _ _ =>
      simp only [stepMemEvents_alu]
      exact const []
    | _ => exact const []
  | branch _ _ =>
    simp only [stepMemEvents_branch]
    exact const []
  | _ => exact const []

public theorem stepMemEventsAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => stepMemEventsAt q.1 q.2.1 q.2.2 idx p)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) (encList encMemEvent) :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r (by fun_prop)) [] stepMemEvents_polyTime
    idx p

public theorem haltOutputRegAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime (fun s : TraceSnap r => haltOutputRegAt s idx p)
      (encTraceSnap r) (encOption encNat) :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r MultiTapeTM.ComputableInPolyTime.id') none
    (fun ins => by
      simp only [rawHaltOutputReg_toRaw]
      cases ins with
      | halt i =>
        open MultiTapeTM.ComputableInPolyTime in
        exact ((optionSome encNat).comp ((finFn_apply encNat i).comp
          (encTraceSnap_regs_polyTime r id'))).of_enc_eq fun _ => rfl
      | _ => exact MultiTapeTM.ComputableInPolyTime.const none) idx p

/-- All-zero snapshot `⟨0, fun _ => 0⟩`. -/
@[expose] public def zeroSnap (r : ℕ) : TraceSnap r := ⟨0, fun _ => 0⟩

/-- Streaming fold state for `checkTraceAndHalt`. -/
public structure StepCheckState (r : ℕ) where
  /-- Word bit-width `w` of the simulated Word-RAM. -/
  w : ℕ
  /-- Upper bound on the number of trace steps. -/
  stepBound : ℕ
  /-- Whether all transitions checked so far are valid. -/
  ok : Bool
  /-- Whether at least one snapshot has been consumed. -/
  started : Bool
  /-- Number of transitions checked so far. -/
  stepIdx : ℕ
  /-- Most recently consumed trace snapshot. -/
  prev : TraceSnap r

/-- Framed tuple encoding of `StepCheckState r`. -/
public enc_structure encStepCheckState (r : ℕ) : StepCheckState r where
  w : encNat, stepBound : encNat, ok : encBool, started : encBool, stepIdx : encNat,
  prev : (encTraceSnap r)

/-- Single-snapshot transition of the trace checker fold. -/
@[expose] public def stepCheckStep {r : ℕ} (p : Program .additive r)
    (st : StepCheckState r) (cur : TraceSnap r) : StepCheckState r :=
  if !st.started then
    let isInit := decide (cur.pc = 0) && decide (cur.regs = fun _ => 0) &&
      decide (0 < st.stepBound)
    { st with ok := st.ok && isInit, started := true, stepIdx := 0, prev := cur }
  else if st.stepIdx + 1 < st.stepBound then
    let stepOk := checkInstrAt st.w st.prev cur 0 p
    { st with ok := st.ok && stepOk, stepIdx := st.stepIdx + 1, prev := cur }
  else { st with ok := false, prev := cur }

/-- Single-pass check of initial state, local step transitions, length bound, and halting register.
-/
@[expose] public def checkTraceAndHalt {r : ℕ} (p : Program .additive r) (w stepBound : ℕ)
    (snaps : List (TraceSnap r)) : Option ℕ :=
  let fin := snaps.foldl (stepCheckStep p) ⟨w, stepBound, true, false, 0, zeroSnap r⟩
  if fin.started && fin.ok then haltOutputRegAt fin.prev 0 p else none

private theorem stepCheck_foldl_tail {r : ℕ} (p : Program .additive r) (w stepBound : ℕ) :
    ∀ (rest : List (TraceSnap r)) (ok : Bool) (idx : ℕ) (prev : TraceSnap r), idx < stepBound →
      let fin := rest.foldl (stepCheckStep p) ⟨w, stepBound, ok, true, idx, prev⟩
      fin.started = true ∧ (fin.ok = true ↔ ok = true ∧ idx + rest.length < stepBound ∧
        (∀ k (hk : k < rest.length),
          checkInstrAt w ((prev :: rest)[k]'(by simp; omega)) rest[k] 0 p = true)) ∧
      fin.prev = (prev :: rest).getLast (List.cons_ne_nil prev rest)
  | [], ok, idx, prev, hidx =>
    ⟨rfl, ⟨fun h => ⟨h, by simpa using hidx, fun _ hk => by simp at hk⟩, fun ⟨h, _, _⟩ => h⟩, rfl⟩
  | a :: t, ok, idx, prev, hidx => by
    rw [List.foldl_cons]
    by_cases hlt : idx + 1 < stepBound
    · simp only [stepCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
      obtain ⟨hstart, hok_iff, hprev⟩ :=
        stepCheck_foldl_tail p w stepBound t (ok && checkInstrAt w prev a 0 p) (idx + 1) a hlt
      refine ⟨hstart, ?_, by rw [hprev]; simp [List.getLast_cons (List.cons_ne_nil a t)]⟩
      rw [hok_iff]
      simp only [Bool.and_eq_true, List.length_cons]
      refine ⟨fun ⟨⟨hok, ha⟩, _, htail⟩ => ⟨hok, by omega, fun k hk => ?_⟩,
        fun ⟨hok, _, hall⟩ => ⟨⟨hok, hall 0 (by omega)⟩, by omega,
          fun k hk => hall (k + 1) (by omega)⟩⟩
      cases k with
      | zero => exact ha
      | succ k => exact htail k (by omega)
    · simp only [stepCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
      obtain ⟨hstart, hok_iff, hprev⟩ := stepCheck_foldl_tail p w stepBound t false idx a hidx
      refine ⟨hstart, ?_, by rw [hprev]; simp [List.getLast_cons (List.cons_ne_nil a t)]⟩
      rw [hok_iff]
      simp only [Bool.false_eq_true, false_and, false_iff, not_and, List.length_cons]
      intro _ _
      omega

/-- Characterization of when `checkTraceAndHalt` accepts a snapshot list with output `v`. -/
public theorem checkTraceAndHalt_eq_some_iff {r : ℕ} (p : Program .additive r)
    (w stepBound : ℕ) (snaps : List (TraceSnap r)) (v : ℕ) :
    checkTraceAndHalt p w stepBound snaps = some v ↔
      ∃ (hne : snaps ≠ []), snaps.length ≤ stepBound ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0 ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = (fun _ => 0) ∧
        (∀ k (hk : k + 1 < snaps.length),
          checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
        haltOutputRegAt (snaps.getLast hne) 0 p = some v := by
  unfold checkTraceAndHalt
  cases snaps with
  | nil => simp
  | cons s0 rest =>
    rw [List.foldl_cons]
    let ok0 := decide (s0.pc = 0) && decide (s0.regs = fun _ => 0) && decide (0 < stepBound)
    rw [show stepCheckStep p ⟨w, stepBound, true, false, 0, zeroSnap r⟩ s0 =
      ⟨w, stepBound, ok0, true, 0, s0⟩ by simp [stepCheckStep, ok0]]
    by_cases hpos : 0 < stepBound
    · obtain ⟨hstart, hok_iff, hprev⟩ := stepCheck_foldl_tail p w stepBound rest ok0 0 s0 hpos
      simp only [hstart, Bool.true_and, hprev]
      by_cases hok : (rest.foldl (stepCheckStep p) ⟨w, stepBound, ok0, true, 0, s0⟩).ok = true
      · simp only [hok, ↓reduceIte]
        rw [hok_iff] at hok
        simp only [ok0, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at hok
        exact ⟨fun h => ⟨List.cons_ne_nil s0 rest, by simp only [List.length_cons]; omega,
          hok.1.1.1, hok.1.1.2, fun k hk =>
            hok.2.2 k (by simp only [List.length_cons] at hk; omega),
          h⟩, fun ⟨_, _, _, _, _, hh⟩ => hh⟩
      · simp only [hok, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨_, hlen, hpc0, hregs0, hsteps, _⟩
        simp only [List.getElem_cons_zero] at hpc0 hregs0
        exact hok (hok_iff.mpr ⟨by simp [ok0, hpc0, hregs0, hpos],
          by simp only [List.length_cons] at hlen; omega,
          fun k hk => hsteps k (by simp only [List.length_cons]; omega)⟩)
    · have hok_false : ∀ (xs : List (TraceSnap r)) (st : StepCheckState r),
          st.ok = false → (xs.foldl (stepCheckStep p) st).ok = false := by
        intro xs
        induction xs with
        | nil => exact fun _ h => h
        | cons _ _ ih =>
          intro st h
          rw [List.foldl_cons]
          exact ih _ (by simp only [stepCheckStep]; split_ifs <;> simp [h])
      have hf := hok_false rest ⟨w, stepBound, ok0, true, 0, s0⟩ (by simp [ok0, hpos])
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        not_exists, not_and]
      intro _ hlen
      simp at hlen
      omega

end TraceSteps

/-! ### 4. Memory event streams, radix-sort keys, and unified verifier -/

section MemEvents

/-- Emit memory events for an array stored at `base` (length at `base`, element `j` at `base+1+j`).
-/
@[expose] public def memBlockEvents (base time : ℕ) (isWrite : Bool) (xs : List ℕ) :
    List MemEvent :=
  (xs.zipIdx 0).map (fun p => ⟨base + 1 + p.2, time, isWrite, p.1⟩) ++
    [⟨base, time, isWrite, xs.length⟩]

/-- Initial input memory write events at timestamp `0`. -/
public abbrev initMemEvents (input : List ℕ) : List MemEvent :=
  memBlockEvents 0 0 true input

/-- Final output-array read events at timestamp `time`. -/
public abbrev listOutEvents (v time : ℕ) (outList : List ℕ) : List MemEvent :=
  memBlockEvents v time false outList

/-- Auxiliary streaming accumulator for memory events emitted across consecutive trace snapshots. -/
@[expose] public def traceMemEventsAux {r : ℕ} (p : Program .additive r) :
    Bool → ℕ → TraceSnap r → List (TraceSnap r) → List MemEvent
  | _, _, _, [] => []
  | false, _, _, cur :: rest => traceMemEventsAux p true 0 cur rest
  | true, idx, prev, cur :: rest =>
    stepMemEventsAt (idx + 1) prev cur 0 p ++ traceMemEventsAux p true (idx + 1) cur rest

/-- Memory access events emitted across a list of execution trace snapshots. -/
@[expose] public def traceMemEvents {r : ℕ} (p : Program .additive r) (snaps : List (TraceSnap r)) :
    List MemEvent :=
  traceMemEventsAux p false 0 (zeroSnap r) snaps

/-- LSB radix-sort key `(time, addr)` for a memory event with `bt`-bit padded timestamp. -/
@[expose] public def memEventKey (bt : ℕ) (e : MemEvent) : List Bool :=
  padBits bt (Nat.bits e.time) ++ Nat.bits e.addr

/-- Value of `memEventKey bt e` under `evalBits (bt + w)` is `e.time + 2 ^ bt * e.addr`. -/
public theorem evalBits_memEventKey {bt w : ℕ} {e : MemEvent}
    (ht : e.time < 2 ^ bt) (ha : e.addr < 2 ^ w) :
    evalBits (bt + w) (memEventKey bt e) = e.time + 2 ^ bt * e.addr := by
  rw [memEventKey, evalBits_append w (length_padBits bt _), evalBits_padBits_bits bt e.time ht,
    evalBits_bits w e.addr ha]

/-- Sort memory events stably by `(addr, time)` via LSB radix sort on `bt + w` bits. -/
@[expose] public def sortMemEvents (bt w : ℕ) (events : List MemEvent) : List MemEvent :=
  (radixSortLSB (bt + w) (events.map fun e => (memEventKey bt e, e))).map Prod.snd

/-- Streaming state for verifying memory read/write consistency over `(addr, time)`-sorted
events. -/
public structure MemScanState where
  /-- Whether all memory events scanned so far are read/write consistent. -/
  ok : Bool
  /-- Whether at least one memory event has been scanned. -/
  hasPrev : Bool
  /-- Address of the most recently scanned memory event. -/
  prevAddr : ℕ
  /-- Active memory value at `prevAddr` after the most recent event. -/
  prevVal : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `MemScanState`. -/
public enc_structure encMemScanState : MemScanState where
  ok : encBool, hasPrev : encBool, prevAddr : encNat, prevVal : encNat

/-- Single-event transition of the sorted memory-consistency scan. -/
@[expose] public def memScanNext (st : MemScanState) (e : MemEvent) : MemScanState :=
  let curVal := if st.hasPrev && decide (st.prevAddr = e.addr) then st.prevVal else 0
  if e.isWrite then ⟨st.ok, true, e.addr, e.val⟩
  else ⟨st.ok && decide (e.val = curVal), true, e.addr, curVal⟩

/-- Check read-after-write memory consistency across an `(addr, time)`-sorted event stream. -/
@[expose] public def checkMemSorted (events : List MemEvent) : Bool :=
  (events.foldl memScanNext ⟨true, false, 0, 0⟩).ok

/-- Core unified trace-sort verifier for both `Executes` (`Sum.inl outVal`) and `ExecutesList`
(`Sum.inr outList`). -/
@[expose] public def verifyAdditiveCore {r : ℕ} (p : Program .additive r)
    (w : ℕ) (input : List ℕ) (stepBound : ℕ) (outSpec : ℕ ⊕ List ℕ) (cert : List Bool) : Bool :=
  let raw := undelimit cert
  let maxSnapBits := additiveTraceSnapBound p.length r w
  if prefilterFrames maxSnapBits stepBound raw then
    if decide (Fits w input.length) then
      let snaps := (frames raw).map (decodeTraceSnap r)
      match checkTraceAndHalt p w stepBound snaps with
      | none => false
      | some v =>
        let bt := Nat.size (stepBound + 1)
        match outSpec with
        | .inl outVal =>
          if decide (v = outVal) then
            let events := initMemEvents input ++ traceMemEvents p snaps
            checkMemSorted (sortMemEvents bt w events)
          else false
        | .inr outList =>
          if decide (Fits w (v + outList.length)) then
            let events := initMemEvents input ++ traceMemEvents p snaps ++
              listOutEvents v snaps.length outList
            checkMemSorted (sortMemEvents bt w events)
          else false
    else false
  else false

/-- Total deterministic trace-sort verifier for `WordRAM.Executes` over `Basis.additive`. -/
public def verifyAdditiveExec {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecQuery) (cert : List Bool) : Bool :=
  verifyAdditiveCore p q.w q.input q.stepBound (.inl q.outVal) cert

/-- Total deterministic trace-sort verifier for `WordRAM.ExecutesList` over `Basis.additive`. -/
public def verifyAdditiveExecList {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecListQuery) (cert : List Bool) : Bool :=
  verifyAdditiveCore p q.w q.input q.stepBound (.inr q.outList) cert

public theorem verifyAdditiveExec_eq {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecQuery) (cert : List Bool) :
    verifyAdditiveExec p q cert =
      verifyAdditiveCore p q.w q.input q.stepBound (.inl q.outVal) cert := by
  simp only [verifyAdditiveExec]

public theorem verifyAdditiveExecList_eq {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecListQuery) (cert : List Bool) :
    verifyAdditiveExecList p q cert =
      verifyAdditiveCore p q.w q.input q.stepBound (.inr q.outList) cert := by
  simp only [verifyAdditiveExecList]

end MemEvents

end Cslib.WordRAM
