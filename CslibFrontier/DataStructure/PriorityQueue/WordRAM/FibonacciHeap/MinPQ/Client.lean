/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.Program
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.Ops
public import CslibFrontier.DataStructure.WordRAM.StateTransition
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import Mathlib.Tactic.FinCases

/-!
# Fibonacci Heap with Handles: Certificates and Adaptive-Client Execution

This file packages the verified key–value Fibonacci heap operations from
`CslibFrontier/DataStructure/PriorityQueue/WordRAM/FibonacciHeap/MinPQ/Ops.lean` into:

* a `WordRAM.StateTransitionImpl` certificate over `Basis.exact` (`impl`);
* a `9`-instruction `Basis.standard` native result-recoding suffix (`nativeResultCode`,
  `resultRecoding`) lifting `impl` to `dynamicProgram`, `certificate`, `amortized`, and
  `run_client_amortized`;
* standalone end-to-end `Basis.exact` flat-program adaptive-client execution theorems
  (`RunsClient`, `run_client_exact_fresh`, `run_client_exact_reusable`).

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.impl`:
  `StateTransitionImpl` certificate over `Basis.exact`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.dynamicProgram`,
  `certificate`, `resultRecoding`: standalone `Basis.standard` `DynamicProgram` and certificate.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.RunsClient`:
  sequential `Basis.exact` flat-program execution predicate for adaptive `Client`s.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.amortized`,
  `run_client_amortized`: standalone `Amortized` certificate and adaptive-client bound
  over `Basis.standard`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.run_client_exact_fresh`,
  `run_client_exact_reusable`: standalone `Basis.exact` flat-program adaptive-client execution
  theorems with `O(1)` fresh and `O(n_max)` reusable initialization.

## Implementation notes

* `nativeResultCode` inspects the preserved opcode tag bits `(tag2, tag1, tag0)`, moves the
  handle returned by `insert` from `outV` into the shared first payload register `outK`, and
  normalizes `outFlag` to `{0, 1}` in at most `9` `Basis.standard` instructions without touching
  persistent registers or memory.
* Both `run_client_exact_fresh` and `run_client_exact_reusable` share `run_client_exact_of_init`
  and `seq_runsClient`, which inductively chains `dispatchCode_exec` over any demonically valid
  adaptive client and bounds extraction cost by both the size-sensitive `extractLogSum` and the
  worst-case `numExtractMins * (Nat.log 2 n_max + 1)`.

## References

* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
  algorithms*][FredmanTarjan1987]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 19][CLRS2009]
-/

@[expose] public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ## Native result recoding for `Basis.standard` -/

/-- Canonical native formats of key/value queue observations. -/
def nativeResultType (n : ℕ) : PriorityQueue.MinPQ.Op n → ResultType
  | .isEmpty => .bool
  | .get _ => .option (.prod .nat .nat)
  | .insert _ _ => .option (.fin n)
  | .decreaseKey _ _ => .unit
  | .extractMin => .option (.prod .nat (.prod .nat (.fin n)))

/-- The native format is an equality presentation of each existing result type. -/
theorem nativeResultType_eq (n U V : ℕ) (o : PriorityQueue.MinPQ.Op n) :
    (minPQSpec n U V).Result o = (nativeResultType n o).Value := by
  cases o <;> rfl

/-- One fixed result bank: presence flag, key, satellite value, and handle. -/
def nativeResultBank (i : ℕ) : Fin rMinPQ :=
  if i = 0 then outFlag else if i = 1 then outK else if i = 2 then outValReg else outV

/-- Native conversion reads the actual original operation tags from the machine. -/
def nativeResultReady {n : ℕ} : PriorityQueue.MinPQ.Op n → Data rMinPQ → Prop
  | .isEmpty, x => x.regs tag2 = 0 ∧ x.regs tag1 = 0 ∧ x.regs tag0 = 0
  | .get _, x => x.regs tag2 = 0 ∧ x.regs tag1 = 0 ∧ x.regs tag0 ≠ 0
  | .insert _ _, x => x.regs tag2 = 0 ∧ x.regs tag1 ≠ 0 ∧ x.regs tag0 = 0
  | .decreaseKey _ _, x => x.regs tag2 = 0 ∧ x.regs tag1 ≠ 0 ∧ x.regs tag0 ≠ 0
  | .extractMin, x => x.regs tag2 ≠ 0

/-- Insertion places its returned handle in the first payload slot and writes its presence tag;
all other observations retain their payloads. Every flag is normalized to zero or one. -/
def nativeResultCode : Code .standard rMinPQ :=
  .seq
    (.branch (.eq tag2 zeroP)
      (.branch (.eq tag1 zeroP)
        (.op (.copy outK outK))
        (.branch (.eq tag0 zeroP)
          (.seq (.op (.copy outK outV)) (.op (.const outFlag 1)))
          (.op (.copy outK outK))))
      (.op (.copy outK outK)))
    (.branch (.eq outFlag zeroP) (.op (.const outFlag 0)) (.op (.const outFlag 1)))

/-- Conversion pays at most nine native instructions and changes only its two output slots. -/
theorem nativeResultCode_spec {n U V w : ℕ} {x : Data rMinPQ}
    (h1 : Fits w 1) (hzero : x.regs zeroP = 0)
    (o : PriorityQueue.MinPQ.Op n) (a : (minPQSpec n U V).Result o)
    (hready : nativeResultReady o x) (hd : decode o x.regs = some a) :
    ∃ y, ExecWithin w nativeResultCode x y 9 ∧
      (nativeResultType n o).decode (y.regs ∘ nativeResultBank) 0 =
        some (cast (nativeResultType_eq n U V o) a) ∧
      y.mem = x.mem ∧
      ∀ i, i ≠ outFlag → i ≠ outK → y.regs i = x.regs i := by
  generalize nativeResultType_eq n U V o = hty
  cases o
  all_goals
    simp only [nativeResultReady] at hready
    simp only [decode] at hd
    dsimp only [minPQSpec, PriorityQueue.MinPQ.Op.Result, StateTransitionSpec.ofFn_result,
      nativeResultType, ResultType.Value] at a hd hty ⊢
  · wram_exec * [nativeResultCode, hready] <;>
      simp_all [nativeResultBank, ResultType.decode, Data.set]
  · wram_exec * [nativeResultCode, hready]
    · simp_all [nativeResultBank, ResultType.decode, Data.set]
    · simp only [hc, ↓reduceIte] at hd
      obtain rfl := Option.some.inj hd
      simp +contextual [nativeResultBank, ResultType.decode, ResultType.words, Data.set]
  · split at hd
    · rename_i hov_lt
      obtain rfl := Option.some.inj hd
      wram_exec * [nativeResultCode, hready]
      simp +contextual [nativeResultBank, ResultType.decode, Data.set, hov_lt]
    · cases hd
  · wram_exec * [nativeResultCode, hready] <;>
      simp_all [ResultType.decode, Data.set]
  · wram_exec * [nativeResultCode, hready]
    · simp_all [nativeResultBank, ResultType.decode, Data.set]
    · simp only [hc, ↓reduceIte] at hd
      split at hd
      · rename_i hov_lt
        obtain rfl := Option.some.inj hd
        simp +contextual [nativeResultBank, ResultType.decode, ResultType.words, Data.set, hov_lt]
      · cases hd

/-! ## `WordRAM.StateTransitionImpl`, `DynamicProgram`, and `Amortized` certificates -/

section Certificates

variable {n_max U V w base : ℕ}
  (hS : Fits w (base + space n_max)) (hU : Fits w U) (hV : Fits w V)

/-- Unified standalone and inline-subroutine relational certificate for the key–value
Fibonacci heap with handles over `Basis.exact`. -/
def impl :
    WordRAM.StateTransitionImpl subroutineCode (minPQSpec n_max U V) w base ![n_max]
      (PriorityQueue.MinPQ.empty n_max) where
  space := space n_max
  spanTime := 15
  setupTime := 18
  initPotential := 0
  charge := charge n_max
  rep := Rep n_max U V w base
  potential := potential
  encode := encode U
  argMatch := argMatch U
  decode := decode
  bounded := Rep.bounded
  arguments_fit o hv i _ := arguments_fit hS hU hV o hv i
  encode_matches := encode_matches
  rep_supported := Rep.supported
  potential_supported hreg _ _ := potential_supported hreg
  clear_nodup := by decide
  params_not_clear := by decide
  incCur_eval h1 hfit := by
    dsimp only [subroutineCode] at h1 hfit ⊢
    rw [Op.eval_exactBin]
    simp only [BinOp.evalExact, h1, Option.bind_some]
    exact Data.put_of_fits hfit
  span_exec := by exact allocSpan_exec hS
  setup_exec := by exact initSetup_exec
  step_exec := by exact dispatchCode_exec

/-- The fixed native suffix preserves the heap representation and its amortized potential. -/
def resultRecoding :
    NativeResultRecoding (minPQSpec n_max U V).Result .standard rMinPQ w
      (impl hS hU hV).toStandard.decode (impl hS hU hV).toStandard.rep
      (impl hS hU hV).toStandard.potential where
  code := nativeResultCode
  resultBank := nativeResultBank
  resultType := nativeResultType n_max
  resultType_eq := nativeResultType_eq n_max U V
  time := 9
  ready := nativeResultReady
  execute {s} {x} o a hr hb hready hd := by
    have h1 : Fits w 1 := by
      have := space_lower n_max
      fits
    obtain ⟨y, he, ha, hm, hregs⟩ := nativeResultCode_spec h1 hr.zeroP_eq o a hready hd
    have hp : ∀ i, subroutineCode.toStandard.input i = false → y.regs i = x.regs i := by
      intro i hi
      apply hregs i
      · intro h
        subst i
        contradiction
      · intro h
        subst i
        contradiction
    have hmem : ∀ a ∈ (Block.mk base (space n_max)).footprint, y.mem a = x.mem a :=
      fun _ _ => congrFun hm _
    exact ⟨y, he, ha, (impl hS hU hV).toStandard.rep_supported hp hmem (he.bounded hb) hr,
      (impl hS hU hV).toStandard.potential_supported hp hmem hr, hm⟩

/-- Original operation execution preserves the opcode words consumed by native conversion. -/
theorem resultRecoding_ready
    {s x o y m} (_hr : (impl hS hU hV).toStandard.rep s x)
    (_hv : (minPQSpec n_max U V).valid s o)
    (harg : (impl hS hU hV).toStandard.argMatch o x.regs)
    (he : Exec w subroutineCode.toStandard.code x y m) :
    (resultRecoding hS hU hV).ready o y := by
  change argMatch U o x.regs at harg
  have h2 : y.regs tag2 = x.regs tag2 := he.regs_eq (by decide)
  have h1 : y.regs tag1 = x.regs tag1 := he.regs_eq (by decide)
  have h0 : y.regs tag0 = x.regs tag0 := he.regs_eq (by decide)
  change nativeResultReady o y
  cases o with
  | isEmpty =>
    obtain ⟨ht2, ht1, ht0⟩ := harg
    exact ⟨h2.trans ht2, h1.trans ht1, h0.trans ht0⟩
  | get _ =>
    obtain ⟨ht2, ht1, ht0, _⟩ := harg
    exact ⟨h2.trans ht2, h1.trans ht1, ne_of_eq_of_ne h0 ht0⟩
  | insert _ _ =>
    obtain ⟨ht2, ht1, ht0, _, _⟩ := harg
    exact ⟨h2.trans ht2, ne_of_eq_of_ne h1 ht1, h0.trans ht0⟩
  | decreaseKey _ _ =>
    obtain ⟨ht2, ht1, ht0, _, _⟩ := harg
    exact ⟨h2.trans ht2, ne_of_eq_of_ne h1 ht1, ne_of_eq_of_ne h0 ht0⟩
  | extractMin => exact ne_of_eq_of_ne h2 harg

/-- Standalone `DynamicProgram` implementation of the key–value Fibonacci heap over
`Basis.standard`. -/
def dynamicProgram : DynamicProgram (minPQSpec n_max U V) rMinPQ :=
  (impl (n_max := n_max) (U := U) (V := V) hS hU hV).toStandard.toDynamicProgram
    (resultRecoding hS hU hV)

/-- Standalone `DynamicCertificate` for the key–value Fibonacci heap over `Basis.standard`. -/
def certificate : DynamicCertificate (dynamicProgram hS hU hV) w :=
  (impl hS hU hV).toStandard.toCertificate
    (resultRecoding hS hU hV) (resultRecoding_ready hS hU hV)

/-- Standalone `Amortized` certificate for the key–value Fibonacci heap over
`Basis.standard`, charging nine native conversion instructions and one trailing `halt`
per operation. -/
theorem amortized :
    Amortized (certificate hS hU hV).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ x => potential x)
      (fun s o => charge n_max s o + 10) :=
  (impl hS hU hV).toStandard.toAmortized
    (resultRecoding hS hU hV) (resultRecoding_ready hS hU hV)

/-- Adaptive-client amortized execution bound for any demonically admissible `MinPQ` client `p`
over `Basis.standard`. -/
theorem run_client_amortized
    {α : Type*} (p : (minPQSpec n_max U V).Client α)
    {s : PriorityQueue.MinPQ.State n_max} {x : Data rMinPQ}
    (hr : Rep n_max U V w base s x)
    (hv : (minPQSpec n_max U V).DemonicValid s p) :
    ∃ a y traces s' tr,
      Executes ((dynamicProgram hS hU hV).ExecOp w) p x a y traces ∧
      (minPQSpec n_max U V).ClientRun s p a s' tr ∧
      Rep n_max U V w base s' y ∧
      traces.length = tr.length ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces + potential y ≤
        (minPQSpec n_max U V).totalCostTranscript
          (fun st o => charge n_max st o + 10) s tr + potential x :=
  (impl hS hU hV).toStandard.run_client_demonic_amortized
    (resultRecoding hS hU hV) (resultRecoding_ready hS hU hV) p hr hv

end Certificates

/-! ## Standalone end-to-end `Basis.exact` flat-program adaptive-client theorems -/

/-- Compiled flat `Program .exact rMinPQ` for `O(1)` fresh zeroed-memory initialization. -/
def initFreshProg : Program .exact rMinPQ := subroutineCode.initFreshProg

/-- Compiled flat `Program .exact rMinPQ` for `O(n_max)` dirty-memory reusable initialization. -/
def initClearProg : Program .exact rMinPQ := subroutineCode.initClearProg

/-- Compiled flat `Program .exact rMinPQ` serving all five priority-queue operations. -/
def opProg : Program .exact rMinPQ := subroutineCode.opProg

/-- Initial register assignment supplying `n_max` in `nReg` (`R[0]`), `base` in `outerFrontierReg`
(`R[1]`), and `0` elsewhere. -/
def initRegs (n_max base : ℕ) : Fin rMinPQ → ℕ :=
  fun i => if i = nReg then n_max else if i = outerFrontierReg then base else 0

/-- Deliver operation `o`'s 3-bit tag into `tag2..tag0` (`R[17..19]`), handle/key arguments into
`argV, argK` (`R[20..21]`), and satellite value into `inValReg` (`R[46]`), leaving all other
registers unchanged. -/
def prepareRegs {n_max : ℕ} (o : PriorityQueue.MinPQ.Op n_max)
    (regs : Fin rMinPQ → ℕ) : Fin rMinPQ → ℕ :=
  fun i =>
    if i = tag2 ∨ i = tag1 ∨ i = tag0 ∨ i = argV ∨ i = argK ∨ i = inValReg then
      rawEncode o i
    else
      regs i

/-- Count `isEmpty` and `get` queries in an operation sequence. -/
def numQueries {n_max : ℕ} : List (PriorityQueue.MinPQ.Op n_max) → ℕ
  | [] => 0
  | .isEmpty :: ops | .get _ :: ops => 1 + numQueries ops
  | _ :: ops => numQueries ops

/-- Count `insert` operations in an operation sequence. -/
def numInserts {n_max : ℕ} : List (PriorityQueue.MinPQ.Op n_max) → ℕ
  | [] => 0
  | .insert _ _ :: ops => 1 + numInserts ops
  | _ :: ops => numInserts ops

/-- Count `decreaseKey` operations in an operation sequence. -/
def numDecreaseKeys {n_max : ℕ} : List (PriorityQueue.MinPQ.Op n_max) → ℕ
  | [] => 0
  | .decreaseKey _ _ :: ops => 1 + numDecreaseKeys ops
  | _ :: ops => numDecreaseKeys ops

/-- Count `extractMin` operations in an operation sequence. -/
def numExtractMins {n_max : ℕ} : List (PriorityQueue.MinPQ.Op n_max) → ℕ
  | [] => 0
  | .extractMin :: ops => 1 + numExtractMins ops
  | _ :: ops => numExtractMins ops

/-- Sum of `Nat.log 2 (MinPQ.size s) + 1` over all `extractMin` steps along a relational
transcript `tr` starting from state `s`, where `MinPQ.size s` is the number of stored elements
immediately before each `extractMin`. -/
def extractLogSum {n_max U V : ℕ} :
    PriorityQueue.MinPQ.State n_max →
      (minPQSpec n_max U V).Transcript → ℕ
  | _, [] => 0
  | s, e :: tr =>
    (match e.op with
     | .extractMin => Nat.log 2 (PriorityQueue.MinPQ.size s) + 1
     | _ => 0) + extractLogSum e.nextState tr

theorem extractLogSum_le_numExtractMins {n_max U V : ℕ} :
    ∀ (tr : (minPQSpec n_max U V).Transcript)
      (s : PriorityQueue.MinPQ.State n_max),
      extractLogSum s tr ≤ numExtractMins tr.ops * (Nat.log 2 n_max + 1)
  | [], _ => Nat.zero_le _
  | ⟨o, res, s₁⟩ :: tr, s => by
    have ih := extractLogSum_le_numExtractMins tr s₁
    have hlog := Nat.log_mono_right (b := 2) (PriorityQueue.MinPQ.size_le s)
    cases o <;>
      simp only [extractLogSum, StateTransitionSpec.Transcript.ops_cons, numExtractMins,
        Nat.add_mul, Nat.one_mul, Nat.zero_add] <;> omega

/-- Sequential flat-program execution of an adaptive client `p : (minPQSpec n_max U V).Client α`
by repeated calls to `opProg`: each `.liftBind o k` call prepares input registers via
`prepareRegs`, runs `opProg` from `pc = 0` to `halt`, decodes a valid `minPQSpec` transition
`(s₁, a)`, modifies memory only within `[base, base + space n_max)`, continues with `k a`,
records the resulting return value `v` and transcript `tr`, and accumulates total instructions
executed (including each trailing `halt`). -/
inductive RunsClient {n_max U V : ℕ} {α : Type*} (w base : ℕ) :
    PriorityQueue.MinPQ.State n_max → Data rMinPQ →
      (minPQSpec n_max U V).Client α → α →
      (minPQSpec n_max U V).Transcript →
      PriorityQueue.MinPQ.State n_max → Data rMinPQ → ℕ → Prop
  | pure {s x a} : RunsClient w base s x (.pure a) a [] s x 0
  | liftBind {s s₁ s₂ x o k a v tr pc y z steps rest} :
      Runs w opProg ⟨0, ⟨prepareRegs o x.regs, x.mem⟩⟩ ⟨pc, y⟩ steps →
      (∃ out, step w opProg ⟨pc, y⟩ = .halt out) →
      (minPQSpec n_max U V).step s o s₁ a →
      decode (n_max := n_max) (U := U) (V := V) o y.regs = some a →
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem →
      RunsClient w base s₁ y (k a) v tr s₂ z rest →
      RunsClient w base s x (.liftBind o k) v (⟨o, a, s₁⟩ :: tr) s₂ z ((steps + 1) + rest)

theorem RunsClient.pure_iff {n_max U V : ℕ} {α : Type*} {w base : ℕ}
    {s s' : PriorityQueue.MinPQ.State n_max} {x z : Data rMinPQ}
    {a v : α} {tr : (minPQSpec n_max U V).Transcript} {total : ℕ} :
    RunsClient (U := U) (V := V) w base s x (.pure a) v tr s' z total ↔
      v = a ∧ tr = [] ∧ s' = s ∧ z = x ∧ total = 0 := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact .pure

theorem RunsClient.liftBind_iff {n_max U V : ℕ} {α : Type*} {w base : ℕ}
    {s s₂ : PriorityQueue.MinPQ.State n_max} {x z : Data rMinPQ}
    {o : PriorityQueue.MinPQ.Op n_max}
    {k : (minPQSpec n_max U V).Result o → (minPQSpec n_max U V).Client α}
    {v : α} {tr : (minPQSpec n_max U V).Transcript} {total : ℕ} :
    RunsClient (U := U) (V := V) w base s x (.liftBind o k) v tr s₂ z total ↔
      ∃ s₁ a tr_rest pc y steps rest,
        tr = ⟨o, a, s₁⟩ :: tr_rest ∧
        total = (steps + 1) + rest ∧
        Runs w opProg ⟨0, ⟨prepareRegs o x.regs, x.mem⟩⟩ ⟨pc, y⟩ steps ∧
        (∃ out, step w opProg ⟨pc, y⟩ = .halt out) ∧
        (minPQSpec n_max U V).step s o s₁ a ∧
        decode (n_max := n_max) (U := U) (V := V) o y.regs = some a ∧
        Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
        RunsClient (U := U) (V := V) w base s₁ y (k a) v tr_rest s₂ z rest := by
  constructor
  · intro h
    cases h with
    | liftBind hr hh hstep hdec hmod hrest =>
      exact ⟨_, _, _, _, _, _, _, rfl, rfl, hr, hh, hstep, hdec, hmod, hrest⟩
  · rintro ⟨_, _, _, _, _, _, _, rfl, rfl, hr, hh, hstep, hdec, hmod, hrest⟩
    exact .liftBind hr hh hstep hdec hmod hrest

private theorem initRegs_bounded {n_max base w : ℕ} (hS : Fits w (base + space n_max))
    {mem₀ : ℕ → ℕ} (hmem : ∀ a, Fits w (mem₀ a)) :
    (⟨initRegs n_max base, mem₀⟩ : Data rMinPQ).Bounded w := by
  have := space_lower n_max
  refine ⟨fun i => ?_, hmem⟩
  simp only [initRegs]
  split_ifs <;> fits

private theorem initRegs_outerFrontier (n_max base : ℕ) :
    initRegs n_max base subroutineCode.frontierReg = base :=
  rfl

private theorem initRegs_initParams (n_max base : ℕ) (j : Fin 1) :
    initRegs n_max base (subroutineCode.initParams j) = ![n_max] j := by
  fin_cases j
  rfl

section ExactClient

variable {n_max U V w base : ℕ}
  (hS : Fits w (base + space n_max)) (hU : Fits w U) (hV : Fits w V)
include hS hU hV

private theorem seq_runsClient
    {α : Type*} (p : (minPQSpec n_max U V).Client α)
    {s : PriorityQueue.MinPQ.State n_max} {x : Data rMinPQ}
    (hr : Rep n_max U V w base s x)
    (hv : (minPQSpec n_max U V).DemonicValid s p) :
    ∃ v tr s_fin z total,
      RunsClient (U := U) (V := V) w base s x p v tr s_fin z total ∧
      (minPQSpec n_max U V).ClientRun s p v s_fin tr ∧
      Rep n_max U V w base s_fin z ∧
      total + potential z ≤
        421 * (numQueries tr.ops + numInserts tr.ops + numDecreaseKeys tr.ops +
          extractLogSum s tr) + potential x := by
  induction p generalizing s x with
  | pure a =>
    refine ⟨a, [], s, x, 0, .pure, .pure (D := minPQSpec n_max U V) s a, hr, ?_⟩
    simp only [StateTransitionSpec.Transcript.ops_nil, numQueries, numInserts,
      numDecreaseKeys, extractLogSum]
    omega
  | liftBind o k ih =>
    obtain ⟨hv_o, hv_rest⟩ := ((minPQSpec n_max U V).demonicValid_liftBind_iff s o k).mp hv
    -- Prepare input registers for operation `o` and preserve `Rep` across `prepareRegs`.
    let x' : Data rMinPQ := ⟨prepareRegs o x.regs, x.mem⟩
    have hbx : x.Bounded w := hr.bounded
    have henc := encode_eq_rawEncode_of_rep hr hv_o
    have hb' : x'.Bounded w := ⟨fun i => by
      change Fits w (if _ then rawEncode o i else x.regs i)
      split_ifs
      · rw [← henc]
        exact arguments_fit hS hU hV o hv_o i
      · exact hbx.1 i, hbx.2⟩
    have hreg' : ∀ i, inputReg i = false → x'.regs i = x.regs i := fun i hi => by
      have hne : ¬(i = tag2 ∨ i = tag1 ∨ i = tag0 ∨ i = argV ∨ i = argK ∨ i = inValReg) := by
        rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact absurd hi (by decide)
      simp only [x', prepareRegs, hne, ↓reduceIte]
    have harg' : argMatch U o x'.regs :=
      argMatch_of_eq_encode o (congrFun henc.symm tag2) (congrFun henc.symm tag1)
        (congrFun henc.symm tag0) (congrFun henc.symm argV) (congrFun henc.symm argK)
        (congrFun henc.symm inValReg)
    -- Execute one step via `dispatchCode_exec` and chain with the inductive continuation.
    obtain ⟨y, s₁, a, m, he_op, hstep, hdec, hr_y, hmod, hpot_m⟩ :=
      dispatchCode_exec o (hr.supported hreg' (fun _ _ => rfl) hb') hv_o harg'
    rw [potential_supported hreg'] at hpot_m
    obtain ⟨v, tr, s_fin, z, rest, hrest, hrun_rest, hr_z, hpot_rest⟩ :=
      ih a hr_y (hv_rest s₁ a hstep)
    refine ⟨v, ⟨o, a, s₁⟩ :: tr, s_fin, z, (m + 1) + rest,
      .liftBind (he_op.runs_program outFlag) ⟨_, dispatchCode.step_program_size outFlag y⟩ hstep
        hdec hmod hrest,
      .liftBind (D := minPQSpec n_max U V) o k a hv_o hstep hrun_rest, hr_z, ?_⟩
    cases o <;>
      simp only [StateTransitionSpec.Transcript.ops_cons, charge, tEmpty, tGet, tIns, tDec, tExt,
        numQueries, numInserts, numDecreaseKeys, extractLogSum] at hpot_m ⊢ <;> omega

private theorem run_client_exact_of_init {t_bound : ℕ}
    {mem₀ : ℕ → ℕ} {c : Code .exact rMinPQ}
    (hinit : ∃ x₀, ExecWithin w c ⟨initRegs n_max base, mem₀⟩ x₀ t_bound ∧
      x₀.regs outerFrontierReg = base + space n_max ∧
      Rep n_max U V w base (PriorityQueue.MinPQ.empty n_max) x₀ ∧
      potential x₀ ≤ 0 ∧
      Modifies (Block.mk base (space n_max)).footprint mem₀ x₀.mem)
    {α : Type*} (p : (minPQSpec n_max U V).Client α)
    (hv : (minPQSpec n_max U V).DemonicValid (PriorityQueue.MinPQ.empty n_max) p) :
    ∃ pc₀ x₀ t_init v tr s_fin z t_ops,
      Runs w (c.program outFlag) ⟨0, ⟨initRegs n_max base, mem₀⟩⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w (c.program outFlag) ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk base (space n_max)).footprint mem₀ x₀.mem ∧
      RunsClient (U := U) (V := V) w base (PriorityQueue.MinPQ.empty n_max) x₀ p v tr
        s_fin z t_ops ∧
      (minPQSpec n_max U V).ClientRun (PriorityQueue.MinPQ.empty n_max) p v s_fin tr ∧
      t_init ≤ t_bound ∧
      t_ops ≤
        421 * (numQueries tr.ops + numInserts tr.ops + numDecreaseKeys tr.ops +
          extractLogSum (PriorityQueue.MinPQ.empty n_max) tr) ∧
      t_ops ≤
        421 * (numQueries tr.ops + numInserts tr.ops + numDecreaseKeys tr.ops +
          numExtractMins tr.ops * (Nat.log 2 n_max + 1)) := by
  obtain ⟨x₀, ⟨t_init, ht_init, he_init⟩, _, hr₀, hpot₀, hmod₀⟩ := hinit
  obtain ⟨v, tr, s_fin, z, t_ops, hruns_ops, hrun, _, hbound⟩ := seq_runsClient hS hU hV p hr₀ hv
  have hlog_le := extractLogSum_le_numExtractMins tr (PriorityQueue.MinPQ.empty n_max)
  exact ⟨_, x₀, t_init, v, tr, s_fin, z, t_ops, he_init.runs_program outFlag,
    ⟨_, c.step_program_size outFlag x₀⟩, hmod₀, hruns_ops, hrun,
    ht_init, by omega, by omega⟩

/-- Standalone `Basis.exact` adaptive-client theorem with `O(1)` fresh initialization on zeroed
`[base, base + 11 * n_max + 1)` and per-extraction `O(log n + 1)` amortized cost in the current
number of stored elements `n = MinPQ.size s`. -/
theorem run_client_exact_fresh
    {mem₀ : ℕ → ℕ} (hmem : ∀ a, Fits w (mem₀ a))
    (hzero : ∀ a ∈ (Block.mk base (space n_max)).footprint, mem₀ a = 0)
    {α : Type*} (p : (minPQSpec n_max U V).Client α)
    (hv : (minPQSpec n_max U V).DemonicValid
      (PriorityQueue.MinPQ.empty n_max) p) :
    ∃ pc₀ x₀ t_init v tr s_fin z t_ops,
      Runs w initFreshProg ⟨0, ⟨initRegs n_max base, mem₀⟩⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w initFreshProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk base (space n_max)).footprint mem₀ x₀.mem ∧
      RunsClient (U := U) (V := V) w base (PriorityQueue.MinPQ.empty n_max) x₀ p v tr
        s_fin z t_ops ∧
      (minPQSpec n_max U V).ClientRun
        (PriorityQueue.MinPQ.empty n_max) p v s_fin tr ∧
      t_init + 1 ≤ 421 ∧
      t_ops ≤
        421 * (numQueries tr.ops + numInserts tr.ops + numDecreaseKeys tr.ops +
          extractLogSum (PriorityQueue.MinPQ.empty n_max) tr) ∧
      t_ops ≤
        421 * (numQueries tr.ops + numInserts tr.ops + numDecreaseKeys tr.ops +
          numExtractMins tr.ops * (Nat.log 2 n_max + 1)) := by
  obtain ⟨pc₀, x₀, t_init, v, tr, s_fin, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops, hrun,
    ht_init, hb₁, hb₂⟩ :=
    run_client_exact_of_init hS hU hV
      ((impl hS hU hV).initFresh_exec (initRegs_bounded hS hmem)
        (initRegs_outerFrontier n_max base) (initRegs_initParams n_max base) hzero) p hv
  refine ⟨pc₀, x₀, t_init, v, tr, s_fin, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops, hrun,
    ?_, hb₁, hb₂⟩
  change t_init ≤ 33 at ht_init
  omega

/-- Standalone `Basis.exact` adaptive-client theorem with `O(n_max)` reusable initialization on
arbitrary `w`-bounded memory `mem₀` and per-extraction `O(log n + 1)` amortized cost in the current
number of stored elements `n = MinPQ.size s`. -/
theorem run_client_exact_reusable
    {mem₀ : ℕ → ℕ} (hmem : ∀ a, Fits w (mem₀ a))
    {α : Type*} (p : (minPQSpec n_max U V).Client α)
    (hv : (minPQSpec n_max U V).DemonicValid
      (PriorityQueue.MinPQ.empty n_max) p) :
    ∃ pc₀ x₀ t_init v tr s_fin z t_ops,
      Runs w initClearProg ⟨0, ⟨initRegs n_max base, mem₀⟩⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w initClearProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk base (space n_max)).footprint mem₀ x₀.mem ∧
      RunsClient (U := U) (V := V) w base (PriorityQueue.MinPQ.empty n_max) x₀ p v tr
        s_fin z t_ops ∧
      (minPQSpec n_max U V).ClientRun
        (PriorityQueue.MinPQ.empty n_max) p v s_fin tr ∧
      t_init + 1 ≤ 421 * (n_max + 1) ∧
      t_ops ≤
        421 * (numQueries tr.ops + numInserts tr.ops + numDecreaseKeys tr.ops +
          extractLogSum (PriorityQueue.MinPQ.empty n_max) tr) ∧
      t_ops ≤
        421 * (numQueries tr.ops + numInserts tr.ops + numDecreaseKeys tr.ops +
          numExtractMins tr.ops * (Nat.log 2 n_max + 1)) := by
  obtain ⟨pc₀, x₀, t_init, v, tr, s_fin, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops, hrun,
    ht_init, hb₁, hb₂⟩ :=
    run_client_exact_of_init hS hU hV
      ((impl hS hU hV).initClear_exec (initRegs_bounded hS hmem)
        (initRegs_outerFrontier n_max base) (initRegs_initParams n_max base)) p hv
  refine ⟨pc₀, x₀, t_init, v, tr, s_fin, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops, hrun,
    ?_, hb₁, hb₂⟩
  change t_init ≤ 33 + 4 * (11 * n_max + 1) + 6 at ht_init
  omega

end ExactClient

end Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ
