/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch.Core
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Base
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.BoundedExecStore
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch.Phys
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.Tree
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.WordRAM.SubroutineHelpers
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Ring

/-!
# Flat Word-RAM Subroutine and Coupled Dispatch (`Dispatch.Ops`)

Intermediate flat `Basis.exact` Word-RAM implementation toward `#5349` ([LiLiangYuZhou2024],
`arXiv:2310.20536v1`, Section 5; `#5349` remains open). The packaged
`Randomized.StateTransitionImpl` certificate `safeChargeImpl` carries a **coarse**
`O_{q_min, p_max}(n ^ 2)` per-update charge (`safeCharge`), not the tight
`O_{q_min, p_max}(log* n + log(n / R))` expected amortized sequence bound; the tight sequence-level
bound is obtained separately by telescoping the fine-grained coupled per-operation theorem
`exec_op_coupled` (whose cost is `opAmortBound`) from the coupled initializers `setup_exec_coupled`
and `initFresh_exec_coupled`. Queries already achieve a deterministic `O_{q_min, p_max}(1)`
worst-case step bound via `query_worstCase_steps`.

Lowers the seven-port `physSig` dispatcher `Dispatch.exists_opPhys` once through
`Layout.compilePhysToFlat` (`26 + 3 * T` steps) after a `4`-step `fullSpaceWords` load from
configuration slot `94` (`base + 100`) and the `3`-step `Layout.loadCfgWidthCode` load from slot
`2` (`base + 8`), giving `33 + 3 * T` flat steps. Initialization writes the `6`-word
`physPrefixLens` header and `95`-word `canonicalCfgWord` table (`101` words, `404` steps) at
runtime `base`, loads `w` (`3` steps), and lowers `Init.exists_initTree_core` (`26 + 3 * T_init`),
requiring no zero-initialized memory.

## Main definitions

* `cInitTree`: `noncomputable` universal initialization-time constant from `exists_initTree_core`.
* `rSubconst`: `noncomputable` universal flat register count (shared core register count plus `17`
  lowering registers).
* `baseReg`, `frontierReg`: `noncomputable` persistent base and bump-pointer frontier registers.
* `potWeight`, `cQuery`, `cUpdBase`, `cUpdRounds`, `cUpdReh`, `cSafe`: `noncomputable` universal
  potential-weight and flat cost constants.
* `opCode`: `noncomputable`, parameter-free flat `Basis.exact` operation dispatcher.
* `initSetup`: `noncomputable`, `(h, w)`-indexed flat `Basis.exact` setup code.
* `subroutineCode`: `noncomputable`, unexposed `(h, w)`-indexed `SubroutineCode .exact rSubconst 0`
  with `input r := decide (r ≠ baseReg)` (a single persistent register, `baseReg`).
* `Rep`: flat representation invariant on `[base, base + fullSpaceWords h w)` with `padCard = 1`
  and `sentCount = n - (Dictionary.dom dict).card`.
* `potential`: `noncomputable` flat amortized potential `3 * potWeight * rootForestPot`.
* `setupTimeBound`: `noncomputable` `ℕ` setup-step bound (`433 + 3 * cInitTree * ...`).
* `safeCharge`: `noncomputable` coarse per-operation charge (`O_{q_min, p_max}(1)` for `query`,
  `O_{q_min, p_max}(n ^ 2)` for `insert` and `delete`).
* `opAmortBound`: `noncomputable` fine-grained per-operation amortized cost bound in `ℝ≥0∞`.
* `encode`, `argMatch`, `decode`: `noncomputable` register-level argument encoder, matcher, and
  result decoder on registers `0..4`.
* `safeChargeImpl`: `noncomputable` `Randomized.StateTransitionImpl` certificate for
  `Dynamic.spec U V n` with `seedSlack = 1`, `space = fullSpaceWords h w`, `spanTime = 3`, and
  `initPotential = 3 * potWeight * 10100 * n`.

## Main results

* `subroutineCode_size_pos`: both `code` and `initFresh` emit at least one instruction.
* `not_readsWidth_subroutineCode`: none of `initFresh`, `initClear`, or `code` reads the CPU word
  width `w`.
* `Rep.card_leafDomOfWaitEntries`: under `Rep`, every leaf domain recovered from `obsSW` and
  `canonPaddedSet` has exact cardinality `P.nLow P.depth`.
* `setup_exec_coupled`: coupled `ExecCodeDistBounded` execution of `initSetup` on arbitrary dirty
  memory (no `Fits w (base + fullSpaceWords h w)` premise; derived from `x₁.Bounded w` and
  `frontierReg`).
* `initFresh_exec_coupled`: coupled `ExecCodeDist` execution of `initFresh` on arbitrary dirty
  memory in `3 + setupTimeBound` expected steps.
* `query_worstCase_steps`: deterministic `ExecBounded` query execution of `opCode` in
  `cQuery * (maxLevelStepCost q_min p_max + 1)` steps, preserving `Rep`, `potential`, and `obsSW`.
* `exec_op_coupled`: coupled `ExecCodeDistBounded` execution of `opCode` realizing `opSeedWaitLaw`
  with amortized expected-time bound `opAmortBound`.

## Implementation notes

* `opCode` is parameter-free in `(U, V, n, R, p_min, q_min, p_max, q_max, h, w, base)`, yet
  `noncomputable` (along with `rSubconst`, the register indices, the cost constants, and the
  definitions mentioning them) because it is extracted via `Classical.choose` from
  `Init.exists_initTree_core` and `Dispatch.exists_opPhys`. By contrast, `allocSpan` and
  `initSetup` (hence `subroutineCode`) are `(h, w)`-indexed `noncomputable` programs (embedding
  `fullSpaceWords h w`, the `101` header/configuration words, and the `h`-indexed static-table
  initializer), and no code-size upper bound is claimed.
* `subroutineCode` is left unexposed (with projection lemmas `subroutineCode_code`,
  `subroutineCode_input`, `subroutineCode_baseReg`, `subroutineCode_frontierReg`, and
  `subroutineCode_initSetup`); `opCode` is not syntactically `IsRandFree` because its update arms
  resample seeds, while `query_worstCase_steps` proves queries execute zero `.rand` steps via
  `ExecBounded` (which rejects `.rand`, matching `#20712`).
* `setup_exec_coupled`, `initFresh_exec_coupled`, `query_worstCase_steps`, `exec_op_coupled`, and
  `safeChargeImpl` all require strict `Fits w U` and `Fits w V` (excluding `2 ^ w`), without
  requiring `Fits w (U + n)` (and `setup_exec_coupled` / `initFresh_exec_coupled` require no
  zero-initialized memory). `initFresh_exec_coupled`, `query_worstCase_steps`, `exec_op_coupled`,
  and `safeChargeImpl` also require `Fits w (base + fullSpaceWords h w)` (necessary since
  `fullSpaceWords h w ≥ 101`).
  `safeChargeImpl.initClear_exec` adds `4 * fullSpaceWords h w + 6 ≤ 12 * n + 538` steps.
* Closes with two closed `private example` witnesses on all-`1` memory at `base = 2` (without
  unfolding `thresholdLogN`): `depth = 2` with `U = 2 ^ w - 1` (`¬Fits w (U + n)`) and
  `V ∈ {1, 2 ^ w - 1}` (filling `0 .. n - 1` to `sentCount = 0`, querying, overwriting, deleting
  twice, and checking `initClear_exec`), and `4 ≤ depth` with `U = 2 ^ (2 * L)`, `V = 2`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace
  (CodeExecDist HasPackHeaderAt ofMem_bounded packOffset)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM (allocSpanConst execWithin_allocSpanConst incCurAdd_eval)
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability.PMF
  (map_congr_on_support map_fst_bind_pair tsum_map_mul tsum_mul_add_of_support
    tsum_mul_le_of_support tsum_mul_mono_support tsum_pure_mul)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init
  (InitTreePost exists_initTree_core)
open GlobalRehash Layout LeafSort RootStorage SchemeSampler SubtreeRehash SubtreeSample SubtreeSpace
open scoped ENNReal

/-! ## Section 1: Extracted Constants, Register Layout, and Flat Prologues -/

private noncomputable def nInit : ℕ := exists_initTree_core.choose

/-- `noncomputable` universal initialization-time constant extracted from
`Init.exists_initTree_core`. -/
noncomputable def cInitTree : ℕ := exists_initTree_core.choose_spec.choose

private noncomputable def emitInit :
    ∀ {r U V n R p_min q_min p_max q_max : ℕ},
      ValidRegime U V n R p_min q_min p_max q_max → (Fin nInit → Fin r) →
      Cslib.WordRAM.AddressSpace.Code coreSig .exact r :=
  exists_initTree_core.choose_spec.choose_spec.choose

private theorem emitInit_spec :
    ∀ {r U V n R p_min q_min p_max q_max : ℕ}
      (h : ValidRegime U V n R p_min q_min p_max q_max)
      (tmp : Fin nInit → Fin r), Function.Injective tmp →
      ¬(emitInit h tmp).ReadsWidth ∧
      ∀ {w : ℕ} (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
        let P := canonicalSchedule h
        let sb := (canonicalTreeLayout h w 0).mm.streamBase
        let S := P.paddedDom P.initPaddedDict
        let exS (m : ℕ → ℕ) :=
          extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) m
        let q_init := Cslib.OracleComp.evalWith
          (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
          (P.initIdealTrunc (P.depth + 1) le_rfl S >>= fun ts => pure ts.toFull)
        Fits w U → Fits w V → x.Bounded w → CfgRep h w (x.addressSpaces .cfg) →
        (x.addressSpaces .core).width = w → coreWords h w ≤ (x.addressSpaces .core).frontier →
        Fits w (x.addressSpaces .core).frontier →
        ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
          CodeExecDist w (emitInit h tmp) x (fun t => (x.addressSpaces t).frontier)
            ((cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n : ℕ) : ℝ≥0∞) μ ∧
          μ.map (fun z => (exS (z.addressSpaces .core).mem,
              extractAllSeeds P 0 sb P.cap w (z.addressSpaces .core).mem)) =
            (DynamicMatching.schemePMF (leafU P) (leafN P)).bind (fun sc => q_init.map (sc, ·)) ∧
          ∀ z ∈ μ.support,
            z.Bounded w ∧ z.addressSpaces .cfg = x.addressSpaces .cfg ∧
            (z.addressSpaces .core).width = w ∧
            (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
            (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
            (∀ a, coreWords h w ≤ a →
              (z.addressSpaces .core).mem a = (x.addressSpaces .core).mem a) ∧
            InitTreePost h w (exS (z.addressSpaces .core).mem) (z.addressSpaces .core).mem :=
  exists_initTree_core.choose_spec.choose_spec.choose_spec

private noncomputable def opConsts : OpPhysConsts := exists_opPhys.choose

private noncomputable def emitOp :
    ∀ {r : ℕ}, 16 + opConsts.nWk ≤ r →
      Cslib.WordRAM.AddressSpace.Code physSig .exact r :=
  exists_opPhys.choose_spec.choose

private theorem emitOp_spec : OpPhysSpec opConsts emitOp :=
  exists_opPhys.choose_spec.choose_spec

private noncomputable def rCore : ℕ := max nInit (16 + opConsts.nWk)

/-- `noncomputable` universal flat register count of `subroutineCode` and `opCode`. -/
noncomputable def rSubconst : ℕ := rCore + 2 * 6 + 2 + 1 + 2

private noncomputable abbrev flatRegs :
    CoreFlatRegs rCore (rCore + 2 * 6 + 2 + 1) rSubconst :=
  CoreFlatRegs.mkContiguous rCore

/-- `noncomputable` sole persistent register of `subroutineCode`, holding runtime `base`. -/
noncomputable def baseReg : Fin rSubconst := flatRegs.rm flatRegs.rBase0

/-- `noncomputable` bump-pointer frontier register of `subroutineCode` (also used as `rLen`). -/
noncomputable def frontierReg : Fin rSubconst := flatRegs.rLen

private noncomputable abbrev widthReg : Fin rSubconst := flatRegs.rW

/-- `noncomputable` universal shared `rootForestPot` multiplier (flat potential multiplies by `3`).
-/
noncomputable def potWeight : ℕ := opConsts.potWeight

/-- `noncomputable` universal flat deterministic worst-case query-time multiplier. -/
noncomputable def cQuery : ℕ := 2292 * opConsts.cQ + 51

/-- `noncomputable` universal flat base per-update multiplier of
`(maxLevelStepCost + 1) * (depth + 1)`. -/
noncomputable def cUpdBase : ℕ := 3 * opConsts.cBase + 33

/-- `noncomputable` universal flat multiplier of `leafRoundsOf` in `opAmortBound`. -/
noncomputable def cUpdRounds : ℕ := 336 * potWeight

/-- `noncomputable` universal flat multiplier of the quadratic rehash-size term in
`opAmortBound`. -/
noncomputable def cUpdReh : ℕ := 3 * opConsts.cReh

/-- `noncomputable` universal coarse `O_{q_min, p_max}(n ^ 2)` per-update multiplier in
`safeCharge`. -/
noncomputable def cSafe : ℕ := cUpdBase + cUpdRounds + 2 * cUpdReh

private theorem rSubconst_gt (k : ℕ) (hk : k < 5) : k < rSubconst := by
  dsimp only [rSubconst]
  omega

private theorem baseReg_val : baseReg.val = rCore + 14 := by
  change rCore + 2 * 6 + 2 = rCore + 14
  omega

private theorem frontierReg_val : frontierReg.val = rCore + 15 := by
  change rCore + 2 * 6 + 2 + 1 = rCore + 15
  omega

private theorem widthReg_val : widthReg.val = rCore + 16 := by
  change rCore + 2 * 6 + 2 + 1 + 1 = rCore + 16
  omega

private theorem widthReg_ne_frontierReg : widthReg ≠ frontierReg :=
  Fin.ne_of_val_ne (by
    rw [widthReg_val, frontierReg_val]
    omega)

private theorem baseReg_ne_frontierReg : baseReg ≠ frontierReg :=
  Fin.ne_of_val_ne (by
    rw [baseReg_val, frontierReg_val]
    omega)

private theorem lowReg_ne_base {k : ℕ} (hk : k < 5) :
    (⟨k, rSubconst_gt k hk⟩ : Fin rSubconst) ≠ baseReg :=
  Fin.ne_of_val_ne (by
    dsimp only
    rw [baseReg_val]
    omega)

private theorem lowReg_ne_frontier {k : ℕ} (hk : k < 5) :
    (⟨k, rSubconst_gt k hk⟩ : Fin rSubconst) ≠ frontierReg :=
  Fin.ne_of_val_ne (by
    dsimp only
    rw [frontierReg_val]
    omega)

private def loadCfgLenCode {r : ℕ} (rBase rLen : Fin r) : Code .exact r :=
  .seq (.op (.const rLen 100)) <|
  .seq (.op (.exactBin .add rLen rBase rLen)) <|
  .seq (.op (.load rLen rLen))
    (.op (.exactBin .add rLen rBase rLen))

private theorem loadCfgLen_not_readsWidth {r : ℕ} (rBase rLen : Fin r) :
    ¬(loadCfgLenCode rBase rLen).ReadsWidth := by
  simp only [loadCfgLenCode, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth, not_or]
  exact ⟨False.elim, by decide, False.elim, by decide⟩

private theorem loadCfgLen_exec {U V n R p_min q_min p_max q_max r w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {rBase rLen : Fin r} {x : Data r}
    (hne : rBase ≠ rLen) (hfit : Fits w (base + fullSpaceWords h w)) (hb : x.regs rBase = base)
    (hcfg : CfgRep h w (decodePhysStore h w base (base + fullSpaceWords h w) x.mem .cfg)) :
    let L := base + fullSpaceWords h w
    ExecBounded w L (loadCfgLenCode rBase rLen) x (x.set rLen L) 4 := by
  intro L
  have h1 : 95 ≤ min 95 (L - (base + 6)) := hcfg.1
  have h100 : x.mem (base + 100) = fullSpaceWords h w := by
    have hs : (if 94 < 95 ∧ base + 6 + 94 < L then
        (if base + 6 + 94 < L then x.mem (base + 6 + 94) else 0) else 0) = fullSpaceWords h w :=
      hcfg.2 94 (by decide)
    rw [ite_eq_left ⟨by decide, by omega⟩, ite_eq_left (by omega),
      show base + 6 + 94 = base + 100 by omega] at hs
    exact hs
  have hf100 : Fits w (base + 100) := (show base + 100 ≤ L by omega).trans_lt hfit
  have hc := ExecBounded.const (B := .exact) (L := L) (d := rLen) (x := x)
    ((Nat.le_add_left 100 base).trans_lt hf100)
  have ha1 := execBounded_add_base (L := L) hne hb hf100
  have hxr : (x.set rLen (base + 100)).regs rLen = base + 100 := by
    rw [Data.set_regs, Function.update_self]
  have hld := ExecBounded.load (B := .exact) (w := w) (L := L) (d := rLen) (a := rLen)
    (x := x.set rLen (base + 100)) (by omega)
  rw [hxr, Data.set_mem, h100, Data.set_set] at hld
  exact hc.seq (ha1.seq (hld.seq (execBounded_add_base (L := L) hne hb hfit)))

private def initHeaderCfgWord {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w i : ℕ) : ℕ :=
  if hi : i < 6 then physPrefixLens h w ⟨i, hi⟩ else canonicalCfgWord h w (i - 6)

/-! ## Section 2: `opCode`, `initSetup`, and `subroutineCode` -/

/-- `noncomputable`, parameter-free flat `Basis.exact` operation dispatcher: loads
`fullSpaceWords h w` from `base + 100` (slot `94`) and adds `base` (`4` steps), loads `w` from
`base + 8` (`3` steps), and runs the `compilePhysToFlat`-lowered seven-port dispatcher
(`26 + 3 * T` steps). -/
noncomputable def opCode : Code .exact rSubconst :=
  .seq (loadCfgLenCode baseReg frontierReg) <|
  .seq (loadCfgWidthCode baseReg widthReg)
    (compilePhysToFlat exactAdditiveSimExact flatRegs (emitOp (le_max_right _ _)))

/-- `noncomputable`, `(h, w)`-indexed flat `Basis.exact` setup code: writes the `6`-word
`physPrefixLens` header and `95`-word `canonicalCfgWord` table (`404` steps), loads `w` (`3`
steps), and runs the `compilePhysToFlat`-lowered `Init.exists_initTree_core` emitter. No code-size
upper bound is claimed. -/
noncomputable def initSetup {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Code .exact rSubconst :=
  .seq (storeConstWords baseReg ⟨0, rSubconst_gt 0 (by decide)⟩ ⟨1, rSubconst_gt 1 (by decide)⟩
      101 0 (initHeaderCfgWord h w)) <|
  .seq (loadCfgWidthCode baseReg widthReg)
    (compilePhysToFlat exactAdditiveSimExact flatRegs
      ((emitInit h (Fin.castLE (le_max_left _ _))).mapPort CorePort.toPhys coreSig_le_physSig))

/-- `noncomputable`, unexposed `(h, w)`-indexed `SubroutineCode .exact rSubconst 0` pairing the
parameter-free `opCode` with `allocSpanConst` (`fullSpaceWords h w` words, `3` steps) and
`initSetup h w`. Marks every register except `baseReg` as caller-overwritable (`input`), leaving a
single persistent register. -/
noncomputable def subroutineCode {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    SubroutineCode .exact rSubconst 0 where
  allocSpan := allocSpanConst baseReg frontierReg ⟨0, rSubconst_gt 0 (by decide)⟩
    (fullSpaceWords h w)
  initSetup := initSetup h w
  code := opCode
  frontierReg := frontierReg
  baseReg := baseReg
  initParams := Fin.elim0
  curReg := ⟨0, rSubconst_gt 0 (by decide)⟩
  zeroReg := ⟨1, rSubconst_gt 1 (by decide)⟩
  oneReg := ⟨2, rSubconst_gt 2 (by decide)⟩
  incCur := .exactBin .add ⟨0, rSubconst_gt 0 (by decide)⟩ ⟨0, rSubconst_gt 0 (by decide)⟩
    ⟨2, rSubconst_gt 2 (by decide)⟩
  input r := decide (r ≠ baseReg)
  output := ⟨3, rSubconst_gt 3 (by decide)⟩

section Projections

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- The operation code of `subroutineCode h w` is the parameter-free `opCode`. -/
theorem subroutineCode_code (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    (subroutineCode h w).code = opCode := by rfl

/-- `subroutineCode h w` marks every register other than `baseReg` as an input register. -/
theorem subroutineCode_input (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    (subroutineCode h w).input = fun r => decide (r ≠ baseReg) := by rfl

/-- The persistent base register of `subroutineCode h w` is `baseReg`. -/
theorem subroutineCode_baseReg (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    (subroutineCode h w).baseReg = baseReg := by rfl

/-- The bump-pointer frontier register of `subroutineCode h w` is `frontierReg`. -/
theorem subroutineCode_frontierReg (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    (subroutineCode h w).frontierReg = frontierReg := by rfl

/-- The setup code of `subroutineCode h w` is `initSetup h w`. -/
theorem subroutineCode_initSetup (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    (subroutineCode h w).initSetup = initSetup h w := by rfl

/-- Both `code` and `initFresh` of `subroutineCode h w` emit at least one instruction before the
final halt. -/
theorem subroutineCode_size_pos (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    0 < (subroutineCode h w).code.size ∧ 0 < (subroutineCode h w).initFresh.size :=
  ⟨Nat.add_pos_left (by decide : 0 < 4) _, Nat.add_pos_left (by decide : 0 < 3) _⟩

/-- None of `initFresh`, `initClear`, or `code` of `subroutineCode h w` reads the CPU word width
`w`. -/
theorem not_readsWidth_subroutineCode (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    ¬(subroutineCode h w).initFresh.ReadsWidth ∧
    ¬(subroutineCode h w).initClear.ReadsWidth ∧
    ¬(subroutineCode h w).code.ReadsWidth := by
  have halloc : ¬(subroutineCode h w).allocSpan.ReadsWidth := by
    simp only [subroutineCode, allocSpanConst, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth, not_or]
    exact ⟨False.elim, False.elim, by decide⟩
  have hzero : ¬(subroutineCode h w).zeroFillCode.ReadsWidth := by
    simp only [SubroutineCode.zeroFillCode, subroutineCode, Code.ReadsWidth, Op.exactBin,
      Op.ReadsWidth, not_or]
    exact ⟨⟨False.elim, False.elim, False.elim, False.elim, by decide⟩, False.elim⟩
  have hinit : ¬(initSetup h w).ReadsWidth := by
    simp only [initSetup, Code.ReadsWidth, not_or]
    exact ⟨storeConstWords_not_readsWidth _ _ _ _ _ _, loadCfgWidth_not_readsWidth _ _,
      compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp
        (emitInit_spec h _ (Fin.castLE_injective _)).1)⟩
  have hop : ¬opCode.ReadsWidth := by
    simp only [opCode, Code.ReadsWidth, not_or]
    exact ⟨loadCfgLen_not_readsWidth _ _, loadCfgWidth_not_readsWidth _ _,
      compilePhysToFlat_not_readsWidth _ _ (emitOp_spec.2 _).1⟩
  exact ⟨not_or.mpr ⟨halloc, hinit⟩, not_or.mpr ⟨halloc, not_or.mpr ⟨hzero, hinit⟩⟩, hop⟩

end Projections

/-! ## Section 3: Representation, Potential, Charges, and Register Interface -/

/-- Flat representation invariant for the subconstant-redundancy dynamic dictionary packed inside
`[base, base + fullSpaceWords h w)` under the always-full sentinel-padding protocol (`padCard = 1`,
`sentCount = n - (Dictionary.dom dict).card`). -/
structure Rep {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (dict : Dictionary.State U) (x : Data rSubconst) : Prop where
  /-- All registers and flat memory cells fit in `w` bits. -/
  bounded : x.Bounded w
  /-- The sole persistent register `baseReg` holds `base`. -/
  base_eq : x.regs baseReg = base
  /-- The `6`-word runtime length header occupies `[base, base + 6)`. -/
  header : HasPackHeaderAt base (physPrefixLens h w)
    (Cslib.WordRAM.AddressSpace.ofMem w (base + fullSpaceWords h w) x.mem)
  /-- The decoded read-only `cfg` port holds the `95` canonical configuration words. -/
  cfg : CfgRep h w (decodePhysStore h w base (base + fullSpaceWords h w) x.mem .cfg)
  /-- The decoded `core` port represents an always-full padded tree matching `castDict h dict`. -/
  tree : CoreTreeRep h w scheme dict (coreMemOf h w base x.mem)

/-- `noncomputable` flat amortized potential `3 * potWeight * rootForestPot` on the decoded `core`
slice (independent of registers and of the dynamic-matching scheme). -/
@[expose] noncomputable def potential {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) (x : Data rSubconst) : ℕ :=
  3 * potWeight * rootForestPot (canonicalTreeLayout h w 0).fe (coreMemOf h w base x.mem)

/-- `noncomputable` expected-step bound for `initSetup h w`:
`433 + 3 * (cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n)`. -/
@[expose] noncomputable def setupTimeBound (q_min p_max n : ℕ) : ℕ :=
  433 + 3 * (cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n)

/-- `noncomputable` coarse per-operation charge for `safeChargeImpl`: `O_{q_min, p_max}(1)` for
`query` and `O_{q_min, p_max}(n ^ 2)` for `insert` and `delete`. -/
@[expose] noncomputable def safeCharge {U : ℕ} (q_min p_max n : ℕ)
    (_ : Dictionary.State U) : Dynamic.Op U → ℕ
  | .query _ => cQuery * (maxLevelStepCost q_min p_max + 1)
  | .insert _ _ | .delete _ => cSafe * (maxLevelStepCost q_min p_max + 1) * n ^ 2

/-- `noncomputable` fine-grained per-operation amortized expected-time bound in `ℝ≥0∞` returned by
`exec_op_coupled`: `cQuery * (maxLevelStepCost q_min p_max + 1)` on `query`, and
`updAmortBound cUpdBase cUpdRounds cUpdReh h scheme s o sw` on `insert` and `delete`. -/
@[expose] noncomputable def opAmortBound {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (sw : (canonicalSchedule h).SeedAssignment × WaitEntries) : ℝ≥0∞ :=
  match o with
  | .query _ => ((cQuery * (maxLevelStepCost q_min p_max + 1) : ℕ) : ℝ≥0∞)
  | .insert _ _ | .delete _ =>
    updAmortBound cUpdBase cUpdRounds cUpdReh h scheme s o sw

/-- `noncomputable` argument encoder placing the operation tag (`0` = `query`, `1` = `insert`,
`2` = `delete`) in register `0`, key `u.val` in register `1`, inserted value `v` in register `2`,
and `0` in all other registers. -/
@[expose] noncomputable def encode {U : ℕ} : Dynamic.Op U → Fin rSubconst → ℕ
  | .query u, i => match i.val with | 1 => u.val | _ => 0
  | .insert u v, i => match i.val with | 0 => 1 | 1 => u.val | 2 => v | _ => 0
  | .delete u, i => match i.val with | 0 => 2 | 1 => u.val | _ => 0

/-- `noncomputable` partial argument-matching predicate checking registers `0..2` for `o`. -/
@[expose] noncomputable def argMatch {U : ℕ} : Dynamic.Op U → (Fin rSubconst → ℕ) → Prop :=
  opPhysArgMatch (by exact Nat.le_of_lt (rSubconst_gt 3 (by decide)))

/-- `noncomputable` output decoder reading `Option ℕ` from registers `(3, 4)` for `query` (any
nonzero tag in register `3` decodes as `some (some (regs 4))`) and returning `some ()` for `insert`
and `delete`. -/
@[expose] noncomputable def decode {U : ℕ} :
    (o : Dynamic.Op U) → (Fin rSubconst → ℕ) → Option o.Result
  | .query _, regs =>
    if regs ⟨3, by exact rSubconst_gt 3 (by decide)⟩ = 0 then some none
    else some (some (regs ⟨4, by exact rSubconst_gt 4 (by decide)⟩))
  | .insert _ _, _ => some ()
  | .delete _, _ => some ()

/-! ## Section 4: Flat Decoding, Framing, and Coupled Execution Theorems -/

section Exec

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Under `Rep`, every leaf domain recovered from `obsSW h w base x` and `canonPaddedSet h dict`
has exact cardinality `P.nLow P.depth` (equal to `leafN P`). -/
theorem Rep.card_leafDomOfWaitEntries
    {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {dict : Dictionary.State U} {x : Data rSubconst}
    (hrep : Rep h w base scheme dict x)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    (leafDomOfWaitEntries (canonicalSchedule h) (obsSW h w base x).1 (obsSW h w base x).2
      (canonPaddedSet h dict) u).card =
      (canonicalSchedule h).nLow (canonicalSchedule h).depth := by
  obtain ⟨st, dp, sl, hmr, hm, hwfp, hsc⟩ := hrep.tree
  have hobs : obsSW h w base x = (st.seeds, waitEntriesOf (canonicalSchedule h) st) :=
    obsSWMem_of_treeMemRep hmr
  rw [hobs, ← paddedDom_eq_canonPaddedSet hm hsc, ← leafDom_eq_of_wellFormedPadded hwfp u]
  exact (st.leaves u).card_dom

private theorem decodePhysStore_congr_fp
    (h : ValidRegime U V n R p_min q_min p_max q_max) {w base : ℕ} {m m' : ℕ → ℕ}
    (heq : ∀ a ∈ (Block.mk base (fullSpaceWords h w)).footprint, m' a = m a) :
    decodePhysStore h w base (base + fullSpaceWords h w) m' =
      decodePhysStore h w base (base + fullSpaceWords h w) m := by
  have hsl (off len : ℕ) :
      (Cslib.WordRAM.AddressSpace.ofMem w (base + fullSpaceWords h w) m').slice (base + off) len =
        (Cslib.WordRAM.AddressSpace.ofMem w (base + fullSpaceWords h w) m).slice
          (base + off) len :=
    Cslib.WordRAM.AddressSpace.ext rfl rfl (funext fun i => by
      dsimp only [Cslib.WordRAM.AddressSpace.slice, Cslib.WordRAM.AddressSpace.ofMem]
      split_ifs with h1 h2
      · exact heq _ (Block.mem_footprint.mpr
          ⟨(Nat.le_add_right base off).trans (Nat.le_add_right _ i), h2⟩)
      · rfl
      · rfl)
  funext p
  dsimp only [decodePhysStore]
  cases p <;> exact hsl _ _

private theorem decodePhysData_ready
    (h : ValidRegime U V n R p_min q_min p_max q_max) {w base : ℕ} {x : Data rSubconst}
    (hx : x.Bounded w) (hfit : Fits w (base + fullSpaceWords h w))
    (hcfg : CfgRep h w (decodePhysStore h w base (base + fullSpaceWords h w) x.mem .cfg)) :
    PhysRehashReady h w (decodePhysData h w base (base + fullSpaceWords h w) flatRegs x) := by
  let lp := physPrefixLens h w
  let L := base + fullSpaceWords h w
  have h6 : packOffset lp 6 =
      6 + lp ⟨0, by decide⟩ + lp ⟨1, by decide⟩ + lp ⟨2, by decide⟩ +
      lp ⟨3, by decide⟩ + lp ⟨4, by decide⟩ + lp ⟨5, by decide⟩ := packOffset_physPrefixLens h w
  have hpo : packOffset lp 6 ≤ fullSpaceWords h w := Nat.le_add_right _ _
  have hhost := ofMem_bounded (fr := L) fun a _ => hx.2 a
  have hfr_fit (j : Fin 6) : Fits w (min (lp j) (L - (base + packOffset lp j.val))) :=
    (Nat.min_le_left _ _).trans_lt ((physPrefixLens_le_fullSpaceWords h w j).trans_lt
      ((Nat.le_add_left _ base).trans_lt hfit))
  have hp1 : packOffset lp 1 = 6 + lp ⟨0, by decide⟩ := rfl
  have hp4 : packOffset lp 4 =
      6 + lp ⟨0, by decide⟩ + lp ⟨1, by decide⟩ + lp ⟨2, by decide⟩ + lp ⟨3, by decide⟩ := rfl
  have hp5 : packOffset lp 5 =
      6 + lp ⟨0, by decide⟩ + lp ⟨1, by decide⟩ + lp ⟨2, by decide⟩ +
      lp ⟨3, by decide⟩ + lp ⟨4, by decide⟩ := rfl
  refine ⟨⟨fun _ => hx.1 _, fun p => by cases p <;> exact hhost.slice _ _⟩, hcfg,
    rfl, le_min le_rfl (show lp ⟨1, by decide⟩ ≤ L - (base + packOffset lp 1) by omega),
    hfr_fit 1,
    rfl, le_min le_rfl (show lp ⟨4, by decide⟩ ≤ L - (base + packOffset lp 4) by omega),
    hfr_fit 4,
    rfl, le_min le_rfl (show lp ⟨5, by decide⟩ ≤ L - (base + packOffset lp 5) by omega),
    hfr_fit 5⟩

private theorem physFlatFrame_exit
    {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}
    {x₀ z : Data rSubconst}
    (hf : PhysFlatFrame h w base (base + fullSpaceWords h w) flatRegs x₀ z) :
    z.regs baseReg = x₀.regs baseReg ∧
    z.regs frontierReg = x₀.regs frontierReg ∧
    Modifies (Block.mk base (fullSpaceWords h w)).footprint x₀.mem z.mem := by
  refine ⟨hf.regs_out baseReg (fun ⟨i, hi⟩ => flatRegs.rBase0_notMem ⟨i, flatRegs.rm_inj hi⟩),
    hf.regs_out frontierReg (fun ⟨i, hi⟩ => flatRegs.rLen_notMem ⟨flatRegs.pack.slot i, hi⟩),
    fun a ha => ?_⟩
  by_cases hlt : a < base
  · exact hf.below_eq a hlt
  · exact hf.modifies a fun hr =>
      ha (Block.mem_footprint.mpr ⟨Nat.le_of_not_lt hlt, Finset.mem_range.mp hr⟩)

private theorem storeHeaderCfg_exec
    (h : ValidRegime U V n R p_min q_min p_max q_max) {w base : ℕ} {x₁ : Data rSubconst}
    (hU : Fits w U) (hV : Fits w V) (hx₁ : x₁.Bounded w)
    (hfitL : Fits w (base + fullSpaceWords h w))
    (hb : x₁.regs baseReg = base) (hfr : x₁.regs frontierReg = base + fullSpaceWords h w) :
    let L := base + fullSpaceWords h w
    ∃ x₂ : Data rSubconst,
      ExecBounded w L
        (storeConstWords baseReg ⟨0, rSubconst_gt 0 (by decide)⟩ ⟨1, rSubconst_gt 1 (by decide)⟩
          101 0 (initHeaderCfgWord h w)) x₁ x₂ 404 ∧
      x₂.Bounded w ∧ x₂.regs baseReg = base ∧ x₂.regs frontierReg = L ∧
      HasPackHeaderAt base (physPrefixLens h w) (Cslib.WordRAM.AddressSpace.ofMem w L x₂.mem) ∧
      CfgRep h w (decodePhysStore h w base L x₂.mem .cfg) ∧
      Modifies (Block.mk base (fullSpaceWords h w)).footprint x₁.mem x₂.mem := by
  intro L
  have h6 := packOffset_physPrefixLens h w
  have h0p : physPrefixLens h w ⟨0, by decide⟩ = 95 := rfl
  have hpo : packOffset (physPrefixLens h w) 6 ≤ fullSpaceWords h w := Nat.le_add_right _ _
  have h101 : base + 0 + 101 ≤ L := by omega
  have hfitf (i : ℕ) (_ : i < 101) : Fits w (initHeaderCfgWord h w (0 + i)) := by
    dsimp only [initHeaderCfgWord]
    split_ifs with hi
    · exact (physPrefixLens_le_fullSpaceWords h w ⟨0 + i, hi⟩).trans_lt
        ((Nat.le_add_left _ base).trans_lt hfitL)
    · exact canonicalCfgWord_fits h hU.le hV.le _
  obtain ⟨x₂, hex, hreg, hmem, hout⟩ := storeConstWords_exec
    (lowReg_ne_base (k := 0) (by decide)).symm (lowReg_ne_base (k := 1) (by decide)).symm
    (Fin.ne_of_val_ne (show 0 ≠ 1 by decide)) hfitL.le (initHeaderCfgWord h w) 101 0 x₁ hb h101
    hfitf
  refine ⟨x₂, hex, hex.bounded hx₁,
    (hreg baseReg (lowReg_ne_base (by decide)).symm (lowReg_ne_base (by decide)).symm).trans hb,
    (hreg frontierReg (lowReg_ne_frontier (by decide)).symm
      (lowReg_ne_frontier (by decide)).symm).trans hfr,
    ⟨show base + packOffset (physPrefixLens h w) 6 ≤ L by omega, fun i => ?_⟩,
    ⟨le_min le_rfl (show 95 ≤ L - (base + 6) by omega), fun i hi => ?_⟩,
    fun a ha => hout a (by
      have hnm : ¬(Block.mk base (fullSpaceWords h w)).Owns a := mt Block.mem_footprint.mpr ha
      dsimp only [Block.Owns] at hnm
      omega)⟩
  · have hm := hmem i.val (by omega)
    rw [Nat.zero_add, initHeaderCfgWord, dite_eq_left i.isLt] at hm
    exact (ite_eq_left (show base + i.val < L by omega)).trans hm
  · have hi95 : i < 95 := hi
    have hm := hmem (6 + i) (by omega)
    rw [Nat.zero_add, initHeaderCfgWord, dite_eq_right (by omega), Nat.add_sub_cancel_left] at hm
    change (if i < 95 ∧ base + 6 + i < L then
      (if base + 6 + i < L then x₂.mem (base + 6 + i) else 0) else 0) = canonicalCfgWord h w i
    rwa [ite_eq_left ⟨hi95, by omega⟩, ite_eq_left (by omega), Nat.add_assoc base 6 i]

private theorem initTreePost_unpack {w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {m : ℕ → ℕ} (hU : U ≤ 2 ^ w) (hp : InitTreePost h w scheme m) :
    let P := canonicalSchedule h
    let g := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w m
    obsSWMem h w m = (g, canonFullWait P g (P.paddedDom P.initPaddedDict)) ∧
    CoreTreeRep h w scheme (Dictionary.empty U) m ∧
    3 * potWeight * rootForestPot (canonicalTreeLayout h w 0).fe m ≤ 3 * potWeight * 10100 * n := by
  intro P g
  obtain ⟨st, sl, hsd, hsc, hsr, hwf, hwe⟩ := hp
  have hmr := (treeMemRep_iff_treeStoreRep (fr := 0 + totalSpaceWords h w) h hU le_rfl
    scheme st m).mpr hsr
  obtain ⟨_, hcore, _⟩ := hmr.rootRep
  refine ⟨by rw [obsSWMem_of_treeMemRep hmr, hwe, hsd],
    ⟨st, P.initPaddedDict, sl, hmr, hsc.symm ▸ P.matchesExternal_initPaddedDict, hwf, by
      rw [hsc, canonicalSchedule_cap, Dictionary.card_dom_empty, Nat.sub_zero]⟩,
    (Nat.mul_le_mul_left (3 * potWeight) (rootForestPot_le hcore)).trans_eq
      (Nat.mul_assoc _ _ _).symm⟩

/-- Coupled flat execution of `(subroutineCode h w).initSetup` on arbitrary dirty memory (no
zero-initialization and no separate `Fits w (base + fullSpaceWords h w)` premise; the latter follows
from `hx₁` and `hfr`). Produces the exact `(scheme, (seeds, canonFullWait))` product law,
`Rep` for `Dictionary.empty U`, and `potential ≤ 3 * potWeight * 10100 * n` within
`setupTimeBound q_min p_max n` expected steps inside `[0, base + fullSpaceWords h w)`. -/
theorem setup_exec_coupled {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) {x₁ : Data rSubconst}
    (hx₁ : x₁.Bounded w)
    (hb : x₁.regs (subroutineCode h w).baseReg = base)
    (hfr : x₁.regs (subroutineCode h w).frontierReg = base + fullSpaceWords h w) :
    let P := canonicalSchedule h
    let L := base + fullSpaceWords h w
    let S_init := P.paddedDom P.initPaddedDict
    let q_init := Cslib.OracleComp.evalWith
      (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
      (P.initIdealTrunc (P.depth + 1) le_rfl S_init >>= fun ts => pure ts.toFull)
    ∃ ν₀ : PMF (DynamicMatching.Scheme (leafU P) (leafN P) × Data rSubconst),
      ExecCodeDistBounded w L (subroutineCode h w).initSetup x₁ (ν₀.map Prod.snd)
        (setupTimeBound q_min p_max n : ℝ≥0∞) ∧
      ν₀.map (fun p => (p.1, obsSW h w base p.2)) =
        (DynamicMatching.schemePMF (leafU P) (leafN P)).bind
          (fun sc => q_init.map fun g => (sc, (g, canonFullWait P g S_init))) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs (subroutineCode h w).frontierReg = L ∧
        Rep h w base p.1 (Dictionary.empty U) p.2 ∧
        potential h w base p.2 ≤ 3 * potWeight * 10100 * n ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x₁.mem p.2.mem := by
  intro P L S_init q_init
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  let exS (m : ℕ → ℕ) :=
    extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) m
  let seedsOf (m : ℕ → ℕ) := extractAllSeeds P 0 sb P.cap w m
  have hfitL : Fits w L := hfr.symm.le.trans_lt (hx₁.1 frontierReg)
  obtain ⟨x₂, he1, hx₂, hb2, hfr2, hhdr2, hcfg2, hmod1⟩ :=
    storeHeaderCfg_exec h hU hV hx₁ hfitL hb hfr
  obtain ⟨he2, hx₃, hrm3, hfr3, -, -, -⟩ :=
    flatRegs.loadCfgWidth_core h widthReg_ne_frontierReg hx₂ hb2 hfr2 hhdr2.1 hcfg2
  let x₃ := x₂.set widthReg w
  have hb3 : x₃.regs baseReg = base := (hrm3 flatRegs.rBase0).trans hb2
  have hrdy := decodePhysData_ready h hx₃ hfitL hcfg2
  let tmp : Fin nInit → Fin rCore := Fin.castLE (le_max_left _ _)
  obtain ⟨μc, hexc, hlawc, hsupc⟩ :=
    (emitInit_spec h tmp (Fin.castLE_injective _)).2
      (physToCore (decodePhysData h w base L flatRegs x₃)) hU hV hrdy.toCore.bounded
      hrdy.cfg hrdy.core_width hrdy.core_fr hrdy.core_fr_fits
  obtain ⟨μp, hexp, hlawp, hsupp⟩ := liftCoreDist (tmp := tmp)
    (P := fun _ m => InitTreePost h w (exS m) m)
    (obs := fun m => (exS m, seedsOf m)) hrdy hexc fun zc hzc => by
      obtain ⟨hbd, hcf, hw, hfe, hrg, htl, hpost⟩ := hsupc zc hzc
      exact ⟨⟨hbd, hcf, hw, hfe, hrg, htl⟩, hpost⟩
  obtain ⟨ν, hexf, hri⟩ := compilePhysToFlat_execDist h exactAdditiveSimExact flatRegs
    hx₃ hb3 hfr3 (by simp only [Data.set_regs, Function.update_self]) hhdr2 hexp
  have hpost (z : Data rSubconst) (hz : z ∈ ν.support) :=
    let ⟨_, _, hp⟩ := hsupp (decodePhysData h w base L flatRegs z)
      (hri.map_eq ▸ (PMF.mem_support_map_iff ..).mpr ⟨z, hz, rfl⟩)
    initTreePost_unpack hU.le hp
  let ν₀ := ν.map fun z => (exS (coreMemOf h w base z.mem), z)
  have hsnd : ν = ν₀.map Prod.snd := by
    dsimp only [ν₀]
    rw [PMF.map_comp]
    exact (PMF.map_id ν).symm
  have htime : ((404 : ℕ) : ℝ≥0∞) + (((3 : ℕ) : ℝ≥0∞) +
      (26 + 3 * ((cInitTree * (maxLevelStepCost q_min p_max + 1) * n *
        Nat.logStar n : ℕ) : ℝ≥0∞))) ≤ (setupTimeBound q_min p_max n : ℝ≥0∞) := le_of_eq (by
    simp only [setupTimeBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring)
  refine ⟨ν₀, ((ExecCodeDistBounded.of_execBounded he1).seq_pure
      ((ExecCodeDistBounded.of_execBounded he2).seq_pure hexf)).congr_dist hsnd htime,
    ?_, fun p hp => ?_⟩
  · let lift (sg : DynamicMatching.Scheme (leafU P) (leafN P) × P.SeedAssignment) :=
      (sg.1, (sg.2, canonFullWait P sg.2 S_init))
    have h1 : ν₀.map (fun p => (p.1, obsSW h w base p.2)) =
        ((ν.map (decodePhysData h w base L flatRegs)).map
          (fun zp => (exS (zp.addressSpaces .core).mem,
            seedsOf (zp.addressSpaces .core).mem))).map lift := by
      simp only [ν₀, PMF.map_comp, Function.comp_def, lift]
      exact map_congr_on_support ν _ _ fun z hz => congrArg (Prod.mk _) (hpost z hz).1
    rw [h1, hri.map_eq, hlawp, hlawc, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, lift]
    rfl
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp
    have hff := hri.support_inv z hz
    obtain ⟨hbz, hfrz, hmod2⟩ := physFlatFrame_exit hff
    obtain ⟨_, htr, hpot⟩ := hpost z hz
    exact ⟨hfrz.trans hfr3, ⟨hff.bounded, hbz.trans hb3, hff.header, hff.cfg_eq.symm ▸ hcfg2, htr⟩,
      hpot, fun a ha => (hmod2 a ha).trans (hmod1 a ha)⟩

/-- Coupled flat execution of `(subroutineCode h w).initFresh` on arbitrary dirty memory (no
zero-initialization; requires `Fits w (base + fullSpaceWords h w)` since `frontierReg` enters at
`base`), running in `((3 : ℕ) : ℝ≥0∞) + setupTimeBound q_min p_max n` expected steps (matching
`safeChargeImpl.initTime`). -/
theorem initFresh_exec_coupled {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {x : Data rSubconst} (hx : x.Bounded w)
    (hfr : x.regs (subroutineCode h w).frontierReg = base) :
    let P := canonicalSchedule h
    let L := base + fullSpaceWords h w
    let S_init := P.paddedDom P.initPaddedDict
    let q_init := Cslib.OracleComp.evalWith
      (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
      (P.initIdealTrunc (P.depth + 1) le_rfl S_init >>= fun ts => pure ts.toFull)
    ∃ ν₀ : PMF (DynamicMatching.Scheme (leafU P) (leafN P) × Data rSubconst),
      ExecCodeDist w (subroutineCode h w).initFresh x (ν₀.map Prod.snd)
        (((3 : ℕ) : ℝ≥0∞) + (setupTimeBound q_min p_max n : ℝ≥0∞)) ∧
      ν₀.map (fun p => (p.1, obsSW h w base p.2)) =
        (DynamicMatching.schemePMF (leafU P) (leafN P)).bind
          (fun sc => q_init.map fun g => (sc, (g, canonFullWait P g S_init))) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs (subroutineCode h w).frontierReg = L ∧
        Rep h w base p.1 (Dictionary.empty U) p.2 ∧
        potential h w base p.2 ≤ 3 * potWeight * 10100 * n ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem p.2.mem := by
  obtain ⟨x₁, hsp, hmem, hb1, hfr1, _⟩ := execWithin_allocSpanConst
    (initParams := Fin.elim0) (params := Fin.elim0) hfit hfr (fun j => j.elim0)
    baseReg_ne_frontierReg (lowReg_ne_base (k := 0) (by decide)).symm
    (lowReg_ne_frontier (k := 0) (by decide)).symm (fun j => j.elim0)
  obtain ⟨ν₀, hset, hlaw, hsup⟩ := setup_exec_coupled h hU hV (hsp.bounded hx) hb1 hfr1
  rw [hmem] at hsup
  exact ⟨ν₀, (ExecCodeDist.of_execWithin hsp).seq_pure hset.toExecCodeDist, hlaw, hsup⟩

private theorem opPrologue_flat {w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {x : Data rSubconst}
    (hfit : Fits w (base + fullSpaceWords h w)) (hrep : Rep h w base scheme s x) :
    let L := base + fullSpaceWords h w
    let x₁ := x.set frontierReg L
    let x₂ := x₁.set widthReg w
    ExecBounded w L (loadCfgLenCode baseReg frontierReg) x x₁ 4 ∧
    ExecBounded w L (loadCfgWidthCode baseReg widthReg) x₁ x₂ 3 ∧
    x₂.Bounded w ∧ x₂.regs baseReg = base ∧ x₂.regs frontierReg = L ∧ x₂.regs widthReg = w ∧
    PhysRehashReady h w (decodePhysData h w base L flatRegs x₂) ∧
    ∀ i : Fin rCore, (decodePhysData h w base L flatRegs x₂).regs i =
      x.regs (flatRegs.rm (flatRegs.pack.regMap i)) := by
  intro L x₁ x₂
  have he1 := loadCfgLen_exec h baseReg_ne_frontierReg hfit hrep.base_eq hrep.cfg
  have hb1 : x₁.regs baseReg = base := by
    simp only [x₁, Data.set_regs, Function.update_of_ne baseReg_ne_frontierReg, hrep.base_eq]
  obtain ⟨he2, hx₂, hrm2, hfr2, -, -, -⟩ := flatRegs.loadCfgWidth_core h widthReg_ne_frontierReg
    (he1.bounded hrep.bounded) hb1 (by
      change (x.set frontierReg L).regs frontierReg = L
      rw [Data.set_regs, Function.update_self])
    hrep.header.1 hrep.cfg
  refine ⟨he1, he2, hx₂, (hrm2 flatRegs.rBase0).trans hb1, hfr2,
    by simp only [x₂, Data.set_regs, Function.update_self],
    decodePhysData_ready h hx₂ hfit hrep.cfg, fun i => ?_⟩
  exact (hrm2 (flatRegs.pack.regMap i)).trans (by
    have hne : flatRegs.rm (flatRegs.pack.regMap i) ≠ frontierReg :=
      fun he => flatRegs.rLen_notMem ⟨_, he⟩
    simp only [Data.set_regs, Function.update_of_ne hne])

/-- Deterministic worst-case query execution of the parameter-free `opCode` inside
`[0, base + fullSpaceWords h w)` in at most `cQuery * (maxLevelStepCost q_min p_max + 1)` steps
(executing zero `.rand` instructions since `ExecBounded` rejects `.rand`). Preserves `Rep`,
`potential`, and `obsSW`, and modifies only `(Block.mk base (fullSpaceWords h w)).footprint`. -/
theorem query_worstCase_steps {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {u : Fin U} {x : Data rSubconst}
    (hrep : Rep h w base scheme s x) (harg : argMatch (.query u) x.regs) :
    ∃ z : Data rSubconst,
      ExecBounded w (base + fullSpaceWords h w) opCode x z
        (cQuery * (maxLevelStepCost q_min p_max + 1)) ∧
      decode (.query u) z.regs = some (s u) ∧
      Rep h w base scheme s z ∧
      potential h w base z = potential h w base x ∧
      obsSW h w base z = obsSW h w base x ∧
      Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem z.mem := by
  let L := base + fullSpaceWords h w
  obtain ⟨he1, he2, hx₂, hb2, hfr2, hw2, hrdy, hreg⟩ := opPrologue_flat hfit hrep
  have hrun := (emitOp_spec.2 (le_max_right nInit (16 + opConsts.nWk))).2
    (decodePhysData h w base L flatRegs ((x.set frontierReg L).set widthReg w))
    hU hV hrdy hrep.tree
  obtain ⟨yp, hexp, hr3, hr4, htr, hpot, hobs⟩ := hrun.1 u
    ((hreg _).trans harg.1) ((hreg _).trans harg.2)
  obtain ⟨yp', _, z, ⟨hy_eq, _⟩, hexf, hdec, hff⟩ :=
    compilePhysToFlat_execBounded h exactAdditiveSimExact flatRegs hx₂ hb2 hfr2 hw2 hrep.header hexp
  have hdz : decodePhysData h w base L flatRegs z = yp := hdec.trans hy_eq
  obtain ⟨hbz, _, hmod⟩ := physFlatFrame_exit hff
  have hcm : (yp.addressSpaces .core).mem = coreMemOf h w base z.mem :=
    congrArg Cslib.WordRAM.AddressSpace.mem
      (congrFun (congrArg Cslib.WordRAM.AddressSpace.Data.addressSpaces hdz.symm) PhysPort.core)
  have hzr (i : Fin rCore) : z.regs (flatRegs.rm (flatRegs.pack.regMap i)) = yp.regs i :=
    congrFun (congrArg Cslib.WordRAM.AddressSpace.Data.regs hdz) i
  have htime : 4 + (3 + (26 + 3 * (764 * opConsts.cQ * (maxLevelStepCost q_min p_max + 1) + 6))) ≤
      cQuery * (maxLevelStepCost q_min p_max + 1) := by
    set Mq := maxLevelStepCost q_min p_max + 1
    have h51 : 51 ≤ 51 * Mq := Nat.le_mul_of_pos_right 51 (Nat.succ_pos _)
    have hr : 2292 * opConsts.cQ * Mq + 51 * Mq = cQuery * Mq := by
      dsimp only [cQuery]
      ring
    have hm : 3 * (764 * opConsts.cQ * Mq) = 2292 * opConsts.cQ * Mq := by ring
    omega
  refine ⟨z, (he1.seq (he2.seq hexf)).mono htime, ?_,
    ⟨hff.bounded, hbz.trans hb2, hff.header, hff.cfg_eq.symm ▸ hrep.cfg, hcm ▸ htr⟩,
    congrArg (3 * potWeight * ·)
      ((congrArg (rootForestPot (canonicalTreeLayout h w 0).fe) hcm.symm).trans hpot),
    (congrArg (obsSWMem h w) hcm.symm).trans hobs, hmod⟩
  dsimp only [decode]
  have hz3 : z.regs ⟨3, rSubconst_gt 3 (by decide)⟩ = if (s u).isSome then 1 else 0 :=
    (hzr _).trans hr3
  have hz4 : z.regs ⟨4, rSubconst_gt 4 (by decide)⟩ = (s u).getD 0 := (hzr _).trans hr4
  rw [hz3, hz4]
  cases s u with
  | none => rfl
  | some _ => rfl

private theorem opAmort_eq_upd {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {o : Dynamic.Op U}
    {sw : (canonicalSchedule h).SeedAssignment × WaitEntries} (hnq : ∀ u, o ≠ .query u) :
    opAmortBound h scheme s o sw = updAmortBound cUpdBase cUpdRounds cUpdReh h scheme s o sw := by
  cases o with
  | query u => exact absurd rfl (hnq u)
  | insert _ _ | delete _ => rfl

private theorem updAmort_scale {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {o : Dynamic.Op U}
    {sw : (canonicalSchedule h).SeedAssignment × WaitEntries}
    (hnq : ∀ u, o ≠ .query u) :
    (33 : ℝ≥0∞) + 3 * updAmortBound opConsts.cBase (112 * opConsts.potWeight) opConsts.cReh
        h scheme s o sw ≤
      opAmortBound h scheme s o sw := by
  rw [opAmort_eq_upd hnq]
  let Mq := maxLevelStepCost q_min p_max + 1
  let D := (canonicalSchedule h).depth + 1
  have hbase : (33 : ℝ≥0∞) + 3 * ((opConsts.cBase * Mq * D : ℕ) : ℝ≥0∞) ≤
      ((cUpdBase * Mq * D : ℕ) : ℝ≥0∞) := by
    have hnat : 33 + 3 * (opConsts.cBase * Mq * D) ≤ cUpdBase * Mq * D := by
      have h33 : 33 ≤ 33 * (Mq * D) :=
        Nat.le_mul_of_pos_right 33 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have hr : 3 * (opConsts.cBase * Mq * D) + 33 * (Mq * D) = cUpdBase * Mq * D := by
        dsimp only [cUpdBase]
        ring
      omega
    refine le_trans ?_ (Nat.cast_le.mpr hnat)
    exact le_of_eq (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat])
  dsimp only [updAmortBound]
  cases opSwapKeys h s o with
  | none => exact hbase
  | some zx =>
    rcases zx with ⟨z, xk⟩
    dsimp only
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add hbase le_rfl) le_rfl)
    dsimp only [Mq, D]
    simp only [cUpdRounds, cUpdReh, potWeight, Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem argMatch_to_phys {o : Dynamic.Op U} {regs : Fin rSubconst → ℕ}
    {pregs : Fin rCore → ℕ} (h3 : 3 ≤ rCore)
    (hreg : ∀ i : Fin rCore, pregs i = regs (flatRegs.rm (flatRegs.pack.regMap i)))
    (harg : argMatch o regs) : opPhysArgMatch h3 o pregs := by
  cases o with
  | query _ => exact ⟨(hreg _).trans harg.1, (hreg _).trans harg.2⟩
  | insert _ _ =>
    obtain ⟨h0, h1, h2⟩ := harg
    exact ⟨(hreg _).trans h0, (hreg _).trans h1, (hreg _).trans h2⟩
  | delete _ => exact ⟨(hreg _).trans harg.1, (hreg _).trans harg.2⟩

/-- Coupled flat execution of the parameter-free `opCode` for any admissible `Dynamic.Op U` inside
`[0, base + fullSpaceWords h w)`. Realizes the scheme-independent `opSeedWaitLaw` on `obsSW`,
decodes `(Dynamic.step s o).2`, preserves `Rep` at `(Dynamic.step s o).1`, modifies only
`(Block.mk base (fullSpaceWords h w)).footprint`, and satisfies the fine-grained amortized
expected-time bound `opAmortBound`. -/
theorem exec_op_coupled {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {o : Dynamic.Op U} {x : Data rSubconst}
    (hval : Dynamic.valid V n s o) (hrep : Rep h w base scheme s x)
    (harg : argMatch o x.regs) :
    ∃ (ν : PMF (Data rSubconst)) (T : ℝ≥0∞),
      ExecCodeDistBounded w (base + fullSpaceWords h w) opCode x ν T ∧
      ν.map (obsSW h w base) = opSeedWaitLaw h s o (obsSW h w base x) ∧
      (∀ z ∈ ν.support,
        decode o z.regs = some (Dynamic.step s o).2 ∧
        Rep h w base scheme (Dynamic.step s o).1 z ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem z.mem) ∧
      T + ∑' z, ν z * (potential h w base z : ℝ≥0∞) ≤
        (potential h w base x : ℝ≥0∞) + opAmortBound h scheme s o (obsSW h w base x) := by
  by_cases hq : ∃ u, o = .query u
  · rcases hq with ⟨u, rfl⟩
    obtain ⟨z, hex, hdec, hrep', hpot, hobs, hmod⟩ :=
      query_worstCase_steps h hU hV hfit hrep harg
    refine ⟨PMF.pure z, _, ExecCodeDistBounded.of_execBounded hex,
      (PMF.pure_map _ _).trans (congrArg PMF.pure hobs),
      fun q hq => (PMF.mem_support_pure_iff _ _).mp hq ▸ ⟨hdec, hrep', hmod⟩, ?_⟩
    rw [tsum_pure_mul, hpot, add_comm]
    exact le_rfl
  · have hnq : ∀ u, o ≠ .query u := fun u hu => hq ⟨u, hu⟩
    let L := base + fullSpaceWords h w
    obtain ⟨he1, he2, hx₂, hb2, hfr2, hw2, hrdy, hreg⟩ := opPrologue_flat hfit hrep
    let x₂ := (x.set frontierReg L).set widthReg w
    have hrun := (emitOp_spec.2 (le_max_right nInit (16 + opConsts.nWk))).2
      (decodePhysData h w base L flatRegs x₂) hU hV hrdy hrep.tree
    obtain ⟨μ, Tp, hexp, hlaw, hsup, ham⟩ := hrun.2 o hnq hval (argMatch_to_phys _ hreg harg)
    obtain ⟨ν, hexf, hri⟩ := compilePhysToFlat_execDist h exactAdditiveSimExact flatRegs
      hx₂ hb2 hfr2 hw2 hrep.header hexp
    have hexAll := ((ExecCodeDistBounded.of_execBounded he1).seq_pure
      ((ExecCodeDistBounded.of_execBounded he2).seq_pure hexf)).mono
      (show ((4 : ℕ) : ℝ≥0∞) + (((3 : ℕ) : ℝ≥0∞) + (26 + 3 * Tp)) ≤ 33 + 3 * Tp from
        le_of_eq (by
          simp only [Nat.cast_ofNat]
          ring))
    let φ (yp : Cslib.WordRAM.AddressSpace.Data PhysPort rCore) : ℝ≥0∞ :=
      ((opConsts.potWeight * rootForestPot (canonicalTreeLayout h w 0).fe
        (yp.addressSpaces .core).mem : ℕ) : ℝ≥0∞)
    have hpeq (z : Data rSubconst) :
        (potential h w base z : ℝ≥0∞) = 3 * φ (decodePhysData h w base L flatRegs z) := by
      simp only [potential, φ, potWeight, coreMemOf, decodePhysData, L,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hts : ∑' z, ν z * (potential h w base z : ℝ≥0∞) = 3 * ∑' yp, μ yp * φ yp := by
      simp only [hpeq]
      rw [← tsum_map_mul ν (decodePhysData h w base L flatRegs) (fun yp => 3 * φ yp), hri.map_eq]
      simp only [mul_left_comm _ (3 : ℝ≥0∞), ENNReal.tsum_mul_left]
      rfl
    refine ⟨ν, 33 + 3 * Tp, hexAll, ?_, fun z hz => ?_, ?_⟩
    · have hm := congrArg (PMF.map fun (yp : Cslib.WordRAM.AddressSpace.Data PhysPort rCore) =>
        obsSWMem h w (yp.addressSpaces .core).mem) hri.map_eq
      rw [PMF.map_comp] at hm
      exact hm.trans hlaw
    · have hff := hri.support_inv z hz
      obtain ⟨hbz, _, hmod⟩ := physFlatFrame_exit hff
      have hzm : decodePhysData h w base L flatRegs z ∈ μ.support :=
        hri.map_eq ▸ (PMF.mem_support_map_iff ..).mpr ⟨z, hz, rfl⟩
      refine ⟨by cases o with
          | query u => exact absurd rfl (hnq u)
          | insert _ _ | delete _ => rfl,
        ⟨hff.bounded, hbz.trans hb2, hff.header, hff.cfg_eq.symm ▸ hrep.cfg, hsup _ hzm⟩, hmod⟩
    · have hpx : 3 * ((opConsts.potWeight * rootForestPot (canonicalTreeLayout h w 0).fe
          ((decodePhysData h w base L flatRegs x₂).addressSpaces .core).mem : ℕ) : ℝ≥0∞) =
          (potential h w base x : ℝ≥0∞) := (hpeq x₂).symm
      rw [hts, add_assoc, ← mul_add]
      refine (add_le_add le_rfl (mul_le_mul_right ham 3)).trans ?_
      rw [mul_add, hpx, ← add_assoc, add_comm (33 : ℝ≥0∞), add_assoc]
      exact add_le_add le_rfl (updAmort_scale hnq)

/-! ## Section 5: Coarse-Charge `StateTransitionImpl` Certificate -/

private theorem opAmortBound_le_safeCharge {w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {o : Dynamic.Op U} {x : Data rSubconst}
    (hrep : Rep h w base scheme s x) :
    opAmortBound h scheme s o (obsSW h w base x) ≤ (safeCharge q_min p_max n s o : ℝ≥0∞) := by
  by_cases hq : ∃ u, o = .query u
  · rcases hq with ⟨_, rfl⟩
    exact le_rfl
  · let P := canonicalSchedule h
    let Mq := maxLevelStepCost q_min p_max + 1
    let D := P.depth + 1
    have hD_le : D ≤ n ^ 2 :=
      (((Nat.le_self_pow two_ne_zero D).trans (depth_succ_sq_le_nFloor h 0)).trans_eq
        (P.nFloor_zero.trans (canonicalSchedule_cap h))).trans (Nat.le_self_pow two_ne_zero n)
    have hsc_eq : safeCharge q_min p_max n s o = cSafe * Mq * n ^ 2 := by
      cases o with
      | query u => exact absurd ⟨u, rfl⟩ hq
      | insert _ _ | delete _ => rfl
    rw [hsc_eq, opAmort_eq_upd (fun u hu => hq ⟨u, hu⟩)]
    have hb1 : cUpdBase * Mq * D ≤ cUpdBase * Mq * n ^ 2 := Nat.mul_le_mul_left _ hD_le
    dsimp only [updAmortBound]
    cases opSwapKeys h s o with
    | none =>
      exact Nat.cast_le.mpr (hb1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))
    | some zx =>
      rcases zx with ⟨z, xk⟩
      dsimp only
      let sw := obsSW h w base x
      have hcard := hrep.card_leafDomOfWaitEntries (sw.1.nodeAt P.depth le_rfl z)
      have hd0 : P.depth ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
      have hnl : P.nLow P.depth ≤ P.nFloor P.depth :=
        (show P.nLow P.depth = P.nFloor P.depth - P.delta P.depth from
          ite_eq_right hd0).le.trans (Nat.sub_le _ _)
      have hlr : leafRoundsOf P scheme sw (canonPaddedSet h s) z ≤ n ^ 2 :=
        (((DynamicMatching.rounds_le_card scheme hcard.le).trans_eq hcard).trans
          (hnl.trans (((Nat.le_mul_of_pos_left _ (P.numNodes_pos P.depth)).trans
            (P.numNodes_mul_nFloor_le_cap le_rfl)).trans_eq (canonicalSchedule_cap h)))).trans
          (Nat.le_self_pow (by decide) n)
      have hrsq (g : P.SeedAssignment) (S' : Finset (Fin P.paddedUniv)) :
          (rehashSqCost P g S' : ℝ≥0∞) ≤ ((n ^ 2 : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.mpr ((rehashSqCost_le_cap_sq P g S').trans_eq
          (congrArg (· ^ 2) (canonicalSchedule_cap h)))
      have hts := tsum_mul_le_of_support
        (idealStepSeedLaw P (canonicalSchedule_concentrationReady h)
          ((canonPaddedSet h s).erase z) sw.1)
        (fun g₁ _ => hrsq g₁ (Insert.insert xk ((canonPaddedSet h s).erase z)))
      have hsum : ((cUpdBase * Mq * D + cUpdRounds * leafRoundsOf P scheme sw
            (canonPaddedSet h s) z + cUpdReh * Mq * (n ^ 2 + n ^ 2) : ℕ) : ℝ≥0∞) ≤
          ((cSafe * Mq * n ^ 2 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (by
        have hr1 : cUpdRounds * leafRoundsOf P scheme sw (canonPaddedSet h s) z ≤
            cUpdRounds * Mq * n ^ 2 :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hlr
        have hring : cUpdBase * Mq * n ^ 2 + cUpdRounds * Mq * n ^ 2 +
            cUpdReh * Mq * (n ^ 2 + n ^ 2) = cSafe * Mq * n ^ 2 := by
          dsimp only [cSafe]
          ring
        omega)
      refine (add_le_add le_rfl (mul_le_mul_right (add_le_add (hrsq _ _) hts) _)).trans
        (le_trans (le_of_eq ?_) hsum)
      simp only [P, Mq, D, sw, Nat.cast_add, Nat.cast_mul]

private theorem impl_arguments_fit {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : Fits w U) (hV : Fits w V)
    {s : Dictionary.State U} (o : Dynamic.Op U) (hv : Dynamic.valid V n s o)
    (i : Fin rSubconst) (_ : (subroutineCode h w).input i = true) : Fits w (encode o i) := by
  have hsmall (k : ℕ) (hk : k ≤ 2) : Fits w k := fits_of_le_n h hU.le (hk.trans h.two_le_n)
  cases o with
  | query u =>
    dsimp only [encode]
    split
    · exact u.isLt.trans hU
    · exact hsmall 0 (by decide)
  | insert u v =>
    dsimp only [encode]
    split
    · exact hsmall 1 (by decide)
    · exact u.isLt.trans hU
    · exact hv.2.trans hV
    · exact hsmall 0 (by decide)
  | delete u =>
    dsimp only [encode]
    split
    · exact hsmall 2 le_rfl
    · exact u.isLt.trans hU
    · exact hsmall 0 (by decide)

private theorem impl_encode_matches (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (o : Dynamic.Op U) (regs : Fin rSubconst → ℕ) :
    argMatch o (fun i => if (subroutineCode h w).input i then encode o i else regs i) := by
  have hin (k : ℕ) (hk : k < 5) :
      (subroutineCode h w).input ⟨k, rSubconst_gt k hk⟩ = true :=
    decide_eq_true (lowReg_ne_base hk)
  cases o with
  | query _ =>
    exact ⟨ite_eq_left (hin 0 (by decide)), ite_eq_left (hin 1 (by decide))⟩
  | insert _ _ =>
    exact ⟨ite_eq_left (hin 0 (by decide)), ite_eq_left (hin 1 (by decide)),
      ite_eq_left (hin 2 (by decide))⟩
  | delete _ =>
    exact ⟨ite_eq_left (hin 0 (by decide)), ite_eq_left (hin 1 (by decide))⟩

private theorem impl_rep_supported {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {θ : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {x x' : Data rSubconst}
    (hreg : ∀ i, (subroutineCode h w).input i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (fullSpaceWords h w)).footprint, x'.mem a = x.mem a)
    (hbd : x'.Bounded w) (hrep : Rep h w base θ s x) : Rep h w base θ s x' := by
  have hst := decodePhysStore_congr_fp h hmem
  have hcm : coreMemOf h w base x'.mem = coreMemOf h w base x.mem :=
    congrArg Cslib.WordRAM.AddressSpace.mem (congrFun hst PhysPort.core)
  have h6 := packOffset_physPrefixLens h w
  have hpo : packOffset (physPrefixLens h w) 6 ≤ fullSpaceWords h w := Nat.le_add_right _ _
  refine ⟨hbd, (hreg baseReg (decide_eq_false (not_not.mpr rfl))).trans hrep.base_eq,
    ⟨hrep.header.1, fun i => ?_⟩, hst.symm ▸ hrep.cfg, hcm.symm ▸ hrep.tree⟩
  have hilt : base + i.val < base + fullSpaceWords h w := by omega
  exact (ite_eq_left hilt).trans ((hmem _ (Block.mem_footprint.mpr
    ⟨Nat.le_add_right _ _, hilt⟩)).trans
    (((hrep.header.2 i).symm.trans (ite_eq_left hilt)).symm))

private theorem impl_potential_supported {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {θ : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {x x' : Data rSubconst}
    (_ : ∀ i, (subroutineCode h w).input i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (fullSpaceWords h w)).footprint, x'.mem a = x.mem a)
    (_ : Rep h w base θ s x) : potential h w base x' = potential h w base x :=
  congrArg (fun m : ℕ → ℕ => 3 * potWeight * rootForestPot (canonicalTreeLayout h w 0).fe m)
    (congrArg Cslib.WordRAM.AddressSpace.mem
      (congrFun (decodePhysStore_congr_fp h hmem) PhysPort.core))

private theorem impl_clear_nodup (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    [(subroutineCode h w).curReg, (subroutineCode h w).zeroReg, (subroutineCode h w).oneReg,
      (subroutineCode h w).baseReg, (subroutineCode h w).frontierReg].Nodup := by
  simp only [subroutineCode, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_false_eq_true, not_or, List.nodup_nil, and_true, Fin.ext_iff, baseReg_val,
    frontierReg_val]
  omega

private theorem impl_setup_exec {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : Fits w U) (hV : Fits w V)
    {x₁ : Data rSubconst} (hx₁ : x₁.Bounded w)
    (hb : x₁.regs (subroutineCode h w).baseReg = base)
    (hfr : x₁.regs (subroutineCode h w).frontierReg = base + fullSpaceWords h w)
    (_ : ∀ j, x₁.regs ((subroutineCode h w).initParams j) = Fin.elim0 j)
    (_ : ∀ a ∈ (Block.mk base (fullSpaceWords h w)).footprint, x₁.mem a = 0) :
    let P := canonicalSchedule h
    ∃ ν₀ : PMF (DynamicMatching.Scheme (leafU P) (leafN P) × Data rSubconst),
      ExecCodeDist w (subroutineCode h w).initSetup x₁ (ν₀.map Prod.snd)
        (setupTimeBound q_min p_max n : ℝ≥0∞) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * DynamicMatching.schemePMF (leafU P) (leafN P) θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs (subroutineCode h w).frontierReg = base + fullSpaceWords h w ∧
        Rep h w base p.1 (Dictionary.empty U) p.2 ∧
        potential h w base p.2 ≤ 3 * potWeight * 10100 * n ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x₁.mem p.2.mem := by
  obtain ⟨ν₀, hex, hlaw, hsup⟩ := setup_exec_coupled h hU hV hx₁ hb hfr
  have hfst : ν₀.map Prod.fst =
      DynamicMatching.schemePMF (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) := by
    let P := canonicalSchedule h
    let S_init := P.paddedDom P.initPaddedDict
    let q_init := Cslib.OracleComp.evalWith
      (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
      (P.initIdealTrunc (P.depth + 1) le_rfl S_init >>= fun ts => pure ts.toFull)
    let pair (g : P.SeedAssignment) := (g, canonFullWait P g S_init)
    let sp := DynamicMatching.schemePMF (leafU P) (leafN P)
    have h1 := congrArg (PMF.map Prod.fst) hlaw
    rw [PMF.map_comp] at h1
    refine h1.trans (Eq.trans ?_ (map_fst_bind_pair sp (fun _ => q_init.map pair)))
    exact congrArg (fun k => (sp.bind k).map Prod.fst)
      (funext fun sc => (PMF.map_comp pair q_init (sc, ·)).symm)
  exact ⟨ν₀, hex.toExecCodeDist, fun θ => le_of_eq (by rw [hfst, one_mul]), hsup⟩

private theorem impl_step_exec {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {s : Dictionary.State U} (o : Dynamic.Op U)
    (ν : PMF (DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst))
    (hval : Dynamic.valid V n s o)
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤
      1 * DynamicMatching.schemePMF (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) θ)
    (hsupp : ∀ p ∈ ν.support, Rep h w base p.1 s p.2 ∧ argMatch o p.2.regs) :
    let Seed := DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
    ∃ (μ_step : Seed × Data rSubconst → PMF (Seed × Data rSubconst))
      (T_step : Seed × Data rSubconst → ℝ≥0∞),
      (∀ p ∈ ν.support,
        ExecCodeDist w (subroutineCode h w).code p.2 ((μ_step p).map Prod.snd) (T_step p) ∧
        ∀ q ∈ (μ_step p).support,
          decode o q.2.regs = some (Dynamic.step s o).2 ∧
          Rep h w base q.1 (Dynamic.step s o).1 q.2 ∧
          Modifies (Block.mk base (fullSpaceWords h w)).footprint p.2.mem q.2.mem) ∧
      (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤
        1 * DynamicMatching.schemePMF (leafU (canonicalSchedule h))
          (leafN (canonicalSchedule h)) θ') ∧
      (∑' p, ν p * (T_step p + ∑' q, μ_step p q * (potential h w base q.2 : ℝ≥0∞))) ≤
        (safeCharge q_min p_max n s o : ℝ≥0∞) +
          ∑' p, ν p * (potential h w base p.2 : ℝ≥0∞) := by
  classical
  intro Seed
  have hex (p : Seed × Data rSubconst) (hp : p ∈ ν.support) :=
    exec_op_coupled h hU hV hfit hval (hsupp p hp).1 (hsupp p hp).2
  let k (p : Seed × Data rSubconst) : PMF (Data rSubconst) :=
    if hp : p ∈ ν.support then (hex p hp).choose else PMF.pure p.2
  let τ (p : Seed × Data rSubconst) : ℝ≥0∞ :=
    if hp : p ∈ ν.support then (hex p hp).choose_spec.choose else 0
  have hkp (p : Seed × Data rSubconst) (hp : p ∈ ν.support) : k p = (hex p hp).choose :=
    dite_eq_left hp
  have hτp (p : Seed × Data rSubconst) (hp : p ∈ ν.support) :
      τ p = (hex p hp).choose_spec.choose := dite_eq_left hp
  let μ_step (p : Seed × Data rSubconst) : PMF (Seed × Data rSubconst) := (k p).map (p.1, ·)
  have hfst : (ν.bind μ_step).map Prod.fst = ν.map Prod.fst := by
    rw [PMF.map_bind, ← PMF.bind_pure_comp Prod.fst ν]
    exact congrArg (PMF.bind ν) (funext fun p =>
      (PMF.map_comp (p.1, ·) (k p) Prod.fst).trans (PMF.map_const (k p) p.1))
  refine ⟨μ_step, τ, fun p hp => ?_, fun θ' => hfst ▸ hseed θ', ?_⟩
  · obtain ⟨he, _, hs, _⟩ := (hex p hp).choose_spec.choose_spec
    have hsnd : (μ_step p).map Prod.snd = k p :=
      (PMF.map_comp _ _ _).trans (PMF.map_id (k p))
    refine ⟨by
      rw [hsnd, hkp p hp, hτp p hp]
      exact he.toExecCodeDist, fun q hq => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    rw [hkp p hp] at hz
    exact hs z hz
  · refine (tsum_mul_mono_support ν
      (g := fun p => (safeCharge q_min p_max n s o : ℝ≥0∞) +
        (potential h w base p.2 : ℝ≥0∞)) fun p hp => ?_).trans_eq
      (tsum_mul_add_of_support ν (g := fun _ => (safeCharge q_min p_max n s o : ℝ≥0∞))
        (f := fun p => (potential h w base p.2 : ℝ≥0∞)) fun _ _ => rfl)
    obtain ⟨_, _, _, ha⟩ := (hex p hp).choose_spec.choose_spec
    dsimp only [μ_step]
    rw [tsum_map_mul (k p) (p.1, ·) (fun q => (potential h w base q.2 : ℝ≥0∞)),
      hkp p hp, hτp p hp, add_comm (safeCharge q_min p_max n s o : ℝ≥0∞)]
    exact ha.trans (add_le_add le_rfl (opAmortBound_le_safeCharge (hsupp p hp).1))

/-- `noncomputable` `Randomized.StateTransitionImpl` certificate for `Dynamic.spec U V n` on
`subroutineCode h w` with `Seed = DynamicMatching.Scheme (leafU P) (leafN P)`, `seedSlack = 1`,
`space = fullSpaceWords h w`, `spanTime = 3`, `setupTime = setupTimeBound q_min p_max n`,
`initPotential = 3 * potWeight * 10100 * n`, and the **coarse** per-operation charge `safeCharge`
(`O_{q_min, p_max}(1)` for `query`, `O_{q_min, p_max}(n ^ 2)` for `insert` and `delete`). Use
`exec_op_coupled` and `setup_exec_coupled` / `initFresh_exec_coupled` for the fine-grained coupled
amortized bound. -/
@[expose] noncomputable def safeChargeImpl {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w)) :
    Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl
      (subroutineCode h w) (Dynamic.spec U V n) w base Fin.elim0 (Dictionary.empty U) :=
  let P := canonicalSchedule h
  Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.ofFn
    (Seed := DynamicMatching.Scheme (leafU P) (leafN P))
    (seedLaw := DynamicMatching.schemePMF (leafU P) (leafN P))
    (seedSlack := 1)
    (seedSlack_ne_top := ENNReal.one_ne_top)
    (space := fullSpaceWords h w)
    (spanTime := 3)
    (setupTime := (setupTimeBound q_min p_max n : ℝ≥0∞))
    (initPotential := 3 * potWeight * 10100 * n)
    (charge := safeCharge q_min p_max n)
    (rep := Rep h w base)
    (potential := fun _ x => potential h w base x)
    (encode := encode)
    (argMatch := argMatch)
    (decode := decode)
    (bounded := fun hr => hr.bounded)
    (arguments_fit := by exact impl_arguments_fit h hU hV)
    (encode_matches := by exact impl_encode_matches h w)
    (rep_supported := by exact impl_rep_supported h)
    (potential_supported := by exact impl_potential_supported h)
    (clear_nodup := by exact impl_clear_nodup h w)
    (params_not_clear := fun j => Fin.elim0 j)
    (incCur_eval := by exact incCurAdd_eval)
    (span_exec := by
      exact fun _ hfr hpar => execWithin_allocSpanConst hfit hfr hpar
        baseReg_ne_frontierReg (lowReg_ne_base (k := 0) (by decide)).symm
        (lowReg_ne_frontier (k := 0) (by decide)).symm (fun j => j.elim0))
    (setup_exec := by exact impl_setup_exec h hU hV)
    (step_exec := by exact impl_step_exec h hU hV hfit)

end Exec

/-! ## Section 6: Closed Boundary Witnesses -/

private theorem witness_fits_two {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : Fits w U) (hV : Fits w V) :
    Fits w (2 + fullSpaceWords h w) := by
  have h5 := (fits_fullSpaceWords h hU.le hV.le).1
  have h8 := validRegime_eight_mul_n_mul_w_lt_two_pow h hU.le
  have h5a := Nat.mul_assoc 5 n w
  have h8a := Nat.mul_assoc 8 n w
  exact show 2 + fullSpaceWords h w < 2 ^ w by omega

private theorem witness_step {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {o : Dynamic.Op U} {x : Data rSubconst}
    (hrep : Rep h w base scheme s x) (hval : Dynamic.valid V n s o) :
    ∃ z : Data rSubconst, Rep h w base scheme (Dynamic.step s o).1 z := by
  let C := safeChargeImpl h hU hV hfit
  obtain ⟨ν, _, _, _, hsup, _⟩ := exec_op_coupled h hU hV hfit hval
    (C.prepare_rep hrep hval) (C.prepare_argMatch o x)
  obtain ⟨z, hz⟩ := ν.support_nonempty
  obtain ⟨_, hrep', _⟩ := hsup z hz
  exact ⟨z, hrep'⟩

private theorem witness_fill {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {x₀ : Data rSubconst} (hrep₀ : Rep h w base scheme (Dictionary.empty U) x₀) :
    ∀ k ≤ n, ∃ (s : Dictionary.State U) (x : Data rSubconst),
      Rep h w base scheme s x ∧ (Dictionary.dom s).card = k ∧
      (∀ j : Fin U, j.val < k → s j = some 0) ∧
      (∀ j : Fin U, k ≤ j.val → s j = none)
  | 0, _ => ⟨Dictionary.empty U, x₀, hrep₀, Dictionary.card_dom_empty U,
      fun _ hj => (Nat.not_lt_zero _ hj).elim, fun _ _ => rfl⟩
  | k + 1, hk => by
    obtain ⟨s, x, hrep, hcard, hlt, hge⟩ := witness_fill h hU hV hfit hrep₀ k (Nat.le_of_succ_le hk)
    have h2n := h.two_mul_n_le_univ
    let uk : Fin U := ⟨k, by omega⟩
    have hval : Dynamic.valid V n s (.insert uk 0) := ⟨Or.inl (by omega), h.val_pos⟩
    obtain ⟨z, hrep'⟩ := witness_step h hU hV hfit hrep hval
    refine ⟨Function.update s uk (some 0), z, hrep',
      (Dictionary.card_dom_insert_eq_of_eq_none (hge uk le_rfl) 0).trans (congrArg (· + 1) hcard),
      fun j hj => ?_, fun j hj => ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjk
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hjk))]
        exact hlt j hjk
      · rw [show j = uk from Fin.ext hjk, Function.update_self]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_gt (show uk.val < j.val from hj)))]
      exact hge j (by omega)

/-- Closed `depth = 2` overflow-boundary witness (`U = 2 ^ w - 1`, `¬Fits w (U + n)`,
`V ∈ {1, 2 ^ w - 1}`, `base = 2`, all-`1` dirty memory): initializes via `initFresh_exec_coupled`
(`sentCount = n`), inserts `0 .. n - 1` to full capacity (`sentCount = 0`), runs `query 0`,
`insert 0 (V - 1)`, `query 0`, `delete 0` (`sentCount = 1`), `delete 0`, and `query 0`, and checks
`initClear_exec` (additive overhead `≤ 12 * n + 538`), `not_readsWidth_subroutineCode`, and
`subroutineCode_size_pos`. -/
private example :
    let s₀ := thresholdLogN 1 2
    let L := 2 ^ (10 * s₀)
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    ∀ V, V = 1 ∨ V = 2 ^ w - 1 →
      ∃ (h : ValidRegime U V n (2 ^ (L - s₀)) 1 1 2 1)
        (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (2 + fullSpaceWords h w)),
        (canonicalSchedule h).depth = 2 ∧ ¬Fits w (U + n) ∧
        4 * fullSpaceWords h w + 6 ≤ 12 * n + 538 ∧
        0 < (subroutineCode h w).code.size ∧ 0 < (subroutineCode h w).initFresh.size ∧
        ¬(subroutineCode h w).initFresh.ReadsWidth ∧
        ¬(subroutineCode h w).initClear.ReadsWidth ∧
        ¬(subroutineCode h w).code.ReadsWidth ∧
        (∃ νc : PMF ((safeChargeImpl h hU hV hfit).Seed × Data rSubconst),
          ExecCodeDist w (subroutineCode h w).initClear
            ⟨fun _ => 2, fun _ => 1⟩ (νc.map Prod.snd)
            ((safeChargeImpl h hU hV hfit).initTime + (4 * fullSpaceWords h w + 6 : ℕ))) ∧
        ∃ (sc : DynamicMatching.Scheme
            (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
          (sf : Dictionary.State U) (zf : Data rSubconst),
          Rep h w 2 sc sf zf ∧ n - (Dictionary.dom sf).card = 1 ∧
          decode (.query ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two
            (Nat.le_self_pow (Nat.succ_ne_zero (2 * L)) 2))⟩) zf.regs = some none := by
  intro s₀ L w U n V hVm
  have h2 : 2 ≤ 2 ^ w := Nat.le_self_pow (Nat.succ_ne_zero (2 * L)) 2
  have hVbd : 1 ≤ V ∧ V < 2 ^ w := by rcases hVm with rfl | rfl <;> omega
  obtain ⟨h, hd2, hU, hnf⟩ := Ops.exists_validRegime_depth_two_overflow hVbd.1
  have hfit := witness_fits_two h hU hVbd.2
  have h4 : 4 < 2 ^ w := by
    have ⟨hn2, h2n, hUl⟩ : 2 ≤ n ∧ 2 * n ≤ U ∧ U < 2 ^ w := ⟨h.two_le_n, h.two_mul_n_le_univ, hU⟩
    omega
  let x₀ : Data rSubconst := ⟨fun _ => 2, fun _ => 1⟩
  have hx₀ : x₀.Bounded w := ⟨fun _ => show 2 < 2 ^ w by omega, fun _ => show 1 < 2 ^ w by omega⟩
  let C := safeChargeImpl h hU hVbd.2 hfit
  obtain ⟨νc, hclr, _, _⟩ := C.initClear_exec hx₀ rfl (fun j => j.elim0)
  obtain ⟨ν₀, _, _, hsup₀⟩ := initFresh_exec_coupled h hU hVbd.2 hfit hx₀ rfl
  obtain ⟨⟨sc, x1⟩, hp₀⟩ := ν₀.support_nonempty
  obtain ⟨_, hrep1, _, _⟩ := hsup₀ _ hp₀
  obtain ⟨sn, xn, hrepn, hcn, hltn, _⟩ := witness_fill h hU hVbd.2 hfit hrep1 n le_rfl
  let u₀ : Fin U := ⟨0, by omega⟩
  have hs0 : sn u₀ = some 0 := hltn u₀ (Nat.two_pow_pos L)
  obtain ⟨xq1, _, hdec1, hrepq1, _, _, _⟩ := query_worstCase_steps h hU hVbd.2 hfit
    (C.prepare_rep hrepn (o := .query u₀) trivial) (C.prepare_argMatch (.query u₀) xn)
  have _ : decode (.query u₀) xq1.regs = some (some 0) := hdec1.trans (congrArg some hs0)
  have hv_ow : Dynamic.valid V n sn (.insert u₀ (V - 1)) :=
    ⟨Or.inr (congrArg Option.isSome hs0), by omega⟩
  obtain ⟨xow, hrepow⟩ := witness_step h hU hVbd.2 hfit hrepq1 hv_ow
  let sow := Function.update sn u₀ (some (V - 1))
  obtain ⟨xq2, _, hdecow, hrepq2, _, _, _⟩ := query_worstCase_steps h hU hVbd.2 hfit
    (C.prepare_rep hrepow (o := .query u₀) trivial) (C.prepare_argMatch (.query u₀) xow)
  have _ : decode (.query u₀) xq2.regs = some (some (V - 1)) :=
    hdecow.trans (congrArg some (Function.update_self u₀ (some (V - 1)) sn))
  obtain ⟨xd1, hrepd1⟩ := witness_step h hU hVbd.2 hfit hrepq2 (o := .delete u₀) trivial
  let sd1 := Function.update sow u₀ none
  obtain ⟨xd2, hrepd2⟩ := witness_step h hU hVbd.2 hfit hrepd1 (o := .delete u₀) trivial
  let sd2 := Function.update sd1 u₀ none
  obtain ⟨zf, _, hdec2, hrepf, _, _, _⟩ := query_worstCase_steps h hU hVbd.2 hfit
    (C.prepare_rep hrepd2 (o := .query u₀) trivial) (C.prepare_argMatch (.query u₀) xd2)
  have hsd2_card : (Dictionary.dom sd2).card = n - 1 := by
    dsimp only [sd2]
    rw [Dynamic.card_dom_delete_eq_of_eq_none (s := sd1) (Function.update_self u₀ none sow)]
    dsimp only [sd1]
    rw [Dynamic.card_dom_delete_eq_of_isSome (s := sow) (u := u₀)
      (congrArg Option.isSome (Function.update_self u₀ (some (V - 1)) sn))]
    dsimp only [sow]
    rw [Dictionary.card_dom_insert_eq_of_isSome (congrArg Option.isSome hs0), hcn]
  have hfsw : fullSpaceWords h w ≤ 3 * n + 133 :=
    fullSpaceWords_le_three_mul h hU.le hVbd.2.le
  obtain ⟨hsz1, hsz2⟩ := subroutineCode_size_pos h w
  obtain ⟨hnr1, hnr2, hnr3⟩ := not_readsWidth_subroutineCode h w
  have hn_pos : 0 < n := Nat.two_pow_pos L
  exact ⟨h, hU, hVbd.2, hfit, hd2, hnf, by omega, hsz1, hsz2, hnr1, hnr2, hnr3, ⟨νc, hclr⟩,
    sc, sd2, zf, hrepf, by omega,
    hdec2.trans (congrArg some (Function.update_self u₀ none sd1))⟩

/-- Closed `4 ≤ depth` witness (`U = 2 ^ (2 * L)`, `w = 2 * L + 1`, `V = 2`, `n = R = 2 ^ L`,
`base = 2`, all-`1` dirty memory) exercising `safeChargeImpl`, `initFresh_exec_coupled`,
`query_worstCase_steps`, `not_readsWidth_subroutineCode`, and `subroutineCode_size_pos`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1)
      (sc : DynamicMatching.Scheme
        (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
      (z : Data rSubconst),
      let w := 2 * L + 1
      4 ≤ (canonicalSchedule h).depth ∧
      ¬(subroutineCode h w).code.ReadsWidth ∧
      0 < (subroutineCode h w).code.size ∧
      Rep h w 2 sc (Dictionary.empty (2 ^ (2 * L))) z ∧
      decode (.query ⟨0, Nat.two_pow_pos (2 * L)⟩) z.regs = some none := by
  obtain ⟨L, h, hL1, hd4⟩ := Ops.exists_validRegime_four_le_depth
  let w := 2 * L + 1
  have hU : Fits w (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self (2 * L))
  have h8 : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hV : Fits w 2 := show 2 < 2 ^ w by omega
  have hfit := witness_fits_two h hU hV
  let x₀ : Data rSubconst := ⟨fun _ => 2, fun _ => 1⟩
  have hx₀ : x₀.Bounded w := ⟨fun _ => hV, fun _ => show 1 < 2 ^ w by omega⟩
  let C := safeChargeImpl h hU hV hfit
  obtain ⟨ν₀, _, _, hsup₀⟩ := initFresh_exec_coupled h hU hV hfit hx₀ rfl
  obtain ⟨⟨sc, x1⟩, hp₀⟩ := ν₀.support_nonempty
  obtain ⟨_, hrep1, _, _⟩ := hsup₀ _ hp₀
  let u₀ : Fin (2 ^ (2 * L)) := ⟨0, Nat.two_pow_pos (2 * L)⟩
  obtain ⟨z, _, hdec, hrepz, _, _, _⟩ := query_worstCase_steps h hU hV hfit
    (C.prepare_rep hrep1 (o := .query u₀) trivial) (C.prepare_argMatch (.query u₀) x1)
  obtain ⟨_, _, hnr⟩ := not_readsWidth_subroutineCode h w
  exact ⟨L, h, sc, z, hd4, hnr, (subroutineCode_size_pos h w).1, hrepz, hdec⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

end
