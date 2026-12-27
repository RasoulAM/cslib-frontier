/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner.Contract
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Parameterized `Realizes` and `RealizesBounded` Certificates for the Horner Engine

Provides the safety-predicate bundle (`HornerSafePreds`), the invariant-to-safety bridge
(`HornerSafeBridge`), the realization preconditions (`SharedInnerPre`, `SharedOuterPre`,
`SharedReduceAddPre`, `SharedHornerPre`), and the compositional `Realizes .exact` and
`RealizesBounded .exact` certificates for every stage of the shared Horner engine.

## Main definitions

* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.HornerSafePreds`: bundle of safety
  preconditions for the seven primitive operations in `HornerOps`.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.HornerSafeBridge`: bridge from
  `HornerContract.Inv` to the primitive safety domains in `HornerSafePreds`.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.SharedInnerPre`, `SharedOuterPre`,
  `SharedReduceAddPre`, `SharedHornerPre`: realization preconditions for the inner, outer,
  reduce-add, and full Horner step programs.

## Main results

* `realizes_innerClmulStepProg`, `realizesBounded_innerClmulStepProg`: inner loop step
  certificates.
* `realizes_outerClmulStepProg`, `realizesBounded_outerClmulStepProg`: outer loop step
  certificates.
* `realizes_reduceAddStepProg`, `realizesBounded_reduceAddStepProg`: trinomial-reduction step
  certificates.
* `realizes_hornerStepProg`, `realizes_hornerLoopProg`, `realizesBounded_hornerStepProg`,
  `realizesBounded_hornerLoopProg`: parameterized single-step and bounded-loop realization
  certificates.

## Implementation notes

The seven primitive safety predicates are grouped in `HornerSafePreds` so every bridge,
precondition, and realization theorem passes a single record instead of repeating seven predicate
binders. Each stage's `realize` side obligations are packaged in a private `Prop`-valued
structure with named fields rather than nested conjunction tuples, and shared `local macro`
dischargers avoid duplicating proof scripts between `Realizes` and `RealizesBounded` variants.

## References

* [BenderFarachColtonKuszmaulKuszmaul2024]
* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Probability

/-- Safety preconditions for the seven primitive operations in `HornerOps`. -/
structure HornerSafePreds where
  /-- Safety domain for `HornerOps.readAcc`. -/
  readAcc : ℕ → HornerEnv × ℕ → Memory.State → Prop
  /-- Safety domain for `HornerOps.writeAcc`. -/
  writeAcc : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  /-- Safety domain for `HornerOps.readProd`. -/
  readProd : ℕ → HornerEnv × ℕ → Memory.State → Prop
  /-- Safety domain for `HornerOps.writeProd`. -/
  writeProd : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  /-- Safety domain for `HornerOps.readClmul`. -/
  readClmul : ℕ → HornerEnv × ℕ → Memory.State → Prop
  /-- Safety domain for `HornerOps.readSeedLimb`. -/
  readSeedLimb : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  /-- Safety domain for `HornerOps.zeroProd`. -/
  zeroProd : ℕ → HornerEnv → Memory.State → Prop

/-- Client safety-domain bridge tying `HornerContract.Inv` to primitive realization preconditions
in `preds` at word width `w` and environment `env`. -/
structure HornerSafeBridge (ops : HornerOps) (w tStep : ℕ) (S : Set ℕ) (env : HornerEnv)
    (C : HornerContract ops w tStep S env) (preds : HornerSafePreds) : Prop where
  /-- Product limb count `4 * env.L0` fits in a `w`-bit word. -/
  hfit4 : Fits w (4 * env.L0)
  /-- Polynomial degree bound `env.k` fits in a `w`-bit word. -/
  hfitK : Fits w env.k
  /-- `C.Inv` discharges `preds.readAcc` for accumulator limb indices `< 2 * env.L0`. -/
  ra : ∀ t m, C.Inv t → m < 2 * env.L0 → preds.readAcc w (env, m) t
  /-- `C.Inv` discharges `preds.writeAcc` for accumulator limbs `< 2 * env.L0` and `< 2 ^ env.c`. -/
  wa : ∀ t m v, C.Inv t → m < 2 * env.L0 → v < 2 ^ env.c → preds.writeAcc w ((env, m), v) t
  /-- `C.Inv` discharges `preds.readProd` for product limb indices `< 4 * env.L0`. -/
  rp : ∀ t d, C.Inv t → d < 4 * env.L0 → preds.readProd w (env, d) t
  /-- `C.Inv` discharges `preds.writeProd` for product limbs `< 4 * env.L0` and `< 2 ^ env.c`. -/
  wp : ∀ t d v, C.Inv t → d < 4 * env.L0 → v < 2 ^ env.c → preds.writeProd w ((env, d), v) t
  /-- `C.Inv` discharges `preds.readClmul` on packed table indices `(u <<< env.bShift) + v`. -/
  rc : ∀ t u v, C.Inv t → u < 2 ^ env.c → v < 2 ^ env.c →
    preds.readClmul w (env, (u <<< env.bShift) + v) t
  /-- `C.Inv` discharges `preds.readSeedLimb` for valid coefficient and limb indices. -/
  rs : ∀ t coeffIdx m, C.Inv t → coeffIdx < env.k → m < 2 * env.L0 →
    preds.readSeedLimb w ((env, coeffIdx), m) t
  /-- `C.Inv` discharges `preds.zeroProd`. -/
  zp : ∀ t, C.Inv t → preds.zeroProd w env t

/-- Shared realization precondition for `innerClmulStepProg`. -/
def SharedInnerPre (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) : (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((env, (i, uLimb)), (m, curR)), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C preds ∧
      C.Inv s ∧ i < 2 * env.L0 ∧ m < 2 * env.L0 ∧ uLimb < 2 ^ env.c ∧ Fits w curR ∧
      ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c

/-- Shared realization precondition for `outerClmulStepProg`. -/
def SharedOuterPre (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, i), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C preds ∧
      C.Inv s ∧ i < 2 * env.L0 ∧ (∀ m < 2 * env.L0, C.accAt s.mem m < 2 ^ env.c) ∧
      ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c

/-- Shared realization precondition for `reduceAddStepProg`. -/
def SharedReduceAddPre (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, coeffIdx), m), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C preds ∧
      C.Inv s ∧ coeffIdx < env.k ∧ m < 2 * env.L0 ∧
      ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c

/-- Shared realization precondition for `hornerStepProg`. -/
@[expose] def SharedHornerPre (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, j), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C preds ∧
      ∃ accVal < 2 ^ (2 * 3 ^ tStep), C.Inv s ∧ j < env.k ∧
        ∀ m < 2 * env.L0, C.accAt s.mem m = getLimb env.c accVal m

/-! ### Inner carryless-multiplication step certificates -/

/-- Side obligations discharged for `realize` on `innerClmulStepProg`. -/
private structure InnerStepObligs (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) (env : HornerEnv) (i uLimb m curR : ℕ) (s : Memory.State) : Prop where
  powc_fits : Fits w (2 ^ env.c)
  idx_fits : Fits w ((uLimb <<< env.bShift) + (curR &&& env.maskC))
  readClmul_safe :
    preds.readClmul w (env, (uLimb <<< env.bShift) + (curR &&& env.maskC)) s
  readProd0_safe :
    preds.readProd w (env, i + m)
      ((Memory.spec 0).clientState s
        (ops.readClmul (env, (uLimb <<< env.bShift) + (curR &&& env.maskC))))
  xor0_fits :
    let idx := (uLimb <<< env.bShift) + (curR &&& env.maskC)
    let s₁ := (Memory.spec 0).clientState s (ops.readClmul (env, idx))
    let cl := (Memory.spec 0).clientResult s (ops.readClmul (env, idx))
    let old0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, i + m))
    Fits w (old0 ^^^ (cl &&& env.maskC))
  writeProd0_safe :
    let idx := (uLimb <<< env.bShift) + (curR &&& env.maskC)
    let s₁ := (Memory.spec 0).clientState s (ops.readClmul (env, idx))
    let cl := (Memory.spec 0).clientResult s (ops.readClmul (env, idx))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, i + m))
    let old0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, i + m))
    preds.writeProd w ((env, i + m), old0 ^^^ (cl &&& env.maskC)) s₂
  readProd1_safe :
    let idx := (uLimb <<< env.bShift) + (curR &&& env.maskC)
    let s₁ := (Memory.spec 0).clientState s (ops.readClmul (env, idx))
    let cl := (Memory.spec 0).clientResult s (ops.readClmul (env, idx))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, i + m))
    let old0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, i + m))
    let s₃ := (Memory.spec 0).clientState s₂
      (ops.writeProd ((env, i + m), old0 ^^^ (cl &&& env.maskC)))
    preds.readProd w (env, i + m + 1) s₃
  xor1_fits :
    let idx := (uLimb <<< env.bShift) + (curR &&& env.maskC)
    let s₁ := (Memory.spec 0).clientState s (ops.readClmul (env, idx))
    let cl := (Memory.spec 0).clientResult s (ops.readClmul (env, idx))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, i + m))
    let old0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, i + m))
    let s₃ := (Memory.spec 0).clientState s₂
      (ops.writeProd ((env, i + m), old0 ^^^ (cl &&& env.maskC)))
    let old1 := (Memory.spec 0).clientResult s₃ (ops.readProd (env, i + m + 1))
    Fits w (old1 ^^^ (cl >>> env.c))
  writeProd1_safe :
    let idx := (uLimb <<< env.bShift) + (curR &&& env.maskC)
    let s₁ := (Memory.spec 0).clientState s (ops.readClmul (env, idx))
    let cl := (Memory.spec 0).clientResult s (ops.readClmul (env, idx))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, i + m))
    let old0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, i + m))
    let s₃ := (Memory.spec 0).clientState s₂
      (ops.writeProd ((env, i + m), old0 ^^^ (cl &&& env.maskC)))
    let s₄ := (Memory.spec 0).clientState s₃ (ops.readProd (env, i + m + 1))
    let old1 := (Memory.spec 0).clientResult s₃ (ops.readProd (env, i + m + 1))
    preds.writeProd w ((env, i + m + 1), old1 ^^^ (cl >>> env.c)) s₄

private theorem innerStepObligs {ops : HornerOps} {preds : HornerSafePreds}
    {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env)
    (B : HornerSafeBridge ops w tStep S env C preds)
    {i uLimb m : ℕ} (curR : ℕ) {s : Memory.State} (hs : C.Inv s)
    (hi : i < 2 * env.L0) (hm : m < 2 * env.L0) (hu : uLimb < 2 ^ env.c)
    (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    InnerStepObligs ops preds w env i uLimb m curR s := by
  have hpow2b : Fits w (2 ^ (2 * env.bShift)) := Nat.pow_lt_pow_right Nat.one_lt_two C.h2b_lt_w
  have hpowc : Fits w (2 ^ env.c) := Nat.pow_lt_pow_right Nat.one_lt_two C.hc_lt_w
  have hv_lt : (curR &&& env.maskC) < 2 ^ env.c := C.hmc ▸ Nat.and_two_pow_sub_one_lt _ _
  have hcl := clmul_limb_bounds C.hc_le_b hu hv_lt
  -- Step 1: evaluate `readClmul` and first `readProd`.
  obtain ⟨_, _, _, hcl_eq, hs1_eq⟩ := framedTriple_iff_realization.mp (C.readClmul_ft hs hu hv_lt)
  obtain ⟨_, _, _, hold0_eq, hs2_eq⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : i + m < 4 * env.L0))
  have hx0_lt : ((Memory.spec 0).clientResult s (ops.readProd (env, i + m)) ^^^
      (clmul uLimb (curR &&& env.maskC) &&& env.maskC)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow (hold0_eq ▸ hprod (i + m) (by omega)) (C.hmc ▸ hcl.lo_lt)
  -- Step 2: evaluate first `writeProd` and second `readProd`.
  let sWp := (Memory.spec 0).clientState s
    (ops.writeProd ((env, i + m), (Memory.spec 0).clientResult s (ops.readProd (env, i + m)) ^^^
      (clmul uLimb (curR &&& env.maskC) &&& env.maskC)))
  obtain ⟨_, _, _, hs_wp, _, _, hprod3⟩ := framedTriple_iff_realization.mp
    (C.writeProd_ft hs (by omega : i + m < 4 * env.L0) hx0_lt)
  obtain ⟨_, _, _, hold1_eq, hs4_eq⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs_wp (by omega : i + m + 1 < 4 * env.L0))
  have hx1_lt : ((Memory.spec 0).clientResult sWp (ops.readProd (env, i + m + 1)) ^^^
      (clmul uLimb (curR &&& env.maskC) >>> env.c)) < 2 ^ env.c := by
    rw [hold1_eq, hprod3 (i + m + 1) (by omega)]
    simp only [show i + m + 1 ≠ i + m by omega, ↓reduceIte]
    exact Nat.xor_lt_two_pow (hprod (i + m + 1) (by omega)) hcl.hi_lt
  refine ⟨hpowc, hcl.tabIdx_lt.trans hpow2b, B.rc s uLimb _ hs hu hv_lt,
    hs1_eq.symm ▸ B.rp s (i + m) hs (by omega), ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [hs1_eq, hcl_eq]
    exact hx0_lt.trans hpowc
  · rw [hs1_eq, hs2_eq, hcl_eq]
    exact B.wp s (i + m) _ hs (by omega) hx0_lt
  · rw [hs1_eq, hs2_eq, hcl_eq]
    exact B.rp _ (i + m + 1) hs_wp (by omega)
  · rw [hs1_eq, hs2_eq, hcl_eq]
    exact hx1_lt.trans hpowc
  · rw [hs1_eq, hs2_eq, hcl_eq, hs4_eq]
    exact B.wp _ (i + m + 1) _ hs_wp (by omega) hx1_lt

/-- Close the shared domain obligations of the bounded and unbounded inner clmul certificates. -/
local macro (name := innerClmulStepSide)
    "innerClmulStepSide " d:ident h:ident : tactic => `(tactic| (
  rcases $d:ident with ⟨⟨env, ⟨i, uLimb⟩⟩, ⟨m, curR⟩⟩
  obtain ⟨tStep, S, C, B, hs, hi, hm, hu, hcur, hprod⟩ := $h:ident
  dsimp only at *
  have haux := innerStepObligs C B curR hs hi hm hu hprod
  have hpowc := haux.powc_fits
  have hfit4 := B.hfit4
  first
  | exact haux.idx_fits
  | exact haux.readClmul_safe
  | exact haux.readProd0_safe
  | exact haux.xor0_fits
  | exact haux.writeProd0_safe
  | exact haux.readProd1_safe
  | exact haux.xor1_fits
  | exact haux.writeProd1_safe
  | fits))

section Certificates

variable (ops : HornerOps) {preds : HornerSafePreds}

/-- Parameterized `Realizes .exact` certificate for `innerClmulStepProg`. -/
theorem realizes_innerClmulStepProg
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0)) :
    Realizes .exact (innerClmulStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (SharedInnerPre ops preds) (fun _ _ => 0) := by
  realize [hrc, hrp, hwp]
  all_goals innerClmulStepSide d h

/-- Parameterized `RealizesBounded .exact` certificate for `innerClmulStepProg`. -/
theorem realizesBounded_innerClmulStepProg
    (hrc : RealizesBounded .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : RealizesBounded .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0)) :
    RealizesBounded .exact (innerClmulStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (SharedInnerPre ops preds) (fun _ _ => 0) := by
  realize [hrc, hrp, hwp]
  all_goals innerClmulStepSide d h

end Certificates

/-! ### Outer carryless-multiplication step certificates -/

/-- Side obligations discharged for `realize` on `outerClmulStepProg`. -/
private structure OuterStepObligs (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) (env : HornerEnv) (i : ℕ) (s : Memory.State) : Prop where
  readAcc_safe : preds.readAcc w (env, i) s
  innerLoop_safe :
    iterationSafe (innerClmulStepProg ops) (SharedInnerPre ops preds) w
      (env, (i, (Memory.spec 0).clientResult s (ops.readAcc (env, i))))
      (2 * env.L0) (0, env.rVal)
      ((Memory.spec 0).clientState s (ops.readAcc (env, i)))

private theorem outerStepObligs {ops : HornerOps} {preds : HornerSafePreds}
    {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env)
    (B : HornerSafeBridge ops w tStep S env C preds)
    {i : ℕ} {s : Memory.State} (hs : C.Inv s) (hi : i < 2 * env.L0)
    (hacc : ∀ m < 2 * env.L0, C.accAt s.mem m < 2 ^ env.c)
    (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    OuterStepObligs ops preds w env i s := by
  obtain ⟨_, _, _, hu_eq, hs1_eq⟩ := framedTriple_iff_realization.mp (C.readAcc_ft hs hi)
  refine ⟨B.ra s i hs hi, ?_⟩
  rw [hs1_eq, hu_eq]
  exact (innerClmulLoop_framedTriple C (SharedInnerPre ops preds) hs hi
    (hacc i hi) hprod fun m hm t ht _ hprod' =>
      ⟨tStep, S, C, B, ht, hi, hm, hacc i hi, C.hr_fit.of_le (Nat.shiftRight_le _ _), hprod'⟩).1

private theorem innerClmulStep_cost (ops : HornerOps) (x : (HornerEnv × ℕ × ℕ) × ℕ × ℕ)
    (s : Memory.State) : 1 ≤ memoryCost (innerClmulStepProg ops x) s := by
  unfold innerClmulStepProg
  exact one_le_memoryCost_bind_left (ops.readClmul_cost _ s)

/-- Close the shared domain obligations of the bounded and unbounded outer clmul certificates. -/
local macro (name := outerClmulStepSide)
    "outerClmulStepSide " d:ident h:ident : tactic => `(tactic| (
  rcases $d:ident with ⟨env, i⟩
  obtain ⟨tStep, S, C, B, hs, hi, hacc, hprod⟩ := $h:ident
  dsimp only at *
  have haux := outerStepObligs C B hs hi hacc hprod
  first
  | exact haux.readAcc_safe
  | fits [B.hfit4]
  | exact iterationSafe_imp haux.innerLoop_safe (fun _ => rfl) (fun _ _ hs => hs)))

section OuterCertificates

variable (ops : HornerOps) {preds : HornerSafePreds}

/-- Parameterized `Realizes .exact` certificate for `outerClmulStepProg`. -/
theorem realizes_outerClmulStepProg
    (hra : Realizes .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readAcc (fun _ _ => 0))
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0)) :
    Realizes .exact (outerClmulStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedOuterPre ops preds) (fun _ _ => 0) := by
  have hinner := realizes_innerClmulStepProg (preds := preds) ops hrc hrp hwp
  have hin_cost := innerClmulStep_cost ops
  realize [hra, hinner]
  all_goals outerClmulStepSide d h

/-- Parameterized `RealizesBounded .exact` certificate for `outerClmulStepProg`. -/
theorem realizesBounded_outerClmulStepProg
    (hra : RealizesBounded .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readAcc (fun _ _ => 0))
    (hrc : RealizesBounded .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : RealizesBounded .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0)) :
    RealizesBounded .exact (outerClmulStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedOuterPre ops preds) (fun _ _ => 0) := by
  have hinner := realizesBounded_innerClmulStepProg (preds := preds) ops hrc hrp hwp
  have hin_cost := innerClmulStep_cost ops
  realize [hra, hinner]
  all_goals outerClmulStepSide d h

end OuterCertificates

/-! ### Trinomial-reduction and seed-addition step certificates -/

/-- Low-half (`m < env.L0`) side obligations for `realize` on `reduceAddStepProg`. -/
private structure ReduceAddLowObligs (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) (env : HornerEnv) (coeffIdx m : ℕ) (s : Memory.State) : Prop where
  readProd3_safe :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    preds.readProd w (env, 3 * env.L0 + m) s₂
  readProd2_safe :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let s₃ := (Memory.spec 0).clientState s₂ (ops.readProd (env, 3 * env.L0 + m))
    preds.readProd w (env, 2 * env.L0 + m) s₃
  xorAll_fits :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let seedLimb := (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let s₃ := (Memory.spec 0).clientState s₂ (ops.readProd (env, 3 * env.L0 + m))
    let p3 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, 3 * env.L0 + m))
    let p2 := (Memory.spec 0).clientResult s₃ (ops.readProd (env, 2 * env.L0 + m))
    Fits w (((p0 ^^^ p3) ^^^ p2) ^^^ seedLimb)
  writeAcc_safe :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let seedLimb := (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let s₃ := (Memory.spec 0).clientState s₂ (ops.readProd (env, 3 * env.L0 + m))
    let p3 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, 3 * env.L0 + m))
    let s₄ := (Memory.spec 0).clientState s₃ (ops.readProd (env, 2 * env.L0 + m))
    let p2 := (Memory.spec 0).clientResult s₃ (ops.readProd (env, 2 * env.L0 + m))
    preds.writeAcc w ((env, m), ((p0 ^^^ p3) ^^^ p2) ^^^ seedLimb) s₄
  xor03_fits :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let p3 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, 3 * env.L0 + m))
    Fits w (p0 ^^^ p3)
  xor032_fits :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let s₃ := (Memory.spec 0).clientState s₂ (ops.readProd (env, 3 * env.L0 + m))
    let p3 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, 3 * env.L0 + m))
    let p2 := (Memory.spec 0).clientResult s₃ (ops.readProd (env, 2 * env.L0 + m))
    Fits w ((p0 ^^^ p3) ^^^ p2)

private theorem reduceAddLowObligs {ops : HornerOps} {preds : HornerSafePreds}
    {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env)
    (B : HornerSafeBridge ops w tStep S env C preds)
    {coeffIdx m : ℕ} {s : Memory.State} (hs : C.Inv s) (hcoeff : coeffIdx < env.k)
    (hm_low : m < env.L0) (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    ReduceAddLowObligs ops preds w env coeffIdx m s := by
  have hpowc : Fits w (2 ^ env.c) := Nat.pow_lt_pow_right Nat.one_lt_two C.hc_lt_w
  obtain ⟨_, _, _, hseed_eq, hs1⟩ :=
    framedTriple_iff_realization.mp (C.readSeed_ft (m := m) ⟨coeffIdx, hcoeff⟩ hs (by omega))
  dsimp only at hseed_eq hs1
  obtain ⟨_, _, _, hp0_eq, hs2⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : m < 4 * env.L0))
  obtain ⟨_, _, _, hp3_eq, hs3⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : 3 * env.L0 + m < 4 * env.L0))
  obtain ⟨_, _, _, hp2_eq, hs4⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : 2 * env.L0 + m < 4 * env.L0))
  have hx03_lt : ((Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 3 * env.L0 + m))) < 2 ^ env.c :=
    Nat.xor_lt_two_pow (hp0_eq ▸ hprod m (by omega)) (hp3_eq ▸ hprod _ (by omega))
  have hx032_lt : (((Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 3 * env.L0 + m))) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 2 * env.L0 + m))) < 2 ^ env.c :=
    Nat.xor_lt_two_pow hx03_lt (hp2_eq ▸ hprod _ (by omega))
  have hx_lt : (((Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 3 * env.L0 + m))) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 2 * env.L0 + m))) ^^^
      (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow hx032_lt (hseed_eq ▸ getLimb_lt _ _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [hs1, hs2]
    exact B.rp s _ hs (by omega)
  · rw [hs1, hs2, hs3]
    exact B.rp s _ hs (by omega)
  · rw [hs1, hs2, hs3]
    exact hx_lt.trans hpowc
  · rw [hs1, hs2, hs3, hs4]
    exact B.wa s m _ hs (by omega) hx_lt
  · rw [hs1, hs2]
    exact hx03_lt.trans hpowc
  · rw [hs1, hs2, hs3]
    exact hx032_lt.trans hpowc

/-- High-half (and shared prefix) side obligations for `realize` on `reduceAddStepProg`. -/
private structure ReduceAddHighObligs (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) (env : HornerEnv) (coeffIdx m : ℕ) (s : Memory.State) : Prop where
  readSeed_safe : preds.readSeedLimb w ((env, coeffIdx), m) s
  readProd0_safe :
    preds.readProd w (env, m)
      ((Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m)))
  readProd1_safe :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    preds.readProd w (env, env.L0 + m) s₂
  xorAll_fits :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let seedLimb := (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let p1 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, env.L0 + m))
    Fits w ((p0 ^^^ p1) ^^^ seedLimb)
  writeAcc_safe :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let seedLimb := (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let s₃ := (Memory.spec 0).clientState s₂ (ops.readProd (env, env.L0 + m))
    let p1 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, env.L0 + m))
    preds.writeAcc w ((env, m), (p0 ^^^ p1) ^^^ seedLimb) s₃
  xor01_fits :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let p1 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, env.L0 + m))
    Fits w (p0 ^^^ p1)

private theorem reduceAddHighObligs {ops : HornerOps} {preds : HornerSafePreds}
    {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env)
    (B : HornerSafeBridge ops w tStep S env C preds)
    {coeffIdx m : ℕ} {s : Memory.State} (hs : C.Inv s) (hcoeff : coeffIdx < env.k)
    (hm : m < 2 * env.L0) (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    ReduceAddHighObligs ops preds w env coeffIdx m s := by
  have hpowc : Fits w (2 ^ env.c) := Nat.pow_lt_pow_right Nat.one_lt_two C.hc_lt_w
  obtain ⟨_, _, _, hseed_eq, hs1⟩ :=
    framedTriple_iff_realization.mp (C.readSeed_ft ⟨coeffIdx, hcoeff⟩ hs hm)
  dsimp only at hseed_eq hs1
  obtain ⟨_, _, _, hp0_eq, hs2⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : m < 4 * env.L0))
  obtain ⟨_, _, _, hp1_eq, hs3⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : env.L0 + m < 4 * env.L0))
  have hx01_lt : (Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, env.L0 + m)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow (hp0_eq ▸ hprod m (by omega)) (hp1_eq ▸ hprod _ (by omega))
  have hx_lt : (Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, env.L0 + m)) ^^^
      (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow hx01_lt (hseed_eq ▸ getLimb_lt _ _ _)
  refine ⟨B.rs s coeffIdx m hs hcoeff hm, hs1.symm ▸ B.rp s m hs (by omega), ?_, ?_, ?_, ?_⟩ <;>
    dsimp only
  · rw [hs1, hs2]
    exact B.rp s _ hs (by omega)
  · rw [hs1, hs2]
    exact hx_lt.trans hpowc
  · rw [hs1, hs2, hs3]
    exact B.wa s m _ hs hm hx_lt
  · rw [hs1, hs2]
    exact hx01_lt.trans hpowc

/-- Close the shared domain obligations of the bounded and unbounded reduce-add certificates. -/
local macro (name := reduceAddStepSide) "reduceAddStepSide " d:ident h:ident : tactic => `(tactic| (
  rcases $d:ident with ⟨⟨env, coeffIdx⟩, m⟩
  obtain ⟨tStep, S, C, B, hs, hcoeff, hm, hprod⟩ := $h:ident
  dsimp only at *
  try simp only [not_lt] at *
  have hhi := reduceAddHighObligs C B hs hcoeff hm hprod
  have hfit4 := B.hfit4
  first
  | exact hhi.readSeed_safe
  | exact hhi.readProd0_safe
  | exact hhi.readProd1_safe
  | exact hhi.xorAll_fits
  | exact hhi.writeAcc_safe
  | exact hhi.xor01_fits
  | fits
  | (have hm_low : m < env.L0 := by assumption
     have hlow := reduceAddLowObligs C B hs hcoeff hm_low hprod
     first
     | exact hlow.readProd3_safe
     | exact hlow.readProd2_safe
     | exact hlow.xorAll_fits
     | exact hlow.writeAcc_safe
     | exact hlow.xor03_fits
     | exact hlow.xor032_fits)))

section ReduceAddCertificates

variable (ops : HornerOps) {preds : HornerSafePreds}

/-- Parameterized `Realizes .exact` certificate for `reduceAddStepProg`. -/
theorem realizes_reduceAddStepProg
    (hrs : Realizes .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readSeedLimb (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwa : Realizes .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeAcc (fun _ _ => 0)) :
    Realizes .exact (reduceAddStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedReduceAddPre ops preds) (fun _ _ => 0) := by
  realize [hrs, hrp, hwa]
  all_goals reduceAddStepSide d h

/-- Parameterized `RealizesBounded .exact` certificate for `reduceAddStepProg`. -/
theorem realizesBounded_reduceAddStepProg
    (hrs : RealizesBounded .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readSeedLimb (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwa : RealizesBounded .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeAcc (fun _ _ => 0)) :
    RealizesBounded .exact (reduceAddStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedReduceAddPre ops preds) (fun _ _ => 0) := by
  realize [hrs, hrp, hwa]
  all_goals reduceAddStepSide d h

end ReduceAddCertificates

/-! ### Full Horner step and loop certificates -/

/-- Side obligations discharged for `realize` on `hornerStepProg`. -/
private structure HornerStepObligs (ops : HornerOps) (preds : HornerSafePreds)
    (w : ℕ) (env : HornerEnv) (j : ℕ) (s : Memory.State) : Prop where
  zeroProd_safe : preds.zeroProd w env s
  outerLoop_safe :
    iterationSafe (outerClmulStepProg ops) (SharedOuterPre ops preds)
      w env (2 * env.L0) 0 ((Memory.spec 0).clientState s (ops.zeroProd env))
  reduceLoop_safe :
    let s₁ := (Memory.spec 0).clientState s (ops.zeroProd env)
    let s₂ := (Memory.spec 0).clientState s₁
      (iterate (outerClmulStepProg ops) env (2 * env.L0) 0)
    iterationSafe (reduceAddStepProg ops) (SharedReduceAddPre ops preds)
      w (env, env.k - 1 - j) (2 * env.L0) 0 s₂

private theorem hornerStepObligs {ops : HornerOps} {preds : HornerSafePreds}
    {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env)
    (B : HornerSafeBridge ops w tStep S env C preds)
    {accVal j : ℕ} {s : Memory.State} (hs : C.Inv s) (hj : j < env.k)
    (hacc_deg : accVal < 2 ^ (2 * 3 ^ tStep))
    (hacc : ∀ m < 2 * env.L0, C.accAt s.mem m = getLimb env.c accVal m) :
    HornerStepObligs ops preds w env j s := by
  obtain ⟨_, _, _, hs₁, _, hacc₁, hprod₁⟩ := framedTriple_iff_realization.mp (C.zeroProd_ft hs)
  have hacc₁' : ∀ m < 2 * env.L0, C.accAt _ m = getLimb env.c accVal m :=
    fun m hm => (hacc₁ m hm).trans (hacc m hm)
  have hOut := outerClmulLoop_framedTriple C (SharedOuterPre ops preds)
    hs₁ hacc_deg hacc₁' hprod₁ fun i hi t ht _ hacc' hprod' =>
      ⟨tStep, S, C, B, ht, hi, fun m hm => (hacc' m hm).symm ▸ getLimb_lt _ _ _, hprod'⟩
  obtain ⟨_, _, _, hs₂, _, hprod₂⟩ := framedTriple_iff_realization.mp hOut.2
  have hRed := reduceAddLoop_framedTriple C (SharedReduceAddPre ops preds)
    ⟨env.k - 1 - j, by omega⟩ hs₂ (C.clmul_lt_prod_pow hacc_deg) hprod₂
    fun m hm t ht _ hprod' =>
      ⟨tStep, S, C, B, ht, by omega, hm, fun d hd => (hprod' d hd).symm ▸ getLimb_lt _ _ _⟩
  exact ⟨B.zp s hs, hOut.1, hRed.1⟩

private theorem hornerStep_loop_cost (ops : HornerOps) :
    (∀ x s, 1 ≤ memoryCost (outerClmulStepProg ops x) s) ∧
    (∀ x s, 1 ≤ memoryCost (reduceAddStepProg ops x) s) := by
  constructor
  · intro x s
    unfold outerClmulStepProg
    exact one_le_memoryCost_bind_left (ops.readAcc_cost _ s)
  · intro x s
    unfold reduceAddStepProg
    exact one_le_memoryCost_bind_left (ops.readSeedLimb_cost _ s)

/-- Close the shared domain obligations of the bounded and unbounded Horner step certificates. -/
local macro (name := hornerStepSide) "hornerStepSide " d:ident h:ident : tactic => `(tactic| (
  rcases $d:ident with ⟨env, j⟩
  obtain ⟨tStep, S, C, B, accVal, hacc_deg, hs, hj, hacc⟩ := $h:ident
  dsimp only at *
  have haux := hornerStepObligs C B hs hj hacc_deg hacc
  first
  | exact B.hfit4.of_le (by omega)
  | exact B.hfitK.of_le (by omega)
  | exact haux.zeroProd_safe
  | exact haux.outerLoop_safe
  | exact haux.reduceLoop_safe
  | omega))

section HornerCertificates

variable (ops : HornerOps) {preds : HornerSafePreds}

/-- Parameterized `Realizes .exact` certificate for `hornerStepProg`. -/
theorem realizes_hornerStepProg
    (hz : Realizes .exact ops.zeroProd
      (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := Unit))
      preds.zeroProd (fun _ _ => 0))
    (hra : Realizes .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readAcc (fun _ _ => 0))
    (hwa : Realizes .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeAcc (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0))
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrs : Realizes .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readSeedLimb (fun _ _ => 0)) :
    Realizes .exact (hornerStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedHornerPre ops preds) (fun _ _ => 0) := by
  have hout := realizes_outerClmulStepProg (preds := preds) ops hra hrc hrp hwp
  have hred := realizes_reduceAddStepProg (preds := preds) ops hrs hrp hwa
  have ⟨hout_cost, hred_cost⟩ := hornerStep_loop_cost ops
  set_option realize.stageLoopEnv true in realize [hz, hout, hred]
  all_goals hornerStepSide d h

/-- Parameterized `Realizes .exact` certificate for the bounded Horner iteration loop. -/
theorem realizes_hornerLoopProg
    (hz : Realizes .exact ops.zeroProd
      (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := Unit))
      preds.zeroProd (fun _ _ => 0))
    (hra : Realizes .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readAcc (fun _ _ => 0))
    (hwa : Realizes .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeAcc (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0))
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrs : Realizes .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readSeedLimb (fun _ _ => 0)) :
    Realizes .exact (fun ((env, st₀), fuel) => iterate (hornerStepProg ops) env fuel st₀)
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe (hornerStepProg ops) (SharedHornerPre ops preds) w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := ℕ))
    (realizes_hornerStepProg ops hz hra hwa hrp hwp hrc hrs) fun _ s => by
      unfold hornerStepProg
      exact one_le_memoryCost_bind_left (ops.zeroProd_cost _ s)

/-- Parameterized `RealizesBounded .exact` certificate for `hornerStepProg`. -/
theorem realizesBounded_hornerStepProg
    (hz : RealizesBounded .exact ops.zeroProd
      (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := Unit))
      preds.zeroProd (fun _ _ => 0))
    (hra : RealizesBounded .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readAcc (fun _ _ => 0))
    (hwa : RealizesBounded .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeAcc (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : RealizesBounded .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0))
    (hrc : RealizesBounded .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrs : RealizesBounded .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readSeedLimb (fun _ _ => 0)) :
    RealizesBounded .exact (hornerStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedHornerPre ops preds) (fun _ _ => 0) := by
  have hout := realizesBounded_outerClmulStepProg (preds := preds) ops hra hrc hrp hwp
  have hred := realizesBounded_reduceAddStepProg (preds := preds) ops hrs hrp hwa
  have ⟨hout_cost, hred_cost⟩ := hornerStep_loop_cost ops
  set_option realize.stageLoopEnv true in realize [hz, hout, hred]
  all_goals hornerStepSide d h

/-- Parameterized `RealizesBounded .exact` certificate for the bounded Horner iteration loop. -/
theorem realizesBounded_hornerLoopProg
    (hz : RealizesBounded .exact ops.zeroProd
      (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := Unit))
      preds.zeroProd (fun _ _ => 0))
    (hra : RealizesBounded .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readAcc (fun _ _ => 0))
    (hwa : RealizesBounded .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeAcc (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readProd (fun _ _ => 0))
    (hwp : RealizesBounded .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      preds.writeProd (fun _ _ => 0))
    (hrc : RealizesBounded .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readClmul (fun _ _ => 0))
    (hrs : RealizesBounded .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      preds.readSeedLimb (fun _ _ => 0)) :
    RealizesBounded .exact (fun ((env, st₀), fuel) => iterate (hornerStepProg ops) env fuel st₀)
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe (hornerStepProg ops) (SharedHornerPre ops preds) w env fuel st₀ s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := ℕ))
    (realizesBounded_hornerStepProg ops hz hra hwa hrp hwp hrc hrs) fun _ s => by
      unfold hornerStepProg
      exact one_le_memoryCost_bind_left (ops.zeroProd_cost _ s)

end HornerCertificates

end Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
