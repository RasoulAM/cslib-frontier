/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Nat.Fields

/-!
# Pure Relocation Micro-Instruction Bytecode

This module defines a compact single-register slot-relocation bytecode and its pure sequential
interpreter over an arbitrary slot-value type `α`. Each encoded instruction
`op + 4 * (src + n' * dst)` encodes one of three operations on `(slots, reg)`:

* `op = 0`: copy `slots src` into `slots dst` (two slot accesses: one read and one write);
* `op = 1`: load `slots src` into `reg` (one slot access: one read);
* any other `op` (in particular `op = 2`, with `op = 3` as the totalized fallback): store `reg`
  into `slots dst` (one slot access: one write).

It also defines the pure slot-access counters `relocStepAccesses` and `relocOpsAccesses` for
encoded schedules, independent of slot contents and without any dictionary or machine-model
dependencies. This is original formalization infrastructure supporting in-place dynamic-matching
relocations in succinct adapters and minimaps ([LiLiangYuZhou2024, Sections 3.3–3.4]).

## Main definitions

* `Cslib.DataStructure.Succinct.evalRelocStep`: single micro-instruction step on `(slots, reg)`.
* `Cslib.DataStructure.Succinct.encodeRelocOp`, `decodeRelocOp`: radix encoding and decoding of
  `(op, src, dst)` as `op + 4 * (src + n' * dst)`.
* `Cslib.DataStructure.Succinct.evalRelocOps`: bounded sequential interpreter for encoded
  relocation schedules.
* `Cslib.DataStructure.Succinct.relocStepAccesses`, `relocOpsAccesses`: per-instruction and
  schedule-wide slot-access counts.

## Main results

* `decode_encodeRelocOp`, `encodeRelocOp_lt`, `decodeRelocOp_bounds`: encoding round-trip,
  encoded range bound, and decoded source/destination bounds below `n'`.
* `evalRelocOps_congr_code`, `evalRelocOps_add`, `evalRelocOps_succ_right`, `evalRelocOps_snoc`:
  code-window congruence and sequential composition laws for `evalRelocOps`.
* `relocOpsAccesses_le`: every `fuel`-instruction schedule performs at most `2 * fuel` slot
  accesses.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct

/-- Pure micro-instruction step on `(slots, reg)`: `op = 0` copies `src → dst`, `op = 1` loads
`reg := slots src`, and any other `op` (in particular `op = 2`) stores `slots dst := reg`. -/
@[expose] def evalRelocStep {α : Type*} (op src dst : ℕ) (st : (ℕ → α) × α) : (ℕ → α) × α :=
  if op = 0 then (Function.update st.1 dst (st.1 src), st.2)
  else if op = 1 then (st.1, st.1 src) else (Function.update st.1 dst st.2, st.2)

/-- Encoded relocation micro-instruction `op + 4 * (src + n' * dst)`. -/
@[expose] def encodeRelocOp (n' op src dst : ℕ) : ℕ := op + 4 * (src + n' * dst)

/-- Decodes a relocation micro-instruction `raw` into `(op, src, dst)`. At `n' = 0`, division and
remainder follow Lean's totalized conventions `x / 0 = 0` and `x % 0 = x`. -/
@[expose] def decodeRelocOp (n' raw : ℕ) : ℕ × ℕ × ℕ :=
  (raw % 4, (raw / 4) % n', (raw / 4) / n')

/-- `decodeRelocOp` is a left inverse of `encodeRelocOp` for valid `op < 4` and `src < n'`. -/
theorem decode_encodeRelocOp {n' op src dst : ℕ} (hop : op < 4) (hsrc : src < n') :
    decodeRelocOp n' (encodeRelocOp n' op src dst) = (op, src, dst) := by
  dsimp only [decodeRelocOp, encodeRelocOp]
  rw [Nat.add_mul_mod_of_lt _ hop, Nat.add_mul_div_left_of_lt _ hop,
    Nat.add_mul_mod_of_lt _ hsrc, Nat.add_mul_div_left_of_lt _ hsrc]

/-- Range bound for `encodeRelocOp` when `op < 4`, `src < n'`, and `dst < n'`. -/
theorem encodeRelocOp_lt {n' op src dst : ℕ} (hop : op < 4)
    (hsrc : src < n') (hdst : dst < n') :
    encodeRelocOp n' op src dst < 4 * n' * n' := by
  dsimp only [encodeRelocOp]
  rw [Nat.mul_assoc]
  exact Nat.add_mul_lt_mul_of_lt_of_lt hop (Nat.add_mul_lt_mul_of_lt_of_lt hsrc hdst)

/-- For any encoded micro-instruction `raw < 4 * n' * n'`, both the decoded source and destination
slot indices lie strictly below `n'`. -/
theorem decodeRelocOp_bounds {n' raw : ℕ} (hraw : raw < 4 * n' * n') :
    (raw / 4) % n' < n' ∧ (raw / 4) / n' < n' := by
  have hn : 0 < n' := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact Nat.not_lt_zero raw hraw
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul (by decide : 0 < 4),
    Nat.mul_comm (n' * n') 4, ← Nat.mul_assoc]
  exact hraw

/-- Pure interpreter running `fuel` encoded micro-instructions `op + 4 * (src + n' * dst)` starting
at index `idx`. -/
@[expose] def evalRelocOps {α : Type*} (n' : ℕ) (code : ℕ → ℕ) :
    ℕ → ℕ → (ℕ → α) × α → (ℕ → α) × α
  | 0, _, st => st
  | fuel + 1, idx, st =>
    let (op, src, dst) := decodeRelocOp n' (code idx)
    evalRelocOps n' code fuel (idx + 1) (evalRelocStep op src dst st)

/-- Two relocation code arrays that agree on `[idx, idx + k)` evaluate identically under
`evalRelocOps`. -/
theorem evalRelocOps_congr_code {α : Type*} {n' : ℕ} {c₁ c₂ : ℕ → ℕ} :
    ∀ (k idx : ℕ) (st : (ℕ → α) × α), (∀ t < k, c₁ (idx + t) = c₂ (idx + t)) →
      evalRelocOps n' c₁ k idx st = evalRelocOps n' c₂ k idx st
  | 0, _, _, _ => rfl
  | k + 1, idx, st, h => by
    dsimp only [evalRelocOps]
    have h0 := h 0 (Nat.zero_lt_succ k)
    rw [Nat.add_zero] at h0
    rw [h0]
    exact evalRelocOps_congr_code k (idx + 1) _ fun t ht => by
      have hstep := h (t + 1) (Nat.succ_lt_succ ht)
      rwa [show idx + (t + 1) = (idx + 1) + t by omega] at hstep

/-- Running `k₁ + k₂` relocation instructions splits sequentially at `k₁`. -/
theorem evalRelocOps_add {α : Type*} (n' : ℕ) (code : ℕ → ℕ) :
    ∀ (k₁ k₂ idx : ℕ) (st : (ℕ → α) × α),
      evalRelocOps n' code (k₁ + k₂) idx st =
        evalRelocOps n' code k₂ (idx + k₁) (evalRelocOps n' code k₁ idx st)
  | 0, k₂, idx, st => by
    dsimp only [evalRelocOps]
    rw [Nat.zero_add, Nat.add_zero]
  | k₁ + 1, k₂, idx, st => by
    rw [Nat.add_right_comm k₁ 1 k₂]
    dsimp only [evalRelocOps, decodeRelocOp]
    rw [evalRelocOps_add n' code k₁ k₂ (idx + 1), Nat.add_right_comm idx 1 k₁, Nat.add_assoc]

/-- Running `k + 1` instructions steps `evalRelocStep` after the first `k` instructions. -/
theorem evalRelocOps_succ_right {α : Type*} (n' : ℕ) (code : ℕ → ℕ) (k idx : ℕ)
    (st : (ℕ → α) × α) :
    evalRelocOps n' code (k + 1) idx st =
      let (op, src, dst) := decodeRelocOp n' (code (idx + k))
      evalRelocStep op src dst (evalRelocOps n' code k idx st) := by
  rw [evalRelocOps_add]
  rfl

/-- Appending an encoded micro-instruction at index `numOps` applies one `evalRelocStep`. -/
theorem evalRelocOps_snoc {α : Type*} {n' numOps op src dst : ℕ}
    (hop : op < 4) (hsrc : src < n') (code : ℕ → ℕ) (st₀ : (ℕ → α) × α) :
    let code' := Function.update code numOps (encodeRelocOp n' op src dst)
    evalRelocOps n' code' (numOps + 1) 0 st₀ =
      evalRelocStep op src dst (evalRelocOps n' code numOps 0 st₀) := by
  intro code'
  rw [evalRelocOps_succ_right, Nat.zero_add,
    evalRelocOps_congr_code numOps 0 st₀ (fun t ht => Function.update_of_ne (by omega) _ _)]
  dsimp only [code']
  rw [Function.update_self, decode_encodeRelocOp hop hsrc]

/-- Number of slot accesses performed by one relocation micro-instruction: `2` for a copy
(`op = 0`, one read and one write) and `1` for a register load (`op = 1`) or store (`op ≥ 2`). -/
@[expose] def relocStepAccesses (op : ℕ) : ℕ :=
  if op = 0 then 2 else 1

/-- Total number of slot accesses performed by `fuel` encoded relocation micro-instructions
starting at index `idx`. -/
@[expose] def relocOpsAccesses (code : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, idx => relocStepAccesses (code idx % 4) + relocOpsAccesses code fuel (idx + 1)

/-- Every `fuel`-instruction relocation schedule performs at most `2 * fuel` slot accesses. -/
theorem relocOpsAccesses_le (code : ℕ → ℕ) :
    ∀ (fuel idx : ℕ), relocOpsAccesses code fuel idx ≤ 2 * fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, idx => by
    have ih := relocOpsAccesses_le code fuel (idx + 1)
    dsimp only [relocOpsAccesses, relocStepAccesses]
    split <;> omega

end Cslib.DataStructure.Succinct

end
