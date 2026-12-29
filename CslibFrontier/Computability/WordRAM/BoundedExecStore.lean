/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Frontier-Bounded Exact-Basis Constant-Slice Stores

Small low-fan-out companion to `CslibFrontier.Computability.WordRAM.BoundedExec` providing an
exact-basis (`Basis.exact`) base-plus-offset addition step and a width-independent unrolled writer
`storeConstWords` that writes `m` compile-time-supplied words `f off, ..., f (off + m - 1)` into
`[base + off, base + off + m)` inside `[0, L)` in `4 * m` instructions, using only two scratch
registers `rA` and `rV` and preserving `rBase`, all other registers, and all memory outside the
target slice.

## Main definitions

* `Cslib.WordRAM.storeConstWords`: non-exposed exact-basis program writing `m` constant words at
  offsets `off, ..., off + m - 1` from `rBase` using scratch registers `rA` and `rV`.

## Main results

* `Cslib.WordRAM.execBounded_add_base`: single-step `ExecBounded` rule turning `x.set rD v` into
  `x.set rD (base + v)` via `Op.exactBin .add rD rBase rD`.
* `Cslib.WordRAM.storeConstWords_not_readsWidth`: `storeConstWords` does not read the CPU word
  width `w`.
* `Cslib.WordRAM.storeConstWords_exec`: `4 * m`-step `ExecBounded` correctness and framing for
  `storeConstWords` admitting frontiers up to `L ≤ 2 ^ w` (including `m = 0` and `L = 2 ^ w`).

## Implementation notes

* `storeConstWords` is left non-exposed (and marked locally irreducible) so callers storing large
  constant tables do not unfold the unrolled `Code .exact r` during elaboration.
-/

public section

namespace Cslib.WordRAM

/-- Single-step exact-basis `ExecBounded` rule adding `rBase` (holding `base`) into `rD` (just set
to `v`), collapsing the two writes to `x.set rD (base + v)`. -/
theorem execBounded_add_base {r w L base v : ℕ} {rBase rD : Fin r} {x : Data r}
    (hne : rBase ≠ rD) (hb : x.regs rBase = base) (hfit : Fits w (base + v)) :
    ExecBounded w L (.op (.exactBin .add rD rBase rD))
      (x.set rD v) (x.set rD (base + v)) 1 :=
  ExecBounded.op (o := .exactBin .add rD rBase rD) trivial (by
    rw [Op.eval_exactBin, Data.set_regs, Function.update_of_ne hne, Function.update_self, hb]
    exact (Data.put_of_fits hfit).trans (congrArg some (Data.set_set x rD v (base + v))))

/-- Unrolled exact-basis program storing `f (off + i)` at `rBase + (off + i)` for `0 ≤ i < m` in
`4 * m` instructions, using `rA` for the address and `rV` for the value. -/
def storeConstWords {r : ℕ} (rBase rA rV : Fin r) :
    ℕ → ℕ → (ℕ → ℕ) → Code .exact r
  | 0, _, _ => .skip
  | m + 1, off, f =>
    .seq (.op (.const rA off)) <|
    .seq (.op (.exactBin .add rA rBase rA)) <|
    .seq (.op (.const rV (f off))) <|
    .seq (.op (.store rA rV))
      (storeConstWords rBase rA rV m (off + 1) f)

/-- `storeConstWords` does not read the CPU word width `w`. -/
theorem storeConstWords_not_readsWidth {r : ℕ} (rBase rA rV : Fin r) :
    ∀ (m off : ℕ) (f : ℕ → ℕ), ¬(storeConstWords rBase rA rV m off f).ReadsWidth
  | 0, _, _ => False.elim
  | m + 1, off, f => by
    simp only [storeConstWords, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth, not_or]
    exact ⟨False.elim, by decide, False.elim, False.elim,
      storeConstWords_not_readsWidth rBase rA rV m (off + 1) f⟩

/-- Frontier-bounded execution of `storeConstWords`: writes `f (off + i)` to `base + (off + i)` for
all `i < m` in at most `4 * m` steps inside `[0, L)` (for any `L ≤ 2 ^ w`), preserving every
register outside `{rA, rV}` and every memory cell outside `[base + off, base + off + m)`. -/
theorem storeConstWords_exec {r w L base : ℕ} {rBase rA rV : Fin r}
    (hba : rBase ≠ rA) (hbv : rBase ≠ rV) (hav : rA ≠ rV) (hL : L ≤ 2 ^ w) (f : ℕ → ℕ) :
    ∀ (m off : ℕ) (x : Data r),
      x.regs rBase = base → base + off + m ≤ L → (∀ i < m, Fits w (f (off + i))) →
      ∃ y : Data r,
        ExecBounded w L (storeConstWords rBase rA rV m off f) x y (4 * m) ∧
        (∀ j : Fin r, j ≠ rA → j ≠ rV → y.regs j = x.regs j) ∧
        (∀ i < m, y.mem (base + (off + i)) = f (off + i)) ∧
        ∀ a : ℕ, (a < base + off ∨ base + off + m ≤ a) → y.mem a = x.mem a
  | 0, _, x, _, _, _ =>
    ⟨x, ExecBoundedExact.skip.within, fun _ _ _ => rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ _ => rfl⟩
  | m + 1, off, x, hb, hle, hfitf => by
    have hfa : Fits w (base + off) := (show base + off < L by omega).trans_le hL
    have hfv : Fits w (f off) := (Nat.add_zero off) ▸ hfitf 0 (Nat.succ_pos m)
    let x1 := x.set rA (base + off)
    let x2 := x1.set rV (f off)
    let x3 := x2.write (base + off) (f off)
    have hca := ExecBounded.const (B := .exact) (L := L) (d := rA) (x := x)
      ((Nat.le_add_left off base).trans_lt hfa)
    have ha := execBounded_add_base (L := L) hba hb hfa
    have hcv := ExecBounded.const (B := .exact) (L := L) (d := rV) (x := x1) hfv
    have hx2a : x2.regs rA = base + off :=
      (Function.update_of_ne hav _ _).trans (Function.update_self _ _ _)
    have hx2v : x2.regs rV = f off := Function.update_self _ _ _
    have hst := ExecBounded.store (B := .exact) (w := w) (L := L) (a := rA) (s := rV)
      (x := x2) (by omega)
    rw [hx2a, hx2v] at hst
    have hr3 (j : Fin r) (hja : j ≠ rA) (hjv : j ≠ rV) : x3.regs j = x.regs j :=
      (Function.update_of_ne hjv _ _).trans (Function.update_of_ne hja _ _)
    obtain ⟨y, hy, hyr, hym, hyo⟩ := storeConstWords_exec hba hbv hav hL f m (off + 1) x3
      ((hr3 rBase hba hbv).trans hb) (by omega)
      (fun i hi => (show off + (i + 1) = off + 1 + i by omega) ▸
        hfitf (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨y, (hca.seq (ha.seq (hcv.seq (hst.seq hy)))).mono (by omega),
      fun j hja hjv => (hyr j hja hjv).trans (hr3 j hja hjv),
      fun i hi => ?_, fun a ha_out => ?_⟩
    · cases i with
      | zero =>
        rw [Nat.add_zero]
        exact (hyo (base + off) (Or.inl (by omega))).trans (Function.update_self _ _ _)
      | succ k =>
        rw [show off + (k + 1) = off + 1 + k by omega]
        exact hym k (Nat.lt_of_succ_lt_succ hi)
    · exact (hyo a (by omega)).trans (Function.update_of_ne (by omega) _ _)

attribute [local irreducible] storeConstWords

end Cslib.WordRAM

end
