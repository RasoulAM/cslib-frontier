/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.SmallFrame
import CslibFrontier.Foundations.Data.List.Range

/-!
# The operand at the `o`-th index that passes a test as a digit procedure

A list of retained items is often stored implicitly: the item with the ordinal `o` is the `o`-th
index below `n` that passes a test, and an operand family answers a stream at each index. The
selection procedure answers the stream of the operand at that index, and the zero digit if fewer
than `o + 1` indices pass. It searches the first index `a < n` that passes the test and is preceded
by exactly `o` passing indices, counting the passing indices below each candidate again, and asks
the operand at the index it found. The test and the operand read the index from the global
register that holds the ordinal; the frame keeps the ordinal and restores the register after each
call. The loops use the small-frame rules of `WithCallsDigits.SmallFrame`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.selectBody`: the selection procedure.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.selectBody_digitProc`: the selection procedure answers
  the digits of the operand at the selected index.
-/

public section

namespace Turing.CounterProgram.WithCalls

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

namespace Digits

open Cslib.SignedDigitStream

/-- Ask the procedure `q` at the index in local register `ra`, written to the global register
`ix`, store its answer in local register `R`, and restore `ix` from local register `3`. -/
private def callIdx (ix ra R q : ℕ) : Stmt :=
  .seq (.store ix (.reg ra)) (.seq (.call R q []) (.store ix (.reg 3)))

/-- The selection test at the index in local register `6`: count into local register `8` the
indices below it that pass the test `kp`, ask `kp` at it into local register `11`, and leave in
local register `7` the value `1` if it passes and the count is the ordinal in local register `3`,
else `0`. -/
private def selTest (ix kp : ℕ) : Stmt :=
  .seq (.countSat 8 9 10 (.reg 6) (.reg 6) (callIdx ix 9 10 kp)) <|
  .seq (callIdx ix 6 11 kp) <|
  .assign 7 (.mul (.reg 11) (.mul (.sub (.const 1) (.sub (.reg 8) (.reg 3)))
    (.sub (.const 1) (.sub (.reg 3) (.reg 8)))))

/-- **The selection procedure**: the digit, at the place in the place register, of the operand
`en` at the `o`-th index below `n` that passes the test `kp`, where `o` is in the global register
`ix` and `n` in `rn`, and the code `6` of the zero digit if there is no such index. The test and
the operand read the index from `ix`. -/
def selectBody (ix rn kp en : ℕ) : Stmt :=
  .seq (.load 2 rn) <| .seq (.load 3 ix) <|
  .seq (.search 5 6 7 (.reg 2) (selTest ix kp)) <|
  .ite (.reg 5) (.reg 2) (callIdx ix 5 0 en) (.assign 0 (.const 6))

/-- **A call at an index.** If procedure `q` answers `v` at the global registers `g` with the
index `a` in `ix` and the place `t` in `pl`, `callIdx` stores `v` in local register `R` and ends
with the global registers it started with, given the old value of `ix` in local register `3`. -/
private theorem callIdx_runs {q ix pl ra R a t v nq N L s : ℕ} {g rr : List ℕ}
    (hq : P.Triple w W G nq (· = (write (write g ix a) pl t, [])) (P.body q)
      fun y => y.1 = write (write g ix a) pl t ∧ y.2.getD 0 0 = v)
    (hix : ix ≠ pl) (hn : 12 * (2 * s + 1) + 1 + nq ≤ N) (hl : ix < g.length)
    (hsg : Small L s g) (hpl : pl < L) (ht : t < 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) (hrs : Small 12 s rr) (h3 : rr.getD 3 0 = g.getD ix 0)
    (hra : rr.getD ra 0 = a) (hvs : v < 2 ^ s) (hR : R < 12) (hR3 : R ≠ 3) :
    P.Runs w W G (callIdx ix ra R q) (write g pl t, rr) N (write g pl t, write rr R v) := by
  obtain ⟨⟨g', r'⟩, hrun, hg', hv⟩ := hq _ rfl
  simp only at hg' hv
  subst hg' hv
  rw [write_comm g hix] at hrun
  have hwr := hrs.width_le
  have h3' : rr.getD 3 0 = (write g pl t).getD ix 0 := by rw [getD_write_ne hix, h3]
  have s0 := hsg.write hpl ht
  have s1 := s0.write (lt_of_lt_of_le hl hsg.1) (hra ▸ hrs.getD_lt ra)
  have r1 : Small 12 s (write rr R (r'.getD 0 0)) := hrs.write hR hvs
  have hF : ∀ g₁ r₁, Small L s g₁ → Small 12 s r₁ → Fits W G (g₁, r₁) :=
    fun _ _ h₁ h₂ => ⟨h₁.width_le.trans hG, h₂.width_le.trans hW⟩
  refine .seq (runs_store_eq (hF _ _ s0 hrs) (hF _ _ s1 hrs) (by rw [Expr.eval_reg, hra]))
    (.seq (Runs.call (hF _ _ s1 hrs) hrun (hF _ _ s1 r1) (by omega))
    (runs_store_eq (hF _ _ s1 r1) (hF _ _ s0 r1) ?_))
  rw [Expr.eval_reg, getD_write_ne hR3.symm, h3', write_write,
    write_getD_self (by rw [length_write]; omega)]

section Select

variable {ix rn kp en pl J D b nt L s : ℕ} {Ok OkI : List ℕ → Prop} {T : List ℕ → Bool}
  {x : List ℕ → ℕ → Dig}

variable (hk : TestProc P w W G pl kp OkI T J nt)
  (hOk : ∀ g, Ok g → ∀ a < g.getD rn 0, OkI (write g ix a))
  (hg : ∀ g, Ok g → ix < g.length ∧ Small L s g) (hix : ix ≠ pl) (hpl : pl < L)
  (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
include hk hOk hg hix hpl hJ hs hW hG

/-- **The selection test** at the index `k < n` in local register `6`: it leaves in local register
`7` a positive value exactly if `k` passes the test and is preceded by exactly `o` passing
indices. It changes only local registers `7` to `11`. -/
private theorem selTest_triple {g : List ℕ} (hOkg : Ok g) {t k : ℕ} (ht : t ≤ J) {N : ℕ}
    (hN : 12 * (2 * s + 1) + 1 + nt ≤ N) (hF : ∀ r, Small 12 s r → Fits W G (write g pl t, r))
    {rr : List ℕ} (hrs : Small 12 s rr) (h3 : rr.getD 3 0 = g.getD ix 0) (h6 : rr.getD 6 0 = k)
    (hkn : k < g.getD rn 0) :
    P.Triple w W G N (· = (write g pl t, rr)) (selTest ix kp) fun y =>
      y.1 = write g pl t ∧ Small 12 s y.2 ∧ (∀ j, j < 7 ∨ 11 < j → y.2.getD j 0 = rr.getD j 0) ∧
      (0 < y.2.getD 7 0 ↔ (T (write g ix k) && decide ((List.range k).countP
        (fun a => T (write g ix a)) = g.getD ix 0)) = true) := by
  rintro _ rfl
  obtain ⟨hl, hsg⟩ := hg g hOkg
  have hks : k < 2 ^ s := h6 ▸ hrs.getD_lt 6
  have hcall : ∀ {ra R a : ℕ} {rr' : List ℕ}, a < g.getD rn 0 → Small 12 s rr' →
      rr'.getD 3 0 = g.getD ix 0 → rr'.getD ra 0 = a → R < 12 → R ≠ 3 →
      P.Runs w W G (callIdx ix ra R kp) (write g pl t, rr') N
        (write g pl t, write rr' R (if T (write g ix a) then 1 else 0)) :=
    fun ha hr h3' hra hR hR3 => callIdx_runs (hk _ (hOk g hOkg _ ha) t ht) hix hN hl hsg hpl
      (by omega) hW hG hr h3' hra (by split <;> omega) hR hR3
  obtain ⟨⟨g₁, r₁⟩, hr₁, rfl, hs₁, e₁, hc₁⟩ := Triple.countSat_small (X := (· = 10)) (C := 12)
    (c := 8) (z := 9) (t := 10) (m := k) (S := k) (b := .reg 6) (sat := .reg 6) (n := N)
    (body := callIdx ix 9 10 kp) (T := fun a => T (write g ix a)) hF hrs (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hks (fun r _ hr => by
      rw [Expr.eval_reg, hr 6 (by norm_num) (by norm_num) (by norm_num), h6]
      exact ⟨rfl, rfl⟩)
    (fun a ha r hr hag hz _ h => by
      subst h
      refine ⟨_, hcall (by omega) hr (by rw [hag 3 (by norm_num) (by norm_num) (by norm_num), h3])
        hz (by norm_num) (by norm_num), rfl, hr.write (by norm_num) (by split <;> omega),
        fun j hj => getD_write_ne hj, ?_⟩
      rw [getD_write_self]
      cases T (write g ix a) <;> simp) _ rfl
  rw [min_eq_right ((List.countP_le_length).trans (List.length_range).le)] at hc₁
  have e₁' : ∀ j, j ≠ 8 → j ≠ 9 → j ≠ 10 → r₁.getD j 0 = rr.getD j 0 := fun j h₁ h₂ h₃ =>
    e₁ j h₃ h₁ h₂
  have hs₂ := hs₁.write (i := 11) (v := if T (write g ix k) then 1 else 0) (by norm_num)
    (by split <;> omega)
  set ev : Expr := .mul (.reg 11) (.mul (.sub (.const 1) (.sub (.reg 8) (.reg 3)))
    (.sub (.const 1) (.sub (.reg 3) (.reg 8)))) with hev
  have hv : ev.eval (write r₁ 11 (if T (write g ix k) then 1 else 0)) ≤ 1 := by
    simp only [hev, Expr.eval_mul, Expr.eval_sub, Expr.eval_reg, Expr.eval_const, getD_write_self]
    have h11 : (if T (write g ix k) then 1 else 0) ≤ 1 := by split <;> omega
    simpa using Nat.mul_le_mul h11 (Nat.mul_le_mul (Nat.sub_le 1 _) (Nat.sub_le 1 _))
  have hs₃ := hs₂.write (i := 7) (v := ev.eval (write r₁ 11 (if T (write g ix k) then 1 else 0)))
    (by norm_num) (by omega)
  refine ⟨_, .seq hr₁ (.seq (hcall hkn hs₁ (by rw [e₁' 3 (by norm_num) (by norm_num) (by norm_num),
    h3]) (by rw [e₁' 6 (by norm_num) (by norm_num) (by norm_num), h6]) (by norm_num) (by norm_num))
    (runs_assign_eq (hF _ hs₂) (hF _ hs₃) rfl)), rfl, hs₃, fun j hj => ?_, ?_⟩
  · rw [getD_write_ne (by omega), getD_write_ne (by omega), e₁' j (by omega) (by omega) (by omega)]
  · rw [getD_write_self]
    simp only [hev, Expr.eval_mul, Expr.eval_sub, Expr.eval_reg, Expr.eval_const, getD_write_self]
    rw [getD_write_ne (by norm_num), getD_write_ne (by norm_num), hc₁,
      e₁' 3 (by norm_num) (by norm_num) (by norm_num), h3]
    cases T (write g ix k) <;> simp
    omega

/-- **The selection procedure** answers the digits of the operand `en` at the `o`-th index below
`n` that passes the test `kp`, and the zero digit if there is no such index, at the places up to
`J`, where `o` is in the global register `ix` and `n` in `rn`. The test answers at the global
registers with any index `a < n` in `ix`, and the operand at those where the test passes. The
global registers have at most `L` entries below `2 ^ s`, and the frame holds `12` registers below
`2 ^ s`. -/
theorem selectBody_digitProc {p : ℕ}
    (he : DigitProc P w W G pl en (fun g => OkI g ∧ T g = true) (fun g t => (x g t).val) J D b)
    (hp : P.body p = selectBody ix rn kp en) (hrn : rn ≠ pl) :
    DigitProc P w W G pl p Ok (fun g t => ((((List.range (g.getD rn 0)).filter
      fun a => T (write g ix a))[g.getD ix 0]?).elim zeroDig fun a => x (write g ix a) t).val) J D
      (max nt b + 12 * (2 * s + 1) + 1) := by
  intro g hOkg t ht _ rfl
  rw [hp]
  obtain ⟨hl, hsg⟩ := hg g hOkg
  have hF : ∀ r₁, Small 12 s r₁ → Fits W G (write g pl t, r₁) := fun _ h =>
    fits_of_small hW ((hsg.write hpl (by omega)).width_le.trans hG) h
  have q0 : Small 12 s ([] : List ℕ) := ⟨by simp, by simp⟩
  have q1 := q0.write (i := 2) (by norm_num) (hsg.getD_lt rn)
  have q2 := q1.write (i := 3) (by norm_num) (hsg.getD_lt ix)
  have hl₁ : P.Runs w W G (.load 2 rn) (write g pl t, []) (D * t + (max nt b + 12 * (2 * s + 1) +
      1)) _ := runs_load_eq (hF _ q0) (hF _ q1) (by rw [getD_write_ne hrn])
  have hl₂ : P.Runs w W G (.load 3 ix) _ (D * t + (max nt b + 12 * (2 * s + 1) + 1)) _ :=
    runs_load_eq (hF _ q1) (hF _ q2) (by rw [getD_write_ne hix])
  have h2 : (write (write [] 2 (g.getD rn 0)) 3 (g.getD ix 0)).getD 2 0 = g.getD rn 0 := by
    rw [getD_write_ne (by norm_num), getD_write_self]
  obtain ⟨⟨g₁, r₁⟩, hr₁, rfl, hs₁, e₁, hA⟩ := Triple.search_small (X := fun j => 7 ≤ j ∧ j ≤ 11)
    (a := 5) (z := 6) (t := 7) (b := .reg 2) (body := selTest ix kp)
    (n := D * t + (max nt b + 12 * (2 * s + 1) + 1)) (T := fun a => T (write g ix a) &&
      decide ((List.range a).countP (fun a' => T (write g ix a')) = g.getD ix 0))
    hF q2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsg.getD_lt rn)
    (fun r _ hr => by rw [Expr.eval_reg, hr 2 (by omega) (by norm_num) (by norm_num), h2])
    (fun k hkn r hr hag hz _ h => by
      subst h
      exact (selTest_triple hk hOk hg hix hpl hJ hs hW hG hOkg ht (by omega) hF hr
        (by rw [hag 3 (by omega) (by norm_num) (by norm_num), getD_write_self]) hz hkn _ rfl).imp
        fun _ ⟨hr', h₁, h₂, h₃, h₄⟩ => ⟨hr', h₁, h₂, fun j hj => h₃ j (by omega), h₄⟩) _ rfl
  rw [Cslib.ForMathlib.List.find?_range_countP_eq] at hA
  have h2' : r₁.getD 2 0 = g.getD rn 0 := by rw [e₁ 2 (by omega) (by norm_num) (by norm_num), h2]
  have h3 : r₁.getD 3 0 = g.getD ix 0 := by
    rw [e₁ 3 (by omega) (by norm_num) (by norm_num), getD_write_self]
  cases hsel : ((List.range (g.getD rn 0)).filter fun a => T (write g ix a))[g.getD ix 0]? with
  | none =>
    rw [hsel, Option.getD_none] at hA
    have hs₂ := hs₁.write (i := 0) (v := 6) (by norm_num) (by omega)
    refine ⟨_, hl₁.seq (hl₂.seq (.seq hr₁ (.ite_ge (by rw [Expr.eval_reg, Expr.eval_reg, hA, h2'])
      (runs_assign_eq (hF _ hs₁) (hF _ hs₂) rfl)))), rfl, ?_⟩
    beta_reduce
    rw [getD_write_self, hsel]
    rfl
  | some a =>
    rw [hsel, Option.getD_some] at hA
    obtain ⟨ha, hTa⟩ := List.mem_filter.mp (List.mem_of_getElem? hsel)
    have ha := List.mem_range.mp ha
    refine ⟨_, hl₁.seq (hl₂.seq (.seq hr₁ (.ite_lt (by rwa [Expr.eval_reg, Expr.eval_reg, hA, h2'])
      (callIdx_runs (he _ ⟨hOk g hOkg a ha, hTa⟩ t ht) hix (by omega) hl hsg hpl (by omega) hW hG
        hs₁ h3 hA (code_lt_two_pow (isSignedDigit_iff_mem_Icc.2 (x _ t).property) hs)
        (by norm_num) (by norm_num))))), rfl, ?_⟩
    beta_reduce
    rw [getD_write_self, hsel]
    rfl

end Select

end Digits

end Turing.CounterProgram.WithCalls
