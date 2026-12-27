/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# Tests by primitives and branches on tests

* `primFoldBody`: a test or value procedure that folds primitives over global registers in two
  local registers: it starts with one register and combines the value so far with the next
  register by a primitive. It writes no global register, so a test of several fields of a record
  needs no frame.
* `testBranchBody`: one of two digit procedures, chosen by a test procedure (`TestProc`). Unlike
  `gateBody`, both branches ask a digit procedure.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.primFoldBody_valProc`: the fold answers the value of
  the primitives on the registers.
* `Turing.CounterProgram.WithCalls.Digits.testBranchBody_digitProc`: the branch answers the
  digits of the branch of the test.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

attribute [-simp] List.getD_eq_getElem?_getD

/-- For each entry `(r, k)`, load the global register `r` into the local register `1` and
replace the local register `0` by the primitive `k` of the local registers `0` and `1`. -/
private def primFoldStmt : List (ℕ × ℕ) → Stmt
  | [] => .skip
  | e :: l => .seq (.load 1 e.1) <| .seq (.prim 0 e.2 [.reg 0, .reg 1]) <| primFoldStmt l

/-- Load the global register `r₀` and fold the primitives of `l` over it (`primFoldStmt`). -/
def primFoldBody (r₀ : ℕ) (l : List (ℕ × ℕ)) : Stmt :=
  .seq (.load 0 r₀) (primFoldStmt l)

/-- The value of the fold of the primitives of `l` over the global registers `g`, from the value
`a`. -/
@[expose] def primFold (P : WithCalls) (w : List Bool) (g : List ℕ) (l : List (ℕ × ℕ))
    (a : ℕ) : ℕ :=
  l.foldl (fun a e => (P.prim e.2).f ([a, g.getD e.1 0], w)) a

/-- The fold reads the registers of its entries only (by `List.foldl_attach`). -/
private theorem primFold_congr {g g' : List ℕ} (l : List (ℕ × ℕ)) (a : ℕ)
    (h : ∀ e ∈ l, g'.getD e.1 0 = g.getD e.1 0) : primFold P w g' l a = primFold P w g l a := by
  unfold primFold
  rw [← List.foldl_attach (l := l), ← List.foldl_attach (l := l)]
  exact congrArg (l.attach.foldl · a) (funext fun b => funext fun e => by rw [h e.val e.property])

private theorem runs_primFoldStmt {s n : ℕ} {g : List ℕ} (hW : 2 * (2 * s + 1) ≤ W)
    (hg : width g ≤ G) :
    ∀ (l : List (ℕ × ℕ)) (r : List ℕ), Small 2 s r → 1 ≤ r.length →
      (∀ e ∈ l, g.getD e.1 0 < 2 ^ s ∧
        ∀ a b, a < 2 ^ s → b < 2 ^ s → (P.prim e.2).f ([a, b], w) < 2 ^ s) →
      ∃ r', P.Runs w W G (primFoldStmt l) (g, r) n (g, r') ∧
        r'.getD 0 0 = primFold P w g l (r.getD 0 0)
  | [], r, hr, _, _ => ⟨r, .skip (fits_of_small hW hg hr), rfl⟩
  | e :: l, r, hr, hl, he => by
    obtain ⟨hge, hfe⟩ := he e List.mem_cons_self
    set r₁ := write r 1 (g.getD e.1 0)
    have hr₁ : Small 2 s r₁ := hr.write (by omega) hge
    have h0 : r₁.getD 0 0 = r.getD 0 0 := getD_write_ne (by omega)
    have h1 : r₁.getD 1 0 = g.getD e.1 0 := getD_write_self _ _ _
    set v := (P.prim e.2).f ([r.getD 0 0, g.getD e.1 0], w)
    have hv : v < 2 ^ s := hfe _ _ (hr.getD_lt 0) hge
    have hr₂ : Small 2 s (write r₁ 0 v) := hr₁.write (by omega) hv
    have hl₂ : 1 ≤ (write r₁ 0 v).length := by
      rw [length_write]
      omega
    obtain ⟨r', hrun, hr'⟩ := runs_primFoldStmt hW hg l _ hr₂ hl₂ fun e' he' =>
      he e' (List.mem_cons_of_mem e he')
    have hpv : (P.prim e.2).f ([Expr.reg 0, .reg 1].map (·.eval r₁), w) = v := by
      simp [v, Expr.eval_reg, h0, h1]
    refine ⟨r', .seq (runs_load_eq (fits_of_small hW hg hr) (fits_of_small hW hg hr₁) rfl) <|
      .seq (hpv ▸ .prim (fits_of_small hW hg hr₁) (hpv ▸ fits_of_small hW hg hr₂)) hrun, ?_⟩
    rw [hr', getD_write_self]
    rfl

/-- **A fold of primitives.** If the body at `self` is `primFoldBody r₀ l`, the registers it
reads are below `2 ^ s` and not the place register, and each primitive keeps values below
`2 ^ s`, then `self` answers the fold of the primitives over the registers (any value `v` equal
to it), with two local registers. -/
theorem primFoldBody_valProc {self r₀ pl J s : ℕ} {l : List (ℕ × ℕ)} {Ok : List ℕ → Prop}
    {v : List ℕ → ℕ} (hb : P.body self = primFoldBody r₀ l)
    (hv : ∀ g, Ok g → primFold P w g l (g.getD r₀ 0) = v g)
    (hG : ∀ g, Ok g → ∀ t ≤ J, width (write g pl t) ≤ G)
    (hr : ∀ g, Ok g → g.getD r₀ 0 < 2 ^ s ∧ ∀ e ∈ l, g.getD e.1 0 < 2 ^ s)
    (hpl : pl ≠ r₀ ∧ ∀ e ∈ l, pl ≠ e.1)
    (hf : ∀ e ∈ l, ∀ a b, a < 2 ^ s → b < 2 ^ s → (P.prim e.2).f ([a, b], w) < 2 ^ s)
    (hW : 2 * (2 * s + 1) ≤ W) :
    ValProc P w W G pl self Ok v J 0 := by
  intro g hg t ht _ rfl
  rw [hb]
  have hw := hG g hg t ht
  have hrd : ∀ r, r = r₀ ∨ (∃ e ∈ l, r = e.1) → (write g pl t).getD r 0 = g.getD r 0 := by
    rintro r (rfl | ⟨e, he, rfl⟩)
    · exact getD_write_ne hpl.1.symm
    · exact getD_write_ne (hpl.2 e he).symm
  have h₀ := hrd r₀ (.inl rfl)
  have hs₀ : Small 2 s [g.getD r₀ 0] := ⟨by simp, by simpa using (hr g hg).1⟩
  obtain ⟨r', hrun, hr'⟩ := runs_primFoldStmt (n := 0) hW hw l [g.getD r₀ 0] hs₀ (by simp)
    fun e he => ⟨(hrd e.1 (.inr ⟨e, he, rfl⟩)).symm ▸ (hr g hg).2 e he, hf e he⟩
  refine ⟨_, .seq (runs_load_eq (fits_of_small hW hw (by simp [Small])) (fits_of_small hW hw hs₀)
    (by simp [write, h₀])) hrun, rfl, ?_⟩
  rw [hr', List.getD_cons_zero, ← hv g hg]
  exact primFold_congr l _ fun e he => hrd e.1 (.inr ⟨e, he, rfl⟩)

/-- Ask the test procedure `tst`; ask the digit procedure `d₀` if it answers `0`, and `d₁`
otherwise. -/
@[expose] def testBranchBody (tst d₀ d₁ : ℕ) : Stmt :=
  .seq (.call 0 tst []) <| .ite (.reg 0) (.const 1)
    (.seq (.assign 0 (.const 0)) (.call 0 d₀ []))
    (.seq (.assign 0 (.const 0)) (.call 0 d₁ []))

/-- **A branch on a test.** If the body at `self` is `testBranchBody tst d₀ d₁`, the procedure
`tst` tests `T`, `d₀` answers the digits `x` where `T` fails and `d₁` where it holds, then `self`
answers `x`. A waiting frame holds one register with a value at most `12`. -/
theorem testBranchBody_digitProc {self tst d₀ d₁ pl J D b n : ℕ} {Ok : List ℕ → Prop}
    {T : List ℕ → Bool} {x : List ℕ → ℕ → ℤ}
    (hb : P.body self = testBranchBody tst d₀ d₁) (htst : TestProc P w W G pl tst Ok T J n)
    (h₀ : DigitProc P w W G pl d₀ (fun g => Ok g ∧ T g = false) x J D b)
    (h₁ : DigitProc P w W G pl d₁ (fun g => Ok g ∧ T g = true) x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hW : 2 * (encNat 12).length + 1 ≤ W) :
    DigitProc P w W G pl self Ok x J D (max b n + 4) := by
  intro g hg t ht _ rfl
  rw [hb]
  have hR : ∀ v ≤ 12, width [v] ≤ W := fun v hv =>
    width_le_of_le (N := 12) (by simpa using hv) (by simpa using hW)
  have hc := htst.runs_call (m := D * t + (max b n + 4)) hg ht
    (le_trans (by decide) (hR 1 (by omega))) (by omega)
  have hcode := hR _ (code_le (hx g hg t))
  cases hT : T g
  · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hc
    exact ⟨_, .seq hc (.ite_lt (by simp [List.getD_cons_zero])
      (h₀.runs_resetCall ⟨hg, hT⟩ ht (hR _ (by omega)) hcode (by omega))), rfl,
      List.getD_cons_zero⟩
  · simp only [hT, ↓reduceIte] at hc
    exact ⟨_, .seq hc (.ite_ge (by simp [List.getD_cons_zero])
      (h₁.runs_resetCall ⟨hg, hT⟩ ht (hR _ (by omega)) hcode (by omega))), rfl,
      List.getD_cons_zero⟩

end Turing.CounterProgram.WithCalls.Digits
