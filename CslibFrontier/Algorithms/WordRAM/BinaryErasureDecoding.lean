/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Foundations.Data.Code.BinaryErasureDecoding
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.OutputLowerBound
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Word-RAM binary error-and-erasure decoding

The wrapper for [GuruswamiRudraSudan2025, Exercise 1.8(2), p. 25] uses an errors-only
decoder with disjoint buffers for the original observations, its input and its output.
The received symbols are stored as single words: zero, one, and two for an erasure.
The wrapper scans and fills the input buffer, invokes the decoder, and checks
the unerased observations before deciding whether to retry with the other filling.
-/

public section

namespace Cslib.WordRAM.BinaryErasureDecoding

open Finset

/-- Register file of the wrapper and the supplied decoder. -/
abbrev registers := 11

/-- Number of received symbols. -/
abbrev len : Fin registers := 0
/-- Address of the filled input to the errors-only decoder. -/
abbrev input : Fin registers := 1
/-- Address at which the errors-only decoder writes its codeword. -/
abbrev output : Fin registers := 2
/-- Allowed errors outside erased coordinates. -/
abbrev budget : Fin registers := 3

private abbrev idx : Fin registers := 4
private abbrev addr : Fin registers := 5
private abbrev a : Fin registers := 6
private abbrev b : Fin registers := 7
private abbrev one : Fin registers := 8
private abbrev two : Fin registers := 9
private abbrev count : Fin registers := 10

/-- A received bit is stored as zero or one, and an erasure as two. -/
def receiveWord (x : Option Bool) : ℕ :=
  x.elim 2 Bool.toNat

/-- An erased symbol is stored as two. -/
@[simp] theorem receiveWord_none : receiveWord none = 2 := by
  simp only [receiveWord, Option.elim_none]

/-- A received zero bit is stored as zero. -/
@[simp] theorem receiveWord_some_false : receiveWord (some false) = 0 := by
  simp only [receiveWord, Option.elim_some, Bool.toNat_false]

/-- A received one bit is stored as one. -/
@[simp] theorem receiveWord_some_true : receiveWord (some true) = 1 := by
  simp only [receiveWord, Option.elim_some, Bool.toNat_true]

/-- The first three intervals store the received, filled, and decoded words consecutively.
Only the length, input and output pointers and error budget are shared with the decoder. -/
structure Ready (n e : ℕ) (x : Data registers) : Prop where
  /-- The length register contains the common length. -/
  length_eq : x.regs len = n
  /-- The filled input buffer starts directly after the received word. -/
  input_eq : x.regs input = n
  /-- The output buffer starts directly after the filled input. -/
  output_eq : x.regs output = 2 * n
  /-- The wrapper may accept a candidate with up to this many unerased disagreements. -/
  budget_eq : x.regs budget = e

/-- The register requirements can be met for every length, error budget, and memory. -/
theorem ready_initial (n e : ℕ) (mem : ℕ → ℕ) :
    Ready n e ⟨![n, n, 2 * n, e, 0, 0, 0, 0, 0, 0, 0], mem⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

private def fillCode (bit : Bool) : Code .exact registers := ram_exact[
  idx ← #0; one ← #1; two ← #2; b ← #(bit.toNat);
  while idx < len do [
    a ← *idx;
    if a = two then [ a ← b ] else [ ⟪.skip⟫ ];
    addr ← input + idx; *addr ← a; idx ← idx + one ] ]

private def checkCode : Code .exact registers := ram_exact[
  idx ← #0; one ← #1; two ← #2; count ← #0;
  while idx < len do [
    a ← *idx; addr ← output + idx; b ← *addr;
    if a = two then [ ⟪.skip⟫ ] else [
      if a = b then [ ⟪.skip⟫ ] else [ count ← count + one ] ];
    idx ← idx + one ] ]

/-- The charged wrapper inlines the supplied decoder on zero-filled observations.
If its answer disagrees with too many unerased bits, it retries with one-filled observations. -/
def program (D : Code .exact registers) : Code .exact registers := ram_exact[
  ⟪fillCode false⟫; ⟪D⟫; ⟪checkCode⟫;
  if budget < count then [ ⟪fillCode true⟫; ⟪D⟫ ] else [ ⟪.skip⟫ ] ]

private theorem receiveWord_lt {a : Option Bool} : receiveWord a ≤ 2 := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

private theorem fill_receiveWord (b : Bool) (x : Option Bool) :
    (if receiveWord x = 2 then b.toNat else receiveWord x) = (x.getD b).toNat := by
  cases b <;> cases x with
  | none => decide
  | some a => cases a <;> decide

private theorem fill_exec {w n e : ℕ} (x : Data registers) (hx : Ready n e x)
    (hfit : Fits w (3 * n + 2)) (y : Fin n → Option Bool)
    (hy : ∀ i : Fin n, x.mem i = receiveWord (y i)) (bit : Bool) :
    ∃ z, ExecWithin w (fillCode bit) x z (9 * n + 6) ∧ Ready n e z ∧
      (∀ i : Fin n, z.mem i = receiveWord (y i)) ∧
      ∀ i : Fin n, z.mem (n + i) = ((y i).getD bit).toNat := by
  have hbit : bit.toNat ≤ 1 := by cases bit <;> decide
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hb : Fits w bit.toNat := hfit.of_le (by omega)
  obtain ⟨hl, hi, ho, he⟩ := hx
  wram_exec [fillCode]
  let P (k : ℕ) (z : Data registers) : Prop :=
    (∀ i : Fin n, z.mem i = receiveWord (y i)) ∧
    ∀ i : Fin n, i.val < k → z.mem (n + i) = ((y i).getD bit).toNat
  wram_loop_count P limit n cost 7 [hl]
  case step =>
    intro k hk v m hidx ⟨hraw, hp⟩
    have hread : m k = receiveWord (y ⟨k, hk⟩) := hraw ⟨k, hk⟩
    have hval : receiveWord (y ⟨k, hk⟩) ≤ 2 := receiveWord_lt
    by_cases htag : receiveWord (y ⟨k, hk⟩) = 2 <;>
      wram_exec [hi, hidx, hread, htag]
    all_goals
      wram_simp [P, hidx, hread]
      refine ⟨fun i => ?_, fun i h => ?_⟩
      · exact hraw i
      · by_cases hik : i.val = k
        · have hit : i = ⟨k, hk⟩ := Fin.ext hik
          subst i
          have hfill := fill_receiveWord bit (y ⟨k, hk⟩)
          simp only [Data.write_mem, Data.set_mem, Data.havoc_mem, Function.update_self]
          first | exact (ite_eq_left htag).symm.trans hfill
                | exact (ite_eq_right htag).symm.trans hfill
        · have hne : n + i.val ≠ n + k := by omega
          simp only [Data.write_mem, Data.set_mem, Data.havoc_mem, Function.update_of_ne hne]
          exact hp i (by omega)
  case post =>
    rintro v m _ ⟨hraw, hp⟩
    refine ⟨by omega, ?_, hraw, fun i => hp i i.isLt⟩
    exact ⟨by wram_simp [hl], by wram_simp [hi], by wram_simp [ho], by wram_simp [he]⟩

private def mismatches (mem : ℕ → ℕ) (out k : ℕ) : ℕ :=
  ∑ i ∈ range k, if mem i ≠ 2 ∧ mem i ≠ mem (out + i) then 1 else 0

private theorem mismatches_le (mem : ℕ → ℕ) (out k : ℕ) : mismatches mem out k ≤ k := by
  calc
    _ ≤ ∑ _i ∈ range k, 1 := sum_le_sum fun i _ => by split <;> omega
    _ = k := by simp

private theorem check_exec {w n e : ℕ} (x : Data registers) (hx : Ready n e x)
    (hfit : Fits w (3 * n + 2))
    (hraw : ∀ i < n, x.mem i ≤ 2) (hout : ∀ i < n, x.mem (2 * n + i) ≤ 1) :
    ∃ z, ExecWithin w checkCode x z (11 * n + 6) ∧ Ready n e z ∧
      z.mem = x.mem ∧ z.regs count = mismatches x.mem (2 * n) n := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  obtain ⟨hl, hi, ho, he⟩ := hx
  wram_exec [checkCode]
  let P (k : ℕ) (z : Data registers) : Prop :=
    z.mem = x.mem ∧ z.regs count = mismatches x.mem (2 * n) k
  wram_loop_count P limit n cost 9 [hl]
  case init => simp [mismatches]
  case step =>
    intro k hk v m hidx ⟨hmem, hcount⟩
    have hva : m k = x.mem k := congrFun hmem _
    have hvb : m (2 * n + k) = x.mem (2 * n + k) := congrFun hmem _
    have hsum : mismatches x.mem (2 * n) k + 1 ≤ n :=
      (Nat.succ_le_succ (mismatches_le x.mem (2 * n) k)).trans hk
    have ha := hraw k hk
    have hb := hout k hk
    have hsucc : mismatches x.mem (2 * n) (k + 1) = mismatches x.mem (2 * n) k +
        (if x.mem k ≠ 2 ∧ x.mem k ≠ x.mem (2 * n + k) then 1 else 0) := by
      simp only [mismatches, sum_range_succ]
    by_cases htag : x.mem k = 2 <;> by_cases hsame : x.mem k = x.mem (2 * n + k) <;>
      wram_exec [ho, hidx, hva, hvb, hcount, htag, hsame] <;>
      wram_simp [P, hmem, hcount, hsucc, htag, hsame, ne_eq, not_true_eq_false, false_and,
        and_false, and_self, true_and, ite_false, ite_true, add_zero]
  case post =>
    rintro v m _ ⟨hmem, hcount⟩
    refine ⟨by omega, ?_, hmem, hcount⟩
    exact ⟨by wram_simp [hl], by wram_simp [hi], by wram_simp [ho], by wram_simp [he]⟩

/-- Calling convention for an errors-only decoder. It computes its codeword into a
separate output block, preserving the received observations and the argument registers. -/
@[expose] def ImplementsDecoder (w n e T : ℕ) {C : Set (Fin n → Bool)}
    (D : Code .exact registers) (decode : (Fin n → Bool) → C) : Prop :=
  ∀ x u, Ready n e x → (∀ i : Fin n, x.mem (n + i) = (u i).toNat) →
    ∃ z, ExecWithin w D x z T ∧ Ready n e z ∧
      (∀ i : Fin n, z.mem i = x.mem i) ∧
      ∀ i : Fin n, z.mem (2 * n + i) = ((decode u).val i).toNat

private theorem mismatches_eq {n : ℕ} (m : ℕ → ℕ) {y : Fin n → Option Bool}
    {x : Fin n → Bool} (hy : ∀ i : Fin n, m i = receiveWord (y i))
    (hx : ∀ i : Fin n, m (2 * n + i) = (x i).toNat) :
    mismatches m (2 * n) n = Code.receivedErrorCount y x := by
  rw [mismatches, ← Fin.sum_univ_eq_sum_range, Code.receivedErrorCount_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hy i, hx i]
  cases hyi : y i with
  | none => simp [receiveWord]
  | some a => cases a <;> cases hxi : x i <;> decide

/-- A decoder writing to a separate, initially arbitrary output buffer takes
at least as many instructions as there are output bits. -/
theorem ImplementsDecoder.length_le {w n e T : ℕ} {C : Set (Fin n → Bool)}
    {D : Code .exact registers} {decode : (Fin n → Bool) → C}
    (hD : ImplementsDecoder w n e T D decode) : n ≤ T := by
  let m (i : ℕ) := if n ≤ i ∧ i < 2 * n then 0 else 2
  let u : Fin n → Bool := fun _ => false
  obtain ⟨z, ⟨t, ht, hr⟩, _, _, hz⟩ := hD _ u (ready_initial n e m) (fun i => by
    change m (n + i) = 0
    exact ite_eq_left (by have := i.isLt; omega))
  refine (Runs.block_lowerBound (hr.runs_program output) ⟨2 * n, n⟩ ?_).trans ht
  intro i
  change z.mem (2 * n + i) ≠ m (2 * n + i)
  rw [hz i, show m (2 * n + i) = 2 by simp [m]]
  cases (decode u).val i <;> decide

/-- The executable word-RAM wrapper realizes the two-fill reduction with instruction
bound `2T + 29n + 20`, including the fills, checks and branches. -/
theorem program_exec {w n e T : ℕ} {C : Set (Fin n → Bool)}
    {D : Code .exact registers} {decode : (Fin n → Bool) → C}
    (hD : ImplementsDecoder w n e T D decode)
    (x : Data registers) (hx : Ready n e x) (hfit : Fits w (3 * n + 2))
    (y : Fin n → Option Bool) (hy : ∀ i : Fin n, x.mem i = receiveWord (y i)) :
    ∃ z, ExecWithin w (program D) x z (2 * T + 29 * n + 20) ∧
      ∀ i : Fin n, z.mem (2 * n + i) = ((Code.decodeBinaryErasures decode e y).val i).toNat := by
  let z₀ (i : Fin n) := (y i).getD false
  let z₁ (i : Fin n) := (y i).getD true
  obtain ⟨s₀, hfill₀, hr₀, hraw₀, hword₀⟩ := fill_exec x hx hfit y hy false
  obtain ⟨s₁, hdec₀, hr₁, hraw₁, hout₀⟩ := hD s₀ z₀ hr₀ hword₀
  have hobs₁ (i : Fin n) : s₁.mem i = receiveWord (y i) := (hraw₁ i).trans (hraw₀ i)
  obtain ⟨s₂, hcheck, hr₂, hmem₂, hcount₂⟩ := check_exec s₁ hr₁ hfit
    (fun i hi => (hobs₁ ⟨i, hi⟩).symm ▸ receiveWord_lt)
    (fun i hi => by
      have hw := hout₀ ⟨i, hi⟩
      change s₁.mem (2 * n + i) = _ at hw
      rw [hw]
      cases (decode z₀).val ⟨i, hi⟩ <;> decide)
  have hc : s₂.regs count = Code.receivedErrorCount y (decode z₀).val :=
    hcount₂.trans (mismatches_eq s₁.mem hobs₁ hout₀)
  have hcond : (Cond.lt budget count).Holds s₂ ↔ e < Code.receivedErrorCount y (decode z₀).val := by
    rw [Cond.holds_lt, hr₂.budget_eq, hc]
  by_cases h : Code.receivedErrorCount y (decode z₀).val ≤ e
  · have hnot : ¬ (Cond.lt budget count).Holds s₂ := hcond.not.mpr (not_lt_of_ge h)
    have hskip : ExecWithin w (.skip : Code .exact registers) s₂ s₂ 0 :=
      Cslib.Program.ExecWithin.skip
    refine ⟨s₂, (hfill₀.seq (hdec₀.seq (hcheck.seq (ExecWithin.branch_neg hnot hskip)))).mono
      (by omega), fun i => ?_⟩
    rw [show Code.decodeBinaryErasures decode e y = decode z₀ from
      (by rw [Code.decodeBinaryErasures_eq_ite]; exact ite_eq_left h), hmem₂, hout₀]
  · obtain ⟨s₃, hfill₁, hr₃, _, hword₁⟩ := fill_exec s₂ hr₂ hfit y
      (fun i => hmem₂ ▸ hobs₁ i) true
    obtain ⟨s₄, hdec₁, _, _, hout₁⟩ := hD s₃ z₁ hr₃ hword₁
    have hyes := hcond.mpr (lt_of_not_ge h)
    refine ⟨s₄, (hfill₀.seq (hdec₀.seq (hcheck.seq
      (ExecWithin.branch_pos hyes (hfill₁.seq hdec₁))))).mono (by omega), fun i => ?_⟩
    rw [show Code.decodeBinaryErasures decode e y = decode z₁ from
      (by rw [Code.decodeBinaryErasures_eq_ite]; exact ite_eq_right h), hout₁]

/-- The wrapper decodes from at most `e` unerased errors when twice the budget `e`
plus the number of erasures is less than `d`, a lower bound on minimum distance.
At positive block length it uses at most `51T` instructions, where `T` is the bound for
the errors-only decoder. This includes the linear overhead and proves the running-time
claim of [GuruswamiRudraSudan2025, Exercise 1.8(2)]. -/
theorem program_exec_decode {w n e T d : ℕ} {C : Set (Fin n → Bool)}
    {D : Code .exact registers} {decode : (Fin n → Bool) → C}
    (hD : ImplementsDecoder w n e T D decode)
    (hdecode : ∀ (c : C) u, 2 * hammingDist c.val u < d → decode u = c)
    (hn : 0 < n) (hd : (d : ℕ∞) ≤ Code.minDist C)
    (x : Data registers) (hx : Ready n e x) (hfit : Fits w (3 * n + 2))
    (y : Fin n → Option Bool) (hy : ∀ i : Fin n, x.mem i = receiveWord (y i))
    (c : C) (hbudget : 2 * e + #(Code.erasedCoordinates y) < d)
    (herr : Code.receivedErrorCount y c.val ≤ e) :
    ∃ z, ExecWithin w (program D) x z (51 * T) ∧
      ∀ i : Fin n, z.mem (2 * n + i) = (c.val i).toNat := by
  obtain ⟨z, hr, hz⟩ := program_exec hD x hx hfit y hy
  have hlen := hD.length_le
  have herr' := Code.receivedErrorCount_eq y c.val (fun i => (y i).getD false)
    (fun i hi => by cases hyi : y i <;> simp_all)
  have hcorrect := Code.decodeBinaryErasures_eq hdecode hd hbudget (herr' ▸ herr)
  exact ⟨z, hr.mono (by omega), hcorrect ▸ hz⟩

-- The calling convention permits a concrete decoder which writes its answer.
private example :
    ∃ D : Code .exact registers,
      ImplementsDecoder 3 1 0 2 (C := {fun _ : Fin 1 => false}) D
        (fun _ => ⟨fun _ => false, rfl⟩) := by
  refine ⟨ram_exact[ a ← #0; *output ← a ], ?_⟩
  intro x u hx hu
  have hfit : Fits 3 2 := by decide
  obtain ⟨hl, hi, ho, he⟩ := hx
  wram_exec [ho]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by wram_simp [hl], by wram_simp [hi], by wram_simp [ho], by wram_simp [he]⟩
  · intro i
    have hne : i.val ≠ 2 := by have := i.isLt; omega
    wram_simp [hne]
  · intro i
    have hi₀ : i.val = 0 := by have := i.isLt; omega
    wram_simp [hi₀]
    rfl

end Cslib.WordRAM.BinaryErasureDecoding
