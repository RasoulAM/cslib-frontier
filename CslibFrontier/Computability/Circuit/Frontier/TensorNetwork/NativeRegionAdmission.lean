/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshScore
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Tactic.FinIndex

/-!
# Native admission of a raw refresh region

A port refresh proposes one private width for each port and edge label of a region, and admits
the proposal when every width lies in a public rectangle and the region's energy inequality
`admitsRefresh` holds. This file gives a fixed exact word-RAM program that decides this test,
`LegalRaw`, from the old widths and the proposed widths stored in memory.

Two guarded scans read the old widths and the proposed widths. An oversized old or proposed
word rejects the region. Only when both scans succeed does the integer energy comparison run
on the two scores left in the machine registers. Only public magnitudes enter the word-size
hypotheses, so the program runs on every candidate, including words outside the rectangle.

## Main definitions

* `code` runs both scans and then the energy comparison, leaving its answer in `verdict`.
* `initial` places the two scan inputs and the four energy coefficients in the registers.
* `arcOrder` and `tieOrder` are the memory orders of the proposed and old widths.
* `tieEnum` lists the refresh ties in the order `tieOrder`.

## Main results

* `exec` proves that the program decides both the old-width bound and `LegalRaw` within
  `11 * (oc + rc) + 22` steps without assuming the old widths fit their limit, and preserves
  memory.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRegionAdmission

open WordRAM RotationMap

private abbrev first (i : Fin 10) : Fin 24 := ⟨i, by omega⟩
private abbrev second (i : Fin 10) : Fin 24 := ⟨10 + i, by omega⟩
private def energy : Fin 9 → Fin 24 := ![8, 18, 20, 21, 22, 23, 6, 7, 19]
/-- Register holding the admission bit: one for an admitted region, zero otherwise. -/
abbrev verdict : Fin 24 := 19

private def reject : Code .exact 24 := ram_exact[verdict ← #0]
private def finish : Code .exact 24 :=
  .seq (.op (.exactBin .shiftLeft 6 9 verdict))
    (.branch (.lt 9 6) (NativeEnergy.code.rename energy) reject)

/-- Scan the old widths, scan the proposed widths, then compare energies if both scans pass. -/
def code : Code .exact 24 :=
  .seq (NativeScore.code.rename first) (.seq (NativeScore.code.rename second) finish)

/-- The old scan occupies registers `0`–`9`, the proposed scan `10`–`19`, and the four
energy coefficients `20`–`23`. -/
@[expose] def initial (oldBase oldCount oldLimit rawBase rawCount head limit mass neg pos
    allowance : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  ⟨Fin.append (NativeScore.initial oldBase oldCount 0 oldLimit mem).regs
    (Fin.append (NativeScore.initial rawBase rawCount head limit mem).regs
      ![mass, neg, pos, allowance]), mem⟩

variable {D : Type} [Fintype D] {n : ℕ}

/-- Physical refresh payloads enumerate the port before the edge label. -/
@[expose] def arcOrder (e : D ≃ Fin (Fintype.card D)) :
    Fin n × D ≃ Fin (n * Fintype.card D) :=
  ((Equiv.refl _).prodCongr e).trans finProdFinEquiv

/-- The physical incoming and outgoing demand fields have two port coordinates each. -/
@[expose] def tieOrder (n : ℕ) : RefreshTie (Fin n) ≃ Fin (2 * (n * n)) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- All refresh ties in the order `tieOrder`, for a program that reads one value per tie. -/
@[expose] def tieEnum (n : ℕ) : List (RefreshTie (Fin n)) :=
  List.ofFn (tieOrder n).symm

/-- `tieEnum n` lists every refresh tie. -/
theorem mem_tieEnum (a : RefreshTie (Fin n)) : a ∈ tieEnum n :=
  List.mem_ofFn.mpr ⟨tieOrder n a, (tieOrder n).symm_apply_apply a⟩

/-- One guarded scan in the register bank `f`, matched to the widths read in the order `ord`. -/
private theorem scan_exec {ι : Type} [Fintype ι] {w count base head limit : ℕ}
    (f : Fin 10 → Fin 24) (hf : f.Injective) (ord : ι ≃ Fin count) (words : ι → ℕ)
    (x : Data 24) (reads : ∀ i, x.mem (base + (ord i).val) = words i)
    (h₀ : x.regs (f 0) = base) (h₁ : x.regs (f 1) = count) (h₂ : x.regs (f 2) = head)
    (h₃ : x.regs (f 3) = limit) (span : Fits w (base + count)) (unit : Fits w 1)
    (room : Fits w (count * (head + limit) ^ 2)) :
    ∃ y, ExecWithin w (NativeScore.code.rename f) x y (11 * count + 6) ∧ y.mem = x.mem ∧
      (∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i) ∧
      y.regs (f 9) = (decide (∀ i, words i ≤ limit)).toNat ∧
      ((∀ i, words i ≤ limit) → y.regs (f 8) = squareScore (fun i => head + words i) ∧
        squareScore (fun i => head + words i) ≤ count * (head + limit) ^ 2) := by
  obtain ⟨y, run, ⟨ym, score, ok⟩, keep⟩ :=
    ExecWithin.rename_post hf (NativeScore.exec (x.comap f) h₀ h₁ h₂ h₃ span unit room)
  have same (legal : ∀ i, words i ≤ limit) : NativeScore.scoreSum x.mem base head limit count =
      squareScore (fun i => head + words i) := by
    rw [NativeScore.scoreSum_eq ord _ _ _ _ (fun j => (reads j).trans_le (legal j))]
    simp only [reads]
  refine ⟨y, run, ym, keep, ?_, fun legal =>
    ⟨score.trans (same legal), same legal ▸ NativeScore.scoreSum_le ..⟩⟩
  change _ = (decide (∀ j < count, x.mem (base + j) ≤ limit)).toNat at ok
  simp only [NativeScore.stored_iff ord, reads] at ok
  exact ok

/-- The last branch, once both scans have left their scores and range bits in the registers.
Shifting `regs 9` left by `regs verdict` into scratch register `6` yields `2 > regs 9` iff both
range bits equal `1`, rejecting whenever either scan saw an oversized word. -/
private theorem finish_exec {w degree : ℕ} (hn : 0 < n) (hd : 0 < degree) (rate : ℚ)
    (C head limit oldLimit oldMax rawMax : ℕ) (src : RefreshTie (Fin n) → ℕ) (raw : Fin n × D → ℕ)
    (b : Data 24) (old : (∀ i, src i ≤ oldLimit) → b.regs 8 = squareScore src)
    (oldValid : b.regs 9 = (decide (∀ i, src i ≤ oldLimit)).toNat)
    (score : (∀ i, raw i ≤ limit) → b.regs 18 = squareScore (fun i => head + raw i))
    (valid : b.regs verdict = (decide (∀ i, raw i ≤ limit)).toNat)
    (m : b.regs 20 = degree * rate.den) (neg : b.regs 21 = n * (-rate.num).toNat)
    (pos : b.regs 22 = n * rate.num.toNat) (c : b.regs 23 = n * rate.den * C)
    (two : Fits w 2) (oldLe : (∀ i, src i ≤ oldLimit) → squareScore src ≤ oldMax)
    (rawLe : (∀ i, raw i ≤ limit) → squareScore (fun i => head + raw i) ≤ rawMax)
    (left : Fits w (degree * rate.den * rawMax + n * (-rate.num).toNat * oldMax))
    (right : Fits w (n * rate.num.toNat * oldMax + n * rate.den * C)) :
    ∃ y, ExecWithin w finish b y 10 ∧ y.mem = b.mem ∧
      (y.regs verdict = 1 ↔
        (∀ i, src i ≤ oldLimit) ∧ (∀ i, raw i ≤ limit) ∧
          admitsRefresh degree rate C src (fun i => head + raw i)) ∧
      (y.regs verdict = 0 ∨ y.regs verdict = 1) := by
  let b' := b.set 6 (b.regs 9 <<< b.regs verdict)
  have step : ExecWithin w (.op (.exactBin .shiftLeft 6 9 verdict)) b b' 1 :=
    ExecWithin.op (by
      rw [Op.eval_exactBin]
      exact Data.put_of_fits (two.of_le (by
        rw [oldValid, valid]
        cases decide (∀ i, src i ≤ oldLimit) <;> cases decide (∀ i, raw i ≤ limit) <;> decide)))
  by_cases hboth : (∀ i, src i ≤ oldLimit) ∧ (∀ i, raw i ≤ limit)
  · obtain ⟨hOld, hRaw⟩ := hboth
    have check := NativeEnergy.exec hn hd rate C src _ (b'.comap energy) (old hOld) (score hRaw) m
      neg pos c (Nat.lt_trans (Nat.lt_succ_self 1) two)
      (left.of_le (Nat.add_le_add (Nat.mul_le_mul_left _ (rawLe hRaw))
        (Nat.mul_le_mul_left _ (oldLe hOld))))
      (right.of_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ (oldLe hOld)) _))
    obtain ⟨z, run, ⟨mem', val⟩, _⟩ := ExecWithin.rename_post
      (show Function.Injective energy by decide +revert) check
    change z.regs verdict = (admitsRefresh degree rate C src _).toNat at val
    have test : (Cond.lt 9 6).Holds b' := by
      change b.regs 9 < b.regs 9 <<< b.regs verdict
      rw [oldValid, valid, decide_eq_true hOld, decide_eq_true hRaw]
      decide
    refine ⟨z, (step.seq (ExecWithin.branch_pos test run)).mono (by decide), mem', ?_, ?_⟩ <;>
      rw [val] <;> cases admitsRefresh degree rate C src (fun i => head + raw i) <;>
      simp [hOld, hRaw]
  · have test : ¬ (Cond.lt 9 6).Holds b' := by
      change ¬ (b.regs 9 < b.regs 9 <<< b.regs verdict)
      rw [oldValid, valid]
      cases h1 : decide (∀ i, src i ≤ oldLimit) <;> cases h2 : decide (∀ i, raw i ≤ limit) <;>
        first | decide | exact (hboth ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩).elim
    exact ⟨_, (step.seq (ExecWithin.branch_neg test (ExecWithin.const (fits_zero _)))).mono
      (by decide), rfl,
      ⟨fun h => (Nat.zero_ne_one h).elim, fun ⟨h1, h2, _⟩ => (hboth ⟨h1, h2⟩).elim⟩, .inl rfl⟩

/-- The program decides `(∀ i, src i ≤ oldLimit) ∧ LegalRaw ...` within `11 * (oc + rc) + 22`
steps and preserves memory, without assuming that the old widths satisfy `src i ≤ oldLimit`.
Its word-size hypotheses bound only public magnitudes, so they cover every candidate, including
oversized old or proposed words. -/
theorem exec {w degree : ℕ} (hn : 0 < n) (hd : 0 < degree) (e : D ≃ Fin (Fintype.card D))
    (rate : ℚ) (C u s bound oldLimit oldBase rawBase : ℕ) (mem : ℕ → ℕ)
    (src : RefreshTie (Fin n) → ℕ) (raw : Fin n × D → ℕ)
    (oldReads : ∀ i, mem (oldBase + (tieOrder n i).val) = src i)
    (rawReads : ∀ i, mem (rawBase + (arcOrder e i).val) = raw i) :
    let oc := 2 * (n * n)
    let rc := n * Fintype.card D
    let head := u * s
    let limit := u * bound
    let oldMax := oc * oldLimit ^ 2
    let rawMax := rc * (head + limit) ^ 2
    let mass := degree * rate.den
    let neg := n * (-rate.num).toNat
    let pos := n * rate.num.toNat
    let allowance := n * rate.den * C
    Fits w (oldBase + oc) → Fits w (rawBase + rc) → Fits w oldMax →
    Fits w (mass * rawMax + neg * oldMax) → Fits w (pos * oldMax + allowance) →
    ∃ y, ExecWithin w code
      (initial oldBase oc oldLimit rawBase rc head limit mass neg pos allowance mem) y
      (11 * (oc + rc) + 22) ∧ y.mem = mem ∧ (y.regs verdict = 1 ↔
        (∀ i, src i ≤ oldLimit) ∧ LegalRaw src degree rate C u s bound raw) ∧
      (y.regs verdict = 0 ∨ y.regs verdict = 1) := by
  intro oc rc head limit oldMax rawMax mass neg pos allowance oldSpan rawSpan oldRoom left right
  let x := initial oldBase oc oldLimit rawBase rc head limit mass neg pos allowance mem
  have two : Fits w 2 :=
    oldSpan.of_le ((Nat.le_mul_of_pos_right 2 (Nat.mul_pos hn hn)).trans (Nat.le_add_left ..))
  have unit : Fits w 1 := Nat.lt_trans (Nat.lt_succ_self 1) two
  obtain ⟨a, h₁, hm, keep₁, good, os⟩ := scan_exec (head := 0) (limit := oldLimit) first
    (by fin_index) (tieOrder n) src x oldReads rfl rfl rfl rfl oldSpan unit
    (by simpa only [Nat.zero_add] using oldRoom)
  have upper (i : Fin 24) (hi : 10 ≤ i.val := by decide) : a.regs i = x.regs i :=
    keep₁ _ fun j eq => by fin_index
  obtain ⟨b, h₂, bm, keep₂, valid, rs⟩ := scan_exec (base := rawBase) (count := rc)
    (head := head) (limit := limit) second (by fin_index) (arcOrder e) raw a
    (fun i => (congrFun hm _).trans (rawReads i)) (upper 10) (upper 11) (upper 12) (upper 13)
    rawSpan unit (left.of_le ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hd rate.den_pos)).trans
      (Nat.le_add_right ..)))
  have outside (i : Fin 24) (hi : i.val < 10 ∨ 20 ≤ i.val := by decide) :
      b.regs i = a.regs i := keep₂ _ fun j eq => by fin_index
  have coeff (i : Fin 24) (hi : 20 ≤ i.val := by decide) : b.regs i = x.regs i :=
    (outside i (.inr hi)).trans (upper i (by omega))
  obtain ⟨y, last, ym, result⟩ := finish_exec hn hd rate C head limit oldLimit oldMax rawMax src
    raw b (fun hOld => by
      have h8 := (os hOld).1
      simp only [Nat.zero_add] at h8
      exact (outside 8).trans h8)
    ((outside 9).trans good) (fun legal => (rs legal).1) valid (coeff 20) (coeff 21) (coeff 22)
    (coeff 23) two (fun hOld => by simpa only [Nat.zero_add] using (os hOld).2)
    (fun legal => (rs legal).2) left right
  exact ⟨y, (h₁.seq (h₂.seq last)).mono (by omega), ym.trans (bm.trans hm), result⟩

/-- Positive admission witness: when both scans pass (`src ≡ 1 ≤ 1`, `raw ≡ 1 ≤ 1`) and the
energy inequality holds (`C = 1`), `code` halts with `verdict = 1`. -/
private example :
    let mem : ℕ → ℕ := fun _ => 1
    let x := initial 0 2 1 2 1 0 1 1 0 1 1 mem
    ∃ y, ExecWithin 8 code x y 55 ∧ y.regs verdict = 1 := by
  intro mem x
  obtain ⟨y, run, _, hiff, _⟩ := exec (n := 1) (D := Fin 1) (w := 8) (degree := 1)
    Nat.one_pos Nat.one_pos (Equiv.refl (Fin 1)) (1 : ℚ) 1 1 0 1 1 0 2 mem
    (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨y, run, hiff.mpr ⟨fun _ => le_rfl, fun _ => le_rfl, ?_⟩⟩
  rw [← refreshEnergyCheck_eq Nat.one_pos Nat.one_pos]
  simp [refreshEnergyCheck, squareScore, RefreshTie]

/-- Negative double-overflow witness: when both old and proposed widths exceed their limits
(`src ≡ 2 > 1`, `raw ≡ 2 > 1`, `oldLimit = limit = 1`, `C = 0`), `code` deterministically rejects
with `verdict = 0` rather than entering `NativeEnergy.code` on zeroed partial sums. -/
private example :
    let mem : ℕ → ℕ := fun a => if a < 3 then 2 else 0
    let x := initial 0 2 1 2 1 1 1 1 0 1 0 mem
    (∃ y, ExecWithin 4 code x y 55 ∧ y.regs verdict = 0) ∧
      ∀ y T, ExecWithin 4 code x y T → y.regs verdict = 0 := by
  intro mem x
  have hmem : ∀ i : RefreshTie (Fin 1), mem (0 + (tieOrder 1 i).val) = 2 := fun i => by
    have hi : (tieOrder 1 i).val < 2 := (tieOrder 1 i).isLt
    simp [mem, show (tieOrder 1 i).val < 3 by omega]
  have hraw : ∀ i : Fin 1 × Fin 1, mem (2 + (arcOrder (Equiv.refl (Fin 1)) i).val) = 2 :=
    fun i => by
      have hi : (arcOrder (Equiv.refl (Fin 1)) i).val < 1 :=
        (arcOrder (Equiv.refl (Fin 1)) i).isLt
      simp [mem, show 2 + (arcOrder (Equiv.refl (Fin 1)) i).val < 3 by omega]
  obtain ⟨y, run, _, hiff, hbit⟩ := exec (n := 1) (D := Fin 1) (w := 4) (degree := 1)
    Nat.one_pos Nat.one_pos (Equiv.refl (Fin 1)) (1 : ℚ) 0 1 1 1 1 0 2 mem
    (fun _ => 2) (fun _ => 2) hmem hraw
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv0 : y.regs verdict = 0 := by
    rcases hbit with h0 | h1
    · exact h0
    · exfalso
      have hbad := (hiff.mp h1).1 ((tieOrder 1).symm ⟨0, by decide⟩)
      exact Nat.not_succ_le_self 1 hbad
  refine ⟨⟨y, run, hv0⟩, fun y' T run' => ?_⟩
  obtain ⟨_, _, he⟩ := run
  obtain ⟨_, _, he'⟩ := run'
  exact (Exec.unique he' he).1 ▸ hv0

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRegionAdmission
