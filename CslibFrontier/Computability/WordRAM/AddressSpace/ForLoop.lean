/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.Randomized.ForLoop
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Ring

/-!
# Fixed-count randomized `Code.loop` with potential telescoping for address-space word RAMs

This module proves a fixed-count induction rule
`Cslib.WordRAM.AddressSpace.CodeExecDist.loop_for_law_potential` for
`Cslib.WordRAM.AddressSpace.Code.loop` that simultaneously maintains a step-indexed state
invariant, couples an observable `obs : Data ι r → α` to the sequential Markov-kernel fold
`Cslib.WordRAM.foldStepPMF`, and telescopes an `ℝ≥0∞`-valued expected potential `Φ` using
addition only (no subtraction and no finiteness assumptions on `Φ` or `B_step`), preserving the
exit expected potential `∑' y, μ y * Φ y`.

It lives outside `CslibFrontier/Computability/WordRAM/AddressSpace/CodeDist.lean` so `CodeDist`
does not acquire a dependency on `CslibFrontier.Computability.WordRAM.Randomized.ForLoop`. The
rule is universe-polymorphic over both `ι` and `α`, is original infrastructure, and stays
independent of `CslibFrontier.DataStructure`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.forRangeCode`: fixed-count `0 .. lim - 1` `Code` loop combinator
  using `Op.exactBin .add`.

## Main results

* `Cslib.WordRAM.AddressSpace.forRangeCode_not_readsWidth`: width-freedom preservation for
  `forRangeCode`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.forRange_law`: fixed-count `forRangeCode` execution
  tracking a register-independent observable law `obs` via `CodeExecDist.loop_for_law_potential`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.loop_for_law_potential`: fixed-count
  `CodeExecDist` induction for `Code.loop` combining `foldStepPMF` observable-law tracking with
  addition-only `ℝ≥0∞` expected-potential telescoping and step-indexed amortized bounds `B_step`.
-/

public section

open scoped ENNReal
open Cslib.Probability.PMF (bind_congr_on_support tsum_pure_mul)

namespace Cslib.WordRAM.AddressSpace

/-- Fixed-count `CodeExecDist` induction for `Code.loop cond body` matching a step-indexed Markov
chain `stepLaw : ℕ → α → PMF α` on `obs` while telescoping an `ℝ≥0∞`-valued expected potential `Φ`
with step-indexed amortized body bounds `B_step`. Each active iteration and the final guard exit
charge `2` control-flow steps, and the inequality is purely additive in `ℝ≥0∞` (requiring no
finiteness hypotheses) and retains the exit expected potential. -/
theorem CodeExecDist.loop_for_law_potential {ι α : Type*} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {B : Basis} {r w n : ℕ}
    {cond : Cond r} {body : Code σ B r} {peakBound : ι → ℕ}
    {I : ℕ → Data ι r → Prop} {Φ : Data ι r → ℝ≥0∞}
    {obs : Data ι r → α} {stepLaw : ℕ → α → PMF α} {B_step : ℕ → ℝ≥0∞}
    (hstep : ∀ i < n, ∀ x, I i x → cond.Holds ⟨x.regs, fun _ => 0⟩ ∧
      ∃ (T₁ : ℝ≥0∞) (μ₁ : PMF (Data ι r)),
        CodeExecDist w body x peakBound T₁ μ₁ ∧
        T₁ + ∑' y, μ₁ y * Φ y ≤ Φ x + B_step i ∧
        μ₁.map obs = stepLaw i (obs x) ∧ ∀ y ∈ μ₁.support, I (i + 1) y)
    (hdone : ∀ x, I n x → ¬cond.Holds ⟨x.regs, fun _ => 0⟩) :
    ∀ m i, i + m = n → ∀ x, I i x →
      (∀ t, (x.addressSpaces t).frontier ≤ peakBound t) →
      ∃ (T : ℝ≥0∞) (μ : PMF (Data ι r)),
        CodeExecDist w (.loop cond body) x peakBound T μ ∧
        T + ∑' y, μ y * Φ y ≤ Φ x + 2 + ∑ t ∈ Finset.range m, (B_step (i + t) + 2) ∧
        μ.map obs = foldStepPMF stepLaw i m (obs x) ∧ ∀ y ∈ μ.support, I n y := by
  intro m
  induction m with
  | zero =>
    intro i him x hx hfr
    obtain rfl : i = n := by omega
    refine ⟨2, PMF.pure x, CodeExecDist.loop_exit hfr (hdone x hx), ?_, ?_, fun y hy => ?_⟩
    · rw [tsum_pure_mul, Finset.range_zero, Finset.sum_empty, add_zero]
      exact (add_comm _ _).le
    · rw [PMF.pure_map, foldStepPMF_zero]
    · exact ((PMF.mem_support_pure_iff _ _).mp hy).symm ▸ hx
  | succ m ih =>
    classical
    intro i him x hx _
    obtain ⟨hc, T₁, μ₁, hbd₁, hpot₁, hmap₁, hsup₁⟩ := hstep i (by omega) x hx
    let R : ℝ≥0∞ := 2 + ∑ t ∈ Finset.range m, (B_step (i + 1 + t) + 2)
    have hcont (y : Data ι r) (hy : y ∈ μ₁.support) :=
      ih (i + 1) (by omega) y (hsup₁ y hy) (hbd₁.post_frontier_le y hy)
    let T₂ (y : Data ι r) : ℝ≥0∞ := if hy : y ∈ μ₁.support then (hcont y hy).choose else 0
    let μ₂ : Data ι r → PMF (Data ι r) := fun y =>
      if hy : y ∈ μ₁.support then (hcont y hy).choose_spec.choose else PMF.pure y
    have hspec (y : Data ι r) (hy : y ∈ μ₁.support) :
        CodeExecDist w (.loop cond body) y peakBound (T₂ y) (μ₂ y) ∧
        T₂ y + ∑' z, μ₂ y z * Φ z ≤ Φ y + R ∧
        (μ₂ y).map obs = foldStepPMF stepLaw (i + 1) m (obs y) ∧
        ∀ z ∈ (μ₂ y).support, I n z := by
      dsimp only [T₂, μ₂, R]
      rw [dite_eq_left hy, dite_eq_left hy, ← add_assoc (Φ y)]
      exact (hcont y hy).choose_spec.choose_spec
    refine ⟨T₁ + 2 + ∑' y, μ₁ y * T₂ y, μ₁.bind μ₂,
      CodeExecDist.loop_iter hc hbd₁ fun y hy => (hspec y hy).1, ?_, ?_, ?_⟩
    · obtain ⟨_, hseq⟩ := hbd₁.seq_potential (Φ₁ := Φ) (Φ₂ := Φ) (B₂ := R)
        (fun y hy => (hspec y hy).1) hpot₁
        (fun y hy => match hspec y hy with | ⟨_, hp, _, _⟩ => hp)
      calc
        T₁ + 2 + (∑' y, μ₁ y * T₂ y) + ∑' z, (μ₁.bind μ₂) z * Φ z
            = ((T₁ + ∑' y, μ₁ y * T₂ y) + ∑' z, (μ₁.bind μ₂) z * Φ z) + 2 := by ac_rfl
        _ ≤ (Φ x + B_step i + R) + 2 := add_le_add hseq le_rfl
        _ = Φ x + 2 + ∑ t ∈ Finset.range (m + 1), (B_step (i + t) + 2) := by
          simp only [R, Finset.sum_range_succ', Nat.add_zero]
          rw [Finset.sum_congr rfl fun t _ => by rw [show i + 1 + t = i + (t + 1) by omega]]
          ac_rfl
    · rw [PMF.map_bind,
        bind_congr_on_support μ₁ _ (fun y => foldStepPMF stepLaw (i + 1) m (obs y))
          fun y hy => match hspec y hy with | ⟨_, _, hm, _⟩ => hm]
      exact (PMF.bind_map μ₁ obs (foldStepPMF stepLaw (i + 1) m)).symm.trans
        (by rw [hmap₁, foldStepPMF_succ])
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      exact match hspec y hy with | ⟨_, _, _, hsup₂⟩ => hsup₂ z hzy

/-- Fixed-count `Code` loop combinator setting `idx := 0`, then repeating `body` followed by
`idx := idx + one` while `idx < lim`. -/
def forRangeCode {ι : Type*} {σ : AddressSpaceSig ι} {r : ℕ} (idx lim one : Fin r)
    (body : Code σ .exact r) : Code σ .exact r :=
  .seq (.op (.const idx 0))
    (.loop (.lt idx lim) (.seq body (.op (.exactBin .add idx idx one))))

/-- `forRangeCode` does not read the CPU word width whenever `body` does not. -/
theorem forRangeCode_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι} {r : ℕ}
    (idx lim one : Fin r) {body : Code σ .exact r}
    (hb : ¬body.ReadsWidth) : ¬(forRangeCode idx lim one body).ReadsWidth := by
  dsimp only [forRangeCode]
  simp only [Code.readsWidth_seq, Code.readsWidth_loop, Code.readsWidth_op, not_or]
  exact ⟨id, hb, fun hr => absurd ((Basis.exact_readsWidth _).mp hr) (by decide)⟩

/-- Fixed-count `forRangeCode` execution tracking a register-independent observable law `obs` via
`CodeExecDist.loop_for_law_potential`, charging `3 + cnt * (b + 3)` expected steps. -/
theorem CodeExecDist.forRange_law {ι α : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {r w cnt b : ℕ} (idx lim one : Fin r) {body : Code σ .exact r} {x : Data ι r}
    {pk : ι → ℕ} {I : ℕ → Data ι r → Prop}
    (obs : AddressSpaceStore ι → α) (stepLaw : ℕ → α → PMF α)
    (hcnt : Fits w cnt) (hfr : ∀ q, (x.addressSpaces q).frontier ≤ pk q)
    (h0 : I 0 (x.set idx 0))
    (hregs : ∀ i ≤ cnt, ∀ z, I i z → z.regs idx = i ∧ z.regs lim = cnt)
    (hstep : ∀ i < cnt, ∀ z, I i z → ∃ μ₁ : PMF (Data ι r),
      CodeExecDist w body z pk (b : ℝ≥0∞) μ₁ ∧
      μ₁.map (fun y => obs y.addressSpaces) = stepLaw i (obs z.addressSpaces) ∧
      ∀ y ∈ μ₁.support, y.regs idx = i ∧ y.regs one = 1 ∧ I (i + 1) (y.set idx (i + 1))) :
    ∃ μ : PMF (Data ι r),
      CodeExecDist w (forRangeCode idx lim one body) x pk ((3 + cnt * (b + 3) : ℕ) : ℝ≥0∞) μ ∧
      μ.map (fun z => obs z.addressSpaces) = foldStepPMF stepLaw 0 cnt (obs x.addressSpaces) ∧
      ∀ z ∈ μ.support, I cnt z := by
  obtain ⟨T, μ, hloop, hT, hlaw, hsup⟩ :=
    CodeExecDist.loop_for_law_potential (σ := σ) (B := .exact) (w := w) (n := cnt)
      (cond := .lt idx lim) (body := .seq body (.op (.exactBin .add idx idx one)))
      (peakBound := pk) (I := I) (Φ := fun _ => 0)
      (obs := fun z => obs z.addressSpaces) (stepLaw := stepLaw)
      (B_step := fun _ => ((b + 1 : ℕ) : ℝ≥0∞))
      (fun i hi z hI => by
        obtain ⟨hri, hrl⟩ := hregs i hi.le z hI
        obtain ⟨μ₁, hb, hm, hs⟩ := hstep i hi z hI
        have hinc (y : Data ι r) (hy : y ∈ μ₁.support) :
            CodeExecDist w (.op (.exactBin .add idx idx one) : Code σ .exact r)
              y pk 1 (PMF.pure (y.set idx (i + 1))) := by
          obtain ⟨hyi, hy1, _⟩ := hs y hy
          exact (CodeExecDist.of_codeExecPeak_eq
            (CodeExecPeak.exactBin (f := .add) (d := idx) (i := idx) (j := one) (v := i + 1)
              (congrArg some (congrArg₂ (· + ·) hyi hy1))
              (Nat.lt_of_le_of_lt hi hcnt))
            (hb.post_frontier_le y hy)).mono (le_of_eq Nat.cast_one)
        refine ⟨show z.regs idx < z.regs lim by omega, (b : ℝ≥0∞) + 1,
          μ₁.bind (fun y => PMF.pure (y.set idx (i + 1))),
          hb.seq_const (T₂ := fun _ => 1) hinc (fun _ _ => le_rfl), ?_, ?_, fun u hu => ?_⟩
        · simp only [mul_zero, tsum_zero, add_zero, zero_add, Nat.cast_add, Nat.cast_one, le_rfl]
        · rw [PMF.map_bind]
          simp only [PMF.pure_map, Data.set_addressSpaces]
          exact (PMF.bind_pure_comp (fun y : Data ι r => obs y.addressSpaces) μ₁).trans hm
        · obtain ⟨y, hy, huy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
          rw [(PMF.mem_support_pure_iff _ _).mp huy]
          exact match hs y hy with | ⟨_, _, hI'⟩ => hI')
      (fun z hI => by
        obtain ⟨hri, hrl⟩ := hregs cnt le_rfl z hI
        exact show ¬(z.regs idx < z.regs lim) by omega)
      cnt 0 (Nat.zero_add cnt) (x.set idx 0) h0 hfr
  refine ⟨μ, ((CodeExecDist.const_nat idx (fits_zero w) hfr).seq_pure hloop).mono ?_,
    hlaw, hsup⟩
  simp only [mul_zero, tsum_zero, add_zero, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hT
  refine (add_le_add le_rfl hT).trans_eq ?_
  have hcast : ((1 : ℕ) : ℝ≥0∞) + (2 + (cnt : ℝ≥0∞) * (((b + 1 : ℕ) : ℝ≥0∞) + 2)) =
      ((1 + (2 + cnt * (b + 1 + 2)) : ℕ) : ℝ≥0∞) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  exact hcast.trans (congrArg (fun k : ℕ => (k : ℝ≥0∞)) (by ring))

/-- Closed non-vacuity and boundary witness at `n = 0` (immediate exit) and `n = 2` (two
`Op.exactBin .add` steps paid for by a decreasing potential `Φ z = n - z.regs 0` with
`B_step = 0`), over a single read-only port of frontier `1`. -/
private example :
    let σ : AddressSpaceSig Unit := fun () => .readOnly
    let body : Code σ .exact 3 := .op (.exactBin .add 0 0 1)
    let obs : Data Unit 3 → ℕ := fun z => z.regs 0
    let mkInit (n : ℕ) : Data Unit 3 :=
      ⟨fun j => if j = 0 then 0 else if j = 1 then 1 else n, fun () => ⟨4, 1, fun _ => 0⟩⟩
    (∃ (T : ℝ≥0∞) (μ : PMF (Data Unit 3)),
      CodeExecDist 4 (.loop (.lt 0 2) body) (mkInit 0) (fun () => 1) T μ ∧
      T + ∑' y, μ y * ((0 - y.regs 0 : ℕ) : ℝ≥0∞) ≤ 2 ∧
      μ.map obs = PMF.pure 0 ∧ ∀ y ∈ μ.support, y.regs 0 = 0) ∧
    (∃ (T : ℝ≥0∞) (μ : PMF (Data Unit 3)),
      CodeExecDist 4 (.loop (.lt 0 2) body) (mkInit 2) (fun () => 1) T μ ∧
      T + ∑' y, μ y * ((2 - y.regs 0 : ℕ) : ℝ≥0∞) ≤ 8 ∧
      μ.map obs = PMF.pure 2 ∧ ∀ y ∈ μ.support, y.regs 0 = 2) := by
  intro σ body obs mkInit
  have hrun (n : ℕ) (hn : n ≤ 2) :=
    CodeExecDist.loop_for_law_potential (σ := σ) (B := .exact) (w := 4) (n := n)
      (cond := .lt 0 2) (body := body) (peakBound := fun () => 1)
      (I := fun i z => z.regs 0 = i ∧ z.regs 1 = 1 ∧ z.regs 2 = n ∧
        (z.addressSpaces ()).frontier ≤ 1)
      (Φ := fun z => ((n - z.regs 0 : ℕ) : ℝ≥0∞))
      (obs := obs) (stepLaw := fun _ a => PMF.pure (a + 1)) (B_step := fun _ => 0)
      (fun i hi z ⟨hr0, hr1, hr2, hzf⟩ => by
        refine ⟨show z.regs 0 < z.regs 2 by omega, ((1 : ℕ) : ℝ≥0∞), PMF.pure (z.set 0 (i + 1)),
          ?_, ?_, ?_, ?_⟩
        · exact CodeExecDist.of_codeExecPeak
            ((CodeExecPeak.exactBin (f := .add) (d := 0) (i := 0) (j := 1) (v := i + 1)
              (congrArg some (congrArg₂ (· + ·) hr0 hr1)) (show i + 1 < 2 ^ 4 by omega)).mono
              (fun _ _ ⟨hy, hp⟩ => ⟨hy, fun () => (hp ()).le.trans hzf⟩) le_rfl)
        · rw [tsum_pure_mul, add_zero, Data.set_regs, Function.update_self, hr0, ← Nat.cast_add]
          exact le_of_eq (congrArg (fun k : ℕ => (k : ℝ≥0∞)) (by omega))
        · rw [PMF.pure_map]
          dsimp only [obs]
          rw [Data.set_regs, Function.update_self, hr0]
        · intro y hy
          have hye : y = z.set 0 (i + 1) := (PMF.mem_support_pure_iff _ _).mp hy
          subst hye
          refine ⟨?_, ?_, ?_, hzf⟩
          · rw [Data.set_regs, Function.update_self]
          · rw [Data.set_regs, Function.update_of_ne (by decide), hr1]
          · rw [Data.set_regs, Function.update_of_ne (by decide), hr2])
      (fun z ⟨hr0, _, hr2, _⟩ => show ¬(z.regs 0 < z.regs 2) by omega)
      n 0 (Nat.zero_add n) (mkInit n) ⟨rfl, rfl, rfl, le_rfl⟩ (fun () => le_rfl)
  obtain ⟨T₀, μ₀, hc₀, hp₀, hm₀, hs₀⟩ := hrun 0 (Nat.zero_le 2)
  obtain ⟨T₂, μ₂, hc₂, hp₂, hm₂, hs₂⟩ := hrun 2 le_rfl
  refine ⟨⟨T₀, μ₀, hc₀, hp₀.trans_eq ?_, hm₀.trans ?_, fun y hy => (hs₀ y hy).1⟩,
    ⟨T₂, μ₂, hc₂, hp₂.trans_eq ?_, hm₂.trans ?_, fun y hy => (hs₂ y hy).1⟩⟩
  · rw [Finset.range_zero, Finset.sum_empty, add_zero]
    change ((0 : ℕ) : ℝ≥0∞) + 2 = 2
    rw [Nat.cast_zero, zero_add]
  · exact foldStepPMF_zero _ _ _
  · change ((2 : ℕ) : ℝ≥0∞) + 2 + ∑ _t ∈ Finset.range (0 + 1 + 1), ((0 : ℝ≥0∞) + 2) = 8
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [zero_add]
    have h8 : ((8 : ℕ) : ℝ≥0∞) = 8 := Nat.cast_ofNat
    rw [← h8, show (8 : ℕ) = 2 + 2 + (2 + 2) from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  · change foldStepPMF (fun _ a => PMF.pure (a + 1)) 0 (0 + 1 + 1) 0 = PMF.pure (0 + 1 + 1)
    simp only [foldStepPMF_succ, PMF.pure_bind, foldStepPMF_zero]

end Cslib.WordRAM.AddressSpace

end
