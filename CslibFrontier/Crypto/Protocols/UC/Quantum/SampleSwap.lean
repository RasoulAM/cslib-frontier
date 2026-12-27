/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.StatisticalDistance
import CslibFrontier.Probability.PMF.Expect

/-!
# Statistical distance between closed machine runs

Two machines use the same state space and initial law. For every activation and every
stateful oracle answering its calls, the first machine increases a potential by at least
the statistical distance between the two activation laws. The expected final potential
of the first machine then bounds the statistical distance between the runs. Device
operations between activations leave the machine state unchanged.

## Main results

* `QMachine.closeTo_run_of_potential` gives this bound for every adaptive caller.
* `QMachine.abs_sub_run_le_of_swapOnce` specializes it to changing the law of a single
  classical sample. A flag records whether the sample has occurred.
-/

public section

open Cslib.Probability
open scoped ENNReal

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

namespace QMachine

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- If every activation of the first machine increases `g` by at least the distance
between activation laws, its expected final potential bounds the distance between runs. -/
theorem closeTo_run_of_potential {σ : Type} {init : ProbComp σ}
    {h₁ h₂ : (q : ιE) →
      StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    (δ : (q : ιE) → σ → ℝ≥0∞) (g : σ → ℝ≥0∞)
    (hclose : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ),
      CloseTo (ProbOracleComp.runWith oracle ((h₁ q).run s) t)
        (ProbOracleComp.runWith oracle ((h₂ q).run s) t) (δ q s))
    (hpot : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × σ) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((h₁ q).run s) t).support →
        g s + δ q s ≤ g (activationState x))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    CloseTo ((QMachine.mk σ init h₁).run Z ρ) ((QMachine.mk σ init h₂).run Z ρ)
      (∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2) := by
  apply CloseTo.symm
  intro S
  set M₁ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E := QMachine.mk σ init h₁
  set M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E := QMachine.mk σ init h₂
  set d₀ := zeroExtend ρ (Wires.card O)
  -- The distance of each closed call.
  have hclose' : ∀ (q : QOp WZ ⊕ (Σ i : ιE, LE i ↪ WZ))
      (st : σ × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit),
      CloseTo (closedCall M₁ WZ Ref q st) (closedCall M₂ WZ Ref q st)
        (Sum.elim (fun _ _ => 0) (fun p st => δ p.1 st.1) q st) := by
    rintro (op | ⟨i, e⟩) ⟨s, d⟩
    · rw [closedCall_inl, closedCall_inl]
      exact CloseTo.refl _
    · rw [closedCall_inr_eq_map, closedCall_inr_eq_map]
      exact (hclose i s _ d).map _
  have hpot' : ∀ (q : QOp WZ ⊕ (Σ i : ιE, LE i ↪ WZ))
      (st : σ × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) x,
      x ∈ (closedCall M₁ WZ Ref q st).support →
        g st.1 + Sum.elim (fun _ _ => 0) (fun p st => δ p.1 st.1) q st ≤ g (Prod.fst x.2) := by
    rintro (op | ⟨i, e⟩) ⟨s, d⟩ x hx
    · rw [closedCall_inl, PMF.mem_support_map_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact (add_zero _).le
    · rw [closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hpot i s _ d y hy
  have key := fun s S' => ProbOracleComp.toOuterMeasure_runWith_add_le_of_potential
    (Sum.elim (fun _ _ => 0) (fun p st => δ p.1 st.1)) (fun st => g st.1) hclose' hpot' Z
    (s, d₀) S'
  -- The runs, as mixtures over the initial state.
  have hrun : ∀ M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E,
      (M.run Z ρ).toOuterMeasure S = ∑' s, M.init.eval s *
        (ProbOracleComp.runWith (closedCall M WZ Ref) Z (s, d₀)).toOuterMeasure
          (Prod.fst ⁻¹' S) := by
    intro M
    rw [run_eq_closedCall, PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply]
    rfl
  have hE : ∑' x, M₁.runState Z ρ x * g x.2 = ∑' s, init.eval s *
      ∑' x, ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z (s, d₀) x * g (Prod.fst x.2) := by
    rw [runState_eq_closedCall, Cslib.Probability.PMF.tsum_bind_mul]
    simp only [Cslib.Probability.PMF.tsum_map_mul]
    rfl
  rw [hrun M₁, hrun M₂, hE]
  change ∑' s, init.eval s * _ ≤ ∑' s, init.eval s * _ + _
  rw [← tsum_add]
  refine tsum_le_tsum fun s => ?_
  rw [← mul_add]
  exact mul_le_mul_right (le_self_add.trans (key s _)) _

/-- The activations agree or sample from two laws within `δ s` and set a flag.
On the first machine, the sample pays for its distance by reaching a state with
potential at least `δ s`. Later activations keep the flag up and the potential
nondecreasing. The expected final potential therefore bounds every event gap. -/
theorem abs_sub_run_le_of_swapOnce {σ : Type} {init : ProbComp σ}
    {h₁ h₂ : (q : ιE) →
      StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    (fired : σ → Prop) (δ g : σ → ℝ≥0∞)
    (hstep : ∀ (q : ιE) (s : σ), (h₁ q).run s = (h₂ q).run s ∨
      ¬fired s ∧ ∃ p₁ p₂ : ProbComp (E q × σ),
        (h₁ q).run s = ProbOracleComp.sample p₁ ∧ (h₂ q).run s = ProbOracleComp.sample p₂ ∧
        CloseTo p₁.eval p₂.eval (δ s) ∧ ∀ x ∈ p₁.eval.support, fired x.2 ∧ δ s ≤ g x.2)
    (hkeep : ∀ (q : ιE) (s : σ), fired s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × σ) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((h₁ q).run s) t).support →
        fired (activationState x) ∧ g s ≤ g (activationState x))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) (hfin : ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2 ≠ ⊤) :
    |(((QMachine.mk σ init h₁).run Z ρ).toOuterMeasure S).toReal -
        (((QMachine.mk σ init h₂).run Z ρ).toOuterMeasure S).toReal| ≤
      (∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2).toReal := by
  classical
  -- Charge only the first distinct activation and count only the potential after it.
  set g' : σ → ℝ≥0∞ := fun s => if fired s then g s else 0 with hg'
  set δ' : (q : ιE) → σ → ℝ≥0∞ := fun q s => if (h₁ q).run s = (h₂ q).run s then 0 else δ s
    with hδ'
  have hle : ∀ s, g' s ≤ g s := fun s => by
    by_cases h : fired s
    · simp only [hg', h, ite_true, le_refl]
    · simp only [hg', h, ite_false, zero_le]
  have hE : ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g' x.2 ≤
      ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2 :=
    tsum_le_tsum fun x => mul_le_mul_right (hle _) _
  have hclose : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ),
      CloseTo (ProbOracleComp.runWith oracle ((h₁ q).run s) t)
        (ProbOracleComp.runWith oracle ((h₂ q).run s) t) (δ' q s) := by
    intro q s τ oracle t
    by_cases heq : (h₁ q).run s = (h₂ q).run s
    · rw [show δ' q s = 0 from ite_eq_left heq, heq]
      exact CloseTo.refl _
    · rcases hstep q s with h | ⟨-, p₁, p₂, e₁, e₂, hc, -⟩
      · exact absurd h heq
      rw [show δ' q s = δ s from ite_eq_right heq, e₁, e₂, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_sample]
      exact hc.map _
  have hpot : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × σ) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((h₁ q).run s) t).support →
        g' s + δ' q s ≤ g' (activationState x) := by
    intro q s τ oracle t x hx
    by_cases heq : (h₁ q).run s = (h₂ q).run s
    · rw [show δ' q s = 0 from ite_eq_left heq, add_zero]
      by_cases hf : fired s
      · obtain ⟨hf', hgle⟩ := hkeep q s hf oracle t x hx
        simp only [hg', hf, hf', ite_true]
        exact hgle
      · simp only [hg', hf, ite_false, zero_le]
    · rcases hstep q s with h | ⟨hf, p₁, p₂, e₁, e₂, -, hsupp⟩
      · exact absurd h heq
      rw [show δ' q s = δ s from ite_eq_right heq]
      rw [e₁, ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hf', hgle⟩ := hsupp y hy
      simp only [activationState, hg', hf, hf', ite_true, ite_false, zero_add]
      exact hgle
  apply CloseTo.abs_toReal_sub_le ENNReal.toReal_nonneg _ S
  rw [ENNReal.ofReal_toReal hfin]
  exact (closeTo_run_of_potential δ' g' hclose hpot Z ρ).mono hE

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
