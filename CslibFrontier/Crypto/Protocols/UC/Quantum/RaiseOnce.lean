/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Supermartingale
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Bounding flags with one opportunity to fail

Before a flag is first raised, an activation can leave it down or use the single
opportunity to raise it. The activation can choose a sample law after an arbitrary
interaction. Each law must bound the probability of its own bad samples. If the
sample leaves the flag down, later activations cannot rearm it. A raised flag may
reset to a state where it is armed again. The bound concerns the final flag value.

The potential is one on raised states, the failure bound on armed states, and zero
otherwise. It is infinite off the invariant. This bounds the final probability even
for a caller that stops before the sample.

## Main definitions

* `QMachine.Supermartingale` requires the expected potential after one activation to
  be at most its current value for every oracle answering imports and device calls.
* `QMachine.RaisesOnce` specifies the opportunity to raise a flag for the first time.

## Main results

* `QMachine.Supermartingale.comp` transports this condition through composition.
* `QMachine.runState_supermartingale` and `QMachine.runState_comp_supermartingale`
  bound the final expected potential.
* `QMachine.prob_comp_flag_le` bounds one flag against any closed inner machine.
* `QMachine.succProbability_comp_bad_le` sums the bounds for a finite family of flags.
-/

public section

open scoped ENNReal NNReal

open Cslib.Probability.PMF (tsum_bind_mul tsum_map_mul tsum_mul_const
  tsum_mul_mono_support tsum_mul_le_of_support toOuterMeasure_le_one
  toOuterMeasure_eq_tsum_mul_indicator bind_pure_decide_apply_true)

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-! ### The potential of a raise point -/

open Classical in
/-- The potential of a raise point: `1` raised, `δ` armed, `0` otherwise. -/
private noncomputable def raisePot {σ : Type} (armed flag : σ → Prop) (δ : ℝ≥0∞) (s : σ) : ℝ≥0∞ :=
  if flag s then 1 else if armed s then δ else 0

open Classical in
/-- The potential of a raise point on the states `Inv`, `⊤` off the invariant. -/
private noncomputable def raisePotInv {σ : Type} (Inv armed flag : σ → Prop) (δ : ℝ≥0∞) (s : σ) :
    ℝ≥0∞ :=
  if Inv s then raisePot armed flag δ s else ⊤

private theorem raisePot_le_one {σ : Type} {armed flag : σ → Prop} {δ : ℝ≥0∞} (hδ : δ ≤ 1)
    (s : σ) : raisePot armed flag δ s ≤ 1 := by
  unfold raisePot
  split_ifs <;> simp [hδ]

/-- Even off the invariant the potential dominates the indicator. -/
private theorem indicator_le_raisePotInv {σ : Type} {Inv armed flag : σ → Prop} {δ : ℝ≥0∞}
    (s : σ) : {s | flag s}.indicator 1 s ≤ raisePotInv Inv armed flag δ s := by
  by_cases hf : flag s
  · by_cases hs : Inv s <;> simp [raisePotInv, raisePot, hs, hf]
  · simp [hf]

namespace QMachine

/-! ### Supermartingales -/

/-- **`Φ` is a supermartingale of `M`**: every activation of `M`, against every stateful oracle
answering its device operations and import calls, ends in states whose expected `Φ` is at most
`Φ` of the starting state. -/
@[expose] def Supermartingale (M : QMachine O LI I LE E) (Φ : M.State → ℝ≥0∞) : Prop :=
  ∀ (q : ιE) (s : M.State) {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LI I x)) (t : τ),
    ∑' x, ProbOracleComp.runWith oracle ((M.handle q).run s) t x * Φ (activationState x) ≤ Φ s

/-- **Supermartingales pass through composition**, on the outer machine's component. -/
theorem Supermartingale.comp {M : QMachine OA LJ J LE E} {Φ : M.State → ℝ≥0∞}
    (h : M.Supermartingale Φ) (H : QMachine OP LI I LJ J) :
    (M.comp H).Supermartingale fun s => Φ s.1 := by
  rintro q ⟨sM, sH⟩ τ o t
  obtain ⟨o', ho'⟩ := runWith_comp_handle_outer M H q o
  rw [ho', tsum_map_mul]
  exact h q sM o' (sH, t)

section Run

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The expected potential of the final state** of a closed machine is at most that of its
initial state. -/
theorem runState_supermartingale [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) {Φ : M.State → ℝ≥0∞}
    (h : M.Supermartingale Φ) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∑' x, M.runState Z ρ x * Φ x.2 ≤ ∑' s, M.init.eval s * Φ s := by
  rw [QMachine.runState_eq_closedCall, tsum_bind_mul]
  refine tsum_mul_mono_support _ fun s _ => ?_
  rw [tsum_map_mul]
  refine ProbOracleComp.runWith_supermartingale (closedCall M WZ Ref) (fun st => Φ st.1) ?_ Z _
  rintro (op | ⟨i, e⟩) st
  · rw [QMachine.closedCall_inl, tsum_map_mul]
    exact (tsum_mul_const _ (Φ st.1)).le
  · rw [QMachine.closedCall_inr_eq_map, tsum_map_mul]
    exact h i st.1 _ st.2

/-- **The expected potential of the outer machine's final state** in a composition with a closed
machine is at most that of its initial state. -/
theorem runState_comp_supermartingale [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J) {Φ : M.State → ℝ≥0∞}
    (h : M.Supermartingale Φ) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∑' x, (M.comp H).runState Z ρ x * Φ (outerState x) ≤ ∑' s, M.init.eval s * Φ s := by
  refine (runState_supermartingale (M.comp H) (h.comp H) Z ρ).trans_eq ?_
  rw [comp_init_eval, tsum_bind_mul]
  simp only [tsum_map_mul]
  exact tsum_mul_const _ _

end Run

/-! ### One raise point -/

/-- **One raise point**, on the states `Inv`. `flag` is down at `init`, and `Inv` holds there and
is preserved. From a state `Inv` with the flag down, an activation either

* keeps the flag down on every possible result, and does not arm it, or
* starts from an armed state and has the shape `p >>= fun c => sample (μ c) >>= k c`, where
  `μ c {x | B c x} ≤ δ` for every `c`, and every possible result of `k c x` is disarmed, with the
  flag up only if `B c x`.

The bad predicate `B c` may depend on `c`, a value produced earlier in the same activation.
There is no step restriction on a raised state beyond preservation of `Inv`, so the flag
can reset and rearm after the first raise. -/
structure RaisesOnce (M : QMachine O LI I LE E) (Inv armed flag : M.State → Prop) (δ : ℝ≥0∞) :
    Prop where
  /-- `Inv` holds, and the flag is down, at `init`. -/
  init : ∀ s ∈ M.init.eval.support, Inv s ∧ ¬flag s
  /-- `Inv` is preserved. -/
  inv : M.Preserves Inv
  /-- Every activation from a state `Inv` with the flag down keeps it down without arming it, or
  is the raise point. -/
  step : ∀ q s, Inv s → ¬flag s →
    (∀ x ∈ OracleComp.support ((M.handle q).run s), ¬flag x.2 ∧ (armed x.2 → armed s)) ∨
    (armed s ∧ ∃ (γ β : Type) (p : ProbOracleComp (QPorts (O ⊕ LE q) LI I) γ)
      (μ : γ → ProbComp β) (B : γ → β → Prop)
      (k : γ → β → ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × M.State)),
      (M.handle q).run s = (p >>= fun c => ProbOracleComp.sample (μ c) >>= k c) ∧
      (∀ c, (μ c).eval.toOuterMeasure {x | B c x} ≤ δ) ∧
      ∀ c x, ∀ y ∈ OracleComp.support (k c x), ¬armed y.2 ∧ (flag y.2 → B c x))

-- A one-shot sampler records its first result, even when that result does not raise the flag.
private example :
    let draw := ProbComp.uniform Bool
    let M : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
        (fun _ : Unit => Empty) (fun _ => Unit) :=
      ⟨Option Bool, pure none, fun _ s => match s with
        | none => ProbOracleComp.sample draw >>= fun b => pure ((), some b)
        | some b => pure ((), some b)⟩
    M.RaisesOnce (fun _ => True) (· = none) (· = some true)
      (2 : ℝ≥0∞)⁻¹ := by
  intro draw M
  refine ⟨?_, fun _ _ _ _ _ _ _ _ => trivial, ?_⟩
  · intro s hs
    change Option Bool at s
    change s ∈ (ProbComp.eval (pure none)).support at hs
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
    exact ⟨trivial, hs ▸ nofun⟩
  · rintro q (_ | b) _ hf
    · refine Or.inr ⟨rfl, Unit, Bool, pure (), fun _ => draw, fun _ x => x = true,
        fun _ x => pure ((), some x), rfl, ?_, ?_⟩
      · intro _
        simp [draw]
      intro _ x y hy
      have h : y = ((), some x) := hy
      rw [h]
      exact ⟨nofun, Option.some.inj⟩
    · refine Or.inl fun y hy => ?_
      have h : y = ((), some b) := hy
      rw [h]
      exact ⟨hf, id⟩

/-- **The potential of a raise point is a supermartingale** (for `δ ≤ 1`). -/
private theorem RaisesOnce.supermartingale {M : QMachine O LI I LE E}
    {Inv armed flag : M.State → Prop}
    {δ : ℝ≥0∞} (h : M.RaisesOnce Inv armed flag δ) (hδ : δ ≤ 1) :
    M.Supermartingale (raisePotInv Inv armed flag δ) := by
  intro q s τ o t
  by_cases hs : Inv s
  swap
  · simp [raisePotInv, hs]
  have hsupp : ∀ x ∈ (ProbOracleComp.runWith o ((M.handle q).run s) t).support,
      raisePotInv Inv armed flag δ (activationState x) =
        raisePot armed flag δ (activationState x) := by
    intro x hx
    simp [raisePotInv, h.inv q s hs o t x hx]
  rw [Cslib.Probability.PMF.tsum_mul_congr_support _ hsupp]
  have hS : raisePotInv Inv armed flag δ s = raisePot armed flag δ s := by simp [raisePotInv, hs]
  rw [hS]
  by_cases hf : flag s
  · have h1 : raisePot armed flag δ s = 1 := by simp [raisePot, hf]
    rw [h1]
    exact tsum_mul_le_of_support _ fun x _ => raisePot_le_one hδ _
  rcases h.step q s hs hf with hkeep | ⟨ha, γ, β, p, μ, B, k, hk, hμ, hB⟩
  · refine tsum_mul_le_of_support _ fun x hx => ?_
    obtain ⟨hfx, hax⟩ := hkeep x.1 (ProbOracleComp.mem_support_of_mem o (s := t) (s' := x.2) hx)
    by_cases ha : armed s
    · simp only [raisePot, hfx, hf, ha, ite_false, ite_true]
      split_ifs <;> simp
    · have hax' : ¬armed (activationState x) := fun h' => ha (hax h')
      simp [raisePot, hfx, hax']
  · have hδs : raisePot armed flag δ s = δ := by simp [raisePot, hf, ha]
    rw [hδs, hk, ProbOracleComp.runWith_bind, tsum_bind_mul]
    refine tsum_mul_le_of_support _ fun z _ => ?_
    rw [ProbOracleComp.runWith_sample_bind, tsum_bind_mul]
    refine le_trans ?_ (hμ z.1)
    rw [toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_mul_mono_support _ fun x _ => ?_
    refine tsum_mul_le_of_support _ fun y hy => ?_
    obtain ⟨hay, hfy⟩ :=
      hB z.1 x y.1 (ProbOracleComp.mem_support_of_mem o (s := z.2) (s' := y.2) hy)
    by_cases hfy' : flag (activationState y)
    · simp [raisePot, hfy', Set.indicator, hfy hfy']
    · simp [raisePot, hfy', hay]

/-- At `init`, the potential is at most `δ`. -/
private theorem raisePotInv_init {M : QMachine O LI I LE E} {Inv armed flag : M.State → Prop}
    {δ : ℝ≥0∞} (h : M.RaisesOnce Inv armed flag δ) :
    ∑' s, M.init.eval s * raisePotInv Inv armed flag δ s ≤ δ := by
  refine tsum_mul_le_of_support _ fun s hs => ?_
  obtain ⟨hi, hf⟩ := h.init s hs
  simp only [raisePotInv, hi, ite_true, raisePot, hf, ite_false]
  split_ifs <;> simp

section Run

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- For any closed inner machine, the outer flag is raised in the final state with
probability at most `δ`. -/
theorem prob_comp_flag_le [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    {Inv armed flag : M.State → Prop} {δ : ℝ≥0∞} (h : M.RaisesOnce Inv armed flag δ)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((M.comp H).runState Z ρ).toOuterMeasure {x | flag (outerState x)} ≤ δ := by
  by_cases hδ : δ ≤ 1
  swap
  · exact (toOuterMeasure_le_one _ _).trans (le_of_not_ge hδ)
  rw [toOuterMeasure_eq_tsum_mul_indicator]
  refine le_trans ?_ ((runState_comp_supermartingale M H (h.supermartingale hδ) Z ρ).trans
    (raisePotInv_init h))
  exact tsum_mul_mono_support _ fun x _ => indicator_le_raisePotInv (outerState x)

/-- If a bad final state implies at least one of the flags, its probability is at most
the sum of their bounds. The flags may be dependent. -/
theorem succProbability_comp_bad_le [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J) {ι : Type} (Is : Finset ι)
    (Inv armed flag : ι → M.State → Prop) (δ : ι → ℝ≥0)
    (h : ∀ i ∈ Is, M.RaisesOnce (Inv i) (armed i) (flag i) (δ i)) (bad : M.State → Prop)
    [DecidablePred bad] (hbad : ∀ s, bad s → ∃ i ∈ Is, flag i s)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Crypto.Game.succProbability
        (((M.comp H).runState Z ρ).map fun x => decide (bad (outerState x))) ≤
      ∑ i ∈ Is, δ i := by
  refine Crypto.Game.succProbability_le_iff_apply_true_le.mpr ?_
  rw [PMF.map, Function.comp_def,
    bind_pure_decide_apply_true _ (fun x : α × (M.State × H.State) => bad (outerState x))]
  push_cast
  calc ((M.comp H).runState Z ρ).toOuterMeasure {x | bad (outerState x)}
      ≤ ((M.comp H).runState Z ρ).toOuterMeasure (⋃ i ∈ Is, {x | flag i (outerState x)}) := by
        refine MeasureTheory.measure_mono fun x hx => ?_
        obtain ⟨i, hi, hf⟩ := hbad (outerState x) hx
        exact Set.mem_biUnion hi hf
    _ ≤ ∑ i ∈ Is, ((M.comp H).runState Z ρ).toOuterMeasure {x | flag i (outerState x)} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Is, (δ i : ℝ≥0∞) :=
        Finset.sum_le_sum fun i hi => prob_comp_flag_le M H (h i hi) Z ρ

end Run

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
