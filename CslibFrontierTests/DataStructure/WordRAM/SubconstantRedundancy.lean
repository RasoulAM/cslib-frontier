/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.DataStructure.Dictionary.WordRAM.LowerBound
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Tests for the Section 5 `1800028 R + 135 w` Redundancy Dynamic Dictionary

Ordinary-import `module` client exercising
`Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy` across the whole subsystem (without
unfolding `thresholdLogN`):

1. **Sequential lifecycle & dirty-memory framing:**
   `init -> insert 0 0 -> query 0 -> insert 0 (V - 1) -> delete 0 -> delete 0 -> query 0` on both
   `Basis.exact` and `Basis.standard`, `obliviousImpl` and `obliviousImplStandard`
   (`initClear_exec` + `steps_exec` preserving `mem 0 = 1` and `mem 1 = 1` at `base = 2` on
   all-`1` memory, plus `seq_expected_clear`), and `query_worstCase_standard`.
2. **`depth = 2` overflow-boundary regime:** `R = n / log^{0.1} n`, `U = 2 ^ w - 1`
   (`¬Fits w (U + n)`), `V ∈ {1, 3, 2 ^ w - 1}` (including non-power-of-two `V = 3` and
   `infoBits ≤ Dynamic.optBits`), and `base ∈ {0, 2}`.
3. **`4 ≤ depth`, `R = n` regime:** `Nat.log 2 (n / R) = 0`, `w = 2 * L + 1`, `V = 2`.
4. **Zero-update (`M = 0`) histories:** `[]`, `[query 0, query 1]`, and two deterministic
   `query_worstCase_standard` calls totaling `2 * (cQuery * (maxLevelStepCost + 1))` steps with
   zero initial-potential overhead.
5. **Full capacity (`sentCount = 0`):** inserting `0 .. n - 1` on `Basis.standard`, then
   `query 0`, overwrite `insert 0 2`, `delete 0`, and `query 0` at `V = 3`.
6. **`.halt`-rejection:** any `P.code` with `(P.code.program out)[0]? = some (.halt ret)`
   (including `[.halt ret]` and `Code.skip.program ret`) is rejected under both `ExecStepsOfFn` and
   `ObliviousSequenceImpl` for arbitrary `encode`/`decode`, plus `program ≠ [.halt r]` from
   `subroutineCode_size_pos`.
7. **Negative and degenerate boundaries:** `¬Fits w ((2 ^ w - 1) + fullSpaceWords h w)`,
   `¬Fits w (2 ^ w)`, `¬ValidRegime` at `R = 0`, `V = 0`, and `R = n + 1`, `w = 0` space bounds,
   and `amortCharge` at `R = 0`.
8. **Lower-bound interface compatibility:** feeds the single pre-sequence `ν₀` from
   `seq_expected_amortized` into `expectedFlatTime_ge_iterLogStar_add_log_div` (and upper-bounds
   the same `flatExpectedBodyTime` expectation via `flatExpectedBodyTime_le`) on both
   `(depth = 2, V = 3)` and `(4 ≤ depth, R = n)` at `base = 0` on zeroed memory.

## Main results

* `test_negative_and_degenerate_boundaries`: closed negative `Fits`/`ValidRegime` guards and
  `w = 0` / `R = 0` boundary checks (kept public so the `module` exports a `SubconstantRedundancy`
  test declaration without disabling `linter.privateModule`).
-/

public section

open scoped ENNReal

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.Probability
open Cslib.WordRAM.AddressSpace (packOffset)
open Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.WordRAM.Randomized
  (StateTransitionImpl ObliviousSequenceImpl ExecSteps ExecStepsBy)
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open Cslib.CellProbe (persCount execProgramDist_of_execCodeDist)
open Cslib.DataStructure.CellProbe (flatExpectedBodyTime)
open Cslib.DataStructure.Dictionary.CellProbe
  (benchmarkBits insertQueryDeleteDist
    length_of_mem_support_insertQueryDeleteDist validHistory_of_mem_support_insertQueryDeleteDist)
open Cslib.DataStructure.Dictionary.WordRAM (expectedFlatTime_ge_iterLogStar_add_log_div)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
  (ValidRegime canonicalSchedule infoBits thresholdLogN)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
  (exists_validRegime_depth_two_overflow exists_validRegime_four_le_depth)

/-! ## Section 1: Shared Test Helpers -/

private theorem fits_base_le_two {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hb : base ≤ 2) :
    Fits w (base + fullSpaceWords h w) := by
  have h5 := (fits_fullSpaceWords h hU.le hV.le).1
  have h8 := validRegime_eight_mul_n_mul_w_lt_two_pow h hU.le
  rw [Nat.mul_assoc] at h5 h8
  exact show base + fullSpaceWords h w < 2 ^ w by omega

private theorem four_lt_two_pow_of_regime {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : Fits w U) :
    4 < 2 ^ w := by
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hUl : U < 2 ^ w := hU
  omega

private theorem execSteps_modifies {B : Basis} {r k w base space : ℕ}
    {P : SubroutineCode B r k} {S : Cslib.DataStructure.ObliviousSequenceSpec.{0, 0}}
    {Latent : Type} {enc : S.Op → Fin r → ℕ}
    {dec : (o : S.Op) → (Fin r → ℕ) → Option (S.Result o)}
    {ops : List S.Op} {ν ν_f : PMF (SeqOutcome Latent S.Result (Data r))} {T : ℝ≥0∞}
    {m₀ : ℕ → ℕ}
    (hex : ExecSteps P S Latent w base space enc dec ops ν ν_f T)
    (hmod : ∀ t ∈ ν.support, Modifies (Block.mk base space).footprint m₀ t.data.mem) :
    ∀ t ∈ ν_f.support, Modifies (Block.mk base space).footprint m₀ t.data.mem := by
  induction hex with
  | nil _ => exact hmod
  | cons hstep _ ih =>
    refine ih fun t' ht' => ?_
    obtain ⟨t, ht, ht'⟩ := (PMF.mem_support_bind_iff ..).mp ht'
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht'
    obtain ⟨-, -, -, -, hq_all⟩ := hstep t ht
    obtain ⟨-, -, hmq⟩ := hq_all q hq
    exact fun a ha => (hmq a ha).trans (hmod t ht a ha)

private def lifecycleOps {U : ℕ} (u₀ : Fin U) (V : ℕ) : List (Dynamic.Op U) :=
  [.insert u₀ 0, .query u₀, .insert u₀ (V - 1), .delete u₀, .delete u₀, .query u₀]

private theorem validHistory_lifecycleOps {U V n : ℕ} (u₀ : Fin U) (hn : 1 ≤ n) (hV : 1 ≤ V) :
    (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) (lifecycleOps u₀ V) := by
  refine ⟨⟨Or.inl ?_, by omega⟩, trivial, ⟨Or.inr ?_, by omega⟩, trivial, trivial, trivial,
    trivial⟩
  · rw [Dictionary.card_dom_empty]
    omega
  · change (Function.update (Dictionary.empty U) u₀ (some 0) u₀).isSome = true
    rw [Function.update_self]
    rfl

private theorem run_lifecycleOps_trace {U V n : ℕ} (u₀ : Fin U) :
    ((Dynamic.spec U V n).run (Dictionary.empty U) (lifecycleOps u₀ V)).2 =
      [⟨.insert u₀ 0, ()⟩, ⟨.query u₀, some 0⟩, ⟨.insert u₀ (V - 1), ()⟩,
        ⟨.delete u₀, ()⟩, ⟨.delete u₀, ()⟩, ⟨.query u₀, none⟩] := by
  dsimp only [lifecycleOps]
  simp only [StateTransitionSpec.run_cons, StateTransitionSpec.run_nil, Function.update_self]

/-! ## Section 2: `.halt`-Rejection (Test 6) -/

private theorem mem_support_of_execCodeDist_halt0 {B : Basis} {r w : ℕ}
    {c : Code B r} {out ret : Fin r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (hp0 : (c.program out)[0]? = some (.halt ret))
    (hex : ExecCodeDist w c x μ T) : x ∈ μ.support := by
  have hle := (execProgramDist_of_execCodeDist hex out).evalRand_halted_le 1 (x.regs ret, x)
  rw [evalRand, runRand_succ, stepRand_halt (s := ⟨0, x⟩) (i := ret) hp0, pure_bind, runRand_zero,
    Cslib.ProbComp.eval_pure, PMF.pure_apply_self] at hle
  have hne : (μ.map fun y => (y.regs out, y)) (x.regs ret, x) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one hle)
  obtain ⟨y, hy, hyeq⟩ :=
    (PMF.mem_support_map_iff ..).mp ((PMF.mem_support_iff _ _).mpr hne)
  have hyx : y = x := congrArg Prod.snd hyeq
  rwa [hyx] at hy

private theorem prepare_prepare_regs {B : Basis} {r k : ℕ} {O : Type}
    (P : SubroutineCode B r k) (enc : O → Fin r → ℕ) (o₁ o₂ : O) (x : Data r) :
    (P.prepare enc o₂ (P.prepare enc o₁ x)).regs = (P.prepare enc o₂ x).regs := by
  funext i
  dsimp only [SubroutineCode.prepare]
  rw [Data.prepare_regs, Data.prepare_regs, Data.prepare_regs]
  cases P.input i with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true => simp only [↓reduceIte]

private theorem execStepsOfFn_cons_inv {D : StateTransitionSpec.{0, 0, 0}}
    {Seed Machine : Type}
    {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {stepExec : D.State → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop}
    {post : (o : D.Op) → Machine → Seed → D.State → Machine → D.Result o → Prop}
    {st : D.State} {o : D.Op} {ops : List D.Op}
    {ν ν_final : PMF (Seed × Machine)} {T : ℝ≥0∞}
    (h : SeedCoupled.ExecStepsOfFn stepExec post st (o :: ops) ν ν_final T) :
    ∃ (μ_step : Seed × Machine → PMF (Seed × Machine)) (T_step : Seed × Machine → ℝ≥0∞)
      (T_rest : ℝ≥0∞),
      (∀ p ∈ ν.support,
        stepExec st o p.2 ((μ_step p).map Prod.snd) (T_step p) ∧
        ∀ q ∈ (μ_step p).support,
          post o p.2 q.1 (D.stepFn st o).1 q.2 (D.stepFn st o).2) ∧
      SeedCoupled.ExecStepsOfFn stepExec post (D.stepFn st o).1 ops (ν.bind μ_step) ν_final
        T_rest := by
  cases h with
  | cons hs hrem => exact ⟨_, _, _, hs, hrem⟩

private theorem execStepsBy_cons_inv {B : Basis} {r_ds k_init : ℕ}
    {step : Code B r_ds → Data r_ds → PMF (Data r_ds) → ℝ≥0∞ → Prop}
    {P : SubroutineCode B r_ds k_init} {S : Cslib.DataStructure.ObliviousSequenceSpec.{0, 0}}
    {Latent : Type} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {o : S.Op} {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T : ℝ≥0∞}
    (h : ExecStepsBy step P S Latent w base space encode decode (o :: ops) ν ν_final T) :
    ∃ (μ_step :
        SeqOutcome Latent S.Result (Data r_ds) →
          PMF (StepOutcome Latent (S.Result o) (Data r_ds)))
      (T_step : SeqOutcome Latent S.Result (Data r_ds) → ℝ≥0∞) (T_rest : ℝ≥0∞),
      (∀ t ∈ ν.support,
        t.data.Bounded w ∧
        (∀ i, P.input i = true → Fits w (encode o i)) ∧
        (P.prepare encode o t.data).Bounded w ∧
        step P.code (P.prepare encode o t.data)
          ((μ_step t).map StepOutcome.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support,
          q.data.Bounded w ∧
          decode o q.data.regs = some q.result ∧
          Modifies (Block.mk base space).footprint t.data.mem q.data.mem) ∧
      ExecStepsBy step P S Latent w base space encode decode ops
        (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest := by
  cases h with
  | cons hs hrem => exact ⟨_, _, _, hs, hrem⟩

private theorem execStepsBy_nil_inv {B : Basis} {r_ds k_init : ℕ}
    {step : Code B r_ds → Data r_ds → PMF (Data r_ds) → ℝ≥0∞ → Prop}
    {P : SubroutineCode B r_ds k_init} {S : Cslib.DataStructure.ObliviousSequenceSpec.{0, 0}}
    {Latent : Type} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T : ℝ≥0∞}
    (h : ExecStepsBy step P S Latent w base space encode decode [] ν ν_final T) :
    ν = ν_final := by
  cases h
  rfl

/-- No `StateTransitionImpl` whose `ExecStepsOfFn` runs all valid `Dynamic.spec U V n` histories
from a single `ν₀` can compile `P.code` to start with `.halt ret` (for any `encode`/`decode`). -/
private theorem not_halt_zero_execStepsOfFn {B : Basis} {U V n r k w base : ℕ}
    {params : Fin k → ℕ} {P : SubroutineCode B r k}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hn : 1 ≤ n)
    (C : StateTransitionImpl P (Dynamic.spec U V n) w base params (Dictionary.empty U))
    (ν₀ : PMF (C.Seed × Data r))
    (hseq : ∀ ops, (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) ops →
      ∃ ν_f T, C.ExecStepsOfFn (Dictionary.empty U) ops ν₀ ν_f T)
    (out ret : Fin r) :
    (P.code.program out)[0]? ≠ some (.halt ret) := by
  intro hp0
  obtain ⟨p₀, hp₀⟩ := ν₀.support_nonempty
  let u₀ : Fin U := ⟨0, hU⟩
  obtain ⟨_, _, hex₀⟩ := hseq [.query u₀] ⟨trivial, trivial⟩
  have hvi : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) [.insert u₀ 0, .query u₀] :=
    ⟨⟨Or.inl (by
        rw [Dictionary.card_dom_empty]
        omega), hV⟩, trivial, trivial⟩
  obtain ⟨_, _, hex₁⟩ := hseq [.insert u₀ 0, .query u₀] hvi
  obtain ⟨_, _, _, hs₀, -⟩ := execStepsOfFn_cons_inv hex₀
  obtain ⟨he₀, hq₀_all⟩ := hs₀ p₀ hp₀
  obtain ⟨q₀, hq₀, hq₀_eq⟩ :=
    (PMF.mem_support_map_iff ..).mp (mem_support_of_execCodeDist_halt0 hp0 he₀)
  obtain ⟨hd₀, -, -⟩ := hq₀_all q₀ hq₀
  obtain ⟨_, _, _, hs₁, hrem⟩ := execStepsOfFn_cons_inv hex₁
  obtain ⟨he₁, -⟩ := hs₁ p₀ hp₀
  obtain ⟨q₁, hq₁, hq₁_eq⟩ :=
    (PMF.mem_support_map_iff ..).mp (mem_support_of_execCodeDist_halt0 hp0 he₁)
  obtain ⟨_, _, _, hs₂, -⟩ := execStepsOfFn_cons_inv hrem
  obtain ⟨he₂, hq₂_all⟩ := hs₂ q₁ ((PMF.mem_support_bind_iff ..).mpr ⟨p₀, hp₀, hq₁⟩)
  obtain ⟨q₂, hq₂, hq₂_eq⟩ :=
    (PMF.mem_support_map_iff ..).mp (mem_support_of_execCodeDist_halt0 hp0 he₂)
  obtain ⟨hd₂, -, -⟩ := hq₂_all q₂ hq₂
  have hnone : C.decode (.query u₀) (P.prepare C.encode (.query u₀) p₀.2).regs = some none := by
    rw [hq₀_eq] at hd₀
    exact hd₀
  have hsome : C.decode (.query u₀) (P.prepare C.encode (.query u₀) p₀.2).regs =
      some (some 0) := by
    rw [← prepare_prepare_regs P C.encode (.insert u₀ 0) (.query u₀) p₀.2]
    rw [hq₂_eq, hq₁_eq] at hd₂
    exact hd₂.trans (congrArg some (Function.update_self u₀ (some 0) (Dictionary.empty U)))
  cases hnone.symm.trans hsome

private theorem mem_support_bind_map {α β γ : Type} {p : PMF α} {f : α → PMF β}
    {g : α → β → γ} {a : α} {b : β} (ha : a ∈ p.support) (hb : b ∈ (f a).support) :
    g a b ∈ (p.bind fun x => (f x).map (g x)).support :=
  (PMF.mem_support_bind_iff ..).mpr ⟨a, ha, (PMF.mem_support_map_iff ..).mpr ⟨b, hb, rfl⟩⟩

/-- No `ObliviousSequenceImpl` for `Dynamic.spec U V n` initialized once via `initClear_exec` can
compile `P.code` to start with `.halt ret` (for any `encode`/`decode`). -/
private theorem not_halt_zero_obliviousImpl {B : Basis} {U V n r k w base : ℕ}
    {params : Fin k → ℕ} {P : SubroutineCode B r k}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hn : 1 ≤ n)
    (C : ObliviousSequenceImpl.{0, 0, 0} P
      ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)) w base params)
    {x : Data r} (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j)
    (out ret : Fin r) :
    (P.code.program out)[0]? ≠ some (.halt ret) := by
  intro hp0
  obtain ⟨ν₀, -, hinv, -⟩ := C.initClear_exec hx hfr hpar
  obtain ⟨t₀, ht₀⟩ := ν₀.support_nonempty
  let s₀ := SeqOutcome.ofLatentState (Result := Dynamic.Op.Result (U := U)) t₀
  have hs₀_mem : s₀ ∈ (ν₀.map SeqOutcome.ofLatentState).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨t₀, ht₀, rfl⟩
  let u₀ : Fin U := ⟨0, hU⟩
  have hv₀ : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) [.query u₀] :=
    ⟨trivial, trivial⟩
  have hv₁ : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) [.insert u₀ 0, .query u₀] :=
    ⟨⟨Or.inl (by
        rw [Dictionary.card_dom_empty]
        omega), hV⟩, trivial, trivial⟩
  obtain ⟨_, _, hex₀, hc₀, -⟩ := C.steps_exec [.query u₀] ν₀
    (((Dynamic.spec U V n).validOpSeq_iff_validHistory _ _).mpr hv₀) hinv
  obtain ⟨_, _, hex₁, hc₁, -⟩ := C.steps_exec [.insert u₀ 0, .query u₀] ν₀
    (((Dynamic.spec U V n).validOpSeq_iff_validHistory _ _).mpr hv₁) hinv
  have htr₀ := ((Dynamic.spec U V n).toObliviousSequenceSpec_contract_iff_of_hasStepFn _ hv₀ _).mp
    hc₀
  have htr₁ := ((Dynamic.spec U V n).toObliviousSequenceSpec_contract_iff_of_hasStepFn _ hv₁ _).mp
    hc₁
  obtain ⟨_, _, _, hs₀, hnil₀⟩ := execStepsBy_cons_inv hex₀
  have hν₀_eq := execStepsBy_nil_inv hnil₀
  rw [← hν₀_eq] at htr₀
  obtain ⟨-, -, -, he₀, hq₀_all⟩ := hs₀ s₀ hs₀_mem
  obtain ⟨q₀, hq₀, hq₀_eq⟩ :=
    (PMF.mem_support_map_iff ..).mp (mem_support_of_execCodeDist_halt0 hp0 he₀)
  obtain ⟨-, hd₀, -⟩ := hq₀_all q₀ hq₀
  have heq₀ := htr₀ _ ((PMF.mem_support_map_iff ..).mpr
    ⟨s₀.appendStep (.query u₀) q₀, mem_support_bind_map hs₀_mem hq₀, rfl⟩)
  have hr₀ : q₀.result = none := eq_of_heq (Sigma.mk.inj (List.cons.inj heq₀).1).2
  obtain ⟨_, _, _, hs₁, hrem⟩ := execStepsBy_cons_inv hex₁
  obtain ⟨-, -, -, he₁, -⟩ := hs₁ s₀ hs₀_mem
  obtain ⟨q₁, hq₁, hq₁_eq⟩ :=
    (PMF.mem_support_map_iff ..).mp (mem_support_of_execCodeDist_halt0 hp0 he₁)
  let s₁ := s₀.appendStep (.insert u₀ 0) q₁
  obtain ⟨_, _, _, hs₂, hnil₂⟩ := execStepsBy_cons_inv hrem
  have hν₂_eq := execStepsBy_nil_inv hnil₂
  rw [← hν₂_eq] at htr₁
  obtain ⟨-, -, -, he₂, hq₂_all⟩ := hs₂ s₁ (mem_support_bind_map hs₀_mem hq₁)
  obtain ⟨q₂, hq₂, hq₂_eq⟩ :=
    (PMF.mem_support_map_iff ..).mp (mem_support_of_execCodeDist_halt0 hp0 he₂)
  obtain ⟨-, hd₂, -⟩ := hq₂_all q₂ hq₂
  have heq₁ := htr₁ _ ((PMF.mem_support_map_iff ..).mpr
    ⟨s₁.appendStep (.query u₀) q₂,
      mem_support_bind_map (mem_support_bind_map hs₀_mem hq₁) hq₂, rfl⟩)
  obtain ⟨-, htl⟩ := List.cons.inj heq₁
  have hr₂ : q₂.result = some 0 :=
    (eq_of_heq (Sigma.mk.inj (List.cons.inj htl).1).2).trans
      (Function.update_self u₀ (some 0) (Dictionary.empty U))
  rw [hq₀_eq, hr₀] at hd₀
  rw [hq₂_eq, hr₂] at hd₂
  have hd₂' : C.decode (.query u₀) (P.prepare C.encode (.query u₀) t₀.data).regs =
      some (some 0) := by
    rw [← prepare_prepare_regs P C.encode (.insert u₀ 0) (.query u₀) t₀.data]
    dsimp only [s₁, SeqOutcome.appendStep] at hd₂
    rw [hq₁_eq] at hd₂
    exact hd₂
  cases hd₀.symm.trans hd₂'

/-! ## Section 3: Sequential Lifecycle, `depth = 2` & `4 ≤ depth` Regimes (Tests 1–3) -/

/-- `depth = 2`, `R = n / log^{0.1} n`, `U = 2 ^ w - 1` (`¬Fits w (U + n)`),
`V ∈ {1, 3, 2 ^ w - 1}`, `base ∈ {0, 2}`: sequential lifecycle on `.exact` and `.standard`,
`space_bits_le`, `total_bits_le_benchmarkBits`, `infoBits ≤ Dynamic.optBits`, `initTime_le`,
`initClearTime_le`, `not_readsWidth_subroutineCode_standard`, `query_worstCase_standard`, and
`.halt`-rejection (including `Code.skip.program r = [.halt r]`). -/
private example :
    let s₀ := thresholdLogN 1 2
    let L := 2 ^ (10 * s₀)
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    let R := 2 ^ (L - s₀)
    ∀ V base, (V = 1 ∨ V = 3 ∨ V = 2 ^ w - 1) → (base = 0 ∨ base = 2) →
      ∃ (h : ValidRegime U V n R 1 1 2 1)
        (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
        (u₀ : Fin U),
        let x₀ : Data rSubconst := ⟨fun _ => base, fun _ => 1⟩
        let C := safeChargeImpl h hU hV hfit
        let Cs := C.toStandard
        let ops := lifecycleOps u₀ V
        let sf := ((Dynamic.spec U V n).run (Dictionary.empty U) ops).1
        let qCost := cQuery * (maxLevelStepCost 1 2 + 1)
        (canonicalSchedule h).depth = 2 ∧ ¬Fits w (U + n) ∧
        infoBits U V n ≤ Dynamic.optBits U V n ∧
        fullSpaceWords h w * w ≤ infoBits U V n + 1800028 * R + 134 * w ∧
        (((fullSpaceWords h w + persCount (subroutineCode h w).input) * w : ℕ) : ℝ) ≤
          benchmarkBits U V n + 1800028 * (R : ℝ) + 135 * (w : ℝ) ∧
        C.initTime ≤ ((cInit * (maxLevelStepCost 1 2 + 1) * n * Nat.logStar n : ℕ) : ℝ≥0∞) ∧
        (obliviousImplStandard h hU hV hfit).initClearTime ≤
          (((cInit + 550) * (maxLevelStepCost 1 2 + 1) * n * Nat.logStar n : ℕ) : ℝ≥0∞) ∧
        ¬(subroutineCode h w).toStandard.initFresh.ReadsWidth ∧
        ¬(subroutineCode h w).toStandard.initClear.ReadsWidth ∧
        ¬(subroutineCode h w).toStandard.code.ReadsWidth ∧
        (∀ r : Fin rSubconst,
          (subroutineCode h w).code.program r ≠ [.halt r] ∧
          (subroutineCode h w).initFresh.program r ≠ [.halt r] ∧
          (Code.skip : Code .exact rSubconst).program r = [.halt r] ∧
          ((subroutineCode h w).code.program r)[0]? ≠ some (.halt r) ∧
          ((subroutineCode h w).toStandard.code.program r)[0]? ≠ some (.halt r)) ∧
        (∃ (ν₀ νe : PMF (C.Seed × Data rSubconst)) (Te : ℝ≥0∞),
          ExecCodeDist w (subroutineCode h w).initFresh x₀ (ν₀.map Prod.snd) C.initTime ∧
          C.ExecStepsOfFn (Dictionary.empty U) ops ν₀ νe Te ∧
          Te ≤ ((cInitPot * n : ℕ) : ℝ≥0∞) + ((ops.map (amortCharge 1 2 n R)).sum : ℝ≥0∞)) ∧
        (∃ (νs νf : PMF (Cs.Seed × Data rSubconst)) (Ts : ℝ≥0∞)
            (pf : Cs.Seed × Data rSubconst) (z : Data rSubconst),
          ExecCodeDist w (subroutineCode h w).toStandard.initFresh x₀ (νs.map Prod.snd)
            Cs.initTime ∧
          Cs.ExecStepsOfFn (Dictionary.empty U) ops νs νf Ts ∧
          Ts ≤ ((cInitPot * n : ℕ) : ℝ≥0∞) + ((ops.map (amortCharge 1 2 n R)).sum : ℝ≥0∞) ∧
          pf ∈ νf.support ∧ Rep h w base pf.1 sf pf.2 ∧
          ExecBounded w (base + fullSpaceWords h w) (subroutineCode h w).toStandard.code
            (Cs.prepare (.query u₀) pf.2) z qCost ∧
          decode (.query u₀) z.regs = some none) := by
  intro s₀ L w U n R V base hVm hbm
  have h2 : 2 ≤ 2 ^ w := Nat.le_self_pow (Nat.succ_ne_zero (2 * L)) 2
  have hV1 : 1 ≤ V := by rcases hVm with rfl | rfl | rfl <;> omega
  obtain ⟨h, hd2, hU, hnf⟩ := exists_validRegime_depth_two_overflow hV1
  have h4 : 4 < 2 ^ w := four_lt_two_pow_of_regime h hU
  have hV : Fits w V := show V < 2 ^ w by rcases hVm with rfl | rfl | rfl <;> omega
  have hb2 : base ≤ 2 := by rcases hbm with rfl | rfl <;> omega
  have hfit := fits_base_le_two h hU hV hb2
  let x₀ : Data rSubconst := ⟨fun _ => base, fun _ => 1⟩
  have hx₀ : x₀.Bounded w :=
    ⟨fun _ => show base < 2 ^ w by omega, fun _ => show 1 < 2 ^ w by omega⟩
  let u₀ : Fin U := ⟨0, show 0 < 2 ^ w - 1 by omega⟩
  have hvh := validHistory_lifecycleOps (n := n) u₀ (Nat.two_pow_pos L) hV1
  obtain ⟨ν₀, hinit, -, hseq⟩ := seq_expected_amortized h hU hV hfit hx₀ rfl
  obtain ⟨νe, Te, hexe, -, -, hce⟩ := hseq (lifecycleOps u₀ V) hvh
  obtain ⟨νs, hinits, -, hseqs⟩ := seq_expected_amortized_standard h hU hV hfit hx₀ rfl
  obtain ⟨νf, Ts, hexs, -, hrepf, hcs⟩ := hseqs (lifecycleOps u₀ V) hvh
  obtain ⟨pf, hpf⟩ := νf.support_nonempty
  let Cs := (safeChargeImpl h hU hV hfit).toStandard
  obtain ⟨z, heqz, hdec, -, -, -⟩ := query_worstCase_standard h hU hV hfit
    (Cs.prepare_rep (hrepf pf hpf) (o := .query u₀) trivial) (Cs.prepare_argMatch (.query u₀) pf.2)
  have hopt : infoBits U V n ≤ Dynamic.optBits U V n := by
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    dsimp only [Dynamic.optBits]
    rw [Nat.pow_add, Nat.mul_comm n, Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
      (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two V) n)
  obtain ⟨hszc, hszf⟩ := subroutineCode_size_pos h w
  obtain ⟨hnr_fr, hnr_cl, hnr_cd⟩ := not_readsWidth_subroutineCode_standard h w
  refine ⟨h, hU, hV, hfit, u₀, hd2, hnf, hopt, space_bits_le h w,
    total_bits_le_benchmarkBits h w, initTime_le h hU hV hfit,
    initClearTime_le h hU hV hfit, hnr_fr, hnr_cl, hnr_cd, fun r => ⟨?_, ?_, rfl, ?_, ?_⟩,
    ⟨ν₀, νe, Te, hinit, hexe, le_self_add.trans hce⟩,
    ⟨νs, νf, Ts, pf, z, hinits, hexs, le_self_add.trans hcs, hpf, hrepf pf hpf, heqz,
      hdec.trans (congrArg some (by
        dsimp only [lifecycleOps]
        simp only [StateTransitionSpec.run_cons, StateTransitionSpec.run_nil,
          Function.update_self]))⟩⟩
  · intro heq
    have hl := congrArg List.length heq
    rw [Code.length_program, List.length_cons, List.length_nil] at hl
    omega
  · intro heq
    have hl := congrArg List.length heq
    rw [Code.length_program, List.length_cons, List.length_nil] at hl
    omega
  · exact not_halt_zero_execStepsOfFn (show 1 ≤ 2 ^ w - 1 by omega) hV1 (Nat.two_pow_pos L)
      (safeChargeImpl h hU hV hfit) ν₀
      (fun ops hv => by
        obtain ⟨ν', T, he, -⟩ := hseq ops hv
        exact ⟨ν', T, he⟩) r r
  · exact not_halt_zero_obliviousImpl (show 1 ≤ 2 ^ w - 1 by omega) hV1 (Nat.two_pow_pos L)
      (obliviousImplStandard h hU hV hfit) hx₀ rfl (fun j => j.elim0) r r

/-- Dirty-memory `obliviousImpl` and `obliviousImplStandard` at `base = 2` on all-`1` memory
(`depth = 2`, `V = 3`): checks `initClear_exec` + `steps_exec` preserving `mem 0 = 1` and
`mem 1 = 1`, exact decoded lifecycle transcripts on both bases, `seq_expected_clear`, and both
access-bounded `HasStepsBy` companions. -/
private example :
    let s₀ := thresholdLogN 1 2
    let L := 2 ^ (10 * s₀)
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    let R := 2 ^ (L - s₀)
    ∃ (h : ValidRegime U 3 n R 1 1 2 1) (hU : Fits w U) (hV : Fits w 3)
      (hfit : Fits w (2 + fullSpaceWords h w)) (u₀ : Fin U),
      let x₀ : Data rSubconst := ⟨fun _ => 2, fun _ => 1⟩
      let S := (Dynamic.spec U 3 n).toObliviousSequenceSpec (Dictionary.empty U)
      let O := obliviousImpl h hU hV hfit
      let Os := obliviousImplStandard h hU hV hfit
      let ops := lifecycleOps u₀ 3
      let expTr : List (Sigma (Dynamic.Op.Result (U := U))) :=
        [⟨.insert u₀ 0, ()⟩, ⟨.query u₀, some 0⟩, ⟨.insert u₀ 2, ()⟩,
          ⟨.delete u₀, ()⟩, ⟨.delete u₀, ()⟩, ⟨.query u₀, none⟩]
      O.HasStepsBy (ExecStepsBy (ExecCodeDistBounded w (2 + fullSpaceWords h w))
        (subroutineCode h w) S O.Latent w 2 O.space O.encode O.decode) ∧
      Os.HasStepsBy (ExecStepsBy (ExecCodeDistBounded w (2 + fullSpaceWords h w))
        (subroutineCode h w).toStandard S Os.Latent w 2 Os.space Os.encode Os.decode) ∧
      (∃ (νc₀ : PMF (LatentState O.Latent (Data rSubconst)))
          (νcf : PMF (SeqOutcome O.Latent S.Result (Data rSubconst))) (Tc : ℝ≥0∞),
        ExecCodeDist w (subroutineCode h w).initClear x₀ (νc₀.map LatentState.data)
          O.initClearTime ∧
        O.Steps ops (νc₀.map SeqOutcome.ofLatentState) νcf Tc ∧
        S.Contract ops (νcf.map SeqOutcome.transcript) ∧
        O.initClearTime + Tc ≤
          O.initClearTime + (O.initPotential : ℝ≥0∞) + (O.totalCharge ops : ℝ≥0∞)) ∧
      (∃ (ν₀ : PMF (LatentState O.Latent (Data rSubconst)))
          (νf : PMF (SeqOutcome O.Latent S.Result (Data rSubconst))) (T : ℝ≥0∞)
          (tf : SeqOutcome O.Latent S.Result (Data rSubconst)),
        ExecCodeDist w (subroutineCode h w).initClear x₀ (ν₀.map LatentState.data)
          O.initClearTime ∧
        O.Steps ops (ν₀.map SeqOutcome.ofLatentState) νf T ∧
        tf ∈ νf.support ∧ tf.data.mem 0 = 1 ∧ tf.data.mem 1 = 1 ∧ tf.transcript = expTr) ∧
      (∃ (νs₀ : PMF (LatentState Os.Latent (Data rSubconst)))
          (νsf : PMF (SeqOutcome Os.Latent S.Result (Data rSubconst))) (Ts : ℝ≥0∞)
          (tfs : SeqOutcome Os.Latent S.Result (Data rSubconst)),
        ExecCodeDist w (subroutineCode h w).toStandard.initClear x₀ (νs₀.map LatentState.data)
          Os.initClearTime ∧
        Os.Steps ops (νs₀.map SeqOutcome.ofLatentState) νsf Ts ∧
        tfs ∈ νsf.support ∧ tfs.data.mem 0 = 1 ∧ tfs.data.mem 1 = 1 ∧ tfs.transcript = expTr) := by
  intro s₀ L w U n R
  obtain ⟨h, -, hU, -⟩ := exists_validRegime_depth_two_overflow (V := 3) (by decide)
  have h4 : 4 < 2 ^ w := four_lt_two_pow_of_regime h hU
  have hV : Fits w 3 := show 3 < 2 ^ w by omega
  have hfit := fits_base_le_two h hU hV (base := 2) le_rfl
  let x₀ : Data rSubconst := ⟨fun _ => 2, fun _ => 1⟩
  have hx₀ : x₀.Bounded w := ⟨fun _ => show 2 < 2 ^ w by omega, fun _ => show 1 < 2 ^ w by omega⟩
  let u₀ : Fin U := ⟨0, show 0 < 2 ^ w - 1 by omega⟩
  have hvh := validHistory_lifecycleOps (n := n) u₀ (Nat.two_pow_pos L) (by decide : 1 ≤ 3)
  have hvseq := ((Dynamic.spec U 3 n).validOpSeq_iff_validHistory _ _).mpr hvh
  let O := obliviousImpl h hU hV hfit
  let Os := obliviousImplStandard h hU hV hfit
  obtain ⟨νc₀, νcf, Tc, hinitc, hexc, -, hconc, hcostc⟩ :=
    O.seq_expected_clear (lifecycleOps u₀ 3) hx₀ rfl (fun j => j.elim0) hvseq
  obtain ⟨ν₀, hinit, hinv, hsup₀⟩ := O.initClear_exec hx₀ rfl (fun j => j.elim0)
  obtain ⟨νf, T, hex, hcon, -⟩ := O.steps_exec (lifecycleOps u₀ 3) ν₀ hvseq hinv
  have hmodf := execSteps_modifies hex fun t ht => by
    obtain ⟨t₀, ht₀, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨-, -, hm⟩ := hsup₀ t₀ ht₀
    exact hm
  obtain ⟨tf, htf⟩ := νf.support_nonempty
  have htr := ((Dynamic.spec U 3 n).toObliviousSequenceSpec_contract_iff_of_hasStepFn _ hvh _).mp
    hcon tf.transcript ((PMF.mem_support_map_iff ..).mpr ⟨tf, htf, rfl⟩)
  obtain ⟨νs₀, hinits, hinvs, hsups₀⟩ := Os.initClear_exec hx₀ rfl (fun j => j.elim0)
  obtain ⟨νsf, Ts, hexs, hcons, -⟩ := Os.steps_exec (lifecycleOps u₀ 3) νs₀ hvseq hinvs
  have hmodsf := execSteps_modifies hexs fun t ht => by
    obtain ⟨t₀, ht₀, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨-, -, hm⟩ := hsups₀ t₀ ht₀
    exact hm
  obtain ⟨tfs, htfs⟩ := νsf.support_nonempty
  have htrs := ((Dynamic.spec U 3 n).toObliviousSequenceSpec_contract_iff_of_hasStepFn _ hvh _).mp
    hcons tfs.transcript ((PMF.mem_support_map_iff ..).mpr ⟨tfs, htfs, rfl⟩)
  have hout (a : ℕ) (ha : a < 2) : a ∉ (Block.mk 2 (fullSpaceWords h w)).footprint := fun hm => by
    have hlo : 2 ≤ a := (Block.mem_footprint.mp hm).1
    omega
  exact ⟨h, hU, hV, hfit, u₀,
    obliviousImpl_hasStepsBy_bounded h hU hV hfit,
    obliviousImplStandard_hasStepsBy_bounded h hU hV hfit,
    ⟨νc₀, νcf, Tc, hinitc, hexc, hconc, hcostc⟩,
    ⟨ν₀, νf, T, tf, hinit, hex, htf, hmodf tf htf 0 (hout 0 (by decide)),
      hmodf tf htf 1 (hout 1 (by decide)), htr.trans (run_lifecycleOps_trace u₀)⟩,
    ⟨νs₀, νsf, Ts, tfs, hinits, hexs, htfs, hmodsf tfs htfs 0 (hout 0 (by decide)),
      hmodsf tfs htfs 1 (hout 1 (by decide)), htrs.trans (run_lifecycleOps_trace u₀)⟩⟩

/-- `4 ≤ depth`, `R = n` (`Nat.log 2 (n / R) = 0`, `w = 2 * L + 1`, `V = 2`) plus zero-update
(`M = 0`) histories `[]` and `[query 0, query 1]` and two deterministic
`query_worstCase_standard` calls with zero initial-potential overhead (Tests 3 & 4). -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1)
      (hU : Fits (2 * L + 1) (2 ^ (2 * L))) (hV : Fits (2 * L + 1) 2)
      (hfit : Fits (2 * L + 1) (0 + fullSpaceWords h (2 * L + 1)))
      (u₀ u₁ : Fin (2 ^ (2 * L))),
      let w := 2 * L + 1
      let n := 2 ^ L
      let x₀ : Data rSubconst := ⟨fun _ => 0, fun _ => 0⟩
      let Cs := (safeChargeImpl h hU hV hfit).toStandard
      let qCost := cQuery * (maxLevelStepCost 1 1 + 1)
      4 ≤ (canonicalSchedule h).depth ∧
      Nat.log 2 (n / n) = 0 ∧
      persCount (subroutineCode h w).toStandard.input = 1 ∧
      u₀ ≠ u₁ ∧
      ∃ (ν₀ νe νq νl : PMF (Cs.Seed × Data rSubconst)) (T₀ Tq Tl : ℝ≥0∞)
        (p₀ : Cs.Seed × Data rSubconst) (z₁ z₂ : Data rSubconst),
        ExecCodeDist w (subroutineCode h w).toStandard.initFresh x₀ (ν₀.map Prod.snd) Cs.initTime ∧
        Cs.ExecStepsOfFn (Dictionary.empty (2 ^ (2 * L))) [] ν₀ νe T₀ ∧
        T₀ ≤ ((cInitPot * n : ℕ) : ℝ≥0∞) ∧
        Cs.ExecStepsOfFn (Dictionary.empty (2 ^ (2 * L))) [.query u₀, .query u₁] ν₀ νq Tq ∧
        Tq ≤ ((cInitPot * n : ℕ) : ℝ≥0∞) + ((2 * qCost : ℕ) : ℝ≥0∞) ∧
        Cs.ExecStepsOfFn (Dictionary.empty (2 ^ (2 * L))) (lifecycleOps u₀ 2) ν₀ νl Tl ∧
        Tl ≤ ((cInitPot * n : ℕ) : ℝ≥0∞) +
          (((lifecycleOps u₀ 2).map (amortCharge 1 1 n n)).sum : ℝ≥0∞) ∧
        p₀ ∈ ν₀.support ∧
        ExecBounded w (0 + fullSpaceWords h w) (subroutineCode h w).toStandard.code
          (Cs.prepare (.query u₀) p₀.2) z₁ qCost ∧
        decode (.query u₀) z₁.regs = some none ∧
        ExecBounded w (0 + fullSpaceWords h w) (subroutineCode h w).toStandard.code
          (Cs.prepare (.query u₁) z₁) z₂ qCost ∧
        decode (.query u₁) z₂.regs = some none ∧
        potential h w 0 z₂ = potential h w 0 z₁ ∧
        qCost + qCost = 2 * qCost := by
  obtain ⟨L, h, hL1, hd4⟩ := exists_validRegime_four_le_depth
  let w := 2 * L + 1
  have hU : Fits w (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self (2 * L))
  have h4 : 4 < 2 ^ w := four_lt_two_pow_of_regime h hU
  have hV : Fits w 2 := show 2 < 2 ^ w by omega
  have hfit := fits_base_le_two h hU hV (base := 0) (Nat.zero_le 2)
  let x₀ : Data rSubconst := ⟨fun _ => 0, fun _ => 0⟩
  have hx₀ : x₀.Bounded w := ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩
  have hU2 : 2 ≤ 2 ^ (2 * L) := Nat.le_self_pow (by omega) 2
  let u₀ : Fin (2 ^ (2 * L)) := ⟨0, by omega⟩
  let u₁ : Fin (2 ^ (2 * L)) := ⟨1, by omega⟩
  obtain ⟨ν₀, hinit, hsup₀, hseq⟩ := seq_expected_amortized_standard h hU hV hfit hx₀ rfl
  obtain ⟨νe, T₀, hexe, -, -, hc₀⟩ := hseq [] trivial
  obtain ⟨νq, Tq, hexq, -, -, hcq⟩ := hseq [.query u₀, .query u₁] ⟨trivial, trivial, trivial⟩
  obtain ⟨νl, Tl, hexl, -, -, hcl⟩ := hseq (lifecycleOps u₀ 2)
    (validHistory_lifecycleOps u₀ (Nat.two_pow_pos L) (by decide : 1 ≤ 2))
  obtain ⟨p₀, hp₀⟩ := ν₀.support_nonempty
  obtain ⟨-, hrep₀, -, -⟩ := hsup₀ p₀ hp₀
  let Cs := (safeChargeImpl h hU hV hfit).toStandard
  obtain ⟨z₁, he₁, hd₁, hrep₁, -, -⟩ := query_worstCase_standard h hU hV hfit
    (Cs.prepare_rep hrep₀ (o := .query u₀) trivial) (Cs.prepare_argMatch (.query u₀) p₀.2)
  obtain ⟨z₂, he₂, hd₂, -, hpot₂, -⟩ := query_worstCase_standard h hU hV hfit
    (Cs.prepare_rep hrep₁ (o := .query u₁) trivial) (Cs.prepare_argMatch (.query u₁) z₁)
  have hlg : Nat.log 2 (2 ^ L / 2 ^ L) = 0 := by
    rw [Nat.div_self (Nat.two_pow_pos L)]
    exact Nat.log_of_lt Nat.one_lt_two
  have hT₀ : T₀ ≤ ((cInitPot * 2 ^ L : ℕ) : ℝ≥0∞) := by
    refine (le_self_add.trans hc₀).trans_eq ?_
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, add_zero]
  have hTq : Tq ≤ ((cInitPot * 2 ^ L : ℕ) : ℝ≥0∞) +
      ((2 * (cQuery * (maxLevelStepCost 1 1 + 1)) : ℕ) : ℝ≥0∞) := by
    refine (le_self_add.trans hcq).trans_eq ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, amortCharge, Nat.add_zero]
    exact congrArg (_ + ·) (congrArg Nat.cast (by ring))
  exact ⟨L, h, hU, hV, hfit, u₀, u₁, hd4, hlg, persCount_subroutineCode h w,
    Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide),
    ν₀, νe, νq, νl, T₀, Tq, Tl, p₀, z₁, z₂, hinit, hexe, hT₀, hexq, hTq,
    hexl, le_self_add.trans hcl, hp₀, he₁, hd₁, he₂, hd₂, hpot₂, by ring⟩

/-! ## Section 4: Full Capacity `sentCount = 0` and Negative Boundaries (Tests 5 & 7) -/

private def fillOps {U : ℕ} : (k : ℕ) → k ≤ U → List (Dynamic.Op U)
  | 0, _ => []
  | k + 1, hk => fillOps k (Nat.le_of_succ_le hk) ++ [.insert ⟨k, hk⟩ 0]

private theorem fillOps_spec {U V n : ℕ} (hV : 1 ≤ V) :
    ∀ (k : ℕ) (hkU : k ≤ U), k ≤ n →
      let s := ((Dynamic.spec U V n).run (Dictionary.empty U) (fillOps k hkU)).1
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) (fillOps k hkU) ∧
      (Dictionary.dom s).card = k ∧
      (∀ j : Fin U, j.val < k → s j = some 0) ∧
      (∀ j : Fin U, k ≤ j.val → s j = none)
  | 0, _, _ => ⟨trivial, Dictionary.card_dom_empty U,
      fun _ hj => (Nat.not_lt_zero _ hj).elim, fun _ _ => rfl⟩
  | k + 1, hkU, hkn => by
    obtain ⟨hvh, hcard, hlt, hge⟩ :=
      fillOps_spec hV k (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkn)
    let uk : Fin U := ⟨k, hkU⟩
    let sk := ((Dynamic.spec U V n).run (Dictionary.empty U) (fillOps k (Nat.le_of_succ_le hkU))).1
    have hcard' : (Dictionary.dom sk).card = k := hcard
    have hrun : ((Dynamic.spec U V n).run (Dictionary.empty U) (fillOps (k + 1) hkU)).1 =
        Function.update sk uk (some 0) :=
      congrArg Prod.fst ((Dynamic.spec U V n).run_append (Dictionary.empty U) _ [.insert uk 0])
    dsimp only
    rw [hrun]
    refine ⟨((Dynamic.spec U V n).validHistory_append _ _ _).mpr
        ⟨hvh, ⟨Or.inl (show (Dictionary.dom sk).card < n by omega), hV⟩, trivial⟩,
      (Dictionary.card_dom_insert_eq_of_eq_none (hge uk le_rfl) 0).trans (congrArg (· + 1) hcard'),
      fun j hj => ?_, fun j hj => ?_⟩
    · by_cases hje : j.val = k
      · rw [show j = uk from Fin.ext hje, Function.update_self]
      · rw [Function.update_of_ne (Fin.ne_of_val_ne hje)]
        exact hlt j (by omega)
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (show j.val ≠ k by omega))]
      exact hge j (by omega)

/-- Full-capacity `sentCount = 0` on `Basis.standard` (`depth = 2`, `V = 3`): inserts `0 .. n - 1`
(reaching `n - (dom s).card = 0`), then runs `query 0`, overwrite `insert 0 2`, `delete 0`, and
`query 0` via `seq_expected_amortized_standard` and checks `query_worstCase_standard`. -/
private example :
    let s₀ := thresholdLogN 1 2
    let L := 2 ^ (10 * s₀)
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    let R := 2 ^ (L - s₀)
    ∃ (h : ValidRegime U 3 n R 1 1 2 1) (hU : Fits w U) (hV : Fits w 3)
      (hfit : Fits w (0 + fullSpaceWords h w)) (hnU : n ≤ U) (u₀ : Fin U),
      let x₀ : Data rSubconst := ⟨fun _ => 0, fun _ => 0⟩
      let Cs := (safeChargeImpl h hU hV hfit).toStandard
      let tail : List (Dynamic.Op U) := [.query u₀, .insert u₀ 2, .delete u₀, .query u₀]
      let sn := ((Dynamic.spec U 3 n).run (Dictionary.empty U) (fillOps n hnU)).1
      let sf := ((Dynamic.spec U 3 n).run (Dictionary.empty U) (fillOps n hnU ++ tail)).1
      n - (Dictionary.dom sn).card = 0 ∧
      (Dictionary.dom sf).card = n - 1 ∧
      ∃ (ν₀ νn νf : PMF (Cs.Seed × Data rSubconst)) (Tn Tf : ℝ≥0∞)
        (pf : Cs.Seed × Data rSubconst) (zf : Data rSubconst),
        ExecCodeDist w (subroutineCode h w).toStandard.initFresh x₀ (ν₀.map Prod.snd) Cs.initTime ∧
        Cs.ExecStepsOfFn (Dictionary.empty U) (fillOps n hnU) ν₀ νn Tn ∧
        (∀ p ∈ νn.support, Rep h w 0 p.1 sn p.2) ∧
        Cs.ExecStepsOfFn (Dictionary.empty U) (fillOps n hnU ++ tail) ν₀ νf Tf ∧
        pf ∈ νf.support ∧ Rep h w 0 pf.1 sf pf.2 ∧
        ExecBounded w (0 + fullSpaceWords h w) (subroutineCode h w).toStandard.code
          (Cs.prepare (.query u₀) pf.2) zf (cQuery * (maxLevelStepCost 1 2 + 1)) ∧
        decode (.query u₀) zf.regs = some none := by
  intro s₀ L w U n R
  obtain ⟨h, -, hU, -⟩ := exists_validRegime_depth_two_overflow (V := 3) (by decide)
  have h4 : 4 < 2 ^ w := four_lt_two_pow_of_regime h hU
  have hV : Fits w 3 := show 3 < 2 ^ w by omega
  have hfit := fits_base_le_two h hU hV (base := 0) (Nat.zero_le 2)
  have hnU : n ≤ U := by
    have h2n : 2 * n ≤ U := h.two_mul_n_le_univ
    omega
  let u₀ : Fin U := ⟨0, show 0 < 2 ^ w - 1 by omega⟩
  obtain ⟨hvh_n, hcn, hltn, -⟩ := fillOps_spec (V := 3) (n := n) (by decide) n hnU le_rfl
  let sn := ((Dynamic.spec U 3 n).run (Dictionary.empty U) (fillOps n hnU)).1
  have hcn' : (Dictionary.dom sn).card = n := hcn
  have hs0 : sn u₀ = some 0 := hltn u₀ (Nat.two_pow_pos L)
  let tail : List (Dynamic.Op U) := [.query u₀, .insert u₀ 2, .delete u₀, .query u₀]
  have hvh_all : (Dynamic.spec U 3 n).ValidHistory (Dictionary.empty U) (fillOps n hnU ++ tail) :=
    ((Dynamic.spec U 3 n).validHistory_append _ _ _).mpr
      ⟨hvh_n, trivial, ⟨Or.inr (congrArg Option.isSome hs0), by decide⟩, trivial, trivial, trivial⟩
  let x₀ : Data rSubconst := ⟨fun _ => 0, fun _ => 0⟩
  have hx₀ : x₀.Bounded w := ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩
  obtain ⟨ν₀, hinit, -, hseq⟩ := seq_expected_amortized_standard h hU hV hfit hx₀ rfl
  obtain ⟨νn, Tn, hexn, -, hrepn, -⟩ := hseq (fillOps n hnU) hvh_n
  obtain ⟨νf, Tf, hexf, -, hrepf, -⟩ := hseq (fillOps n hnU ++ tail) hvh_all
  obtain ⟨pf, hpf⟩ := νf.support_nonempty
  let Cs := (safeChargeImpl h hU hV hfit).toStandard
  obtain ⟨zf, heq, hdec, -, -, -⟩ := query_worstCase_standard h hU hV hfit
    (Cs.prepare_rep (hrepf pf hpf) (o := .query u₀) trivial) (Cs.prepare_argMatch (.query u₀) pf.2)
  let sf := ((Dynamic.spec U 3 n).run (Dictionary.empty U) (fillOps n hnU ++ tail)).1
  have hsf : sf = Function.update (Function.update sn u₀ (some 2)) u₀ none :=
    congrArg Prod.fst ((Dynamic.spec U 3 n).run_append (Dictionary.empty U) (fillOps n hnU) tail)
  have hcf : (Dictionary.dom sf).card = n - 1 := by
    rw [hsf, Dynamic.card_dom_delete_eq_of_isSome (s := Function.update sn u₀ (some 2)) (u := u₀)
      (congrArg Option.isSome (Function.update_self u₀ (some 2) sn)),
      Dictionary.card_dom_insert_eq_of_isSome (congrArg Option.isSome hs0), hcn']
  have hdec' : decode (.query u₀) zf.regs = some none := by
    refine hdec.trans (congrArg some ?_)
    change sf u₀ = none
    rw [hsf, Function.update_self]
  exact ⟨h, hU, hV, hfit, hnU, u₀, show n - (Dictionary.dom sn).card = 0 by omega, hcf,
    ν₀, νn, νf, Tn, Tf, pf, zf, hinit, hexn, hrepn, hexf, hpf, hrepf pf hpf, heq, hdec'⟩

/-- Negative `Fits` and `ValidRegime` guards, plus the `w = 0` space boundary and `R = 0`
totalized `amortCharge` boundary (Test 7). -/
theorem test_negative_and_degenerate_boundaries :
    (∀ w : ℕ, ¬Fits w (2 ^ w)) ∧
    (∀ U V n p_min q_min p_max q_max : ℕ, ¬ValidRegime U V n 0 p_min q_min p_max q_max) ∧
    (∀ U n R p_min q_min p_max q_max : ℕ, ¬ValidRegime U 0 n R p_min q_min p_max q_max) ∧
    (∀ U V n p_min q_min p_max q_max : ℕ, ¬ValidRegime U V n (n + 1) p_min q_min p_max q_max) ∧
    (∀ q_min p_max n : ℕ, ∀ u : Fin 1,
      amortCharge q_min p_max n 0 (.insert u 0) =
        cUpd * (maxLevelStepCost q_min p_max + 1) * Nat.logStar n) ∧
    (∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      ¬Fits (2 * L + 1) ((2 ^ (2 * L + 1) - 1) + fullSpaceWords h (2 * L + 1)) ∧
      fullSpaceWords h 0 * 0 ≤ infoBits (2 ^ (2 * L)) 2 (2 ^ L) + 1800028 * 2 ^ L + 134 * 0 ∧
      (((fullSpaceWords h 0 + persCount (subroutineCode h 0).input) * 0 : ℕ) : ℝ) ≤
        benchmarkBits (2 ^ (2 * L)) 2 (2 ^ L) + 1800028 * ((2 ^ L : ℕ) : ℝ) +
          135 * ((0 : ℕ) : ℝ)) := by
  refine ⟨fun w => Nat.lt_irrefl (2 ^ w),
    fun _ _ _ _ _ _ _ h => Nat.not_succ_le_zero 0 h.redundancy_pos,
    fun _ _ _ _ _ _ _ h => Nat.not_succ_le_zero 0 h.val_pos,
    fun _ _ n _ _ _ _ h => Nat.not_succ_le_self n h.redundancy_le,
    fun qm pm n _ =>
      congrArg (fun t => cUpd * (maxLevelStepCost qm pm + 1) * t)
        ((congrArg (fun k => Nat.logStar n + Nat.log 2 k) (Nat.div_zero n)).trans
          ((congrArg (Nat.logStar n + ·) (Nat.log_zero_right 2)).trans
            (Nat.add_zero (Nat.logStar n)))),
    ?_⟩
  obtain ⟨L, h, -, -⟩ := exists_validRegime_four_le_depth
  have h6 := packOffset_physPrefixLens h (2 * L + 1)
  have hpo : packOffset (physPrefixLens h (2 * L + 1)) 6 ≤ fullSpaceWords h (2 * L + 1) :=
    Nat.le_add_right _ _
  have hpos : 1 ≤ 2 ^ (2 * L + 1) := Nat.two_pow_pos (2 * L + 1)
  exact ⟨L, h, fun hf => by
      have hlt : (2 ^ (2 * L + 1) - 1) + fullSpaceWords h (2 * L + 1) < 2 ^ (2 * L + 1) := hf
      omega,
    space_bits_le h 0, total_bits_le_benchmarkBits h 0⟩

/-! ## Section 5: `LowerBound` Interface Compatibility (Test 8) -/

private theorem sum_amortCharge_le {U : ℕ} (q_min p_max n R : ℕ) (hls : 1 ≤ Nat.logStar n)
    (ops : List (Dynamic.Op U)) :
    (ops.map (amortCharge q_min p_max n R)).sum ≤
      ops.length * ((cQuery + cUpd) * (maxLevelStepCost q_min p_max + 1) *
        (Nat.logStar n + Nat.log 2 (n / R))) := by
  let Mq := maxLevelStepCost q_min p_max + 1
  let lg := Nat.logStar n + Nat.log 2 (n / R)
  have hlg : 0 < lg := Nat.lt_of_lt_of_le hls (Nat.le_add_right _ _)
  induction ops with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (os.length * _)]
    refine Nat.add_le_add ?_ ih
    cases o with
    | query _ =>
      exact (Nat.le_mul_of_pos_right (cQuery * Mq) hlg).trans
        (Nat.mul_le_mul_right lg (Nat.mul_le_mul_right Mq (Nat.le_add_right _ _)))
    | insert _ _ | delete _ =>
      exact Nat.mul_le_mul_right lg (Nat.mul_le_mul_right Mq (Nat.le_add_left _ _))

private theorem lb_width_le_log {U V L : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V)
    (hn2U : (2 ^ L) ^ 2 ≤ U) :
    ((2 * L + 1 : ℕ) : ℝ) ≤ 2 * (Real.logb 2 U + Real.logb 2 V) := by
  have hpow : ((2 ^ (2 * L) : ℕ) : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr (by
    rw [Nat.mul_comm 2 L, Nat.pow_mul]
    exact hn2U)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hpow
  have hlogU := Real.logb_le_logb_of_le one_lt_two (pow_pos two_pos (2 * L)) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul,
    Nat.cast_ofNat] at hlogU
  have hlogV : 0 ≤ Real.logb 2 V := Real.logb_nonneg one_lt_two
    ((Nat.cast_one (R := ℝ)).symm.trans_le (Nat.cast_le.mpr hV))
  have hL1 : (1 : ℝ) ≤ (L : ℝ) :=
    (Nat.cast_one (R := ℝ)).symm.trans_le (Nat.cast_le.mpr hL)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  linarith

private def LbSandwich (c : ℝ) {U V L R p_max : ℕ}
    (h : ValidRegime U V (2 ^ L) R 1 1 p_max 1) : Prop :=
  let n := 2 ^ L
  let w := 2 * L + 1
  let R_lb : ℝ := 1800163 * (R : ℝ)
  ∃ (h2n : 2 * n ≤ U) (μ₀ : PMF (Data rSubconst)),
    let E := ∑' ops, insertQueryDeleteDist U V n h2n h.val_pos ops *
      flatExpectedBodyTime w
        ((subroutineCode h w).code.program (subroutineCode h w).output)
        (subroutineCode h w).input encode μ₀ ops
    ExecCodeDist w (subroutineCode h w).initFresh ⟨fun _ => 0, fun _ => 0⟩ μ₀
      (((3 : ℕ) : ℝ≥0∞) + (setupTimeBound 1 p_max n : ℝ≥0∞)) ∧
    ENNReal.ofReal (c * (n : ℝ) *
        ((Nat.logStar n : ℝ) + max 0 (Real.logb 2 ((n : ℝ) / R_lb)))) ≤ E ∧
    E ≤ ((cInitPot * n + 4 * n * ((cQuery + cUpd) * (maxLevelStepCost 1 p_max + 1) *
      (Nat.logStar n + Nat.log 2 (n / R))) : ℕ) : ℝ≥0∞)

private theorem lb_compat_of_regime :
    ∃ c : ℝ, 0 < c ∧
      ∀ {U V L R p_max : ℕ} (h : ValidRegime U V (2 ^ L) R 1 1 p_max 1),
        Fits (2 * L + 1) U → Fits (2 * L + 1) V → 2 * L + 1 ≤ R → LbSandwich c h := by
  obtain ⟨c, hc, hlb⟩ := expectedFlatTime_ge_iterLogStar_add_log_div.{0}
    (α := 1) (c_R := 1800163) (c_w := 2) 1 zero_lt_one (by norm_num) zero_le_two
  refine ⟨c, hc, fun {U V L R p_max} h hU hV hwR => ?_⟩
  let n := 2 ^ L
  let w := 2 * L + 1
  let R_lb : ℝ := 1800163 * (R : ℝ)
  have hL4 : 4 ≤ L := h.four_le_log.trans_eq (Nat.log_pow Nat.one_lt_two L)
  have hn16 : 16 ≤ n := Nat.pow_le_pow_right Nat.two_pos hL4
  have hn2U : n ^ 2 ≤ U := h.univ_lower.trans_eq (Nat.pow_one U)
  have h4n : 4 * n ≤ U :=
    ((Nat.mul_le_mul_right n (by omega : 4 ≤ n)).trans_eq (sq n).symm).trans hn2U
  have hU_poly : (n : ℝ) ^ (1 + (1 : ℝ)) ≤ (U : ℝ) := by
    rw [one_add_one_eq_two, Real.rpow_two, ← Nat.cast_pow]
    exact Nat.cast_le.mpr hn2U
  have hfit : Fits w (0 + fullSpaceWords h w) := fits_base_le_two h hU hV (Nat.zero_le 2)
  have hw_log : (w : ℝ) ≤ 2 * (Real.logb 2 U + Real.logb 2 V) :=
    lb_width_le_log (by omega) h.val_pos hn2U
  have hspace : (((fullSpaceWords h w + persCount (subroutineCode h w).input) * w : ℕ) : ℝ) ≤
      benchmarkBits U V n + R_lb := by
    have hsp := total_bits_le_benchmarkBits h w
    have hwRr : (w : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hwR
    dsimp only [R_lb, w, n] at hsp hwRr ⊢
    linarith
  have hR_hi : R_lb ≤ 1800163 * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.redundancy_le) (by norm_num)
  let x₀ : Data rSubconst := ⟨fun _ => 0, fun _ => 0⟩
  have hx₀ : x₀.Bounded w := ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩
  obtain ⟨ν₀, hinit, hsup₀, hseq⟩ := seq_expected_amortized h hU hV hfit hx₀ rfl
  let C := safeChargeImpl h hU hV hfit
  have hlo := hlb (R := R_lb) (base := 0) (space := fullSpaceWords h w)
    h.two_le_n h4n hU_poly h.val_pos hR_hi (persCount_subroutineCode h w).le hw_log hspace
    ((subroutineCode h w).code.program (subroutineCode h w).output) encode
    (fun o _ regs => decode o regs) ν₀
    (fun p hp => by
      obtain ⟨-, hr, -, hmod⟩ := hsup₀ p hp
      exact ⟨hr.bounded, fun a ha => hmod a ha⟩)
    (fun ops hops => by
      obtain ⟨νf, T, hex, -, -, hcost⟩ := hseq ops hops.1
      exact ⟨νf, T, ne_top_of_le_ne_top
          (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩)
          (le_self_add.trans hcost),
        StateTransitionImpl.ExecStepsOfFn.toExecFlatProgramOps C hex hops.1⟩)
  have hR1 : (1 : ℝ) ≤ R_lb := by
    have hr1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr h.redundancy_pos
    dsimp only [R_lb]
    linarith
  rw [max_eq_left hR1] at hlo
  refine ⟨h.two_mul_n_le_univ, ν₀.map Prod.snd, hinit, hlo, ?_⟩
  refine PMF.tsum_mul_le_of_support _ fun ops hops => ?_
  have hvh := (validHistory_of_mem_support_insertQueryDeleteDist hops).1
  have hlen := length_of_mem_support_insertQueryDeleteDist hops
  obtain ⟨_, T, hex, -, -, hcost⟩ := hseq ops hvh
  have hflat :=
    (StateTransitionImpl.ExecStepsOfFn.toExecFlatProgramOps C hex hvh).flatExpectedBodyTime_le
  refine hflat.trans ((le_self_add.trans hcost).trans ?_)
  rw [← Nat.cast_add]
  have hls1 : 1 ≤ Nat.logStar n := (by decide : 1 ≤ 3).trans h.three_le_logStar
  exact Nat.cast_le.mpr (Nat.add_le_add_left
    ((sum_amortCharge_le 1 p_max n R hls1 ops).trans_eq (congrArg (· * _) hlen)) _)

/-- Instantiates the uniform `lb_compat_of_regime` constant `c > 0` (keeping the `initFresh`
`ExecCodeDist` link and `flatExpectedBodyTime` middle term in `LbSandwich`) on both
`(depth = 2, V = 3)` and `(4 ≤ depth, R = n)`. -/
private example :
    ∃ c : ℝ, 0 < c ∧
      (∀ {U V L R p_max : ℕ} (h : ValidRegime U V (2 ^ L) R 1 1 p_max 1),
        Fits (2 * L + 1) U → Fits (2 * L + 1) V → 2 * L + 1 ≤ R → LbSandwich c h) ∧
      (let s := thresholdLogN 1 2
       let L := 2 ^ (10 * s)
       let w := 2 * L + 1
       ∃ h : ValidRegime (2 ^ w - 1) 3 (2 ^ L) (2 ^ (L - s)) 1 1 2 1,
         (canonicalSchedule h).depth = 2 ∧ LbSandwich c h) ∧
      (∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
         4 ≤ (canonicalSchedule h).depth ∧ LbSandwich c h) := by
  obtain ⟨c, hc, hcompat⟩ := lb_compat_of_regime
  refine ⟨c, hc, hcompat, ?_, ?_⟩
  · intro s L w
    obtain ⟨h, hd2, hU, -⟩ := exists_validRegime_depth_two_overflow (V := 3) (by decide)
    have h4 : 4 < 2 ^ w := four_lt_two_pow_of_regime h hU
    have hs4 : 4 ≤ s := ValidRegime.four_le_thresholdLogN 1 2
    have h11 : 11 * s + 2 ≤ L := by
      have hsplit : 2 ^ (10 * s) = 2 ^ 4 * 2 ^ (10 * s - 4) := by
        rw [← Nat.pow_add, show 4 + (10 * s - 4) = 10 * s by omega]
      rw [show 2 ^ 4 = 16 by decide] at hsplit
      have hlt : 10 * s - 4 < 2 ^ (10 * s - 4) := Nat.lt_two_pow_self
      dsimp only [L]
      omega
    have hwR : 2 * L + 1 ≤ 2 ^ (L - s) := by
      have hLpos : 1 ≤ L := Nat.two_pow_pos (10 * s)
      have hle4 : 2 * L + 1 ≤ 2 ^ (10 * s + 2) := by
        rw [Nat.pow_add, show 2 ^ 2 = 4 by decide]
        dsimp only [L] at hLpos ⊢
        omega
      exact hle4.trans (Nat.pow_le_pow_right Nat.two_pos (by omega : 10 * s + 2 ≤ L - s))
    exact ⟨h, hd2, hcompat h hU (show 3 < 2 ^ w by omega) hwR⟩
  · obtain ⟨L, h, -, hd4⟩ := exists_validRegime_four_le_depth
    have hL4 : 4 ≤ L := h.four_le_log.trans_eq (Nat.log_pow Nat.one_lt_two L)
    have hU : Fits (2 * L + 1) (2 ^ (2 * L)) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self (2 * L))
    have h4 : 4 < 2 ^ (2 * L + 1) := four_lt_two_pow_of_regime h hU
    have hwR : 2 * L + 1 ≤ 2 ^ L := by
      have hsplit : 2 ^ L = 2 ^ 2 * 2 ^ (L - 2) := by
        rw [← Nat.pow_add, show 2 + (L - 2) = L by omega]
      rw [show 2 ^ 2 = 4 by decide] at hsplit
      have hlt : L - 2 < 2 ^ (L - 2) := Nat.lt_two_pow_self
      omega
    exact ⟨L, h, hd4, hcompat h hU (show 2 < 2 ^ (2 * L + 1) by omega) hwR⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRedundancy

end
