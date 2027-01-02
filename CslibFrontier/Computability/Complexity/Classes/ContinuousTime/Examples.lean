/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0DNF
import CslibFrontier.Computability.Circuit.Boolean.UniformFanIn
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Foundations.Analysis.ODE.AcyclicStability
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Checked continuous-time flows and the `MAX` replicator example

This module exercises the continuous-time model of
`CslibFrontier.Computability.Complexity.Classes.ContinuousTime`
([Ben-Hur, Siegelmann, and Fishman, §§4 and 7][BenHurSiegelmannFishman2002]) in three parts:

1. **Concrete input-reading and encoding-agnostic flows in `CLOGAC0` (and hence `CLOG` and `CP`).**
   The language `firstBitLang := {w : List Bool | w.headD false = true}` is decided by the
   1-dimensional linear relaxation ODE `x'(t) = u(w) - x(t)` starting at `x(0) = 1 / 2`, with
   `u(w) = 1` when `w ∈ firstBitLang` and `u(w) = 0` otherwise. We verify every requirement of
   `ContinuousTimeSystem`: `IsElementaryFamily`, uniform parameter/state/speed/Jacobian-`ℓ₁`,
   spectral, and precision bounds, `LogspaceUniformAC 0` uniformity of the vector field,
   coordinate-indexed parameter extraction, initialization, and quantized threshold decoder
   (`thresholdBits`), ODE uniqueness and full-dimensional exponential attraction on
   `Metric.closedBall (attractor w) 1`, Hurwitz stability of the Jacobian `[-1]` (`τ_ref = 1`),
   and normalized halting time `≤ log 2 ≤ log (|w| + 2)`.

2. **Positive encoding-boundary witnesses and negative anti-fast-clock, uniformity, and precision
   checks.**
   We verify that valid-query agreement in `BitComputableIn` and coordinate-indexed
   `VecBitComputableIn` avoid leaking `Set.range encIn` and variable-length framing complexity
   (`empty_mem_CLOGAC0`, `exists_dspace_not_nc_empty_mem_CLOGAC0`,
   `boolVecToRat_vecBitComputableIn_AC0`), while remaining non-vacuous
   (`not_bitComputableIn_AC0_parity`). We prove syntactic `IsElementaryFamily` rejections
   (multiplying `u - x` by `1 + u²` or by `k + 1`) and semantic `ContinuousTimeSystem` rejections
   blocking auxiliary exponential state clocks, exponential parameter clocks, unbounded attractor
   and transient trajectory Jacobian spectral rates (`no_system_with_unbounded_spectralRate`,
   `no_system_with_unbounded_transient_spectralRate`), gated state-sum / high-gain feedforward
   readout clocks `r' = (∑ x_j) z - r` (via `exists_jacobianL1Bound`, even when all attractor
   eigenvalues equal `-1`), `PARITY` loading in `ac0Discipline` and `nc1Discipline` preprocessing
   (`no_ac0_system_with_parity_init`, `no_nc1_system_with_parity_init`,
   `no_nc1_system_with_parity_params`, `no_nc1_system_with_parity_decode`), coarse precision radii
   `≥ 1 / 2`, vanishing precision radii `≤ 1 / 2 ^ (L + 3)` (via `exists_precisionLowerBound`),
   and vanishing threshold-readout margins (via the uniform readout buffer in `ComputesFun`).

3. **The maximum-finding (`MAX`) replicator flow.**
   For an instance `a : MaxInstance` (a list of `m ≥ 2` positive integers with a unique maximum
   index `a.maxIdx`), we formalize the replicator vector field
   `F_i(x; c) = x_i * (c_i - ∑_j c_j * x_j)` from [BenHurSiegelmannFishman2002]. We prove
   unconditionally for all `MaxInstance`:
   * `isElementaryFamily_maxVectorField` and `hasFormulaDepth_ac0_maxVectorField`;
   * `isIntegralCurveOn_maxFlow` and `attractsExponentiallyOn_maxBasin`: the exact closed-form flow
     `maxFlow` solves the ODE for arbitrary initial states in the full-dimensional basin
     `maxBasin c k` (which contains both `openSimplex m` and an open ball around
     `Pi.single k 1`), establishing forward invariance and exponential attraction unconditionally;
   * `jacobianMatrix_max`, `mem_spectrum_maxJacobian_iff`, `isHurwitz_maxJacobian`, and
     `characteristicTime_maxRefJacobian`: the Jacobian at every attractor `Pi.single k 1` is
     block-triangular with eigenvalues `{c_i - c_k | i ≠ k} ∪ {-c_k}`, hence
     `Cslib.ForMathlib.Matrix.IsHurwitz` on every instance with `τ_ref = 1` at `[1, 2]`;
   * `haltingTime_maxTrajectory_le` and `le_haltingTime_maxTrajectory_unitGap`: the halting time
     into `Metric.closedBall (Pi.single k 1) (1 / 4)` is `≤ log (4 * m)` whenever the gap is `≥ 1`
     and `≥ log (3 * (m - 1))` on unit-gap instances `[1, ..., 1, 2]` (`m ≥ 2`);
   * `boundedMaxIndex_mem_FCLOGAC0`, `boundedMaxZeroLang_mem_CLOGAC0`, `boundedMaxIndex_mem_FCLOG`,
     and `boundedMaxZeroLang_mem_CLOG`: over the fixed-width bounded encoding
     `encFixedBoundedMaxInstance B` (`2 ≤ B`), feeding raw `a.entries` directly into the
     replicator ODE with `LogspaceUniformAC 0` preprocessing (`MaxUniformity`) yields unconditional
     `MAX ∈ FCLOGAC0 ⊆ FCLOG` and `MAX ∈ CLOGAC0 ⊆ CLOG` with zero argmax precomputation;
   * `boundedMaxIndex_mem_FCP`, `boundedMaxZeroLang_mem_CP`, `maxIndex_mem_FCP`, and
     `maxZeroLang_mem_CP`: over the variable-length delimited encodings `encBoundedMaxInstance B`
     and `encMaxInstance`, discharging the `TC⁰ ⊆ NC¹ ⊆ NC` circuit obligations via `MaxUniformity`
     places bounded-entry `MAX` (raw `a.entries`) and arbitrary-bit-width `MAX` (precomputing the
     `{2, 3}` unique-maximum indicator in `cpDiscipline.paramClass = LogspaceUniformNCAll`)
     unconditionally in `FCP` and `CP`.

## Main definitions

* `Cslib.Complexity.ContinuousTime.firstBitLang`: bitstrings whose first bit is `true`.
* `Cslib.Complexity.ContinuousTime.MaxInstance`, `BoundedMaxInstance`: integer `MAX` instances.
* `Cslib.Complexity.ContinuousTime.openSimplex`, `maxVectorField`, `maxFlowDenom`, `maxFlow`,
  `maxBasin`, `maxTrajectory`, `maxJacobian`, `maxRefInstance`, `maxReadout`.

## Main results

* `Cslib.Complexity.ContinuousTime.firstBitLang_mem_CLOGAC0`: `firstBitLang ∈ CLOGAC0 encBits`.
* `Cslib.Complexity.ContinuousTime.empty_mem_CLOGAC0`,
  `exists_dspace_not_nc_empty_mem_CLOGAC0`, `not_bitComputableIn_AC0_parity`,
  `boolVecToRat_vecBitComputableIn_AC0`: encoding-promise and coordinate-indexing boundary checks.
* `Cslib.Complexity.ContinuousTime.not_isElementaryFamily_paramScaledFirstBitField`,
  `not_isElementaryFamily_sizeScaledFirstBitField`, `no_system_with_exp_auxClock`,
  `no_system_with_exp_paramClock`, `no_system_with_unbounded_spectralRate`,
  `no_system_with_unbounded_transient_spectralRate`, `no_system_with_gated_readoutClock`,
  `no_ac0_system_with_parity_init`, `no_nc1_system_with_parity_init`,
  `no_nc1_system_with_parity_params`, `no_nc1_system_with_parity_decode`,
  `no_system_with_unbounded_precision`, `no_system_with_vanishing_precision`,
  `no_system_with_vanishing_precisionMargin`, `no_system_with_vanishing_attractorMargin`: negative
  anti-fast-clock, uniformity, precision, and readout-margin checks.
* `Cslib.Complexity.ContinuousTime.isElementaryFamily_maxVectorField`,
  `hasFormulaDepth_ac0_maxVectorField`, `isIntegralCurveOn_maxFlow`,
  `attractsExponentiallyOn_maxBasin`, `jacobianMatrix_max`, `isHurwitz_maxJacobian`,
  `characteristicTime_maxRefJacobian`, `characteristicTime_maxRefIndicatorJacobian`,
  `haltingTime_maxTrajectory_le`, `le_haltingTime_maxTrajectory_unitGap`,
  `maxReadout_eq_of_mem_closedBall`, `boundedMaxIndex_mem_FCLOGAC0`,
  `boundedMaxZeroLang_mem_CLOGAC0`, `boundedMaxIndex_mem_FCLOG`, `boundedMaxZeroLang_mem_CLOG`,
  `boundedMaxIndex_mem_FCP`, `boundedMaxZeroLang_mem_CP`, `maxIndex_mem_FCP`,
  `maxZeroLang_mem_CP`.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman, *A Theory of Complexity for Continuous Time Systems*,
  §§4 and 7][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 1: `LogspaceUniformAC 0` wrappers for `firstBitLang` and constant maps -/

private def headLut {β : Type} (encOut : β ↪ List Bool) (f : List Bool → β) :
    Option Bool → List Bool
  | none => encOut (f [])
  | some false => encOut (f [false])
  | some true => encOut (f [true])

private def headLutMaxLen {β : Type} (encOut : β ↪ List Bool) (f : List Bool → β) : ℕ :=
  max (headLut encOut f none).length
    (max (headLut encOut f (some false)).length (headLut encOut f (some true)).length)

private theorem encOut_eq_headLut {β : Type} (encOut : β ↪ List Bool) (f : List Bool → β)
    (hdep : ∀ w₁ w₂ : List Bool, w₁.head? = w₂.head? → f w₁ = f w₂) (w : List Bool) :
    encOut (f w) = headLut encOut f w.head? := by
  cases w with
  | nil => rfl
  | cons b bs => cases b <;> exact congrArg encOut (hdep _ _ rfl)

private theorem length_encOut_le_headLutMaxLen {β : Type} (encOut : β ↪ List Bool)
    (f : List Bool → β) (hdep : ∀ w₁ w₂ : List Bool, w₁.head? = w₂.head? → f w₁ = f w₂)
    (w : List Bool) : (encOut (f w)).length ≤ headLutMaxLen encOut f := by
  rw [encOut_eq_headLut encOut f hdep w]
  cases w.head? with
  | none => exact le_max_left _ _
  | some b =>
    cases b with
    | false => exact (le_max_left _ _).trans (le_max_right _ _)
    | true => exact (le_max_right _ _).trans (le_max_right _ _)

private theorem bitComputableIn_AC0_of_head {β : Type} (encOut : β ↪ List Bool)
    (f : List Bool → β) (hdep : ∀ w₁ w₂ : List Bool, w₁.head? = w₂.head? → f w₁ = f w₂) :
    BitComputableIn (LogspaceUniformAC 0) encBits encOut f := by
  let lut := headLut encOut f
  let M := headLutMaxLen encOut f
  have heq := encOut_eq_headLut encOut f hdep
  have hlen := length_encOut_le_headLutMaxLen encOut f hdep
  have hquery (Q : List Bool → ℕ → Bool) (hQ : ∀ l j, Q l j = true → j < l.length) :
      ({w : List Bool | ∃ (x : List Bool) (j : ℕ),
        w = encProd encUnary encBits (j, x) ∧ Q (encOut (f x)) j = true} : Language Bool) ∈
        LogspaceUniformAC 0 := by
    have hlang : ({w : List Bool | ∃ (x : List Bool) (j : ℕ),
        w = encProd encUnary encBits (j, x) ∧ Q (encOut (f x)) j = true} : Language Bool) =
        {w | ∃ (j : Fin M) (x : List Bool),
          w = encProd encUnary encBits (j.val, x) ∧ Q (lut x.head?) j.val = true} := by
      ext w
      refine ⟨fun ⟨x, j, h1, h2⟩ => ⟨⟨j, (hQ _ _ h2).trans_le (hlen x)⟩, x, h1, ?_⟩,
        fun ⟨j, x, h1, h2⟩ => ⟨x, j.val, h1, ?_⟩⟩ <;> simpa [heq x] using h2
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_prefixBits M fun j ob => Q (lut ob) j.val
  refine BitComputableIn.of_exact ⟨fun _ => M, by fun_prop, hlen⟩ ?_ ?_
  · have hbit : outputBitLanguage encBits encOut f =
        {w | ∃ (x : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, x) ∧ (encOut (f x)).getD j false = true} := by
      ext w
      simp only [outputBitLanguage, encBitQuery, List.getD_eq_getElem?_getD,
        Option.getD_eq_iff, Bool.false_eq_true, and_false, or_false]
    rw [hbit]
    exact hquery (fun l j => l.getD j false) fun l j hj => by
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge)] at hj
      cases hj
  · have hlenL : outputLenLanguage encBits encOut f =
        {w | ∃ (x : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, x) ∧ decide (j < (encOut (f x)).length) = true} := by
      ext w
      simp only [outputLenLanguage, encBitQuery, decide_eq_true_eq]
    rw [hlenL]
    exact hquery (fun l j => decide (j < l.length)) fun _ _ h => of_decide_eq_true h

private theorem bitComputableIn_AC0_const {α β : Type} (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (c : β) :
    BitComputableIn (LogspaceUniformAC 0) encIn encOut (fun _ => c) := by
  let w0 := encOut c
  let M := w0.length
  refine ⟨⟨fun _ => M, by fun_prop, fun _ => le_rfl⟩,
    ⟨_, mem_LogspaceUniformAC_zero_prefixBits M (fun j _ => w0.getD j.val false), fun a j => ?_⟩,
    ⟨_, mem_LogspaceUniformAC_zero_prefixBits M (fun _ _ => true), fun a j => ?_⟩⟩
  · constructor
    · rintro ⟨j', x, heq, hbit⟩
      have hq : encProd encUnary encBits (j, encIn a) = encProd encUnary encBits (j'.val, x) := heq
      obtain ⟨rfl, _⟩ := Prod.mk.inj ((encProd encUnary encBits).injective hq)
      simpa [w0, List.getD_eq_getElem?_getD, Option.getD_eq_iff] using hbit
    · intro hget
      have hlt : j < M := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hget
        cases hget
      exact ⟨⟨j, hlt⟩, encIn a, rfl, by simp [w0, List.getD_eq_getElem?_getD, hget]⟩
  · constructor
    · rintro ⟨j', x, heq, _⟩
      have hq : encProd encUnary encBits (j, encIn a) = encProd encUnary encBits (j'.val, x) := heq
      obtain ⟨rfl, _⟩ := Prod.mk.inj ((encProd encUnary encBits).injective hq)
      exact j'.isLt
    · intro hlt
      exact ⟨⟨j, hlt⟩, encIn a, rfl, rfl⟩

private def twoHeadLen (i j : ℕ) (ob : Option Bool) : ℕ :=
  if ob.isSome then 2 * i + 2 * j + 3 else 2 * i + 2 * j + 2

private def twoHeadSign (i j : ℕ) (ob : Option Bool) (r : ℕ) : Bool :=
  if r < 2 * i + 2 * j + 2 then decide (r ≠ 2 * i) && decide (r ≠ 2 * i + 2 * j + 1)
  else ob.getD false

private def twoHeadAct {K M : ℕ} (P : Fin K → Fin M → Option Bool → Bool)
    (p : Fin K × Fin M × Option Bool) (N : ℕ) : Bool :=
  P p.1 p.2.1 p.2.2 &&
    if p.2.2.isSome then decide (2 * p.1.val + 2 * p.2.1.val + 2 < N)
    else decide (N = 2 * p.1.val + 2 * p.2.1.val + 2)

private def twoHeadLits {K M : ℕ} (p : Fin K × Fin M × Option Bool) (N : ℕ) :
    List (Fin N × Bool) :=
  if h : twoHeadLen p.1.val p.2.1.val p.2.2 ≤ N then
    List.ofFn fun r : Fin (twoHeadLen p.1.val p.2.1.val p.2.2) =>
      (⟨r.val, by omega⟩, twoHeadSign p.1.val p.2.1.val p.2.2 r.val)
  else []

private theorem mem_LogspaceUniformAC_zero_twoPrefix_head (K M : ℕ)
    (P : Fin K → Fin M → Option Bool → Bool) :
    ({w : List Bool | ∃ (i : Fin K) (j : Fin M) (u : List Bool),
      w = encVecBitQuery encBits (i.val, j.val, u) ∧ P i j u.head? = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  have hact_le (i : Fin K) (j : Fin M) (ob : Option Bool) (N : ℕ)
      (hc : twoHeadAct P (i, j, ob) N = true) : twoHeadLen i.val j.val ob ≤ N := by
    cases ob <;> simp [twoHeadAct, twoHeadLen] at hc ⊢ <;> omega
  refine mem_LogspaceUniformAC_zero_of_dnf (ι := Fin K × Fin M × Option Bool) _ (twoHeadAct P)
    twoHeadLits (fun ⟨i, j, ob⟩ => computableInLogSpace_fixedDNFClause (twoHeadLen i.val j.val ob)
      (twoHeadAct P (i, j, ob))
      ((ComputableInLogSpace.bool_and (ComputableInLogSpace.const (P i j ob)) (by
        cases ob <;> dsimp [Option.isSome] <;> logspace)).congr_fun fun _ => rfl)
      (fun r => twoHeadSign i.val j.val ob r.val) (twoHeadLits (i, j, ob)) fun N hc => by
        simp [twoHeadLits, hact_le i j ob N hc, Function.comp_def]) fun N x => ?_
  change _ ↔ ∃ (i : Fin K) (j : Fin M) (u : List Bool),
    List.ofFn x = encVecBitQuery encBits (i.val, j.val, u) ∧ P i j u.head? = true
  refine ⟨fun ⟨⟨i, j, ob⟩, hact, hall⟩ => ?_, fun ⟨i, j, u, hxeq, hP⟩ => ?_⟩
  · have hle := hact_le i j ob N hact
    simp only [twoHeadLits, hle, ↓reduceDIte, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff] at hall
    have hpref : ∀ r : Fin N, r.val < 2 * i.val + 2 * j.val + 2 →
        x r = (decide (r.val ≠ 2 * i.val) && decide (r.val ≠ 2 * i.val + 2 * j.val + 1)) := by
      intro r hr
      have hlen : 2 * i.val + 2 * j.val + 2 ≤ twoHeadLen i.val j.val ob := by
        cases ob <;> simp [twoHeadLen]
      simpa [twoHeadSign, hr] using hall ⟨r.val, hr.trans_le hlen⟩
    refine ⟨i, j, (List.ofFn x).drop (2 * i.val + 2 * j.val + 2),
      (ofFn_eq_encVecBitQuery_encBits_iff x i.val j.val _).mpr
        ⟨by cases ob <;> simp [twoHeadLen] at hle <;> omega, hpref, rfl⟩, ?_⟩
    cases ob with
    | none =>
      simp only [twoHeadAct, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hact
      rw [List.head?_drop, List.getElem?_eq_none (by simp [hact.2])]
      exact hact.1
    | some b =>
      simp only [twoHeadAct, Option.isSome_some, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hact
      have hb : x ⟨2 * i.val + 2 * j.val + 2, hact.2⟩ = b := by
        simpa [twoHeadSign, twoHeadLen] using hall ⟨2 * i.val + 2 * j.val + 2, by simp [twoHeadLen]⟩
      rw [List.head?_drop, List.getElem?_ofFn, dite_eq_left hact.2, hb]
      exact hact.1
  · obtain ⟨hlen, hpref, rfl⟩ := (ofFn_eq_encVecBitQuery_encBits_iff x i.val j.val u).mp hxeq
    rw [List.head?_drop, List.getElem?_ofFn] at hP
    by_cases hlt : 2 * i.val + 2 * j.val + 2 < N
    · simp only [hlt, ↓reduceDIte] at hP
      refine ⟨(i, j, some (x ⟨2 * i.val + 2 * j.val + 2, hlt⟩)), by simp [twoHeadAct, hP, hlt], ?_⟩
      simp only [twoHeadLits, twoHeadLen, Option.isSome_some, ↓reduceIte, show
        2 * i.val + 2 * j.val + 3 ≤ N by omega, ↓reduceDIte, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff]
      intro r
      by_cases hr : r.val < 2 * i.val + 2 * j.val + 2
      · simpa [twoHeadSign, hr] using hpref ⟨r.val, by omega⟩ hr
      · simp [twoHeadSign, show r.val = 2 * i.val + 2 * j.val + 2 by omega]
    · simp only [hlt, ↓reduceDIte] at hP
      refine ⟨(i, j, none), by simp [twoHeadAct, hP, show N = 2 * i.val + 2 * j.val + 2 by omega],
        ?_⟩
      simp only [twoHeadLits, twoHeadLen, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hlen,
        ↓reduceDIte, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun r => by simpa [twoHeadSign, r.isLt] using hpref ⟨r.val, by omega⟩ r.isLt

private theorem vecBitComputableIn_AC0_const {α β : Type} (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (v : List β) :
    VecBitComputableIn (LogspaceUniformAC 0) encIn encOut (fun _ => v) := by
  let M := v.foldr (fun x acc => max (encOut x).length acc) 0
  have hM : ∀ i : Fin v.length, (encOut v[i]).length ≤ M := by
    dsimp only [M]
    induction v with
    | nil => exact fun i => i.elim0
    | cons y ys ih =>
      intro i
      cases i using Fin.cases with
      | zero => exact le_max_left _ _
      | succ i => exact (ih i).trans (le_max_right _ _)
  have hvecLen : ({w : List Bool | ∃ (i : Fin v.length) (u : List Bool),
      w = encProd encUnary encBits (i.val, u) ∧ true = true} : Language Bool) ∈
      LogspaceUniformAC 0 := mem_LogspaceUniformAC_zero_prefixBits v.length (fun _ _ => true)
  refine ⟨⟨fun _ => v.length, by fun_prop, fun _ => le_rfl⟩,
    ⟨fun _ => M, by fun_prop, fun _ i => hM i⟩,
    ⟨_, hvecLen, fun a i => ⟨fun ⟨i', u, heq, _⟩ => by
      have hq : encProd encUnary encBits (i, encIn a) = encProd encUnary encBits (i'.val, u) := heq
      obtain ⟨rfl, _⟩ := Prod.mk.inj ((encProd encUnary encBits).injective hq)
      exact i'.isLt, fun hi => ⟨⟨i, hi⟩, encIn a, rfl, rfl⟩⟩⟩,
    ⟨_, mem_LogspaceUniformAC_zero_twoPrefix_head v.length M
      (fun i j _ => (encOut v[i]).getD j.val false), fun a i j => ?_⟩,
    ⟨_, mem_LogspaceUniformAC_zero_twoPrefix_head v.length M
      (fun i j _ => decide (j.val < (encOut v[i]).length)), fun a i j => ?_⟩⟩
  · constructor
    · rintro ⟨i', j', u, heq, hbit⟩
      have hq : encVecBitQuery encBits (i, j, encIn a) =
          encVecBitQuery encBits (i'.val, j'.val, u) := heq
      obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj ((encVecBitQuery encBits).injective hq)
      exact ⟨i'.isLt, by simpa [List.getD_eq_getElem?_getD, Option.getD_eq_iff] using hbit⟩
    · rintro ⟨hi, hbit⟩
      have hj : j < M := by
        have hlt : j < (encOut v[i]).length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hbit
          cases hbit
        exact hlt.trans_le (hM ⟨i, hi⟩)
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, encIn a, rfl, by simp [List.getD_eq_getElem?_getD, hbit]⟩
  · constructor
    · rintro ⟨i', j', u, heq, hlt⟩
      have hq : encVecBitQuery encBits (i, j, encIn a) =
          encVecBitQuery encBits (i'.val, j'.val, u) := heq
      obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj ((encVecBitQuery encBits).injective hq)
      exact ⟨i'.isLt, of_decide_eq_true hlt⟩
    · rintro ⟨hi, hlt⟩
      exact ⟨⟨i, hi⟩, ⟨j, hlt.trans_le (hM ⟨i, hi⟩)⟩, encIn a, rfl, decide_eq_true hlt⟩

private theorem vecBitComputableIn_AC0_singleton_of_head {β : Type} (encOut : β ↪ List Bool)
    (f : List Bool → β) (hdep : ∀ w₁ w₂ : List Bool, w₁.head? = w₂.head? → f w₁ = f w₂) :
    VecBitComputableIn (LogspaceUniformAC 0) encBits encOut (fun w => [f w]) := by
  let lut := headLut encOut f
  let M := headLutMaxLen encOut f
  have heq : ∀ w, encOut (f w) = lut w.head? := encOut_eq_headLut encOut f hdep
  have hlen : ∀ w, (encOut (f w)).length ≤ M := length_encOut_le_headLutMaxLen encOut f hdep
  refine ⟨⟨fun _ => 1, by fun_prop, fun _ => le_rfl⟩,
    ⟨fun _ => M, by fun_prop, fun w i => (Fin.fin_one_eq_zero i) ▸ hlen w⟩,
    ⟨_, mem_LogspaceUniformAC_zero_prefixBits 1 (fun _ _ => true), fun w i =>
      ⟨fun ⟨i', u, h, _⟩ => by
        obtain ⟨rfl, _⟩ := Prod.mk.inj ((encProd encUnary encBits).injective h)
        exact i'.isLt, fun hi => ⟨⟨i, hi⟩, w, rfl, rfl⟩⟩⟩,
    ⟨_, mem_LogspaceUniformAC_zero_twoPrefix_head 1 M (fun _ j ob => (lut ob).getD j.val false),
      fun w i j => ?_⟩,
    ⟨_, mem_LogspaceUniformAC_zero_twoPrefix_head 1 M
      (fun _ j ob => decide (j.val < (lut ob).length)), fun w i j => ?_⟩⟩
  · refine ⟨fun ⟨i', j', u, h, hbit⟩ => ?_, fun ⟨hi, hbit⟩ => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj ((encVecBitQuery encBits).injective h)
      refine ⟨i'.isLt, ?_⟩
      simp only [Fin.fin_one_eq_zero i', Fin.val_zero, List.getElem_cons_zero, heq]
      simpa [List.getD_eq_getElem?_getD, Option.getD_eq_iff] using hbit
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
      simp only [List.getElem_cons_zero] at hbit
      have hj : j < M := by
        have hlt : j < (encOut (f w)).length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hbit
          cases hbit
        exact hlt.trans_le (hlen w)
      exact ⟨0, ⟨j, hj⟩, w, rfl, by simp [← heq w, List.getD_eq_getElem?_getD, hbit]⟩
  · refine ⟨fun ⟨i', j', u, h, hlt⟩ => ?_, fun ⟨hi, hlt⟩ => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj ((encVecBitQuery encBits).injective h)
      refine ⟨i'.isLt, ?_⟩
      simp only [Fin.fin_one_eq_zero i', Fin.val_zero, List.getElem_cons_zero, heq]
      exact of_decide_eq_true hlt
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
      simp only [List.getElem_cons_zero] at hlt
      exact ⟨0, ⟨j, hlt.trans_le (hlen w)⟩, w, rfl, by simp [← heq w, hlt]⟩

/-! ### Part 2: Concrete simple analytic flow (`firstBitLang ∈ CLOGAC0`) -/

/-- Non-trivial input-reading decision problem: bitstrings whose first bit is `true`. -/
@[expose] def firstBitLang : Set (List Bool) :=
  {w | w.headD false = true}

private def firstBitField (_k : ℕ) : VectorFieldFormula 1 1 :=
  fun _ => VectorFieldExpr.sub (.param 0) (.var 0)

private theorem evalField_firstBitField (k : ℕ) (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) :
    evalField (firstBitField k) u x 0 = (u 0 : ℝ) - x 0 := by
  simp [evalField, firstBitField, VectorFieldExpr.eval]

private theorem isElementaryFamily_firstBitField : IsElementaryFamily firstBitField where
  exists_constSet := ⟨∅, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp [firstBitField, VectorFieldExpr.consts]⟩
  exists_degBound := ⟨1, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp only [firstBitField, VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial]
    total_degree⟩
  exists_coeffBound := ⟨1, by norm_num, fun _ i m => by
    rw [Fin.fin_one_eq_zero i]
    simp only [firstBitField, VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial]
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    split_ifs <;> norm_num⟩
  noParamMul _ i := by
    rw [Fin.fin_one_eq_zero i]
    simpa [firstBitField, VectorFieldExpr.toMvPolynomial] using
      noParamMultiplier_param_sub_var (0 : Fin 1) (0 : Fin 1)

private def firstBitParams (w : List Bool) : Fin 1 → ℚ :=
  fun _ => if w.headD false then 1 else 0

private def firstBitInit (_w : List Bool) : Fin 1 → ℚ :=
  fun _ => 1 / 2

private def firstBitAttractor (w : List Bool) : Fin 1 → ℝ :=
  fun _ => (firstBitParams w 0 : ℝ)

private noncomputable def linearRelax (u : Fin 1 → ℚ) (x₀ : Fin 1 → ℝ) (t : ℝ) : Fin 1 → ℝ :=
  fun _ => (u 0 : ℝ) + (x₀ 0 - (u 0 : ℝ)) * Real.exp (-t)

private theorem isIntegralCurveOn_linearRelax (k : ℕ) (u : Fin 1 → ℚ) (x₀ : Fin 1 → ℝ) :
    IsIntegralCurveOn (linearRelax u x₀) (fun _ => evalField (firstBitField k) u) (Set.Ici 0) := by
  intro t _
  refine (hasDerivAt_pi.mpr fun i => ?_).hasDerivWithinAt
  dsimp only
  rw [Fin.fin_one_eq_zero i, evalField_firstBitField]
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa only [Function.comp_def, mul_neg_one] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  exact ((hexp.const_mul (x₀ 0 - (u 0 : ℝ))).const_add (u 0 : ℝ)).congr_deriv
    (by simp only [linearRelax]; ring)

private theorem attracts_firstBit (w : List Bool) :
    AttractsExponentiallyOn (evalField (firstBitField 1) (firstBitParams w))
      (Metric.closedBall (firstBitAttractor w) 1) (firstBitAttractor w) where
  region_mem_nhds := Metric.closedBall_mem_nhds _ zero_lt_one
  fixedPoint := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [evalField_firstBitField, firstBitAttractor]
  forwardInvariant x₀ hx₀ := by
    have hzero : linearRelax (firstBitParams w) x₀ 0 = x₀ := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [linearRelax]
    have hsol := isIntegralCurveOn_linearRelax 1 (firstBitParams w) x₀
    refine ⟨linearRelax (firstBitParams w) x₀, hzero, hsol, fun t ht => ?_, fun _ h0 hη =>
      eqOn_Ici_of_contDiff (contDiff_evalField (firstBitField 1) (firstBitParams w))
        hη hsol (h0.trans hzero.symm)⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₀ ⊢
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have hinit : |x₀ 0 - (firstBitParams w 0 : ℝ)| ≤ 1 := by
      simpa [firstBitAttractor] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hx₀ 0
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [Pi.sub_apply, linearRelax, firstBitAttractor, add_sub_cancel_left,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    nlinarith [Real.exp_pos (-t)]
  exponential x₀ _ γ h0 hγ := by
    refine ⟨|x₀ 0 - (firstBitParams w 0 : ℝ)|, 1, abs_nonneg _, zero_lt_one, fun t ht => ?_⟩
    have heq := eqOn_Ici_of_contDiff (contDiff_evalField (firstBitField 1) (firstBitParams w))
      hγ (isIntegralCurveOn_linearRelax 1 (firstBitParams w) x₀)
      (by ext i; rw [Fin.fin_one_eq_zero i]; simp [h0, linearRelax]) ht
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    intro i
    rw [Fin.fin_one_eq_zero i, heq]
    simp only [Pi.sub_apply, linearRelax, firstBitAttractor, add_sub_cancel_left,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t)), neg_one_mul, le_refl]

private theorem jacobianMatrix_firstBitField (k : ℕ) (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) :
    jacobianMatrix (evalField (firstBitField k) u) x =
      Matrix.diagonal (fun _ : Fin 1 => (-1 : ℝ)) := by
  let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => -(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))
  have hfd : HasFDerivAt (evalField (firstBitField k) u) L x := by
    rw [hasFDerivAt_pi]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have hfn : (fun y : Fin 1 → ℝ => evalField (firstBitField k) u y 0) =
        fun y => (u 0 : ℝ) - y 0 := funext fun y => evalField_firstBitField k u y
    rw [hfn]
    exact ((hasFDerivAt_const (u 0 : ℝ) x).sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt
      ).congr_fderiv (by simp)
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, jacobianMatrix_apply, hfd.fderiv]
  simp [L]

private theorem firstBitField_formula_depth :
    ac0Discipline.HasFormulaDepth firstBitField :=
  ⟨2, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp [ac0Discipline, firstBitField, VectorFieldExpr.sub, VectorFieldExpr.depth]⟩

private theorem firstBitField_jacobianL1Bound (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) (j : Fin 1) :
    ∑ i : Fin 1, |jacobianMatrix (evalField (firstBitField 1) u) x i j| ≤ 1 := by
  rw [Fin.fin_one_eq_zero j, Fin.sum_univ_one, jacobianMatrix_firstBitField]
  simp

private theorem firstBitField_attractor_hurwitz (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) :
    Cslib.ForMathlib.Matrix.IsHurwitz (jacobianMatrix (evalField (firstBitField 1) u) x) := by
  rw [jacobianMatrix_firstBitField]
  exact isHurwitz_diagonal fun _ => by norm_num

private theorem firstBitField_spectralBound (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((jacobianMatrix (evalField (firstBitField 1) u) x).map
      (algebraMap ℝ ℂ))) : ‖μ‖ ≤ 1 := by
  rw [jacobianMatrix_firstBitField, mem_spectrum_diagonal_iff] at hμ
  rcases hμ with ⟨_, rfl⟩
  simp

private theorem vecBitComputableIn_AC0_const_singleton {α : Type} (encIn : α ↪ List Bool) (q : ℚ) :
    VecBitComputableIn (LogspaceUniformAC 0) encIn encRat
      (fun _ : α => List.ofFn (fun _ : Fin 1 => q)) := by
  convert vecBitComputableIn_AC0_const encIn encRat [q] using 1
  funext _
  simp

private theorem firstBitSystem_params_uniform :
    VecBitComputableIn ac0Discipline.paramClass encBits encRat
      (fun w => List.ofFn (firstBitParams w)) := by
  change VecBitComputableIn (LogspaceUniformAC 0) encBits encRat _
  have h := vecBitComputableIn_AC0_singleton_of_head encRat
    (fun w => if w.headD false then (1 : ℚ) else 0) fun _ _ h => by simp [h]
  convert h using 1
  funext w
  simp [firstBitParams]

private theorem firstBitSystem_init_mem_region (w : List Bool) :
    (fun i => (firstBitInit w i : ℝ)) ∈ Metric.closedBall (firstBitAttractor w) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i]
  simp only [Pi.sub_apply, firstBitInit, firstBitAttractor, firstBitParams, Real.norm_eq_abs]
  cases w.headD false <;> norm_num

private theorem firstBitSystem_state_abs_le_one (w : List Bool) {t : ℝ} (ht : 0 ≤ t) :
    |linearRelax (firstBitParams w) (fun i => (firstBitInit w i : ℝ)) t 0| ≤ 1 ∧
      |evalField (firstBitField 1) (firstBitParams w)
        (linearRelax (firstBitParams w) (fun i => (firstBitInit w i : ℝ)) t) 0| ≤ 1 := by
  have hexp1 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [evalField_firstBitField]
  simp only [linearRelax, firstBitParams, firstBitInit, abs_le]
  cases w.headD false <;> norm_num <;> constructor <;> constructor <;> linarith

private theorem firstBitSystem_stateBound (w : List Bool) {t : ℝ} (ht : 0 ≤ t) :
    ‖linearRelax (firstBitParams w) (fun i => (firstBitInit w i : ℝ)) t‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact (firstBitSystem_state_abs_le_one w ht).1

private theorem firstBitSystem_speedBound (w : List Bool) {t : ℝ} (ht : 0 ≤ t) :
    ‖evalField (firstBitField 1) (firstBitParams w)
      (linearRelax (firstBitParams w) (fun i => (firstBitInit w i : ℝ)) t)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact (firstBitSystem_state_abs_le_one w ht).2

private noncomputable def firstBitSystem : ContinuousTimeSystem encBits encBool ac0Discipline where
  shape := fun _ => 1
  dim := fun _ => 1
  dim_pos := fun _ => zero_lt_one
  dim_poly := by fun_prop
  paramDim := fun _ => 1
  paramDim_poly := by fun_prop
  params := firstBitParams
  exists_paramBound := ⟨1, fun w j => by
    rw [Fin.fin_one_eq_zero j]
    dsimp [firstBitParams]
    split_ifs <;> norm_num⟩
  field := firstBitField
  elementary := isElementaryFamily_firstBitField
  shape_uniform := bitComputableIn_AC0_const encBits encUnary 1
  params_uniform := firstBitSystem_params_uniform
  field_uniform := bitComputableIn_AC0_const encUnary encFieldSpec ⟨1, 1, firstBitField 1⟩
  formula_depth := firstBitField_formula_depth
  init := firstBitInit
  init_uniform := vecBitComputableIn_AC0_const_singleton encBits (1 / 2)
  attractor := firstBitAttractor
  region := fun w => Metric.closedBall (firstBitAttractor w) 1
  init_mem_region := firstBitSystem_init_mem_region
  attracts := attracts_firstBit
  precision := fun _ => 1 / 4
  precision_lt_half := fun _ => by norm_num
  exists_precisionLowerBound := ⟨1 / 4, by norm_num, fun _ => le_rfl⟩
  trajectory w := linearRelax (firstBitParams w) fun i => (firstBitInit w i : ℝ)
  trajectory_init w := funext fun i => by simp [Fin.fin_one_eq_zero i, linearRelax]
  trajectory_isIntegralCurveOn w := isIntegralCurveOn_linearRelax 1 (firstBitParams w) _
  exists_stateBound := ⟨1, fun w _ ht => firstBitSystem_stateBound w ht⟩
  exists_speedBound := ⟨1, fun w _ ht => firstBitSystem_speedBound w ht⟩
  exists_jacobianL1Bound := ⟨1, fun w _ _ j =>
    firstBitField_jacobianL1Bound (firstBitParams w) _ j⟩
  attractor_hurwitz w := firstBitField_attractor_hurwitz (firstBitParams w) (firstBitAttractor w)
  exists_spectralBound := ⟨1, fun w _ hμ =>
    firstBitField_spectralBound (firstBitParams w) (firstBitAttractor w) hμ⟩
  decode := fun bs => bs.headD false
  decode_uniform := bitComputableIn_AC0_of_head encBool (fun bs => bs.headD false)
    fun w₁ w₂ h => by cases w₁ <;> cases w₂ <;> simp_all
  ref := [true]

private theorem firstBit_readout_eq_of_mem_closedBall (w : List Bool) {r : ℝ} (hr : r < 1 / 2)
    {x : Fin 1 → ℝ} (hx : x ∈ Metric.closedBall (firstBitAttractor w) r) :
    (thresholdBits x).headD false = indicator firstBitLang w := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have hx0 := (pi_norm_le_iff_of_nonneg hr0).mp hx 0
  simp only [Pi.sub_apply, firstBitAttractor, firstBitParams, Real.norm_eq_abs, abs_le] at hx0
  have hind : indicator firstBitLang w = w.headD false := by simp [indicator, firstBitLang]
  rw [hind]
  simp only [thresholdBits, List.ofFn_succ, List.ofFn_zero, List.headD_cons, Fin.isValue]
  cases hb : w.headD false
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, sub_zero] at hx0
    exact decide_eq_false (by linarith)
  · simp only [hb, ↓reduceIte, Rat.cast_one] at hx0
    exact decide_eq_true (by linarith)

/-- **`firstBitLang ∈ CLOGAC0 encBits`**: the concrete 1D relaxation flow witnesses non-vacuity
and input-reading membership in the §7 `AC⁰`-uniform logarithmic class. -/
theorem firstBitLang_mem_CLOGAC0 : firstBitLang ∈ CLOGAC0 encBits := by
  have htau : firstBitSystem.refCharacteristicTime = 1 := by
    dsimp only [ContinuousTimeSystem.refCharacteristicTime, firstBitSystem]
    rw [jacobianMatrix_firstBitField, characteristicTime_fin_one, inv_one]
  refine ⟨firstBitSystem, 1, 0, zero_le_one, le_rfl, ⟨1 / 8, by norm_num, ?_⟩, ?_⟩
  · intro w x hx
    exact firstBit_readout_eq_of_mem_closedBall w (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) hx
  · intro w
    rw [ContinuousTimeSystem.normalizedHaltingTime, htau, div_one, one_mul, add_zero]
    have hlog2 : Real.log 2 ≤ Real.log (((encBits w).length : ℝ) + 2) :=
      Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (encBits w).length])
    refine (haltingTime_le_of_entersAndStays (T := Real.log 2) ?_).trans hlog2
    refine ⟨Real.log_nonneg one_le_two, fun t ht => ?_⟩
    change linearRelax (firstBitParams w) (fun i => (firstBitInit w i : ℝ)) t ∈
      Metric.closedBall (firstBitAttractor w) (1 / 4)
    rw [Metric.mem_closedBall, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    intro i
    rw [Fin.fin_one_eq_zero i]
    simp only [Pi.sub_apply, linearRelax, firstBitAttractor, firstBitParams, firstBitInit,
      add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hcoef : |(((1 / 2 : ℚ) : ℝ) - ((if w.headD false = true then 1 else 0 : ℚ) : ℝ))| =
        1 / 2 := by
      cases w.headD false <;> norm_num
    have hexp : Real.exp (-t) ≤ 1 / 2 := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ zero_lt_two (by rw [← Real.exp_log zero_lt_two]; exact Real.exp_le_exp.mpr ht)
    rw [hcoef]
    linarith

/-! ### Part 2b: Encoding-promise, coordinate-indexing, anti-fast-clock, and uniformity checks -/

private theorem emptySystem_attracts :
    AttractsExponentiallyOn (evalField (firstBitField 1) (fun _ => 0))
      (Metric.closedBall (fun _ => 0) 1) (fun _ => 0) := by
  have hp : firstBitParams [] = fun _ => 0 := rfl
  have ha : firstBitAttractor [] = fun _ => 0 := funext fun _ => by
    simp [firstBitAttractor, firstBitParams]
  rw [← hp, ← ha]
  exact attracts_firstBit []

private theorem emptySystem_isIntegralCurveOn :
    IsIntegralCurveOn (fun _ _ => (0 : ℝ)) (fun _ => evalField (firstBitField 1) (fun _ => 0))
      (Set.Ici 0) := by
  have hlin : linearRelax (fun _ => (0 : ℚ)) (fun _ => (0 : ℝ)) = fun _ _ => 0 :=
    funext fun _ => funext fun _ => by simp [linearRelax]
  rw [← hlin]
  exact isIntegralCurveOn_linearRelax 1 _ _

private theorem emptySystem_speedBound :
    ‖evalField (firstBitField 1) (fun _ => 0) (fun _ => 0)‖ ≤ 0 := by
  rw [pi_norm_le_iff_of_nonneg le_rfl]
  intro i
  rw [Fin.fin_one_eq_zero i, evalField_firstBitField]
  simp

private noncomputable def emptySystem {α : Type} (encIn : α ↪ List Bool) (ref : α) :
    ContinuousTimeSystem encIn encBool ac0Discipline where
  shape := fun _ => 1
  dim := fun _ => 1
  dim_pos := fun _ => zero_lt_one
  dim_poly := by fun_prop
  paramDim := fun _ => 1
  paramDim_poly := by fun_prop
  params := fun _ _ => 0
  exists_paramBound := ⟨0, fun _ _ => by norm_num⟩
  field := firstBitField
  elementary := isElementaryFamily_firstBitField
  shape_uniform := bitComputableIn_AC0_const encIn encUnary 1
  params_uniform := vecBitComputableIn_AC0_const_singleton encIn 0
  field_uniform := bitComputableIn_AC0_const encUnary encFieldSpec ⟨1, 1, firstBitField 1⟩
  formula_depth := firstBitField_formula_depth
  init := fun _ _ => 0
  init_uniform := vecBitComputableIn_AC0_const_singleton encIn 0
  attractor := fun _ _ => 0
  region := fun _ => Metric.closedBall (fun _ => 0) 1
  init_mem_region := fun _ => by simp
  attracts := fun _ => emptySystem_attracts
  precision := fun _ => 1 / 4
  precision_lt_half := fun _ => by norm_num
  exists_precisionLowerBound := ⟨1 / 4, by norm_num, fun _ => le_rfl⟩
  trajectory := fun _ _ _ => 0
  trajectory_init := fun _ => funext fun _ => Rat.cast_zero.symm
  trajectory_isIntegralCurveOn := fun _ => emptySystem_isIntegralCurveOn
  exists_stateBound := ⟨0, fun _ _ _ => (norm_zero (E := Fin 1 → ℝ)).le⟩
  exists_speedBound := ⟨0, fun _ _ _ => emptySystem_speedBound⟩
  exists_jacobianL1Bound := ⟨1, fun _ _ _ j => firstBitField_jacobianL1Bound _ _ j⟩
  attractor_hurwitz := fun _ => firstBitField_attractor_hurwitz _ _
  exists_spectralBound := ⟨1, fun _ _ hμ => firstBitField_spectralBound _ _ hμ⟩
  decode := fun _ => false
  decode_uniform := bitComputableIn_AC0_const encBits encBool false
  ref := ref

/-- **Encoding-agnostic empty language in `CLOGAC0`**: valid-query agreement in `BitComputableIn`
and `VecBitComputableIn` places `∅ ∈ CLOGAC0 encIn` for every nonempty input type `α` and
arbitrary encoding `encIn : α ↪ List Bool`, without forcing `LogspaceUniformAC 0` to decide
`Set.range encIn`. -/
theorem empty_mem_CLOGAC0 {α : Type} [Nonempty α] (encIn : α ↪ List Bool) :
    (∅ : Set α) ∈ CLOGAC0 encIn := by
  obtain ⟨ref⟩ := ‹Nonempty α›
  have htau : (emptySystem encIn ref).refCharacteristicTime = 1 := by
    dsimp only [ContinuousTimeSystem.refCharacteristicTime, emptySystem]
    rw [jacobianMatrix_firstBitField, characteristicTime_fin_one, inv_one]
  refine ⟨emptySystem encIn ref, 1, 0, zero_le_one, le_rfl,
    ⟨1 / 8, by norm_num, fun _ _ _ => by
      simp [ContinuousTimeSystem.readout, emptySystem, indicator]⟩,
    fun a => ?_⟩
  rw [ContinuousTimeSystem.normalizedHaltingTime, htau, div_one, one_mul, add_zero]
  have h0 : (emptySystem encIn ref).haltingTimeAt a ≤ 0 :=
    haltingTime_le_of_entersAndStays ⟨le_rfl, fun _ _ => by
      dsimp only [emptySystem, ContinuousTimeSystem.haltingRegion]
      exact Metric.mem_closedBall_self (by norm_num)⟩
  have hlog : 0 ≤ Real.log (((encIn a).length : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (encIn a).length])
  linarith

/-- **No image-membership leak**: there exists a linear-space language `L ∈ DSPACE encBits id \
LogspaceUniformNCAll` and a subtype encoding `enc` with `Set.range enc = L` for which
`∅ ∈ CLOGAC0 enc`. -/
theorem exists_dspace_not_nc_empty_mem_CLOGAC0 :
    ∃ (L : Language Bool), L ∈ DSPACE encBits id ∧ L ∉ LogspaceUniformNCAll ∧
      ∃ (enc : {w : List Bool // w ∈ L} ↪ List Bool),
        Set.range enc = L ∧ (∅ : Set {w : List Bool // w ∈ L}) ∈ CLOGAC0 enc := by
  obtain ⟨L, hL_ds, hL_nc⟩ := Set.exists_of_ssubset LogspaceUniformNCAll_ssubset_DSPACE_id
  have hne : L.Nonempty := by
    by_contra hemp
    have hLempty : L = (∅ : Set (List Bool)) := Set.not_nonempty_iff_eq_empty.mp hemp
    have hempty_ac0 : ((∅ : Set (List Bool)) : Language Bool) ∈ LogspaceUniformAC 0 := by
      convert mem_LogspaceUniformAC_zero_prefixBits 0 (fun j _ => j.elim0) using 1
      ext w
      simp
    exact hL_nc (hLempty ▸ Set.mem_iUnion.mpr ⟨1, logspaceUniformAC_subset_NC_succ 0 hempty_ac0⟩)
  have : Nonempty {w : List Bool // w ∈ L} := hne.to_subtype
  refine ⟨L, hL_ds, hL_nc, ⟨Subtype.val, Subtype.val_injective⟩, Subtype.range_val,
    empty_mem_CLOGAC0 ⟨Subtype.val, Subtype.val_injective⟩⟩

private theorem not_mem_AC0_of_prefix_parity {L : Language Bool} (p : List Bool)
    (hiff : ∀ w : List Bool, p ++ w ∈ L ↔ w ∈ Language.ofSlices parity) :
    L ∉ LogspaceUniformAC 0 := by
  intro hL
  have hAC0 : L ∈ AC0 := AC_zero ▸ LogspaceUniformDepthClass.subset_depthClass hL
  apply parity_notMem_AC0
  refine ConstDepth.of_substitute (Signature.Hom.id _) (N := fun n => p.length + n) (by fun_prop)
    (fun n j => if hj : j.val < p.length then .inr p[j.val]
      else .inl ⟨j.val - p.length, by omega⟩) (fun n x => ?_) hAC0
  have hsub : List.ofFn (substitute (fun j : Fin (p.length + n) =>
      if hj : j.val < p.length then .inr p[j.val] else .inl ⟨j.val - p.length, by omega⟩) x) =
      p ++ List.ofFn x := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_ofFn, substitute]
    by_cases hip : i < p.length
    · simp [hip, List.getElem_append_left]
    · simp [hip, List.getElem_append_right (Nat.le_of_not_lt hip)]
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff, hsub, hiff]

open Classical in
/-- **Non-vacuity of valid-query agreement**: `indicator (Language.ofSlices parity)` is not
`BitComputableIn (LogspaceUniformAC 0) encBits encBool`, confirming that promise semantics does
not trivialize `BitComputableIn`. -/
theorem not_bitComputableIn_AC0_parity :
    ¬ BitComputableIn (LogspaceUniformAC 0) encBits encBool
      (indicator (Language.ofSlices parity)) := by
  intro hbit
  obtain ⟨L, hL, hiff⟩ := hbit.exists_bitLang
  refine not_mem_AC0_of_prefix_parity [false] (fun w => ?_) hL
  have hq : encBitQuery encBits (0, w) = [false] ++ w := by
    simp [encBitQuery, encProd_apply, encUnary_apply, encBits_apply, delimit]
  rw [← hq, hiff w 0]
  simp only [indicator, encBool_apply, List.getElem?_cons_zero, Option.some.injEq]
  split_ifs with hp
  · exact iff_of_true rfl hp
  · exact iff_of_false not_false hp

/-- Concrete length mismatch showing why variable-length `encRatList` shifts downstream entries in
`AC⁰` (`(encRat 0).length = 4 ≠ 6 = (encRat 1).length`), whereas coordinate-indexed
`VecBitComputableIn` handles `{0, 1}` rational vectors directly in `LogspaceUniformAC 0`. -/
private example :
    (encRat 0).length = 4 ∧ (encRat 1).length = 6 ∧
      (delimit (encRat 0)).length = 9 ∧ (delimit (encRat 1)).length = 13 := by
  decide

private def boolSliceLang (Q : Fin 2 → Fin 6 → Bool) : Language Bool :=
  {bs : List Bool | ∃ (i' : ℕ) (j' : Fin 6) (v : Fin 2) (u : List Bool),
    bs = encVecBitQuery encBits (i', j'.val, u) ∧ (i' + 1) * 1 ≤ u.length ∧
      (∀ r : Fin 1, u[i' * 1 + r.val]? = some (v.val.testBit r.val)) ∧ Q v j' = true}

private theorem mem_boolSlice_iff (Q : Fin 2 → Fin 6 → Bool) (x : List Bool) (i j : ℕ) :
    encVecBitQuery encBits (i, j, x) ∈ boolSliceLang Q ↔
      ∃ hi : i < x.length, ∃ hj : j < 6, Q (if x[i] then 1 else 0) ⟨j, hj⟩ = true := by
  change (∃ (i' : ℕ) (j' : Fin 6) (v : Fin 2) (u : List Bool), _) ↔ _
  refine ⟨fun ⟨i', j', v, u, heq, hlen, hbits, hQ⟩ => ?_, fun ⟨hi, hj, hQ⟩ => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj ((encVecBitQuery encBits).injective heq)
    have hi : i < x.length := by omega
    have hb := hbits 0
    simp only [Nat.mul_one, Fin.val_zero, Nat.add_zero, List.getElem?_eq_getElem hi,
      Option.some.injEq] at hb
    have hv : (if x[i] then (1 : Fin 2) else 0) = v := by
      fin_cases v <;> simp_all
    exact ⟨hi, j'.isLt, hv.symm ▸ hQ⟩
  · refine ⟨i, ⟨j, hj⟩, if x[i] then 1 else 0, x, rfl, by omega, fun r => ?_, hQ⟩
    rw [Fin.fin_one_eq_zero r]
    simp only [Nat.mul_one, Fin.val_zero, Nat.add_zero, List.getElem?_eq_getElem hi,
      Option.some.injEq]
    cases x[i] <;> rfl

private theorem boolVecToRat_slice_iff (Q : Fin 2 → Fin 6 → Bool) (P : ℚ → ℕ → Prop)
    (hQP : ∀ (v : Fin 2) (j : ℕ),
      (∃ hj : j < 6, Q v ⟨j, hj⟩ = true) ↔ P (if v.val = 1 then (1 : ℚ) else 0) j)
    (x : List Bool) (i j : ℕ) :
    encVecBitQuery encBits (i, j, x) ∈ boolSliceLang Q ↔
      ∃ hi : i < (x.map fun b => if b then (1 : ℚ) else 0).length,
        P ((x.map fun b => if b then (1 : ℚ) else 0)[i]) j := by
  rw [mem_boolSlice_iff Q x i j]
  simp only [List.length_map, List.getElem_map]
  refine exists_congr fun hi => ?_
  have hv : (if (if x[i] then (1 : Fin 2) else 0).val = 1 then (1 : ℚ) else 0) =
      if x[i] then 1 else 0 := by cases x[i] <;> rfl
  rw [← hv]
  exact hQP (if x[i] then 1 else 0) j

/-- **Coordinate-indexed `{0, 1}` rational embedding in `AC⁰`**: mapping `x : List Bool` to
`x.map (fun b => if b then 1 else 0)` is `VecBitComputableIn (LogspaceUniformAC 0) encBits encRat`
despite `(encRat 0).length ≠ (encRat 1).length`. -/
theorem boolVecToRat_vecBitComputableIn_AC0 :
    VecBitComputableIn (LogspaceUniformAC 0) encBits encRat
      (fun x => x.map fun b => if b then (1 : ℚ) else 0) where
  polyVecLen := ⟨fun L => L, by fun_prop, fun x => by simp⟩
  polyElemLen := ⟨fun _ => 6, by fun_prop, fun x i => by
    simp only [Fin.getElem_fin, List.getElem_map]
    cases x[i.val]'(by simpa using i.isLt) <;> decide⟩
  exists_vecLenLang :=
    ⟨_, mem_LogspaceUniformAC_zero_onePrefix (fun k len => decide (k < len)) (by logspace),
      fun x i => by
        simp only [List.length_map, decide_eq_true_eq]
        exact ⟨fun ⟨k, u, heq, hlt⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encProd encUnary encBits).injective heq)
            exact hlt,
          fun hlt => ⟨i, x, rfl, hlt⟩⟩⟩
  exists_coordBitLang := by
    let Q : Fin 2 → Fin 6 → Bool := fun v j =>
      (encRat (if v.val = 1 then (1 : ℚ) else 0)).getD j.val false
    refine ⟨boolSliceLang Q, mem_LogspaceUniformAC_zero_twoPrefix_fixedSlice 1 6 2 Q,
      boolVecToRat_slice_iff Q (fun q j => (encRat q)[j]? = some true) fun v j => ?_⟩
    simp only [Q, List.getD_eq_getElem?_getD, Option.getD_eq_iff, Bool.false_eq_true, and_false,
      or_false]
    refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
    have hlt : j < (encRat (if v.val = 1 then (1 : ℚ) else 0)).length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at h
      cases h
    exact hlt.trans_le (by fin_cases v <;> decide)
  exists_coordLenLang := by
    let Q : Fin 2 → Fin 6 → Bool := fun v j =>
      decide (j.val < (encRat (if v.val = 1 then (1 : ℚ) else 0)).length)
    refine ⟨boolSliceLang Q, mem_LogspaceUniformAC_zero_twoPrefix_fixedSlice 1 6 2 Q,
      boolVecToRat_slice_iff Q (fun q j => j < (encRat q).length) fun v j => ?_⟩
    simp only [Q, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.trans_le (by fin_cases v <;> decide), h⟩⟩

/-- Syntactic anti-clock-multiplier check 1: multiplying `u₀ - x₀` by the input-dependent rate
factor `1 + u₀²` violates `IsElementaryFamily` (specifically `NoParamMultiplier`). -/
theorem not_isElementaryFamily_paramScaledFirstBitField :
    ¬ IsElementaryFamily (dim := fun _ => 1) (paramDim := fun _ => 1)
      (fun _ _ => .mul (.add (.const 1) (.mul (.param 0) (.param 0)))
        (VectorFieldExpr.sub (.param 0) (.var 0))) := by
  intro hF
  have hno := hF.noParamMul 0 0
  set q : MvPolynomial (Fin 1) ℚ := MvPolynomial.C 1 + MvPolynomial.X 0 * MvPolynomial.X 0
  have hpoly : (VectorFieldExpr.mul (.add (.const 1) (.mul (.param 0) (.param 0)))
      (VectorFieldExpr.sub (.param 0) (.var 0)) : VectorFieldExpr 1 1).toMvPolynomial =
      MvPolynomial.rename Sum.inr q *
        (VectorFieldExpr.sub (.param 0) (.var 0) : VectorFieldExpr 1 1).toMvPolynomial := by
    simp [q, VectorFieldExpr.toMvPolynomial]
  have hdeg : 0 < q.totalDegree := by
    have hcoeff : q.coeff (Finsupp.single (0 : Fin 1) 2) = 1 := by
      have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single (0 : Fin 1) 2 := fun h => by
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
        simp at this
      rw [show q = MvPolynomial.C 1 + MvPolynomial.X 0 ^ 2 by simp [q, sq],
        AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X_pow]
      simp [hne.symm]
    have hle : (Finsupp.single (0 : Fin 1) 2).sum (fun _ e => e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun s : Fin 1 →₀ ℕ => s.sum fun _ e => e)
        (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num))
    simp only [Finsupp.sum_single_index] at hle
    omega
  rw [hpoly] at hno
  exact not_noParamMultiplier_mul_nonconst q hdeg _ hno

/-- Syntactic anti-clock-multiplier check 2: multiplying `u₀ - x₀` by a size-dependent factor
`(k + 1 : ℚ)` violates `IsElementaryFamily` (unbounded monomial coefficients). -/
theorem not_isElementaryFamily_sizeScaledFirstBitField :
    ¬ IsElementaryFamily (dim := fun _ => 1) (paramDim := fun _ => 1)
      (fun k _ => .mul (.const ((k + 1 : ℕ) : ℚ)) (VectorFieldExpr.sub (.param 0) (.var 0))) := by
  refine not_isElementaryFamily_of_unbounded_coeff _ fun B => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨k, 0, Finsupp.single (Sum.inl (0 : Fin 1)) 1, ?_⟩
  have hne : Finsupp.single (Sum.inr (0 : Fin 1)) 1 ≠ Finsupp.single (Sum.inl (0 : Fin 1)) 1 :=
    fun h => by
      have := congrArg (fun f : (Fin 1 ⊕ Fin 1) →₀ ℕ => f (Sum.inl 0)) h
      simp at this
  simp only [VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial,
    MvPolynomial.coeff_C_mul]
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  simp only [hne.symm, ↓reduceIte, zero_sub, mul_neg, mul_one, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (k + 1))]
  exact hk.trans (by exact_mod_cast Nat.lt_succ_self k)

/-- Semantic fast-clock check 1: no `ContinuousTimeSystem` can initialize an auxiliary clock
coordinate to `2 ^ w.length` (`exists_stateBound` blocks auxiliary-state clock bypasses). -/
theorem no_system_with_exp_auxClock (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, ∃ i, (S.init w i : ℝ) = (2 : ℝ) ^ w.length := by
  rintro ⟨S, hclock⟩
  obtain ⟨R, hR⟩ := S.exists_stateBound
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨i, hi⟩ := hclock (List.replicate n true)
  have hnorm : ‖S.trajectory (List.replicate n true) 0 i‖ ≤ R :=
    (norm_le_pi_norm _ i).trans (hR _ 0 le_rfl)
  rw [S.trajectory_init] at hnorm
  dsimp only at hnorm
  rw [hi, List.length_replicate, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
  have h2n : n < 2 ^ n := Nat.lt_two_pow_self
  cast_linarith [h2n, hn, hnorm]

/-- Semantic fast-clock check 2: no `ContinuousTimeSystem` can supply an exponentially growing
parameter `2 ^ w.length` (`exists_paramBound` blocks both additive zero-trajectory clocks
`u₀ * G + y` and nonlinear parameter clocks `(u₀ + x²)(u₁ - x)`). -/
theorem no_system_with_exp_paramClock (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, ∃ j, (S.params w j : ℝ) = (2 : ℝ) ^ w.length := by
  rintro ⟨S, hclock⟩
  obtain ⟨B, hB⟩ := S.exists_paramBound
  obtain ⟨n, hn⟩ := exists_nat_gt (B : ℝ)
  obtain ⟨j, hj⟩ := hclock (List.replicate n true)
  have hle : |(S.params (List.replicate n true) j : ℝ)| ≤ (B : ℝ) := by
    exact_mod_cast hB (List.replicate n true) j
  rw [hj, List.length_replicate, abs_of_pos (by positivity)] at hle
  have h2n : n < 2 ^ n := Nat.lt_two_pow_self
  cast_linarith [h2n, hn, hle]

/-- Semantic fast-clock check 3: no `ContinuousTimeSystem` can inflate attractor Jacobian
eigenvalues unboundedly with input length (`exists_spectralBound` bounds attractor eigenvalues;
gated state-sum clocks and high-gain readouts with bounded attractor spectrum are separately
excluded by `exists_jacobianL1Bound`, see `no_system_with_gated_readoutClock` and
`no_system_with_unbounded_transient_spectralRate`). -/
theorem no_system_with_unbounded_spectralRate (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool,
        ∃ μ ∈ spectrum ℂ
          ((jacobianMatrix (evalField (S.field (S.shape w)) (S.params w)) (S.attractor w)).map
            (algebraMap ℝ ℂ)),
          (w.length : ℝ) ≤ ‖μ‖ := by
  rintro ⟨S, hrate⟩
  obtain ⟨M, hM⟩ := S.exists_spectralBound
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨μ, hμ, hle⟩ := hrate (List.replicate n true)
  rw [List.length_replicate] at hle
  linarith [hM (List.replicate n true) μ hμ]

private theorem norm_le_of_mem_spectrum_of_colSum_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ} (hcol : ∀ j, ∑ i, |M i j| ≤ B) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) : ‖μ‖ ≤ B := by
  set Ac := M.map (algebraMap ℝ ℂ)
  have hninj : ¬ Function.Injective (μ • 1 - Ac).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit]
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  unfold Function.Injective at hninj
  push Not at hninj
  obtain ⟨v₁, v₂, hmv, hne⟩ := hninj
  set v : Fin d → ℂ := v₁ - v₂
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
  have heig : Ac.mulVec v = μ • v := by
    have h0 : (μ • 1 - Ac).mulVec v = 0 := by rw [Matrix.mulVec_sub, hmv, sub_self]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  have hsum_pos : 0 < ∑ i : Fin d, ‖v i‖ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, norm_pos_iff.mpr hi₀⟩
  have hle : ‖μ‖ * ∑ i : Fin d, ‖v i‖ ≤ B * ∑ j : Fin d, ‖v j‖ := calc
    ‖μ‖ * ∑ i : Fin d, ‖v i‖ = ∑ i : Fin d, ‖(Ac.mulVec v) i‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [heig, Pi.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| * ‖v j‖ := Finset.sum_le_sum fun i _ => by
      rw [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simp [Ac]
    _ = ∑ j : Fin d, (∑ i : Fin d, |M i j|) * ‖v j‖ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    _ ≤ ∑ j : Fin d, B * ‖v j‖ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (norm_nonneg _)
    _ = B * ∑ j : Fin d, ‖v j‖ := (Finset.mul_sum ..).symm
  exact le_of_mul_le_mul_right hle hsum_pos

/-- Semantic fast-clock check 3b: no `ContinuousTimeSystem` can exhibit unbounded transient
Jacobian eigenvalues at any time `t ≥ 0` along its trajectory (`exists_jacobianL1Bound` bounds
the column `ℓ₁` operator norm, and hence the entire complex Jacobian spectrum, uniformly for all
`t ≥ 0`, blocking transient fast oscillators whose attractor Jacobian is `-I`). -/
theorem no_system_with_unbounded_transient_spectralRate (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, ∃ t : ℝ, 0 ≤ t ∧
        ∃ μ ∈ spectrum ℂ
          ((jacobianMatrix (evalField (S.field (S.shape w)) (S.params w))
            (S.trajectory w t)).map (algebraMap ℝ ℂ)),
          (w.length : ℝ) ≤ ‖μ‖ := by
  rintro ⟨S, hrate⟩
  obtain ⟨M, hM⟩ := S.exists_jacobianL1Bound
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨t, ht, μ, hμ, hle⟩ := hrate (List.replicate n true)
  rw [List.length_replicate] at hle
  have hspec := norm_le_of_mem_spectrum_of_colSum_le (hM (List.replicate n true) t ht) hμ
  linarith

private theorem jacobian_gatedReadout_entry {d k : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} (hDiff : DifferentiableAt ℝ F x) {rIdx zIdx : Fin d} (hrz : rIdx ≠ zIdx)
    (xIdx : Fin k → Fin d) (hxz : ∀ j, xIdx j ≠ zIdx)
    (hF : ∀ y, F y rIdx = (∑ j : Fin k, y (xIdx j)) * y zIdx - y rIdx)
    (hx1 : ∀ j, x (xIdx j) = 1) :
    jacobianMatrix F x rIdx zIdx = (k : ℝ) := by
  let Slin : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin k, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (xIdx j)
  have hS : HasFDerivAt (fun y : Fin d → ℝ => ∑ j : Fin k, y (xIdx j)) Slin x := by
    have : (fun y : Fin d → ℝ => ∑ j : Fin k, y (xIdx j)) = Slin := by ext y; simp [Slin]
    rw [this]; exact Slin.hasFDerivAt
  have hcoord : HasFDerivAt (fun y => F y rIdx)
      (((∑ j : Fin k, x (xIdx j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) zIdx +
        (x zIdx) • Slin) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx) x := by
    rw [show (fun y => F y rIdx) = fun y => (∑ j : Fin k, y (xIdx j)) * y zIdx - y rIdx from
      funext hF]
    exact (hS.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) zIdx).hasFDerivAt
      ).sub (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).hasFDerivAt
  have hproj : HasFDerivAt (fun y => F y rIdx)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).comp (fderiv ℝ F x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).hasFDerivAt.comp x
      hDiff.hasFDerivAt
  have heq := congrArg (fun L => L (Pi.single zIdx (1 : ℝ))) (hproj.unique hcoord)
  rw [jacobianMatrix_apply]
  change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).comp
    (fderiv ℝ F x)) (Pi.single zIdx (1 : ℝ)) = (k : ℝ)
  rw [heq]
  have hSzero : Slin (Pi.single zIdx (1 : ℝ)) = 0 := by
    simp [Slin, Pi.single_eq_of_ne (hxz _)]
  simp [hSzero, Pi.single_eq_of_ne hrz, hx1]

/-- Semantic fast-clock check 4: no `ContinuousTimeSystem` can realize a high-gain state-sum
feedforward readout `r' = (∑_{j < |w|} x_j) z - r` with `x_j(0) = 1` (`exists_jacobianL1Bound`
blocks the gated fast-clock / readout bypass even when the attractor Jacobian is triangular with
all eigenvalues equal to `-1`). -/
theorem no_system_with_gated_readoutClock (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, ∃ (rIdx zIdx : Fin (S.dim (S.shape w)))
        (xIdx : Fin w.length → Fin (S.dim (S.shape w))),
        rIdx ≠ zIdx ∧ (∀ j, xIdx j ≠ zIdx) ∧ (∀ j, S.init w (xIdx j) = 1) ∧
        ∀ y, evalField (S.field (S.shape w)) (S.params w) y rIdx =
          (∑ j : Fin w.length, y (xIdx j)) * y zIdx - y rIdx := by
  rintro ⟨S, hgate⟩
  obtain ⟨M, hM⟩ := S.exists_jacobianL1Bound
  obtain ⟨n, hn⟩ := exists_nat_gt M
  set w := List.replicate n true
  obtain ⟨rIdx, zIdx, xIdx, hrz, hxz, hx1, hF⟩ := hgate w
  have hdiff : DifferentiableAt ℝ (evalField (S.field (S.shape w)) (S.params w))
      (S.trajectory w 0) :=
    (contDiff_evalField _ _).differentiable one_ne_zero (S.trajectory w 0)
  have hjac := jacobian_gatedReadout_entry hdiff hrz xIdx hxz hF fun j => by
    rw [S.trajectory_init]
    simp [hx1 j]
  have hle : |jacobianMatrix (evalField (S.field (S.shape w)) (S.params w)) (S.trajectory w 0)
      rIdx zIdx| ≤ M :=
    (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ rIdx)).trans
      (hM w 0 le_rfl zIdx)
  rw [hjac, List.length_replicate, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith

private theorem mem_spectrum_of_blockTriangular_injective {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℕ} (hb : Function.Injective b)
    (hbt : (M.map (algebraMap ℝ ℂ)).BlockTriangular b) {μ : ℂ} :
    μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ ∃ i : Fin m, μ = (M i i : ℂ) := by
  have hblk (i : Fin m) :
      μ ∈ spectrum ℂ ((M.map (algebraMap ℝ ℂ)).toSquareBlock b (b i)) ↔ μ = (M i i : ℂ) := by
    have : Unique {r : Fin m // b r = b i} :=
      { default := ⟨i, rfl⟩, uniq := fun ⟨r, hr⟩ => Subtype.ext (hb hr) }
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix_apply_eq, Matrix.toSquareBlock_def,
      hb (default : {r : Fin m // b r = b i}).property, sub_eq_zero]
  rw [Cslib.ForMathlib.Matrix.BlockTriangular.mem_spectrum_iff hbt]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨i, hi⟩ => ⟨b i, (hblk i).mpr hi⟩⟩
  by_cases hne : Nonempty {i : Fin m // b i = a}
  · obtain ⟨⟨i, rfl⟩⟩ := hne
    exact ⟨i, (hblk i).mp ha⟩
  · have : IsEmpty {i : Fin m // b i = a} := not_nonempty_iff.mp hne
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_isEmpty] at ha
    simp at ha

/-- Boundary check separating `exists_jacobianL1Bound` from `exists_spectralBound`: the gated
readout ODE `r' = (∑ x_j) z - r`, `z' = -z`, `x_j' = 1 - x_j` has at its attractor
`(0, 0, 1, ..., 1)` the triangular Jacobian `J` below, whose eigenvalues are all `-1` (Hurwitz with
spectral radius `1`), yet whose `z`-column `ℓ₁` sum is `k + 1`. -/
private example (k : ℕ) :
    let J : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      Matrix.of fun i j =>
        if i = j then -1 else if i.val = 0 ∧ j.val = 1 then (k : ℝ) else 0
    Cslib.ForMathlib.Matrix.IsHurwitz J ∧
      (∀ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      ∑ i : Fin (k + 2), |J i ⟨1, by omega⟩| = (k : ℝ) + 1 := by
  intro J
  have hbt : (J.map (algebraMap ℝ ℂ)).BlockTriangular (fun i : Fin (k + 2) => i.val) := by
    intro i j hij
    dsimp only at hij
    have hne : i ≠ j := fun h => by subst h; omega
    have h0 : ¬ (i.val = 0 ∧ j.val = 1) := by omega
    simp only [Matrix.map_apply, J, Matrix.of_apply, ite_eq_right hne, ite_eq_right h0, map_zero]
  have hspec : ∀ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), μ = -1 := by
    intro μ hμ
    obtain ⟨i, rfl⟩ := (mem_spectrum_of_blockTriangular_injective Fin.val_injective hbt).mp hμ
    simp [J]
  refine ⟨fun μ hμ => by rw [hspec μ hμ]; norm_num,
    fun μ hμ => by rw [hspec μ hμ]; simp, ?_⟩
  have hsum : ∑ i : Fin (k + 2), |J i ⟨1, by omega⟩| =
      |J ⟨0, by omega⟩ ⟨1, by omega⟩| + |J ⟨1, by omega⟩ ⟨1, by omega⟩| := by
    rw [← Finset.sum_subset (Finset.subset_univ {⟨0, by omega⟩, ⟨1, by omega⟩}) fun i _ hi => ?_,
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hne0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
    simp only [J, Matrix.of_apply, ite_eq_right hi.2, hne0, false_and, ↓reduceIte, abs_zero]
  rw [hsum]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [J, Matrix.of_apply, ite_eq_right h01, and_self, ↓reduceIte,
    abs_of_nonneg hk0, abs_neg, abs_one]

open Classical in
private theorem not_vecBitComputableIn_AC0_parity_singleton (v : List Bool → List ℚ)
    (hv : ∀ w : List Bool, v w = [if w ∈ Language.ofSlices parity then (1 : ℚ) else 0]) :
    ¬ VecBitComputableIn (LogspaceUniformAC 0) encBits encRat v := by
  intro hvec
  have hlen0 : (encRat 0).length = 4 := by decide
  have hlen1 : (encRat 1).length = 6 := by decide
  obtain ⟨L, hL, hiff⟩ := hvec.exists_coordLenLang
  let p : List Bool := [false] ++ List.replicate 8 true ++ [false]
  refine not_mem_AC0_of_prefix_parity p (fun w => ?_) hL
  have hp_eq : encVecBitQuery encBits (0, 4, w) = p ++ w := by
    simp only [encVecBitQuery, encProd_apply, encUnary_apply, encBits_apply, delimit_replicate_true,
      delimit_nil, p, show 2 * 4 = 8 from rfl, List.replicate_zero, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [← hp_eq, hiff w 0 4]
  simp only [hv w, List.length_singleton, Nat.zero_lt_one, exists_const, List.getElem_cons_zero]
  by_cases hp : w ∈ Language.ofSlices parity
  · simp only [hp, ↓reduceIte, hlen1, iff_true]
    omega
  · simp only [hp, ↓reduceIte, hlen0, iff_false]
    omega

open Classical in
/-- Uniformity-collapse check for `CLOGAC0`: no `ac0Discipline` continuous-time system can load
`Language.ofSlices parity` into its initial state `init w = [if w ∈ parity then 1 else 0]`
(`ac0Discipline.initClass = LogspaceUniformAC 0` blocks `t = 0` `NC` precomputation). -/
theorem no_ac0_system_with_parity_init :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool ac0Discipline,
      ∀ w : List Bool, List.ofFn (S.init w) =
        [if w ∈ Language.ofSlices parity then (1 : ℚ) else 0] := by
  rintro ⟨S, hinit⟩
  exact not_vecBitComputableIn_AC0_parity_singleton (fun w => List.ofFn (S.init w)) hinit
    S.init_uniform

open Classical in
/-- Uniformity-collapse check for `CLOG` initialization: no `nc1Discipline` continuous-time system
can load `Language.ofSlices parity` into `init w` (`nc1Discipline.initClass = LogspaceUniformAC 0`
keeps initialization strictly weaker than `NC¹`). -/
theorem no_nc1_system_with_parity_init :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool nc1Discipline,
      ∀ w : List Bool, List.ofFn (S.init w) =
        [if w ∈ Language.ofSlices parity then (1 : ℚ) else 0] := by
  rintro ⟨S, hinit⟩
  exact not_vecBitComputableIn_AC0_parity_singleton (fun w => List.ofFn (S.init w)) hinit
    S.init_uniform

open Classical in
/-- Uniformity-collapse check for `CLOG` parameters: no `nc1Discipline` continuous-time system can
load `Language.ofSlices parity` into `params w` (`nc1Discipline.paramClass = LogspaceUniformAC 0`
prevents parameter preprocessing from absorbing `LogspaceUniformNC 1` in zero normalized time). -/
theorem no_nc1_system_with_parity_params :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool nc1Discipline,
      ∀ w : List Bool, List.ofFn (S.params w) =
        [if w ∈ Language.ofSlices parity then (1 : ℚ) else 0] := by
  rintro ⟨S, hparams⟩
  exact not_vecBitComputableIn_AC0_parity_singleton (fun w => List.ofFn (S.params w)) hparams
    S.params_uniform

open Classical in
/-- Uniformity-collapse check for `CLOG` readout decoding: no `nc1Discipline` continuous-time
system can compute `Language.ofSlices parity` inside `S.decode`
(`nc1Discipline.paramClass = LogspaceUniformAC 0`). -/
theorem no_nc1_system_with_parity_decode :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool nc1Discipline,
      S.decode = indicator (Language.ofSlices parity) := by
  rintro ⟨S, hdec⟩
  exact not_bitComputableIn_AC0_parity (hdec ▸ S.decode_uniform)

/-- Semantic coarse-radius check: no `ContinuousTimeSystem` can choose a coarse error radius
`precision w ≥ 2 ^ w.length - 1 / 2` (`precision_lt_half` excludes coarse error radii `≥ 1 / 2`). -/
theorem no_system_with_unbounded_precision (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, (2 : ℝ) ^ w.length - 1 / 2 ≤ S.precision w := by
  rintro ⟨S, hprec⟩
  have h1 := hprec [true]
  have h2 := S.precision_lt_half [true]
  norm_num at h1
  linarith

private theorem exists_inv_two_pow_add_three_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / (2 : ℝ) ^ (n + 3) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  refine ⟨n, ?_⟩
  have hlt : (n : ℝ) < (2 : ℝ) ^ (n + 3) := by
    have hnat : n < 2 ^ (n + 3) := lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by omega) (by omega))
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 3) := by positivity
  rw [div_lt_iff₀ hpos]
  have hmul : 1 < ε * (n : ℝ) := by
    simpa [mul_inv_cancel₀ hε.ne'] using mul_lt_mul_of_pos_left hn hε
  nlinarith

/-- Semantic precision-floor check: no `ContinuousTimeSystem` can shrink its precision radius
exponentially (`precision w ≤ 1 / 2 ^ (w.length + 3)`), because `exists_precisionLowerBound`
enforces a uniform positive radius floor `ε₀ > 0`. -/
theorem no_system_with_vanishing_precision (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, S.precision w ≤ 1 / (2 : ℝ) ^ (w.length + 3) := by
  rintro ⟨S, hprec⟩
  obtain ⟨ε₀, hε₀, hlo⟩ := S.exists_precisionLowerBound
  obtain ⟨n, hinv⟩ := exists_inv_two_pow_add_three_lt hε₀
  have h1 := hlo (List.replicate n true)
  have h2 := hprec (List.replicate n true)
  rw [List.length_replicate] at h2
  linarith

private theorem not_computesFun_of_vanishing_coord0_margin {D : UniformityDiscipline}
    (S : ContinuousTimeSystem encBits encBool D) (f : List Bool → Bool)
    (hdec : S.decode = fun bs => bs.headD false)
    (hgap : ∀ w : List Bool,
      (if f w then S.attractor w ⟨0, S.dim_pos _⟩ - 1 / 2
        else 1 / 2 - S.attractor w ⟨0, S.dim_pos _⟩) - S.precision w ≤
        1 / (2 : ℝ) ^ (w.length + 3)) :
    ¬ S.ComputesFun f := by
  rintro ⟨η, hη, hread⟩
  obtain ⟨n, hinv⟩ := exists_inv_two_pow_add_three_lt hη
  let w : List Bool := List.replicate n true
  let i0 : Fin (S.dim (S.shape w)) := ⟨0, S.dim_pos _⟩
  have hgw := hgap w
  rw [List.length_replicate] at hgw
  have hrad : 0 ≤ S.precision w + η := by linarith [S.precision_pos w]
  have hhead (x : Fin (S.dim (S.shape w)) → ℝ) : S.readout x = decide (1 / 2 ≤ x i0) := by
    rw [ContinuousTimeSystem.readout, hdec]
    dsimp only
    rw [List.headD_eq_head?, List.head?_eq_getElem?, thresholdBits, List.getElem?_ofFn,
      dite_eq_left (S.dim_pos _), Option.getD_some]
  have hball (v : ℝ) (hv : |v - S.attractor w i0| ≤ S.precision w + η) :
      Function.update (S.attractor w) i0 v ∈
        Metric.closedBall (S.attractor w) (S.precision w + η) := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrad]
    intro i
    by_cases hi : i = i0
    · subst hi
      simpa [Real.norm_eq_abs] using hv
    · simp [Function.update_of_ne hi, hrad]
  cases hf : f w
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hgw
    let x := Function.update (S.attractor w) i0 (S.attractor w i0 + (S.precision w + η))
    have hrx : S.readout x = false := by
      rw [← hf]
      exact hread w x (hball _ (by rw [add_sub_cancel_left, abs_of_nonneg hrad]))
    have htrue : S.readout x = true := by
      rw [hhead]
      refine decide_eq_true ?_
      simp only [x, Function.update_self]
      linarith
    exact Bool.false_ne_true (hrx.symm.trans htrue)
  · simp only [hf, ↓reduceIte] at hgw
    let x := Function.update (S.attractor w) i0 (S.attractor w i0 - (S.precision w + η))
    have hrx : S.readout x = true := by
      rw [← hf]
      exact hread w x (hball _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hrad]))
    have hfalse : S.readout x = false := by
      rw [hhead]
      refine decide_eq_false ?_
      simp only [x, Function.update_self]
      linarith
    exact Bool.false_ne_true (hfalse.symm.trans hrx)

/-- Semantic threshold-margin check 1: no `ContinuousTimeSystem` with coordinate-0 threshold
readout and `{0, 1}`-valued attractors can let its precision radius approach `1 / 2` as
`1 / 2 - 1 / 2 ^ (w.length + 3)` and still satisfy `ComputesFun`. -/
theorem no_system_with_vanishing_precisionMargin (D : UniformityDiscipline)
    (f : List Bool → Bool) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      S.decode = (fun bs => bs.headD false) ∧
      (∀ w, S.attractor w ⟨0, S.dim_pos _⟩ = if f w then 1 else 0) ∧
      (∀ w, S.precision w = 1 / 2 - 1 / (2 : ℝ) ^ (w.length + 3)) ∧
      S.ComputesFun f := by
  rintro ⟨S, hdec, hatt, hprec, hcomp⟩
  refine not_computesFun_of_vanishing_coord0_margin S f hdec (fun w => ?_) hcomp
  rw [hatt w, hprec w]
  cases f w <;> norm_num

/-- Semantic threshold-margin check 2: even with constant precision `1 / 4`, no
`ContinuousTimeSystem` with coordinate-0 threshold readout can place its coordinate-0 attractors at
`1 / 2 ± (1 / 4 + 1 / 2 ^ (w.length + 3))` and still satisfy `ComputesFun`. -/
theorem no_system_with_vanishing_attractorMargin (D : UniformityDiscipline)
    (f : List Bool → Bool) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      S.decode = (fun bs => bs.headD false) ∧
      (∀ w, S.precision w = 1 / 4) ∧
      (∀ w, S.attractor w ⟨0, S.dim_pos _⟩ =
        if f w then 1 / 2 + (1 / 4 + 1 / (2 : ℝ) ^ (w.length + 3))
        else 1 / 2 - (1 / 4 + 1 / (2 : ℝ) ^ (w.length + 3))) ∧
      S.ComputesFun f := by
  rintro ⟨S, hdec, hprec, hatt, hcomp⟩
  refine not_computesFun_of_vanishing_coord0_margin S f hdec (fun w => ?_) hcomp
  rw [hatt w, hprec w]
  cases f w <;> norm_num

/-- Concrete separation witness for `ComputesFun`'s uniform readout margin: modifying
`firstBitSystem` to set `precision w = 1 / 2 - 1 / 2 ^ (w.length + 3)` yields a valid
`ContinuousTimeSystem` whose readout agrees with `indicator firstBitLang` on every
`haltingRegion w`, yet which fails `ComputesFun (indicator firstBitLang)`. -/
private example :
    ∃ S : ContinuousTimeSystem encBits encBool ac0Discipline,
      (∀ w, ∀ x ∈ S.haltingRegion w, S.readout x = indicator firstBitLang w) ∧
      ¬ S.ComputesFun (indicator firstBitLang) := by
  let S : ContinuousTimeSystem encBits encBool ac0Discipline :=
    { firstBitSystem with
      precision := fun w => 1 / 2 - 1 / (2 : ℝ) ^ (w.length + 3)
      precision_lt_half := fun w => by
        have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (w.length + 3) := by positivity
        linarith
      exists_precisionLowerBound := ⟨3 / 8, by norm_num, fun w => by
        have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (w.length + 3) := by
          exact_mod_cast (show 2 ^ 3 ≤ 2 ^ (w.length + 3) from
            Nat.pow_le_pow_right (by omega) (by omega))
        have hdiv : 1 / (2 : ℝ) ^ (w.length + 3) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) hpow
        linarith⟩ }
  refine ⟨S, fun w x hx => ?_, ?_⟩
  · exact firstBit_readout_eq_of_mem_closedBall w (S.precision_lt_half w) hx
  · exact not_computesFun_of_vanishing_coord0_margin S (indicator firstBitLang) rfl fun w => by
      have hind : indicator firstBitLang w = w.headD false := by simp [indicator, firstBitLang]
      rw [hind]
      dsimp only [S, firstBitSystem, firstBitAttractor, firstBitParams]
      cases w.headD false <;> norm_num

/-! ### Part 3: The `MAX` replicator flow -/

/-- Evaluation formula for `maxVectorField m` when `2 ≤ m`. -/
theorem evalField_maxVectorField {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (x : Fin m → ℝ)
    (i : Fin m) :
    evalField (maxVectorField m) c x i = x i * ((c i : ℝ) - ∑ j : Fin m, (c j : ℝ) * x j) := by
  have hne : m ≠ 1 := by omega
  simp [evalField, maxVectorField, hne, VectorFieldExpr.eval]

/-- `maxVectorField` has constant `AC⁰` unbounded-sum algebraic depth (`≤ 5`). -/
theorem hasFormulaDepth_ac0_maxVectorField :
    ac0Discipline.HasFormulaDepth maxVectorField := by
  refine ⟨5, fun m i => ?_⟩
  simp only [ac0Discipline, Bool.false_eq_true, ↓reduceIte, mul_one]
  by_cases h1 : m = 1
  · simp [maxVectorField, h1, VectorFieldExpr.sub, VectorFieldExpr.depth]
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.depth,
      max_self, zero_add]
    have hsup : Finset.univ.sup (fun _ : Fin m => (1 : ℕ)) ≤ 1 := Finset.sup_le fun _ _ => le_rfl
    have h3 : Finset.univ.sup (fun _ : Fin m => (1 : ℕ)) + 1 + 1 ≤ 3 := by omega
    exact Nat.succ_le_succ (max_le (Nat.zero_le _)
      (Nat.succ_le_succ (max_le (Nat.zero_le _) h3)))

private noncomputable def maxPoly (m : ℕ) (i : Fin m) : MvPolynomial (Fin m ⊕ Fin m) ℚ :=
  MvPolynomial.X (Sum.inl i) *
    (MvPolynomial.X (Sum.inr i) -
      ∑ r : Fin m, MvPolynomial.X (Sum.inr r) * MvPolynomial.X (Sum.inl r))

private theorem eval₂_maxPoly {m : ℕ} (i : Fin m) (v : Fin m → ℚ) :
    MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun a => MvPolynomial.C (v a)) MvPolynomial.X)
      (maxPoly m i) =
    MvPolynomial.C (v i) *
      (MvPolynomial.X i - ∑ r : Fin m, MvPolynomial.C (v r) * MvPolynomial.X r) := by
  simp only [maxPoly, sub_eq_add_neg, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_neg, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X, Sum.elim_inl,
    Sum.elim_inr]
  congr 3
  exact Finset.sum_congr rfl fun r _ => mul_comm (MvPolynomial.X r) (MvPolynomial.C (v r))

/-- Every coordinate of `maxVectorField m` satisfies `NoParamMultiplier`. -/
theorem noParamMultiplier_maxVectorField (m : ℕ) (i : Fin m) :
    NoParamMultiplier (maxVectorField m i).toMvPolynomial := by
  by_cases h1 : m = 1
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
      VectorFieldExpr.toMvPolynomial]
    refine noParamMultiplier_of_eval_state_eq_C (fun _ => 0) one_ne_zero ?_
    simp [sub_eq_add_neg]
  · have hm2 : 2 ≤ m := by have := i.isLt; omega
    obtain ⟨j, hji⟩ : ∃ j : Fin m, j ≠ i :=
      if hi0 : i.val = 0 then
        ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      else
        ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial,
      VectorFieldExpr.toMvPolynomial_sub]
    change NoParamMultiplier (maxPoly m i)
    refine noParamMultiplier_of_two_distinct_params hji.symm
      (Pi.single i (1 / 2)) (Pi.single i 1 + Pi.single j 1)
      (c₁ := 1 / 4) (c₂ := -1) (by norm_num) (by norm_num) ?_ ?_
    · rw [eval₂_maxPoly, Finset.sum_eq_single i (fun r _ hri => by simp [Pi.single_eq_of_ne hri])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp only [Pi.single_eq_same]
      have hq : MvPolynomial.C (σ := Fin m) (1 / 2 : ℚ) * (1 - MvPolynomial.C (1 / 2 : ℚ)) =
          MvPolynomial.C (1 / 4 : ℚ) := by
        rw [← map_one MvPolynomial.C, ← map_sub, ← map_mul]
        norm_num
      calc MvPolynomial.C (1 / 2 : ℚ) *
            (MvPolynomial.X i - MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X i)
          = MvPolynomial.C (1 / 2 : ℚ) * (1 - MvPolynomial.C (1 / 2 : ℚ)) * MvPolynomial.X i := by
            ring
        _ = MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.X i := by rw [hq]
    · rw [eval₂_maxPoly]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm, add_zero, map_one,
        one_mul, map_add, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i (fun r _ hri => by simp [Pi.single_eq_of_ne hri])
          (fun h => absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single j (fun r _ hrj => by simp [Pi.single_eq_of_ne hrj])
          (fun h => absurd (Finset.mem_univ j) h)]
      simp [map_neg]

/-- **`maxVectorField` satisfies `IsElementaryFamily`** across all dimensions `m`: constants lie in
`{1}`, total degree is at most `3`, every monomial coefficient has absolute value at most `1`, and
`NoParamMultiplier` holds on every coordinate. -/
theorem isElementaryFamily_maxVectorField : IsElementaryFamily maxVectorField where
  exists_constSet := ⟨{1}, fun m i => by
    by_cases h1 : m = 1
    · simp [maxVectorField, h1, VectorFieldExpr.consts]
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.consts,
        Finset.empty_union, Finset.union_empty]
      intro x hx
      simp at hx⟩
  exists_degBound := ⟨3, fun m i => by
    by_cases h1 : m = 1 <;>
      simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
        VectorFieldExpr.toMvPolynomial] <;> total_degree⟩
  exists_coeffBound := ⟨1, zero_le_one, fun m i s => by
    by_cases h1 : m = 1
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
        VectorFieldExpr.toMvPolynomial]
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial,
        VectorFieldExpr.toMvPolynomial_sub]
      change |(maxPoly m i).coeff s| ≤ 1
      simp only [maxPoly, mul_sub, Finset.mul_sum, AddMonoidAlgebra.coeff_sub, sub_apply,
        MvPolynomial.coeff_sum]
      have hterm1 : (MvPolynomial.X (R := ℚ) (Sum.inl i) * MvPolynomial.X (Sum.inr i)).coeff s =
          if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s then 1 else 0 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.coeff_monomial]
        exact if_congr eq_comm rfl rfl
      have hterm2 (j : Fin m) :
          (MvPolynomial.X (R := ℚ) (Sum.inl i) *
            (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl j))).coeff s =
          if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
              Finsupp.single (Sum.inl j) 1 = s then 1 else 0 := by
        rw [← mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
          MvPolynomial.coeff_monomial]
        exact if_congr eq_comm rfl rfl
      simp_rw [hterm1, hterm2]
      have ha : (0 : ℚ) ≤ (if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s
          then 1 else 0) ∧
          (if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s
            then (1 : ℚ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hb0 : 0 ≤ ∑ j : Fin m, if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
          Finsupp.single (Sum.inl j) 1 = s then (1 : ℚ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hb1 : (∑ j : Fin m, if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
          Finsupp.single (Sum.inl j) 1 = s then (1 : ℚ) else 0) ≤ 1 := by
        by_cases hEx : ∃ j₀ : Fin m, Finsupp.single (Sum.inl i) 1 +
            Finsupp.single (Sum.inr j₀) 1 + Finsupp.single (Sum.inl j₀) 1 = s
        · obtain ⟨j₀, hj₀⟩ := hEx
          rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀) fun j _ hjne =>
            ite_eq_right fun hj => by
              have h := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ => f (Sum.inr j))
                (hj.trans hj₀.symm)
              simp [hjne.symm] at h]
          simp [hj₀]
        · push Not at hEx
          simp [hEx]
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
  noParamMul := noParamMultiplier_maxVectorField

/-! #### Exact general flow `maxFlow` and unconditional full-basin attraction -/

/-- Exact denominator `1 - ∑ x₀ + ∑ x₀_j * exp (c_j * t)` of the general `MAX` replicator flow. -/
@[expose] noncomputable def maxFlowDenom {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) (t : ℝ) : ℝ :=
  1 - ∑ j : Fin m, x₀ j + ∑ j : Fin m, x₀ j * Real.exp ((c j : ℝ) * t)

/-- Exact closed-form solution of the `MAX` replicator ODE for an arbitrary initial state `x₀`. -/
@[expose] noncomputable def maxFlow {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) (t : ℝ)
    (i : Fin m) : ℝ :=
  x₀ i * Real.exp ((c i : ℝ) * t) / maxFlowDenom c x₀ t

/-- Full-dimensional forward-invariant attracting basin of `Pi.single k 1` for the `MAX` replicator
ODE: points with `0 < x k` whose flow denominator remains strictly positive for all `t ≥ 0`. -/
@[expose] def maxBasin {m : ℕ} (c : Fin m → ℚ) (k : Fin m) : Set (Fin m → ℝ) :=
  {x | 0 < x k ∧ ∀ t : ℝ, 0 ≤ t → 0 < maxFlowDenom c x t}

/-- Closed-form softmax trajectory `x_i(t) = exp (c_i * t) / ∑_j exp (c_j * t)` for the `MAX`
replicator ODE starting from the uniform simplex center `(1 / m, ..., 1 / m)`. -/
@[expose] noncomputable def maxTrajectory {m : ℕ} (c : Fin m → ℚ) (t : ℝ) (i : Fin m) : ℝ :=
  Real.exp ((c i : ℝ) * t) / ∑ j : Fin m, Real.exp ((c j : ℝ) * t)

private theorem sum_exp_pos {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    0 < ∑ j : Fin m, Real.exp ((c j : ℝ) * t) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- At `t = 0`, `maxFlow c x₀ 0 = x₀`. -/
theorem maxFlow_zero {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) :
    maxFlow c x₀ 0 = x₀ := by
  ext i
  simp [maxFlow, maxFlowDenom, Real.exp_zero]

/-- Starting from the uniform center `(1 / m, ..., 1 / m)`, `maxFlow` agrees with
`maxTrajectory`. -/
theorem maxFlow_uniform_eq_maxTrajectory {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    maxFlow c (fun _ => ((m : ℝ))⁻¹) t = maxTrajectory c t := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext i
  have hden : maxFlowDenom c (fun _ => ((m : ℝ))⁻¹) t =
      ((m : ℝ))⁻¹ * ∑ j : Fin m, Real.exp ((c j : ℝ) * t) := by
    simp only [maxFlowDenom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm0, sub_self, zero_add, ← Finset.mul_sum]
  rw [maxFlow, maxTrajectory, hden, mul_div_mul_left _ _ (inv_ne_zero hm0)]

/-- Exact semigroup law for `maxFlowDenom`: `D(maxFlow c x₀ s, t) = D(x₀, s + t) / D(x₀, s)`. -/
theorem maxFlowDenom_maxFlow {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) {s : ℝ}
    (hs : maxFlowDenom c x₀ s ≠ 0) (t : ℝ) :
    maxFlowDenom c (maxFlow c x₀ s) t = maxFlowDenom c x₀ (s + t) / maxFlowDenom c x₀ s := by
  unfold maxFlowDenom maxFlow
  simp only [← Finset.sum_div, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, ← mul_add]
  have h1 : 1 - (∑ j : Fin m, x₀ j * Real.exp ((c j : ℝ) * s)) / maxFlowDenom c x₀ s =
      (1 - ∑ j : Fin m, x₀ j) / maxFlowDenom c x₀ s := by
    rw [eq_div_iff hs, sub_mul, one_mul, div_mul_cancel₀ _ hs]
    unfold maxFlowDenom
    ring
  rw [h1, ← add_div]
  rfl

/-- **`maxFlow c x₀` solves the `MAX` replicator ODE** on `[0, ∞)` whenever `maxFlowDenom > 0`. -/
theorem isIntegralCurveOn_maxFlow {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (x₀ : Fin m → ℝ)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < maxFlowDenom c x₀ t) :
    IsIntegralCurveOn (maxFlow c x₀) (fun _ => evalField (maxVectorField m) c) (Set.Ici 0) := by
  intro t ht
  refine (hasDerivAt_pi.mpr fun i => ?_).hasDerivWithinAt
  dsimp only
  rw [evalField_maxVectorField hm]
  have hZ : maxFlowDenom c x₀ t ≠ 0 := (hpos t ht).ne'
  have hexp (j : Fin m) : HasDerivAt (fun s : ℝ => x₀ j * Real.exp ((c j : ℝ) * s))
      (x₀ j * (Real.exp ((c j : ℝ) * t) * (c j : ℝ))) t :=
    ((Real.hasDerivAt_exp ((c j : ℝ) * t)).comp t (hasDerivAt_const_mul (c j : ℝ))).const_mul (x₀ j)
  have hden : HasDerivAt (maxFlowDenom c x₀)
      (∑ j : Fin m, x₀ j * (Real.exp ((c j : ℝ) * t) * (c j : ℝ))) t :=
    (HasDerivAt.fun_sum fun j _ => hexp j).const_add (1 - ∑ j : Fin m, x₀ j)
  refine ((hexp i).div hden hZ).congr_deriv ?_
  simp only [maxFlow]
  set Z := maxFlowDenom c x₀ t
  have hsum : ∑ j : Fin m, (c j : ℝ) * (x₀ j * Real.exp ((c j : ℝ) * t) / Z) =
      (∑ j : Fin m, x₀ j * (Real.exp ((c j : ℝ) * t) * (c j : ℝ))) / Z := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  field_simp [hZ]

/-- The open standard simplex `openSimplex m` lies inside `maxBasin c k`. -/
theorem openSimplex_subset_maxBasin {m : ℕ} (c : Fin m → ℚ) (k : Fin m) :
    openSimplex m ⊆ maxBasin c k := by
  rintro x ⟨hpos, hsum⟩
  refine ⟨hpos k, fun t _ => ?_⟩
  simp only [maxFlowDenom, hsum, sub_self, zero_add]
  exact Finset.sum_pos (fun j _ => mul_pos (hpos j) (Real.exp_pos _)) ⟨k, Finset.mem_univ k⟩

/-- An open ball of radius `1 / (4 * m)` around `Pi.single k 1` lies inside `maxBasin c k`,
establishing that `maxBasin c k ∈ nhds (Pi.single k 1)`. -/
theorem ball_subset_maxBasin {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hck : (0 : ℝ) < (c k : ℝ)) (hmax : ∀ j : Fin m, j ≠ k → (c j : ℝ) ≤ (c k : ℝ)) :
    Metric.ball (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) (1 / (4 * (m : ℝ))) ⊆ maxBasin c k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by have := k.isLt; omega)
  have hr_pos : 0 < 1 / (4 * (m : ℝ)) := by positivity
  have hr_le : 1 / (4 * (m : ℝ)) ≤ 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (by have := k.isLt; omega)
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord (j : Fin m) :
      |x j - Pi.single (M := fun _ => ℝ) k (1 : ℝ) j| < 1 / (4 * (m : ℝ)) := by
    have hle := norm_le_pi_norm (x - Pi.single (M := fun _ => ℝ) k (1 : ℝ)) j
    rw [Pi.sub_apply, Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hx
  have hxk : 3 / 4 < x k := by
    have h := abs_lt.mp (by simpa only [Pi.single_eq_same] using hcoord k)
    linarith
  refine ⟨by linarith, fun t ht => ?_⟩
  have hdiff : -(1 / 4 : ℝ) ≤ 1 - ∑ j : Fin m, x j := by
    have h1 : (1 : ℝ) - ∑ j : Fin m, x j =
        ∑ j : Fin m, (Pi.single (M := fun _ => ℝ) k (1 : ℝ) j - x j) := by
      simp [Finset.sum_sub_distrib]
    rw [h1]
    have hle : ∑ j : Fin m, (-(1 / (4 * (m : ℝ)))) ≤
        ∑ j : Fin m, (Pi.single (M := fun _ => ℝ) k (1 : ℝ) j - x j) :=
      Finset.sum_le_sum fun j _ => by linarith [(abs_lt.mp (hcoord j)).2]
    have hsum_r : ∑ _j : Fin m, (-(1 / (4 * (m : ℝ)))) = -(1 / 4 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    linarith
  have hrest : -((1 / 4 : ℝ) * Real.exp ((c k : ℝ) * t)) ≤
      ∑ j ∈ Finset.univ.erase k, x j * Real.exp ((c j : ℝ) * t) := by
    have hterm (j : Fin m) (hjk : j ≠ k) :
        -(1 / (4 * (m : ℝ))) * Real.exp ((c k : ℝ) * t) ≤ x j * Real.exp ((c j : ℝ) * t) := by
      have hxj : -(1 / (4 * (m : ℝ))) < x j := by
        simpa [Pi.single_eq_of_ne hjk] using (abs_lt.mp (hcoord j)).1
      have hexp_le : Real.exp ((c j : ℝ) * t) ≤ Real.exp ((c k : ℝ) * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hmax j hjk) ht)
      nlinarith [Real.exp_pos ((c j : ℝ) * t)]
    have hsum1 := Finset.sum_le_sum (s := Finset.univ.erase k) fun j hj =>
      hterm j (Finset.ne_of_mem_erase hj)
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp))
    have hmul : ((Finset.univ.erase k).card : ℝ) * (1 / (4 * (m : ℝ))) ≤ 1 / 4 := by
      calc ((Finset.univ.erase k).card : ℝ) * (1 / (4 * (m : ℝ)))
          ≤ (m : ℝ) * (1 / (4 * (m : ℝ))) := mul_le_mul_of_nonneg_right hcard hr_pos.le
        _ = 1 / 4 := by field_simp [hm_pos.ne']
    nlinarith [Real.exp_pos ((c k : ℝ) * t)]
  have hexpk : (1 : ℝ) ≤ Real.exp ((c k : ℝ) * t) := Real.one_le_exp (mul_nonneg hck.le ht)
  have hsp := (Finset.add_sum_erase Finset.univ
    (fun j : Fin m => x j * Real.exp ((c j : ℝ) * t)) (Finset.mem_univ k)).symm
  rw [maxFlowDenom, hsp]
  nlinarith

/-- **Tail exponential convergence bound for `maxFlow`**: once `t ≥ log (2 * S₀ / x₀ k + 1)`,
the general flow `maxFlow c x₀ t` approaches `Pi.single k 1` at rate `exp (-t)`. -/
theorem maxFlow_norm_sub_le_of_large {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hck : (1 : ℝ) ≤ (c k : ℝ)) (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ))
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ maxBasin c k) {t : ℝ} (ht : 0 ≤ t)
    (hSe : (|1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|) * Real.exp (-t) ≤
      x₀ k / 2) :
    ‖maxFlow c x₀ t - Pi.single (M := fun _ => ℝ) k (1 : ℝ)‖ ≤
      (2 * (|1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|) / x₀ k) *
        Real.exp (-t) := by
  set S₀ : ℝ := |1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|
  have hS₀ : 0 ≤ S₀ := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hxk_pos : 0 < x₀ k := hx₀.1
  have htail : |(1 - ∑ j : Fin m, x₀ j) + ∑ j ∈ Finset.univ.erase k,
      x₀ j * Real.exp ((c j : ℝ) * t)| ≤ S₀ * Real.exp (((c k : ℝ) - 1) * t) := by
    have h1 : |1 - ∑ j : Fin m, x₀ j| ≤
        |1 - ∑ j : Fin m, x₀ j| * Real.exp (((c k : ℝ) - 1) * t) :=
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg (by linarith) ht))
    have h2 : |∑ j ∈ Finset.univ.erase k, x₀ j * Real.exp ((c j : ℝ) * t)| ≤
        (∑ j ∈ Finset.univ.erase k, |x₀ j|) * Real.exp (((c k : ℝ) - 1) * t) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith [hgap j (Finset.ne_of_mem_erase hj)]) ht))
        (abs_nonneg _)
    exact (abs_add_le _ _).trans (by linarith)
  have hsp : ∑ j : Fin m, x₀ j * Real.exp ((c j : ℝ) * t) =
      x₀ k * Real.exp ((c k : ℝ) * t) +
        ∑ j ∈ Finset.univ.erase k, x₀ j * Real.exp ((c j : ℝ) * t) :=
    (Finset.add_sum_erase Finset.univ (fun j : Fin m => x₀ j * Real.exp ((c j : ℝ) * t))
      (Finset.mem_univ k)).symm
  have hden_lo : x₀ k / 2 * Real.exp ((c k : ℝ) * t) ≤ maxFlowDenom c x₀ t := by
    have hprod : S₀ * Real.exp (((c k : ℝ) - 1) * t) =
        S₀ * Real.exp (-t) * Real.exp ((c k : ℝ) * t) := by
      rw [mul_assoc, ← Real.exp_add, show -t + (c k : ℝ) * t = ((c k : ℝ) - 1) * t by ring]
    have habs := (abs_le.mp htail).1
    rw [maxFlowDenom, hsp]
    nlinarith [Real.exp_pos ((c k : ℝ) * t)]
  have hdiv : S₀ * Real.exp (((c k : ℝ) - 1) * t) / maxFlowDenom c x₀ t ≤
      (2 * S₀ / x₀ k) * Real.exp (-t) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo).trans_eq ?_
    rw [show ((c k : ℝ) - 1) * t = (c k : ℝ) * t + (-t) by ring, Real.exp_add]
    field_simp [hxk_pos.ne', (Real.exp_pos ((c k : ℝ) * t)).ne']
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine le_trans ?_ hdiv
  by_cases hik : i = k
  · subst hik
    have hsub : maxFlow c x₀ t i - 1 = -((1 - ∑ j : Fin m, x₀ j) +
        ∑ j ∈ Finset.univ.erase i, x₀ j * Real.exp ((c j : ℝ) * t)) / maxFlowDenom c x₀ t := by
      rw [maxFlow, div_sub_one (hx₀.2 t ht).ne', maxFlowDenom, hsp]
      ring
    rw [Pi.single_eq_same, hsub, abs_div, abs_neg, abs_of_pos (hx₀.2 t ht)]
    exact div_le_div_of_nonneg_right htail (hx₀.2 t ht).le
  · rw [Pi.single_eq_of_ne hik, sub_zero, maxFlow, abs_div, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (hx₀.2 t ht)]
    refine div_le_div_of_nonneg_right ?_ (hx₀.2 t ht).le
    have hi_le : |x₀ i| ≤ S₀ := le_trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (x₀ j))
        (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩))
      (le_add_of_nonneg_left (abs_nonneg _))
    exact mul_le_mul hi_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hgap i hik]) ht))
      (Real.exp_pos _).le hS₀

/-- **Unconditional full-basin exponential attraction for `MAX`**: for every `m ≥ 2` and every
positive parameter vector `c` with unique maximum `k` and gap `c_j + 1 ≤ c_k` (`j ≠ k`, `1 ≤ c_k`),
`maxBasin c k` is a full-dimensional forward-invariant exponentially attracting basin for
`Pi.single k 1`. -/
theorem attractsExponentiallyOn_maxBasin {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (k : Fin m)
    (hck : (1 : ℝ) ≤ (c k : ℝ)) (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) :
    AttractsExponentiallyOn (evalField (maxVectorField m) c) (maxBasin c k)
      (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) where
  region_mem_nhds := Filter.mem_of_superset
    (Metric.ball_mem_nhds _ (by positivity : 0 < 1 / (4 * (m : ℝ))))
    (ball_subset_maxBasin c k (by linarith) fun j hjk => by linarith [hgap j hjk])
  fixedPoint := by
    ext i
    rw [evalField_maxVectorField hm]
    have hsum : ∑ j : Fin m, (c j : ℝ) * Pi.single (M := fun _ => ℝ) k (1 : ℝ) j = (c k : ℝ) := by
      rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne hjk])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp
    by_cases hik : i = k <;> simp [hik, hsum]
  forwardInvariant x₀ hx₀ := by
    have hsol := isIntegralCurveOn_maxFlow hm c x₀ hx₀.2
    refine ⟨maxFlow c x₀, maxFlow_zero c x₀, hsol, fun s hs => ?_, fun _ h0 hη =>
      eqOn_Ici_of_contDiff (contDiff_evalField (maxVectorField m) c)
        hη hsol (h0.trans (maxFlow_zero c x₀).symm)⟩
    refine ⟨div_pos (mul_pos hx₀.1 (Real.exp_pos _)) (hx₀.2 s hs), fun t ht => ?_⟩
    rw [maxFlowDenom_maxFlow c x₀ (hx₀.2 s hs).ne' t]
    exact div_pos (hx₀.2 (s + t) (add_nonneg hs ht)) (hx₀.2 s hs)
  exponential x₀ hx₀ γ h0 hγ := by
    have huniq := eqOn_Ici_of_contDiff (contDiff_evalField (maxVectorField m) c) hγ
      (isIntegralCurveOn_maxFlow hm c x₀ hx₀.2) (by rw [h0, maxFlow_zero])
    set S₀ : ℝ := |1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|
    have hS₀ : 0 ≤ S₀ := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hxk_pos : 0 < x₀ k := hx₀.1
    set T₀ : ℝ := max 0 (Real.log (2 * S₀ / x₀ k + 1))
    have hcont : ContinuousOn (fun t => maxFlow c x₀ t - Pi.single (M := fun _ => ℝ) k (1 : ℝ))
        (Set.Icc 0 T₀) :=
      ((isIntegralCurveOn_maxFlow hm c x₀ hx₀.2).continuousOn.mono Set.Icc_subset_Ici_self).sub
        continuousOn_const
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    set C : ℝ := max (max M₀ 0 * Real.exp T₀) (2 * S₀ / x₀ k)
    refine ⟨C, 1, le_trans (by positivity) (le_max_right _ _), zero_lt_one, fun t ht => ?_⟩
    rw [huniq ht, neg_one_mul]
    by_cases htT : t ≤ T₀
    · have h1 := hM₀ t ⟨ht, htT⟩
      have h2 : Real.exp 0 ≤ Real.exp (T₀ - t) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_zero, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at h2
      have hC1 : max M₀ 0 * Real.exp T₀ ≤ C := le_max_left _ _
      nlinarith [le_max_left M₀ 0, le_max_right M₀ 0, Real.exp_pos (-t), Real.exp_pos T₀]
    · push Not at htT
      have hSe : S₀ * Real.exp (-t) ≤ x₀ k / 2 := by
        have hpos : 0 < 2 * S₀ / x₀ k + 1 := by positivity
        have hexp : 2 * S₀ / x₀ k + 1 ≤ Real.exp t := by
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.mpr ((le_max_right _ _).trans htT.le)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
        have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : (0 : ℝ) ≤ x₀ k / 2)
        have hsimp : x₀ k / 2 * (2 * S₀ / x₀ k + 1) = S₀ + x₀ k / 2 := by field_simp [hxk_pos.ne']
        linarith
      exact (maxFlow_norm_sub_le_of_large c k hck hgap hx₀ ht hSe).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-! #### Softmax trajectory bounds (`Θ(log m)` halting time) -/

/-- At `t = 0`, `maxTrajectory c 0` is the uniform point `(1 / m, ..., 1 / m)`. -/
theorem maxTrajectory_zero {m : ℕ} (c : Fin m → ℚ) (i : Fin m) :
    maxTrajectory c 0 i = ((m : ℝ))⁻¹ := by
  simp [maxTrajectory, Real.exp_zero]

/-- For every `t : ℝ`, `maxTrajectory c t` lies in the open standard simplex `openSimplex m`. -/
theorem maxTrajectory_mem_openSimplex {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    maxTrajectory c t ∈ openSimplex m := by
  have hden := sum_exp_pos hm c t
  refine ⟨fun i => div_pos (Real.exp_pos _) hden, ?_⟩
  simp only [maxTrajectory, ← Finset.sum_div]
  exact div_self hden.ne'

/-- **`maxTrajectory c` solves the `MAX` replicator ODE** on `[0, ∞)` for every `2 ≤ m`. -/
theorem isIntegralCurveOn_maxTrajectory {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) :
    IsIntegralCurveOn (maxTrajectory c) (fun _ => evalField (maxVectorField m) c) (Set.Ici 0) := by
  have hm0 : 0 < m := by omega
  have heq : maxTrajectory c = maxFlow c (fun _ => ((m : ℝ))⁻¹) :=
    funext fun t => (maxFlow_uniform_eq_maxTrajectory hm0 c t).symm
  rw [heq]
  refine isIntegralCurveOn_maxFlow hm c _ fun t _ => ?_
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hden : maxFlowDenom c (fun _ => ((m : ℝ))⁻¹) t =
      ((m : ℝ))⁻¹ * ∑ j : Fin m, Real.exp ((c j : ℝ) * t) := by
    simp only [maxFlowDenom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hmne, sub_self, zero_add, ← Finset.mul_sum]
  rw [hden]
  exact mul_pos (inv_pos.mpr (by exact_mod_cast hm0)) (sum_exp_pos hm0 c t)

/-- **Exponential convergence of `maxTrajectory`**: when `k` is a unique maximum with integer gap
`c_j + 1 ≤ c_k` for all `j ≠ k`, `‖maxTrajectory c t - Pi.single k 1‖ ≤ m * exp (-t)`. -/
theorem maxTrajectory_norm_sub_le {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖maxTrajectory c t - Pi.single k (1 : ℝ)‖ ≤ (m : ℝ) * Real.exp (-t) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by have := k.isLt; omega)
  have hden_pos : 0 < ∑ j : Fin m, Real.exp ((c j : ℝ) * t) := sum_exp_pos hm_pos c t
  have hterm_le (j : Fin m) (hjk : j ≠ k) : maxTrajectory c t j ≤ Real.exp (-t) := by
    have hk_le : Real.exp ((c k : ℝ) * t) ≤ ∑ r : Fin m, Real.exp ((c r : ℝ) * t) :=
      Finset.single_le_sum (f := fun r : Fin m => Real.exp ((c r : ℝ) * t))
        (fun r _ => (Real.exp_pos _).le) (Finset.mem_univ k)
    refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hk_le).trans ?_
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by nlinarith [hgap j hjk])
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.exp_pos _).le)]
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hik : i = k
  · subst hik
    simp only [Pi.single_eq_same]
    have hsum_one := (maxTrajectory_mem_openSimplex hm_pos c t).2
    have hcompl : 1 - maxTrajectory c t i = ∑ r ∈ Finset.univ.erase i, maxTrajectory c t r := by
      have h := Finset.add_sum_erase Finset.univ (fun r => maxTrajectory c t r) (Finset.mem_univ i)
      linarith
    have hle1 : maxTrajectory c t i ≤ 1 := by
      have hnn : (0 : ℝ) ≤ ∑ r ∈ Finset.univ.erase i, maxTrajectory c t r :=
        Finset.sum_nonneg fun r _ => (div_pos (Real.exp_pos ((c r : ℝ) * t)) hden_pos).le
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub, hcompl]
    refine (Finset.sum_le_card_nsmul _ _ _ fun r hr =>
      hterm_le r (Finset.ne_of_mem_erase hr)).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp))
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  · simp only [Pi.single_eq_of_ne hik, sub_zero]
    rw [maxTrajectory, abs_of_pos (div_pos (Real.exp_pos _) hden_pos)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm_pos
    exact (hterm_le i hik).trans (le_mul_of_one_le_left (Real.exp_pos _).le hm1)

/-- **Logarithmic upper bound on the `MAX` halting time**: for any gap `c_j + 1 ≤ c_k`,
`maxTrajectory c` enters and stays in `Metric.closedBall (Pi.single k 1) (1 / 4)` within time
`Real.log (4 * m)`. -/
theorem haltingTime_maxTrajectory_le {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) :
    haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) ≤
      Real.log (4 * (m : ℝ)) := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := k.isLt; omega))
  have h1 : (1 : ℝ) ≤ 4 * (m : ℝ) := by cast_linarith [hm]
  have hentry := entersAndStays_closedBall_of_exp_bound (C := (m : ℝ)) (α := 1) (ε := 1 / 4)
    zero_lt_one (by norm_num) fun t ht => by
      simpa only [neg_one_mul] using maxTrajectory_norm_sub_le c k hgap ht
  have hmax_eq : max (0 : ℝ) (Real.log ((m : ℝ) / (1 / 4)) / 1) = Real.log (4 * (m : ℝ)) := by
    rw [div_one, show (m : ℝ) / (1 / 4) = 4 * (m : ℝ) by ring]
    exact max_eq_right (Real.log_nonneg h1)
  rw [hmax_eq] at hentry
  exact haltingTime_le_of_entersAndStays hentry

/-- **Matching logarithmic lower bound on unit-gap `MAX` instances**: when `c_k = 2` and `c_j = 1`
for all `j ≠ k` (`m ≥ 2`), the halting time into `Metric.closedBall (Pi.single k 1) (1 / 4)` is at
least `Real.log (3 * (m - 1))`. -/
theorem le_haltingTime_maxTrajectory_unitGap {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    let c : Fin m → ℚ := fun j => if j = k then 2 else 1
    Real.log (3 * ((m : ℝ) - 1)) ≤
      haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) := by
  intro c
  have hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ) := fun j hjk => by
    simp only [c, hjk, ↓reduceIte, Rat.cast_one, Rat.cast_ofNat]
    norm_num
  have hne : {T : ℝ | EntersAndStays (maxTrajectory c)
      (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) T}.Nonempty :=
    nonempty_entersAndStays_of_convergesExponentially
      ⟨(m : ℝ), 1, Nat.cast_nonneg m, zero_lt_one, fun t ht => by
        simpa only [neg_one_mul] using maxTrajectory_norm_sub_le c k hgap ht⟩
      (by norm_num)
  have hpos : (0 : ℝ) < 3 * ((m : ℝ) - 1) := by cast_linarith [hm]
  have hlt_all : ∀ t : ℝ, t < Real.log (3 * ((m : ℝ) - 1)) →
      t ≤ haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) := by
    intro t ht
    refine le_haltingTime_of_not_mem hne fun hmem => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hk_le := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hmem k
    simp only [Pi.sub_apply, Pi.single_eq_same, Real.norm_eq_abs, abs_le] at hk_le
    have hsum : ∑ j : Fin m, Real.exp ((c j : ℝ) * t) =
        Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ j ∈ Finset.univ.erase k, Real.exp ((c j : ℝ) * t) =
          ((m : ℝ) - 1) * Real.exp t := by
        rw [Finset.sum_congr rfl (g := fun _ => Real.exp t)
            (fun j hj => by simp [c, Finset.ne_of_mem_erase hj]),
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      simp [c, hrest]
    have hden_pos : 0 < Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t := by
      rw [← hsum]
      exact sum_exp_pos (by omega) c t
    have hxk : maxTrajectory c t k =
        Real.exp (2 * t) / (Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t) := by
      simp [maxTrajectory, c, hsum]
    have hmul := (le_div_iff₀ hden_pos).mp
      (by linarith [hk_le.1, hxk] :
        (3 : ℝ) / 4 ≤ Real.exp (2 * t) / (Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t))
    have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add, two_mul]
    have hexp_lt : Real.exp t < 3 * ((m : ℝ) - 1) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr ht
    nlinarith [h2t, hmul, hexp_lt, Real.exp_pos t]
  by_contra hlt
  push Not at hlt
  linarith [hlt_all
    ((haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) +
      Real.log (3 * ((m : ℝ) - 1))) / 2) (by linarith)]

/-! #### General Jacobian spectrum, Hurwitz stability, and reference characteristic time -/

/-- Explicit Jacobian matrix of `maxVectorField m` at the vertex attractor `Pi.single k 1`:
row `k` is `-c`, while each row `i ≠ k` has `c_i - c_k` on the diagonal and `0` elsewhere. -/
@[expose] def maxJacobian (m : ℕ) (c : Fin m → ℚ) (k : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i = k then -(c j : ℝ) else if j = i then (c i : ℝ) - (c k : ℝ) else 0

private theorem jacobianMatrix_max_apply {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ)
    (x : Fin m → ℝ) (i j : Fin m) :
    jacobianMatrix (evalField (maxVectorField m) c) x i j =
      (if i = j then (c i : ℝ) - ∑ r : Fin m, (c r : ℝ) * x r else 0) - x i * (c j : ℝ) := by
  let Llin : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ r : Fin m, (c r : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun r =>
    ((c r : ℝ) - ∑ s : Fin m, (c s : ℝ) * x s) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r - (x r) • Llin
  have hfd : HasFDerivAt (evalField (maxVectorField m) c) L x := by
    rw [hasFDerivAt_pi]
    intro r
    have hfn : (fun y : Fin m → ℝ => evalField (maxVectorField m) c y r) =
        fun y => y r * ((c r : ℝ) - ∑ s : Fin m, (c s : ℝ) * y s) :=
      funext fun y => evalField_maxVectorField hm c y r
    rw [hfn]
    have hlin : HasFDerivAt (fun y : Fin m → ℝ => ∑ s : Fin m, (c s : ℝ) * y s) Llin x := by
      have : (fun y : Fin m → ℝ => ∑ s : Fin m, (c s : ℝ) * y s) = Llin := by ext y; simp [Llin]
      rw [this]; exact Llin.hasFDerivAt
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt.mul
      ((hasFDerivAt_const (c r : ℝ) x).sub hlin)).congr_fderiv ?_
    ext v
    simp only [Llin, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, add_apply, zero_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Pi.sub_apply]
    ring
  rw [jacobianMatrix_apply, hfd.fderiv]
  simp only [L, Llin, ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hsumj : ∑ r : Fin m, (c r : ℝ) * Pi.single (M := fun _ => ℝ) j (1 : ℝ) r = (c j : ℝ) := by
    rw [Finset.sum_eq_single j (fun r _ hrj => by simp [Pi.single_eq_of_ne hrj])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  rw [hsumj]
  by_cases hij : i = j <;> simp [hij, Pi.single_eq_of_ne]

/-- The Jacobian of `maxVectorField m` (`2 ≤ m`) at `Pi.single k 1` equals `maxJacobian m c k`. -/
theorem jacobianMatrix_max {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (k : Fin m) :
    jacobianMatrix (evalField (maxVectorField m) c) (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) =
      maxJacobian m c k := by
  have hsumStar : ∑ j : Fin m, (c j : ℝ) * Pi.single (M := fun _ => ℝ) k (1 : ℝ) j = (c k : ℝ) := by
    rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne hjk])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp
  ext i j
  rw [jacobianMatrix_max_apply hm c _ i j, hsumStar]
  by_cases hik : i = k
  · subst hik
    by_cases hij : i = j <;> simp [maxJacobian, hij]
  · by_cases hij : i = j
    · subst hij
      simp [maxJacobian, hik]
    · simp [maxJacobian, hik, hij, Ne.symm hij]

/-- The complex spectrum of `maxJacobian m c k` consists exactly of `-c_k` and `c_i - c_k`
(`i ≠ k`), via block-triangularization in `AcyclicStability`. -/
theorem mem_spectrum_maxJacobian_iff {m : ℕ} (c : Fin m → ℚ) (k : Fin m) {μ : ℂ} :
    μ ∈ spectrum ℂ ((maxJacobian m c k).map (algebraMap ℝ ℂ)) ↔
      ∃ i : Fin m, μ = ((if i = k then -(c k : ℝ) else (c i : ℝ) - (c k : ℝ) : ℝ) : ℂ) := by
  let b : Fin m → ℕ := fun i => if i = k then 0 else i.val + 1
  have hb_inj : Function.Injective b := fun i j h => by
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact hi.trans hj.symm
    · simp [b, hi, hj] at h
    · simp [b, hi, hj] at h
    · simp only [b, hi, hj, ↓reduceIte, add_left_inj] at h
      exact Fin.ext h
  have hbt : ((maxJacobian m c k).map (algebraMap ℝ ℂ)).BlockTriangular b := fun i j hij => by
    have hik : i ≠ k := fun h => by simp [b, h] at hij
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [maxJacobian, hik, hji]
  rw [mem_spectrum_of_blockTriangular_injective hb_inj hbt]
  exact exists_congr fun i => by by_cases hik : i = k <;> simp [maxJacobian, hik]

/-- `maxJacobian m c k` is `Cslib.ForMathlib.Matrix.IsHurwitz` whenever `0 < c_k` and `c_i < c_k`
for all `i ≠ k`. -/
theorem isHurwitz_maxJacobian {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hck : (0 : ℝ) < (c k : ℝ)) (hmax : ∀ i : Fin m, i ≠ k → (c i : ℝ) < (c k : ℝ)) :
    Cslib.ForMathlib.Matrix.IsHurwitz (maxJacobian m c k) := by
  intro μ hμ
  obtain ⟨i, rfl⟩ := (mem_spectrum_maxJacobian_iff c k).mp hμ
  rw [Complex.ofReal_re]
  by_cases hik : i = k
  · simp [hik, hck]
  · simp only [hik, ↓reduceIte]
    linarith [hmax i hik]

/-- Spectral radius bound for `maxJacobian m c k` when `0 ≤ c_i ≤ c_k ≤ B` for all `i`. -/
theorem norm_le_of_mem_spectrum_maxJacobian {m : ℕ} (c : Fin m → ℚ) (k : Fin m) {B : ℝ}
    (hnonneg : ∀ i : Fin m, (0 : ℝ) ≤ (c i : ℝ)) (hB : (c k : ℝ) ≤ B)
    (hmax : ∀ i : Fin m, (c i : ℝ) ≤ (c k : ℝ))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((maxJacobian m c k).map (algebraMap ℝ ℂ))) :
    ‖μ‖ ≤ B := by
  obtain ⟨i, rfl⟩ := (mem_spectrum_maxJacobian_iff c k).mp hμ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]
    constructor <;> linarith [hnonneg k, hB]
  · simp only [hik, ↓reduceIte]
    constructor <;> linarith [hnonneg i, hB, hmax i]

/-- Fixed 2-element reference instance `[1, 2]` (unique maximum at index `1`) for the `MAX` flow. -/
@[expose] def maxRefInstance : MaxInstance where
  entries := [1, 2]
  two_le_length := le_rfl
  pos i := by fin_cases i <;> decide
  maxIdx := 1
  strict_max j hj := by fin_cases j <;> simp_all

private theorem characteristicTime_maxJacobian_two (c : Fin 2 → ℚ)
    (h0 : c 0 + 1 = c 1) (hc1 : (1 : ℝ) ≤ (c 1 : ℝ)) :
    characteristicTime
      (jacobianMatrix (evalField (maxVectorField 2) c)
        (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ)))
      (by omega) = 1 := by
  rw [characteristicTime_eq, spectralDecayRate_eq]
  have hjac : jacobianMatrix (evalField (maxVectorField 2) c)
      (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ)) = maxJacobian 2 c 1 :=
    jacobianMatrix_max le_rfl c 1
  have hc01 : (c 0 : ℝ) - (c 1 : ℝ) = -1 := by cast_linarith
  have hset : eigenvalueNegReals
      (jacobianMatrix (evalField (maxVectorField 2) c)
        (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ))) = {1, (c 1 : ℝ)} := by
    ext r
    rw [mem_eigenvalueNegReals_iff, hjac]
    simp only [mem_spectrum_maxJacobian_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨μ, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · simp [hc01]
      · simp
    · rintro (rfl | rfl)
      · exact ⟨(-1 : ℝ), ⟨0, by simp [hc01]⟩, by norm_num⟩
      · exact ⟨(-(c 1 : ℝ) : ℂ), ⟨1, by simp⟩, by simp⟩
  have hmin : (eigenvalueNegReals
      (jacobianMatrix (evalField (maxVectorField 2) c)
        (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ)))).min'
      (eigenvalueNegReals_nonempty _ (by omega)) = 1 := by
    refine le_antisymm (Finset.min'_le _ 1 (by rw [hset]; simp))
      (Finset.le_min' _ _ _ fun r hr => ?_)
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> linarith
  rw [hmin, inv_one]

/-- The reference characteristic time of the `MAX` flow at `[1, 2]` is `1`. -/
theorem characteristicTime_maxRefJacobian :
    characteristicTime
      (jacobianMatrix (evalField (maxVectorField 2) (maxParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ)))
      (by omega) = 1 :=
  characteristicTime_maxJacobian_two (maxParams maxRefInstance)
    (by
      simp [maxParams, maxRefInstance]
      norm_num)
    (by simp [maxParams, maxRefInstance])

/-- The reference characteristic time of the `{2, 3}`-indicator `MAX` flow at `[1, 2]` is `1`. -/
theorem characteristicTime_maxRefIndicatorJacobian :
    characteristicTime
      (jacobianMatrix (evalField (maxVectorField 2) (maxIndicatorParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ)))
      (by omega) = 1 :=
  characteristicTime_maxJacobian_two (maxIndicatorParams maxRefInstance)
    (by
      simp [maxIndicatorParams, maxRefInstance]
      norm_num)
    (by simp [maxIndicatorParams, maxRefInstance])

/-! #### Threshold readout and unconditional `MAX` in `FCLOG` and `CLOG` -/

/-- Quantized threshold readout for `MAX`: index of the first `1 / 2`-thresholded coordinate bit,
matching `ContinuousTimeSystem.readout` with decoder `List.findIdx id`. -/
@[expose] noncomputable def maxReadout {m : ℕ} (x : Fin m → ℝ) : ℕ :=
  (thresholdBits x).findIdx id

/-- On any closed ball of radius `r < 1 / 2` around `Pi.single k 1`, `maxReadout` recovers
`k.val`. -/
theorem maxReadout_eq_of_mem_closedBall {m : ℕ} (k : Fin m) {r : ℝ} (hr : r < 1 / 2)
    {x : Fin m → ℝ}
    (hx : x ∈ Metric.closedBall (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) r) :
    maxReadout x = k.val := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have hcoord (i : Fin m) : |x i - Pi.single (M := fun _ => ℝ) k (1 : ℝ) i| ≤ r := by
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hr0).mp hx i
  have hk_true : decide (1 / 2 ≤ x k) = true :=
    decide_eq_true (by linarith [(abs_le.mp (by simpa using hcoord k)).1])
  have hother (j : Fin m) (hjk : j ≠ k) : decide (1 / 2 ≤ x j) = false :=
    decide_eq_false (by
      linarith [(abs_le.mp (by simpa [Pi.single_eq_of_ne hjk] using hcoord j)).2])
  unfold maxReadout thresholdBits
  rw [List.findIdx_eq (by simp [k.isLt])]
  refine ⟨by simpa using hk_true, fun j hj => ?_⟩
  have hjk : (⟨j, by omega⟩ : Fin m) ≠ k := fun h => by
    have := congrArg Fin.val h
    dsimp at this
    omega
  simpa using hother ⟨j, by omega⟩ hjk

private theorem max_length_eq (a : MaxInstance) : max a.entries.length 1 = a.entries.length := by
  have := a.two_le_length
  exact max_eq_left (by omega)

private theorem max_cast_attracts (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    (hc1 : ∀ i, (1 : ℚ) ≤ c i) (hc_gap : ∀ j ≠ a.maxIdx, c j + 1 ≤ c a.maxIdx)
    {n : ℕ} (hn : n = a.entries.length) :
    AttractsExponentiallyOn (evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
      {x | (fun i => x (Fin.cast hn.symm i)) ∈ maxBasin c a.maxIdx}
      (fun i => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) := by
  subst hn
  have hck : (1 : ℝ) ≤ (c a.maxIdx : ℝ) := by exact_mod_cast hc1 a.maxIdx
  have hgap : ∀ j : Fin a.entries.length, j ≠ a.maxIdx →
      (c j : ℝ) + 1 ≤ (c a.maxIdx : ℝ) := fun j hjk => by exact_mod_cast hc_gap j hjk
  exact attractsExponentiallyOn_maxBasin a.two_le_length c a.maxIdx hck hgap

private theorem max_cast_hurwitz (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    (hc0 : ∀ i, (0 : ℚ) < c i) (hc_lt : ∀ i ≠ a.maxIdx, c i < c a.maxIdx)
    {n : ℕ} (hn : n = a.entries.length) :
    Cslib.ForMathlib.Matrix.IsHurwitz
      (jacobianMatrix (evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
        (fun i => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i))) := by
  subst hn
  simp only [Fin.cast_refl, id_eq]
  rw [jacobianMatrix_max a.two_le_length]
  exact isHurwitz_maxJacobian c a.maxIdx (by exact_mod_cast hc0 a.maxIdx)
    fun i hi => by exact_mod_cast hc_lt i hi

private theorem max_cast_spectral (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    (hc_le : ∀ i, c i ≤ c a.maxIdx) {n : ℕ} (hn : n = a.entries.length) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((jacobianMatrix
      (evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
      (fun i => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i))).map
        (algebraMap ℝ ℂ))) :
    ‖μ‖ ≤ (B : ℝ) := by
  subst hn
  simp only [Fin.cast_refl, id_eq] at hμ
  rw [jacobianMatrix_max a.two_le_length] at hμ
  exact norm_le_of_mem_spectrum_maxJacobian c a.maxIdx (fun i => by exact_mod_cast hc0 i)
    (by exact_mod_cast hcB a.maxIdx) (fun i => by exact_mod_cast hc_le i) hμ

private theorem maxTrajectory_weighted_sum_bounds {m : ℕ} (hm : 2 ≤ m)
    (c : Fin m → ℚ) (B : ℕ) (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ)) (t : ℝ) :
    (0 : ℝ) ≤ ∑ r : Fin m, (c r : ℝ) * maxTrajectory c t r ∧
      ∑ r : Fin m, (c r : ℝ) * maxTrajectory c t r ≤ (B : ℝ) := by
  have hsimp := maxTrajectory_mem_openSimplex (by omega) c t
  refine ⟨Finset.sum_nonneg fun r _ => mul_nonneg (by exact_mod_cast hc0 r) (hsimp.1 r).le, ?_⟩
  calc ∑ r : Fin m, (c r : ℝ) * maxTrajectory c t r
      ≤ ∑ r : Fin m, (B : ℝ) * maxTrajectory c t r :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcB r) (hsimp.1 r).le
    _ = (B : ℝ) * ∑ r : Fin m, maxTrajectory c t r := (Finset.mul_sum ..).symm
    _ = (B : ℝ) := by rw [hsimp.2, mul_one]

private theorem max_cast_jacobianL1 (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    {n : ℕ} (hn : n = a.entries.length) (t : ℝ) (j : Fin n) :
    ∑ i : Fin n, |jacobianMatrix (evalField (maxVectorField n) (fun r => c (Fin.cast hn r)))
      (fun r => maxTrajectory c t (Fin.cast hn r)) i j| ≤ 2 * (B : ℝ) := by
  subst hn
  simp only [Fin.cast_refl, id_eq]
  have hsimp := maxTrajectory_mem_openSimplex (by have := a.two_le_length; omega) c t
  obtain ⟨havg_lo, havg_hi⟩ := maxTrajectory_weighted_sum_bounds a.two_le_length c B hc0 hcB t
  have hcj0 : (0 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc0 j
  have hcjB : (c j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcB j
  calc ∑ i : Fin a.entries.length, |jacobianMatrix (evalField (maxVectorField a.entries.length) c)
          (maxTrajectory c t) i j|
      ≤ ∑ i : Fin a.entries.length,
          ((if i = j then |(c i : ℝ) - ∑ r : Fin a.entries.length, (c r : ℝ) * maxTrajectory c t r|
            else 0) + maxTrajectory c t i * (c j : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [jacobianMatrix_max_apply a.two_le_length c (maxTrajectory c t) i j]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · split_ifs <;> simp
        · rw [abs_of_nonneg (mul_nonneg (hsimp.1 i).le hcj0)]
    _ = |(c j : ℝ) - ∑ r : Fin a.entries.length, (c r : ℝ) * maxTrajectory c t r| +
          (∑ i : Fin a.entries.length, maxTrajectory c t i) * (c j : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j),
          Finset.sum_mul]
    _ = |(c j : ℝ) - ∑ r : Fin a.entries.length, (c r : ℝ) * maxTrajectory c t r| + (c j : ℝ) := by
        rw [hsimp.2, one_mul]
    _ ≤ (B : ℝ) + (B : ℝ) := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hcjB
    _ = 2 * (B : ℝ) := by ring

private theorem max_cast_speed (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    {n : ℕ} (hn : n = a.entries.length) (t : ℝ) :
    ‖evalField (maxVectorField n) (fun i => c (Fin.cast hn i))
      (fun i => maxTrajectory c t (Fin.cast hn i))‖ ≤ 2 * (B : ℝ) := by
  subst hn
  simp only [Fin.cast_refl, id_eq]
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [evalField_maxVectorField a.two_le_length]
  have hsimp := maxTrajectory_mem_openSimplex (by have := a.two_le_length; omega) c t
  have hxi1 : maxTrajectory c t i ≤ 1 := by
    rw [← hsimp.2]
    exact Finset.single_le_sum (fun j _ => (hsimp.1 j).le) (Finset.mem_univ i)
  obtain ⟨havg_lo, havg_hi⟩ := maxTrajectory_weighted_sum_bounds a.two_le_length c B hc0 hcB t
  have hci_nonneg : (0 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hc0 i
  have hci_le : (c i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcB i
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hsimp.1 i)]
  have hdiff : |(c i : ℝ) - ∑ j : Fin a.entries.length, (c j : ℝ) * maxTrajectory c t j| ≤
      2 * (B : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [hsimp.1 i, hxi1, hdiff]

private theorem max_cast_integralCurve (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    {n : ℕ} (hn : n = a.entries.length) :
    IsIntegralCurveOn (fun t i => maxTrajectory c t (Fin.cast hn i))
      (fun _ => evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
      (Set.Ici 0) := by
  subst hn
  exact isIntegralCurveOn_maxTrajectory a.two_le_length c

private theorem max_cast_readout (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length)
    {r : ℝ} (hr : r < 1 / 2) (x : Fin n → ℝ)
    (hx : x ∈ Metric.closedBall
      (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) r) :
    maxReadout x = a.maxIdx.val := by
  subst hn
  exact maxReadout_eq_of_mem_closedBall a.maxIdx hr hx

private theorem max_cast_haltingTime (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    (hc_gap : ∀ j ≠ a.maxIdx, c j + 1 ≤ c a.maxIdx) {n : ℕ} (hn : n = a.entries.length) :
    haltingTime (fun t i => maxTrajectory c t (Fin.cast hn i))
      (Metric.closedBall
        (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i))
        (1 / 4)) ≤
      Real.log (4 * (a.entries.length : ℝ)) := by
  subst hn
  refine haltingTime_maxTrajectory_le c a.maxIdx fun j hjk => by exact_mod_cast hc_gap j hjk

private theorem max_paramBound (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    (i : Fin (max a.entries.length 1)) :
    |c (Fin.cast (max_length_eq a) i)| ≤ (B : ℚ) := by
  rw [abs_of_nonneg (hc0 _)]
  exact hcB _

private theorem max_formula_depth_ac0 :
    ac0Discipline.HasFormulaDepth (fun m => maxVectorField (max m 1)) :=
  let ⟨c, hc⟩ := hasFormulaDepth_ac0_maxVectorField
  ⟨c, fun m i => hc (max m 1) i⟩

private theorem max_formula_depth_cp :
    cpDiscipline.HasFormulaDepth (fun m => maxVectorField (max m 1)) := by
  obtain ⟨p, hp, hlen⟩ := maxField_uniform.polyOutLen
  exact hasFormulaDepth_cp_of_nc1
    (hasFormulaDepth_nc1_of_ac0 max_formula_depth_ac0 ⟨p, hp, fun m => by simpa using hlen m⟩)

private theorem max_init_mem_region (a : MaxInstance) (c : Fin a.entries.length → ℚ) :
    (fun _ : Fin a.entries.length => (((a.entries.length : ℚ)⁻¹ : ℚ) : ℝ)) ∈
      maxBasin c a.maxIdx := by
  have hpos : (0 : ℝ) < (a.entries.length : ℝ) := by
    have := a.two_le_length
    exact_mod_cast (by omega : 0 < a.entries.length)
  refine openSimplex_subset_maxBasin c a.maxIdx ⟨fun _ => ?_, ?_⟩
  · simp only [Rat.cast_inv, Rat.cast_natCast]
    exact inv_pos.mpr hpos
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Rat.cast_inv, Rat.cast_natCast]
    exact mul_inv_cancel₀ hpos.ne'

private theorem max_stateBound (a : MaxInstance) (c : Fin a.entries.length → ℚ) (t : ℝ) :
    ‖fun i : Fin (max a.entries.length 1) =>
      maxTrajectory c t (Fin.cast (max_length_eq a) i)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hsimp := maxTrajectory_mem_openSimplex (by have := a.two_le_length; omega) c t
  rw [Real.norm_eq_abs, abs_of_pos (hsimp.1 _), ← hsimp.2]
  exact Finset.single_le_sum (fun j _ => (hsimp.1 j).le) (Finset.mem_univ _)

private theorem maxParams_hc1 (a : MaxInstance) : ∀ i, (1 : ℚ) ≤ maxParams a i := fun i => by
  have := a.pos i; dsimp [maxParams]; exact_mod_cast (by omega : (1 : ℤ) ≤ a.entries[i])

private theorem maxParams_hcGap (a : MaxInstance) :
    ∀ j ≠ a.maxIdx, maxParams a j + 1 ≤ maxParams a a.maxIdx := fun j hj => by
  have := a.strict_max j hj; dsimp [maxParams]
  exact_mod_cast (by omega : a.entries[j] + 1 ≤ a.entries[a.maxIdx])

private theorem indicator_hc1 (a : MaxInstance) : ∀ i, (1 : ℚ) ≤ maxIndicatorParams a i :=
  fun i => by dsimp [maxIndicatorParams]; split_ifs <;> norm_num

private theorem indicator_hcGap (a : MaxInstance) :
    ∀ j ≠ a.maxIdx, maxIndicatorParams a j + 1 ≤ maxIndicatorParams a a.maxIdx :=
  fun j hj => by simp [maxIndicatorParams, hj]; norm_num

private theorem indicator_hcLe (a : MaxInstance) :
    ∀ i, maxIndicatorParams a i ≤ (3 : ℚ) := fun i => by
  dsimp [maxIndicatorParams]; split_ifs <;> norm_num

private noncomputable def mkMaxSystem {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {D : UniformityDiscipline} (toMax : α → MaxInstance) (B : ℕ)
    (paramsFn : ∀ a : α, Fin (toMax a).entries.length → ℚ)
    (hc1 : ∀ a i, (1 : ℚ) ≤ paramsFn a i)
    (hcB : ∀ a i, paramsFn a i ≤ (B : ℚ))
    (hcGap : ∀ a, ∀ j ≠ (toMax a).maxIdx, paramsFn a j + 1 ≤ paramsFn a (toMax a).maxIdx)
    (hfield : BitComputableIn D.fieldClass encUnary encFieldSpec
      (fun m => ⟨max m 1, max m 1, maxVectorField (max m 1)⟩))
    (hdepth : D.HasFormulaDepth (fun m => maxVectorField (max m 1)))
    (hshape : BitComputableIn D.paramClass encIn encUnary (fun a => (toMax a).entries.length))
    (hparams : VecBitComputableIn D.paramClass encIn encRat (fun a => List.ofFn (paramsFn a)))
    (hinit : VecBitComputableIn D.initClass encIn encRat
      (fun a => List.ofFn fun _ : Fin (toMax a).entries.length =>
        (((toMax a).entries.length : ℚ))⁻¹))
    (ref : α) (decode : List Bool → β)
    (hdec : BitComputableIn D.paramClass encBits encOut decode) :
    ContinuousTimeSystem encIn encOut D where
  shape := fun a => (toMax a).entries.length
  dim := fun m => max m 1
  dim_pos := fun m => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  dim_poly := PolynomiallyBounded.of_forall_le 1 1 fun m => by simp
  paramDim := fun m => max m 1
  paramDim_poly := PolynomiallyBounded.of_forall_le 1 1 fun m => by simp
  params := fun a i => paramsFn a (Fin.cast (max_length_eq (toMax a)) i)
  exists_paramBound := ⟨(B : ℚ), fun a i => max_paramBound (toMax a) (paramsFn a) B
    (fun j => zero_le_one.trans (hc1 a j)) (hcB a) i⟩
  field := fun m => maxVectorField (max m 1)
  elementary := {
    exists_constSet :=
      let ⟨C, hC⟩ := isElementaryFamily_maxVectorField.exists_constSet
      ⟨C, fun m i => hC (max m 1) i⟩
    exists_degBound :=
      let ⟨D, hD⟩ := isElementaryFamily_maxVectorField.exists_degBound
      ⟨D, fun m i => hD (max m 1) i⟩
    exists_coeffBound :=
      let ⟨C, hC, hc⟩ := isElementaryFamily_maxVectorField.exists_coeffBound
      ⟨C, hC, fun m i s => hc (max m 1) i s⟩
    noParamMul := fun m i => isElementaryFamily_maxVectorField.noParamMul (max m 1) i
  }
  shape_uniform := hshape
  params_uniform := by
    convert hparams using 1
    funext a
    exact List.ext_getElem (by simp [max_length_eq (toMax a)]) fun _ _ _ => by
      simp only [List.getElem_ofFn, Fin.cast_mk]
  field_uniform := hfield
  formula_depth := hdepth
  init := fun a _ => (((toMax a).entries.length : ℚ))⁻¹
  init_uniform := by
    convert hinit using 1
    funext a
    exact List.ext_getElem (by simp [max_length_eq (toMax a)]) fun _ _ _ => by
      simp only [List.getElem_ofFn]
  attractor := fun a i =>
    Pi.single (M := fun _ => ℝ) (toMax a).maxIdx (1 : ℝ) (Fin.cast (max_length_eq (toMax a)) i)
  region := fun a =>
    {x | (fun i : Fin (toMax a).entries.length =>
      x (Fin.cast (max_length_eq (toMax a)).symm i)) ∈
      maxBasin (paramsFn a) (toMax a).maxIdx}
  init_mem_region a := max_init_mem_region (toMax a) (paramsFn a)
  attracts a := max_cast_attracts (toMax a) (paramsFn a) (hc1 a) (hcGap a)
    (max_length_eq (toMax a))
  precision := fun _ => 1 / 4
  precision_lt_half := fun _ => by norm_num
  exists_precisionLowerBound := ⟨1 / 4, by norm_num, fun _ => le_rfl⟩
  trajectory := fun a t i =>
    maxTrajectory (paramsFn a) t (Fin.cast (max_length_eq (toMax a)) i)
  trajectory_init a := funext fun _ => by simp [maxTrajectory_zero]
  trajectory_isIntegralCurveOn a :=
    max_cast_integralCurve (toMax a) (paramsFn a) (max_length_eq (toMax a))
  exists_stateBound := ⟨1, fun a t _ => max_stateBound (toMax a) (paramsFn a) t⟩
  exists_speedBound := ⟨2 * (B : ℝ), fun a t _ =>
    max_cast_speed (toMax a) (paramsFn a) B (fun j => zero_le_one.trans (hc1 a j))
      (hcB a) (max_length_eq (toMax a)) t⟩
  exists_jacobianL1Bound := ⟨2 * (B : ℝ), fun a t _ j =>
    max_cast_jacobianL1 (toMax a) (paramsFn a) B (fun j => zero_le_one.trans (hc1 a j))
      (hcB a) (max_length_eq (toMax a)) t j⟩
  attractor_hurwitz a := max_cast_hurwitz (toMax a) (paramsFn a)
    (fun j => zero_lt_one.trans_le (hc1 a j))
    (fun j hj => lt_of_lt_of_le (lt_add_one _) (hcGap a j hj)) (max_length_eq (toMax a))
  exists_spectralBound := ⟨(B : ℝ), fun a _ hμ =>
    max_cast_spectral (toMax a) (paramsFn a) B (fun j => zero_le_one.trans (hc1 a j))
      (hcB a) (fun j => by
        by_cases h : j = (toMax a).maxIdx
        · simp [h]
        · linarith [hcGap a j h])
      (max_length_eq (toMax a)) hμ⟩
  decode := decode
  decode_uniform := hdec
  ref := ref

private noncomputable def fixedBoundedMaxSystemCore (B : ℕ) (hB : 2 ≤ B) {β : Type}
    {encOut : β ↪ List Bool} (decode : List Bool → β)
    (hdec : BitComputableIn ac0Discipline.paramClass encBits encOut decode) :
    ContinuousTimeSystem (encFixedBoundedMaxInstance B) encOut ac0Discipline :=
  mkMaxSystem BoundedMaxInstance.toMaxInstance B (fun a => maxParams a.toMaxInstance)
    (fun a => maxParams_hc1 a.toMaxInstance)
    (fun a j => by
      dsimp [maxParams]
      exact_mod_cast a.le_bound j)
    (fun a => maxParams_hcGap a.toMaxInstance)
    maxField_uniform_ac0 max_formula_depth_ac0
    (fixedBoundedMaxShape_uniform B) (fixedBoundedMaxParams_uniform B)
    (fixedBoundedMaxInit_uniform B)
    ⟨maxRefInstance, fun i => by fin_cases i <;> simp [maxRefInstance] <;> omega⟩
    decode hdec

private noncomputable def boundedMaxSystemCore (B : ℕ) (hB : 2 ≤ B) {β : Type}
    {encOut : β ↪ List Bool} (decode : List Bool → β)
    (hdec : BitComputableIn cpDiscipline.paramClass encBits encOut decode) :
    ContinuousTimeSystem (encBoundedMaxInstance B) encOut cpDiscipline :=
  mkMaxSystem BoundedMaxInstance.toMaxInstance B (fun a => maxParams a.toMaxInstance)
    (fun a => maxParams_hc1 a.toMaxInstance)
    (fun a j => by
      dsimp [maxParams]
      exact_mod_cast a.le_bound j)
    (fun a => maxParams_hcGap a.toMaxInstance)
    maxField_uniform.of_nc1_to_nc max_formula_depth_cp
    (boundedMaxShape_uniform B) (boundedMaxParams_uniform B) (boundedMaxInit_uniform B)
    ⟨maxRefInstance, fun i => by fin_cases i <;> simp [maxRefInstance] <;> omega⟩
    decode hdec

private noncomputable def maxSystemCore {β : Type} {encOut : β ↪ List Bool}
    (decode : List Bool → β)
    (hdec : BitComputableIn cpDiscipline.paramClass encBits encOut decode) :
    ContinuousTimeSystem encMaxInstance encOut cpDiscipline :=
  mkMaxSystem id 3 maxIndicatorParams indicator_hc1 indicator_hcLe indicator_hcGap
    maxField_uniform.of_nc1_to_nc max_formula_depth_cp
    maxShape_uniform maxIndicatorParams_uniform maxInit_uniform maxRefInstance decode hdec

private theorem maxZero_readout (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length)
    {r : ℝ} (hr : r < 1 / 2) (x : Fin n → ℝ)
    (hx : x ∈ Metric.closedBall
      (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) r) :
    (thresholdBits x).headD false = indicator maxZeroLang a := by
  subst hn
  have h0 : 0 < a.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) a.two_le_length
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have hx0 := (pi_norm_le_iff_of_nonneg hr0).mp hx ⟨0, h0⟩
  simp only [Pi.sub_apply, Fin.cast_refl, id_eq, Real.norm_eq_abs, abs_le] at hx0
  have hhead : (thresholdBits x).headD false = decide (1 / 2 ≤ x ⟨0, h0⟩) := by
    rw [List.headD_eq_head?, List.head?_eq_getElem?, thresholdBits, List.getElem?_ofFn,
      dite_eq_left h0, Option.getD_some]
  rw [hhead]
  by_cases hzero : a.maxIdx.val = 0
  · have hi : (⟨0, h0⟩ : Fin a.entries.length) = a.maxIdx := Fin.ext hzero.symm
    rw [hi, Pi.single_eq_same, ← hi] at hx0
    simp [indicator, maxZeroLang, hzero]
    linarith
  · have hi : (⟨0, h0⟩ : Fin a.entries.length) ≠ a.maxIdx :=
      fun h => hzero (congrArg Fin.val h).symm
    simp only [Pi.single_eq_of_ne hi] at hx0
    simp [indicator, maxZeroLang, hzero]
    linarith

private theorem maxHead_uniform_ac0 :
    BitComputableIn ac0Discipline.paramClass encBits encBool (fun bs => bs.headD false) :=
  bitComputableIn_AC0_of_head encBool (fun bs => bs.headD false) fun _ _ h => by simp [h]

private theorem max_normalizedHaltingTime_le {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {D : UniformityDiscipline}
    (S : ContinuousTimeSystem encIn encOut D) (a : α)
    (m : ℕ) (hm : 0 < m) (htau : S.refCharacteristicTime = 1)
    (hhalt : S.haltingTimeAt a ≤ Real.log (4 * (m : ℝ))) (hlen : m ≤ (encIn a).length) :
    S.normalizedHaltingTime a ≤ 1 * Real.log (((encIn a).length : ℝ) + 2) + Real.log 4 := by
  rw [ContinuousTimeSystem.normalizedHaltingTime, htau, div_one, one_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (((encIn a).length : ℝ) + 2) :=
    Real.log_le_log hm_pos (by exact_mod_cast Nat.le_trans hlen (Nat.le_add_right _ 2))
  have hmul : Real.log (4 * (m : ℝ)) = Real.log 4 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) hm_pos.ne'
  linarith

private theorem mkMaxSystem_mem_FCLOGAC0 {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (S : ContinuousTimeSystem encIn encOut ac0Discipline)
    (toMax : α → MaxInstance) (f : α → β) (htau : S.refCharacteristicTime = 1)
    (hread : ∀ a x, x ∈ Metric.closedBall (S.attractor a) (S.precision a + 1 / 8) →
      S.readout x = f a)
    (hhalt : ∀ a, S.haltingTimeAt a ≤ Real.log (4 * ((toMax a).entries.length : ℝ)))
    (hlen : ∀ a, (toMax a).entries.length ≤ (encIn a).length) :
    f ∈ FCLOGAC0 encIn encOut :=
  ⟨S, 1, Real.log 4, zero_le_one, Real.log_nonneg (by norm_num),
    ⟨1 / 8, by norm_num, hread⟩, fun a =>
    max_normalizedHaltingTime_le S a (toMax a).entries.length
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (toMax a).two_le_length) htau (hhalt a) (hlen a)⟩

private theorem mkMaxSystem_mem_FCP {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (S : ContinuousTimeSystem encIn encOut cpDiscipline)
    (toMax : α → MaxInstance) (f : α → β) (htau : S.refCharacteristicTime = 1)
    (hread : ∀ a x, x ∈ Metric.closedBall (S.attractor a) (S.precision a + 1 / 8) →
      S.readout x = f a)
    (hhalt : ∀ a, S.haltingTimeAt a ≤ Real.log (4 * ((toMax a).entries.length : ℝ)))
    (hlen : ∀ a, (toMax a).entries.length ≤ (encIn a).length) :
    f ∈ FCP encIn encOut := by
  refine Set.mem_iUnion.mpr ⟨1, S, 1, Real.log 4, zero_le_one, Real.log_nonneg (by norm_num),
    ⟨1 / 8, by norm_num, hread⟩, fun a => ?_⟩
  have h1 := max_normalizedHaltingTime_le S a (toMax a).entries.length
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (toMax a).two_le_length) htau (hhalt a) (hlen a)
  have hlog : Real.log (((encIn a).length : ℝ) + 2) ≤ (((encIn a).length : ℝ) + 1) ^ 1 := by
    rw [pow_one]
    have hpos : (0 : ℝ) < ((encIn a).length : ℝ) + 2 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  linarith

private theorem boundedMaxIndex_readout (B : ℕ) (a : BoundedMaxInstance B)
    (x : Fin (max a.entries.length 1) → ℝ)
    (hx : x ∈ Metric.closedBall
      (fun i : Fin (max a.entries.length 1) =>
        Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast (max_length_eq a.toMaxInstance) i))
      (1 / 4 + 1 / 8)) :
    maxReadout x = boundedMaxIndexFun B a :=
  max_cast_readout a.toMaxInstance (max_length_eq a.toMaxInstance)
    (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx

private theorem boundedMaxZero_readout (B : ℕ) (a : BoundedMaxInstance B)
    (x : Fin (max a.entries.length 1) → ℝ)
    (hx : x ∈ Metric.closedBall
      (fun i : Fin (max a.entries.length 1) =>
        Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast (max_length_eq a.toMaxInstance) i))
      (1 / 4 + 1 / 8)) :
    (thresholdBits x).headD false = indicator (boundedMaxZeroLang B) a := by
  have hind : indicator (boundedMaxZeroLang B) a = indicator maxZeroLang a.toMaxInstance := by
    by_cases h : a.maxIdx.val = 0 <;> simp [indicator, boundedMaxZeroLang, maxZeroLang, h]
  exact (maxZero_readout a.toMaxInstance (max_length_eq a.toMaxInstance)
    (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx).trans hind.symm

private theorem boundedMax_haltingTime_le (B : ℕ) (a : BoundedMaxInstance B) :
    haltingTime
      (fun t i => maxTrajectory (maxParams a.toMaxInstance) t
        (Fin.cast (max_length_eq a.toMaxInstance) i))
      (Metric.closedBall
        (fun i : Fin (max a.entries.length 1) =>
          Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ)
            (Fin.cast (max_length_eq a.toMaxInstance) i))
        (1 / 4)) ≤
      Real.log (4 * (a.entries.length : ℝ)) :=
  max_cast_haltingTime a.toMaxInstance (maxParams a.toMaxInstance)
    (maxParams_hcGap a.toMaxInstance) (max_length_eq a.toMaxInstance)

private theorem length_le_encFixedBoundedMaxInstance (B : ℕ)
    (a : BoundedMaxInstance B) : a.entries.length ≤ (encFixedBoundedMaxInstance B a).length := by
  have hB : 2 ≤ B := a.two_le_bound
  rw [length_encFixedBoundedMaxInstance]
  exact Nat.le_mul_of_pos_right _ (Nat.size_pos.mpr (by omega))

/-- **Unconditional fixed-width bounded-entry `MAX ∈ FCLOGAC0`** ([BenHurSiegelmannFishman2002]):
for every integer bound `B ≥ 2`, `boundedMaxIndexFun B` lies in
`FCLOGAC0 (encFixedBoundedMaxInstance B) encNat`, feeding raw input entries `a.entries` directly
into the replicator ODE with `LogspaceUniformAC 0` preprocessing and zero argmax precomputation. -/
theorem boundedMaxIndex_mem_FCLOGAC0 (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxIndexFun B ∈ FCLOGAC0 (encFixedBoundedMaxInstance B) encNat :=
  mkMaxSystem_mem_FCLOGAC0
    (fixedBoundedMaxSystemCore B hB (fun bs => bs.findIdx id) maxDecode_uniform)
    BoundedMaxInstance.toMaxInstance (boundedMaxIndexFun B) characteristicTime_maxRefJacobian
    (boundedMaxIndex_readout B) (boundedMax_haltingTime_le B)
    (length_le_encFixedBoundedMaxInstance B)

/-- **Unconditional fixed-width bounded-entry decision `MAX ∈ CLOGAC0`**: testing whether the
unique maximum of a `BoundedMaxInstance B` (`B ≥ 2`) sits at index `0` lies in
`CLOGAC0 (encFixedBoundedMaxInstance B)`. -/
theorem boundedMaxZeroLang_mem_CLOGAC0 (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxZeroLang B ∈ CLOGAC0 (encFixedBoundedMaxInstance B) :=
  mkMaxSystem_mem_FCLOGAC0
    (fixedBoundedMaxSystemCore B hB (fun bs => bs.headD false) maxHead_uniform_ac0)
    BoundedMaxInstance.toMaxInstance (indicator (boundedMaxZeroLang B))
    characteristicTime_maxRefJacobian (boundedMaxZero_readout B) (boundedMax_haltingTime_le B)
    (length_le_encFixedBoundedMaxInstance B)

/-- **Unconditional fixed-width bounded-entry `MAX ∈ FCLOG`** ([BenHurSiegelmannFishman2002]):
for every `B ≥ 2`, `boundedMaxIndexFun B` lies in `FCLOG (encFixedBoundedMaxInstance B) encNat`
via `FCLOGAC0_subset_FCLOG`. -/
theorem boundedMaxIndex_mem_FCLOG (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxIndexFun B ∈ FCLOG (encFixedBoundedMaxInstance B) encNat :=
  FCLOGAC0_subset_FCLOG (boundedMaxIndex_mem_FCLOGAC0 B hB)

/-- **Unconditional fixed-width bounded-entry decision `MAX ∈ CLOG`**: testing whether the unique
maximum sits at index `0` lies in `CLOG (encFixedBoundedMaxInstance B)`. -/
theorem boundedMaxZeroLang_mem_CLOG (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxZeroLang B ∈ CLOG (encFixedBoundedMaxInstance B) :=
  CLOGAC0_subset_CLOG (boundedMaxZeroLang_mem_CLOGAC0 B hB)

/-- **Unconditional variable-length bounded-entry `MAX ∈ FCP`**: over the variable-length
delimited encoding `encBoundedMaxInstance B` (`B ≥ 2`), feeding raw input entries `a.entries`
directly into the replicator ODE with `TC⁰ ⊆ NC¹ ⊆ NC` preprocessing places
`boundedMaxIndexFun B` unconditionally in `FCP (encBoundedMaxInstance B) encNat`. -/
theorem boundedMaxIndex_mem_FCP (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxIndexFun B ∈ FCP (encBoundedMaxInstance B) encNat :=
  mkMaxSystem_mem_FCP
    (boundedMaxSystemCore B hB (fun bs => bs.findIdx id)
      maxDecode_uniform.of_ac0_to_nc1.of_nc1_to_nc)
    BoundedMaxInstance.toMaxInstance (boundedMaxIndexFun B) characteristicTime_maxRefJacobian
    (boundedMaxIndex_readout B) (boundedMax_haltingTime_le B)
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

private theorem mem_CP_of_indicator_mem_FCP {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (h : indicator A ∈ FCP enc encBool) : A ∈ CP enc := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

/-- **Unconditional variable-length bounded-entry decision `MAX ∈ CP`**. -/
theorem boundedMaxZeroLang_mem_CP (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxZeroLang B ∈ CP (encBoundedMaxInstance B) :=
  mem_CP_of_indicator_mem_FCP <| mkMaxSystem_mem_FCP
    (boundedMaxSystemCore B hB (fun bs => bs.headD false)
      maxHead_uniform_ac0.of_ac0_to_nc1.of_nc1_to_nc)
    BoundedMaxInstance.toMaxInstance (indicator (boundedMaxZeroLang B))
    characteristicTime_maxRefJacobian (boundedMaxZero_readout B) (boundedMax_haltingTime_le B)
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

/-- **Unconditional arbitrary-bit-width `MAX ∈ FCP`**: for variable-length positive integer lists
`MaxInstance`, precomputing the `{2, 3}` unique-maximum indicator in
`cpDiscipline.paramClass = LogspaceUniformNCAll` (`maxIndicatorParams`) keeps parameter, speed,
and spectral bounds `≤ 3` (`τ_ref = 1`, halting time `O(log (L + 2))`) and places `maxIndexFun`
unconditionally in `FCP encMaxInstance encNat`. -/
theorem maxIndex_mem_FCP : maxIndexFun ∈ FCP encMaxInstance encNat :=
  mkMaxSystem_mem_FCP
    (maxSystemCore (fun bs => bs.findIdx id) maxDecode_uniform.of_ac0_to_nc1.of_nc1_to_nc)
    id maxIndexFun characteristicTime_maxRefIndicatorJacobian
    (fun a x hx => max_cast_readout a (max_length_eq a)
      (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx)
    (fun a => max_cast_haltingTime a (maxIndicatorParams a) (indicator_hcGap a)
      (max_length_eq a))
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

/-- **Unconditional arbitrary-bit-width decision `MAX ∈ CP`**: deciding whether the unique maximum
of a `MaxInstance` sits at index `0` (`maxZeroLang`) lies unconditionally in `CP encMaxInstance`,
precomputing the `{2, 3}` unique-maximum indicator in
`cpDiscipline.paramClass = LogspaceUniformNCAll`. -/
theorem maxZeroLang_mem_CP : maxZeroLang ∈ CP encMaxInstance :=
  mem_CP_of_indicator_mem_FCP <| mkMaxSystem_mem_FCP
    (maxSystemCore (fun bs => bs.headD false) maxHead_uniform_ac0.of_ac0_to_nc1.of_nc1_to_nc)
    id (indicator maxZeroLang) characteristicTime_maxRefIndicatorJacobian
    (fun a x hx => maxZero_readout a (max_length_eq a)
      (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx)
    (fun a => max_cast_haltingTime a (maxIndicatorParams a) (indicator_hcGap a)
      (max_length_eq a))
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

end Cslib.Complexity.ContinuousTime
