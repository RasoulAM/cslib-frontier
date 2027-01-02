/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicExponential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The complexity class `ACC⁰ ∘ THR`: inclusions, small-weight normal form, and polynomial padding

This module defines the nonuniform circuit classes `AC0ModThr m`, `ACC0Thr`, `QuasiAC0ModThr m`,
and `QuasiACC0Thr` ([Williams2014Thr], Theorem 1.3; cf. [MurrayWilliams2018], Theorem 1.3) directly
on the canonical `RealAccThrCircuit` and `AccThrCircuit` representations from
`CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold`:

1. **Literal substitution (`RealLTF.substitute`, `RealAccThrCircuit.substitute`):** pulling back
   a real-weight linear threshold gate along `ρ : Fin M → Fin n ⊕ Bool` collects weights per live
   variable and shifts the threshold by active `true`-constant weights, preserving `bottomCount`,
   `size`, and `topDepth` with zero overhead.
2. **Complexity classes, normal form, inclusions, and witnesses (`AC0ModThr`, `ACC0Thr`,
   `QuasiAC0ModThr`, `QuasiACC0Thr`):** `AC0ModThr m` (resp. `QuasiAC0ModThr m`) consists of
   languages decided by polynomial-size (resp. quasipolynomial-size), constant-top-depth
   `RealAccThrCircuit`s under `MOD_m`, and `ACC0Thr = ⋃ m ≥ 2, AC0ModThr m` (resp.
   `QuasiACC0Thr = ⋃ m ≥ 2, QuasiAC0ModThr m`). Using `RealAccThrCircuit.exists_intLTF_equiv` and
   `RealAccThrCircuit.exists_deMorgan_simulation`, we prove exact equivalence with
   `(n + 1)!`-bounded integer-weight `AccThrCircuit`s (`mem_AC0ModThr_iff_exists_accThr`),
   `AC0Mod m ⊆ AC0ModThr m`, `ACC0 ⊆ ACC0Thr`, `AC0ModThr m ⊆ QuasiAC0ModThr m`,
   `ACC0Thr ⊆ QuasiACC0Thr`, `ACC0Thr ⊆ PPoly`, and concrete non-vacuity witnesses for `ACC0Thr`
   (`majority_mem_ACC0Thr`) and `QuasiACC0Thr`.
3. **Unpadding and polynomial padding transfer:** closure of `AC0ModThr m` under polynomial-length
   literal substitutions (`mem_AC0ModThr_of_substitute`) yields unpadding closure of `ACC0Thr`
   (`mem_ACC0Thr_of_polynomialPadded_mem`) and, together with
   `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot`, proves unconditionally that for
   every `t ≥ 1`, `NTIME(2 ^ Nat.nthRoot t n) ⊆ ACC⁰ ∘ THR` implies `NEXP ⊆ ACC⁰ ∘ THR`
   (`NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr`).

## Scope note

This module proves the circuit-class definitions, normal form, inclusions, non-vacuity witnesses,
and polynomial padding transfer unconditionally. The faster-than-brute-force `ACC⁰[m] ∘ THR`
satisfiability algorithm (`exists_accThrSAT_decider`) is proved in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT`. The unconditional fixed-exponent
lower bound (for every fixed exponent `κ`, `NQuasiP` has no constant-top-depth `ACC⁰[m] ∘ THR`
circuits of size `2 ^ (c * (log₂ n + 1) ^ κ)`, with the hard language depending on `κ`, rather
than `NQuasiP ⊄ QuasiACC0Thr`) and the polynomial-size separation `NQuasiP ⊄ ACC⁰ ∘ THR`
([MurrayWilliams2018], Theorem 1.3; `not_forall_NQuasiP_quasiPoly_ACC0Thr`,
`not_forall_NQuasiP_mem_ACC0Thr`) are proved in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`. The
`NEXP ⊄ QuasiACC⁰ ∘ THR` separation ([Williams2014Thr], Theorem 1.3) is not stated separately in
this module.

## Main definitions

* `Cslib.Circuits.Boolean.RealLTF.substitute`,
  `Cslib.Circuits.Boolean.RealAccThrCircuit.substitute`: pullback along a literal substitution
  with zero extra gates and zero extra top depth.
* `Cslib.Circuits.Boolean.AC0ModThr`, `Cslib.Circuits.Boolean.ACC0Thr`,
  `Cslib.Circuits.Boolean.QuasiAC0ModThr`, `Cslib.Circuits.Boolean.QuasiACC0Thr`: polynomial-size
  and quasipolynomial-size nonuniform `AC⁰[m] ∘ THR` and `ACC⁰ ∘ THR`.

## Main results

* `Cslib.Circuits.Boolean.RealLTF.eval_substitute`,
  `Cslib.Circuits.Boolean.RealAccThrCircuit.eval_substitute`: semantic correctness of substitution.
* `Cslib.Circuits.Boolean.mem_AC0ModThr_iff_exists_accThr`: small-weight integer normal form.
* `Cslib.Circuits.Boolean.AC0Mod_subset_AC0ModThr`,
  `Cslib.Circuits.Boolean.ACC0_subset_ACC0Thr`,
  `Cslib.Circuits.Boolean.AC0ModThr_subset_QuasiAC0ModThr`,
  `Cslib.Circuits.Boolean.ACC0Thr_subset_QuasiACC0Thr`,
  `Cslib.Circuits.Boolean.ACC0Thr_subset_PPoly`,
  `Cslib.Circuits.Boolean.majority_mem_ACC0Thr`: inclusions and non-vacuity witness.
* `Cslib.Circuits.Boolean.mem_AC0ModThr_of_substitute`,
  `Cslib.Circuits.Boolean.mem_ACC0Thr_of_polynomialPadded_mem`,
  `Cslib.Circuits.Boolean.NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr`:
  closure under polynomial-length substitutions, unpadding, and root-exponential padding transfer.

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Theorem 1.3][Williams2014Thr]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, July 31, 2012 version, Theorem 1.1]
  [Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Literal substitution on `RealLTF` and `RealAccThrCircuit` -/

/-- Pull back a real-weight linear threshold gate `g : RealLTF M` along a literal substitution
`ρ : Fin M → Fin n ⊕ Bool` by summing weights mapped to each variable `i : Fin n` and subtracting
the weights of coordinates fixed to `true` from the threshold. -/
@[expose] noncomputable def RealLTF.substitute {n M : ℕ} (ρ : Fin M → Fin n ⊕ Bool)
    (g : RealLTF M) : RealLTF n where
  weights i := ∑ j : Fin M, if ρ j = .inl i then g.weights j else 0
  threshold := g.threshold - ∑ j : Fin M, if ρ j = .inr true then g.weights j else 0

/-- Evaluating `g.substitute ρ` on `x` equals evaluating `g` on `substitute ρ x`. -/
@[simp] theorem RealLTF.eval_substitute {n M : ℕ} (ρ : Fin M → Fin n ⊕ Bool)
    (g : RealLTF M) (x : BitString n) :
    (g.substitute ρ).eval x = g.eval (Circuits.Boolean.substitute ρ x) := by
  simp only [RealLTF.eval, RealLTF.substitute]
  have hleft :
      (∑ i : Fin n, if x i then ∑ j : Fin M, if ρ j = .inl i then g.weights j else 0 else 0) =
        ∑ j : Fin M, ∑ i : Fin n,
          if x i then (if ρ j = .inl i then g.weights j else 0) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hsplit :
      (∑ j : Fin M, if Circuits.Boolean.substitute ρ x j then g.weights j else 0) =
        (∑ i : Fin n, if x i then ∑ j : Fin M, if ρ j = .inl i then g.weights j else 0 else 0) +
          ∑ j : Fin M, if ρ j = .inr true then g.weights j else 0 := by
    rw [hleft, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hρ : ρ j with i | b
    · rw [substitute_inl hρ]
      simp only [reduceCtorEq, ↓reduceIte, add_zero, Sum.inl.injEq]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne
        simp [hne.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [substitute_inr hρ]
      cases b <;> simp
  rw [hsplit]
  exact decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩

/-- Pull back a `RealAccThrCircuit` along a literal substitution `ρ : Fin M → Fin n ⊕ Bool` by
substituting each bottom threshold gate, adding zero gates and zero top depth. -/
@[expose] noncomputable def RealAccThrCircuit.substitute {n M m_out : ℕ}
    (ρ : Fin M → Fin n ⊕ Bool) (C : RealAccThrCircuit M m_out) : RealAccThrCircuit n m_out where
  bottomCount := C.bottomCount
  bottom j := (C.bottom j).substitute ρ
  top := C.top

/-- Evaluating `C.substitute ρ` on `x` equals evaluating `C` on `substitute ρ x`. -/
@[simp] theorem RealAccThrCircuit.eval_substitute {n M m_out : ℕ}
    (ρ : Fin M → Fin n ⊕ Bool) (C : RealAccThrCircuit M m_out) (m : ℕ) (x : BitString n) :
    (C.substitute ρ).eval m x = C.eval m (Circuits.Boolean.substitute ρ x) := by
  simp only [RealAccThrCircuit.eval, RealAccThrCircuit.substitute, RealLTF.eval_substitute]

/-- Substitution preserves `bottomCount`. -/
@[simp] theorem RealAccThrCircuit.bottomCount_substitute {n M m_out : ℕ}
    (ρ : Fin M → Fin n ⊕ Bool) (C : RealAccThrCircuit M m_out) :
    (C.substitute ρ).bottomCount = C.bottomCount := rfl

/-- Substitution adds zero gates. -/
@[simp] theorem RealAccThrCircuit.size_substitute {n M m_out : ℕ}
    (ρ : Fin M → Fin n ⊕ Bool) (C : RealAccThrCircuit M m_out) :
    (C.substitute ρ).size = C.size := rfl

/-- Substitution adds zero top depth. -/
@[simp] theorem RealAccThrCircuit.topDepth_substitute {n M m_out : ℕ}
    (ρ : Fin M → Fin n ⊕ Bool) (C : RealAccThrCircuit M m_out) :
    (C.substitute ρ).topDepth = C.topDepth := rfl

/-! ### 2. `AC0ModThr`, `ACC0Thr`, small-weight normal form, inclusions, and witness -/

/-- **Nonuniform `AC⁰[m] ∘ THR`** ([Williams2014Thr]; cf. [MurrayWilliams2018], Theorem 1.3):
languages decided at every input length `n` by a polynomial-size, constant-top-depth
`RealAccThrCircuit` (a single bottom layer of arbitrary real-weight linear threshold gates below
an `AC⁰[m]` top circuit). -/
@[expose] def AC0ModThr (m : ℕ) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : RealAccThrCircuit n 1,
      (∀ x : BitString n, C.eval m x 0 = L.slice n x) ∧ C.topDepth ≤ d ∧ C.size ≤ s n}

/-- **Nonuniform `ACC⁰ ∘ THR`** ([Williams2014Thr]): `⋃ m ≥ 2, AC0ModThr m`. -/
@[expose] def ACC0Thr : Set (Language Bool) :=
  ⋃ m ≥ 2, AC0ModThr m

/-- Membership characterization of `ACC0Thr`. -/
theorem mem_ACC0Thr_iff {L : Language Bool} :
    L ∈ ACC0Thr ↔ ∃ m ≥ 2, L ∈ AC0ModThr m := by
  simp only [ACC0Thr, Set.mem_iUnion, exists_prop]

/-- **Quasipolynomial-size nonuniform `AC⁰[m] ∘ THR`** ([Williams2014Thr], Theorem 1.3;
[MurrayWilliams2018], Theorem 1.3): languages decided at every input length `n` by a
quasipolynomial-size, constant-top-depth `RealAccThrCircuit` under `MOD_m`. -/
@[expose] def QuasiAC0ModThr (m : ℕ) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), QuasipolynomiallyBounded s ∧ ∀ n,
    ∃ C : RealAccThrCircuit n 1,
      (∀ x : BitString n, C.eval m x 0 = L.slice n x) ∧ C.topDepth ≤ d ∧ C.size ≤ s n}

/-- **Quasipolynomial-size nonuniform `ACC⁰ ∘ THR`** ([Williams2014Thr], Theorem 1.3):
`⋃ m ≥ 2, QuasiAC0ModThr m`. -/
@[expose] def QuasiACC0Thr : Set (Language Bool) :=
  ⋃ m ≥ 2, QuasiAC0ModThr m

/-- Membership characterization of `QuasiACC0Thr`. -/
theorem mem_QuasiACC0Thr_iff {L : Language Bool} :
    L ∈ QuasiACC0Thr ↔ ∃ m ≥ 2, L ∈ QuasiAC0ModThr m := by
  simp only [QuasiACC0Thr, Set.mem_iUnion, exists_prop]

/-- **`AC⁰[m] ∘ THR ⊆ QuasiAC⁰[m] ∘ THR`**: every polynomial-size `AC⁰[m] ∘ THR` language has
quasipolynomial-size `AC⁰[m] ∘ THR` circuits of the same top depth. -/
theorem AC0ModThr_subset_QuasiAC0ModThr (m : ℕ) : AC0ModThr m ⊆ QuasiAC0ModThr m :=
  fun _ ⟨d, s, hs, hC⟩ => ⟨d, s, .of_polynomiallyBounded hs, hC⟩

/-- **`ACC⁰ ∘ THR ⊆ QuasiACC⁰ ∘ THR`**. -/
theorem ACC0Thr_subset_QuasiACC0Thr : ACC0Thr ⊆ QuasiACC0Thr := fun _ hL =>
  let ⟨m, hm, hLm⟩ := mem_ACC0Thr_iff.1 hL
  mem_QuasiACC0Thr_iff.2 ⟨m, hm, AC0ModThr_subset_QuasiAC0ModThr m hLm⟩

/-- **Small-weight integer normal form for `AC⁰[m] ∘ THR`**: unrestricted real weights at the bottom
layer are equivalent to integer-weight `AccThrCircuit`s whose weights and thresholds are bounded
in absolute value by `(n + 1)!`, via `RealAccThrCircuit.exists_intLTF_equiv`. -/
theorem mem_AC0ModThr_iff_exists_accThr {m : ℕ} {L : Language Bool} :
    L ∈ AC0ModThr m ↔ ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : AccThrCircuit n 1,
        (∀ x : BitString n, C.eval m x 0 = L.slice n x) ∧
        C.topDepth ≤ d ∧ C.size ≤ s n ∧
        (∀ j i, |(C.bottom j).weights i| ≤ (n + 1).factorial) ∧
        (∀ j, |(C.bottom j).threshold| ≤ (n + 1).factorial) := by
  refine exists_congr fun d => exists_congr fun s => and_congr_right fun _ =>
    forall_congr' fun n => ⟨?_, ?_⟩
  · rintro ⟨C, hCe, hCd, hCs⟩
    obtain ⟨C', hC'e, -, hC's, hC'd, hw, ht⟩ := C.exists_intLTF_equiv
    exact ⟨C', fun x => by rw [hC'e, hCe], hC'd.le.trans hCd, hC's.le.trans hCs, hw, ht⟩
  · rintro ⟨C, hCe, hCd, hCs, -, -⟩
    refine ⟨⟨C.bottomCount, fun j => ⟨fun i => (C.bottom j).weights i, (C.bottom j).threshold⟩,
      C.top⟩, fun x => ?_, hCd, hCs⟩
    rw [← hCe x]
    dsimp only [RealAccThrCircuit.eval, AccThrCircuit.eval]
    congr 2
    funext j
    simp only [RealLTF.eval, IntLTF.eval]
    refine decide_eq_decide.mpr ?_
    have hsum : (∑ i : Fin n, if x i then ((C.bottom j).weights i : ℝ) else 0) =
        ((∑ i : Fin n, if x i then (C.bottom j).weights i else 0 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp
    rw [hsum]
    exact_mod_cast Iff.rfl

/-- Unit-weight projection `RealLTF` outputting coordinate `i`. -/
private def realProjLTF {n : ℕ} (i : Fin n) : RealLTF n where
  weights j := if j = i then 1 else 0
  threshold := 1

private theorem eval_realProjLTF {n : ℕ} (i : Fin n) (x : BitString n) :
    (realProjLTF i).eval x = x i := by
  rw [Bool.eq_iff_iff, RealLTF.eval, decide_eq_true_iff]
  dsimp only [realProjLTF]
  have hsum : (∑ j : Fin n, if x j then (if j = i then (1 : ℝ) else 0) else 0) =
      if x i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  cases x i <;> norm_num

/-- **`AC⁰[m] ⊆ AC⁰[m] ∘ THR`**: feeding primary inputs through `n` unit-weight projection
threshold gates embeds `AC0Mod m` into `AC0ModThr m` with the same top depth. -/
theorem AC0Mod_subset_AC0ModThr (m : ℕ) : AC0Mod m ⊆ AC0ModThr m := by
  intro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, fun n => n + s n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  refine ⟨⟨n, realProjLTF, C⟩, fun x => ?_, hCd, Nat.add_le_add_left hCs n⟩
  simp only [RealAccThrCircuit.eval, eval_realProjLTF]
  exact (congrFun (hCc x) 0).trans (single_apply _ _ 0)

/-- **`ACC⁰ ⊆ ACC⁰ ∘ THR`**. -/
theorem ACC0_subset_ACC0Thr : ACC0 ⊆ ACC0Thr := fun _ hL =>
  let ⟨m, hm, hLm⟩ := mem_ACC0_iff.1 hL
  mem_ACC0Thr_iff.2 ⟨m, hm, AC0Mod_subset_AC0ModThr m hLm⟩

/-- **`ACC⁰ ∘ THR ⊆ P/poly`**: follows directly from
`RealAccThrCircuit.exists_deMorgan_simulation`. -/
theorem ACC0Thr_subset_PPoly : ACC0Thr ⊆ PPoly := by
  intro L hL
  obtain ⟨m, _, hLm⟩ := mem_ACC0Thr_iff.1 hL
  obtain ⟨_, s, hs, hC⟩ := hLm
  let T (n : ℕ) : ℕ :=
    s n * (3430 * (n + 1) ^ 3 * (n + 3) ^ 2) + s n * (70 * (max m 1 * s n + 1) ^ 2)
  have hT_poly : PolynomiallyBounded T := by
    dsimp only [T]
    fun_prop
  obtain ⟨cT, dT, hT_le⟩ := polynomiallyBounded_iff_le.1 hT_poly
  refine mem_PPoly.2 (polynomiallyBounded_iff_le.2 ⟨cT, dT, fun n => ?_⟩)
  obtain ⟨R, hRe, -, hRs⟩ := hC n
  obtain ⟨D, hDe, hDs, -⟩ := R.exists_deMorgan_simulation m
  have hbot : R.bottomCount ≤ s n := (Nat.le_add_right _ _).trans hRs
  have htop : R.top.size ≤ s n := (Nat.le_add_left _ _).trans hRs
  have hlog : Nat.log 2 (n + 2) + 1 ≤ n + 3 :=
    Nat.add_le_add_right (Nat.log_le_self 2 (n + 2)) 1
  have hDT : D.size ≤ T n := hDs.trans <| by
    dsimp only [T]
    gcongr
  refine (complexity_le_of_computes D fun x => funext fun o => ?_).trans (hDT.trans (hT_le n))
  rw [Subsingleton.elim o 0, single_apply, congrFun (congrFun hDe x) 0, hRe x]

/-- **Non-vacuity witness**: `Language.ofSlices majority` belongs to `ACC0Thr` with a single bottom
unit-weight linear threshold gate and depth-`0` top wiring. -/
theorem majority_mem_ACC0Thr : Language.ofSlices majority ∈ ACC0Thr := by
  refine mem_ACC0Thr_iff.2 ⟨2, le_rfl, 0, fun _ => 1, by fun_prop, fun n => ?_⟩
  refine ⟨⟨1, fun _ => ⟨fun _ => 1, (((n + 1) / 2 : ℕ) : ℝ)⟩,
      Circuit.wiring Unbounded.extSignature fun _ => 0⟩,
    fun x => ?_, by rw [RealAccThrCircuit.topDepth, Circuit.depth_wiring],
    by rw [RealAccThrCircuit.size, Circuit.size_wiring]⟩
  rw [RealAccThrCircuit.eval, Circuit.eval_wiring, Language.slice_ofSlices]
  simp only [Function.comp_apply, RealLTF.eval, majority, threshold_apply,
    BitString.weight_eq_sum_toNat]
  refine decide_eq_decide.mpr ?_
  have hsum : (∑ i : Fin n, if x i then (1 : ℝ) else 0) =
      ((∑ i : Fin n, (x i).toNat : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  rw [hsum, Nat.cast_le]

/-- Non-vacuity witness for `QuasiACC0Thr` via `ACC0Thr_subset_QuasiACC0Thr`. -/
private example : Language.ofSlices majority ∈ QuasiACC0Thr :=
  ACC0Thr_subset_QuasiACC0Thr majority_mem_ACC0Thr

/-! ### 3. Closure under substitutions, unpadding, and root-exponential padding transfer -/

/-- **`AC⁰[m] ∘ THR` is closed under polynomial-length literal substitutions**, preserving top
depth with zero overhead via `RealAccThrCircuit.substitute`. -/
theorem mem_AC0ModThr_of_substitute {m : ℕ} {A B : Language Bool} {M : ℕ → ℕ}
    (hM : PolynomiallyBounded M) (ρ : ∀ n, Fin (M n) → Fin n ⊕ Bool)
    (hslice : ∀ n x, A.slice n x = B.slice (M n) (substitute (ρ n) x))
    (hB : B ∈ AC0ModThr m) : A ∈ AC0ModThr m := by
  obtain ⟨d, s, hs, hC⟩ := hB
  refine ⟨d, fun n => s (M n), hs.comp hM, fun n => ?_⟩
  obtain ⟨C, hCe, hCd, hCs⟩ := hC (M n)
  exact ⟨C.substitute (ρ n), fun x => by rw [RealAccThrCircuit.eval_substitute, hCe, hslice],
    hCd, hCs⟩

/-- **`ACC⁰ ∘ THR` is closed under unpadding**: if `polynomialPadded A k ∈ ACC⁰ ∘ THR`, then
`A ∈ ACC⁰ ∘ THR` (mirroring `mem_ACC0_of_polynomialPadded_mem`). -/
theorem mem_ACC0Thr_of_polynomialPadded_mem {A : Language Bool} {k : ℕ}
    (h : (polynomialPadded (A : Set (List Bool)) k : Language Bool) ∈ ACC0Thr) :
    A ∈ ACC0Thr := by
  obtain ⟨m, hm, hM⟩ := mem_ACC0Thr_iff.1 h
  refine mem_ACC0Thr_iff.2 ⟨m, hm, mem_AC0ModThr_of_substitute
    (M := fun n => 2 * n + 1 + (n + 1) ^ k) (by fun_prop)
    (fun n => paddingSubstitution n ((n + 1) ^ k)) (fun n x => ?_) hM⟩
  rw [Bool.eq_iff_iff]
  refine Language.slice_eq_true_iff.trans (Iff.trans ?_ Language.slice_eq_true_iff.symm)
  rw [ofFn_substitute_paddingSubstitution]
  exact (delimit_append_replicate_mem_polynomialPadded_iff (by simp)).symm

/-- **Unconditional root-exponential polynomial padding transfer for `ACC⁰ ∘ THR`**
([Williams2014Thr]; cf. [Williams2014], Theorem 1.1): for every `t ≥ 1`, if
`NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ⊆ ACC⁰ ∘ THR`, then `NEXP encBits ⊆ ACC⁰ ∘ THR`. -/
theorem NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ ACC0Thr) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ACC0Thr := fun _ hL =>
  let ⟨_, hk⟩ := mem_NEXP_iff.1 hL
  mem_ACC0Thr_of_polynomialPadded_mem (h _ (polynomialPadded_mem_NTIME_two_pow_nthRoot ht hk))

/-! ### 4. Checked boundary witnesses -/

/-- Concrete `RealLTF.substitute` witness with negative weights, repeated variable projection,
`true`/`false` constants, rejection (`5 < 6`), exact boundary tie acceptance (`6 ≥ 6`), and
empty-input `n = 0`. -/
private example :
    let g : RealLTF 4 := ⟨![-2, 3, 5, -1], 6⟩
    let ρ : Fin 4 → Fin 2 ⊕ Bool := ![.inl 0, .inl 0, .inr true, .inr false]
    let ρ₀ : Fin 4 → Fin 0 ⊕ Bool := ![.inr false, .inr false, .inr true, .inr false]
    (g.substitute ρ).eval ![false, false] = false ∧
    (g.substitute ρ).eval ![true, false] = true ∧
    (g.substitute ρ₀).eval Fin.elim0 = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RealLTF.eval_substitute]
    simp [RealLTF.eval, substitute, Fin.sum_univ_four]
    norm_num
  · rw [RealLTF.eval_substitute]
    simp [RealLTF.eval, substitute, Fin.sum_univ_four]
    norm_num
  · rw [RealLTF.eval_substitute]
    simp [RealLTF.eval, substitute, Fin.sum_univ_four]
    norm_num

/-- Concrete `RealAccThrCircuit.substitute` witness verifying evaluation agreement, `size`, and
`topDepth` preservation with a `MOD_2` top gate and both accepting and rejecting inputs. -/
private example :
    let g₀ : RealLTF 3 := ⟨![2, -1, 1], 2⟩
    let g₁ : RealLTF 3 := ⟨![-1, 2, 0], 1⟩
    let C : RealAccThrCircuit 3 1 := ⟨2, ![g₀, g₁], Circuit.oneGate (.gate 2) id⟩
    let ρ : Fin 3 → Fin 2 ⊕ Bool := ![.inl 0, .inl 1, .inr true]
    (C.substitute ρ).size = C.size ∧
    (C.substitute ρ).topDepth = C.topDepth ∧
    (C.substitute ρ).eval 2 ![true, false] 0 = true ∧
    (C.substitute ρ).eval 2 ![true, true] 0 = false := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [RealAccThrCircuit.eval_substitute]
    simp only [RealAccThrCircuit.eval, Circuit.eval_oneGate, Unbounded.extInterpretation_gate,
      id_eq, modGate, RealLTF.eval, substitute, Fin.sum_univ_three, Finset.card_filter,
      Fin.sum_univ_two]
    norm_num
  · rw [RealAccThrCircuit.eval_substitute]
    simp only [RealAccThrCircuit.eval, Circuit.eval_oneGate, Unbounded.extInterpretation_gate,
      id_eq, modGate, RealLTF.eval, substitute, Fin.sum_univ_three, Finset.card_filter,
      Fin.sum_univ_two]
    norm_num

end Cslib.Circuits.Boolean
