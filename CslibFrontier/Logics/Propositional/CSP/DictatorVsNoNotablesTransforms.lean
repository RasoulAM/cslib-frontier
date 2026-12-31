/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Dual
public import CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotables
public import CslibFrontier.Logics.Propositional.CSP.HastadTest
import CslibFrontier.Foundations.BooleanAnalysis.NoiseContraction
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dictator-vs.-No-Notables test impossibility and reductions

This module formalizes four structural results on Dictator-vs.-No-Notables tests from Chapter 7 of
[O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]:

* **No perfect-completeness Max-E3-Lin test** [O'Donnell, Exercise 7.7][ODonnell2014]: for every
  `α`, there is no `(α, 1)`-Dictator-vs.-No-Notables test using the Max-E3-Lin predicates
  (`Logic.PL.CSP.not_isDictatorVsNoNotables_e3Lin_one`). Every constraint satisfied by all
  dictators is also satisfied by every odd parity, and large odd parities have arbitrarily small
  `(1 - ε)`-stable influences.
* **The folding trick** [O'Donnell, Exercise 7.23][ODonnell2014]: if a finite predicate set `Ψ` is
  closed under negating inputs (`negRel`), replacing every query `f(x)` independently with `f(x)`
  or `-f(-x)` with probability `1 / 2` (`Logic.PL.CSP.foldTest`) evaluates any `g` at `oddPart g`
  (`Logic.PL.CSP.expectedSatFraction_foldTest`) and converts an odd-function DvNN test
  (`Logic.PL.CSP.IsOddDictatorVsNoNotables`) into a general `(α, β)`-DvNN test
  (`Logic.PL.CSP.isDictatorVsNoNotables_foldTest`).
* **The smoothing trick** [O'Donnell, Exercise 7.24][ODonnell2014]: replacing every query `f(x)`
  independently with `f(y)` for `y ~ N_{1 - δ}(x)` at rational flip probability `a / q`
  (`δ = 2 a / q`, `Logic.PL.CSP.smoothTest`) evaluates any `h` at `noiseOp (1 - 2 a / q) h`
  (`Logic.PL.CSP.expectedSatFraction_smoothTest`), lowers dictator completeness by at most
  `rMax * (a / q) = rMax * δ / 2` (`Logic.PL.CSP.satFraction_dictator_smoothTest`), and, under the
  strict gap `α < β - rMax * (a / q)`, converts a smoothed-function DvNN test
  (`Logic.PL.CSP.IsSmoothedDictatorVsNoNotables`) into a general `(α, β - rMax * (a / q))`-DvNN
  test (`Logic.PL.CSP.isDictatorVsNoNotables_smoothTest`).
* **Dictator-vs.-No-Influentials suffices** [O'Donnell, Exercise 7.26][ODonnell2014]: applying the
  smoothing trick to any `(α, β)`-Dictator-vs.-No-Influentials test
  (`Logic.PL.CSP.IsDictatorVsNoInfluentials`, using ordinary influences `influence i g` in place of
  `stableInfluence (1 - ε) i g`) yields an `(α, β - γ)`-Dictator-vs.-No-Notables test over the
  same predicate set for every `γ > 0` with `α < β - γ`
  (`Logic.PL.CSP.exists_isDictatorVsNoNotables_of_isDictatorVsNoInfluentials`).

## Main definitions

* `Cslib.Logic.PL.CSP.IsOddDictatorVsNoNotables`: DvNN test sound on odd functions `dual g = g`.
* `Cslib.Logic.PL.CSP.foldConstraint`, `Cslib.Logic.PL.CSP.foldTest`: folding transformation.
* `Cslib.Logic.PL.CSP.IsSmoothedDictatorVsNoNotables`: DvNN test sound on smoothed functions
  `noiseOp ρ h`.
* `Cslib.Logic.PL.CSP.smoothConstraint`, `Cslib.Logic.PL.CSP.smoothTest`: noise-smoothing
  transformation at rational flip rate `a / q`.
* `Cslib.Logic.PL.CSP.IsDictatorVsNoInfluentials`: DvNN test using ordinary influences.

## Main results

* `Cslib.Logic.PL.CSP.not_isDictatorVsNoNotables_e3Lin_one`: Exercise 7.7.
* `Cslib.Logic.PL.CSP.expectedSatFraction_foldTest`,
  `Cslib.Logic.PL.CSP.isDictatorVsNoNotables_foldTest`,
  `Cslib.Logic.PL.CSP.exists_isDictatorVsNoNotables_of_isOdd`: Exercise 7.23.
* `Cslib.Logic.PL.CSP.expectedSatFraction_smoothTest`,
  `Cslib.Logic.PL.CSP.satFraction_dictator_smoothTest`,
  `Cslib.Logic.PL.CSP.isDictatorVsNoNotables_smoothTest`: Exercise 7.24.
* `Cslib.Logic.PL.CSP.isDictatorVsNoNotables_smoothTest_of_isDictatorVsNoInfluentials`,
  `Cslib.Logic.PL.CSP.exists_isDictatorVsNoNotables_of_isDictatorVsNoInfluentials`: Exercise 7.26.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Logic.PL.CSP

open Finset Filter Topology Cslib.BitString
open scoped BigOperators

/-! ### Shared uniform-expansion and product-expectation helpers -/

private theorem expectedSatFraction_flatMap_toList {Rel V Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (sem : Rel → List Bool → Bool) (g : V → ℝ) (F : CSP Rel V)
    (expand : Constraint Rel V → Ω → Constraint Rel V) :
    CSP.expectedSatFraction sem g (F.flatMap fun c => (univ : Finset Ω).toList.map (expand c)) =
      1 - (F.map fun c => 1 - 𝔼 ω : Ω, (expand c ω).satProb sem g).sum / F.length := by
  classical
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hlen : (F.flatMap fun c => (univ : Finset Ω).toList.map (expand c)).length =
      F.length * Fintype.card Ω := by
    induction F with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, length_toList, card_univ,
        List.length_cons, ih]
      ring
  have hsum : ((F.flatMap fun c => (univ : Finset Ω).toList.map (expand c)).map
        fun c' => 1 - c'.satProb sem g).sum =
      (Fintype.card Ω : ℝ) *
        (F.map fun c => 1 - 𝔼 ω : Ω, (expand c ω).satProb sem g).sum := by
    clear hlen
    induction F with
    | nil => simp
    | cons c cs ih =>
      have hc : (((univ : Finset Ω).toList.map (expand c)).map
            fun c' => 1 - c'.satProb sem g).sum =
          (Fintype.card Ω : ℝ) * (1 - 𝔼 ω : Ω, (expand c ω).satProb sem g) := by
        rw [List.map_map, ← List.sum_toFinset _ (nodup_toList _)]
        have htoF : (univ : Finset Ω).toList.toFinset = univ := by
          ext x
          simp
        rw [htoF, expect_eq_sum_div_card, card_univ]
        simp only [Function.comp_apply, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one, mul_sub, mul_div_cancel₀ _ hcard]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih, hc]
      ring
  rw [expectedSatFraction_def, hsum, hlen, Nat.cast_mul, mul_comm (F.length : ℝ),
    mul_div_mul_left _ _ hcard]

private theorem exists_arity_bound {Rel : Type*} (hfin : Finite Rel) (arity : Rel → ℕ) :
    ∃ rMax : ℕ, ∀ r : Rel, arity r ≤ rMax := by
  let _ := Fintype.ofFinite Rel
  exact ⟨(univ : Finset Rel).sup arity, fun r => le_sup (mem_univ r)⟩

/-! ### Exercise 7.7: No `(α, 1)`-Dictator-vs.-No-Notables test using Max-E3-Lin -/

private theorem parityOn_xor_three {ι : Type*} (S : Finset ι)
    (u v w : ι → Bool) (b : Bool) (hodd : Odd #S) (h : ∀ i ∈ S, (u i ^^ v i ^^ w i) = b) :
    (parityOn S u ^^ parityOn S v ^^ parityOn S w) = b := by
  have hprod : signVal (parityOn S u ^^ parityOn S v ^^ parityOn S w) = signVal b := by
    rw [signVal_xor, signVal_xor, ← chi_eq_signVal_parityOn, ← chi_eq_signVal_parityOn,
      ← chi_eq_signVal_parityOn]
    simp only [chi_eq_prod_signVal, ← Finset.prod_mul_distrib]
    have hpt : ∀ i ∈ S, signVal (u i) * signVal (v i) * signVal (w i) = signVal b := fun i hi => by
      rw [← signVal_xor, ← signVal_xor, h i hi]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
    cases b
    · simp [signVal]
    · simp [signVal, hodd.neg_one_pow]
  cases hx : (parityOn S u ^^ parityOn S v ^^ parityOn S w) <;>
    rw [hx] at hprod <;> cases b <;> first | rfl | (norm_num [signVal] at hprod)

private theorem satFraction_parityOn_univ_eq_one_of_dictators {k : ℕ}
    {F : CSP Bool (Fin (2 * k + 1) → Bool)} (hwf : F.WellFormed e3LinArity)
    (hdict : ∀ i : Fin (2 * k + 1), 1 ≤ F.satFraction paritySem fun x => x i) :
    F.satFraction paritySem (parityOn univ) = 1 := by
  have heval_dict (i : Fin (2 * k + 1)) (c : Constraint Bool (Fin (2 * k + 1) → Bool))
      (hc : c ∈ F) : c.eval paritySem (fun x => x i) = true := by
    have h0 : F.countP (fun c => !c.eval paritySem fun x => x i) = 0 := by
      have hge := hdict i
      rw [satFraction_def] at hge
      by_contra hne
      have hpos : (0 : ℝ) < F.countP (fun c => !c.eval paritySem fun x => x i) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)
      have hlen : (0 : ℝ) < F.length :=
        Nat.cast_pos.2 (List.length_pos_of_mem hc)
      have : (0 : ℝ) < (F.countP (fun c => !c.eval paritySem fun x => x i) : ℝ) / F.length :=
        div_pos hpos hlen
      linarith
    have hnot := List.countP_eq_zero.1 h0 c hc
    cases h : c.eval paritySem (fun x => x i) <;> simp_all
  have hzero : F.countP (fun c => !c.eval paritySem (parityOn univ)) = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    have hlen : c.scope.length = 3 := hwf c hc
    rcases c with ⟨b, sc⟩
    rcases sc with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩
    all_goals simp only [List.length_nil, List.length_cons] at hlen
    all_goals try omega
    have hall : ∀ i ∈ (univ : Finset (Fin (2 * k + 1))), (u i ^^ v i ^^ w i) = b := fun i _ => by
      have hi := heval_dict i ⟨b, [u, v, w]⟩ hc
      simpa [Constraint.eval, paritySem_three] using hi
    have hodd : Odd #(univ : Finset (Fin (2 * k + 1))) := ⟨k, by simp⟩
    have hpar := parityOn_xor_three (univ : Finset (Fin (2 * k + 1))) u v w b hodd hall
    simp [Constraint.eval, paritySem_three, hpar]
  rw [satFraction_def, hzero]
  simp

/-- **Exercise 7.7** [O'Donnell, Exercise 7.7][ODonnell2014]: for every `α`, there is no
`(α, 1)`-Dictator-vs.-No-Notables test using the Max-E3-Lin predicates (`e3LinArity`, `paritySem`).
Any Max-E3-Lin check satisfied by every dictator is also satisfied by every odd parity, while the
full parity on `2 k + 1` bits has `(1 - ε)`-stable influence `(1 - ε) ^ (2 k) → 0`. -/
theorem not_isDictatorVsNoNotables_e3Lin_one {α : ℝ}
    (T : ∀ n : ℕ, CSP Bool (Fin n → Bool)) :
    ¬ IsDictatorVsNoNotables e3LinArity paritySem α 1 T := by
  intro h
  have hα : α < 1 := h.lt
  obtain ⟨err, herr, hsound⟩ := h.exists_error_satFraction
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), err ε < 1 - α := by
    filter_upwards [(Metric.tendsto_nhds.1 herr (1 - α) (sub_pos.2 hα))] with ε hε
    rw [Real.dist_eq, sub_zero] at hε
    exact (le_abs_self _).trans_lt hε
  have hboth : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioc 0 1 ∧ err ε < 1 - α :=
    Filter.Eventually.and (Ioc_mem_nhdsGT zero_lt_one) hlt
  obtain ⟨ε, ⟨hε0, hε1⟩, herr_lt⟩ := hboth.exists
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 - ε) ^ (2 * k) ≤ ε := by
    rcases eq_or_lt_of_le hε1 with rfl | hεlt
    · exact ⟨1, by norm_num⟩
    · have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ε)
        (by linarith : 1 - ε < 1)
      obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 htend ε hε0)
      refine ⟨m, ?_⟩
      have h1 : (1 - ε) ^ m ≤ ε := by
        have := hm m le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at this
        exact this.le
      exact (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega : m ≤ 2 * m)).trans h1
  have hsat := satFraction_parityOn_univ_eq_one_of_dictators (h.wellFormed (2 * k + 1) (by omega))
    (h.le_satFraction_dictator (2 * k + 1))
  have hinf : ∀ i : Fin (2 * k + 1),
      stableInfluence (1 - ε) i (fun x => signVal (parityOn univ x)) ≤ ε := by
    intro i
    rw [stableInfluence_eq_sum]
    have hsingle : ∑ S with i ∈ S, (1 - ε) ^ (#S - 1) *
        fourierCoeff (fun x => signVal (parityOn univ x)) S ^ 2 = (1 - ε) ^ (2 * k) := by
      rw [Finset.sum_eq_single (univ : Finset (Fin (2 * k + 1)))]
      · simp [fourierCoeff_signVal_parityOn]
      · intro S _ hS
        simp [fourierCoeff_signVal_parityOn, hS]
      · simp
    rw [hsingle]
    exact hk
  have hle := hsound ε hε0 hε1 (2 * k + 1) (by omega) (parityOn univ) hinf
  linarith

/-! ### Exercise 7.23: Folding trick for Dictator-vs.-No-Notables tests -/

variable {Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool} {α β : ℝ}
  {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)}

variable (arity sem α β T) in
/-- A Dictator-vs.-No-Notables test whose soundness guarantee is assumed only for **odd** functions
`g : (Fin n → Bool) → [-1, 1]` (`dual g = g`) [O'Donnell, Exercise 7.23(a)][ODonnell2014]. -/
structure IsOddDictatorVsNoNotables : Prop where
  /-- The predicate set `Ψ` is finite. -/
  finite : Finite Rel
  /-- The soundness threshold `α` is positive. -/
  pos : 0 < α
  /-- The soundness threshold is below the completeness threshold. -/
  lt : α < β
  /-- The completeness threshold is at most one. -/
  le_one : β ≤ 1
  /-- The checks apply predicates of `Ψ`, at their arities. -/
  wellFormed : ∀ n, 0 < n → (T n).WellFormed arity
  /-- **Completeness**: dictators pass with probability at least `β`. -/
  le_satFraction_dictator : ∀ n (i : Fin n), β ≤ (T n).satFraction sem fun x => x i
  /-- **Soundness on odd functions**: there is an error `err(ε) → 0` as `ε → 0⁺`, independent of
  `n`, such that odd `[-1, 1]`-valued functions with every `(1 - ε)`-stable influence at most `ε`
  pass `T n` with probability at most `α + err(ε)`. -/
  exists_error : ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε, 0 < ε → ε ≤ 1 → ∀ n, 0 < n → ∀ g : (Fin n → Bool) → ℝ, dual g = g → (∀ x, |g x| ≤ 1) →
      (∀ i, stableInfluence (1 - ε) i g ≤ ε) → (T n).expectedSatFraction sem g ≤ α + err ε

/-- Single folded check produced from `c` and negation mask `m`: flips each query `x` where the
corresponding bit of `m` is `true` and negates the matching input of `c.rel` via `negRel`
[O'Donnell, Exercise 7.23(a)][ODonnell2014]. -/
@[expose] def foldConstraint {n : ℕ} (negRel : Rel → List Bool → Rel)
    (c : Constraint Rel (Fin n → Bool)) (m : List Bool) : Constraint Rel (Fin n → Bool) :=
  ⟨negRel c.rel (m.take c.scope.length),
    List.zipWith (fun flip x => if flip then fun i => !x i else x)
      (m.take c.scope.length) c.scope⟩

/-- **Folding transformation** [O'Donnell, Exercise 7.23(a)][ODonnell2014]: expands every check `c`
of `F` uniformly over all `2 ^ rMax` negation masks `m : Fin rMax → Bool`, realizing independent
probability-`1 / 2` replacement of each query `f(x)` with `-f(-x)`. Using a uniform mask width
`rMax ≥ c.scope.length` preserves exact uniform weights across mixed-arity constraints. -/
noncomputable def foldTest {n : ℕ} (negRel : Rel → List Bool → Rel) (rMax : ℕ)
    (F : CSP Rel (Fin n → Bool)) : CSP Rel (Fin n → Bool) :=
  F.flatMap fun c =>
    (univ : Finset (Fin rMax → Bool)).toList.map fun m => foldConstraint negRel c (List.ofFn m)

/-- Unfolding lemma for `foldTest`. -/
theorem foldTest_def {n : ℕ} (negRel : Rel → List Bool → Rel) (rMax : ℕ)
    (F : CSP Rel (Fin n → Bool)) :
    foldTest negRel rMax F =
      F.flatMap fun c =>
        (univ : Finset (Fin rMax → Bool)).toList.map fun m =>
          foldConstraint negRel c (List.ofFn m) := by
  rw [foldTest]

/-- Folding preserves well-formedness when `negRel` preserves arities. -/
theorem wellFormed_foldTest {n : ℕ} (negRel : Rel → List Bool → Rel) (rMax : ℕ)
    (hArity : ∀ r m, m.length = arity r → arity (negRel r m) = arity r)
    (hrMax : ∀ r, arity r ≤ rMax) {F : CSP Rel (Fin n → Bool)} (hwf : F.WellFormed arity) :
    (foldTest negRel rMax F).WellFormed arity := by
  intro c' hc'
  rw [foldTest, List.mem_flatMap] at hc'
  obtain ⟨c, hc, hm⟩ := hc'
  rw [List.mem_map] at hm
  obtain ⟨m, _, rfl⟩ := hm
  have hlen : c.scope.length = arity c.rel := hwf c hc
  have htake : ((List.ofFn m).take c.scope.length).length = arity c.rel := by
    simp [List.length_take, hlen, hrMax c.rel]
  change (List.zipWith _ ((List.ofFn m).take c.scope.length) c.scope).length =
    arity (negRel c.rel ((List.ofFn m).take c.scope.length))
  rw [List.length_zipWith, htake, hArity c.rel _ htake, hlen, min_self]

private theorem satProb_eq_sum_of_length_eq {Rel V : Type*} {k : ℕ}
    (sem : Rel → List Bool → Bool) (c' : Constraint Rel V) (g : V → ℝ)
    (hclen : c'.scope.length = k) (w : Fin k → ℝ) (p : (Fin k → Bool) → Bool)
    (hw : ∀ i : Fin c'.scope.length, g c'.scope[i.val] = w (i.cast hclen))
    (hp : ∀ a : Fin c'.scope.length → Bool,
      sem c'.rel (List.ofFn a) = p fun i => a (i.cast hclen.symm)) :
    c'.satProb sem g = ∑ a : Fin k → Bool, meanWeight w a * if p a then 1 else 0 := by
  rw [Constraint.satProb_def]
  refine Finset.sum_nbij (fun a i => a (i.cast hclen.symm))
    (fun _ _ => mem_univ _)
    (fun a₁ _ a₂ _ heq => funext fun i => by
      have := congrFun heq (i.cast hclen)
      simpa using this)
    (fun a _ => ⟨fun i => a (i.cast hclen), mem_univ _, funext fun i => by simp⟩)
    fun a _ => ?_
  congr 1
  · simp only [meanWeight_def]
    refine Finset.prod_nbij (fun i => i.cast hclen) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.cast_injective hclen h)
      (fun j _ => ⟨j.cast hclen.symm, mem_univ _, by simp⟩) fun i _ => ?_
    simp [hw i]
  · rw [hp a]

private theorem expect_foldConstraint_satProb {n : ℕ} (sem : Rel → List Bool → Bool)
    (negRel : Rel → List Bool → Rel) (rMax : ℕ) (g : (Fin n → Bool) → ℝ)
    {c : Constraint Rel (Fin n → Bool)} (hk : c.scope.length ≤ rMax)
    (hSem : ∀ m xs, m.length = c.scope.length → xs.length = c.scope.length →
      sem (negRel c.rel m) xs = sem c.rel (List.zipWith Bool.xor m xs)) :
    𝔼 m : Fin rMax → Bool, (foldConstraint negRel c (List.ofFn m)).satProb sem g =
      c.satProb sem (oddPart g) := by
  have hprob (m : Fin rMax → Bool) :
      (foldConstraint negRel c (List.ofFn m)).satProb sem g =
        ∑ S : Finset (Fin c.scope.length),
          fourierCoeff (fun a : Fin c.scope.length → Bool =>
            if sem c.rel (List.ofFn a) then (1 : ℝ) else 0) S *
            ∏ i ∈ S, signVal (m ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) *
              g (if m ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ then fun j => !c.scope[i] j
                else c.scope[i]) := by
    let c' := foldConstraint negRel c (List.ofFn m)
    have hclen : c'.scope.length = c.scope.length := by
      simp [c', foldConstraint, List.length_zipWith, List.length_take, hk]
    let mPrefix : Fin c.scope.length → Bool := fun i => m ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    have hsat : c'.satProb sem g =
        ∑ a : Fin c.scope.length → Bool,
          meanWeight (fun i => g (if mPrefix i then fun j => !c.scope[i] j else c.scope[i])) a *
            if sem c.rel (List.ofFn (mPrefix + a)) then 1 else 0 := by
      refine satProb_eq_sum_of_length_eq sem c' g hclen _ _ (fun i => by
        simp only [c', foldConstraint, mPrefix, List.getElem_zipWith, List.getElem_take,
          List.getElem_ofFn, Fin.getElem_fin]
        rfl) fun a => ?_
      · rw [show c'.rel = negRel c.rel ((List.ofFn m).take c.scope.length) from rfl,
          hSem _ _ (by simp [List.length_take, hk]) (by simp [hclen])]
        congr 1
        exact List.ext_getElem (by simp [List.length_take, hk, hclen]) fun i hi _ => by
          simp [mPrefix, Pi.add_apply, Bool.add_eq_xor]
    rw [hsat, ← sum_meanWeight_mul_eq_sum_fourierCoeff]
    refine Finset.sum_nbij (fun a => mPrefix + a) (fun _ _ => mem_univ _)
      (fun a₁ _ a₂ _ heq => add_left_cancel heq)
      (fun a _ => ⟨mPrefix + a, mem_univ _, funext fun i => by
        simp [Pi.add_apply, Bool.add_eq_xor]⟩)
      fun a _ => ?_
    rw [meanWeight_def, meanWeight_def]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    cases hm : m ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ <;> cases ha : a i <;>
      simp [mPrefix, hm, ha, signVal, Pi.add_apply, Bool.add_eq_xor]
  simp_rw [hprob]
  rw [Finset.expect_sum_comm, Constraint.satProb_eq_sum_fourierCoeff]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_expect]
  let f : Fin rMax → Bool → ℝ := fun j b =>
    if hj : j.val < c.scope.length then
      signVal b * g (if b then fun l => !(c.scope[j.val]'hj) l else c.scope[j.val]'hj)
    else 1
  have hmap (m : Fin rMax → Bool) :
      (∏ i ∈ S, signVal (m ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) *
        g (if m ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ then fun j => !c.scope[i] j else c.scope[i])) =
      ∏ j ∈ S.map (Fin.castLEEmb hk), f j (m j) := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => by simp [f, Fin.castLEEmb, Fin.castLE]
  simp_rw [hmap, ← Cslib.ForMathlib.Fintype.prod_expect_subset, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [expect_eq_sum_div_card]
  simp only [f, Fin.castLEEmb_apply, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.getElem_fin,
    card_univ, Fintype.card_bool, Fintype.sum_bool, signVal_true, signVal_false,
    Bool.false_eq_true, ↓reduceIte, oddPart_apply, Nat.cast_ofNat]
  ring

/-- **Exercise 7.23(a)** [O'Donnell, Exercise 7.23(a)][ODonnell2014]: on every well-formed instance
`F`, the acceptance probability of the folded test `foldTest negRel rMax F` on an arbitrary
function `g : (Fin n → Bool) → ℝ` equals the acceptance probability of `F` on `oddPart g`. -/
theorem expectedSatFraction_foldTest {n : ℕ} {arity : Rel → ℕ} (sem : Rel → List Bool → Bool)
    (negRel : Rel → List Bool → Rel) (rMax : ℕ)
    (hSem : ∀ r m xs, m.length = arity r → xs.length = arity r →
      sem (negRel r m) xs = sem r (List.zipWith Bool.xor m xs))
    (hrMax : ∀ r, arity r ≤ rMax) {F : CSP Rel (Fin n → Bool)} (hwf : F.WellFormed arity)
    (g : (Fin n → Bool) → ℝ) :
    (foldTest negRel rMax F).expectedSatFraction sem g = F.expectedSatFraction sem (oddPart g) := by
  rw [foldTest, expectedSatFraction_flatMap_toList, expectedSatFraction_def]
  congr 2
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hlen : c.scope.length = arity c.rel := hwf c hc
  rw [expect_foldConstraint_satProb sem negRel rMax g (hlen ▸ hrMax c.rel)
    (fun m xs hm hxs => hSem c.rel m xs (hm.trans hlen) (hxs.trans hlen))]

-- Taking the odd part never increases `ρ`-stable influences for `ρ ≥ 0`.
private theorem stableInfluence_oddPart_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (i : ι) (g : (ι → Bool) → ℝ) :
    stableInfluence ρ i (oddPart g) ≤ stableInfluence ρ i g := by
  rw [stableInfluence_eq_sum, stableInfluence_eq_sum]
  refine sum_le_sum fun S _ => ?_
  rw [fourierCoeff_oddPart]
  split_ifs
  · exact le_rfl
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)

/-- **Exercise 7.23(b)** [O'Donnell, Exercise 7.23(b)][ODonnell2014]: if `T` is an
`(α, β)`-Dictator-vs.-No-Notables test on odd functions using a negation-closed predicate set `Ψ`,
then `foldTest negRel rMax (T n)` is an `(α, β)`-Dictator-vs.-No-Notables test on all functions
using the same predicate set `Ψ`. -/
theorem isDictatorVsNoNotables_foldTest (hT : IsOddDictatorVsNoNotables arity sem α β T)
    (negRel : Rel → List Bool → Rel) (rMax : ℕ)
    (hArity : ∀ r m, m.length = arity r → arity (negRel r m) = arity r)
    (hSem : ∀ r m xs, m.length = arity r → xs.length = arity r →
      sem (negRel r m) xs = sem r (List.zipWith Bool.xor m xs))
    (hrMax : ∀ r, arity r ≤ rMax) :
    IsDictatorVsNoNotables arity sem α β (fun n => foldTest negRel rMax (T n)) := by
  obtain ⟨err, herr, hsound⟩ := hT.exists_error
  refine ⟨hT.finite, hT.pos, hT.lt, hT.le_one,
    fun n hn => wellFormed_foldTest negRel rMax hArity hrMax (hT.wellFormed n hn),
    fun n i => ?_, err, herr, fun ε hε hε1 n hn g hg hinf => ?_⟩
  · have hodd_dict : oddPart (fun x : Fin n → Bool => signVal (x i)) =
        fun x => signVal (x i) := by
      funext x
      simp only [oddPart_apply]
      cases x i <;> norm_num [signVal]
    rw [← expectedSatFraction_signVal,
      expectedSatFraction_foldTest sem negRel rMax hSem hrMax
        (hT.wellFormed n (Fin.pos i)),
      hodd_dict, expectedSatFraction_signVal]
    exact hT.le_satFraction_dictator n i
  · rw [expectedSatFraction_foldTest sem negRel rMax hSem hrMax (hT.wellFormed n hn)]
    have hdual : dual (oddPart g) = oddPart g := by
      funext x
      simp only [dual_apply, oddPart_apply, Bool.not_not]
      ring
    have habs : ∀ x, |oddPart g x| ≤ 1 := fun x => by
      rw [oddPart_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (g x) (g fun j => !x j), hg x, hg (fun j => !x j)]
    exact hsound ε hε hε1 n hn (oddPart g) hdual habs fun i =>
      (stableInfluence_oddPart_le (by linarith) i g).trans (hinf i)

/-- Existential form of **Exercise 7.23** [O'Donnell, Exercise 7.23][ODonnell2014]: any
odd-function `(α, β)`-DvNN test over a negation-closed finite predicate set yields an unrestricted
`(α, β)`-DvNN test over the same predicate set. -/
theorem exists_isDictatorVsNoNotables_of_isOdd (hT : IsOddDictatorVsNoNotables arity sem α β T)
    (negRel : Rel → List Bool → Rel)
    (hArity : ∀ r m, m.length = arity r → arity (negRel r m) = arity r)
    (hSem : ∀ r m xs, m.length = arity r → xs.length = arity r →
      sem (negRel r m) xs = sem r (List.zipWith Bool.xor m xs)) :
    ∃ T' : ∀ n : ℕ, CSP Rel (Fin n → Bool), IsDictatorVsNoNotables arity sem α β T' := by
  obtain ⟨rMax, hrMax⟩ := exists_arity_bound hT.finite arity
  exact ⟨fun n => foldTest negRel rMax (T n),
    isDictatorVsNoNotables_foldTest hT negRel rMax hArity hSem hrMax⟩

/-! ### Exercise 7.24: Smoothing trick for Dictator-vs.-No-Notables tests -/

variable (arity sem α β) in
/-- A Dictator-vs.-No-Notables test whose soundness guarantee is assumed only for **smoothed**
functions `noiseOp ρ h` with `h : (Fin n → Bool) → [-1, 1]`
[O'Donnell, Exercise 7.24(a)][ODonnell2014]. -/
structure IsSmoothedDictatorVsNoNotables (ρ : ℝ) (U : ∀ n : ℕ, CSP Rel (Fin n → Bool)) : Prop where
  /-- The predicate set `Ψ` is finite. -/
  finite : Finite Rel
  /-- The soundness threshold `α` is positive. -/
  pos : 0 < α
  /-- The soundness threshold is below the completeness threshold. -/
  lt : α < β
  /-- The completeness threshold is at most one. -/
  le_one : β ≤ 1
  /-- The checks apply predicates of `Ψ`, at their arities. -/
  wellFormed : ∀ n, 0 < n → (U n).WellFormed arity
  /-- **Completeness**: dictators pass with probability at least `β`. -/
  le_satFraction_dictator : ∀ n (i : Fin n), β ≤ (U n).satFraction sem fun x => x i
  /-- **Soundness on smoothed functions**: there is an error `err(ε) → 0` as `ε → 0⁺`, independent
  of `n`, such that whenever `h : (Fin n → Bool) → [-1, 1]` has every `(1 - ε)`-stable influence
  of `noiseOp ρ h` at most `ε`, `noiseOp ρ h` passes `U n` with probability at most `α + err(ε)`. -/
  exists_error : ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε, 0 < ε → ε ≤ 1 → ∀ n, 0 < n → ∀ h : (Fin n → Bool) → ℝ, (∀ x, |h x| ≤ 1) →
      (∀ i, stableInfluence (1 - ε) i (noiseOp ρ h) ≤ ε) →
        (U n).expectedSatFraction sem (noiseOp ρ h) ≤ α + err ε

/-- Single noise-smoothed check produced from `c` and independent per-query digit vectors `ms` at
flip probability `a / q` (`δ = 2 a / q`): perturbs the `j`-th queried string `x` by flipping bit
`i` iff `(ms j i : ℕ) < a` [O'Donnell, Exercise 7.24(a)][ODonnell2014]. -/
@[expose] def smoothConstraint (a : ℕ) {n q rMax : ℕ}
    (c : Constraint Rel (Fin n → Bool)) (ms : Fin rMax → Fin n → Fin q) :
    Constraint Rel (Fin n → Bool) :=
  ⟨c.rel, c.scope.mapIdx fun j x =>
    if hj : j < rMax then x + fun i => decide ((ms ⟨j, hj⟩ i : ℕ) < a) else x⟩

/-- **Noise-smoothing transformation** [O'Donnell, Exercise 7.24(a)][ODonnell2014]: expands every
check `c` of `F` uniformly over all independent digit tables `ms : Fin rMax → Fin n → Fin q`,
realizing independent draws `y ~ N_{1 - 2 a / q}(x)` at every query position. -/
noncomputable def smoothTest (a q rMax : ℕ) {n : ℕ}
    (F : CSP Rel (Fin n → Bool)) : CSP Rel (Fin n → Bool) :=
  F.flatMap fun c =>
    (univ : Finset (Fin rMax → Fin n → Fin q)).toList.map fun ms => smoothConstraint a c ms

/-- Unfolding lemma for `smoothTest`. -/
theorem smoothTest_def (a q rMax : ℕ) {n : ℕ} (F : CSP Rel (Fin n → Bool)) :
    smoothTest a q rMax F =
      F.flatMap fun c =>
        (univ : Finset (Fin rMax → Fin n → Fin q)).toList.map fun ms =>
          smoothConstraint a c ms := by
  rw [smoothTest]

/-- Smoothing preserves well-formedness over the same predicate set `Ψ`. -/
theorem wellFormed_smoothTest (a q rMax : ℕ) {n : ℕ}
    {F : CSP Rel (Fin n → Bool)} (hwf : F.WellFormed arity) :
    (smoothTest a q rMax F).WellFormed arity := by
  intro c' hc'
  rw [smoothTest, List.mem_flatMap] at hc'
  obtain ⟨c, hc, hms⟩ := hc'
  rw [List.mem_map] at hms
  obtain ⟨ms, _, rfl⟩ := hms
  simpa [smoothConstraint] using hwf c hc

private theorem expect_smoothConstraint_satProb {a q rMax n : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (sem : Rel → List Bool → Bool) (h : (Fin n → Bool) → ℝ)
    {c : Constraint Rel (Fin n → Bool)} (hk : c.scope.length ≤ rMax) :
    𝔼 ms : Fin rMax → Fin n → Fin q, (smoothConstraint a c ms).satProb sem h =
      c.satProb sem (noiseOp (1 - 2 * a / q) h) := by
  have : Nonempty (Fin n → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  have hprob (ms : Fin rMax → Fin n → Fin q) :
      (smoothConstraint a c ms).satProb sem h =
        ∑ S : Finset (Fin c.scope.length),
          fourierCoeff (fun b : Fin c.scope.length → Bool =>
            if sem c.rel (List.ofFn b) then (1 : ℝ) else 0) S *
            ∏ j ∈ S, h (c.scope[j] +
              fun i => decide ((ms ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ i : ℕ) < a)) := by
    let c' := smoothConstraint a c ms
    have hclen : c'.scope.length = c.scope.length := by simp [c', smoothConstraint]
    rw [← sum_meanWeight_mul_eq_sum_fourierCoeff]
    refine satProb_eq_sum_of_length_eq sem c' h hclen _ _ (fun j => ?_) fun b => ?_
    · have hjr : j.val < rMax := lt_of_lt_of_le (hclen ▸ j.isLt) hk
      simp only [c', smoothConstraint, Fin.getElem_fin, List.getElem_mapIdx, hjr, ↓reduceDIte]
      rfl
    · congr 1
      refine List.ext_getElem ?_ fun i hi _ => by simp
      rw [List.length_ofFn, List.length_ofFn]
      exact hclen
  simp_rw [hprob]
  rw [Finset.expect_sum_comm, Constraint.satProb_eq_sum_fourierCoeff]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_expect]
  let f : Fin rMax → (Fin n → Fin q) → ℝ := fun j m =>
    if hj : j.val < c.scope.length then
      h (c.scope[j.val]'hj + fun i => decide ((m i : ℕ) < a))
    else 1
  have hmap (ms : Fin rMax → Fin n → Fin q) :
      (∏ j ∈ S, h (c.scope[j] +
        fun i => decide ((ms ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ i : ℕ) < a))) =
      ∏ j ∈ S.map (Fin.castLEEmb hk), f j (ms j) := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ => by simp [f, Fin.castLEEmb, Fin.castLE]
  simp_rw [hmap, ← Cslib.ForMathlib.Fintype.prod_expect_subset, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [f, Fin.castLEEmb_apply, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.getElem_fin]
  rw [noiseOp, show (1 - (1 - 2 * (a : ℝ) / q)) / 2 = a / q by ring]
  exact expect_fin_lt_eq_bernoulliAverage hq ha fun P => h (c.scope[j] + P)

/-- **Exercise 7.24(a)** [O'Donnell, Exercise 7.24(a)][ODonnell2014]: on every CSP instance `F`
whose constraint scopes have length at most `rMax`, the acceptance probability of the smoothed test
`smoothTest a q rMax F` (with `0 < q` and `a ≤ q`, noise rate `δ = 2 a / q`) on an arbitrary
function `h : (Fin n → Bool) → ℝ` equals the acceptance probability of `F` on
`noiseOp (1 - 2 * a / q) h`. -/
theorem expectedSatFraction_smoothTest {a q rMax n : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (sem : Rel → List Bool → Bool) {F : CSP Rel (Fin n → Bool)}
    (hrMax : ∀ c ∈ F, c.scope.length ≤ rMax) (h : (Fin n → Bool) → ℝ) :
    (smoothTest a q rMax F).expectedSatFraction sem h =
      F.expectedSatFraction sem (noiseOp (1 - 2 * a / q) h) := by
  have : Nonempty (Fin rMax → Fin n → Fin q) := ⟨fun _ _ => ⟨0, hq⟩⟩
  rw [smoothTest, expectedSatFraction_flatMap_toList, expectedSatFraction_def]
  congr 2
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  rw [expect_smoothConstraint_satProb hq ha sem h (hrMax c hc)]

private theorem one_sub_expect_smoothConstraint_dictator_le {a q rMax n : ℕ} (hq : 0 < q)
    (ha : a ≤ q) (sem : Rel → List Bool → Bool) {c : Constraint Rel (Fin n → Bool)}
    (hk : c.scope.length ≤ rMax) (i : Fin n) :
    1 - 𝔼 ms : Fin rMax → Fin n → Fin q,
      (smoothConstraint a c ms).satProb sem (fun x => signVal (x i)) ≤
      (1 - c.satProb sem (fun x => signVal (x i))) + rMax * ((a : ℝ) / q) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  simp only [Constraint.satProb_signVal]
  have hpt (ms : Fin rMax → Fin n → Fin q) :
      1 - (if (smoothConstraint a c ms).eval sem (fun x => x i) then (1 : ℝ) else 0) ≤
        (1 - if c.eval sem (fun x => x i) then (1 : ℝ) else 0) +
          ∑ j : Fin rMax, if (ms j i : ℕ) < a then (1 : ℝ) else 0 := by
    by_cases hflip : ∃ j : Fin rMax, (ms j i : ℕ) < a
    · obtain ⟨j₀, hj₀⟩ := hflip
      have hsum1 : (1 : ℝ) ≤ ∑ j : Fin rMax, if (ms j i : ℕ) < a then (1 : ℝ) else 0 :=
        (show (1 : ℝ) = if (ms j₀ i : ℕ) < a then 1 else 0 by simp [hj₀]).trans_le
          (Finset.single_le_sum
            (f := fun j : Fin rMax => if (ms j i : ℕ) < a then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> positivity) (mem_univ j₀))
      split_ifs <;> linarith
    · push Not at hflip
      have hsame : (smoothConstraint a c ms).eval sem (fun x => x i) =
          c.eval sem (fun x => x i) := by
        simp only [Constraint.eval, smoothConstraint]
        congr 1
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        have hj' : j < c.scope.length := by simpa using hj
        have hjr : j < rMax := lt_of_lt_of_le hj' hk
        simp only [List.getElem_map, List.getElem_mapIdx, hjr, ↓reduceDIte, Pi.add_apply,
          Bool.add_eq_xor]
        have hno : decide ((ms ⟨j, hjr⟩ i : ℕ) < a) = false :=
          decide_eq_false (not_lt.2 (hflip ⟨j, hjr⟩))
        simp [hno]
      rw [hsame]
      have hnonneg : (0 : ℝ) ≤ ∑ j : Fin rMax, if (ms j i : ℕ) < a then (1 : ℝ) else 0 :=
        sum_nonneg fun j _ => by split_ifs <;> positivity
      linarith
  have hexp := Finset.expect_le_expect (s := univ) fun ms _ => hpt ms
  rw [expect_sub_distrib, expect_const univ_nonempty, expect_add_distrib,
    expect_const univ_nonempty, Finset.expect_sum_comm] at hexp
  have hsum_exp : ∑ j : Fin rMax, 𝔼 ms : Fin rMax → Fin n → Fin q,
      (if (ms j i : ℕ) < a then (1 : ℝ) else 0) = rMax * ((a : ℝ) / q) := by
    have hterm (j : Fin rMax) : 𝔼 ms : Fin rMax → Fin n → Fin q,
        (if (ms j i : ℕ) < a then (1 : ℝ) else 0) = (a : ℝ) / q := by
      rw [Finset.expect_pi_eval (j := j) (F := fun m : Fin n → Fin q =>
        if (m i : ℕ) < a then (1 : ℝ) else 0),
        Finset.expect_pi_eval (j := i) (F := fun d : Fin q =>
          if (d : ℕ) < a then (1 : ℝ) else 0),
        Cslib.ForMathlib.Fin.expect_fin_lt ha]
    simp [hterm]
  linarith

/-- **Dictator completeness under smoothing** [O'Donnell, Exercise 7.24(b)][ODonnell2014]:
smoothing every query with bit-flip probability `a / q = δ / 2` reduces any dictator's acceptance
probability on a CSP instance with constraint scopes of length at most `rMax` by at most
`rMax * (a / q) = rMax * δ / 2`. -/
theorem satFraction_dictator_smoothTest {a q rMax n : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (sem : Rel → List Bool → Bool) {F : CSP Rel (Fin n → Bool)}
    (hrMax : ∀ c ∈ F, c.scope.length ≤ rMax) (i : Fin n) :
    F.satFraction sem (fun x => x i) - rMax * ((a : ℝ) / q) ≤
      (smoothTest a q rMax F).satFraction sem (fun x => x i) := by
  rcases eq_or_ne F [] with rfl | hF
  · rw [smoothTest, List.flatMap_nil, satFraction_nil]
    have : (0 : ℝ) ≤ rMax * ((a : ℝ) / q) := by positivity
    linarith
  · have : Nonempty (Fin rMax → Fin n → Fin q) := ⟨fun _ _ => ⟨0, hq⟩⟩
    rw [← expectedSatFraction_signVal, ← expectedSatFraction_signVal,
      smoothTest, expectedSatFraction_flatMap_toList, expectedSatFraction_def]
    have hsum_le : (F.map fun c => 1 - 𝔼 ms : Fin rMax → Fin n → Fin q,
        (smoothConstraint a c ms).satProb sem (fun x => signVal (x i))).sum ≤
        (F.map fun c => 1 - c.satProb sem (fun x => signVal (x i))).sum +
          F.length * (rMax * ((a : ℝ) / q)) := by
      clear hF
      induction F with
      | nil => simp
      | cons c cs ih =>
        have hc := one_sub_expect_smoothConstraint_dictator_le hq ha sem
          (hrMax c List.mem_cons_self) i
        have hcs := ih fun c' hc' => hrMax c' (List.mem_cons_of_mem c hc')
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
        linarith
    have hFpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_iff.2 hF)
    have hdiv := div_le_div_of_nonneg_right hsum_le hFpos.le
    rw [add_div, mul_div_cancel_left₀ _ hFpos.ne'] at hdiv
    linarith

/-- **Exercise 7.24(b)** [O'Donnell, Exercise 7.24(b)][ODonnell2014]: if `U` is an
`(α, β)`-Dictator-vs.-No-Notables test on smoothed functions `noiseOp (1 - 2 * a / q) h` using
predicates of arity at most `rMax`, then `smoothTest a q rMax (U n)` is an
`(α, β - rMax * (a / q))`-Dictator-vs.-No-Notables test on all functions using the same predicate
set `Ψ`. The rational flip rate `a / q = δ / 2` realizes `N_{1 - δ}` as a finite uniform CSP (as
in `hastadTest`), and `α < β - rMax * (a / q)` is Definition 7.37's threshold condition. -/
theorem isDictatorVsNoNotables_smoothTest {a q rMax : ℕ} (hq : 0 < q) (ha : a ≤ q)
    {U : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hU : IsSmoothedDictatorVsNoNotables arity sem α β (1 - 2 * a / q) U)
    (hrMax : ∀ r, arity r ≤ rMax) (hα : α < β - rMax * ((a : ℝ) / q)) :
    IsDictatorVsNoNotables arity sem α (β - rMax * ((a : ℝ) / q))
      (fun n => smoothTest a q rMax (U n)) := by
  obtain ⟨err, herr, hsound⟩ := hU.exists_error
  have haq : (a : ℝ) / q ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.2 hq)]
    exact_mod_cast ha
  have hρ_abs : |1 - 2 * (a : ℝ) / q| ≤ 1 := by
    rw [abs_le]
    have hnonneg : (0 : ℝ) ≤ (a : ℝ) / q := by positivity
    constructor <;> linarith [show 2 * (a : ℝ) / q = 2 * ((a : ℝ) / q) by ring]
  have hle_one : β - rMax * ((a : ℝ) / q) ≤ 1 := by
    linarith [hU.le_one, show (0 : ℝ) ≤ rMax * ((a : ℝ) / q) by positivity]
  refine ⟨hU.finite, hU.pos, hα, hle_one,
    fun n hn => wellFormed_smoothTest a q rMax (hU.wellFormed n hn),
    fun n i => ?_, err, herr, fun ε hε hε1 n hn h hh hinf => ?_⟩
  · exact (sub_le_sub_right (hU.le_satFraction_dictator n i) _).trans
      (satFraction_dictator_smoothTest hq ha sem
        (fun c hc => (hU.wellFormed n (Fin.pos i) c hc).le.trans (hrMax c.rel)) i)
  · rw [expectedSatFraction_smoothTest hq ha sem
      (fun c hc => (hU.wellFormed n hn c hc).le.trans (hrMax c.rel))]
    exact hsound ε hε hε1 n hn h hh fun i =>
      (stableInfluence_noiseOp_le (by linarith) hρ_abs i h).trans (hinf i)

/-! ### Exercise 7.26: Dictator-vs.-No-Influentials suffices for Theorem 7.40 -/

variable (arity sem α β T) in
/-- A **Dictator-vs.-No-Influentials test** [O'Donnell, Exercise 7.26][ODonnell2014]: identical to
`IsDictatorVsNoNotables`, except that soundness replaces `(1 - ε)`-stable influences
`stableInfluence (1 - ε) i g` with ordinary influences `influence i g`. -/
structure IsDictatorVsNoInfluentials : Prop where
  /-- The predicate set `Ψ` is finite. -/
  finite : Finite Rel
  /-- The soundness threshold `α` is positive. -/
  pos : 0 < α
  /-- The soundness threshold is below the completeness threshold. -/
  lt : α < β
  /-- The completeness threshold is at most one. -/
  le_one : β ≤ 1
  /-- The checks apply predicates of `Ψ`, at their arities. -/
  wellFormed : ∀ n, 0 < n → (T n).WellFormed arity
  /-- **Completeness**: dictators pass with probability at least `β`. -/
  le_satFraction_dictator : ∀ n (i : Fin n), β ≤ (T n).satFraction sem fun x => x i
  /-- **Soundness against low-influence functions**: there is an error `err(ε) → 0` as `ε → 0⁺`,
  independent of `n`, such that functions `g : (Fin n → Bool) → [-1, 1]` with every ordinary
  influence `influence i g ≤ ε` pass `T n` with probability at most `α + err(ε)`. -/
  exists_error : ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε, 0 < ε → ε ≤ 1 → ∀ n, 0 < n → ∀ g : (Fin n → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ i, influence i g ≤ ε) → (T n).expectedSatFraction sem g ≤ α + err ε

/-- **Exercise 7.26 (explicit smoothed test)** [O'Donnell, Exercise 7.26][ODonnell2014]:
smoothing an `(α, β)`-Dictator-vs.-No-Influentials test `U` at rational flip probability
`a / q` (`0 < a`, `2 * a ≤ q`) yields an `(α, β - rMax * (a / q))`-Dictator-vs.-No-Notables test
over the same predicate set `Ψ`. -/
theorem isDictatorVsNoNotables_smoothTest_of_isDictatorVsNoInfluentials
    {a q rMax : ℕ} (ha0 : 0 < a) (h2a : 2 * a ≤ q) {U : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hU : IsDictatorVsNoInfluentials arity sem α β U)
    (hrMax : ∀ r, arity r ≤ rMax) (hα : α < β - rMax * ((a : ℝ) / q)) :
    IsDictatorVsNoNotables arity sem α (β - rMax * ((a : ℝ) / q))
      (fun n => smoothTest a q rMax (U n)) := by
  have hq : 0 < q := by omega
  have ha : a ≤ q := by omega
  have hδpos : (0 : ℝ) < 2 * a / q := by positivity
  have hδle1 : 2 * (a : ℝ) / q ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.2 hq)]
    exact_mod_cast h2a
  obtain ⟨err, herr, hsound⟩ := hU.exists_error
  refine ⟨hU.finite, hU.pos, hα,
    by linarith [hU.le_one, show (0 : ℝ) ≤ rMax * ((a : ℝ) / q) by positivity],
    fun n hn => wellFormed_smoothTest a q rMax (hU.wellFormed n hn),
    fun n i => (sub_le_sub_right (hU.le_satFraction_dictator n i) _).trans
      (satFraction_dictator_smoothTest hq ha sem
        (fun c hc => (hU.wellFormed n (Fin.pos i) c hc).le.trans (hrMax c.rel)) i),
    fun ε => if ε ≤ 2 * a / q then err ε else 1, ?_, fun ε hε hε1 n hn h hh hinf => ?_⟩
  · refine herr.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδpos] with ε hε'
    rw [ite_eq_left hε'.2.le]
  · dsimp only
    split_ifs with hεδ
    · rw [expectedSatFraction_smoothTest hq ha sem
        (fun c hc => (hU.wellFormed n hn c hc).le.trans (hrMax c.rel))]
      refine hsound ε hε hε1 n hn (noiseOp (1 - 2 * a / q) h)
        (fun x => (abs_noiseOp_le (by linarith) (by linarith) h x).trans
          ((noiseOp_mono (by linarith) (by linarith) hh x).trans_eq (noiseOp_const _ 1 x)))
        fun i => ?_
      have h1 := influence_noiseOp_le_stableInfluence (by linarith : (0 : ℝ) ≤ 1 - 2 * a / q)
        (by linarith) i h
      have h2 := stableInfluence_mono (by linarith : (0 : ℝ) ≤ 1 - 2 * a / q)
        (by linarith : 1 - 2 * (a : ℝ) / q ≤ 1 - ε) i h
      exact (h1.trans h2).trans (hinf i)
    · linarith [(expectedSatFraction_mem_Icc sem hh (smoothTest a q rMax (U n))).2, hU.pos]

/-- **Exercise 7.26** [O'Donnell, Exercise 7.26][ODonnell2014]: any
`(α, β)`-Dictator-vs.-No-Influentials test over a finite predicate set `Ψ` yields, for every
`γ > 0` with `α < β - γ`, an `(α, β - γ)`-Dictator-vs.-No-Notables test over the same predicate
set `Ψ`. Thus Dictator-vs.-No-Influentials tests suffice as inputs to Theorem 7.40. -/
theorem exists_isDictatorVsNoNotables_of_isDictatorVsNoInfluentials
    {U : ∀ n : ℕ, CSP Rel (Fin n → Bool)} (hU : IsDictatorVsNoInfluentials arity sem α β U)
    {γ : ℝ} (hγ : 0 < γ) (hα : α < β - γ) :
    ∃ T' : ∀ n : ℕ, CSP Rel (Fin n → Bool),
      IsDictatorVsNoNotables arity sem α (β - γ) T' := by
  obtain ⟨rMax, hrMax⟩ := exists_arity_bound hU.finite arity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < γ / (rMax + 1) by positivity)
  let q : ℕ := max 2 (k + 1)
  have h2q : 2 * 1 ≤ q := by omega
  have hloss : (rMax : ℝ) * (((1 : ℕ) : ℝ) / q) ≤ γ := by
    have hkq : (k + 1 : ℝ) ≤ q := by exact_mod_cast le_max_right 2 (k + 1)
    have h1q : (1 : ℝ) / q ≤ 1 / (k + 1) := one_div_le_one_div_of_le (by positivity) hkq
    have hlt : (1 : ℝ) / q < γ / (rMax + 1) := h1q.trans_lt hk
    have hrle : (rMax : ℝ) ≤ rMax + 1 := by linarith
    have hmul : (rMax : ℝ) * ((1 : ℝ) / q) ≤ (rMax + 1) * (γ / (rMax + 1)) :=
      mul_le_mul hrle hlt.le (by positivity) (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    simpa using hmul
  have hα' : α < β - rMax * (((1 : ℕ) : ℝ) / q) := by linarith
  exact ⟨fun n => smoothTest 1 q rMax (U n),
    (isDictatorVsNoNotables_smoothTest_of_isDictatorVsNoInfluentials one_pos h2q hU hrMax hα').of_le
      hα (by linarith)⟩

end Cslib.Logic.PL.CSP
