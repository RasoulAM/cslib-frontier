/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.CFN
public import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.CFNSoundness

import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Traitor Tracing and Computational Lower Bounds for Differential Privacy (Vadhan 2016 §6.1)

This module formalizes **Section 6.1** (*Traitor-tracing Lower Bounds*, Definitions 6.1–6.3,
Theorem 6.4, Theorem 6.5, and Corollary 6.6, printed pp. 51–54 / PDF pp. 52–55) of Salil Vadhan's
survey *The Complexity of Differential Privacy* (`[Vadhan2016]`).

## Main Results

1. **Abstract Traitor-Tracing Definitions (Definitions 6.1–6.3, in
   `CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.Basic`):**
   * `TraitorTracingScheme` (`gen`, `enc`, `dec`), perfect decryption correctness (`IsCorrect`),
     and useful stateless pirate decryptors (`IsUsefulDecryptor`,
     `isUsefulDecryptor_iff_prob_eq_one`).
   * Stateless-pirate tracing (`StatelessOutcome`, `statelessExperiment`, `statelessTraceFailure`)
     and single-query nonadaptive stateful-pirate tracing (`IsCooperative`, `StatefulTracer`,
     `StatefulOutcome`, `statefulExperiment`, `statefulTraceFailure`,
     `statefulCompletenessFailure`, `statefulSoundnessFailure`, `statefulTraceFailure_le_add`).
   * `TraitorTracingScheme.statelessTraceFailure_le_statefulTraceFailure`: stateful-pirate tracing
     security implies stateless-pirate tracing security (Vadhan p. 52 remark).

2. **Quantitative and Uniform Strict-PPT Theorem 6.5
   (`CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.Basic`):**
   * `traitorTracing_dp_single_user`, `traitorTracing_dp_sum_step`,
     `traitorTracing_dp_tradeoff_sum`, and `traitorTracing_dp_tradeoff_strong_sum`: finite-sample
     tradeoffs connecting any `(ε, δ)`-differentially private counting-query mechanism on `n ≥ 1`
     users to stateful tracing failure on `(n + 1)`-user coalitions.
   * `not_isPPT_dp_countingQueries_of_uniformStatefulSecure` and
     `not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure`: uniform strict-PPT
     impossibility over fixed-length `{0, 1}^{keyLen(d)}` (`BitString (keyLen d)`) datasets
     against `(1, 1 / (10 * n(d)))`-DP mechanisms with polynomially roundable answers (including
     binary-rational `ℤ × ℕ` via `roundRatAnswer`), ruling out `β = 0` under Definition 6.3
     `IsStatefulSecure` and any constant `β < 9 / 10` under `IsStronglyStatefulSecure`.

3. **Chor–Fiat–Naor + Boneh–Shaw Construction from One-Way Functions (Theorem 6.4):**
   * `cfnScheme`, `cfnScheme_isCorrect`, `cfnScheme_keyLength`, `cfnTracer`,
     `cfn_statefulCompletenessFailure_eq_zero`, `cfnUniformTraitorTracing`,
     `cfn_isUniformStronglyStatefulSecure`, and `exists_uniformStatefulTraitorTracing_of_oneWay`:
     from any uniform one-way function `f` (`Cslib.Crypto.OneWay`), constructs a uniform strongly
     stateful-pirate secure traitor-tracing scheme with `cfnQueryCount n d =
     (n d + 1) * 2 * (n d)² * (⌊log₂(d + 2)⌋ + 1)² = Õ(n(d)³ · (log d)²)` ciphertext queries and
     uniform polynomial-time decryption (`computableInPolyTime_cfnDec`).

4. **Computational Lower Bound for Counting Queries under DP (Corollary 6.6):**
   * `not_isPPT_dp_countingQueries_of_oneWay` and `not_isPPT_dp_countingQueries_rat_of_oneWay`
     (`[Vadhan2016, §6.1, Corollary 6.6, p. 54]`): assuming a uniform one-way function, for every
     unary polynomial-time dataset size `n` with `1 ≤ n d` and every constant `β < 9 / 10`, there
     exists a uniformly polynomial-time evaluable query family `evalQ` such that no uniform
     strict-PPT `(1, 1 / (10 * n(d)))`-DP mechanism on fixed-length
     `BitString (cfnIdxWidth (n d + 1) + d)` datasets can simultaneously answer
     `Õ(n(d)³ · (log d)²)` counting queries within `< 1 / 2` with failure probability `≤ β`.

## Explicit Model Shifts Relative to `[Vadhan2016, §6.1]`

1. **Boneh–Shaw `Õ(n³ · (log d)²)` vs. Tardos `Õ(n²)`:** Concrete Theorem 6.4 and Corollary 6.6
   instantiate the fingerprinting code with the formalized Boneh–Shaw code (`bonehShawCode`),
   giving `cfnQueryCount n d = (n d + 1) * 2 * (n d)² * (⌊log₂(d + 2)⌋ + 1)² = Õ(n(d)³ · (log d)²)`
   ciphertext queries rather than Vadhan's cited Tardos `Õ(n²)` code (Theorem 5.18 is not
   formalized).
2. **User-index key prefix:** Each user's secret key `encodeUserKey n i sk` prefixes the `d`-bit
   PRF key with its `(⌊log₂(n + 1)⌋ + 1)`-bit user index so `cfnDec` takes only `(key, ct)`,
   giving key length `d + ⌊log₂(n(d) + 1)⌋ + 1` in Theorem 6.4 (`n(d)` users) and
   `d + ⌊log₂(n(d) + 2)⌋ + 1` in Corollary 6.6 (`n(d) + 1` users) rather than literally `d` bits.
3. **Efficiently evaluable ciphertext queries vs. De Morgan circuits:** Theorem 6.5 is polymorphic
   in `(Q, evalQ, compile)`; concrete Theorem 6.4 and Corollary 6.6 pass ciphertexts directly as
   uniformly polynomial-time evaluable query descriptions `List (List Bool)` evaluated via `cfnDec`
   rather than compiled De Morgan Boolean circuits.
4. **Uniform strict-PPT model, efficiency certificates, and schedule indexing:** Intractability is
   formalized as non-existence of a uniform strict-PPT multi-tape probabilistic Turing machine
   (`¬ IsPPTOn`) with polynomially roundable answers (including binary-rational `ℤ × ℕ`), and
   coalition security quantifies over uniform strict-PPT coalition samplers (covering deterministic
   polynomial-time coalitions and Vadhan's random-erasure coalition on p. 53). The abstract
   structure `UniformStatefulTraitorTracing` carries no efficiency certificates (`gen`, `enc`,
   `dec`, `traceQuery`, and `traceFinish` are semantic `PMF`s/functions); uniform Theorem 6.5
   requires only polynomial-time `compile` and `roundAns` and is polymorphic in `evalQ` (it does
   not itself assert `evalQ` is polynomial-time), while Theorem 6.4
   (`exists_uniformStatefulTraitorTracing_of_oneWay`) additionally certifies `ComputableInPolyTime`
   for `dec` (`cfnDec`), which Corollary 6.6 uses to supply a uniformly polynomial-time `evalQ`.
   Theorem 6.4 has quantifier order `∀ n, ∃ U` (a scheme family indexed by the unary
   polynomial-time schedule `n`) rather than a single universal `(Gen, Enc, Dec, Trace)` reading
   `1^n` at runtime. Under Definition 6.3 `IsStatefulSecure` alone, Theorem 6.5 rules out failure
   probability `β = 0`; ruling out any constant `β < 9 / 10` (such as `β = 1 / 3` or `β = 1 / 10`,
   matching Vadhan's unconditioned accusation bound) uses two-part `IsStronglyStatefulSecure`.
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Cslib.Privacy

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

section Theorem64Main

/-- **Chor–Fiat–Naor + Boneh–Shaw traitor tracing from any uniform PRF**
(`[Vadhan2016, §6.1, Theorem 6.4, pp. 52–53]`): if `family` is a uniform `PseudorandomFunction` and
`n` is unary polynomial-time with `1 ≤ n d`, then `cfnUniformTraitorTracing family n` is
strongly stateful-pirate secure (`IsStronglyStatefulSecure`) with `cfnQueryCount n d =
(n d + 1) * 2 * (n d)² * (⌊log₂(d + 2)⌋ + 1)² = Õ(n(d)³ · (log d)²)` queries. -/
theorem cfn_isUniformStronglyStatefulSecure
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d) :
    (cfnUniformTraitorTracing family n).IsStronglyStatefulSecure where
  completeness coalGen _ P _ := cfn_completeness_negligible family hn_pos coalGen P
  soundness _ hcoal _ hP := cfn_soundness_negligible hprf hn_poly hn_pos hcoal hP

/-- **`[Vadhan2016, §6.1, Theorem 6.4, pp. 52–53]`** (Boneh–Shaw instantiation from uniform one-way
functions): assuming the existence of a uniform one-way function `f`, for every unary
polynomial-time user schedule `n` with `1 ≤ n d`, there exists a uniform strongly stateful-pirate
secure traitor-tracing scheme `U` with `U.userCount = n`,
`U.queryCount = cfnQueryCount n`, uniform key length `cfnIdxWidth (n d) + d`, and a uniform
polynomial-time decryption algorithm `dec`.

Note: this instantiates the fingerprinting code with `bonehShawCode` (`Õ(n³ · (log d)²)` queries)
rather than Tardos's `Õ(n²)` code, prefixes each user's `d`-bit PRF key with its
`(⌊log₂(n(d) + 1)⌋ + 1)`-bit index, certifies `ComputableInPolyTime` for `dec` only (with `gen`,
`enc`, `traceQuery`, `traceFinish` modeled semantically as `PMF`s), and quantifies `∀ n, ∃ U`. -/
theorem exists_uniformStatefulTraitorTracing_of_oneWay
    {f : List Bool → List Bool} (hf : OneWay f)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d) :
    ∃ (U : UniformStatefulTraitorTracing (List (List Bool)) (encList encBits)),
      U.userCount = n ∧
      U.queryCount = cfnQueryCount n ∧
      (∀ d keys bk tk, (keys, bk, tk) ∈ (U.scheme d).gen.support →
        ∀ i, (keys i).length = cfnIdxWidth (n d) + d) ∧
      ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => (U.scheme x.1).dec x.2.1 x.2.2)
        (encProd encUnary (encProd encBits (encList encBits))) encBool ∧
      U.IsStronglyStatefulSecure := by
  obtain ⟨family, hprf⟩ := hf.exists_pseudorandomFunction
  exact ⟨cfnUniformTraitorTracing family n, rfl, rfl,
    fun d _ _ _ hgen i => cfnScheme_keyLength family d (n d) hgen i,
    computableInPolyTime_cfnDec hprf.polyTime hn_poly,
    cfn_isUniformStronglyStatefulSecure hprf hn_poly hn_pos⟩

end Theorem64Main

/-! ### Corollary 6.6: Computational Lower Bound for Counting Queries under DP -/

section Corollary66

/-- **`[Vadhan2016, §6.1, Corollary 6.6, p. 54]`** (general answer representation): assuming a
uniform one-way function `f`, for every unary polynomial-time dataset size `n` with `1 ≤ n d` and
every constant `β < 9 / 10`, there is a family of uniformly polynomial-time evaluable predicate
queries `evalQ` (ciphertext descriptions `List (List Bool)` evaluated via `cfnDec`) such that no
uniform strict-PPT `(1, 1 / (10 * n(d)))`-differentially private mechanism on fixed-length
`BitString (cfnIdxWidth (n d + 1) + d)` datasets can answer
`cfnQueryCount (fun d => n d + 1) d = Õ(n(d)³ · (log d)²)` counting queries simultaneously within
error `< 1 / 2` with failure probability `≤ β`. -/
theorem not_isPPT_dp_countingQueries_of_oneWay
    {f : List Bool → List Bool} (hf : OneWay f)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d)
    {Answer : Type} {encAns : Answer ↪ List Bool}
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_poly : ComputableInPolyTime roundAns encAns encBool)
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {β : ℝ} (hβ : β < 9 / 10) :
    ∃ (evalQ : ℕ → List (List Bool) → List Bool → Bool),
      ComputableInPolyTime
        (fun x : ℕ × List (List Bool) × List Bool => evalQ x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList encBits) encBits)) encBool ∧
      ¬ ∃ M : ℕ → List (List Bool) → List (List (List Bool)) → ProbComp (List Answer),
        IsPPTOn (encProd encUnary (encProd (encList encBits) (encList (encList encBits))))
          (encList encAns) (fun x => M x.1 x.2.1 x.2.2) ∧
        (∀ d (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          DifferentiallyPrivate HammingAdjacent
            (fun x : Fin (n d) → BitString (cfnIdxWidth (n d + 1) + d) =>
              ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs)))
            1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
        (∀ d (x : Fin (n d) → BitString (cfnIdxWidth (n d + 1) + d))
          (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          ((ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs))).toOuterMeasure
            {ans | ans.length < cfnQueryCount (fun d => n d + 1) d ∨
              ∃ j : Fin (cfnQueryCount (fun d => n d + 1) d),
                ∀ hj : j.val < ans.length, 1 / 2 ≤
                  |valAns (ans[j.val]) -
                    countingQueryVec (fun j (key : BitString (cfnIdxWidth (n d + 1) + d)) =>
                      evalQ d (qs j) (List.ofFn key)) x j|}).toReal ≤
            β) := by
  have hn1_poly : ComputableInPolyTime (fun d => n d + 1) encUnary encUnary :=
    hn_poly.unary_add' (.const 1)
  obtain ⟨U, hU_users, hU_queries, hU_keyLen, hU_dec, hU_sec⟩ :=
    exists_uniformStatefulTraitorTracing_of_oneWay hf hn1_poly
      (fun d => Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨fun d q key => (U.scheme d).dec key q, ?_, ?_⟩
  · exact hU_dec.comp (by polytime : ComputableInPolyTime
      (fun x : ℕ × List (List Bool) × List Bool => (x.1, x.2.2, x.2.1))
      (encProd encUnary (encProd (encList encBits) encBits))
      (encProd encUnary (encProd encBits (encList encBits))))
  · have hnot := not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure hU_sec
      hn_poly hn_pos (fun d => congrFun hU_users d) hU_keyLen
      (evalQ := fun d q key => (U.scheme d).dec key q)
      (compile := fun _ c => c) (by polytime) (fun _ _ _ => rfl)
      hround_poly hround_false hround_true hβ
    rw [hU_queries] at hnot
    exact hnot

/-- **`[Vadhan2016, §6.1, Corollary 6.6, p. 54]`** (concrete binary-rational answer encoding
`ℤ × ℕ` interpreted as `a.1 / a.2`): assuming a uniform one-way function `f`, no uniform
strict-PPT `(1, 1 / (10 * n(d)))`-DP mechanism on fixed-length
`BitString (cfnIdxWidth (n d + 1) + d)` datasets can answer `Õ(n(d)³ · (log d)²)` efficiently
evaluable counting queries simultaneously within `< 1 / 2` with failure probability `≤ β` for any
constant `β < 9 / 10`. -/
theorem not_isPPT_dp_countingQueries_rat_of_oneWay
    {f : List Bool → List Bool} (hf : OneWay f)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d)
    {β : ℝ} (hβ : β < 9 / 10) :
    ∃ (evalQ : ℕ → List (List Bool) → List Bool → Bool),
      ComputableInPolyTime
        (fun x : ℕ × List (List Bool) × List Bool => evalQ x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList encBits) encBits)) encBool ∧
      ¬ ∃ M : ℕ → List (List Bool) → List (List (List Bool)) → ProbComp (List (ℤ × ℕ)),
        IsPPTOn (encProd encUnary (encProd (encList encBits) (encList (encList encBits))))
          (encList (encProd encIntBin encNat)) (fun x => M x.1 x.2.1 x.2.2) ∧
        (∀ d (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          DifferentiallyPrivate HammingAdjacent
            (fun x : Fin (n d) → BitString (cfnIdxWidth (n d + 1) + d) =>
              ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs)))
            1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
        (∀ d (x : Fin (n d) → BitString (cfnIdxWidth (n d + 1) + d))
          (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          ((ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs))).toOuterMeasure
            {ans | ans.length < cfnQueryCount (fun d => n d + 1) d ∨
              ∃ j : Fin (cfnQueryCount (fun d => n d + 1) d),
                ∀ hj : j.val < ans.length, 1 / 2 ≤
                  |ratAnswerVal (ans[j.val]) -
                    countingQueryVec (fun j (key : BitString (cfnIdxWidth (n d + 1) + d)) =>
                      evalQ d (qs j) (List.ofFn key)) x j|}).toReal ≤
            β) :=
  not_isPPT_dp_countingQueries_of_oneWay hf hn_poly hn_pos computableInPolyTime_roundRatAnswer
    (fun _ => roundRatAnswer_of_abs_lt_half) (fun _ => roundRatAnswer_of_abs_sub_one_lt_half) hβ

end Corollary66

/-! ### Inline Non-Vacuous Positive and Falsification Witnesses -/

section Witnesses

/-- Positive witness: `cfnScheme` satisfies `IsCorrect` and `cfnTracer` has zero completeness
failure at `n = 2, d = 2, b = 1` with strict nonempty coalition `S = {0}`. -/
private example :
    (cfnScheme (fun _ _ => [false, false]) 2 2).IsCorrect ∧
      (cfnScheme (fun _ _ => [false, false]) 2 2).statefulCompletenessFailure
        (cfnTracer (fun _ _ => [false, false]) 2 2 1) {0}
        (fun kS cs => PMF.pure fun j =>
          (cfnScheme (fun _ _ => [false, false]) 2 2).dec
            (kS ⟨0, Finset.mem_singleton_self 0⟩) (cs j)) = 0 :=
  ⟨cfnScheme_isCorrect _ 2 2,
    cfn_statefulCompletenessFailure_eq_zero _ (by decide) (by decide) _ _⟩

/-- Falsification witness for `IsUsefulDecryptor`: the constant-`false` decryptor is not useful
for `cfnScheme` at `n = 2, d = 1`. -/
private example :
    ¬ IsUsefulDecryptor (cfnScheme (fun _ _ => [false]) 1 2).enc
      (fun _ => [false]) (fun _ => false) := by
  intro h
  have htrue := h true
  have hct : List.ofFn (fun _ : Fin 2 => [false, true]) ∈
      ((cfnScheme (fun _ _ => [false]) 1 2).enc (fun _ => [false]) true).support := by
    rw [cfnScheme, PMF.mem_support_map_iff]
    exact ⟨fun _ _ => false, (PMF.mem_support_iff _ _).mpr (by simp), rfl⟩
  have h1 := htrue _ hct
  simp at h1

/-- Falsification witness for `IsCooperative`: a constant-`false` pirate answer vector is not
cooperative on a valid encryption of `true`. -/
private example :
    ¬ IsCooperative (cfnScheme (fun _ _ => [false]) 1 2).enc
      (fun _ => [false]) (fun _ : Fin 1 => List.ofFn (fun _ : Fin 2 => [false, true]))
      (fun _ => false) := by
  intro h
  have hct : List.ofFn (fun _ : Fin 2 => [false, true]) ∈
      ((cfnScheme (fun _ _ => [false]) 1 2).enc (fun _ => [false]) true).support := by
    rw [cfnScheme, PMF.mem_support_map_iff]
    exact ⟨fun _ _ => false, (PMF.mem_support_iff _ _).mpr (by simp), rfl⟩
  have hfalse := h 0 true hct
  simp at hfalse

/-- Falsification witness for `statefulTraceFailure`: an always-`none` tracer fails with
probability `1` against an honest coalition decryptor at `n = 2, d = 1, k = 1`. -/
private example :
    let tts := cfnScheme (fun _ _ => [false]) 1 2
    let badTracer : StatefulTracer 2 1 (Fin 2 → List Bool) (List (List Bool)) Unit :=
      { traceQuery := fun bk => (tts.enc bk true).map fun ct => ((), fun _ => ct)
        traceFinish := fun _ _ => PMF.pure none }
    tts.statefulTraceFailure badTracer {0}
      (fun kS cs => PMF.pure fun j =>
        tts.dec (kS ⟨0, Finset.mem_singleton_self 0⟩) (cs j)) = 1 := by
  intro tts badTracer
  unfold TraitorTracingScheme.statefulTraceFailure
  let μ := tts.statefulExperiment badTracer {0}
      (fun kS cs => PMF.pure fun j => tts.dec (kS ⟨0, Finset.mem_singleton_self 0⟩) (cs j))
  have h1 : μ.toOuterMeasure
      {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧
        ∀ i ∈ ({0} : Finset (Fin 2)), o.accused ≠ some i} = 1 := by
    rw [← μ.tsum_coe, PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    by_cases ho : o ∈ μ.support
    · refine Set.indicator_of_mem ?_ _
      unfold μ TraitorTracingScheme.statefulExperiment badTracer at ho
      rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨⟨keys, bk, tk⟩, hgen, ho⟩ := ho
      rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨⟨_, cs⟩, htrq, ho⟩ := ho
      rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨w, hw, ho⟩ := ho
      obtain ⟨acc, hacc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      rw [PMF.mem_support_pure_iff] at hw hacc
      refine ⟨fun j m hct => ?_, fun _ _ h => by cases hacc.symm.trans h⟩
      rw [hw]
      exact cfnScheme_isCorrect _ 1 2 keys bk tk hgen 0 m (cs j) hct
    · have h0 : μ o = 0 := by simpa [PMF.mem_support_iff] using ho
      simp [h0]
  rw [h1, ENNReal.toReal_one]

/-- Positive witness: exercises `statelessTraceFailure_le_statefulTraceFailure` on `cfnScheme` with
`cfnTracer` at `n = 2, d = 2, b = 1` and verifies `roundRatAnswer` on `(1, 4)` and `(3, 4)`. -/
private example :
    let tts := cfnScheme (fun _ _ => [false, false]) 2 2
    let tr := cfnTracer (fun _ _ => [false, false]) 2 2 1
    tts.statelessTraceFailure (tr.toStateless (fun f => f)) (fun f => f) {0}
        (fun kS => PMF.pure fun ct => tts.dec (kS ⟨0, Finset.mem_singleton_self 0⟩) ct) ≤
      tts.statefulTraceFailure tr {0}
        (fun kS cs => PMF.pure fun j => tts.dec (kS ⟨0, Finset.mem_singleton_self 0⟩) (cs j)) ∧
      roundRatAnswer (1, 4) = false ∧ roundRatAnswer (3, 4) = true := by
  refine ⟨?_, roundRatAnswer_of_abs_lt_half (by norm_num [ratAnswerVal]),
    roundRatAnswer_of_abs_sub_one_lt_half (by norm_num [ratAnswerVal])⟩
  have h :=
    (cfnScheme (fun _ _ => [false, false]) 2 2).statelessTraceFailure_le_statefulTraceFailure
      (cfnTracer (fun _ _ => [false, false]) 2 2 1) (fun f => f) {0}
    (fun kS => PMF.pure fun ct =>
      (cfnScheme (fun _ _ => [false, false]) 2 2).dec (kS ⟨0, Finset.mem_singleton_self 0⟩) ct)
  simpa only [PMF.pure_map] using h

/-- Falsification witness for `UniformStatefulTraitorTracing.IsStatefulSecure` (and hence
`IsStronglyStatefulSecure`): a uniform scheme whose tracer always outputs `none` is not stateful
secure, because the uniform PPT identity pirate is always cooperative and never accused. -/
private example :
    let U : UniformStatefulTraitorTracing Bool encBool :=
      { userCount := fun _ => 2
        queryCount := fun _ => 1
        BK := fun _ => Unit
        TK := fun _ => Unit
        TraceState := fun _ => Unit
        scheme := fun _ =>
          { gen := PMF.pure (fun _ => [], (), ())
            enc := fun _ m => PMF.pure m
            dec := fun _ c => c }
        tracer := fun _ =>
          { traceQuery := fun _ => PMF.pure ((), fun _ => true)
            traceFinish := fun _ _ => PMF.pure none }
        correct := fun _ _ _ _ _ _ _ _ hc => by simpa [PMF.mem_support_pure_iff] using hc }
    ¬ U.IsStatefulSecure ∧ ¬ U.IsStronglyStatefulSecure := by
  intro U
  have hnot : ¬ U.IsStatefulSecure := by
    intro hsec
    let coalGen : ℕ → ProbComp (List Bool) := fun _ => pure [true, false]
    let P : ℕ → List (Option (List Bool)) → List Bool → ProbComp (List Bool) :=
      fun _ _ cs => pure cs
    have hneg := hsec coalGen (by realize_ppt) P (by
      have hid : ComputableInPolyTime
          (fun x : ℕ × List (Option (List Bool)) × List Bool => x.2.2)
          (encStatefulPirateInput encBool) encBits :=
        ComputableInPolyTime.listToBits.comp (by polytime)
      realize_ppt)
    have h1 : ∀ d, (((ProbComp.eval (coalGen d)).bind fun mask =>
        (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
        |>.map fun o => (mask, o)).toOuterMeasure
        {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          ∀ i ∈ maskToFinset (U.userCount d) p.1, p.2.accused ≠ some i}).toNNReal = 1 := by
      intro d
      simp only [U, coalGen, P, TraitorTracingScheme.statefulExperiment, uniformPirateToFin,
        ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
      rw [ite_eq_left]
      · simp
      · refine ⟨fun j m hct => ?_, fun _ _ h => by cases h⟩
        simp only [PMF.mem_support_pure_iff] at hct
        simp [List.getD_eq_getElem?_getD, hct]
    have htend := Cslib.Crypto.negligible_iff_coe.mp hneg 0
    obtain ⟨d, hd⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
    dsimp only at hd
    rw [pow_zero, one_mul, h1 d, NNReal.coe_one] at hd
    exact lt_irrefl _ hd
  exact ⟨hnot, fun hs => hnot hs.isStatefulSecure⟩

/-- Falsification witness for `UniformStatefulTraitorTracing.IsStronglyStatefulSecure.soundness`:
a 2-user uniform scheme whose tracer always accuses user `1` trivially satisfies completeness
(`accused = some 1 ≠ none`), yet directly violates `IsStronglyStatefulSecure.soundness` against
coalition `S = {0}` with false-accusation probability `1`. -/
private example :
    let U : UniformStatefulTraitorTracing Bool encBool :=
      { userCount := fun _ => 2
        queryCount := fun _ => 1
        BK := fun _ => Unit
        TK := fun _ => Unit
        TraceState := fun _ => Unit
        scheme := fun _ =>
          { gen := PMF.pure (fun _ => [], (), ())
            enc := fun _ m => PMF.pure m
            dec := fun _ c => c }
        tracer := fun _ =>
          { traceQuery := fun _ => PMF.pure ((), fun _ => true)
            traceFinish := fun _ _ => PMF.pure (some 1) }
        correct := fun _ _ _ _ _ _ _ _ hc => by simpa [PMF.mem_support_pure_iff] using hc }
    (∀ d (S : Finset (Fin 2)) P, (U.scheme d).statefulCompletenessFailure (U.tracer d) S P = 0) ∧
      ¬ U.IsStronglyStatefulSecure := by
  intro U
  refine ⟨fun d S P => ?_, fun hsec => ?_⟩
  · unfold TraitorTracingScheme.statefulCompletenessFailure
    have h0 : ((U.scheme d).statefulExperiment (U.tracer d) S P).toOuterMeasure
        {o | IsCooperative (U.scheme d).enc o.bk o.ciphertexts o.answers ∧
          o.accused = none} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro o
      by_cases ho : o ∈ ((U.scheme d).statefulExperiment (U.tracer d) S P).support
      · refine Set.indicator_of_notMem (fun h => ?_) _
        simp only [U, TraitorTracingScheme.statefulExperiment, PMF.pure_bind,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at ho
        obtain ⟨_, _, _, rfl, rfl⟩ := ho
        exact Option.some_ne_none 1 h.2
      · have h0 : ((U.scheme d).statefulExperiment (U.tracer d) S P) o = 0 := by
          simpa [PMF.mem_support_iff] using ho
        simp [h0]
    rw [h0, ENNReal.toReal_zero]
  · let coalGen : ℕ → ProbComp (List Bool) := fun _ => pure [true, false]
    let P : ℕ → List (Option (List Bool)) → List Bool → ProbComp (List Bool) :=
      fun _ _ _ => pure []
    have hneg := hsec.soundness coalGen (by realize_ppt) P (by realize_ppt)
    have h1 : ∀ d, (((ProbComp.eval (coalGen d)).bind fun mask =>
        (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
        |>.map fun o => (mask, o)).toOuterMeasure
        {p | ∃ i ∉ maskToFinset (U.userCount d) p.1, p.2.accused = some i}).toNNReal = 1 := by
      intro d
      simp only [U, coalGen, P, TraitorTracingScheme.statefulExperiment, uniformPirateToFin,
        ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
      rw [ite_eq_left]
      · simp
      · exact ⟨1, by simp [maskToFinset], rfl⟩
    have htend := Cslib.Crypto.negligible_iff_coe.mp hneg 0
    obtain ⟨d, hd⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
    dsimp only at hd
    rw [pow_zero, one_mul, h1 d, NNReal.coe_one] at hd
    exact lt_irrefl _ hd

/-- Concrete quantitative witness: evaluates `traitorTracing_dp_tradeoff_strong_sum` at concrete
admissible parameters (`n = 1`, `d = 1`, `b = 1`, `ε = 0`, `δ = 1 / 2`, `β = 1 / 2`) on
`cfnScheme` + `cfnTracer`, together with concrete `cfnQueryCount` and `cfnScheme_keyLength`. -/
private example :
    let tts := cfnScheme (fun _ _ => [false]) 1 2
    let tr := cfnTracer (fun _ _ => [false]) 1 2 1
    let M : (Fin 1 → List Bool) → (Fin 3 → List (List Bool)) → PMF (Fin 3 → ℝ) :=
      fun x qs => (PMF.uniformOfFintype Bool).map fun coin =>
        if coin then countingQueryVec (fun j key => tts.dec key (qs j)) x else fun _ => 0
    let roundR : ℝ → Bool := fun r => decide (1 / 2 ≤ r)
    1 - (1 / 2 : ℝ) - tts.statefulTraceFailure tr (Finset.univ.erase (Fin.last 1))
        (pirateOfQueryMechanism M id roundR (equivEraseSlot (Fin.last 1))) ≤
      Real.exp 0 * (∑ i₀ : Fin 1,
        tts.statefulSoundnessFailure tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M id roundR (equivEraseSlot i₀.castSucc))) +
        (1 : ℝ) * (ENNReal.ofReal (1 / 2)).toReal ∧
      cfnQueryCount (fun _ => 2) 1 = 96 ∧
      (∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = 3) := by
  intro tts tr M roundR
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) 0
      (ENNReal.ofReal (1 / 2)) := by
    intro qs x y _ E
    classical
    rw [Real.exp_zero, ENNReal.ofReal_one, one_mul,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [Set.indicator, Set.mem_preimage, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true, h2]
    split_ifs <;> simp [add_comm]
  have hacc : ∀ (x : Fin 1 → List Bool) (qs : Fin 3 → List (List Bool)),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin 3,
        1 / 2 ≤ |a j - countingQueryVec (fun j key => tts.dec key (qs j)) x j|}).toReal ≤
        1 / 2 := by
    intro x qs
    classical
    have hle : (M x qs).toOuterMeasure {a | ∃ j : Fin 3,
        1 / 2 ≤ |a j - countingQueryVec (fun j key => tts.dec key (qs j)) x j|} ≤
        ENNReal.ofReal (1 / 2) := by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_bool]
      simp only [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true, sub_self, abs_zero, h2]
      have hnt : ¬ ∃ _ : Fin 3, (1 / 2 : ℝ) ≤ 0 := by norm_num
      rw [ite_eq_right hnt, zero_add]
      split_ifs <;> simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hlog3 : Nat.log 2 3 = 1 := by
    have h1 : 1 ≤ Nat.log 2 3 :=
      (Nat.le_log_iff_pow_le (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2' : Nat.log 2 3 < 2 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num)
    omega
  have htrade := traitorTracing_dp_tradeoff_strong_sum (n := 1) (k := 3) le_rfl
    (tts := tts) (cfnScheme_isCorrect _ 1 2) tr (evalQ := fun c key => tts.dec key c)
    (compile := id) (fun _ _ => rfl) (valAns := id) (roundAns := roundR)
    (fun a ha => by
      simp only [id_eq, roundR, decide_eq_false_iff_not, not_le] at ha ⊢
      linarith [(abs_lt.mp ha).2])
    (fun a ha => by
      simp only [id_eq, roundR, decide_eq_true_eq] at ha ⊢
      linarith [(abs_lt.mp ha).1])
    hM ENNReal.ofReal_ne_top hacc
  have hq : cfnQueryCount (fun _ => 2) 1 = 96 := by
    simp [cfnQueryCount, cfnBlockLen, hlog3]
  have hkl : ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = 3 := by
    intro keys bk tk hgen i
    have hk := cfnScheme_keyLength (fun _ _ => [false]) 1 2 hgen i
    rw [hk, cfnIdxWidth, hlog3]
  exact ⟨by simpa using htrade, hq, hkl⟩

end Witnesses

end Cslib.Privacy
