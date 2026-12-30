/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Traitor Tracing Definitions and Theorem 6.5 (DP Lower Bound Reduction)

Core abstract definitions of traitor-tracing schemes (Definitions 6.1–6.3 of `[Vadhan2016]`, §6.1,
printed pp. 51–53 / PDF pp. 52–54), quantitative stateful-traitor-tracing-to-DP tradeoffs, and
uniform strict-PPT Theorem 6.5 over fixed-length `BitString` datasets. See
`CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing` for the full §6.1 module overview,
Theorem 6.4 (one-way-function instantiation), and Corollary 6.6.
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Cslib.Privacy

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Abstract Traitor-Tracing Schemes and Security Definitions (Definitions 6.1–6.3) -/

section AbstractTraitorTracing

/-- Core algorithms `(Gen, Enc, Dec)` of a traitor-tracing scheme for `n` users
([Vadhan2016, Definition 6.1]). The tracing algorithm is supplied separately for the stateless
(Definition 6.2) and stateful-cooperative (Definition 6.3) variants. -/
structure TraitorTracingScheme (n : ℕ) (Key BK TK CT : Type*) where
  /-- Randomized key generation outputting user keys `(k₁, …, kₙ)`, broadcast key `bk`, and
  tracing key `tk`. -/
  gen : PMF ((Fin n → Key) × BK × TK)
  /-- Randomized encryption algorithm taking broadcast key `bk` and a bit message `m : Bool`. -/
  enc : BK → Bool → PMF CT
  /-- Deterministic decryption algorithm taking a user key `kᵢ` and a ciphertext `c`. -/
  dec : Key → CT → Bool

/-- Perfect decryption correctness ([Vadhan2016, Definition 6.1, item 3]): for every key tuple
`(keys, bk, tk)` in the support of `gen`, every user `i`, every bit `m`, and every ciphertext `c`
in the support of `enc bk m`, `dec (keys i) c = m`. -/
@[expose] def TraitorTracingScheme.IsCorrect {n : ℕ} {Key BK TK CT : Type*}
    (tts : TraitorTracingScheme n Key BK TK CT) : Prop :=
  ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support →
    ∀ (i : Fin n) (m : Bool), ∀ c ∈ (tts.enc bk m).support, tts.dec (keys i) c = m

/-- Usefulness of a stateless pirate decoder `decP : CT → Bool` under broadcast key `bk`
([Vadhan2016, Definition 6.2]): `decP` decrypts every supported encryption of `m ∈ {false, true}`
to `m`. -/
@[expose] def IsUsefulDecryptor {BK CT : Type*} (enc : BK → Bool → PMF CT) (bk : BK)
    (decP : CT → Bool) : Prop :=
  ∀ (m : Bool), ∀ c ∈ (enc bk m).support, decP c = m

/-- Equivalence with the probability-1 formulation of usefulness in [Vadhan2016, Definition 6.2]:
`IsUsefulDecryptor enc bk decP` iff `Pr[decP (enc bk m) = m] = 1` for every `m : Bool`. -/
theorem isUsefulDecryptor_iff_prob_eq_one {BK CT : Type*} (enc : BK → Bool → PMF CT) (bk : BK)
    (decP : CT → Bool) :
    IsUsefulDecryptor enc bk decP ↔
      ∀ m : Bool, (enc bk m).toOuterMeasure {c | decP c = m} = 1 := by
  constructor
  · intro h m
    have hcompl : (enc bk m).toOuterMeasure {c | decP c = m}ᶜ = 0 :=
      Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun c hc hne =>
        hne (h m c hc)
    have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal (enc bk m) {c | decP c = m}
    rwa [hcompl, add_zero] at hsum
  · intro h m c hc
    by_contra hne
    have hpos : 0 < enc bk m c := pos_iff_ne_zero.mpr ((PMF.mem_support_iff (enc bk m) c).mp hc)
    have hcompl : 0 < (enc bk m).toOuterMeasure {x | decP x = m}ᶜ := by
      refine lt_of_lt_of_le hpos ?_
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hne)
    have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal (enc bk m) {x | decP x = m}
    rw [h m] at hsum
    have hzero : (enc bk m).toOuterMeasure {x | decP x = m}ᶜ = 0 := by
      have hreal := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_ne_top _ _),
        ENNReal.toReal_one] at hreal
      have htr : ((enc bk m).toOuterMeasure {x | decP x = m}ᶜ).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right
        (Probability.PMF.toOuterMeasure_ne_top _ _)
    exact hcompl.ne' hzero

/-- Outcome of the stateless traitor-tracing experiment ([Vadhan2016, Definition 6.2]). -/
structure StatelessOutcome (n : ℕ) (Key BK DecP : Type*) where
  /-- Generated user keys. -/
  keys : Fin n → Key
  /-- Generated broadcast key. -/
  bk : BK
  /-- Pirate decoder output by the stateless pirate. -/
  decoder : DecP
  /-- Accused user `some i`, or `none` (`⊥`) on tracing failure. -/
  accused : Option (Fin n)

/-- Joint experiment for stateless-pirate tracing ([Vadhan2016, Definition 6.2]): draw
`(keys, bk, tk) ← tts.gen`, run the pirate `P` on `(keys i)_{i ∈ S}` to produce a decoder `decP`,
and run `trace tk decP` to obtain an accused user. -/
@[expose] noncomputable def TraitorTracingScheme.statelessExperiment {n : ℕ}
    {Key BK TK CT DecP : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (trace : TK → DecP → PMF (Option (Fin n))) (S : Finset (Fin n))
    (P : (S → Key) → PMF DecP) : PMF (StatelessOutcome n Key BK DecP) :=
  tts.gen.bind fun ⟨keys, bk, tk⟩ =>
    (P fun i : S => keys i.val).bind fun decP =>
      (trace tk decP).map fun acc => ⟨keys, bk, decP, acc⟩

/-- Tracing failure probability against a stateless pirate ([Vadhan2016, Definition 6.2]):
`Pr[Trace(P̃, tk) ∉ S ∧ P̃ is a useful decryptor]`. -/
@[expose] noncomputable def TraitorTracingScheme.statelessTraceFailure {n : ℕ}
    {Key BK TK CT DecP : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (trace : TK → DecP → PMF (Option (Fin n))) (eval : DecP → CT → Bool)
    (S : Finset (Fin n)) (P : (S → Key) → PMF DecP) : ℝ :=
  ((tts.statelessExperiment trace S P).toOuterMeasure
    {o | IsUsefulDecryptor tts.enc o.bk (eval o.decoder) ∧
      ∀ i ∈ S, o.accused ≠ some i}).toReal

/-- Cooperativeness predicate for a stateful pirate ([Vadhan2016, Definition 6.3]): for every
coordinate `j` where `cs j` is in the support of `enc bk b`, the pirate's answer `w j` equals `b`.
-/
@[expose] def IsCooperative {k : ℕ} {BK CT : Type*} (enc : BK → Bool → PMF CT) (bk : BK)
    (cs : Fin k → CT) (w : Fin k → Bool) : Prop :=
  ∀ (j : Fin k) (b : Bool), cs j ∈ (enc bk b).support → w j = b

/-- A single-query nonadaptive stateful tracing algorithm ([Vadhan2016, Definition 6.3]):
`traceQuery` uses `tk` to produce internal state `st` and a `k`-tuple of ciphertexts `cs`, and
`traceFinish` maps `(st, w)` to an accused user `Option (Fin n)`. -/
structure StatefulTracer (n k : ℕ) (TK CT TraceState : Type*) where
  /-- Generate tracer state and `k` nonadaptive challenge ciphertexts from `tk`. -/
  traceQuery : TK → PMF (TraceState × (Fin k → CT))
  /-- Given tracer state and pirate answers `w : Fin k → Bool`, output an accused user or `none`. -/
  traceFinish : TraceState → (Fin k → Bool) → PMF (Option (Fin n))

/-- Outcome of the stateful traitor-tracing experiment ([Vadhan2016, Definition 6.3]). -/
structure StatefulOutcome (n k : ℕ) (Key BK CT : Type*) where
  /-- Generated user keys. -/
  keys : Fin n → Key
  /-- Generated broadcast key. -/
  bk : BK
  /-- `k` challenge ciphertexts issued by `traceQuery`. -/
  ciphertexts : Fin k → CT
  /-- `k` answer bits returned by the stateful pirate. -/
  answers : Fin k → Bool
  /-- Accused user `some i`, or `none` (`⊥`) on tracing failure. -/
  accused : Option (Fin n)

/-- Joint experiment for stateful-pirate tracing ([Vadhan2016, Definition 6.3]): draw
`(keys, bk, tk) ← tts.gen`, `(st, cs) ← tr.traceQuery tk`, `w ← P (keys|_S) cs`, and
`acc ← tr.traceFinish st w`. -/
@[expose] noncomputable def TraitorTracingScheme.statefulExperiment {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) :
    PMF (StatefulOutcome n k Key BK CT) :=
  tts.gen.bind fun ⟨keys, bk, tk⟩ =>
    (tr.traceQuery tk).bind fun ⟨st, cs⟩ =>
      (P (fun i : S => keys i.val) cs).bind fun w =>
        (tr.traceFinish st w).map fun acc => ⟨keys, bk, cs, w, acc⟩

/-- Combined stateful-tracing failure probability ([Vadhan2016, Definition 6.3]):
`Pr[P cooperates ∧ Trace^P(tk) ∉ S]`. -/
@[expose] noncomputable def TraitorTracingScheme.statefulTraceFailure {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) : ℝ :=
  ((tts.statefulExperiment tr S P).toOuterMeasure
    {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧
      ∀ i ∈ S, o.accused ≠ some i}).toReal

/-- Completeness failure probability of stateful tracing: `Pr[P cooperates ∧ Trace^P(tk) = none]`.
-/
@[expose] noncomputable def TraitorTracingScheme.statefulCompletenessFailure {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) : ℝ :=
  ((tts.statefulExperiment tr S P).toOuterMeasure
    {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧ o.accused = none}).toReal

/-- Unconditional false-accusation soundness failure probability of stateful tracing:
`Pr[∃ i ∉ S, Trace^P(tk) = some i]` (without requiring `P` to cooperate). -/
@[expose] noncomputable def TraitorTracingScheme.statefulSoundnessFailure {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) : ℝ :=
  ((tts.statefulExperiment tr S P).toOuterMeasure
    {o | ∃ i ∉ S, o.accused = some i}).toReal

/-- Splitting `accused ∉ S` into `accused = none` (completeness failure) and
`∃ i ∉ S, accused = some i` (false accusation) bounds Definition 6.3 tracing failure by the sum
of completeness and unconditional soundness failures. -/
theorem TraitorTracingScheme.statefulTraceFailure_le_add {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) :
    tts.statefulTraceFailure tr S P ≤
      tts.statefulCompletenessFailure tr S P + tts.statefulSoundnessFailure tr S P := by
  refine Probability.PMF.toOuterMeasure_toReal_le_add (tts.statefulExperiment tr S P)
    (s := {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧ o.accused = none})
    (t := {o | ∃ i ∉ S, o.accused = some i}) ?_
  rintro ⟨_, _, _, _, acc⟩ ⟨hcoop, hnot⟩
  cases acc with
  | none => exact Or.inl ⟨hcoop, rfl⟩
  | some i => exact Or.inr ⟨i, fun hi => hnot i hi rfl, rfl⟩

/-- Convert a stateful tracer into a stateless tracer by evaluating the pirate decoder `decP`
independently on each challenge ciphertext ([Vadhan2016, §6.1, p. 52]). -/
@[expose] noncomputable def StatefulTracer.toStateless {n k : ℕ}
    {TK CT TraceState DecP : Type*} (tr : StatefulTracer n k TK CT TraceState)
    (eval : DecP → CT → Bool) (tk : TK) (decP : DecP) : PMF (Option (Fin n)) :=
  (tr.traceQuery tk).bind fun ⟨st, cs⟩ => tr.traceFinish st fun j => eval decP (cs j)

/-- **Tracing stateless pirates is easier than tracing stateful cooperative pirates**
([Vadhan2016, §6.1, remark after Definition 6.3, p. 52]): whenever a stateless pirate decoder
`decP` is a useful decryptor, evaluating it on each ciphertext yields cooperative answers, so
stateless tracing failure under `tr.toStateless eval` is at most stateful tracing failure against
the induced stateful pirate. -/
theorem TraitorTracingScheme.statelessTraceFailure_le_statefulTraceFailure {n k : ℕ}
    {Key BK TK CT TraceState DecP : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (eval : DecP → CT → Bool)
    (S : Finset (Fin n)) (P : (S → Key) → PMF DecP) :
    tts.statelessTraceFailure (tr.toStateless eval) eval S P ≤
      tts.statefulTraceFailure tr S (fun kS cs => (P kS).map fun decP j => eval decP (cs j)) := by
  unfold statelessTraceFailure statefulTraceFailure
  let μ : PMF (StatelessOutcome n Key BK DecP × (Fin k → CT)) :=
    tts.gen.bind fun ⟨keys, bk, tk⟩ =>
      (P fun i : S => keys i.val).bind fun decP =>
        (tr.traceQuery tk).bind fun ⟨st, cs⟩ =>
          (tr.traceFinish st fun j => eval decP (cs j)).map fun acc =>
            (⟨keys, bk, decP, acc⟩, cs)
  have h1 : tts.statelessExperiment (tr.toStateless eval) S P = μ.map Prod.fst := by
    simp only [statelessExperiment, StatefulTracer.toStateless, μ, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have h2 : tts.statefulExperiment tr S (fun kS cs => (P kS).map fun decP j => eval decP (cs j)) =
      μ.map fun p => ⟨p.1.keys, p.1.bk, p.2, fun j => eval p.1.decoder (p.2 j), p.1.accused⟩ := by
    simp only [statefulExperiment, μ, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨keys, bk, tk⟩ _ => ?_
    rw [PMF.bind_comm]
  rw [h1, h2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono ?_)
  rintro ⟨⟨keys, bk, decP, acc⟩, cs⟩ ⟨huse, hnot⟩
  exact ⟨fun j b hcs => huse b (cs j) hcs, hnot⟩

end AbstractTraitorTracing

/-! ### 2. Quantitative Stateful Traitor Tracing ⇒ DP Counting-Query Lower Bounds (Theorem 6.5) -/

section QuantitativeTheorem65

/-- Bijection `Fin n ≃ Finset.univ.erase m` matching `datasetOfCoalitionView`: when `m = Fin.last n`
it sends `r ↦ r.castSucc`; when `m = i₀.castSucc` it places `Fin.last n` at slot `i₀` and keeps
every `r ≠ i₀` at `r.castSucc`. -/
@[expose] def equivEraseSlot {n : ℕ} (m : Fin (n + 1)) :
    Fin n ≃ (Finset.univ.erase m : Finset (Fin (n + 1))) where
  toFun r :=
    if hm : r.castSucc = m then
      ⟨Fin.last n, Finset.mem_erase.mpr
        ⟨fun h => Fin.castSucc_ne_last r (hm.trans h.symm), Finset.mem_univ _⟩⟩
    else
      ⟨r.castSucc, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩⟩
  invFun x :=
    if hx : x.val = Fin.last n then
      m.castPred (fun h => (Finset.mem_erase.mp x.property).1 (hx.trans h.symm))
    else
      x.val.castPred hx
  left_inv r := by
    by_cases hm : r.castSucc = m
    · simp only [hm, ↓reduceDIte]
      subst hm
      exact Fin.castPred_castSucc
    · simp only [hm, ↓reduceDIte, Fin.castSucc_ne_last, Fin.castPred_castSucc]
  right_inv x := by
    apply Subtype.ext
    by_cases hx : x.val = Fin.last n
    · have hmne : m ≠ Fin.last n := fun h => (Finset.mem_erase.mp x.property).1 (hx.trans h.symm)
      simp only [hx, ↓reduceDIte, Fin.castSucc_castPred m hmne]
    · have hne : x.val ≠ m := (Finset.mem_erase.mp x.property).1
      simp only [hx, ↓reduceDIte, Fin.castSucc_castPred x.val hx, hne]

/-- Rounding an accurate counting-query answer vector `a : Fin k → Answer` (error `< 1 / 2` on all
`k` decryption counting queries) yields cooperative answers whenever the traitor-tracing scheme is
correct and `1 ≤ n`. -/
private theorem isCooperative_round_of_correct {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {keys : Fin (n + 1) → Key} {bk : BK} {tk : TK}
    (hgen : (keys, bk, tk) ∈ tts.gen.support)
    {S : Finset (Fin (n + 1))} (e : Fin n ≃ S) (cs : Fin k → CT) {a : Fin k → Answer}
    (ha : ∀ j : Fin k,
      |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
        (fun r => keys (e r).val) j| < 1 / 2) :
    IsCooperative tts.enc bk cs (fun j => roundAns (a j)) := by
  intro j b hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg : countingQueryVec (fun j key => evalQ (compile (cs j)) key)
      (fun r => keys (e r).val) j = if b then 1 else 0 := by
    rw [countingQueryVec, Fintype.card_fin]
    have hall : ∀ r : Fin n, evalQ (compile (cs j)) (keys (e r).val) = b := fun r =>
      (hcomp (cs j) (keys (e r).val)).trans (hcorr keys bk tk hgen (e r).val b (cs j) hcs)
    cases b with
    | false =>
      have hemp : (Finset.univ.filter fun r : Fin n =>
          evalQ (compile (cs j)) (keys (e r).val) = true) = ∅ := by
        ext r
        simp [hall r]
      simp [hemp]
    | true =>
      have huniv : (Finset.univ.filter fun r : Fin n =>
          evalQ (compile (cs j)) (keys (e r).val) = true) = Finset.univ := by
        ext r
        simp [hall r]
      simp [huniv, div_self hn_pos.ne']
  have hj := ha j
  rw [havg] at hj
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hj
    exact hround_false (a j) hj
  | true =>
    simp only [↓reduceIte] at hj
    exact hround_true (a j) hj

/-- Stateful pirate built from a counting-query mechanism `M`, query compiler `compile`, answer
rounding `roundAns`, and coalition-to-dataset bijection `e : Fin n ≃ S` ([Vadhan2016, Theorem 6.5
proof, p. 53]). -/
@[expose] noncomputable def pirateOfQueryMechanism {n k : ℕ} {Key CT Q Answer : Type*}
    (M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)) (compile : CT → Q)
    (roundAns : Answer → Bool) {S : Finset (Fin (n + 1))} (e : Fin n ≃ S) :
    (S → Key) → (Fin k → CT) → PMF (Fin k → Bool) :=
  fun kS cs => (M (fun r => kS (e r)) (fun j => compile (cs j))).map fun a j => roundAns (a j)

private theorem statefulExperiment_not_cooperative_le {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {β : ℝ}
    (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β)
    (S : Finset (Fin (n + 1))) (e : Fin n ≃ S) :
    ((tts.statefulExperiment tr S (pirateOfQueryMechanism M compile roundAns e)).toOuterMeasure
      {o | ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers}).toReal ≤ β := by
  have hβ0 : 0 ≤ β := by
    obtain ⟨⟨keys₀, _, tk₀⟩, _⟩ := tts.gen.support_nonempty
    obtain ⟨⟨_, cs₀⟩, _⟩ := (tr.traceQuery tk₀).support_nonempty
    exact ENNReal.toReal_nonneg.trans
      (hacc (fun r => keys₀ (e r).val) (fun j => compile (cs₀ j)))
  rw [← ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hβ0]
  unfold TraitorTracingScheme.statefulExperiment pirateOfQueryMechanism
  have hzero_compl : tts.gen.toOuterMeasure tts.gen.supportᶜ = 0 :=
    Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ h hnot => hnot h
  refine (Probability.PMF.toOuterMeasure_bind_le_add tts.gen _ tts.gen.supportᶜ
    {o : StatefulOutcome (n + 1) k Key BK CT |
      ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers} (ENNReal.ofReal β)
    fun ⟨keys, bk, tk⟩ hgen _ => ?_).trans (by rw [hzero_compl, zero_add])
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ⟨st, cs⟩ => ?_
  dsimp only
  rw [PMF.bind_map]
  have hsub :
      (M (fun r => keys (e r).val) (fun j => compile (cs j))).toOuterMeasure
        {a | ∃ j : Fin k, 1 / 2 ≤
          |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
            (fun r => keys (e r).val) j|} ≤ ENNReal.ofReal β :=
    (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hβ0).mpr
      (hacc _ _)
  refine le_trans ?_ hsub
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : ∀ j : Fin k,
      |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
        (fun r => keys (e r).val) j| < 1 / 2
  · have hcoop :=
      isCooperative_round_of_correct hn hcorr hcomp hround_false hround_true hgen e cs ha
    have hzero :
        ((tr.traceFinish st (fun j => roundAns (a j))).map fun acc =>
            (⟨keys, bk, cs, fun j => roundAns (a j), acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
          ).toOuterMeasure {o | ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers} = 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      exact Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ _ h => h hcoop
    simp [hzero]
  · have hmem : a ∈ {a | ∃ j : Fin k, 1 / 2 ≤
        |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
          (fun r => keys (e r).val) j|} := by
      simpa only [Set.mem_ofPred_eq, not_forall, not_lt] using ha
    rw [Set.indicator_of_mem hmem]
    exact mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _)

private theorem statefulExperiment_accused_notMem_le {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {β : ℝ}
    (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β)
    (S : Finset (Fin (n + 1))) (e : Fin n ≃ S) :
    ((tts.statefulExperiment tr S (pirateOfQueryMechanism M compile roundAns e)).toOuterMeasure
      {o | ∀ i ∈ S, o.accused ≠ some i}).toReal ≤
      β + tts.statefulTraceFailure tr S (pirateOfQueryMechanism M compile roundAns e) := by
  refine (Probability.PMF.toOuterMeasure_toReal_le_add
    (tts.statefulExperiment tr S (pirateOfQueryMechanism M compile roundAns e))
    (s := {o | ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers})
    (t := {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧
      ∀ i ∈ S, o.accused ≠ some i}) ?_).trans
    (add_le_add
      (statefulExperiment_not_cooperative_le hn hcorr tr hcomp hround_false hround_true hacc S e)
      le_rfl)
  intro o ho
  by_cases hcoop : IsCooperative tts.enc o.bk o.ciphertexts o.answers
  · exact Or.inr ⟨hcoop, ho⟩
  · exact Or.inl hcoop

/-- Single-user differential-privacy step for Theorem 6.5: swapping user `i₀.castSucc` with
`Fin.last n` in the pirate's dataset scales the probability of accusing `i₀.castSucc` by at most
`exp ε` plus `δ`. -/
theorem traitorTracing_dp_single_user {n k : ℕ} {Key BK TK CT TraceState Q Answer : Type*}
    (tts : TraitorTracingScheme (n + 1) Key BK TK CT)
    (tr : StatefulTracer (n + 1) k TK CT TraceState) (compile : CT → Q)
    (roundAns : Answer → Bool)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (i₀ : Fin n) :
    (tts.statefulExperiment tr (Finset.univ.erase (Fin.last n))
      (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))).toOuterMeasure
      {o | o.accused = some i₀.castSucc} ≤
      ENNReal.ofReal (Real.exp ε) *
        (tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc} + δ := by
  let rnd : (Fin k → Answer) → (Fin k → Bool) := fun a j => roundAns (a j)
  let run (keys : Fin (n + 1) → Key) (bk : BK) (st : TraceState) (cs : Fin k → CT)
      (x : Fin n → Key) : ℝ≥0∞ :=
    (((M x (fun j => compile (cs j))).map rnd).bind fun w =>
      (tr.traceFinish st w).map fun acc =>
        (⟨keys, bk, cs, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)).toOuterMeasure
      {o | o.accused = some i₀.castSucc}
  dsimp only [TraitorTracingScheme.statefulExperiment, pirateOfQueryMechanism]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc ∑' p, tts.gen p *
        ((tr.traceQuery p.2.2).bind fun q =>
          ((M (fun r => p.1 (equivEraseSlot (Fin.last n) r).val)
            (fun j => compile (q.2 j))).map rnd).bind fun w =>
            (tr.traceFinish q.1 w).map fun acc =>
              (⟨p.1, p.2.1, q.2, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
          ).toOuterMeasure {o | o.accused = some i₀.castSucc}
      ≤ ∑' p, tts.gen p *
          (ENNReal.ofReal (Real.exp ε) *
            ((tr.traceQuery p.2.2).bind fun q =>
              ((M (fun r => p.1 (equivEraseSlot i₀.castSucc r).val)
                (fun j => compile (q.2 j))).map rnd).bind fun w =>
                (tr.traceFinish q.1 w).map fun acc =>
                  (⟨p.1, p.2.1, q.2, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
              ).toOuterMeasure {o | o.accused = some i₀.castSucc} + δ) := by
        refine tsum_le_tsum fun ⟨keys, bk, tk⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        calc ∑' q, tr.traceQuery tk q *
              run keys bk q.1 q.2 (fun r => keys (equivEraseSlot (Fin.last n) r).val)
            ≤ ∑' q, tr.traceQuery tk q *
                (ENNReal.ofReal (Real.exp ε) *
                  run keys bk q.1 q.2 (fun r => keys (equivEraseSlot i₀.castSucc r).val) + δ) := by
              refine tsum_le_tsum fun ⟨st, cs⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
              have hupd : (fun r => keys (equivEraseSlot i₀.castSucc r).val) =
                  Function.update (fun r => keys (equivEraseSlot (Fin.last n) r).val)
                    i₀ (keys (Fin.last n)) :=
                funext fun r => by
                  by_cases hr : r = i₀
                  · subst hr
                    simp [equivEraseSlot]
                  · simp [equivEraseSlot, hr, Fin.castSucc_inj]
              exact (((hM (fun j => compile (cs j))).map rnd).bind fun w =>
                (tr.traceFinish st w).map fun acc =>
                  (⟨keys, bk, cs, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT))
                (hupd ▸ hammingAdjacent_update _ i₀ _) {o | o.accused = some i₀.castSucc}
          _ = ENNReal.ofReal (Real.exp ε) *
                (∑' q, tr.traceQuery tk q *
                  run keys bk q.1 q.2 (fun r => keys (equivEraseSlot i₀.castSucc r).val)) + δ := by
              simp_rw [mul_add, mul_left_comm (tr.traceQuery tk _) (ENNReal.ofReal (Real.exp ε))]
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
                (tr.traceQuery tk).tsum_coe, one_mul]
    _ = ENNReal.ofReal (Real.exp ε) *
          (∑' p, tts.gen p *
            ((tr.traceQuery p.2.2).bind fun q =>
              ((M (fun r => p.1 (equivEraseSlot i₀.castSucc r).val)
                (fun j => compile (q.2 j))).map rnd).bind fun w =>
                (tr.traceFinish q.1 w).map fun acc =>
                  (⟨p.1, p.2.1, q.2, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
              ).toOuterMeasure {o | o.accused = some i₀.castSucc}) + δ := by
        simp_rw [mul_add, mul_left_comm (tts.gen _) (ENNReal.ofReal (Real.exp ε))]
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tts.gen.tsum_coe, one_mul]

/-- Core DP sum-over-coalitions step for stateful traitor tracing: accusing some member of
`S₀ = univ.erase (Fin.last n)` is bounded by `exp ε` times the sum over `i₀ : Fin n` of falsely
accusing `i₀.castSucc` when `i₀.castSucc` is removed from the coalition, plus `n · δ`. -/
theorem traitorTracing_dp_sum_step {n k : ℕ} {Key BK TK CT TraceState Q Answer : Type*}
    (tts : TraitorTracingScheme (n + 1) Key BK TK CT)
    (tr : StatefulTracer (n + 1) k TK CT TraceState) (compile : CT → Q)
    (roundAns : Answer → Bool)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (hδ : δ ≠ ⊤) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    ((tts.statefulExperiment tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))).toOuterMeasure
      {o | ∃ i ∈ S₀, o.accused = some i}).toReal ≤
      Real.exp ε * (∑ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal) +
        (n : ℝ) * δ.toReal := by
  classical
  intro S₀
  let μ₀ := tts.statefulExperiment tr S₀
    (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))
  have hunion : {o : StatefulOutcome (n + 1) k Key BK CT | ∃ i ∈ S₀, o.accused = some i} =
      ⋃ i₀ ∈ (Finset.univ : Finset (Fin n)), {o | o.accused = some i₀.castSucc} := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, S₀, Finset.mem_erase]
    exact ⟨fun ⟨i, ⟨hi, _⟩, h⟩ =>
        ⟨i.castPred hi, ⟨trivial, by simpa only [Fin.castSucc_castPred] using h⟩⟩,
      fun ⟨i₀, _, h⟩ => ⟨i₀.castSucc, ⟨Fin.castSucc_ne_last i₀, trivial⟩, h⟩⟩
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i₀ => {o : StatefulOutcome (n + 1) k Key BK CT | o.accused = some i₀.castSucc}) :=
    fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
      hne (Fin.castSucc_inj.mp (Option.some.inj (h1.symm.trans h2)))
  rw [hunion, Probability.PMF.toOuterMeasure_biUnion_finset μ₀ Finset.univ hdisj,
    ENNReal.toReal_sum fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _]
  have hterm : ∀ i₀ : Fin n,
      (μ₀.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal ≤
        Real.exp ε * ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal + δ.toReal := fun i₀ => by
    have hdp_en := traitorTracing_dp_single_user tts tr compile roundAns hM i₀
    ennreal_to_real using hdp_en
  calc ∑ i₀ : Fin n, (μ₀.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal
      ≤ ∑ i₀ : Fin n, (Real.exp ε *
          ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
            {o | o.accused = some i₀.castSucc}).toReal + δ.toReal) :=
        Finset.sum_le_sum fun i₀ _ => hterm i₀
    _ = Real.exp ε * (∑ i₀ : Fin n,
          ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
            {o | o.accused = some i₀.castSucc}).toReal) + (n : ℝ) * δ.toReal := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- Lower bound on accusing a coalition member in `S₀ = univ.erase (Fin.last n)` for an
accurate counting-query mechanism (shared by `traitorTracing_dp_tradeoff_sum` and
`traitorTracing_dp_tradeoff_strong_sum`). -/
private theorem statefulExperiment_accused_mem_ge {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {β : ℝ}
    (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    1 - β - tts.statefulTraceFailure tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) ≤
      ((tts.statefulExperiment tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))).toOuterMeasure
        {o | ∃ i ∈ S₀, o.accused = some i}).toReal := by
  intro S₀
  let μ₀ := tts.statefulExperiment tr S₀
    (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))
  have hS₀_compl :
      (μ₀.toOuterMeasure {o | ∃ i ∈ S₀, o.accused = some i}ᶜ).toReal ≤
        β + tts.statefulTraceFailure tr S₀
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) := by
    have heq : {o : StatefulOutcome (n + 1) k Key BK CT | ∃ i ∈ S₀, o.accused = some i}ᶜ =
        {o | ∀ i ∈ S₀, o.accused ≠ some i} := by
      ext o
      simp
    rw [heq]
    exact statefulExperiment_accused_notMem_le hn hcorr tr hcomp hround_false hround_true hacc S₀
      (equivEraseSlot (Fin.last n))
  linarith [Probability.PMF.toOuterMeasure_toReal_compl μ₀ {o | ∃ i ∈ S₀, o.accused = some i}]

/-- **Quantitative stateful-traitor-tracing-to-DP tradeoff (sum-of-erasures form, Definition 6.3)**
([Vadhan2016, Theorem 6.5]): for a correct `(n + 1)`-user scheme (`1 ≤ n`) and an `(ε, δ)`-DP
counting-query mechanism `M` with error `< 1 / 2` except with probability `β`,
`1 - β - ξ₀ ≤ exp ε · (n · β + ∑ i₀, ξ_{i₀}) + n · δ`, where `ξ₀` is the Definition 6.3 tracing
failure on `S₀ = univ.erase (Fin.last n)` and `ξ_{i₀}` is the failure on
`S'(i₀) = univ.erase i₀.castSucc`. -/
theorem traitorTracing_dp_tradeoff_sum {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (hδ : δ ≠ ⊤)
    {β : ℝ} (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    1 - β - tts.statefulTraceFailure tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) ≤
      Real.exp ε * ((n : ℝ) * β + ∑ i₀ : Fin n,
        tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))) +
        (n : ℝ) * δ.toReal := by
  intro S₀
  have hS₀_ge := statefulExperiment_accused_mem_ge hn hcorr tr hcomp hround_false hround_true hacc
  have hstep := traitorTracing_dp_sum_step tts tr compile roundAns hM hδ
  have hsum_le :
      (∑ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal) ≤
        (n : ℝ) * β + ∑ i₀ : Fin n,
          tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := by
    have hpt : ∀ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal ≤
          β + tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := fun i₀ =>
      (Probability.PMF.toOuterMeasure_toReal_mono_on_support _
        (t := {o | ∀ i ∈ Finset.univ.erase i₀.castSucc, o.accused ≠ some i})
        fun _ _ ho i hi hacc_i =>
          (Finset.mem_erase.mp hi).1 (Option.some.inj (hacc_i.symm.trans ho))).trans
        (statefulExperiment_accused_notMem_le hn hcorr tr hcomp hround_false hround_true hacc
          (Finset.univ.erase i₀.castSucc) (equivEraseSlot i₀.castSucc))
    calc ∑ i₀ : Fin n,
          ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
            {o | o.accused = some i₀.castSucc}).toReal
        ≤ ∑ i₀ : Fin n, (β + tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))) :=
          Finset.sum_le_sum fun i₀ _ => hpt i₀
      _ = (n : ℝ) * β + ∑ i₀ : Fin n,
            tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
              (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  exact hS₀_ge.trans (hstep.trans
    (add_le_add (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos ε).le) le_rfl))

/-- **Quantitative stateful-traitor-tracing-to-DP tradeoff (strong soundness form)**
([Vadhan2016, Theorem 6.5]): using unconditional false-accusation soundness on the erased
coalitions removes the `n · exp ε · β` term, ruling out any constant failure probability
`β < 9 / 10` at `(1, 1 / (10 n))`-DP. -/
theorem traitorTracing_dp_tradeoff_strong_sum {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (hδ : δ ≠ ⊤)
    {β : ℝ} (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    1 - β - tts.statefulTraceFailure tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) ≤
      Real.exp ε * (∑ i₀ : Fin n,
        tts.statefulSoundnessFailure tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))) +
        (n : ℝ) * δ.toReal := by
  intro S₀
  have hS₀_ge := statefulExperiment_accused_mem_ge hn hcorr tr hcomp hround_false hround_true hacc
  have hstep := traitorTracing_dp_sum_step tts tr compile roundAns hM hδ
  have hsum_le :
      (∑ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal) ≤
        ∑ i₀ : Fin n,
          tts.statefulSoundnessFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := by
    refine Finset.sum_le_sum fun i₀ _ =>
      Probability.PMF.toOuterMeasure_toReal_mono_on_support _
        (t := {o : StatefulOutcome (n + 1) k Key BK CT |
          ∃ i ∉ Finset.univ.erase i₀.castSucc, o.accused = some i})
        fun _ _ ho => ⟨i₀.castSucc, Finset.notMem_erase _ _, ho⟩
  exact hS₀_ge.trans (hstep.trans
    (add_le_add (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos ε).le) le_rfl))

end QuantitativeTheorem65

/-! ### 3. Uniform Strict-PPT Traitor Tracing and Theorem 6.5 -/

section UniformTheorem65

/-- Real value of a rational-pair answer `(p, q) : ℤ × ℕ` (`p / q`, with `0` at `q = 0`). -/
@[expose] noncomputable def ratAnswerVal (a : ℤ × ℕ) : ℝ :=
  (a.1 : ℝ) / (a.2 : ℝ)

/-- Polynomial-time threshold rounding for a rational-pair answer `(p, q) : ℤ × ℕ`: returns `true`
iff `0 < q` and `q ≤ 2 * p` (i.e., `1 / 2 ≤ p / q`). -/
@[expose] def roundRatAnswer (a : ℤ × ℕ) : Bool :=
  decide ((a.2 : ℤ) ≤ 2 * a.1 ∧ 0 < a.2)

/-- `roundRatAnswer` is computable in polynomial time under binary integer and natural encodings. -/
@[fun_prop]
theorem computableInPolyTime_roundRatAnswer :
    ComputableInPolyTime roundRatAnswer (encProd encIntBin encNat) encBool := by
  have hq : ComputableInPolyTime (fun a : ℤ × ℕ => (a.2 : ℤ))
      (encProd encIntBin encNat) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encIntBin encNat)
  have h2p : ComputableInPolyTime (fun a : ℤ × ℕ => (2 : ℤ) * a.1)
      (encProd encIntBin encNat) encIntBin :=
    ComputableInPolyTime.intBin_mul' (.const 2) (ComputableInPolyTime.fst encIntBin encNat)
  have hle : ComputableInPolyTime (fun a : ℤ × ℕ => decide ((a.2 : ℤ) ≤ 2 * a.1))
      (encProd encIntBin encNat) encBool :=
    ComputableInPolyTime.intBin_le' hq h2p
  have hpos : ComputableInPolyTime (fun a : ℤ × ℕ => decide (0 < a.2))
      (encProd encIntBin encNat) encBool :=
    ComputableInPolyTime.binary_lt' (.const 0) (ComputableInPolyTime.snd encIntBin encNat)
  exact (ComputableInPolyTime.bool_and.comp (hle.prod hpos)).of_enc_eq fun a => by
    simp only [Function.comp_apply, roundRatAnswer, Bool.decide_and]

/-- `roundRatAnswer` rounds any rational within `< 1 / 2` of `0` to `false`. -/
theorem roundRatAnswer_of_abs_lt_half {a : ℤ × ℕ} (h : |ratAnswerVal a| < 1 / 2) :
    roundRatAnswer a = false := by
  rcases Nat.eq_zero_or_pos a.2 with h0 | hpos
  · simp [roundRatAnswer, h0]
  · have hqR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr hpos
    have hlt : (a.1 : ℝ) / (a.2 : ℝ) < 1 / 2 := (abs_lt.mp h).2
    have h2 : (2 : ℝ) * (a.1 : ℝ) < (a.2 : ℝ) := by
      have := (div_lt_iff₀ hqR).mp hlt
      linarith
    have hZ : 2 * a.1 < (a.2 : ℤ) := by exact_mod_cast h2
    simp only [roundRatAnswer, decide_eq_false_iff_not, not_and]
    intro hle
    omega

/-- `roundRatAnswer` rounds any rational within `< 1 / 2` of `1` to `true`. -/
theorem roundRatAnswer_of_abs_sub_one_lt_half {a : ℤ × ℕ} (h : |ratAnswerVal a - 1| < 1 / 2) :
    roundRatAnswer a = true := by
  have hpos : 0 < a.2 := by
    by_contra h0
    have ha0 : a.2 = 0 := Nat.eq_zero_of_not_pos h0
    simp only [ratAnswerVal, ha0, Nat.cast_zero, div_zero, zero_sub, abs_neg, abs_one] at h
    norm_num at h
  have hqR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr hpos
  have hgt : 1 / 2 < (a.1 : ℝ) / (a.2 : ℝ) := by
    have h1 := (abs_lt.mp h).1
    unfold ratAnswerVal at h1
    linarith
  have h2 : (a.2 : ℝ) < 2 * (a.1 : ℝ) := by
    have := (lt_div_iff₀ hqR).mp hgt
    linarith
  have hZ : (a.2 : ℤ) ≤ 2 * a.1 := by
    have : (a.2 : ℤ) < 2 * a.1 := by exact_mod_cast h2
    omega
  simp [roundRatAnswer, hZ, hpos]

/-- Decode a Boolean membership mask `mask : List Bool` into a coalition `Finset (Fin n)`. -/
@[expose] def maskToFinset (n : ℕ) (mask : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => mask.getD i.val false = true

/-- Coalition view exposed to a uniform stateful pirate: user `i ∈ S` is revealed as
`some (keys i)` while every `i ∉ S` is masked as `none`. -/
@[expose] def coalitionView {n : ℕ} (S : Finset (Fin n)) (keys : Fin n → List Bool) :
    List (Option (List Bool)) :=
  List.ofFn fun i : Fin n => if i ∈ S then some (keys i) else none

/-- Deterministic uniform missing-slot dataset builder: given a length-`(n + 1)` coalition view
with one missing slot, fills that slot with the last user's key (producing `[k₀, …, k_{n-1}]` on
`S₀ = univ.erase (Fin.last n)` and `Function.update [k₀, …, k_{n-1}] i₀ kₙ` on
`S'(i₀) = univ.erase i₀.castSucc`). -/
private def datasetOfCoalitionView (view : List (Option (List Bool))) : List (List Bool) :=
  let lastKey := (view.getLast?.join).getD []
  view.dropLast.map fun o => o.getD lastKey

private theorem datasetOfCoalitionView_coalitionView {n : ℕ} (m : Fin (n + 1))
    (keys : Fin (n + 1) → List Bool) :
    datasetOfCoalitionView (coalitionView (Finset.univ.erase m) keys) =
      List.ofFn fun r : Fin n => keys (equivEraseSlot m r).val := by
  apply List.ext_getElem
  · simp [datasetOfCoalitionView, coalitionView]
  · intro r hr1 hr2
    have hrn : r < n := by simpa [List.length_ofFn] using hr2
    let rf : Fin n := ⟨r, hrn⟩
    have hdrop : (coalitionView (Finset.univ.erase m) keys).dropLast[r]'(by
        simpa [datasetOfCoalitionView] using hr1) =
        if rf.castSucc ∈ Finset.univ.erase m then some (keys rf.castSucc) else none := by
      rw [List.getElem_dropLast]
      simp only [coalitionView, List.getElem_ofFn]
      rfl
    have hlast_eq : (coalitionView (Finset.univ.erase m) keys).getLast? =
        some (if Fin.last n ∈ Finset.univ.erase m then some (keys (Fin.last n)) else none) := by
      rw [List.getLast?_eq_getElem?]
      simp only [coalitionView, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn,
        Nat.lt_succ_self, ↓reduceDIte]
      rfl
    simp only [datasetOfCoalitionView, List.getElem_map, hdrop, List.getElem_ofFn, equivEraseSlot,
      Equiv.coe_fn_mk]
    have hrf : (⟨r, hrn⟩ : Fin n) = rf := rfl
    rw [hrf]
    by_cases hm : rf.castSucc = m
    · have hlast_mem : Fin.last n ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨fun h => Fin.castSucc_ne_last rf (hm.trans h.symm), Finset.mem_univ _⟩
      simp [hm, hlast_eq, hlast_mem]
    · have hm_mem : rf.castSucc ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
      simp [hm, hm_mem]

private theorem computableInPolyTime_datasetOfCoalitionView :
    ComputableInPolyTime datasetOfCoalitionView
      (encList (encSilentOption encBits)) (encList encBits) := by
  have hlast : ComputableInPolyTime (fun v : List (Option (List Bool)) => (v.getLast?.join).getD [])
      (encList (encSilentOption encBits)) encBits := by
    have heq : (fun v : List (Option (List Bool)) => (v.getLast?.join).getD []) =
        fun v => ((v[v.length - 1]?).getD none).getD [] := by
      funext v
      cases v with
      | nil => rfl
      | cons a tl =>
        rw [List.getLast?_eq_getElem?]
        simp only [List.length_cons, Nat.add_sub_cancel]
        cases (a :: tl)[tl.length]? <;> rfl
    rw [heq]
    polytime
  have hdrop : ComputableInPolyTime (fun v : List (Option (List Bool)) => v.dropLast)
      (encList (encSilentOption encBits)) (encList (encSilentOption encBits)) := by
    have heq : (fun v : List (Option (List Bool)) => v.dropLast) =
        fun v => v.take (v.length - 1) := by
      funext v
      rw [List.dropLast_eq_take]
    rw [heq]
    polytime
  unfold datasetOfCoalitionView
  exact ComputableInPolyTime.mapWith (encP := encBits) (encA := encSilentOption encBits)
    (encB := encBits) (f := fun p : List Bool × Option (List Bool) => p.2.getD p.1)
    (by polytime) hlast hdrop

/-- Encoding for the input `(1^d, view, cs)` of a uniform stateful pirate. -/
abbrev encStatefulPirateInput {CT : Type} (encCT : CT ↪ List Bool) :
    ℕ × List (Option (List Bool)) × List CT ↪ List Bool :=
  encProd encUnary (encProd (encList (encSilentOption encBits)) (encList encCT))

/-- A uniform family of stateful traitor-tracing schemes indexed by security parameter `d`, with
user count `n d`, tracing query count `k d`, bit-word keys, and encoded ciphertexts `CT`. -/
structure UniformStatefulTraitorTracing (CT : Type) (encCT : CT ↪ List Bool) where
  /-- Number of users `n d` at security parameter `d`. -/
  userCount : ℕ → ℕ
  /-- Number of tracing ciphertext queries `k d` at security parameter `d`. -/
  queryCount : ℕ → ℕ
  /-- Broadcast key type at security parameter `d`. -/
  BK : ℕ → Type
  /-- Tracing key type at security parameter `d`. -/
  TK : ℕ → Type
  /-- Tracer internal state type at security parameter `d`. -/
  TraceState : ℕ → Type
  /-- Core traitor-tracing scheme at security parameter `d`. -/
  scheme : ∀ d, TraitorTracingScheme (userCount d) (List Bool) (BK d) (TK d) CT
  /-- Single-query nonadaptive stateful tracer at security parameter `d`. -/
  tracer : ∀ d, StatefulTracer (userCount d) (queryCount d) (TK d) CT (TraceState d)
  /-- Perfect decryption correctness at every security parameter. -/
  correct : ∀ d, (scheme d).IsCorrect

/-- Convert a word-level stateful pirate `P` into a typed `Fin (k d)` pirate on `S`. -/
@[expose] noncomputable def uniformPirateToFin {n k : ℕ} {CT : Type}
    (P : List (Option (List Bool)) → List CT → ProbComp (List Bool))
    (S : Finset (Fin n)) :
    (S → List Bool) → (Fin k → CT) → PMF (Fin k → Bool) :=
  fun kS cs =>
    (ProbComp.eval (P (List.ofFn fun i : Fin n => if hi : i ∈ S then some (kS ⟨i, hi⟩) else none)
      (List.ofFn cs))).map fun w j => w.getD j.val false

/-- Uniform Definition 6.3 security against stateful cooperative pirates: for every uniform
strict-PPT coalition sampler `coalGen` and every uniform strict-PPT stateful pirate `P`, the
expected tracing failure probability over `mask ← coalGen d` is negligible in `d`. -/
@[expose] def UniformStatefulTraitorTracing.IsStatefulSecure {CT : Type}
    {encCT : CT ↪ List Bool} (U : UniformStatefulTraitorTracing CT encCT) : Prop :=
  ∀ (coalGen : ℕ → ProbComp (List Bool)),
    IsPPTOn encUnary encBits coalGen →
    ∀ (P : ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool)),
      IsPPTOn (encStatefulPirateInput encCT) encBits (fun x => P x.1 x.2.1 x.2.2) →
      Negligible fun d =>
        (((ProbComp.eval (coalGen d)).bind fun mask =>
          (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
          |>.map fun o => (mask, o)).toOuterMeasure
          {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
            ∀ i ∈ maskToFinset (U.userCount d) p.1, p.2.accused ≠ some i}).toNNReal

/-- Uniform strong stateful security: both completeness failure on cooperative pirates and
unconditional false-accusation soundness failure (without requiring cooperativeness) are
negligible in `d` for every uniform strict-PPT coalition sampler and stateful pirate. -/
structure UniformStatefulTraitorTracing.IsStronglyStatefulSecure {CT : Type}
    {encCT : CT ↪ List Bool} (U : UniformStatefulTraitorTracing CT encCT) : Prop where
  /-- Negligible completeness failure on cooperative pirates. -/
  completeness : ∀ (coalGen : ℕ → ProbComp (List Bool)),
    IsPPTOn encUnary encBits coalGen →
    ∀ (P : ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool)),
      IsPPTOn (encStatefulPirateInput encCT) encBits (fun x => P x.1 x.2.1 x.2.2) →
      Negligible fun d =>
        (((ProbComp.eval (coalGen d)).bind fun mask =>
          (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
          |>.map fun o => (mask, o)).toOuterMeasure
          {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
            p.2.accused = none}).toNNReal
  /-- Negligible unconditional false-accusation probability. -/
  soundness : ∀ (coalGen : ℕ → ProbComp (List Bool)),
    IsPPTOn encUnary encBits coalGen →
    ∀ (P : ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool)),
      IsPPTOn (encStatefulPirateInput encCT) encBits (fun x => P x.1 x.2.1 x.2.2) →
      Negligible fun d =>
        (((ProbComp.eval (coalGen d)).bind fun mask =>
          (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
          |>.map fun o => (mask, o)).toOuterMeasure
          {p | ∃ i ∉ maskToFinset (U.userCount d) p.1, p.2.accused = some i}).toNNReal

/-- Strong uniform stateful security implies Definition 6.3 uniform stateful security. -/
theorem UniformStatefulTraitorTracing.IsStronglyStatefulSecure.isStatefulSecure {CT : Type}
    {encCT : CT ↪ List Bool} {U : UniformStatefulTraitorTracing CT encCT}
    (h : U.IsStronglyStatefulSecure) : U.IsStatefulSecure := by
  intro coalGen hcoal P hP
  have h1 := h.completeness coalGen hcoal P hP
  have h2 := h.soundness coalGen hcoal P hP
  have hle : ∀ d,
      ((((ProbComp.eval (coalGen d)).bind fun mask =>
        ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          ∀ i ∈ maskToFinset (U.userCount d) p.1, p.2.accused ≠ some i}).toNNReal : ℝ) ≤
      ((((ProbComp.eval (coalGen d)).bind fun mask =>
        ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none}).toNNReal : ℝ) +
      ((((ProbComp.eval (coalGen d)).bind fun mask =>
        ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | ∃ i ∉ maskToFinset (U.userCount d) p.1, p.2.accused = some i}).toNNReal : ℝ) := by
    intro d
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using
      Probability.PMF.toOuterMeasure_toReal_le_add
        ((ProbComp.eval (coalGen d)).bind fun mask =>
          ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o))
        (s := {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none})
        (t := {p | ∃ i ∉ maskToFinset (U.userCount d) p.1, p.2.accused = some i})
        (by
          rintro ⟨mask, o⟩ ⟨hcoop, hnot⟩
          cases hacc : o.accused with
          | none => exact Or.inl ⟨hcoop, hacc⟩
          | some i => exact Or.inr ⟨i, fun hi => hnot i hi hacc, hacc⟩)
  negligible using hle

/-- Deterministic coalition mask for `S₀ = Finset.univ.erase (Fin.last n)` on `n + 1` users. -/
private def eraseLastMask (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

private theorem maskToFinset_eraseLastMask (n : ℕ) :
    maskToFinset (n + 1) (eraseLastMask n) = Finset.univ.erase (Fin.last n) := by
  ext i
  simp only [maskToFinset, eraseLastMask, Finset.mem_univ, Finset.mem_erase, and_true]
  by_cases hi : i = Fin.last n
  · subst hi
    simp [List.getD_eq_getElem?_getD]
  · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun h => hi (Fin.ext h))
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_append_left, hlt]

/-- Strict fair-coin PPT coalition sampler drawing `r ← sampleDyadicIndex n` and erasing user `r`
when `r < n` (otherwise returning the full coalition `Finset.univ`). -/
private noncomputable def randomEraseMask (n : ℕ) : ProbComp (List Bool) :=
  (fun r => (List.range (n + 1)).map fun j => decide (j ≠ r)) <$> ProbComp.sampleDyadicIndex n

private theorem maskToFinset_randomEraseMask_lt {n r : ℕ} (hr : r < n) :
    maskToFinset (n + 1) ((List.range (n + 1)).map fun j => decide (j ≠ r)) =
      Finset.univ.erase (⟨r, Nat.lt_succ_of_lt hr⟩ : Fin (n + 1)) := by
  ext i
  simp [maskToFinset, List.getD_eq_getElem?_getD, i.isLt, Fin.ext_iff]

private theorem isPPTOn_eraseLastMask {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    IsPPTOn encUnary encBits (fun d => pure (eraseLastMask (n d))) := by
  have hcomp : ComputableInPolyTime (fun d => eraseLastMask (n d)) encUnary encBits := by
    unfold eraseLastMask
    polytime
  exact hcomp.isPPTOn

private theorem isPPTOn_randomEraseMask {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    IsPPTOn encUnary encBits (fun d => randomEraseMask (n d)) := by
  have hidx : IsPPTOn encUnary encUnary (fun d => ProbComp.sampleDyadicIndex (n d)) :=
    isPPTOn_sampleDyadicIndex hn
  unfold randomEraseMask
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (n p.1 + 1))
      (encProd encUnary encUnary) (encList encUnary) := by polytime
  have hpar : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
      (encProd encUnary encUnary) encUnary := by polytime
  have hbody : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 ≠ q.1))
      (encProd encUnary encUnary) encBool := by polytime
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (n p.1 + 1)).map fun j => decide (j ≠ p.2))
      (encProd encUnary encUnary) encBits :=
    ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWith hbody hpar hlist)
  exact hidx.map_with (f := fun d r => (List.range (n d + 1)).map fun j => decide (j ≠ r)) hmap

private theorem sum_toReal_le_dyadicSize_mul_randomErase {n : ℕ} {α : Type*}
    (ker : List Bool → PMF α) (E : List Bool → Set α) :
    (∑ i₀ : Fin n,
      ((ker ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val))).toOuterMeasure
        (E ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val)))).toReal) ≤
      (dyadicSize n : ℝ) *
        ((((ProbComp.eval (randomEraseMask n)).bind fun mask =>
          (ker mask).map fun o => (mask, o)).toOuterMeasure {p | p.2 ∈ E p.1}).toReal) := by
  have hdyad_pos : (0 : ℝ) < (dyadicSize n : ℝ) := Nat.cast_pos.mpr (by
    have := lt_dyadicSize n
    omega)
  let maskOf (r : ℕ) : List Bool := (List.range (n + 1)).map fun j => decide (j ≠ r)
  have hbind :
      ((ProbComp.eval (randomEraseMask n)).bind fun mask =>
        (ker mask).map fun o => (mask, o)).toOuterMeasure {p | p.2 ∈ E p.1} =
        ((dyadicSize n : ℝ≥0∞)⁻¹) * ∑ r : Fin (dyadicSize n),
          (ker (maskOf r.val)).toOuterMeasure (E (maskOf r.val)) := by
    have hrand : ProbComp.eval (randomEraseMask n) =
        (PMF.uniformOfFintype (Fin (dyadicSize n))).map fun r => maskOf r.val := by
      unfold randomEraseMask
      rw [ProbComp.eval_map, ProbComp.eval_sampleDyadicIndex, PMF.map_comp]
      rfl
    rw [hrand, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Function.comp_apply]
    rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hbind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_assoc, mul_inv_cancel₀ hdyad_pos.ne', one_mul,
    ENNReal.toReal_sum fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _]
  let emb : Fin n ↪ Fin (dyadicSize n) :=
    ⟨fun i₀ => ⟨i₀.val, lt_trans i₀.isLt (lt_dyadicSize n)⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let g : Fin (dyadicSize n) → ℝ := fun r =>
    ((ker (maskOf r.val)).toOuterMeasure (E (maskOf r.val))).toReal
  calc ∑ i₀ : Fin n, g (emb i₀)
      = ∑ r ∈ Finset.univ.map emb, g r := (Finset.sum_map Finset.univ emb g).symm
    _ ≤ ∑ r : Fin (dyadicSize n), g r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg

/-- Uniform strict-PPT stateful pirate induced by a uniform strict-PPT counting-query mechanism `M`
with query compiler `compile` and answer rounding `roundAns` ([Vadhan2016, Theorem 6.5 proof]). -/
private noncomputable def uniformPirateOfMechanism {CT Q Answer : Type}
    (M : ℕ → List (List Bool) → List Q → ProbComp (List Answer))
    (compile : ℕ → CT → Q) (roundAns : Answer → Bool) :
    ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool) :=
  fun d view cs =>
    (fun ans => ans.map roundAns) <$>
      M d (datasetOfCoalitionView view) (cs.map (compile d))

private theorem isPPTOn_uniformPirateOfMechanism {CT Q Answer : Type}
    {encCT : CT ↪ List Bool} {encQ : Q ↪ List Bool} {encAns : Answer ↪ List Bool}
    {M : ℕ → List (List Bool) → List Q → ProbComp (List Answer)}
    {compile : ℕ → CT → Q} {roundAns : Answer → Bool}
    (hM_ppt : IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encQ)))
      (encList encAns) (fun x => M x.1 x.2.1 x.2.2))
    (hcomp_poly : ComputableInPolyTime (fun p : ℕ × CT => compile p.1 p.2)
      (encProd encUnary encCT) encQ)
    (hround_poly : ComputableInPolyTime roundAns encAns encBool) :
    IsPPTOn (encStatefulPirateInput encCT) encBits
      (fun x => uniformPirateOfMechanism M compile roundAns x.1 x.2.1 x.2.2) := by
  have hd : ComputableInPolyTime
      (fun x : ℕ × List (Option (List Bool)) × List CT => x.1)
      (encStatefulPirateInput encCT) encUnary := by polytime
  have hds : ComputableInPolyTime
      (fun x : ℕ × List (Option (List Bool)) × List CT => datasetOfCoalitionView x.2.1)
      (encStatefulPirateInput encCT) (encList encBits) :=
    computableInPolyTime_datasetOfCoalitionView.comp (by polytime)
  have hqs : ComputableInPolyTime
      (fun x : ℕ × List (Option (List Bool)) × List CT => x.2.2.map (compile x.1))
      (encStatefulPirateInput encCT) (encList encQ) :=
    ComputableInPolyTime.mapWith hcomp_poly hd (by polytime)
  have hrun : IsPPTOn (encStatefulPirateInput encCT) (encList encAns)
      (fun x => M x.1 (datasetOfCoalitionView x.2.1) (x.2.2.map (compile x.1))) :=
    hM_ppt.preprocess (hd.prod (hds.prod hqs))
  have hpost : ComputableInPolyTime (fun ans : List Answer => ans.map roundAns)
      (encList encAns) encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.mapWith (encP := encBool) (f := fun p : Bool × Answer => roundAns p.2)
        (hround_poly.comp (by polytime)) (ComputableInPolyTime.const false)
        ComputableInPolyTime.id')
  exact hrun.map hpost

/-- Lift a word-level counting-query mechanism `M` into a typed `Fin n → BitString keyLen`,
`Fin k → Q → PMF (Fin k → Option Answer)` mechanism (`none` marks truncated outputs). -/
private noncomputable def finMechanismOfBitWord {Q Answer : Type}
    (M : List (List Bool) → List Q → ProbComp (List Answer)) (n k keyLen : ℕ) :
    (Fin n → BitString keyLen) → (Fin k → Q) → PMF (Fin k → Option Answer) :=
  fun x qs =>
    (ProbComp.eval (M (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs))).map fun ans j =>
      ans[j.val]?

/-- Restrict a `List Bool`-keyed scheme whose generated keys all have length `keyLen` to
fixed-length `BitString keyLen` keys. -/
private noncomputable def toBitScheme {n : ℕ} {BK TK CT : Type*} (keyLen : ℕ)
    (tts : TraitorTracingScheme n (List Bool) BK TK CT) :
    TraitorTracingScheme n (BitString keyLen) BK TK CT where
  gen := tts.gen.map fun (keys, bk, tk) => (fun i => BitString.ofList keyLen (keys i), bk, tk)
  enc := tts.enc
  dec bs c := tts.dec (List.ofFn bs) c

private theorem toBitScheme_isCorrect {n : ℕ} {BK TK CT : Type*} {keyLen : ℕ}
    {tts : TraitorTracingScheme n (List Bool) BK TK CT} (hcorr : tts.IsCorrect)
    (hkeyLen : ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = keyLen) :
    (toBitScheme keyLen tts).IsCorrect := by
  intro keys bk tk hgen i m c hc
  obtain ⟨⟨keys0, bk0, tk0⟩, hgen0, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hgen
  obtain ⟨rfl, rfl, rfl⟩ : keys = (fun u => BitString.ofList keyLen (keys0 u)) ∧
      bk = bk0 ∧ tk = tk0 := by
    simpa [Prod.ext_iff] using hEq.symm
  simp only [toBitScheme, BitString.ofFn_ofList (hkeyLen keys0 bk tk hgen0 i)]
  exact hcorr keys0 bk tk hgen0 i m c hc

private theorem toBitScheme_statefulExperiment_toOuterMeasure {n k keyLen : ℕ}
    {BK TK CT TraceState Q Answer : Type}
    (tts : TraitorTracingScheme (n + 1) (List Bool) BK TK CT)
    (hkeyLen : ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = keyLen)
    (tr : StatefulTracer (n + 1) k TK CT TraceState)
    (M : List (List Bool) → List Q → ProbComp (List Answer))
    (compile : CT → Q) (roundAns : Answer → Bool) (m : Fin (n + 1))
    (E : Set (BK × (Fin k → CT) × (Fin k → Bool) × Option (Fin (n + 1)))) :
    let P := fun view cs => (fun ans => ans.map roundAns) <$>
      M (datasetOfCoalitionView view) (cs.map compile)
    ((toBitScheme keyLen tts).statefulExperiment tr (Finset.univ.erase m)
      (pirateOfQueryMechanism (finMechanismOfBitWord M n k keyLen) compile
        (fun o => (o.map roundAns).getD false) (equivEraseSlot m))).toOuterMeasure
      {o | (o.bk, o.ciphertexts, o.answers, o.accused) ∈ E} =
    (tts.statefulExperiment tr (Finset.univ.erase m)
      (uniformPirateToFin P (Finset.univ.erase m))).toOuterMeasure
      {o | (o.bk, o.ciphertexts, o.answers, o.accused) ∈ E} := by
  intro P
  simp only [TraitorTracingScheme.statefulExperiment, toBitScheme, PMF.bind_map,
    PMF.toOuterMeasure_bind_apply, Function.comp_def]
  refine tsum_congr fun ⟨keys, bk, tk⟩ => ?_
  by_cases hgen : (keys, bk, tk) ∈ tts.gen.support
  · refine congrArg (tts.gen (keys, bk, tk) * ·) (tsum_congr fun ⟨st, cs⟩ => congrArg _ ?_)
    have hpir :
        pirateOfQueryMechanism (finMechanismOfBitWord M n k keyLen) compile
          (fun o => (o.map roundAns).getD false) (equivEraseSlot m)
          (fun i => BitString.ofList keyLen (keys i.val)) cs =
        uniformPirateToFin P (Finset.univ.erase m) (fun i => keys i.val) cs := by
      unfold pirateOfQueryMechanism finMechanismOfBitWord uniformPirateToFin P
      have hds : datasetOfCoalitionView (List.ofFn fun i : Fin (n + 1) =>
          if hi : i ∈ Finset.univ.erase m then some (keys i) else none) =
          List.ofFn fun r : Fin n =>
            List.ofFn (BitString.ofList keyLen (keys (equivEraseSlot m r).val)) := by
        have hview : (List.ofFn fun i : Fin (n + 1) =>
            if hi : i ∈ Finset.univ.erase m then some (keys i) else none) =
            coalitionView (Finset.univ.erase m) keys := by
          refine List.ext_getElem (by simp [coalitionView]) fun i _ _ => ?_
          simp only [coalitionView, List.getElem_ofFn, dite_eq_ite]
        rw [hview, datasetOfCoalitionView_coalitionView]
        refine congrArg List.ofFn (funext fun r => ?_)
        exact (BitString.ofFn_ofList (hkeyLen keys bk tk hgen (equivEraseSlot m r).val)).symm
      have hcs : (List.ofFn cs).map compile = List.ofFn fun j : Fin k => compile (cs j) := by
        rw [List.map_ofFn]
        rfl
      rw [hds, hcs, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
      congr 1
      funext ans j
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [hpir]
    refine tsum_congr fun w => congrArg _ ?_
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  · have h0 : tts.gen (keys, bk, tk) = 0 := by simpa [PMF.mem_support_iff] using hgen
    simp [h0]

private theorem finMechanismOfBitWord_acc {n k keyLen : ℕ} {Q Answer : Type}
    {M : List (List Bool) → List Q → ProbComp (List Answer)}
    {evalQ : Q → List Bool → Bool} {valAns : Answer → ℝ} {β : ℝ}
    (hacc : ∀ (x : Fin n → BitString keyLen) (qs : Fin k → Q),
      ((ProbComp.eval (M (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs))).toOuterMeasure
        {ans | ans.length < k ∨ ∃ j : Fin k, ∀ hj : j.val < ans.length,
          1 / 2 ≤ |valAns (ans[j.val]) -
            countingQueryVec (fun j (key : BitString keyLen) => evalQ (qs j) (List.ofFn key))
              x j|}).toReal ≤ β) :
    ∀ (x : Fin n → BitString keyLen) (qs : Fin k → Q),
      ((finMechanismOfBitWord M n k keyLen x qs).toOuterMeasure
        {a | ∃ j : Fin k,
          1 / 2 ≤ |(match a j with | some v => valAns v | none => 2) -
            countingQueryVec (fun j (key : BitString keyLen) => evalQ (qs j) (List.ofFn key))
              x j|}).toReal ≤ β := by
  intro x qs
  refine le_trans ?_ (hacc x qs)
  rw [finMechanismOfBitWord, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun ans hans => ?_)
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_forall, not_le] at hgood
  obtain ⟨hlen, hall⟩ := hgood
  obtain ⟨j, hjbad⟩ := hans
  have hjlt : j.val < ans.length := lt_of_lt_of_le j.isLt hlen
  obtain ⟨_, hjlt_err⟩ := hall j
  dsimp only [Set.mem_preimage, Set.mem_ofPred_eq] at hjbad
  rw [List.getElem?_eq_getElem hjlt] at hjbad
  linarith

private theorem polynomiallyBounded_dyadicSize_of_polyTime {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    PolynomiallyBounded (fun d => dyadicSize (n d)) := by
  have hn_pb := hn.polynomiallyBounded
  have h2 : PolynomiallyBounded (fun d => 2 * (n d + 1)) := by fun_prop
  exact h2.mono (Filter.Eventually.of_forall fun d => dyadicSize_le (n d))

/-- Shared asymptotic contradiction step for uniform Theorem 6.5. -/
private theorem false_of_negligible_tradeoff {n : ℕ → ℕ} {ξ₀ ξR : ℕ → ℝ≥0} {β : ℝ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (h0 : Negligible ξ₀) (hR : Negligible ξR) (hβ : β < 9 / 10)
    (hle : ∀ d, 1 - β - (ξ₀ d : ℝ) ≤
      Real.exp 1 * (dyadicSize (n d) : ℝ) * (ξR d : ℝ) + 1 / 10) : False := by
  have hdyad := polynomiallyBounded_dyadicSize_of_polyTime hn
  have hcomb : Negligible fun d =>
      ξ₀ d + (Real.exp 1).toNNReal * ((dyadicSize (n d) : ℝ≥0) * ξR d) :=
    h0.add_fun ((hR.polynomiallyBounded_mul hdyad).const_mul _)
  have htend := Cslib.Crypto.negligible_iff_coe.mp hcomb 0
  obtain ⟨d, hd⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 9 / 10 - β))).exists
  dsimp only at hd
  simp only [pow_zero, one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (Real.exp_pos 1).le] at hd
  have hbd := hle d
  linarith [mul_assoc (Real.exp 1) (dyadicSize (n d) : ℝ) (ξR d : ℝ)]

private theorem sum_erase_le_dyadicSize_mul_randomErase {CT Q Answer BK TK TraceState : Type}
    {n k keyLen : ℕ} (tts : TraitorTracingScheme (n + 1) (List Bool) BK TK CT)
    (hkeyLen : ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = keyLen)
    (tr : StatefulTracer (n + 1) k TK CT TraceState)
    (compile : CT → Q) (roundAns : Answer → Bool)
    (M : List (List Bool) → List Q → ProbComp (List Answer))
    (E : Finset (Fin (n + 1)) →
      Set (BK × (Fin k → CT) × (Fin k → Bool) × Option (Fin (n + 1)))) :
    let P := fun view cs => (fun ans => ans.map roundAns) <$>
      M (datasetOfCoalitionView view) (cs.map compile)
    (∑ i₀ : Fin n,
      (((toBitScheme keyLen tts).statefulExperiment tr (Finset.univ.erase i₀.castSucc)
        (pirateOfQueryMechanism (finMechanismOfBitWord M n k keyLen) compile
          (fun o => (o.map roundAns).getD false) (equivEraseSlot i₀.castSucc))).toOuterMeasure
        {o | (o.bk, o.ciphertexts, o.answers, o.accused) ∈
          E (Finset.univ.erase i₀.castSucc)}).toReal) ≤
      (dyadicSize n : ℝ) *
        ((((ProbComp.eval (randomEraseMask n)).bind fun mask =>
          (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
            (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
          ).toOuterMeasure
          {p | (p.2.bk, p.2.ciphertexts, p.2.answers, p.2.accused) ∈
            E (maskToFinset (n + 1) p.1)}).toNNReal : ℝ) := by
  intro P
  have hrand := sum_toReal_le_dyadicSize_mul_randomErase (n := n)
    (fun mask => tts.statefulExperiment tr (maskToFinset (n + 1) mask)
      (uniformPirateToFin P (maskToFinset (n + 1) mask)))
    (fun mask => {o | (o.bk, o.ciphertexts, o.answers, o.accused) ∈
      E (maskToFinset (n + 1) mask)})
  have hsum_eq :
      (∑ i₀ : Fin n,
        (((toBitScheme keyLen tts).statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism (finMechanismOfBitWord M n k keyLen) compile
            (fun o => (o.map roundAns).getD false) (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | (o.bk, o.ciphertexts, o.answers, o.accused) ∈
            E (Finset.univ.erase i₀.castSucc)}).toReal) =
      ∑ i₀ : Fin n,
        ((tts.statefulExperiment tr
          (maskToFinset (n + 1) ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val)))
          (uniformPirateToFin P (maskToFinset (n + 1)
            ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val))))).toOuterMeasure
          {o | (o.bk, o.ciphertexts, o.answers, o.accused) ∈
            E (maskToFinset (n + 1)
              ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val)))}).toReal := by
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [maskToFinset_randomEraseMask_lt i₀.isLt,
      show (⟨i₀.val, Nat.lt_succ_of_lt i₀.isLt⟩ : Fin (n + 1)) = i₀.castSucc from rfl,
      toBitScheme_statefulExperiment_toOuterMeasure tts hkeyLen tr M compile roundAns i₀.castSucc]
  rw [hsum_eq]
  simpa only [ENNReal.coe_toNNReal_eq_toReal, Set.mem_ofPred_eq] using hrand

/-- Per-parameter reduction connecting uniform coalition-mask experiments to `traitorTracing_dp_*`
when `U.userCount d = n + 1` and all generated user keys have length `keyLen`. -/
private theorem uniform_dp_step_at {CT Q Answer BK TK TraceState : Type}
    {n k keyLen : ℕ} (hn : 1 ≤ n)
    (tts : TraitorTracingScheme (n + 1) (List Bool) BK TK CT) (hcorr : tts.IsCorrect)
    (hkeyLen : ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = keyLen)
    (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → List Bool → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    (M : List (List Bool) → List Q → ProbComp (List Answer))
    (hM_dp : ∀ qs : Fin k → Q, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → BitString keyLen =>
        ProbComp.eval (M (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs)))
      1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))))
    {β : ℝ}
    (hM_acc : ∀ (x : Fin n → BitString keyLen) (qs : Fin k → Q),
      ((ProbComp.eval (M (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs))).toOuterMeasure
        {ans | ans.length < k ∨ ∃ j : Fin k, ∀ hj : j.val < ans.length, 1 / 2 ≤
          |valAns (ans[j.val]) -
            countingQueryVec (fun j (key : BitString keyLen) => evalQ (qs j) (List.ofFn key))
              x j|}).toReal ≤ β) :
    let P := fun view cs => (fun ans => ans.map roundAns) <$>
      M (datasetOfCoalitionView view) (cs.map compile)
    let ξ₀ := (((ProbComp.eval (pure (eraseLastMask n))).bind fun mask =>
      (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
        (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
        ∀ i ∈ maskToFinset (n + 1) p.1, p.2.accused ≠ some i}).toNNReal
    let ξR_sound := (((ProbComp.eval (randomEraseMask n)).bind fun mask =>
      (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
        (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | ∃ i ∉ maskToFinset (n + 1) p.1, p.2.accused = some i}).toNNReal
    let ξR_trace := (((ProbComp.eval (randomEraseMask n)).bind fun mask =>
      (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
        (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
        ∀ i ∈ maskToFinset (n + 1) p.1, p.2.accused ≠ some i}).toNNReal
    (1 - β - (ξ₀ : ℝ) ≤ Real.exp 1 * (dyadicSize n : ℝ) * (ξR_sound : ℝ) + 1 / 10) ∧
    (β = 0 → 1 - (ξ₀ : ℝ) ≤ Real.exp 1 * (dyadicSize n : ℝ) * (ξR_trace : ℝ) + 1 / 10) := by
  intro P ξ₀ ξR_sound ξR_trace
  let valO : Option Answer → ℝ := fun o => match o with | some v => valAns v | none => 2
  let rndO : Option Answer → Bool := fun o => (o.map roundAns).getD false
  have hrf : ∀ o, |valO o| < 1 / 2 → rndO o = false := by
    rintro (_ | v) h
    · norm_num [valO] at h
    · exact hround_false v h
  have hrt : ∀ o, |valO o - 1| < 1 / 2 → rndO o = true := by
    rintro (_ | v) h
    · norm_num [valO] at h
    · exact hround_true v h
  have hdp_fin : ∀ qs : Fin k → Q, DifferentiallyPrivate HammingAdjacent
      (fun x => finMechanismOfBitWord M n k keyLen x qs) 1
      (ENNReal.ofReal (1 / (10 * (n : ℝ)))) :=
    fun qs => (hM_dp qs).map _
  have hacc_fin := finMechanismOfBitWord_acc hM_acc
  have hcorr_bit := toBitScheme_isCorrect hcorr hkeyLen
  have hcomp_bit : ∀ c (key : BitString keyLen),
      evalQ (compile c) (List.ofFn key) = (toBitScheme keyLen tts).dec key c :=
    fun c key => hcomp c (List.ofFn key)
  have hmul_cancel : (n : ℝ) * (ENNReal.ofReal (1 / (10 * (n : ℝ)))).toReal = 1 / 10 := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp [hnR.ne']
  have h0_eq : (ξ₀ : ℝ) = (toBitScheme keyLen tts).statefulTraceFailure tr
      (Finset.univ.erase (Fin.last n))
      (pirateOfQueryMechanism (finMechanismOfBitWord M n k keyLen) compile rndO
        (equivEraseSlot (Fin.last n))) := by
    dsimp only [ξ₀]
    rw [ENNReal.coe_toNNReal_eq_toReal, ProbComp.eval_pure, PMF.pure_bind,
      PMF.toOuterMeasure_map_apply, maskToFinset_eraseLastMask]
    simp only [TraitorTracingScheme.statefulTraceFailure, Set.preimage_ofPred_eq,
      maskToFinset_eraseLastMask]
    have hbit := toBitScheme_statefulExperiment_toOuterMeasure tts hkeyLen tr M compile roundAns
      (Fin.last n) {q | IsCooperative tts.enc q.1 q.2.1 q.2.2.1 ∧
        ∀ i ∈ Finset.univ.erase (Fin.last n), q.2.2.2 ≠ some i}
    simpa only [Set.mem_ofPred_eq, toBitScheme] using (congrArg ENNReal.toReal hbit).symm
  constructor
  · have htr := traitorTracing_dp_tradeoff_strong_sum (evalQ := fun q (key : BitString keyLen) =>
      evalQ q (List.ofFn key)) hn hcorr_bit tr hcomp_bit hrf hrt hdp_fin
      ENNReal.ofReal_ne_top hacc_fin
    have hrand := sum_erase_le_dyadicSize_mul_randomErase tts hkeyLen tr compile roundAns M
      (fun S => {q | ∃ i ∉ S, q.2.2.2 = some i})
    simp only [Set.mem_ofPred_eq] at hrand
    dsimp only at htr hrand
    rw [hmul_cancel] at htr
    rw [h0_eq, mul_assoc]
    exact htr.trans (add_le_add (mul_le_mul_of_nonneg_left hrand (Real.exp_pos 1).le) le_rfl)
  · rintro rfl
    have htr := traitorTracing_dp_tradeoff_sum (evalQ := fun q (key : BitString keyLen) =>
      evalQ q (List.ofFn key)) hn hcorr_bit tr hcomp_bit hrf hrt hdp_fin
      ENNReal.ofReal_ne_top hacc_fin
    have hrand := sum_erase_le_dyadicSize_mul_randomErase tts hkeyLen tr compile roundAns M
      (fun S => {q | IsCooperative tts.enc q.1 q.2.1 q.2.2.1 ∧ ∀ i ∈ S, q.2.2.2 ≠ some i})
    simp only [Set.mem_ofPred_eq] at hrand
    dsimp only at htr hrand
    simp only [sub_zero, mul_zero, zero_add] at htr
    rw [hmul_cancel] at htr
    rw [h0_eq, mul_assoc]
    exact htr.trans (add_le_add (mul_le_mul_of_nonneg_left hrand (Real.exp_pos 1).le) le_rfl)

/-- **Uniform strict-PPT Theorem 6.5 (strong stateful security ⇒ no PPT `(1, 1/(10 n))`-DP
mechanism on fixed-length `{0, 1}^{keyLen(d)}` datasets for `k(d)` counting queries at any
constant failure probability `β < 9 / 10`)** ([Vadhan2016, §6.1, Theorem 6.5, p. 53]). -/
theorem not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure
    {CT Q Answer : Type} {encCT : CT ↪ List Bool} {encQ : Q ↪ List Bool}
    {encAns : Answer ↪ List Bool}
    {U : UniformStatefulTraitorTracing CT encCT}
    (hU : U.IsStronglyStatefulSecure)
    {n keyLen : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hn_pos : ∀ d, 1 ≤ n d) (husers : ∀ d, U.userCount d = n d + 1)
    (hkeyLen : ∀ d keys bk tk, (keys, bk, tk) ∈ (U.scheme d).gen.support →
      ∀ i, (keys i).length = keyLen d)
    {evalQ : ℕ → Q → List Bool → Bool} {compile : ℕ → CT → Q}
    (hcomp_poly : ComputableInPolyTime (fun p : ℕ × CT => compile p.1 p.2)
      (encProd encUnary encCT) encQ)
    (hcomp : ∀ d c key, evalQ d (compile d c) key = (U.scheme d).dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_poly : ComputableInPolyTime roundAns encAns encBool)
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {β : ℝ} (hβ : β < 9 / 10) :
    ¬ ∃ M : ℕ → List (List Bool) → List Q → ProbComp (List Answer),
      IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encQ)))
        (encList encAns) (fun x => M x.1 x.2.1 x.2.2) ∧
      (∀ d (qs : Fin (U.queryCount d) → Q),
        DifferentiallyPrivate HammingAdjacent
          (fun x : Fin (n d) → BitString (keyLen d) =>
            ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs)))
          1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
      (∀ d (x : Fin (n d) → BitString (keyLen d)) (qs : Fin (U.queryCount d) → Q),
        ((ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs))).toOuterMeasure
          {ans | ans.length < U.queryCount d ∨ ∃ j : Fin (U.queryCount d),
            ∀ hj : j.val < ans.length, 1 / 2 ≤
              |valAns (ans[j.val]) -
                countingQueryVec (fun j (key : BitString (keyLen d)) =>
                  evalQ d (qs j) (List.ofFn key)) x j|}).toReal ≤ β) := by
  rintro ⟨M, hM_ppt, hM_dp, hM_acc⟩
  let P := uniformPirateOfMechanism M compile roundAns
  have hP_ppt := isPPTOn_uniformPirateOfMechanism hM_ppt hcomp_poly hround_poly
  refine false_of_negligible_tradeoff hn_poly
    (hU.isStatefulSecure (fun d => pure (eraseLastMask (n d))) (isPPTOn_eraseLastMask hn_poly) P
      hP_ppt)
    (hU.soundness (fun d => randomEraseMask (n d)) (isPPTOn_randomEraseMask hn_poly) P hP_ppt)
    hβ fun d => ?_
  have hstep : ∀ (u : ℕ) (hu : u = n d + 1)
      (tts : TraitorTracingScheme u (List Bool) (U.BK d) (U.TK d) CT) (hcorr : tts.IsCorrect)
      (hkl : ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = keyLen d)
      (tr : StatefulTracer u (U.queryCount d) (U.TK d) CT (U.TraceState d))
      (hcd : ∀ c key, evalQ d (compile d c) key = tts.dec key c),
      1 - β - ((((ProbComp.eval (pure (eraseLastMask (n d)))).bind fun mask =>
        (tts.statefulExperiment tr (maskToFinset u mask)
          (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
          ∀ i ∈ maskToFinset u p.1, p.2.accused ≠ some i}).toNNReal : ℝ) ≤
      Real.exp 1 * (dyadicSize (n d) : ℝ) *
        ((((ProbComp.eval (randomEraseMask (n d))).bind fun mask =>
          (tts.statefulExperiment tr (maskToFinset u mask)
            (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
          ).toOuterMeasure
          {p | ∃ i ∉ maskToFinset u p.1, p.2.accused = some i}).toNNReal : ℝ) + 1 / 10 := by
    rintro _ rfl tts hcorr hkl tr hcd
    exact (uniform_dp_step_at (hn_pos d) tts hcorr hkl tr hcd hround_false hround_true (M d)
      (hM_dp d) (hM_acc d)).1
  exact hstep (U.userCount d) (husers d) (U.scheme d) (U.correct d) (hkeyLen d) (U.tracer d)
    (hcomp d)

/-- **Uniform strict-PPT Theorem 6.5 (Definition 6.3 stateful security ⇒ no PPT `(1, 1/(10 n))`-DP
mechanism on fixed-length `{0, 1}^{keyLen(d)}` datasets answering `k(d)` counting queries within
`< 1 / 2` with probability `1`)** ([Vadhan2016, §6.1, Theorem 6.5, p. 53]). -/
theorem not_isPPT_dp_countingQueries_of_uniformStatefulSecure
    {CT Q Answer : Type} {encCT : CT ↪ List Bool} {encQ : Q ↪ List Bool}
    {encAns : Answer ↪ List Bool}
    {U : UniformStatefulTraitorTracing CT encCT}
    (hU : U.IsStatefulSecure)
    {n keyLen : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hn_pos : ∀ d, 1 ≤ n d) (husers : ∀ d, U.userCount d = n d + 1)
    (hkeyLen : ∀ d keys bk tk, (keys, bk, tk) ∈ (U.scheme d).gen.support →
      ∀ i, (keys i).length = keyLen d)
    {evalQ : ℕ → Q → List Bool → Bool} {compile : ℕ → CT → Q}
    (hcomp_poly : ComputableInPolyTime (fun p : ℕ × CT => compile p.1 p.2)
      (encProd encUnary encCT) encQ)
    (hcomp : ∀ d c key, evalQ d (compile d c) key = (U.scheme d).dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_poly : ComputableInPolyTime roundAns encAns encBool)
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true) :
    ¬ ∃ M : ℕ → List (List Bool) → List Q → ProbComp (List Answer),
      IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encQ)))
        (encList encAns) (fun x => M x.1 x.2.1 x.2.2) ∧
      (∀ d (qs : Fin (U.queryCount d) → Q),
        DifferentiallyPrivate HammingAdjacent
          (fun x : Fin (n d) → BitString (keyLen d) =>
            ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs)))
          1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
      (∀ d (x : Fin (n d) → BitString (keyLen d)) (qs : Fin (U.queryCount d) → Q),
        ((ProbComp.eval (M d (List.ofFn fun i => List.ofFn (x i)) (List.ofFn qs))).toOuterMeasure
          {ans | ans.length < U.queryCount d ∨ ∃ j : Fin (U.queryCount d),
            ∀ hj : j.val < ans.length, 1 / 2 ≤
              |valAns (ans[j.val]) -
                countingQueryVec (fun j (key : BitString (keyLen d)) =>
                  evalQ d (qs j) (List.ofFn key)) x j|}).toReal ≤ 0) := by
  rintro ⟨M, hM_ppt, hM_dp, hM_acc⟩
  let P := uniformPirateOfMechanism M compile roundAns
  have hP_ppt := isPPTOn_uniformPirateOfMechanism hM_ppt hcomp_poly hround_poly
  refine false_of_negligible_tradeoff hn_poly
    (hU (fun d => pure (eraseLastMask (n d))) (isPPTOn_eraseLastMask hn_poly) P hP_ppt)
    (hU (fun d => randomEraseMask (n d)) (isPPTOn_randomEraseMask hn_poly) P hP_ppt)
    (by norm_num : (0 : ℝ) < 9 / 10) fun d => ?_
  have hstep : ∀ (u : ℕ) (hu : u = n d + 1)
      (tts : TraitorTracingScheme u (List Bool) (U.BK d) (U.TK d) CT) (hcorr : tts.IsCorrect)
      (hkl : ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support → ∀ i, (keys i).length = keyLen d)
      (tr : StatefulTracer u (U.queryCount d) (U.TK d) CT (U.TraceState d))
      (hcd : ∀ c key, evalQ d (compile d c) key = tts.dec key c),
      1 - 0 - ((((ProbComp.eval (pure (eraseLastMask (n d)))).bind fun mask =>
        (tts.statefulExperiment tr (maskToFinset u mask)
          (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
          ∀ i ∈ maskToFinset u p.1, p.2.accused ≠ some i}).toNNReal : ℝ) ≤
      Real.exp 1 * (dyadicSize (n d) : ℝ) *
        ((((ProbComp.eval (randomEraseMask (n d))).bind fun mask =>
          (tts.statefulExperiment tr (maskToFinset u mask)
            (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
          ).toOuterMeasure
          {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
            ∀ i ∈ maskToFinset u p.1, p.2.accused ≠ some i}).toNNReal : ℝ) + 1 / 10 := by
    rintro _ rfl tts hcorr hkl tr hcd
    rw [sub_zero]
    exact (uniform_dp_step_at (hn_pos d) tts hcorr hkl tr hcd hround_false hround_true (M d)
      (hM_dp d) (hM_acc d)).2 rfl
  exact hstep (U.userCount d) (husers d) (U.scheme d) (U.correct d) (hkeyLen d) (U.tracer d)
    (hcomp d)

end UniformTheorem65

end Cslib.Privacy
