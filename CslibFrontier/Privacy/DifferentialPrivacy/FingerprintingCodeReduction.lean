/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Privacy.DifferentialPrivacy.Packing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF.EmbeddingPerm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.WithoutReplacement
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract Fingerprinting Codes, Boneh–Shaw Construction, and DP Reduction

This module formalizes Section 5.3 of Salil Vadhan's tutorial *The Complexity of Differential
Privacy* [Vadhan2016] (Definitions 5.16–5.17, the Boneh–Shaw `Õ(n³)` fingerprinting code and
Claim 5.19, and the fingerprinting-to-differential-privacy reduction Theorem 5.20):

1. **Abstract fingerprinting codes (`FingerprintingCode`, `FingerprintingOutcome`,
   `IsFeasibleCodeword`, `IsSecure`, `IsStronglySecure`, `IsSecureFingerprintingFamily`,
   `IsStronglySecureFingerprintingFamily`):**
   A fingerprinting code of length `d` for `n` users consists of a randomized generator `gen`
   producing a codebook `C : Fin n → Fin d → Bool` and tracing key `tk : TK`, and a randomized
   tracing algorithm `trace : TK → (Fin d → Bool) → PMF (Option (Fin n))` [Vadhan2016,
   Definition 5.16]. Feasibility of a pirated codeword `w` for a coalition `S` is shown equivalent
   to preserving every column that is constant on `S` (`isFeasibleCodeword_iff_const_col`), and
   `IsSecure` formalizes quantitative `ξ`-security [Vadhan2016, Definition 5.17]. The companion
   predicate `IsStronglySecure ξ_comp ξ_sound` separates completeness on feasible codewords from
   unconditional false-accusation soundness (without requiring `w` to be feasible), which is the
   stronger property actually established by the Boneh–Shaw proof of Claim 5.19 and used to rule
   out constant-failure-probability differentially private mechanisms in Theorem 5.20.
2. **Boneh–Shaw `Õ(n³)` fingerprinting code (`bonehShawCode`,
   `bonehShawTrace_isSome_of_feasible`, `bonehShaw_claim_5_19`, `bonehShawCode_isStronglySecure`,
   `bonehShawFamily_isStronglySecure`):**
   Randomly permuting the `(n + 1) * b` columns of the `(n + 1)`-block Boneh–Shaw matrix (each
   block of `b` identical columns has distinct column Hamming weight `k ∈ {0, …, n}`, so `tk = C`
   identifies every block without auxiliary state) and tracing the first `i` whose block average
   jumps by at least `1 / n` deterministically outputs a user on every feasible codeword
   (`bonehShawTrace_isSome_of_feasible`). For every coalition `S`, pirate `P`, and `i ∉ S`,
   permutation symmetry within the union of blocks `i` and `i + 1` together with additive Hoeffding
   concentration without replacement (`Cslib.Probability.PMF.hoeffding_without_replacement_add_ge`)
   bounds the probability that any `i ∉ S` jumps by at least `1 / n` by
   `|Sᶜ| · exp (-b / (2 n²))` (`bonehShaw_claim_5_19`), yielding strong security with parameters
   `(0, n · exp (-b / (2 n²)))` and an asymptotic `Õ(n³)` family with `Cslib.Crypto.Negligible`
   error at block size `bonehShawBlockLen n = max 1 ⌈2 n² (log n)²⌉₊`.
3. **Fingerprinting codes imply DP attribute-mean lower bounds (`fingerprintingCode_dp_tradeoff`,
   `fingerprintingCode_dp_tradeoff_of_stronglySecure`, `not_dp_attributeMeans_of_isSecure`,
   `not_dp_attributeMeans_of_isStronglySecure`,
   `eventually_not_dp_attributeMeans_of_stronglySecureFamily`,
   `not_dp_attributeMeans_of_bonehShaw`):**
   Rounding an `(ε, δ)`-differentially private mechanism
   `M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)` answering all `d` attribute means
   (`oneWayMarginals x j / n`) within `< 1 / 2` except with probability `β` yields a pirate for
   `n`-user coalitions inside an `(n + 1)`-user fingerprinting code, forcing
   `1 - β - ξ ≤ n · (exp ε · (β + ξ) + δ)` under `IsSecure ξ` and
   `1 - β - (ξ_comp + ξ_sound) ≤ n · (exp ε · ξ_sound + δ)` under
   `IsStronglySecure ξ_comp ξ_sound`. At `(1, 1 / (10 n))`-DP this rules out `< 1 / 2`-accurate
   mechanisms both asymptotically for negligible-error families [Vadhan2016, Theorem 5.20] and
   concretely for Boneh–Shaw at length `d = (n + 2) * b` with `b > 2 (n + 1)² log (8 (n + 1)²)`.

## Main definitions

* `Cslib.Privacy.FingerprintingCode`, `Cslib.Privacy.FingerprintingOutcome`,
  `Cslib.Privacy.coalitionSubmatrix`, `Cslib.Privacy.IsFeasibleCodeword`,
  `Cslib.Privacy.FingerprintingCode.experiment`, `Cslib.Privacy.FingerprintingCode.IsSecure`,
  `Cslib.Privacy.FingerprintingCode.IsStronglySecure`,
  `Cslib.Privacy.IsSecureFingerprintingFamily`,
  `Cslib.Privacy.IsStronglySecureFingerprintingFamily`
* `Cslib.Privacy.bonehShawBaseMatrix`, `Cslib.Privacy.permuteCodebookCols`,
  `Cslib.Privacy.bonehShawBlock`, `Cslib.Privacy.bonehShawBlockAvg`,
  `Cslib.Privacy.bonehShawGen`, `Cslib.Privacy.bonehShawTrace`,
  `Cslib.Privacy.bonehShawCode`, `Cslib.Privacy.bonehShawBlockLen`
* `Cslib.Privacy.roundCodeword`

## Main results

* `Cslib.Privacy.isFeasibleCodeword_iff_const_col`
* `Cslib.Privacy.bonehShawTrace_isSome_of_feasible`
* `Cslib.Privacy.bonehShaw_claim_5_19`
* `Cslib.Privacy.bonehShawCode_isStronglySecure`, `Cslib.Privacy.bonehShawCode_isSecure`,
  `Cslib.Privacy.bonehShawFamily_isStronglySecure`
* `Cslib.Privacy.fingerprintingCode_dp_tradeoff`,
  `Cslib.Privacy.fingerprintingCode_dp_tradeoff_of_stronglySecure`
* `Cslib.Privacy.not_dp_attributeMeans_of_isSecure`,
  `Cslib.Privacy.not_dp_attributeMeans_of_isStronglySecure`,
  `Cslib.Privacy.eventually_not_dp_attributeMeans_of_stronglySecureFamily`,
  `Cslib.Privacy.eventually_not_dp_attributeMeans_of_secureFamily`,
  `Cslib.Privacy.not_dp_attributeMeans_of_bonehShaw`

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], Section 5.3,
  Definitions 5.16–5.17, Claim 5.19, and Theorem 5.20 (printed pp. 46–49)
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Cslib.Privacy

/-! ### Abstract Fingerprinting Codes (Vadhan Definitions 5.16 & 5.17) -/

section AbstractFingerprintingCode

/-- A fingerprinting code of codeword length `d` for `n` users with tracing-key type `TK`
([Vadhan2016, Definition 5.16]). -/
structure FingerprintingCode (n d : ℕ) (TK : Type*) where
  /-- Randomized codebook generator producing `(C, tk)` where `C : Fin n → Fin d → Bool`. -/
  gen : PMF ((Fin n → Fin d → Bool) × TK)
  /-- Randomized tracing algorithm taking `(tk, w)` and returning an accused user `some i` or
  failure `none` (`⊥`). -/
  trace : TK → (Fin d → Bool) → PMF (Option (Fin n))

/-- Outcome of a fingerprinting-code experiment: the generated codebook `codebook`, the pirated
codeword `codeword`, and the tracer's output `accused`. -/
structure FingerprintingOutcome (n d : ℕ) where
  /-- Generated `n × d` binary codebook matrix. -/
  codebook : Fin n → Fin d → Bool
  /-- Pirated codeword output by the coalition's pirate. -/
  codeword : Fin d → Bool
  /-- Accused user `some i`, or `none` if tracing failed (`⊥`). -/
  accused : Option (Fin n)

/-- The submatrix `C_S` of rows belonging to coalition `S ⊆ Fin n`. -/
@[expose] def coalitionSubmatrix {n d : ℕ} (C : Fin n → Fin d → Bool) (S : Finset (Fin n)) :
    S → Fin d → Bool :=
  fun i => C i.val

/-- Marking / feasibility predicate ([Vadhan2016, Definition 5.16]): a codeword `w : Fin d → Bool`
is feasible for codebook `C` and coalition `S` if every coordinate `w j` appears in column `j` for
some user `i ∈ S`. -/
@[expose] def IsFeasibleCodeword {n d : ℕ} (C : Fin n → Fin d → Bool) (S : Finset (Fin n))
    (w : Fin d → Bool) : Prop :=
  ∀ j : Fin d, ∃ i ∈ S, w j = C i j

/-- Equivalence of the two feasibility formulations in [Vadhan2016, Definition 5.16]: every
coordinate matches some coalition member iff every column constant on `S` is preserved in `w`. -/
theorem isFeasibleCodeword_iff_const_col {n d : ℕ} (C : Fin n → Fin d → Bool)
    (S : Finset (Fin n)) (w : Fin d → Bool) :
    IsFeasibleCodeword C S w ↔
      ∀ (j : Fin d) (b : Bool), (∀ i ∈ S, C i j = b) → w j = b := by
  constructor
  · intro hw j b hconst
    obtain ⟨i, hi, hwij⟩ := hw j
    exact hwij.trans (hconst i hi)
  · intro hconst j
    by_contra hnone
    push Not at hnone
    have hnot : ∀ i ∈ S, C i j = !(w j) := fun i hi => by
      cases hwij : w j <;> cases hcij : C i j <;> simp_all
    have heq := hconst j (!(w j)) hnot
    cases hwij : w j <;> simp [hwij] at heq

/-- Joint experiment of running a fingerprinting code `fc` against a coalition `S` and randomized
pirate `P`: draw `(C, tk) ← fc.gen`, `w ← P (C_S)`, and `acc ← fc.trace tk w`. -/
@[expose] noncomputable def FingerprintingCode.experiment {n d : ℕ} {TK : Type*}
    (fc : FingerprintingCode n d TK) (S : Finset (Fin n))
    (P : (S → Fin d → Bool) → PMF (Fin d → Bool)) :
    PMF (FingerprintingOutcome n d) :=
  fc.gen.bind fun p =>
    (P (coalitionSubmatrix p.fst S)).bind fun w =>
      (fc.trace p.snd w).map fun acc => ⟨p.fst, w, acc⟩

/-- Quantitative `ξ`-security of a fingerprinting code ([Vadhan2016, Definition 5.17]): for every
coalition `S` and randomized pirate `P` receiving only `C_S`, the probability that `w ← P (C_S)` is
feasible for `(C, S)` and `Trace(tk, w) ∉ S` is at most `ξ`. -/
@[expose] def FingerprintingCode.IsSecure {n d : ℕ} {TK : Type*}
    (fc : FingerprintingCode n d TK) (ξ : ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (P : (S → Fin d → Bool) → PMF (Fin d → Bool)),
    ((fc.experiment S P).toOuterMeasure
      {o | IsFeasibleCodeword o.codebook S o.codeword ∧ ∀ i ∈ S, o.accused ≠ some i}).toReal ≤ ξ

/-- Two-part strong security of a fingerprinting code: completeness failure on feasible codewords
is at most `ξ_comp`, and false accusation of any user outside `S` is at most `ξ_sound`
unconditionally (without requiring `w` to be feasible, matching [Vadhan2016, Claim 5.19] and the
soundness step in [Vadhan2016, Theorem 5.20]). -/
structure FingerprintingCode.IsStronglySecure {n d : ℕ} {TK : Type*}
    (fc : FingerprintingCode n d TK) (ξ_comp ξ_sound : ℝ) : Prop where
  /-- Probability that a feasible pirated codeword causes the tracer to fail (`none`). -/
  completeness : ∀ (S : Finset (Fin n)) (P : (S → Fin d → Bool) → PMF (Fin d → Bool)),
    ((fc.experiment S P).toOuterMeasure
      {o | IsFeasibleCodeword o.codebook S o.codeword ∧ o.accused = none}).toReal ≤ ξ_comp
  /-- Unconditional probability of falsely accusing a user outside `S`. -/
  soundness : ∀ (S : Finset (Fin n)) (P : (S → Fin d → Bool) → PMF (Fin d → Bool)),
    ((fc.experiment S P).toOuterMeasure
      {o | ∃ i ∉ S, o.accused = some i}).toReal ≤ ξ_sound

/-- Strong security with parameters `(ξ_comp, ξ_sound)` implies Definition 5.17 security with
parameter `ξ_comp + ξ_sound`. -/
theorem FingerprintingCode.IsStronglySecure.isSecure {n d : ℕ} {TK : Type*}
    {fc : FingerprintingCode n d TK} {ξ_comp ξ_sound : ℝ}
    (h : fc.IsStronglySecure ξ_comp ξ_sound) :
    fc.IsSecure (ξ_comp + ξ_sound) := by
  intro S P
  refine (Probability.PMF.toOuterMeasure_toReal_le_add (fc.experiment S P)
    (s := {o | IsFeasibleCodeword o.codebook S o.codeword ∧ o.accused = none})
    (t := {o | ∃ i ∉ S, o.accused = some i}) ?_).trans
      (add_le_add (h.completeness S P) (h.soundness S P))
  rintro ⟨C, w, acc⟩ ⟨hfeas, hnot⟩
  cases acc with
  | none => exact Or.inl ⟨hfeas, rfl⟩
  | some i => exact Or.inr ⟨i, fun hi => hnot i hi rfl, rfl⟩

/-- Asymptotic `negl(n)`-security of a fingerprinting-code family ([Vadhan2016, Definition 5.17]),
using `Cslib.Crypto.Negligible`. -/
@[expose] def IsSecureFingerprintingFamily {d : ℕ → ℕ} {TK : ℕ → Type*}
    (F : ∀ n, FingerprintingCode n (d n) (TK n)) : Prop :=
  ∃ ξ : ℕ → ℝ≥0, Cslib.Crypto.Negligible ξ ∧ ∀ n, (F n).IsSecure (ξ n)

/-- Asymptotic strong security of a fingerprinting-code family with negligible completeness and
unconditional false-accusation errors. -/
@[expose] def IsStronglySecureFingerprintingFamily {d : ℕ → ℕ} {TK : ℕ → Type*}
    (F : ∀ n, FingerprintingCode n (d n) (TK n)) : Prop :=
  ∃ ξ_comp ξ_sound : ℕ → ℝ≥0,
    Cslib.Crypto.Negligible ξ_comp ∧ Cslib.Crypto.Negligible ξ_sound ∧
      ∀ n, (F n).IsStronglySecure (ξ_comp n) (ξ_sound n)

/-- Every strongly secure fingerprinting-code family is secure in the sense of
[Vadhan2016, Definition 5.17]. -/
theorem IsStronglySecureFingerprintingFamily.isSecure {d : ℕ → ℕ} {TK : ℕ → Type*}
    {F : ∀ n, FingerprintingCode n (d n) (TK n)}
    (h : IsStronglySecureFingerprintingFamily F) :
    IsSecureFingerprintingFamily F := by
  obtain ⟨ξ_comp, ξ_sound, hcomp, hsound, hsec⟩ := h
  refine ⟨fun n => ξ_comp n + ξ_sound n, hcomp.add hsound, fun n => ?_⟩
  simpa only [NNReal.coe_add] using (hsec n).isSecure

end AbstractFingerprintingCode

/-! ### Boneh–Shaw `Õ(n³)` Fingerprinting Code and Claim 5.19 -/

section BonehShaw

/-- The unpermuted `n × ((n + 1) * b)` Boneh–Shaw base matrix ([Vadhan2016, §5.3, p. 47]): block
`k : Fin (n + 1)` consists of `b` identical columns whose first `k` entries are `true` and
remaining `n - k` entries are `false`. -/
@[expose] def bonehShawBaseMatrix (n b : ℕ) : Fin n → Fin ((n + 1) * b) → Bool :=
  fun i j => decide (i.val < (finProdFinEquiv.symm j).fst.val)

/-- Column-permuted codebook obtained by applying permutation `π` to the columns of `C`. -/
@[expose] def permuteCodebookCols {n d : ℕ} (C : Fin n → Fin d → Bool)
    (π : Equiv.Perm (Fin d)) : Fin n → Fin d → Bool :=
  fun u j => C u (π.symm j)

/-- Block `k : Fin (n + 1)` of a Boneh–Shaw codebook `C`, recovered directly from column Hamming
weights (every column in block `k` has exactly `k` ones). -/
@[expose] def bonehShawBlock {n b : ℕ} (C : Fin n → Fin ((n + 1) * b) → Bool)
    (k : Fin (n + 1)) : Finset (Fin ((n + 1) * b)) :=
  Finset.univ.filter fun j => (Finset.univ.filter fun u : Fin n => C u j = true).card = k.val

/-- Average of codeword `w` over block `k` of `C` (`Avg_{j ∈ block k}[w_j]`). -/
@[expose] noncomputable def bonehShawBlockAvg {n b : ℕ} (C : Fin n → Fin ((n + 1) * b) → Bool)
    (k : Fin (n + 1)) (w : Fin ((n + 1) * b) → Bool) : ℝ :=
  (∑ j ∈ bonehShawBlock C k, ((w j).toNat : ℝ)) / ((bonehShawBlock C k).card : ℝ)

/-- Randomized Boneh–Shaw generator ([Vadhan2016, §5.3, p. 47]): uniformly permutes the columns
of `bonehShawBaseMatrix n b` and sets the tracing key `tk = C`. -/
noncomputable def bonehShawGen (n b : ℕ) :
    PMF ((Fin n → Fin ((n + 1) * b) → Bool) × (Fin n → Fin ((n + 1) * b) → Bool)) :=
  (Probability.PMF.uniformOfFintype (Equiv.Perm (Fin ((n + 1) * b)))).map fun π =>
    let C := permuteCodebookCols (bonehShawBaseMatrix n b) π
    (C, C)

/-- Defining equation for `bonehShawGen`. -/
theorem bonehShawGen_eq_map (n b : ℕ) :
    bonehShawGen n b =
      (Probability.PMF.uniformOfFintype (Equiv.Perm (Fin ((n + 1) * b)))).map fun π =>
        let C := permuteCodebookCols (bonehShawBaseMatrix n b) π
        (C, C) := by
  rw [bonehShawGen]

open Classical in
/-- Deterministic Boneh–Shaw tracing algorithm ([Vadhan2016, §5.3, p. 47]): returns the first
user `i : Fin n` (1-indexed `i + 1`) such that
`Avg_{block (i + 1)}[w] - Avg_{block i}[w] ≥ 1 / n`, or `none` if no such user exists. -/
noncomputable def bonehShawTrace (n b : ℕ) (C : Fin n → Fin ((n + 1) * b) → Bool)
    (w : Fin ((n + 1) * b) → Bool) : Option (Fin n) :=
  (List.finRange n).find? fun i =>
    decide (1 / (n : ℝ) ≤ bonehShawBlockAvg C i.succ w - bonehShawBlockAvg C i.castSucc w)

/-- Characterization of `bonehShawTrace` returning `none`. -/
theorem bonehShawTrace_eq_none_iff {n b : ℕ} (C : Fin n → Fin ((n + 1) * b) → Bool)
    (w : Fin ((n + 1) * b) → Bool) :
    bonehShawTrace n b C w = none ↔
      ∀ i : Fin n,
        bonehShawBlockAvg C i.succ w - bonehShawBlockAvg C i.castSucc w < 1 / (n : ℝ) := by
  classical
  simp only [bonehShawTrace, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, not_le]

/-- Characterization of `bonehShawTrace` accusing user `i`. -/
theorem bonehShawTrace_eq_some_iff {n b : ℕ} (C : Fin n → Fin ((n + 1) * b) → Bool)
    (w : Fin ((n + 1) * b) → Bool) (i : Fin n) :
    bonehShawTrace n b C w = some i ↔
      1 / (n : ℝ) ≤ bonehShawBlockAvg C i.succ w - bonehShawBlockAvg C i.castSucc w ∧
        ∀ j : Fin n, j < i →
          bonehShawBlockAvg C j.succ w - bonehShawBlockAvg C j.castSucc w < 1 / (n : ℝ) := by
  classical
  unfold bonehShawTrace
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hi, k, hk, hget, hbef⟩
    have hki : k = i.val := by
      have := congrArg Fin.val hget
      simpa only [List.getElem_finRange, Fin.val_cast, Fin.val_mk] using this
    refine ⟨by simpa only [decide_eq_true_eq] using hi, fun j hj => ?_⟩
    have hj_lt : j.val < k := hki ▸ hj
    have hnb := hbef j.val hj_lt
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le] at hnb
    exact hnb
  · rintro ⟨hi, hlt⟩
    refine ⟨by simpa only [decide_eq_true_eq] using hi, i.val, by simp [i.isLt],
      by simp, fun m hm => ?_⟩
    have hm_lt : m < n := lt_trans hm i.isLt
    simpa only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le] using hlt ⟨m, hm_lt⟩ hm

/-- The Boneh–Shaw fingerprinting code of length `(n + 1) * b` for `n` users
([Vadhan2016, §5.3, p. 47]). -/
@[expose] noncomputable def bonehShawCode (n b : ℕ) :
    FingerprintingCode n ((n + 1) * b) (Fin n → Fin ((n + 1) * b) → Bool) where
  gen := bonehShawGen n b
  trace C w := PMF.pure (bonehShawTrace n b C w)

private theorem bonehShawBaseMatrix_colWeight (n b : ℕ) (j : Fin ((n + 1) * b)) :
    (Finset.univ.filter fun u : Fin n => bonehShawBaseMatrix n b u j = true).card =
      (finProdFinEquiv.symm j).fst.val := by
  set k : Fin (n + 1) := (finProdFinEquiv.symm j).fst
  have hsub : (Finset.univ.filter fun u : Fin n => bonehShawBaseMatrix n b u j = true) =
      Finset.univ.filter fun u : Fin n => u.val < k.val := by
    ext u
    simp [bonehShawBaseMatrix, k]
  rw [hsub]
  have heq : (Finset.univ.filter fun u : Fin n => u.val < k.val).card =
      (Finset.range k.val).card := by
    refine Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.lt_succ_iff.mp k.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [heq, Finset.card_range]

/-- Membership in block `k` of a column-permuted Boneh–Shaw codebook. -/
theorem mem_bonehShawBlock_permuteCols {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (k : Fin (n + 1)) (j : Fin ((n + 1) * b)) :
    j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π) k ↔
      (finProdFinEquiv.symm (π.symm j)).fst = k := by
  rw [bonehShawBlock, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, permuteCodebookCols]
  rw [Fin.ext_iff, ← bonehShawBaseMatrix_colWeight n b (π.symm j)]
  rfl

/-- Every block of a column-permuted Boneh–Shaw codebook has exact cardinality `b`. -/
theorem bonehShawBlock_card_permuteCols {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (k : Fin (n + 1)) :
    (bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π) k).card = b := by
  refine (Finset.card_bij (fun j _ => (finProdFinEquiv.symm (π.symm j)).snd)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h => ?_)
    (fun t _ => ⟨π (finProdFinEquiv (k, t)), ?_, ?_⟩)).trans (by simp)
  · have h1 := (mem_bonehShawBlock_permuteCols π k j₁).mp hj₁
    have h2 := (mem_bonehShawBlock_permuteCols π k j₂).mp hj₂
    exact π.symm.injective (finProdFinEquiv.symm.injective (Prod.ext (h1.trans h2.symm) h))
  · rw [mem_bonehShawBlock_permuteCols, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · simp

/-- Telescoping completeness step for Boneh–Shaw tracing: if `1 ≤ n`, block `0` has average `0`,
and block `n` has average `1`, then `bonehShawTrace` accuses some user. -/
theorem bonehShawTrace_isSome_of_extremes {n b : ℕ} (hn : 1 ≤ n)
    {C : Fin n → Fin ((n + 1) * b) → Bool} {w : Fin ((n + 1) * b) → Bool}
    (havg0 : bonehShawBlockAvg C 0 w = 0) (havgn : bonehShawBlockAvg C (Fin.last n) w = 1) :
    (bonehShawTrace n b C w).isSome = true := by
  have htelesc : ∑ i : Fin n, (bonehShawBlockAvg C i.succ w - bonehShawBlockAvg C i.castSucc w) =
      1 := by
    rw [Finset.sum_sub_distrib]
    linarith [Fin.sum_univ_succ (fun k => bonehShawBlockAvg C k w),
      Fin.sum_univ_castSucc (fun k => bonehShawBlockAvg C k w), havg0, havgn]
  rw [Option.isSome_iff_ne_none]
  intro hnone
  have hall := (bonehShawTrace_eq_none_iff C w).mp hnone
  have hsum_lt : ∑ i : Fin n, (bonehShawBlockAvg C i.succ w - bonehShawBlockAvg C i.castSucc w) <
      ∑ _i : Fin n, (1 / (n : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => hall i
  have hrhs : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]
  linarith

/-- **Deterministic completeness of Boneh–Shaw tracing** ([Vadhan2016, §5.3, p. 47]): for every
`1 ≤ b`, every column permutation `π`, every coalition `S`, and every codeword `w` feasible for
`C = permuteCodebookCols (bonehShawBaseMatrix n b) π` and `S`, `bonehShawTrace` returns `some i`
for some `i : Fin n` (by telescoping from `Avg_{block 0}[w] = 0` to `Avg_{block n}[w] = 1`). -/
theorem bonehShawTrace_isSome_of_feasible {n b : ℕ} (hb : 1 ≤ b)
    (π : Equiv.Perm (Fin ((n + 1) * b))) (S : Finset (Fin n))
    {w : Fin ((n + 1) * b) → Bool}
    (hw : IsFeasibleCodeword (permuteCodebookCols (bonehShawBaseMatrix n b) π) S w) :
    (bonehShawTrace n b (permuteCodebookCols (bonehShawBaseMatrix n b) π) w).isSome = true := by
  set C := permuteCodebookCols (bonehShawBaseMatrix n b) π
  have hd_pos : 0 < (n + 1) * b := Nat.mul_pos (Nat.succ_pos n) hb
  obtain ⟨u₀, _, _⟩ := hw ⟨0, hd_pos⟩
  have hn_pos : 0 < n := Fin.pos u₀
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
  have havg0 : bonehShawBlockAvg C 0 w = 0 := by
    rw [bonehShawBlockAvg, bonehShawBlock_card_permuteCols]
    have hzero : ∀ j ∈ bonehShawBlock C 0, ((w j).toNat : ℝ) = 0 := fun j hj => by
      have hk := (mem_bonehShawBlock_permuteCols π 0 j).mp hj
      obtain ⟨u, _, hwu⟩ := hw j
      have hfalse : w j = false := by
        rw [hwu]
        simp only [C, permuteCodebookCols, bonehShawBaseMatrix, hk]
        simp
      simp [hfalse]
    rw [Finset.sum_eq_zero hzero, zero_div]
  have havgn : bonehShawBlockAvg C (Fin.last n) w = 1 := by
    rw [bonehShawBlockAvg, bonehShawBlock_card_permuteCols]
    have hone : ∀ j ∈ bonehShawBlock C (Fin.last n), ((w j).toNat : ℝ) = 1 := fun j hj => by
      have hk := (mem_bonehShawBlock_permuteCols π (Fin.last n) j).mp hj
      obtain ⟨u, _, hwu⟩ := hw j
      have htrue : w j = true := by
        rw [hwu]
        simp only [C, permuteCodebookCols, bonehShawBaseMatrix, hk]
        simp [u.isLt]
      simp [htrue]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, bonehShawBlock_card_permuteCols,
      nsmul_eq_mul, mul_one, div_self hb_ne]
  exact bonehShawTrace_isSome_of_extremes hn_pos havg0 havgn

private abbrev isBlockPairCol {n b : ℕ} (i : Fin n) (j : Fin ((n + 1) * b)) : Prop :=
  (finProdFinEquiv.symm j).fst = i.castSucc ∨ (finProdFinEquiv.symm j).fst = i.succ

/-- Equivalence between `Bool × Fin b` and the union of blocks `i.castSucc` (`false`) and
`i.succ` (`true`) in the unpermuted Boneh–Shaw matrix. -/
private def blockPairEquiv {n b : ℕ} (i : Fin n) :
    Bool × Fin b ≃ {j : Fin ((n + 1) * b) // isBlockPairCol i j} where
  toFun x := ⟨finProdFinEquiv (if x.fst then i.succ else i.castSucc, x.snd),
    by cases x.fst <;> simp [isBlockPairCol]⟩
  invFun y :=
    (decide ((finProdFinEquiv.symm y.val).fst = i.succ), (finProdFinEquiv.symm y.val).snd)
  left_inv x := by
    rcases x with ⟨flag, t⟩
    cases flag <;> simp [Fin.ext_iff]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rcases y.property with h0 | h1
    · have hne : (finProdFinEquiv.symm y.val).fst ≠ i.succ := fun h => by
        have hval := congrArg Fin.val (h0.symm.trans h)
        simp at hval
      simp only [decide_eq_true_eq, ite_eq_right hne, ← h0, Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [decide_eq_true_eq, h1, ↓reduceIte]
      have hp : (i.succ, (finProdFinEquiv.symm y.val).snd) = finProdFinEquiv.symm y.val :=
        Prod.ext h1.symm rfl
      exact (congrArg finProdFinEquiv hp).trans (finProdFinEquiv.apply_symm_apply y.val)

/-- Extend a permutation `τ` of `Bool × Fin b` to a column permutation supported on blocks
`i.castSucc` and `i.succ`. -/
private def blockPairPerm {n b : ℕ} (i : Fin n) (τ : Equiv.Perm (Bool × Fin b)) :
    Equiv.Perm (Fin ((n + 1) * b)) :=
  Equiv.Perm.ofSubtype (Equiv.permCongr (blockPairEquiv i) τ)

private theorem blockPairPerm_symm {n b : ℕ} (i : Fin n) (τ : Equiv.Perm (Bool × Fin b)) :
    (blockPairPerm i τ).symm = blockPairPerm i τ.symm :=
  (map_inv Equiv.Perm.ofSubtype _).symm

private theorem coalitionSubmatrix_blockPairPerm {n b : ℕ}
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S)
    (π : Equiv.Perm (Fin ((n + 1) * b))) (τ : Equiv.Perm (Bool × Fin b)) :
    coalitionSubmatrix
        (permuteCodebookCols (bonehShawBaseMatrix n b) (π * blockPairPerm i τ)) S =
      coalitionSubmatrix (permuteCodebookCols (bonehShawBaseMatrix n b) π) S := by
  classical
  funext ⟨u, hu⟩ j
  have hui : u.val ≠ i.val := fun h => hi (Fin.ext h ▸ hu)
  simp only [coalitionSubmatrix, permuteCodebookCols, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  rw [blockPairPerm_symm, blockPairPerm]
  by_cases hx : isBlockPairCol i (π.symm j)
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := isBlockPairCol i) _ hx]
    rcases ((Equiv.permCongr (blockPairEquiv i) τ.symm) ⟨π.symm j, hx⟩).property with h0 | h0 <;>
      rcases hx with h2 | h2 <;>
        simp only [bonehShawBaseMatrix, h0, h2, decide_eq_decide] <;> fin_index
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := isBlockPairCol i) _ hx]

private theorem bonehShaw_blockAvg_sub_of_blockPairPerm {n b : ℕ} (hb : 1 ≤ b) (i : Fin n)
    (π : Equiv.Perm (Fin ((n + 1) * b))) (w : Fin ((n + 1) * b) → Bool)
    (τ : Equiv.Perm (Bool × Fin b)) :
    bonehShawBlockAvg
        (permuteCodebookCols (bonehShawBaseMatrix n b) (π * blockPairPerm i τ)) i.succ w -
      bonehShawBlockAvg
        (permuteCodebookCols (bonehShawBaseMatrix n b) (π * blockPairPerm i τ)) i.castSucc w =
      2 * ((∑ t : Fin b, ((w (π (blockPairEquiv i (τ (true, t))).val)).toNat : ℝ)) -
        (𝔼 x : Bool × Fin b, ((w (π (blockPairEquiv i x).val)).toNat : ℝ)) * b) / b := by
  classical
  let F : Bool × Fin b → ℝ := fun x => ((w (π (blockPairEquiv i x).val)).toNat : ℝ)
  let C' := permuteCodebookCols (bonehShawBaseMatrix n b) (π * blockPairPerm i τ)
  have hsum_flag (flag : Bool) :
      ∑ j ∈ bonehShawBlock C' (if flag then i.succ else i.castSucc), ((w j).toNat : ℝ) =
        ∑ t : Fin b, F (τ (flag, t)) := by
    let g (t : Fin b) := π (blockPairEquiv i (τ (flag, t))).val
    have hg_inj : Function.Injective g := fun _ _ h =>
      (Prod.mk.inj (τ.injective ((blockPairEquiv i).injective (Subtype.ext (π.injective h))))).2
    rw [← Finset.eq_of_subset_of_card_le (s := Finset.univ.image g)
        (t := bonehShawBlock C' (if flag then i.succ else i.castSucc)) (fun j hj => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
        rw [mem_bonehShawBlock_permuteCols, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
          show π.symm (g t) = (blockPairEquiv i (τ (flag, t))).val from Equiv.symm_apply_apply _ _,
          blockPairPerm_symm, blockPairPerm,
          Equiv.Perm.ofSubtype_apply_of_mem (p := isBlockPairCol i) _
            (blockPairEquiv i (τ (flag, t))).property]
        simp only [Equiv.permCongr_apply, Subtype.coe_eta, Equiv.symm_apply_apply]
        simp only [blockPairEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply])
        (by rw [bonehShawBlock_card_permuteCols, Finset.card_image_of_injective _ hg_inj,
          Finset.card_univ, Fintype.card_fin]),
      Finset.sum_image (fun _ _ _ _ h => hg_inj h)]
  have htot : ∑ t : Fin b, F (τ (true, t)) + ∑ t : Fin b, F (τ (false, t)) =
      2 * ((𝔼 x : Bool × Fin b, F x) * b) := by
    rw [← Fintype.sum_bool (fun flag => ∑ t : Fin b, F (τ (flag, t))),
      ← Fintype.sum_prod_type (fun x => F (τ x)), Fintype.sum_equiv τ _ F (fun _ => rfl),
      Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp [(Nat.cast_pos (α := ℝ)).mpr hb |>.ne']
  rw [bonehShawBlockAvg, bonehShawBlockAvg, bonehShawBlock_card_permuteCols,
    bonehShawBlock_card_permuteCols,
    show ∑ j ∈ bonehShawBlock C' i.succ, ((w j).toNat : ℝ) = _ from hsum_flag true,
    show ∑ j ∈ bonehShawBlock C' i.castSucc, ((w j).toNat : ℝ) = _ from hsum_flag false, ← sub_div]
  congr 1
  linarith

/-- Per-user Boneh–Shaw false-jump tail bound: for any user `i ∉ S`, the probability that
`Avg_{block (i + 1)}[w] - Avg_{block i}[w] ≥ 1 / n` is at most `exp (-b / (2 n²))` (unconditionally,
without requiring `w` to be feasible). -/
theorem bonehShaw_blockAvg_sub_ge_le {n b : ℕ} (hb : 1 ≤ b) (S : Finset (Fin n))
    (P : (S → Fin ((n + 1) * b) → Bool) → PMF (Fin ((n + 1) * b) → Bool))
    {i : Fin n} (hi : i ∉ S) :
    (((bonehShawCode n b).experiment S P).toOuterMeasure
      {o | 1 / (n : ℝ) ≤
        bonehShawBlockAvg o.codebook i.succ o.codeword -
          bonehShawBlockAvg o.codebook i.castSucc o.codeword}).toReal ≤
      Real.exp (-(b : ℝ) / (2 * (n : ℝ) ^ 2)) := by
  classical
  have : Nonempty (Bool × Fin b) := ⟨(false, ⟨0, hb⟩)⟩
  let uPerm := Probability.PMF.uniformOfFintype (Equiv.Perm (Fin ((n + 1) * b)))
  let uPair := Probability.PMF.uniformOfFintype (Equiv.Perm (Bool × Fin b))
  let C_of (π : Equiv.Perm (Fin ((n + 1) * b))) := permuteCodebookCols (bonehShawBaseMatrix n b) π
  set E : Set (FingerprintingOutcome n ((n + 1) * b)) := {o | 1 / (n : ℝ) ≤
    bonehShawBlockAvg o.codebook i.succ o.codeword -
      bonehShawBlockAvg o.codebook i.castSucc o.codeword}
  have hperm_symm : (uPerm.bind fun π => uPair.map fun τ => π * blockPairPerm i τ) = uPerm := by
    simp_rw [← PMF.bind_pure_comp, Function.comp_def]
    rw [PMF.bind_comm, show (fun τ => uPerm.bind fun π => PMF.pure (π * blockPairPerm i τ)) =
      fun _ => uPerm from funext fun τ => (PMF.bind_pure_comp _ _).trans
        (Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulRight (blockPairPerm i τ))),
      PMF.bind_const]
  have hexp_eq :
      (bonehShawCode n b).experiment S P =
        uPerm.bind fun π => (P (coalitionSubmatrix (C_of π) S)).bind fun w =>
          uPair.map fun τ => ⟨C_of (π * blockPairPerm i τ), w,
            bonehShawTrace n b (C_of (π * blockPairPerm i τ)) w⟩ := by
    rw [FingerprintingCode.experiment, bonehShawCode, bonehShawGen_eq_map, PMF.bind_map]
    conv_lhs => rw [show Probability.PMF.uniformOfFintype _ = uPerm from rfl, ← hperm_symm]
    simp_rw [PMF.bind_bind, PMF.bind_map, Function.comp_def, coalitionSubmatrix_blockPairPerm S hi]
    pmf_swap
  rw [hexp_eq,
    ← ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ E fun π =>
    Probability.PMF.toOuterMeasure_bind_le _ _ E fun w => ?_
  rw [PMF.toOuterMeasure_map_apply,
    ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  let F : Bool × Fin b → ℝ := fun x => ((w (π (blockPairEquiv i x).val)).toNat : ℝ)
  let e₀ : Fin b ↪ Bool × Fin b := ⟨fun t => (true, t), fun _ _ h => (Prod.mk.inj h).2⟩
  have hble : b ≤ Fintype.card (Bool × Fin b) := by simp [Nat.le_mul_of_pos_left]
  have : Nonempty (Fin b ↪ Bool × Fin b) := ⟨e₀⟩
  refine (congrArg (fun s => (uPair.toOuterMeasure s).toReal) (Set.ext (b :=
    ((fun e : Fin b ↪ Bool × Fin b => Finset.univ.map e) ∘
      fun τ : Equiv.Perm (Bool × Fin b) => e₀.trans τ.toEmbedding) ⁻¹'
      {R | (𝔼 x : Bool × Fin b, F x) * b + b * (1 / (2 * (n : ℝ))) ≤ ∑ x ∈ R, F x})
    fun τ => by
      simp only [Set.mem_preimage, Function.comp_apply, E, C_of, Set.mem_ofPred_eq,
        bonehShaw_blockAvg_sub_of_blockPairPerm hb i π w τ,
        le_div_iff₀ ((Nat.cast_pos (α := ℝ)).mpr hb), Finset.sum_map, F,
        Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        show ∀ t, e₀ t = (true, t) from fun _ => rfl]
      constructor <;> intro h <;>
        linarith [show (b : ℝ) * (1 / (2 * n)) = 1 / n * b / 2 by ring])).trans_le ?_
  rw [← PMF.toOuterMeasure_map_apply, ← PMF.map_comp,
    Probability.PMF.uniformOfFintype_perm_map_trans e₀,
    Probability.PMF.uniformOfFintype_embedding_map_image hble]
  refine (Probability.PMF.hoeffding_without_replacement_add_ge F
    (fun x => by cases hwx : w (π (blockPairEquiv i x).val) <;> simp [F, hwx])
    hble (γ := 1 / (2 * (n : ℝ))) (by positivity)).trans_eq ?_
  congr 1
  field_simp [Nat.cast_ne_zero.mpr (Fin.pos i).ne']

/-- **[Vadhan2016, Claim 5.19]** (quantitative finite-sample form): for any coalition `S`, any
randomized pirate `P`, and `1 ≤ b`, the probability that some user `i ∉ S` exhibits a
block-average jump `Avg_{block (i + 1)}[w] - Avg_{block i}[w] ≥ 1 / n` is at most
`|Sᶜ| · exp (-b / (2 n²))` (unconditionally, without requiring `w` to be feasible). -/
theorem bonehShaw_claim_5_19 {n b : ℕ} (hb : 1 ≤ b) (S : Finset (Fin n))
    (P : (S → Fin ((n + 1) * b) → Bool) → PMF (Fin ((n + 1) * b) → Bool)) :
    (((bonehShawCode n b).experiment S P).toOuterMeasure
      {o | ∃ i ∉ S, 1 / (n : ℝ) ≤
        bonehShawBlockAvg o.codebook i.succ o.codeword -
          bonehShawBlockAvg o.codebook i.castSucc o.codeword}).toReal ≤
      (Sᶜ.card : ℝ) * Real.exp (-(b : ℝ) / (2 * (n : ℝ) ^ 2)) := by
  classical
  let E : Set (FingerprintingOutcome n ((n + 1) * b)) :=
    {o | ∃ i ∉ S, 1 / (n : ℝ) ≤
      bonehShawBlockAvg o.codebook i.succ o.codeword -
        bonehShawBlockAvg o.codebook i.castSucc o.codeword}
  let B : Fin n → Set (FingerprintingOutcome n ((n + 1) * b)) :=
    fun i => {o | 1 / (n : ℝ) ≤
      bonehShawBlockAvg o.codebook i.succ o.codeword -
        bonehShawBlockAvg o.codebook i.castSucc o.codeword}
  exact Probability.PMF.toOuterMeasure_toReal_le_card_mul ((bonehShawCode n b).experiment S P)
    Sᶜ B (E := E) (fun _ ⟨i, hi, hjump⟩ => ⟨i, Finset.mem_compl.mpr hi, hjump⟩)
    fun i hi => bonehShaw_blockAvg_sub_ge_le hb S P (Finset.mem_compl.mp hi)

private theorem mem_support_bonehShaw_experiment {n b : ℕ} (S : Finset (Fin n))
    (P : (S → Fin ((n + 1) * b) → Bool) → PMF (Fin ((n + 1) * b) → Bool))
    {o : FingerprintingOutcome n ((n + 1) * b)}
    (ho : o ∈ ((bonehShawCode n b).experiment S P).support) :
    ∃ π : Equiv.Perm (Fin ((n + 1) * b)),
      o.codebook = permuteCodebookCols (bonehShawBaseMatrix n b) π ∧
        o.accused = bonehShawTrace n b o.codebook o.codeword := by
  unfold FingerprintingCode.experiment bonehShawCode bonehShawGen at ho
  supp_cases ho
  exact ⟨_, rfl, rfl⟩

/-- **Quantitative strong security of Boneh–Shaw** ([Vadhan2016, §5.3, Claim 5.19]): for every `n`
and `1 ≤ b`, `bonehShawCode n b` has zero completeness failure on feasible codewords and
unconditional false-accusation probability at most `n · exp (-b / (2 n²))`. -/
theorem bonehShawCode_isStronglySecure {n b : ℕ} (hb : 1 ≤ b) :
    (bonehShawCode n b).IsStronglySecure 0
      ((n : ℝ) * Real.exp (-(b : ℝ) / (2 * (n : ℝ) ^ 2))) where
  completeness S P := by
    have hzero : ((bonehShawCode n b).experiment S P).toOuterMeasure
        {o | IsFeasibleCodeword o.codebook S o.codeword ∧ o.accused = none} = 0 := by
      refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => ?_
      obtain ⟨π, hC, hacc⟩ := mem_support_bonehShaw_experiment S P ho
      have hfeas : IsFeasibleCodeword (permuteCodebookCols (bonehShawBaseMatrix n b) π) S
          o.codeword := hC ▸ hmem.1
      have hsome := bonehShawTrace_isSome_of_feasible hb π S hfeas
      rw [← hC, ← hacc, hmem.2] at hsome
      simp at hsome
    rw [hzero, ENNReal.toReal_zero]
  soundness S P := by
    have hmono :
        (((bonehShawCode n b).experiment S P).toOuterMeasure
          {o | ∃ i ∉ S, o.accused = some i}).toReal ≤
        (((bonehShawCode n b).experiment S P).toOuterMeasure
          {o | ∃ i ∉ S, 1 / (n : ℝ) ≤
            bonehShawBlockAvg o.codebook i.succ o.codeword -
              bonehShawBlockAvg o.codebook i.castSucc o.codeword}).toReal := by
      refine Probability.PMF.toOuterMeasure_toReal_mono_on_support _ fun o ho ⟨i, hi, hacc⟩ => ?_
      obtain ⟨_, _, htr⟩ := mem_support_bonehShaw_experiment S P ho
      exact ⟨i, hi, ((bonehShawTrace_eq_some_iff o.codebook o.codeword i).mp
        (htr.symm.trans hacc)).1⟩
    have hcard : (Sᶜ.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Sᶜ).trans_eq (Fintype.card_fin n)
    exact (hmono.trans (bonehShaw_claim_5_19 hb S P)).trans
      (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

/-- Quantitative Definition 5.17 security of Boneh–Shaw: for every `n` and `1 ≤ b`,
`bonehShawCode n b` is `n · exp (-b / (2 n²))`-secure. -/
theorem bonehShawCode_isSecure {n b : ℕ} (hb : 1 ≤ b) :
    (bonehShawCode n b).IsSecure ((n : ℝ) * Real.exp (-(b : ℝ) / (2 * (n : ℝ) ^ 2))) := by
  simpa only [zero_add] using (bonehShawCode_isStronglySecure (n := n) hb).isSecure

/-- Explicit `O(n² log (n / ξ))` block-length sufficient condition for `ξ`-security of Boneh–Shaw
(giving codeword length `d = (n + 1) * b = O(n³ log (n / ξ))`). -/
theorem bonehShawCode_isStronglySecure_of_log_le {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {ξ : ℝ} (hξ : 0 < ξ) (hlog : 2 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) / ξ) ≤ (b : ℝ)) :
    (bonehShawCode n b).IsStronglySecure 0 ξ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound : (n : ℝ) * Real.exp (-(b : ℝ) / (2 * (n : ℝ) ^ 2)) ≤ ξ := by
    have hdiv : Real.log ((n : ℝ) / ξ) ≤ (b : ℝ) / (2 * (n : ℝ) ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hexp : Real.exp (-(b : ℝ) / (2 * (n : ℝ) ^ 2)) ≤ ξ / (n : ℝ) := by
      calc Real.exp (-(b : ℝ) / (2 * (n : ℝ) ^ 2))
          = Real.exp (-((b : ℝ) / (2 * (n : ℝ) ^ 2))) := by rw [neg_div]
        _ ≤ Real.exp (-Real.log ((n : ℝ) / ξ)) := Real.exp_le_exp.mpr (neg_le_neg hdiv)
        _ = ((n : ℝ) / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hnR hξ)]
        _ = ξ / (n : ℝ) := inv_div _ _
    exact (mul_le_mul_of_nonneg_left hexp hnR.le).trans_eq (mul_div_cancel₀ ξ hnR.ne')
  have h := bonehShawCode_isStronglySecure (n := n) hb
  exact ⟨h.completeness, fun S P => (h.soundness S P).trans hbound⟩

/-- Concrete `Õ(n²)` block length `max 1 ⌈2 n² (log n)²⌉₊`, giving a Boneh–Shaw fingerprinting
code family of length `d(n) = (n + 1) * bonehShawBlockLen n = Õ(n³)` with negligible error. -/
@[expose] noncomputable def bonehShawBlockLen (n : ℕ) : ℕ :=
  max 1 ⌈2 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2⌉₊

/-- **Asymptotic `Õ(n³)` Boneh–Shaw fingerprinting code family** ([Vadhan2016, §5.3, Claim 5.19]):
with block size `bonehShawBlockLen n = max 1 ⌈2 n² (log n)²⌉₊`, the family
`n ↦ bonehShawCode n (bonehShawBlockLen n)` has `0` completeness failure and
`Cslib.Crypto.Negligible` unconditional false-accusation probability. -/
theorem bonehShawFamily_isStronglySecure :
    IsStronglySecureFingerprintingFamily (fun n => bonehShawCode n (bonehShawBlockLen n)) := by
  let ξ : ℕ → ℝ≥0 := fun n =>
    Real.toNNReal ((n : ℝ) * Real.exp (-(bonehShawBlockLen n : ℝ) / (2 * (n : ℝ) ^ 2)))
  refine ⟨0, ξ, Cslib.Crypto.negligible_zero, ?_, fun n => ?_⟩
  · rw [Cslib.Crypto.negligible_iff_coe]
    intro c
    have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hinv
    filter_upwards
      [Filter.eventually_ge_atTop (max 2 ⌈Real.exp ((c + 2 : ℕ) : ℝ)⌉₊)] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : ((c + 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp_le : Real.exp ((c + 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by
      have : (0 : ℝ) < ((c + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hbl_ge : 2 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (bonehShawBlockLen n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hdiv_ge : (Real.log (n : ℝ)) ^ 2 ≤ (bonehShawBlockLen n : ℝ) / (2 * (n : ℝ) ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hsq_ge : ((c + 2 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlog_ge hlog_pos.le
    have hexp_le : Real.exp (-(bonehShawBlockLen n : ℝ) / (2 * (n : ℝ) ^ 2)) ≤
        ((n : ℝ) ^ (c + 2))⁻¹ := by
      calc Real.exp (-(bonehShawBlockLen n : ℝ) / (2 * (n : ℝ) ^ 2))
          = Real.exp (-((bonehShawBlockLen n : ℝ) / (2 * (n : ℝ) ^ 2))) := by rw [neg_div]
        _ ≤ Real.exp (-(((c + 2 : ℕ) : ℝ) * Real.log (n : ℝ))) :=
            Real.exp_le_exp.mpr (neg_le_neg (hsq_ge.trans hdiv_ge))
        _ = (Real.exp (Real.log (n : ℝ)) ^ (c + 2))⁻¹ := by
            rw [Real.exp_neg, Real.exp_natCast_mul]
        _ = ((n : ℝ) ^ (c + 2))⁻¹ := by rw [Real.exp_log hn_pos]
    have hξ_eq : (ξ n : ℝ) =
        (n : ℝ) * Real.exp (-(bonehShawBlockLen n : ℝ) / (2 * (n : ℝ) ^ 2)) :=
      Real.coe_toNNReal _ (by positivity)
    rw [hξ_eq]
    calc (n : ℝ) ^ c * ((n : ℝ) * Real.exp (-(bonehShawBlockLen n : ℝ) / (2 * (n : ℝ) ^ 2)))
        ≤ (n : ℝ) ^ c * ((n : ℝ) * ((n : ℝ) ^ (c + 2))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hn_pos.le) (by positivity)
      _ = (n : ℝ)⁻¹ := by
          rw [pow_succ, pow_succ]
          field_simp [hn_pos.ne']
  · have hb1 : 1 ≤ bonehShawBlockLen n := le_max_left 1 _
    have h := bonehShawCode_isStronglySecure (n := n) (b := bonehShawBlockLen n) hb1
    simpa only [ξ, Pi.zero_apply, NNReal.coe_zero,
      Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)] using h

/-- Asymptotic Definition 5.17 security of the `Õ(n³)` Boneh–Shaw fingerprinting code family. -/
theorem bonehShawFamily_isSecure :
    IsSecureFingerprintingFamily (fun n => bonehShawCode n (bonehShawBlockLen n)) :=
  bonehShawFamily_isStronglySecure.isSecure

end BonehShaw

/-! ### Theorem 5.20: Fingerprinting Codes Imply DP Attribute-Mean Lower Bounds -/

section FingerprintingToDP

open Classical in
/-- Coordinatewise nearest-bit rounding of an attribute-mean estimate `a : Fin d → ℝ`
([Vadhan2016, Theorem 5.20]). -/
@[expose] noncomputable def roundCodeword {d : ℕ} (a : Fin d → ℝ) : Fin d → Bool :=
  fun j => decide (1 / 2 ≤ a j)

/-- If `a` approximates every attribute mean of `C_S` (reindexed along `e : Fin n ≃ S`, `1 ≤ n`)
within error strictly less than `1 / 2`, then `roundCodeword a` is feasible for `(C, S)`. -/
theorem isFeasibleCodeword_roundCodeword {n d : ℕ} (hn : 1 ≤ n)
    (C : Fin (n + 1) → Fin d → Bool) (S : Finset (Fin (n + 1))) (e : Fin n ≃ S)
    {a : Fin d → ℝ}
    (ha : ∀ j : Fin d, |a j - oneWayMarginals (fun k => C (e k).val) j / (n : ℝ)| < 1 / 2) :
    IsFeasibleCodeword C S (roundCodeword a) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [isFeasibleCodeword_iff_const_col]
  intro j b hconst
  have hmean : oneWayMarginals (fun k => C (e k).val) j / (n : ℝ) = if b then 1 else 0 := by
    have hall : ∀ k : Fin n, C (e k).val j = b := fun k => hconst (e k).val (e k).property
    rw [oneWayMarginals_apply]
    cases b with
    | false =>
      have : (Finset.univ.filter fun k : Fin n => C (e k).val j = true) = ∅ := by
        ext k
        simp [hall k]
      simp [this]
    | true =>
      have : (Finset.univ.filter fun k : Fin n => C (e k).val j = true) = Finset.univ := by
        ext k
        simp [hall k]
      simp [this, div_self hn_pos.ne']
  have hj := ha j
  rw [hmean, abs_lt] at hj
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hj
    simpa only [roundCodeword, decide_eq_false_iff_not, not_le] using hj.2
  | true =>
    simp only [↓reduceIte] at hj
    simpa only [roundCodeword, decide_eq_true_eq] using (by linarith : (1 / 2 : ℝ) ≤ a j)

/-- Pirate built from an attribute-mean mechanism `M` and a row bijection `e : Fin n ≃ S`. -/
private noncomputable def pirateOfMechanism {n d : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) {S : Finset (Fin (n + 1))}
    (e : Fin n ≃ S) : (S → Fin d → Bool) → PMF (Fin d → Bool) :=
  fun X => (M (fun k => X (e k))).map roundCodeword

/-- Canonical bijection `Fin n ≃ Finset.univ.erase (Fin.last n)` mapping `k ↦ k.castSucc`. -/
private def equivEraseLast (n : ℕ) :
    Fin n ≃ (Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))) where
  toFun k := ⟨k.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, Finset.mem_univ _⟩⟩
  invFun x := x.val.castPred (Finset.mem_erase.mp x.property).1
  left_inv _ := Fin.castPred_castSucc
  right_inv x := Subtype.ext (Fin.castSucc_castPred x.val (Finset.mem_erase.mp x.property).1)

/-- Bijection `Fin n ≃ Finset.univ.erase i₀.castSucc` placing `Fin.last n` in slot `i₀` and
keeping every `k ≠ i₀` at `k.castSucc`, so the induced dataset is `Function.update`. -/
private def equivEraseCastSucc {n : ℕ} (i₀ : Fin n) :
    Fin n ≃ (Finset.univ.erase i₀.castSucc : Finset (Fin (n + 1))) where
  toFun k :=
    if hk : k = i₀ then
      ⟨Fin.last n, Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i₀).symm, Finset.mem_univ _⟩⟩
    else
      ⟨k.castSucc, Finset.mem_erase.mpr
        ⟨fun h => hk (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩⟩
  invFun x :=
    if hx : x.val = Fin.last n then i₀ else x.val.castPred hx
  left_inv k := by
    by_cases hk : k = i₀
    · simp [hk]
    · simp [hk, Fin.castSucc_ne_last k]
  right_inv x := by
    by_cases hx : x.val = Fin.last n
    · exact Subtype.ext (by simp [hx])
    · have hne : x.val.castPred hx ≠ i₀ := fun h =>
        (Finset.mem_erase.mp x.property).1 (by rw [← Fin.castSucc_castPred x.val hx, h])
      exact Subtype.ext (by simp [hx, hne, Fin.castSucc_castPred x.val hx])

private theorem experiment_not_feasible_le {n d : ℕ} (hn : 1 ≤ n) {TK : Type*}
    (fc : FingerprintingCode (n + 1) d TK)
    {M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)} {β : ℝ}
    (hacc : ∀ x : Fin n → Fin d → Bool,
      ((M x).toOuterMeasure {a | ∃ j : Fin d,
        1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β)
    (S : Finset (Fin (n + 1))) (e : Fin n ≃ S) :
    ((fc.experiment S (pirateOfMechanism M e)).toOuterMeasure
      {o | ¬ IsFeasibleCodeword o.codebook S o.codeword}).toReal ≤ β := by
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg.trans (hacc (fun _ _ => false))
  rw [← ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hβ0]
  unfold FingerprintingCode.experiment pirateOfMechanism
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ⟨C, tk⟩ => ?_
  rw [PMF.bind_map]
  have hsub :
      (M (fun k => C (e k).val)).toOuterMeasure
        {a | ∃ j : Fin d,
          1 / 2 ≤ |a j - oneWayMarginals (fun k => C (e k).val) j / (n : ℝ)|} ≤
      ENNReal.ofReal β :=
    (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hβ0).mpr (hacc _)
  refine le_trans ?_ hsub
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : ∀ j : Fin d, |a j - oneWayMarginals (fun k => C (e k).val) j / (n : ℝ)| < 1 / 2
  · have hfeas := isFeasibleCodeword_roundCodeword hn C S e ha
    have hzero :
        ((fc.trace tk (roundCodeword a)).map fun acc =>
            (⟨C, roundCodeword a, acc⟩ : FingerprintingOutcome (n + 1) d)).toOuterMeasure
          {o | ¬ IsFeasibleCodeword o.codebook S o.codeword} = 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      exact Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ _ h => h hfeas
    simp [hzero]
  · have hmem : a ∈ {a | ∃ j : Fin d,
        1 / 2 ≤ |a j - oneWayMarginals (fun k => C (e k).val) j / (n : ℝ)|} := by
      simpa only [Set.mem_ofPred_eq, not_forall, not_lt] using ha
    rw [Set.indicator_of_mem hmem]
    exact mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _)

private theorem experiment_accused_notMem_le {n d : ℕ} (hn : 1 ≤ n) {TK : Type*}
    (fc : FingerprintingCode (n + 1) d TK) {ξ : ℝ} (hfc : fc.IsSecure ξ)
    {M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)} {β : ℝ}
    (hacc : ∀ x : Fin n → Fin d → Bool,
      ((M x).toOuterMeasure {a | ∃ j : Fin d,
        1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β)
    (S : Finset (Fin (n + 1))) (e : Fin n ≃ S) :
    ((fc.experiment S (pirateOfMechanism M e)).toOuterMeasure
      {o | ∀ i ∈ S, o.accused ≠ some i}).toReal ≤ β + ξ := by
  refine (Probability.PMF.toOuterMeasure_toReal_le_add (fc.experiment S (pirateOfMechanism M e))
    (s := {o | ¬ IsFeasibleCodeword o.codebook S o.codeword})
    (t := {o | IsFeasibleCodeword o.codebook S o.codeword ∧ ∀ i ∈ S, o.accused ≠ some i})
    ?_).trans
    (add_le_add (experiment_not_feasible_le hn fc hacc S e)
      (hfc S (pirateOfMechanism M e)))
  intro o ho
  by_cases hfeas : IsFeasibleCodeword o.codebook S o.codeword
  · exact Or.inr ⟨hfeas, ho⟩
  · exact Or.inl hfeas

private theorem exists_erased_coalition_dp_step {n d : ℕ} (hn : 1 ≤ n) {TK : Type*}
    (fc : FingerprintingCode (n + 1) d TK)
    {M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    ∃ i₀ : Fin n,
      ((fc.experiment S₀ (pirateOfMechanism M (equivEraseLast n))).toOuterMeasure
        {o | ∃ i ∈ S₀, o.accused = some i}).toReal ≤
        (n : ℝ) * (Real.exp ε *
          ((fc.experiment (Finset.univ.erase i₀.castSucc)
              (pirateOfMechanism M (equivEraseCastSucc i₀))).toOuterMeasure
            {o | o.accused = some i₀.castSucc}).toReal + δ.toReal) := by
  classical
  intro S₀
  let μ₀ := fc.experiment S₀ (pirateOfMechanism M (equivEraseLast n))
  have hunion : {o : FingerprintingOutcome (n + 1) d | ∃ i ∈ S₀, o.accused = some i} =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), {o | o.accused = some k.castSucc} := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, S₀, Finset.mem_erase]
    exact ⟨fun ⟨i, ⟨hi, _⟩, h⟩ =>
        ⟨i.castPred hi, ⟨trivial, by simpa only [Fin.castSucc_castPred] using h⟩⟩,
      fun ⟨k, _, h⟩ => ⟨k.castSucc, ⟨Fin.castSucc_ne_last k, trivial⟩, h⟩⟩
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun k => {o : FingerprintingOutcome (n + 1) d | o.accused = some k.castSucc}) :=
    fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
      hne (Fin.castSucc_inj.mp (Option.some.inj (h1.symm.trans h2)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (show
      ∑ _k : Fin n, (μ₀.toOuterMeasure {o | ∃ i ∈ S₀, o.accused = some i}).toReal / (n : ℝ) ≤
        ∑ k : Fin n, (μ₀.toOuterMeasure {o | o.accused = some k.castSucc}).toReal by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hn_pos.ne', hunion,
        Probability.PMF.toOuterMeasure_biUnion_finset μ₀ Finset.univ hdisj,
        ENNReal.toReal_sum fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _])
  refine ⟨i₀, ((div_le_iff₀ hn_pos).mp hi₀).trans ?_⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
  let S' : Finset (Fin (n + 1)) := Finset.univ.erase i₀.castSucc
  have hdp_en :
      μ₀.toOuterMeasure {o | o.accused = some i₀.castSucc} ≤
        ENNReal.ofReal (Real.exp ε) *
          (fc.experiment S' (pirateOfMechanism M (equivEraseCastSucc i₀))).toOuterMeasure
            {o | o.accused = some i₀.castSucc} + δ := by
    let run (p : (Fin (n + 1) → Fin d → Bool) × TK) (x : Fin n → Fin d → Bool) : ℝ≥0∞ :=
      ((M x).map roundCodeword |>.bind fun w =>
        (fc.trace p.snd w).map fun acc =>
          (⟨p.fst, w, acc⟩ : FingerprintingOutcome (n + 1) d)).toOuterMeasure
        {o | o.accused = some i₀.castSucc}
    dsimp only [μ₀, FingerprintingCode.experiment, pirateOfMechanism, coalitionSubmatrix]
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    calc ∑' p, fc.gen p * run p (fun k => p.fst (equivEraseLast n k).val)
        ≤ ∑' p, fc.gen p *
            (ENNReal.ofReal (Real.exp ε) * run p (fun k => p.fst (equivEraseCastSucc i₀ k).val) +
              δ) := by
          refine tsum_le_tsum fun ⟨C, tk⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
          have hupd : (fun k => C (equivEraseCastSucc i₀ k).val) =
              Function.update (fun k => C (equivEraseLast n k).val) i₀ (C (Fin.last n)) :=
            funext fun k => by
              by_cases hk : k = i₀
              · simp [hk, equivEraseCastSucc]
              · simp [equivEraseCastSucc, equivEraseLast, hk]
          exact ((hM.map roundCodeword).bind (fun w =>
            (fc.trace tk w).map fun acc =>
              (⟨C, w, acc⟩ : FingerprintingOutcome (n + 1) d)))
            (hupd ▸ hammingAdjacent_update _ i₀ _) {o | o.accused = some i₀.castSucc}
      _ = ENNReal.ofReal (Real.exp ε) *
            (∑' p, fc.gen p * run p (fun k => p.fst (equivEraseCastSucc i₀ k).val)) + δ := by
          simp_rw [mul_add, mul_left_comm (fc.gen _) (ENNReal.ofReal (Real.exp ε))]
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, fc.gen.tsum_coe, one_mul]
  ennreal_to_real using hdp_en

/-- **Quantitative fingerprinting-to-DP reduction from Definition 5.17 security**
([Vadhan2016, Theorem 5.20]): if `fc` is a `ξ`-secure fingerprinting code of length `d` for `n + 1`
users (`1 ≤ n`) and `M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)` is `(ε, δ)`-differentially
private (`δ ≠ ⊤`) and fails to answer all `d` attribute means within error `< 1 / 2` with
probability at most `β`, then `1 - β - ξ ≤ n · (exp ε · (β + ξ) + δ)`. -/
theorem fingerprintingCode_dp_tradeoff {n d : ℕ} (hn : 1 ≤ n) {TK : Type*}
    (fc : FingerprintingCode (n + 1) d TK) {ξ : ℝ} (hfc : fc.IsSecure ξ)
    {M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤)
    {β : ℝ} (hacc : ∀ x : Fin n → Fin d → Bool,
      ((M x).toOuterMeasure {a | ∃ j : Fin d,
        1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β) :
    1 - β - ξ ≤ (n : ℝ) * (Real.exp ε * (β + ξ) + δ.toReal) := by
  let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  let μ₀ := fc.experiment S₀ (pirateOfMechanism M (equivEraseLast n))
  have hS₀_compl :
      (μ₀.toOuterMeasure {o | ∃ i ∈ S₀, o.accused = some i}ᶜ).toReal ≤ β + ξ := by
    have heq : {o : FingerprintingOutcome (n + 1) d | ∃ i ∈ S₀, o.accused = some i}ᶜ =
        {o | ∀ i ∈ S₀, o.accused ≠ some i} := by
      ext o
      simp
    rw [heq]
    exact experiment_accused_notMem_le hn fc hfc hacc S₀ (equivEraseLast n)
  have hS₀_ge :
      1 - β - ξ ≤ (μ₀.toOuterMeasure {o | ∃ i ∈ S₀, o.accused = some i}).toReal := by
    linarith [Probability.PMF.toOuterMeasure_toReal_compl μ₀ {o | ∃ i ∈ S₀, o.accused = some i}]
  obtain ⟨i₀, hstep⟩ := exists_erased_coalition_dp_step hn fc hM hδ
  let S' : Finset (Fin (n + 1)) := Finset.univ.erase i₀.castSucc
  let μ' := fc.experiment S' (pirateOfMechanism M (equivEraseCastSucc i₀))
  have hS'_le : (μ'.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal ≤ β + ξ :=
    (Probability.PMF.toOuterMeasure_toReal_mono_on_support μ'
      (t := {o | ∀ i ∈ S', o.accused ≠ some i}) fun _ _ ho i hi hacc_i =>
        (Finset.mem_erase.mp hi).1 (Option.some.inj (hacc_i.symm.trans ho))).trans
      (experiment_accused_notMem_le hn fc hfc hacc S' (equivEraseCastSucc i₀))
  have hmul :
      (n : ℝ) * (Real.exp ε *
          (μ'.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal + δ.toReal) ≤
        (n : ℝ) * (Real.exp ε * (β + ξ) + δ.toReal) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hS'_le (Real.exp_pos ε).le) le_rfl)
      (Nat.cast_nonneg n)
  exact hS₀_ge.trans (hstep.trans hmul)

/-- **Quantitative fingerprinting-to-DP reduction from strong security** ([Vadhan2016,
Theorem 5.20]): under `IsStronglySecure ξ_comp ξ_sound` (where false accusations are bounded
unconditionally, as in Boneh–Shaw Claim 5.19), any `(ε, δ)`-differentially private mechanism
(`δ ≠ ⊤`) answering all `d` attribute means within `< 1 / 2` except with probability `β` satisfies
`1 - β - (ξ_comp + ξ_sound) ≤ n · (exp ε · ξ_sound + δ)`. This avoids the `n · exp ε · β` term and
therefore rules out constant failure probability (e.g. `β = 1 / 3`). -/
theorem fingerprintingCode_dp_tradeoff_of_stronglySecure {n d : ℕ} (hn : 1 ≤ n) {TK : Type*}
    (fc : FingerprintingCode (n + 1) d TK) {ξ_comp ξ_sound : ℝ}
    (hfc : fc.IsStronglySecure ξ_comp ξ_sound)
    {M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤)
    {β : ℝ} (hacc : ∀ x : Fin n → Fin d → Bool,
      ((M x).toOuterMeasure {a | ∃ j : Fin d,
        1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β) :
    1 - β - (ξ_comp + ξ_sound) ≤ (n : ℝ) * (Real.exp ε * ξ_sound + δ.toReal) := by
  let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  let μ₀ := fc.experiment S₀ (pirateOfMechanism M (equivEraseLast n))
  have hS₀_compl :
      (μ₀.toOuterMeasure {o | ∃ i ∈ S₀, o.accused = some i}ᶜ).toReal ≤
        β + (ξ_comp + ξ_sound) := by
    have heq : {o : FingerprintingOutcome (n + 1) d | ∃ i ∈ S₀, o.accused = some i}ᶜ =
        {o | ∀ i ∈ S₀, o.accused ≠ some i} := by
      ext o
      simp
    rw [heq]
    exact experiment_accused_notMem_le hn fc hfc.isSecure hacc S₀ (equivEraseLast n)
  have hS₀_ge :
      1 - β - (ξ_comp + ξ_sound) ≤
        (μ₀.toOuterMeasure {o | ∃ i ∈ S₀, o.accused = some i}).toReal := by
    linarith [Probability.PMF.toOuterMeasure_toReal_compl μ₀ {o | ∃ i ∈ S₀, o.accused = some i}]
  obtain ⟨i₀, hstep⟩ := exists_erased_coalition_dp_step hn fc hM hδ
  let S' : Finset (Fin (n + 1)) := Finset.univ.erase i₀.castSucc
  let μ' := fc.experiment S' (pirateOfMechanism M (equivEraseCastSucc i₀))
  have hS'_le : (μ'.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal ≤ ξ_sound :=
    (Probability.PMF.toOuterMeasure_toReal_mono_on_support μ'
      (t := {o | ∃ i ∉ S', o.accused = some i})
      fun _ _ ho => ⟨i₀.castSucc, Finset.notMem_erase _ _, ho⟩).trans
      (hfc.soundness S' (pirateOfMechanism M (equivEraseCastSucc i₀)))
  have hmul :
      (n : ℝ) * (Real.exp ε *
          (μ'.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal + δ.toReal) ≤
        (n : ℝ) * (Real.exp ε * ξ_sound + δ.toReal) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hS'_le (Real.exp_pos ε).le) le_rfl)
      (Nat.cast_nonneg n)
  exact hS₀_ge.trans (hstep.trans hmul)

/-- **[Vadhan2016, Theorem 5.20] (fixed-parameter `(1, 1 / (10 n))`-DP impossibility from
Definition 5.17 security):** if there is a `ξ`-secure fingerprinting code of length `d` for `n + 1`
users (`1 ≤ n`) and `β + ξ < 9 / (10 * (exp 1 * n + 1))`, then no `(1, 1 / (10 n))`-differentially
private mechanism on `({0, 1}^d)^n` answers all `d` attribute means with error `< 1 / 2` except
with probability `β`. -/
theorem not_dp_attributeMeans_of_isSecure {n d : ℕ} (hn : 1 ≤ n) {TK : Type*}
    (fc : FingerprintingCode (n + 1) d TK) {ξ β : ℝ} (hfc : fc.IsSecure ξ)
    (hsmall : β + ξ < 9 / (10 * (Real.exp 1 * (n : ℝ) + 1))) :
    ¬ ∃ M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ),
      DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))) ∧
        ∀ x : Fin n → Fin d → Bool,
          ((M x).toOuterMeasure {a | ∃ j : Fin d,
            1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β := by
  rintro ⟨M, hM, hacc⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htr := fingerprintingCode_dp_tradeoff hn fc hfc hM ENNReal.ofReal_ne_top hacc
  rw [ENNReal.toReal_ofReal (by positivity)] at htr
  have hmul_cancel : (n : ℝ) * (1 / (10 * (n : ℝ))) = 1 / 10 := by
    field_simp [hn_pos.ne']
  have hden_pos : (0 : ℝ) < 10 * (Real.exp 1 * (n : ℝ) + 1) := by positivity
  have hlt := (lt_div_iff₀ hden_pos).mp hsmall
  nlinarith [htr, hmul_cancel, hlt]

/-- **[Vadhan2016, Theorem 5.20] (fixed-parameter `(1, 1 / (10 n))`-DP impossibility from strong
security):** if `fc` is `(ξ_comp, ξ_sound)`-strongly secure for `n + 1` users (`1 ≤ n`) and
`ξ_comp + (exp 1 * n + 1) * ξ_sound < 9 / 10 - β`, then no `(1, 1 / (10 n))`-differentially private
mechanism on `({0, 1}^d)^n` answers all `d` attribute means within error `< 1 / 2` except with
probability `β` (including any constant `β < 9 / 10`). -/
theorem not_dp_attributeMeans_of_isStronglySecure {n d : ℕ} (hn : 1 ≤ n) {TK : Type*}
    (fc : FingerprintingCode (n + 1) d TK) {ξ_comp ξ_sound β : ℝ}
    (hfc : fc.IsStronglySecure ξ_comp ξ_sound)
    (hsmall : ξ_comp + (Real.exp 1 * (n : ℝ) + 1) * ξ_sound < 9 / 10 - β) :
    ¬ ∃ M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ),
      DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))) ∧
        ∀ x : Fin n → Fin d → Bool,
          ((M x).toOuterMeasure {a | ∃ j : Fin d,
            1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β := by
  rintro ⟨M, hM, hacc⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htr :=
    fingerprintingCode_dp_tradeoff_of_stronglySecure hn fc hfc hM ENNReal.ofReal_ne_top hacc
  rw [ENNReal.toReal_ofReal (by positivity)] at htr
  have hmul_cancel : (n : ℝ) * (1 / (10 * (n : ℝ))) = 1 / 10 := by
    field_simp [hn_pos.ne']
  nlinarith [htr, hmul_cancel]

/-- **Asymptotic [Vadhan2016, Theorem 5.20] for strongly secure fingerprinting-code families:**
given any strongly secure fingerprinting-code family `F` (with negligible completeness and
unconditional false-accusation errors) and any constant failure probability `β < 9 / 10`, for all
sufficiently large `n` there is no `(1, 1 / (10 n))`-differentially private mechanism answering all
`d (n + 1)` attribute means within `< 1 / 2` except with probability `β`. -/
theorem eventually_not_dp_attributeMeans_of_stronglySecureFamily {d : ℕ → ℕ} {TK : ℕ → Type*}
    (F : ∀ m, FingerprintingCode m (d m) (TK m))
    (hF : IsStronglySecureFingerprintingFamily F) {β : ℝ} (hβ : β < 9 / 10) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ ∃ M : (Fin n → Fin (d (n + 1)) → Bool) → PMF (Fin (d (n + 1)) → ℝ),
      DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))) ∧
        ∀ x : Fin n → Fin (d (n + 1)) → Bool,
          ((M x).toOuterMeasure {a | ∃ j : Fin (d (n + 1)),
            1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β := by
  obtain ⟨ξ_comp, ξ_sound, hcomp, hsound, hsec⟩ := hF
  have hneg : Cslib.Crypto.Negligible (fun n : ℕ =>
      ξ_comp (n + 1) + (⟨Real.exp 1, by positivity⟩ * (n : ℝ≥0) + 1) * ξ_sound (n + 1)) := by
    negligible
  have hcomb := Cslib.Crypto.negligible_iff_coe.mp hneg 0
  simp only [pow_zero, one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one] at hcomb
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ (ξ_comp (n + 1) : ℝ) +
        (Real.exp 1 * (n : ℝ) + 1) * (ξ_sound (n + 1) : ℝ) < 9 / 10 - β :=
    (Filter.eventually_ge_atTop (1 : ℕ)).and (hcomb.eventually (gt_mem_nhds (by linarith)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  exact ⟨N₀, fun n hn =>
    not_dp_attributeMeans_of_isStronglySecure
      (hN₀ n hn).1 (F (n + 1)) (hsec (n + 1)) (hN₀ n hn).2⟩

/-- **Asymptotic [Vadhan2016, Theorem 5.20] for Definition 5.17 secure fingerprinting-code
families** at exact accuracy (`β = 0`): for all sufficiently large `n`, no `(1, 1 / (10 n))`-DP
mechanism answers all `d (n + 1)` attribute means within `< 1 / 2` with probability `1`. -/
theorem eventually_not_dp_attributeMeans_of_secureFamily {d : ℕ → ℕ} {TK : ℕ → Type*}
    (F : ∀ m, FingerprintingCode m (d m) (TK m))
    (hF : IsSecureFingerprintingFamily F) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ ∃ M : (Fin n → Fin (d (n + 1)) → Bool) → PMF (Fin (d (n + 1)) → ℝ),
      DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))) ∧
        ∀ x : Fin n → Fin (d (n + 1)) → Bool,
          ((M x).toOuterMeasure {a | ∃ j : Fin (d (n + 1)),
            1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ 0 := by
  obtain ⟨ξ, hξ, hsec⟩ := hF
  have hneg : Cslib.Crypto.Negligible (fun n : ℕ =>
      10 * (⟨Real.exp 1, by positivity⟩ * (n : ℝ≥0) + 1) * ξ (n + 1)) := by
    negligible
  have hprod := Cslib.Crypto.negligible_iff_coe.mp hneg 0
  simp only [pow_zero, one_mul, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    NNReal.coe_ofNat] at hprod
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ 10 * (Real.exp 1 * (n : ℝ) + 1) * (ξ (n + 1) : ℝ) < 9 :=
    (Filter.eventually_ge_atTop (1 : ℕ)).and
      (hprod.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 9)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn =>
    not_dp_attributeMeans_of_isSecure (hN₀ n hn).1 (F (n + 1)) (hsec (n + 1)) ?_⟩
  rw [zero_add, lt_div_iff₀ (by positivity)]
  linarith [(hN₀ n hn).2]

/-- **Concrete DP attribute-mean lower bound from Boneh–Shaw + Theorem 5.20**: for every `1 ≤ n`,
block size `b` satisfying `2 (n + 1)² log (8 (n + 1)²) < b`, and failure probability `β ≤ 1 / 3`,
there is no `(1, 1 / (10 n))`-differentially private mechanism on `({0, 1}^{(n + 2) * b})^n`
answering all `(n + 2) * b` attribute means within error `< 1 / 2` with probability at least
`1 - β`. -/
theorem not_dp_attributeMeans_of_bonehShaw {n b : ℕ} (hn : 1 ≤ n)
    (hb_log : 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log (8 * ((n + 1 : ℕ) : ℝ) ^ 2) < (b : ℝ))
    {β : ℝ} (hβ : β ≤ 1 / 3) :
    ¬ ∃ M : (Fin n → Fin ((n + 2) * b) → Bool) → PMF (Fin ((n + 2) * b) → ℝ),
      DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))) ∧
        ∀ x : Fin n → Fin ((n + 2) * b) → Bool,
          ((M x).toOuterMeasure {a | ∃ j : Fin ((n + 2) * b),
            1 / 2 ≤ |a j - oneWayMarginals x j / (n : ℝ)|}).toReal ≤ β := by
  have hm_ge : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
  have hlog_pos : 1 ≤ Real.log (8 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by nlinarith)
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) < (b : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hsec := bonehShawCode_isStronglySecure (n := n + 1) hb1
  refine not_dp_attributeMeans_of_isStronglySecure hn (bonehShawCode (n + 1) b) hsec ?_
  have hexp_lt : Real.exp (-(b : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) <
      (8 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hdiv : Real.log (8 * ((n + 1 : ℕ) : ℝ) ^ 2) <
        (b : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    calc Real.exp (-(b : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))
        = Real.exp (-((b : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))) := by rw [neg_div]
      _ < Real.exp (-Real.log (8 * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
          Real.exp_lt_exp.mpr (neg_lt_neg hdiv)
      _ = (8 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hcoeff : (Real.exp 1 * (n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) ≤
      4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    have hlin : Real.exp 1 * (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) := by nlinarith
    rw [hcast]
    nlinarith
  have hprod_lt :
      (Real.exp 1 * (n : ℝ) + 1) *
        (((n + 1 : ℕ) : ℝ) * Real.exp (-(b : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))) < 1 / 2 := by
    have hpos_c : (0 : ℝ) < (Real.exp 1 * (n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) := by positivity
    calc (Real.exp 1 * (n : ℝ) + 1) *
            (((n + 1 : ℕ) : ℝ) * Real.exp (-(b : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)))
        = ((Real.exp 1 * (n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(b : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by ring
      _ < ((Real.exp 1 * (n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)) *
            (8 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          mul_lt_mul_of_pos_left hexp_lt hpos_c
      _ ≤ (4 * ((n + 1 : ℕ) : ℝ) ^ 2) * (8 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 1 / 2 := by
          have hm_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm_ne]
          norm_num
  linarith

end FingerprintingToDP

/-! ### Non-vacuous concrete witnesses -/

section Witnesses

/-- Falsification witness (completeness / Definition 5.17): for `n = 2` users and `d = 1`,
an always-`none` tracer fails both `IsSecure (1 / 2)` and `IsStronglySecure (1 / 2) 0` against
the strict nonempty coalition `S = {0}`. -/
private example :
    let fc : FingerprintingCode 2 1 Unit :=
      ⟨PMF.pure (fun _ _ => false, ()), fun _ _ => PMF.pure none⟩
    ¬ fc.IsSecure (1 / 2) ∧ ¬ fc.IsStronglySecure (1 / 2) 0 := by
  intro fc
  let S : Finset (Fin 2) := {0}
  let P : (S → Fin 1 → Bool) → PMF (Fin 1 → Bool) := fun _ => PMF.pure (fun _ => false)
  have hexp : fc.experiment S P =
      PMF.pure ⟨fun _ _ => false, fun _ => false, none⟩ := by
    simp only [FingerprintingCode.experiment, fc, P, PMF.pure_bind, PMF.pure_map]
  have hfeas : IsFeasibleCodeword (fun (_ : Fin 2) (_ : Fin 1) => false) S (fun _ => false) :=
    fun _ => ⟨0, Finset.mem_singleton_self 0, rfl⟩
  refine ⟨fun hsec => ?_, fun hstr => ?_⟩
  · have h := hsec S P
    have hmem : (⟨fun _ _ => false, fun _ => false, none⟩ : FingerprintingOutcome 2 1) ∈
        {o | IsFeasibleCodeword o.codebook S o.codeword ∧ ∀ i ∈ S, o.accused ≠ some i} :=
      ⟨hfeas, fun _ _ h => nomatch h⟩
    simp only [hexp, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one] at h
    norm_num at h
  · have h := hstr.completeness S P
    have hmem : (⟨fun _ _ => false, fun _ => false, none⟩ : FingerprintingOutcome 2 1) ∈
        {o | IsFeasibleCodeword o.codebook S o.codeword ∧ o.accused = none} :=
      ⟨hfeas, rfl⟩
    simp only [hexp, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one] at h
    norm_num at h

/-- Falsification witness (soundness / Definition 5.17): for `n = 2` users and `d = 1`,
an always-accusing tracer outputting `some 0` fails both `IsSecure (1 / 2)` and
`IsStronglySecure 0 (1 / 2)` against the strict nonempty coalition `S = {1}` (`0 ∉ S`). -/
private example :
    let fc : FingerprintingCode 2 1 Unit :=
      ⟨PMF.pure (fun _ _ => false, ()), fun _ _ => PMF.pure (some 0)⟩
    ¬ fc.IsSecure (1 / 2) ∧ ¬ fc.IsStronglySecure 0 (1 / 2) := by
  intro fc
  let S : Finset (Fin 2) := {1}
  let P : (S → Fin 1 → Bool) → PMF (Fin 1 → Bool) := fun _ => PMF.pure (fun _ => false)
  have hexp : fc.experiment S P =
      PMF.pure ⟨fun _ _ => false, fun _ => false, some 0⟩ := by
    simp only [FingerprintingCode.experiment, fc, P, PMF.pure_bind, PMF.pure_map]
  have hfeas : IsFeasibleCodeword (fun (_ : Fin 2) (_ : Fin 1) => false) S (fun _ => false) :=
    fun _ => ⟨1, Finset.mem_singleton_self 1, rfl⟩
  have h0not : (0 : Fin 2) ∉ S := by decide
  refine ⟨fun hsec => ?_, fun hstr => ?_⟩
  · have h := hsec S P
    have hmem : (⟨fun _ _ => false, fun _ => false, some 0⟩ : FingerprintingOutcome 2 1) ∈
        {o | IsFeasibleCodeword o.codebook S o.codeword ∧ ∀ i ∈ S, o.accused ≠ some i} :=
      ⟨hfeas, fun _ hi hacc => h0not ((Option.some.inj hacc) ▸ hi)⟩
    simp only [hexp, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one] at h
    norm_num at h
  · have h := hstr.soundness S P
    have hmem : (⟨fun _ _ => false, fun _ => false, some 0⟩ : FingerprintingOutcome 2 1) ∈
        {o | ∃ i ∉ S, o.accused = some i} :=
      ⟨0, h0not, rfl⟩
    simp only [hexp, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one] at h
    norm_num at h

/-- Concrete non-vacuous Boneh–Shaw witness at `n = 2` users (admitting strict nonempty
coalitions such as `S = {0}` where completeness and false-accusation soundness apply
simultaneously) and block size `b = 40` (`d = 120`): `bonehShawCode 2 40` is strongly secure
with `ξ_comp = 0` and `ξ_sound = 2 * exp (-5) < 1 / 50`. -/
private example :
    (bonehShawCode 2 40).IsStronglySecure 0 (2 * Real.exp (-5)) ∧
      2 * Real.exp (-5) < 1 / 50 := by
  have hsec := bonehShawCode_isStronglySecure (n := 2) (b := 40) (by decide)
  have h2 : ((2 : ℕ) : ℝ) * Real.exp (-((40 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) ^ 2)) =
      2 * Real.exp (-5) := by norm_num
  rw [h2] at hsec
  refine ⟨hsec, ?_⟩
  have he2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (100 : ℝ) < Real.exp 5 := by
    have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [hpow]
    have : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
    norm_num at this
    linarith
  have hexp_lt : Real.exp (-5) < 1 / 100 := by
    rw [Real.exp_neg]
    refine (inv_lt_comm₀ (Real.exp_pos 5) (by norm_num : (0 : ℝ) < 1 / 100)).mpr ?_
    norm_num
    linarith
  linarith

/-- Concrete non-vacuous DP lower-bound witness at `n = 2` rows (where `HammingAdjacent` on
`Fin 2 → _ → Bool` is non-universal) and `b = 100` (`d = 400` attributes): no `(1, 1 / 20)`-DP
mechanism answers all `400` attribute means within `< 1 / 2` with failure probability at most
`1 / 3`. -/
private example :
    ¬ ∃ M : (Fin 2 → Fin ((2 + 2) * 100) → Bool) → PMF (Fin ((2 + 2) * 100) → ℝ),
      DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / (10 * ((2 : ℕ) : ℝ)))) ∧
        ∀ x : Fin 2 → Fin ((2 + 2) * 100) → Bool,
          ((M x).toOuterMeasure {a | ∃ j : Fin ((2 + 2) * 100),
            1 / 2 ≤ |a j - oneWayMarginals x j / ((2 : ℕ) : ℝ)|}).toReal ≤ 1 / 3 := by
  refine not_dp_attributeMeans_of_bonehShaw (n := 2) (b := 100) (by decide) ?_ le_rfl
  have hlog72 : Real.log 72 < 7 * Real.log 2 := by
    have hlt : (72 : ℝ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
    calc Real.log 72
        < Real.log ((2 : ℝ) ^ (7 : ℕ)) := Real.log_lt_log (by positivity) hlt
      _ = 7 * Real.log 2 := by
          rw [Real.log_pow]
          norm_num
  have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  norm_num
  linarith

end Witnesses

end Cslib.Privacy
