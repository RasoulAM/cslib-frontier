/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Foundations.Data.Code.LocallyTestable.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import CslibFrontier.Foundations.Data.Code.LinearWeight
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Canonical non-adaptive linear testers and dual-basis query lower bounds

Formalizes the Ben-Sasson-Harsha-Raskhodnikova (BSHR05) structural characterization of testers for
linear codes and the accompanying dual-basis query complexity lower bound
[BenSassonHarshaRaskhodnikova2005, Sections 2-5 and Appendix A], generalized from `GF(2)` to any
finite field `F` (and, for the two-sided to one-sided reduction, to any finite ring).

Proximity predicates (`IsTwoSidedTester`, `IsOneSidedTester`, `CanonicalLinearTester.IsTester`, and
`IsSeparatingDualBasis`) reuse `Cslib.Hamming.IsEpsFar` (`ε < relDistToProperty`, following
[ODonnell2014, Definition 1.29] rather than the non-strict `≥` of
[BenSassonHarshaRaskhodnikova2005, Section 2]).

## Main definitions

* `Cslib.Code.AdaptiveCodeTester`, `IsTwoSidedTester`, `IsOneSidedTester`: adaptive `q`-query
  testers (`PMF (QueryTree ι α Bool q)`) with `acceptProb` / `rejectProb`.
* `Cslib.Code.CanonicalLinearTester`: non-adaptive canonical `q`-query linear tester checking
  `Cslib.Code.punctureLinear` membership, with `toAdaptive` and `LinearCheckTester.toCanonical`.
* `Cslib.Code.AdaptiveCodeTester.toOneSided`, `Cslib.Code.AdaptiveCodeTester.toCanonical`: BSHR05
  Theorem 10 (optimal leaf relabeling + codeword shift) and Theorem 11 (random coset walk).
* `Cslib.Code.IsSeparatingDualBasis`, `Cslib.Code.IsLocalDualBasis`: `ε`-separating and
  `(q, μ)`-local bases for `Cslib.BitString.orthogonal C`.

## Main results

* `Cslib.Code.AdaptiveCodeTester.IsTwoSidedTester.toOneSided`,
  `Cslib.Code.AdaptiveCodeTester.IsOneSidedTester.toCanonical`,
  `Cslib.Code.AdaptiveCodeTester.IsTwoSidedTester.toCanonical`: adaptive two-sided `(ε, μ, q)` ->
  adaptive one-sided `(ε, 2 * μ, q)` -> non-adaptive canonical `(ε, 2 * μ, q)`
  ([BenSassonHarshaRaskhodnikova2005, Theorems 3, 10, 11; Lemmas 19-21]).
* `Cslib.Code.expect_hammingNorm_submodule`, `Cslib.Code.card_single_violation_rejected_div_lt`,
  `Cslib.Code.CanonicalLinearTester.le_queries_of_separating_local_dualBasis_field`,
  `Cslib.Code.CanonicalLinearTester.le_queries_of_separating_local_dualBasis`,
  `Cslib.Code.LinearCheckTester.le_card_queries_of_separating_local_dualBasis`,
  `Cslib.Code.AdaptiveCodeTester.le_queries_of_oneSided_separating_local_dualBasis`,
  `Cslib.Code.AdaptiveCodeTester.le_queries_of_separating_local_dualBasis`: an `ε`-separating
  `(q, μ)`-local dual basis forces `≥ q` queries for canonical / one-sided `(ε, 1 - 2 * μ)`-testers
  (sharply `1 - (|F| / (|F| - 1)) * μ`) and adaptive two-sided `(ε, 1 / 2 - μ)`-testers
  ([BenSassonHarshaRaskhodnikova2005, Theorems 2-3; Section 4]).

## References

* [E. Ben-Sasson, P. Harsha, S. Raskhodnikova, *Some 3CNF Properties Are Hard to
  Test*][BenSassonHarshaRaskhodnikova2005], ECCC TR03-006, Section 2 (p. 3), Section 3 Definition 1
  & Theorems 2-3 (p. 4), Section 4 Claim 7 & Lemmas 6, 8, 9 (pp. 4-6), Section 5 Theorems 10-11
  (p. 6), and Appendix A.1-A.2 Definitions 5-8 & Lemmas 19-21 (pp. 12-16)
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Definition 1.29
* Directly imports `CslibFrontier/Computability/DecisionTree/QueryTree.lean` (Samuel Schlesinger,
  Karn Seth), `CslibFrontier/Foundations/Data/Code/LinearWeight.lean` (Brandon Weeks),
  `CslibFrontier/Foundations/Data/Code/LocallyTestable/Basic.lean` (Samuel Schlesinger),
  `CslibFrontier/Probability/PMF/Bind.lean` (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth,
  Samuel Schlesinger), `CslibFrontier/Probability/PMF/Bool.lean` (Samuel Schlesinger),
  `CslibFrontier/Probability/PMF/Expect.lean` (Samuel Schlesinger, Renfei Zhou),
  `CslibFrontier/Probability/PMF/Map.lean` (Samuel Schlesinger),
  `CslibFrontier/Probability/PMF/RealExpect.lean` (Samuel Schlesinger), and
  `CslibFrontier/Probability/PMF/ToReal.lean` (Samuel Schlesinger).
-/

public section

open Finset
open Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix

namespace Cslib.Code

/-! ### Private helper lemmas -/

section Helpers

private theorem update_agree_insert {ι α : Type*} [DecidableEq ι] {S : Finset ι}
    {a x : ι → α} (ha : ∀ j ∈ S, a j = x j) (q0 : ι) :
    ∀ j ∈ insert q0 S, Function.update a q0 (x q0) j = x j := fun j hj => by
  rcases mem_insert.mp hj with rfl | hj
  · exact Function.update_self j (x j) a
  · by_cases hjq : j = q0
    · subst hjq
      exact Function.update_self j (x j) a
    · rw [Function.update_of_ne hjq]
      exact ha j hj

private theorem map_true_toReal_eq_one_iff {γ : Type*} (p : PMF γ) (f : γ → Bool) :
    ((p.map f) true).toReal = 1 ↔ ∀ x ∈ p.support, f x = true := by
  have h0 : ((p.map f) true).toReal = 1 ↔ (p.map f) false = 0 := by
    rw [toReal_true_eq_one_sub, sub_eq_self, ENNReal.toReal_eq_zero_iff]
    exact ⟨fun h => h.resolve_right (PMF.apply_ne_top _ _), Or.inl⟩
  simpa only [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff, not_exists, not_and,
    Bool.not_eq_false] using h0

end Helpers

/-! ### Section 1: Adaptive code testers and `(ε, μ, q)`-testing predicates (`TR03-006` §2) -/

/-- An **adaptive `q`-query code tester** on words `ι → α`: a probability distribution (`PMF`) over
bounded-depth deterministic adaptive query trees `Cslib.QueryTree ι α Bool q` returning `true` to
accept and `false` to reject [BenSassonHarshaRaskhodnikova2005, Section 2]. -/
structure AdaptiveCodeTester (ι α : Type*) (q : ℕ) where
  /-- Distribution over depth-`q` deterministic adaptive query trees. -/
  dist : PMF (QueryTree ι α Bool q)

namespace AdaptiveCodeTester

variable {ι α : Type*} {q : ℕ}

/-- Acceptance probability of an adaptive code tester on word `w`. -/
noncomputable def acceptProb (T : AdaptiveCodeTester ι α q) (w : ι → α) : ℝ :=
  ((T.dist.map fun t => t.eval w) true).toReal

/-- Rejection probability of an adaptive code tester on word `w`. -/
noncomputable def rejectProb (T : AdaptiveCodeTester ι α q) (w : ι → α) : ℝ :=
  ((T.dist.map fun t => t.eval w) false).toReal

/-- Formula for `AdaptiveCodeTester.acceptProb`. -/
theorem acceptProb_eq (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.acceptProb w = ((T.dist.map fun t => t.eval w) true).toReal := by rfl
/-- Formula for `AdaptiveCodeTester.rejectProb`. -/
theorem rejectProb_eq (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.rejectProb w = ((T.dist.map fun t => t.eval w) false).toReal := by rfl
/-- Acceptance probability is nonnegative. -/
theorem acceptProb_nonneg (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    0 ≤ T.acceptProb w := by exact ENNReal.toReal_nonneg
/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.acceptProb w ≤ 1 := by exact toReal_apply_le_one _ true
/-- Rejection probability is nonnegative. -/
theorem rejectProb_nonneg (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    0 ≤ T.rejectProb w := by exact ENNReal.toReal_nonneg
/-- Rejection probability is at most `1`. -/
theorem rejectProb_le_one (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.rejectProb w ≤ 1 := by exact toReal_apply_le_one _ false

scoped grind_pattern acceptProb_nonneg => T.acceptProb w
scoped grind_pattern acceptProb_le_one => T.acceptProb w
scoped grind_pattern rejectProb_nonneg => T.rejectProb w
scoped grind_pattern rejectProb_le_one => T.rejectProb w

/-- Acceptance and rejection probabilities of an adaptive tester sum to `1`. -/
@[scoped grind =]
theorem acceptProb_add_rejectProb (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.acceptProb w + T.rejectProb w = 1 := by
  exact toReal_true_add_toReal_false (T.dist.map fun t => t.eval w)
/-- Rejection probability equals `1 - acceptProb`. -/
@[scoped grind =]
theorem rejectProb_eq_one_sub_acceptProb (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.rejectProb w = 1 - T.acceptProb w := by
  exact toReal_false_eq_one_sub (T.dist.map fun t => t.eval w)
/-- Acceptance probability equals `1 - rejectProb`. -/
@[scoped grind =]
theorem acceptProb_eq_one_sub_rejectProb (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.acceptProb w = 1 - T.rejectProb w := by
  exact toReal_true_eq_one_sub (T.dist.map fun t => t.eval w)
/-- An adaptive tester accepts `w` with probability `1` iff every supported tree accepts `w`. -/
theorem acceptProb_eq_one_iff (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.acceptProb w = 1 ↔ ∀ t ∈ T.dist.support, t.eval w = true := by
  exact map_true_toReal_eq_one_iff T.dist fun t => t.eval w
/-- An adaptive tester rejects `w` with probability `0` iff every supported tree accepts `w`. -/
theorem rejectProb_eq_zero_iff (T : AdaptiveCodeTester ι α q) (w : ι → α) :
    T.rejectProb w = 0 ↔ ∀ t ∈ T.dist.support, t.eval w = true := by
  rw [rejectProb_eq_one_sub_acceptProb, sub_eq_zero, eq_comm, acceptProb_eq_one_iff]

/-- An adaptive `q`-query tester `T` is a **two-sided `(ε, μ, q)`-tester** for `P : Set (ι → α)`
when `0 ≤ ε`, `0 ≤ μ`, every member of `P` is rejected with probability at most `μ`, and every word
`ε`-far from `P` (`Cslib.Hamming.IsEpsFar`, strict `<`) is accepted with probability at most `μ`
[BenSassonHarshaRaskhodnikova2005, Section 2]. -/
structure IsTwoSidedTester [Fintype ι] [DecidableEq α]
    (T : AdaptiveCodeTester ι α q) (P : Set (ι → α)) (ε μ : ℝ) : Prop where
  /-- Nonnegativity of the proximity parameter `ε`. -/
  eps_nonneg : 0 ≤ ε
  /-- Nonnegativity of the error bound `μ`. -/
  mu_nonneg : 0 ≤ μ
  /-- Two-sided completeness: every member of `P` is rejected with probability at most `μ`. -/
  complete : ∀ w ∈ P, T.rejectProb w ≤ μ
  /-- Soundness: every `ε`-far word is accepted with probability at most `μ`. -/
  sound : ∀ w : ι → α, Cslib.Hamming.IsEpsFar w P ε → T.acceptProb w ≤ μ

/-- An adaptive `q`-query tester `T` is a **one-sided `(ε, μ, q)`-tester** for `P : Set (ι → α)`
when `0 ≤ ε`, `0 ≤ μ`, every member of `P` is accepted with probability `1`, and every word
`ε`-far from `P` (`Cslib.Hamming.IsEpsFar`, strict `<`) is accepted with probability at most `μ`
[BenSassonHarshaRaskhodnikova2005, Section 2]. -/
structure IsOneSidedTester [Fintype ι] [DecidableEq α]
    (T : AdaptiveCodeTester ι α q) (P : Set (ι → α)) (ε μ : ℝ) : Prop where
  /-- Nonnegativity of the proximity parameter `ε`. -/
  eps_nonneg : 0 ≤ ε
  /-- Nonnegativity of the soundness error bound `μ`. -/
  mu_nonneg : 0 ≤ μ
  /-- One-sided completeness: every member of `P` is accepted with probability `1`. -/
  complete : ∀ w ∈ P, T.acceptProb w = 1
  /-- Soundness: every `ε`-far word is accepted with probability at most `μ`. -/
  sound : ∀ w : ι → α, Cslib.Hamming.IsEpsFar w P ε → T.acceptProb w ≤ μ

/-- Every one-sided `(ε, μ, q)`-tester is a two-sided `(ε, μ, q)`-tester. -/
theorem IsOneSidedTester.toIsTwoSidedTester [Fintype ι] [DecidableEq α]
    {T : AdaptiveCodeTester ι α q} {P : Set (ι → α)} {ε μ : ℝ}
    (hT : T.IsOneSidedTester P ε μ) : T.IsTwoSidedTester P ε μ where
  eps_nonneg := hT.eps_nonneg
  mu_nonneg := hT.mu_nonneg
  complete w hw := by
    simpa [T.rejectProb_eq_one_sub_acceptProb, hT.complete w hw] using hT.mu_nonneg
  sound := hT.sound

/-- Every tree in the support of a one-sided tester accepts every member of `P`. -/
theorem IsOneSidedTester.eval_eq_true_of_mem [Fintype ι] [DecidableEq α]
    {T : AdaptiveCodeTester ι α q} {P : Set (ι → α)} {ε μ : ℝ}
    (hT : T.IsOneSidedTester P ε μ) {t : QueryTree ι α Bool q} (ht : t ∈ T.dist.support)
    {w : ι → α} (hw : w ∈ P) : t.eval w = true :=
  (T.acceptProb_eq_one_iff w).mp (hT.complete w hw) t ht

end AdaptiveCodeTester

/-! ### Section 2: Canonical non-adaptive linear testers -/

/-- A **canonical non-adaptive `q`-query linear tester** for `C : Submodule F (ι → F)`: a
distribution (`PMF`) over queried coordinate subsets `Q : Finset ι` of size at most `q`, accepting
`w : ι → F` iff its restriction to `Q` lies in
`Cslib.Code.punctureLinear C (Function.Embedding.subtype (· ∈ Q))`
[BenSassonHarshaRaskhodnikova2005, Sections 3-4]. -/
structure CanonicalLinearTester {ι F : Type*} [Semiring F]
    (C : Submodule F (ι → F)) (q : ℕ) where
  /-- Distribution over queried coordinate subsets of size at most `q`. -/
  dist : PMF {Q : Finset ι // Q.card ≤ q}

namespace CanonicalLinearTester

variable {ι F : Type*} [Semiring F] {C : Submodule F (ι → F)} {q : ℕ}

private noncomputable def checkBool (C : Submodule F (ι → F)) (w : ι → F)
    (Q : {Q : Finset ι // Q.card ≤ q}) : Bool :=
  open scoped Classical in
  decide ((w ∘ Function.Embedding.subtype (· ∈ Q.val)) ∈
    punctureLinear C (Function.Embedding.subtype (· ∈ Q.val)))

/-- Acceptance probability of a canonical non-adaptive linear tester on `w`. -/
noncomputable def acceptProb (L : CanonicalLinearTester C q) (w : ι → F) : ℝ :=
  ((L.dist.map (checkBool C w)) true).toReal

/-- Rejection probability of a canonical non-adaptive linear tester on `w`. -/
noncomputable def rejectProb (L : CanonicalLinearTester C q) (w : ι → F) : ℝ :=
  ((L.dist.map (checkBool C w)) false).toReal

/-- Formula for `CanonicalLinearTester.acceptProb`. -/
theorem acceptProb_eq (L : CanonicalLinearTester C q) (w : ι → F) :
    L.acceptProb w = open scoped Classical in ((L.dist.map fun Q : {Q : Finset ι // Q.card ≤ q} =>
      decide ((w ∘ Function.Embedding.subtype (· ∈ Q.val)) ∈
        punctureLinear C (Function.Embedding.subtype (· ∈ Q.val)))) true).toReal := by rfl
/-- Formula for `CanonicalLinearTester.rejectProb`. -/
theorem rejectProb_eq (L : CanonicalLinearTester C q) (w : ι → F) :
    L.rejectProb w = open scoped Classical in ((L.dist.map fun Q : {Q : Finset ι // Q.card ≤ q} =>
      decide ((w ∘ Function.Embedding.subtype (· ∈ Q.val)) ∈
        punctureLinear C (Function.Embedding.subtype (· ∈ Q.val)))) false).toReal := by rfl
/-- Acceptance probability is nonnegative. -/
theorem acceptProb_nonneg (L : CanonicalLinearTester C q) (w : ι → F) :
    0 ≤ L.acceptProb w := by exact ENNReal.toReal_nonneg
/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one (L : CanonicalLinearTester C q) (w : ι → F) :
    L.acceptProb w ≤ 1 := by exact toReal_apply_le_one _ true
/-- Rejection probability is nonnegative. -/
theorem rejectProb_nonneg (L : CanonicalLinearTester C q) (w : ι → F) :
    0 ≤ L.rejectProb w := by exact ENNReal.toReal_nonneg
/-- Rejection probability is at most `1`. -/
theorem rejectProb_le_one (L : CanonicalLinearTester C q) (w : ι → F) :
    L.rejectProb w ≤ 1 := by exact toReal_apply_le_one _ false

scoped grind_pattern acceptProb_nonneg => L.acceptProb w
scoped grind_pattern acceptProb_le_one => L.acceptProb w
scoped grind_pattern rejectProb_nonneg => L.rejectProb w
scoped grind_pattern rejectProb_le_one => L.rejectProb w

/-- Acceptance and rejection probabilities of a canonical linear tester sum to `1`. -/
@[scoped grind =]
theorem acceptProb_add_rejectProb (L : CanonicalLinearTester C q) (w : ι → F) :
    L.acceptProb w + L.rejectProb w = 1 := by
  exact toReal_true_add_toReal_false (L.dist.map (checkBool C w))
/-- Rejection probability equals `1 - acceptProb`. -/
@[scoped grind =]
theorem rejectProb_eq_one_sub_acceptProb (L : CanonicalLinearTester C q) (w : ι → F) :
    L.rejectProb w = 1 - L.acceptProb w := by
  exact toReal_false_eq_one_sub (L.dist.map (checkBool C w))
/-- Acceptance probability equals `1 - rejectProb`. -/
@[scoped grind =]
theorem acceptProb_eq_one_sub_rejectProb (L : CanonicalLinearTester C q) (w : ι → F) :
    L.acceptProb w = 1 - L.rejectProb w := by
  exact toReal_true_eq_one_sub (L.dist.map (checkBool C w))

/-- **Automatic one-sided completeness**: every canonical linear tester accepts every codeword with
probability `1`. -/
@[simp, scoped grind =]
theorem complete (L : CanonicalLinearTester C q) {c : ι → F} (hc : c ∈ C) :
    L.acceptProb c = 1 := by
  classical
  rw [acceptProb, map_true_toReal_eq_one_iff]
  exact fun _ _ => decide_eq_true (mem_punctureLinear.mpr ⟨c, hc, rfl⟩)

/-- **Codeword-translation invariance** for canonical non-adaptive linear testers. -/
@[scoped grind =]
theorem acceptProb_add_codeword {F : Type*} [Ring F] {C : Submodule F (ι → F)}
    (L : CanonicalLinearTester C q) (w : ι → F) {c : ι → F} (hc : c ∈ C) :
    L.acceptProb (w + c) = L.acceptProb w := by
  classical
  have hcheck : checkBool (q := q) C (w + c) = checkBool (q := q) C w := funext fun Q => by
    simp only [checkBool, mem_punctureLinear_subtype_iff]
    exact decide_eq_decide.mpr
      ⟨fun ⟨g, hg, hgw⟩ => ⟨g - c, C.sub_mem hg hc, fun i hi => by
        simp only [Pi.sub_apply, hgw i hi, Pi.add_apply, add_sub_cancel_right]⟩,
       fun ⟨g, hg, hgw⟩ => ⟨g + c, C.add_mem hg hc, fun i hi => by
        simp only [Pi.add_apply, hgw i hi]⟩⟩
  simp only [acceptProb, hcheck]

/-- A canonical non-adaptive linear tester `L` is an **`(ε, μ, q)`-tester** for `C` when `0 ≤ ε`,
`0 ≤ μ`, and every word `ε`-far from `C` (`Cslib.Hamming.IsEpsFar`) is accepted with probability at
most `μ`. One-sided completeness (`L.complete`) holds automatically. -/
structure IsTester [Fintype ι] [DecidableEq F]
    (L : CanonicalLinearTester C q) (ε μ : ℝ) : Prop where
  /-- Nonnegativity of the proximity parameter `ε`. -/
  eps_nonneg : 0 ≤ ε
  /-- Nonnegativity of the soundness error bound `μ`. -/
  mu_nonneg : 0 ≤ μ
  /-- Soundness: every `ε`-far word is accepted with probability at most `μ`. -/
  sound : ∀ w : ι → F, Cslib.Hamming.IsEpsFar w (C : Set (ι → F)) ε → L.acceptProb w ≤ μ

/-- Raising the proximity or error threshold preserves canonical testability. -/
theorem IsTester.mono [Fintype ι] [DecidableEq F]
    {L : CanonicalLinearTester C q} {ε ε' μ μ' : ℝ}
    (hL : L.IsTester ε μ) (hε : ε ≤ ε') (hμ : μ ≤ μ') : L.IsTester ε' μ' where
  eps_nonneg := hL.eps_nonneg.trans hε
  mu_nonneg := hL.mu_nonneg.trans hμ
  sound w hw :=
    (hL.sound w ((Cslib.Hamming.isEpsFar_iff ..).mpr fun g hg =>
      lt_of_le_of_lt hε ((Cslib.Hamming.isEpsFar_iff ..).mp hw g hg))).trans hμ

private def queryListTree {α : Type*} [DecidableEq ι] (P : (ι → α) → Bool)
    (acc : ι → α) : {k : ℕ} → (l : List ι) → l.length ≤ k → QueryTree ι α Bool k
  | _, [], _ => .ret (P acc)
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, i :: l, h =>
      .query i fun v => queryListTree P (Function.update acc i v) l (Nat.le_of_succ_le_succ h)

private theorem eval_queryListTree {α : Type*} [DecidableEq ι] (P : (ι → α) → Bool)
    (w : ι → α) {k : ℕ} (l : List ι) (hl : l.length ≤ k) (done : Finset ι) (acc : ι → α)
    (hacc : ∀ j ∈ done, acc j = w j)
    (hP : ∀ x : ι → α, (∀ j ∈ done ∪ l.toFinset, x j = w j) → P x = P w) :
    (queryListTree P acc l hl).eval w = P w := by
  induction l generalizing k done acc with
  | nil =>
    cases k <;> exact hP acc fun j hj =>
      hacc j (by simpa only [List.toFinset_nil, union_empty] using hj)
  | cons a l ih =>
    cases k with
    | zero => exact absurd hl (Nat.not_succ_le_zero _)
    | succ k =>
      simp only [queryListTree, QueryTree.eval_query]
      exact ih (Nat.le_of_succ_le_succ hl) (insert a done) (Function.update acc a (w a))
        (update_agree_insert hacc a) fun x hx => hP x fun j hj => hx j (by
          simpa only [List.toFinset_cons, insert_union, union_insert] using hj)

open Classical in
/-- View a canonical non-adaptive linear tester as an `AdaptiveCodeTester` making at most `q`
non-adaptive queries per sample. -/
noncomputable def toAdaptive (L : CanonicalLinearTester C q) : AdaptiveCodeTester ι F q where
  dist := L.dist.map fun Q =>
    queryListTree (fun x => decide (∃ c ∈ C, ∀ i ∈ Q.val, c i = x i)) 0 Q.val.toList
      (Q.val.length_toList.le.trans Q.property)

/-- Embedding a canonical linear tester into `AdaptiveCodeTester` preserves acceptance probability.
-/
@[simp, scoped grind =]
theorem acceptProb_toAdaptive (L : CanonicalLinearTester C q) (w : ι → F) :
    L.toAdaptive.acceptProb w = L.acceptProb w := by
  classical
  have hcomp : ((fun t : QueryTree ι F Bool q => t.eval w) ∘
      fun Q : {Q : Finset ι // Q.card ≤ q} =>
        queryListTree (fun x => decide (∃ c ∈ C, ∀ i ∈ Q.val, c i = x i)) 0 Q.val.toList
          (Q.val.length_toList.le.trans Q.property)) = checkBool C w := by
    funext Q
    simp only [Function.comp_apply]
    rw [eval_queryListTree _ w Q.val.toList _ ∅ 0 (fun _ h => absurd h (notMem_empty _))]
    · simp only [checkBool, mem_punctureLinear_subtype_iff]
    · exact fun x hx => decide_eq_decide.mpr
        ⟨fun ⟨c, hc, hcx⟩ => ⟨c, hc, fun i hi => (hcx i hi).trans (hx i (by simp [hi]))⟩,
         fun ⟨c, hc, hcw⟩ => ⟨c, hc, fun i hi => (hcw i hi).trans (hx i (by simp [hi])).symm⟩⟩
  simp only [AdaptiveCodeTester.acceptProb, toAdaptive, acceptProb, PMF.map_comp]
  exact congrArg (fun f => ((L.dist.map f) true).toReal) hcomp

/-- Embedding a canonical linear tester into `AdaptiveCodeTester` preserves rejection probability.
-/
@[simp, scoped grind =]
theorem rejectProb_toAdaptive (L : CanonicalLinearTester C q) (w : ι → F) :
    L.toAdaptive.rejectProb w = L.rejectProb w := by
  rw [AdaptiveCodeTester.rejectProb_eq_one_sub_acceptProb, acceptProb_toAdaptive,
    rejectProb_eq_one_sub_acceptProb]

/-- Every canonical `(ε, μ, q)`-tester embeds as an adaptive one-sided `(ε, μ, q)`-tester. -/
theorem IsTester.toAdaptive [Fintype ι] [DecidableEq F]
    {L : CanonicalLinearTester C q} {ε μ : ℝ} (hL : L.IsTester ε μ) :
    L.toAdaptive.IsOneSidedTester (C : Set (ι → F)) ε μ where
  eps_nonneg := hL.eps_nonneg
  mu_nonneg := hL.mu_nonneg
  complete _ hw := (acceptProb_toAdaptive L _).trans (L.complete hw)
  sound _ hw := (acceptProb_toAdaptive L _).trans_le (hL.sound _ hw)

end CanonicalLinearTester

open Classical in
/-- Embed a uniform `LinearCheckTester` (from `LocallyTestable.Basic`) with `|Q| ≤ q` into a
`CanonicalLinearTester L.code q` with identical acceptance and rejection probabilities. -/
noncomputable def LinearCheckTester.toCanonical {ι R Q F : Type*}
    [Fintype R] [Nonempty R] [Fintype Q] [Semiring F]
    (L : LinearCheckTester ι R Q F) {q : ℕ} (hq : Fintype.card Q ≤ q) :
    CanonicalLinearTester L.code q where
  dist := (uniformOfFintype R).map fun r =>
    ⟨Finset.univ.image (L.query r), Finset.card_image_le.trans hq⟩

/-- Embedding `LinearCheckTester` into `CanonicalLinearTester` preserves acceptance probability. -/
@[simp, scoped grind =]
theorem LinearCheckTester.acceptProb_toCanonical {ι R Q F : Type*}
    [Fintype R] [Nonempty R] [Fintype Q] [Semiring F]
    (L : LinearCheckTester ι R Q F) {q : ℕ} (hq : Fintype.card Q ≤ q) (w : ι → F) :
    (L.toCanonical hq).acceptProb w = L.toTester.acceptProb w := by
  classical
  have hfn : (CanonicalLinearTester.checkBool (q := q) L.code w ∘ fun r : R =>
      (⟨Finset.univ.image (L.query r), Finset.card_image_le.trans hq⟩ :
        {S : Finset ι // S.card ≤ q})) = fun r => decide (L.toTester.Passes w r) := by
    funext r
    simp only [Function.comp_apply, CanonicalLinearTester.checkBool,
      LinearCheckTester.passes_toTester]
    rw [mem_punctureLinear_subtype_iff, mem_punctureLinear]
    exact decide_eq_decide.mpr
      ⟨fun ⟨c, hc, hcw⟩ => ⟨c, hc, funext fun j =>
        hcw (L.query r j) (mem_image_of_mem _ (mem_univ j))⟩,
       fun ⟨c, hc, hcw⟩ => ⟨c, hc, fun x hx =>
        (mem_image.mp hx).elim fun j hj => hj.2 ▸ congrFun hcw j⟩⟩
  rw [CanonicalLinearTester.acceptProb, LinearCheckTester.toCanonical, PMF.map_comp, hfn,
    uniformOfFintype_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    L.toTester.acceptProb_eq_card_div]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

/-- Embedding `LinearCheckTester` into `CanonicalLinearTester` preserves rejection probability. -/
@[simp, scoped grind =]
theorem LinearCheckTester.rejectProb_toCanonical {ι R Q F : Type*}
    [Fintype R] [Nonempty R] [Fintype Q] [Semiring F]
    (L : LinearCheckTester ι R Q F) {q : ℕ} (hq : Fintype.card Q ≤ q) (w : ι → F) :
    (L.toCanonical hq).rejectProb w = L.toTester.rejectProb w := by
  rw [CanonicalLinearTester.rejectProb_eq_one_sub_acceptProb, acceptProb_toCanonical,
    L.toTester.rejectProb_eq_one_sub_acceptProb]

/-! ### Section 3: BSHR05 Theorem 10 - Adaptive 2-sided to adaptive 1-sided (`TR03-006` §5, §A.1) -/

section Theorem10

variable {ι R M β : Type*}

/-- Shift a query tree by `c : ι → M`: every oracle answer `v` at coordinate `i` is translated to
`v + c i`, simulating `t` on `w + c`. -/
def shiftQueryTree [Add M] (c : ι → M) : {k : ℕ} → QueryTree ι M β k → QueryTree ι M β k
  | _, .ret out => .ret out
  | _, .query i next => .query i fun v => shiftQueryTree c (next (v + c i))

/-- Evaluating `shiftQueryTree c t` on `w` equals evaluating `t` on `w + c`. -/
@[simp, scoped grind =]
theorem eval_shiftQueryTree [Add M] (c : ι → M) {k : ℕ} (t : QueryTree ι M β k) (w : ι → M) :
    (shiftQueryTree c t).eval w = t.eval (w + c) := by
  induction t with
  | ret _ => rfl
  | query i next ih => exact ih (w i + c i)

private noncomputable def makeOneSidedAux [DecidableEq ι] [Semiring R] [AddCommMonoid M]
    [Module R M] (C : Submodule R (ι → M)) (S : Finset ι) (a : ι → M) :
    {k : ℕ} → QueryTree ι M Bool k → QueryTree ι M Bool k
  | _, .ret b =>
      open scoped Classical in
      .ret (b || decide (∃ c ∈ C, ∀ j ∈ S, c j = a j))
  | _, .query i next =>
      .query i fun v => makeOneSidedAux C (insert i S) (Function.update a i v) (next v)

private theorem eval_makeOneSidedAux [DecidableEq ι] [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) {k : ℕ} (t : QueryTree ι M Bool k) (x : ι → M)
    (S : Finset ι) (a : ι → M) (ha : ∀ j ∈ S, a j = x j) :
    (makeOneSidedAux C S a t).eval x = true ↔
      t.eval x = true ∨ ∃ c ∈ C, ∀ j ∈ S ∪ t.queries x, c j = x j := by
  induction t generalizing S a with
  | ret b =>
    simp only [makeOneSidedAux, QueryTree.eval_ret, QueryTree.queries_ret, union_empty,
      Bool.or_eq_true, decide_eq_true_eq]
    exact or_congr_right ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, fun j hj => (h j hj).trans (ha j hj)⟩,
      fun ⟨c, hc, h⟩ => ⟨c, hc, fun j hj => (h j hj).trans (ha j hj).symm⟩⟩
  | query q0 next ih =>
    simp only [makeOneSidedAux, QueryTree.eval_query, QueryTree.queries_query]
    rw [ih (x q0) (insert q0 S) (Function.update a q0 (x q0)) (update_agree_insert ha q0),
      insert_union, ← union_insert]

open Classical in
/-- **Optimal one-sided leaf relabeling** of a query tree `t` for a linear code `C`: relabels every
leaf reachable by some codeword of `C` to `true`
[BenSassonHarshaRaskhodnikova2005, Appendix A.1, Definitions 5-6]. -/
noncomputable def makeOneSidedTree [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) {k : ℕ} (t : QueryTree ι M Bool k) : QueryTree ι M Bool k :=
  makeOneSidedAux C ∅ 0 t

/-- Evaluating `makeOneSidedTree C t` on `x` accepts iff `t` accepts `x` or the queried view of `x`
is consistent with some codeword of `C`. -/
@[scoped grind =]
theorem eval_makeOneSidedTree [DecidableEq ι] [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) {k : ℕ} (t : QueryTree ι M Bool k) (x : ι → M) :
    (makeOneSidedTree C t).eval x = true ↔
      t.eval x = true ∨ ∃ c ∈ C, ∀ j ∈ t.queries x, c j = x j := by
  rw [makeOneSidedTree, @eval_makeOneSidedAux ι R M (Classical.decEq ι) _ _ _ C k t x ∅ 0
    (fun _ h => absurd h (notMem_empty _)), @empty_union ι (Classical.decEq ι)]
  exact or_congr_right (exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => by rw [Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›])

/-- `makeOneSidedTree C t` accepts every codeword of `C`. -/
@[simp, scoped grind =]
theorem eval_makeOneSidedTree_of_mem [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) {k : ℕ} (t : QueryTree ι M Bool k) {c : ι → M} (hc : c ∈ C) :
    (makeOneSidedTree C t).eval c = true := by
  classical
  exact (eval_makeOneSidedTree C t c).mpr (Or.inr ⟨c, hc, fun _ _ => rfl⟩)

private theorem card_relabeled_le_card_reject [Ring R] [AddCommGroup M]
    [Module R M] (C : Submodule R (ι → M)) [Fintype C] {q : ℕ}
    (t : QueryTree ι M Bool q) (w : ι → M) :
    open scoped Classical in
    #{c : C | t.eval (w + c.val) = false ∧
        ∃ g ∈ C, ∀ j ∈ t.queries (w + c.val), g j = (w + c.val) j} ≤
      #{c : C | t.eval c.val = false} := by
  classical
  let Bw : Finset C := univ.filter fun c =>
    t.eval (w + c.val) = false ∧ ∃ g ∈ C, ∀ j ∈ t.queries (w + c.val), g j = (w + c.val) j
  let B0 : Finset C := univ.filter fun c => t.eval c.val = false
  let paths : Finset (List M) := Bw.image fun c => t.path (w + c.val)
  have hB0 : ∑ p ∈ paths, #{c ∈ B0 | t.path c.val = p} ≤ B0.card := by
    rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    exact Finset.card_le_card fun c hc => (mem_filter.mp (mem_biUnion.mp hc).choose_spec.2).1
  refine (Finset.card_eq_sum_card_fiberwise fun c hc => mem_image_of_mem _ hc).le.trans
    ((Finset.sum_le_sum fun p hp => ?_).trans hB0)
  obtain ⟨c₁, hc₁Bw, hp₁⟩ := mem_image.mp hp
  obtain ⟨heval₁, g₀, hg₀, hagree₀⟩ := (mem_filter.mp hc₁Bw).2
  let f : C → C := fun c => ⟨c.val - c₁.val + g₀, C.add_mem (C.sub_mem c.property c₁.property) hg₀⟩
  refine Finset.card_le_card_of_injOn f (fun c hc => ?_)
    (fun _ _ _ _ hab => Subtype.ext (sub_left_inj.mp (add_right_cancel (congrArg Subtype.val hab))))
  have hpath : t.path (w + c.val) = t.path (w + c₁.val) := (mem_filter.mp hc).2.trans hp₁.symm
  have hqeq : ∀ j ∈ t.queries (w + c₁.val), (f c).val j = (w + c₁.val) j := fun j hj => by
    have hcEq : c.val j = c₁.val j := add_left_cancel (t.agree_of_path_eq hpath j hj)
    simp only [f, Pi.add_apply, Pi.sub_apply, hcEq, sub_self, zero_add, hagree₀ j hj]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (t.eval_eq_of_forall_mem_queries hqeq).trans
    heval₁⟩, (t.path_eq_of_forall_mem_queries hqeq).trans hp₁⟩

private theorem uniform_eval_makeOneSidedTree_le [Ring R]
    [AddCommGroup M] [Module R M] (C : Submodule R (ι → M)) [Fintype C] {q : ℕ}
    (t : QueryTree ι M Bool q) (w : ι → M) :
    ((uniformOfFintype C).map (fun c => (makeOneSidedTree C t).eval (w + c.val))) true ≤
      ((uniformOfFintype C).map (fun c => t.eval (w + c.val))) true +
        ((uniformOfFintype C).map (fun c => t.eval c.val)) false := by
  classical
  simp only [uniformOfFintype_map_apply, ← ENNReal.add_div,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  gcongr
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr (le_trans ?_ (Nat.add_le_add_left (card_relabeled_le_card_reject C t w) _))
  refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, eval_makeOneSidedTree] at hc
  simp only [mem_union, mem_filter, mem_univ, true_and]
  cases h : t.eval (w + c.val)
  · exact Or.inr ⟨rfl, hc.resolve_left (by simp [h])⟩
  · exact Or.inl rfl

/-- **BSHR05 Theorem 10 transformation**: given a linear code `C` and an adaptive `q`-query tester
`T`, sample `t ~ T.dist` and a uniformly random codeword `c ∈ C`, relabel every `C`-consistent leaf
of `t` to `true`, and run on the shifted word `w + c`
[BenSassonHarshaRaskhodnikova2005, Section 5, Theorem 10; Appendix A.1]. -/
noncomputable def AdaptiveCodeTester.toOneSided [Ring R] [AddCommGroup M] [Module R M]
    (C : Submodule R (ι → M)) [Finite C] {q : ℕ} (T : AdaptiveCodeTester ι M q) :
    AdaptiveCodeTester ι M q where
  dist :=
    letI : Fintype C := Fintype.ofFinite C
    T.dist.bind fun t =>
      (uniformOfFintype C).map fun c => shiftQueryTree c.val (makeOneSidedTree C t)

/-- `T.toOneSided C` has perfect one-sided completeness on every codeword of `C`. -/
@[simp, scoped grind =]
theorem AdaptiveCodeTester.toOneSided_complete [Ring R] [AddCommGroup M] [Module R M]
    (C : Submodule R (ι → M)) [Finite C] {q : ℕ} (T : AdaptiveCodeTester ι M q) {w : ι → M}
    (hw : w ∈ C) :
    (T.toOneSided C).acceptProb w = 1 := by
  rw [AdaptiveCodeTester.acceptProb_eq_one_iff]
  intro t' ht'
  simp only [toOneSided, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht'
  obtain ⟨t, _, c, _, rfl⟩ := ht'
  exact (eval_shiftQueryTree c.val _ w).trans
    (eval_makeOneSidedTree_of_mem C t (C.add_mem hw c.property))

/-- **BSHR05 Appendix A.1, Lemma 19 (pointwise acceptance bound)**: on every word `w`,
`(T.toOneSided C).acceptProb w ≤ (𝔼 c : C, T.acceptProb (w + c)) + (𝔼 c : C, T.rejectProb c)`. -/
theorem AdaptiveCodeTester.acceptProb_toOneSided_le [Ring R] [AddCommGroup M] [Module R M]
    (C : Submodule R (ι → M)) [Fintype C] {q : ℕ} (T : AdaptiveCodeTester ι M q) (w : ι → M) :
    (T.toOneSided C).acceptProb w ≤
      (𝔼 c : C, T.acceptProb (w + c.val)) + (𝔼 c : C, T.rejectProb c.val) := by
  have hunif : @uniformOfFintype C (Fintype.ofFinite C) inferInstance = uniformOfFintype C :=
    congrArg (@uniformOfFintype C · inferInstance) (Subsingleton.elim _ _)
  have hcomm : ∀ f : QueryTree ι M Bool q → C → Bool,
      (T.dist.bind fun t => (uniformOfFintype C).map fun c => f t c) =
        (uniformOfFintype C).bind fun c => T.dist.map fun t => f t c := fun f => by
    simpa only [PMF.map, Function.comp_def] using
      PMF.bind_comm T.dist (uniformOfFintype C) fun t c => PMF.pure (f t c)
  have hle : ((T.toOneSided C).dist.map fun t => t.eval w) true ≤
      ((uniformOfFintype C).bind fun c => T.dist.map fun t => t.eval (w + c.val)) true +
        ((uniformOfFintype C).bind fun c => T.dist.map fun t => t.eval c.val) false := by
    rw [toOneSided, hunif, PMF.map_bind, ← hcomm (fun t c => t.eval (w + c.val)),
      ← hcomm (fun t c => t.eval c.val), PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun t => ?_
    simp only [PMF.map_comp, Function.comp_def, eval_shiftQueryTree, ← mul_add]
    gcongr
    exact uniform_eval_makeOneSidedTree_le C t w
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    toReal_uniformOfFintype_bind_apply, toReal_uniformOfFintype_bind_apply] at hreal

/-- **BSHR05 Theorem 10**: any adaptive two-sided `(ε, μ, q)`-tester for a linear code `C` over a
finite ring converts via optimal one-sided leaf relabeling and uniform codeword shifting into an
adaptive one-sided `(ε, 2 * μ, q)`-tester
[BenSassonHarshaRaskhodnikova2005, Section 5, Theorem 10; Appendix A.1, Lemma 19]. -/
theorem AdaptiveCodeTester.IsTwoSidedTester.toOneSided [Fintype ι] [Ring R]
    [AddCommGroup M] [Module R M] [Finite M] [DecidableEq M] {C : Submodule R (ι → M)} {q : ℕ}
    {T : AdaptiveCodeTester ι M q} {ε μ : ℝ}
    (hT : T.IsTwoSidedTester (C : Set (ι → M)) ε μ) :
    (T.toOneSided C).IsOneSidedTester (C : Set (ι → M)) ε (2 * μ) where
  eps_nonneg := hT.eps_nonneg
  mu_nonneg := by linarith [hT.mu_nonneg]
  complete _ hw := T.toOneSided_complete C hw
  sound w hw := by
    let : Fintype C := Fintype.ofFinite C
    have h1 : 𝔼 c : C, T.acceptProb (w + c.val) ≤ μ := by
      simpa only [Fintype.expect_const] using Finset.expect_le_expect (s := (univ : Finset C))
        fun c _ => hT.sound (w + c.val) ((isEpsFar_add_of_mem C w c.property ε).mpr hw)
    have h2 : 𝔼 c : C, T.rejectProb c.val ≤ μ := by
      simpa only [Fintype.expect_const] using
        Finset.expect_le_expect (s := (univ : Finset C)) fun c _ => hT.complete c.val c.property
    linarith [T.acceptProb_toOneSided_le C w]

end Theorem10

/-! ### Section 4: BSHR05 Theorems 11 and 3 - Adaptive 1-sided to canonical (`TR03-006` §5, §A.2) -/

section Theorem11

variable {ι F : Type*} [Field F]

private theorem card_insert_add_le [DecidableEq ι] {k q : ℕ} {S : Finset ι} (i : ι)
    (h : S.card + (k + 1) ≤ q) : (insert i S).card + k ≤ q :=
  (Nat.add_le_add_right (Finset.card_insert_le i S) k).trans (by omega)

private noncomputable def walkTreeAux [DecidableEq ι] [Fintype F] (C : Submodule F (ι → F)) :
    {k q : ℕ} → (S : Finset ι) → (c₀ : ι → F) → S.card + k ≤ q →
      QueryTree ι F Bool k → PMF {Q : Finset ι // Q.card ≤ q}
  | _, _, S, _, hle, .ret _ => PMF.pure ⟨S, Nat.le_trans (Nat.le_add_right _ _) hle⟩
  | _, _, S, c₀, hle, .query i next =>
      open scoped Classical in
      if hfree : ∃ u ∈ C, (∀ j ∈ S, u j = 0) ∧ u i ≠ 0 then
        let u₀ := Classical.choose hfree
        (uniformOfFintype F).bind fun v =>
          walkTreeAux C (insert i S) (c₀ + ((v - c₀ i) * (u₀ i)⁻¹) • u₀)
            (card_insert_add_le i hle) (next v)
      else
        walkTreeAux C (insert i S) c₀ (card_insert_add_le i hle) (next (c₀ i))

private theorem subset_of_mem_support_walkTreeAux [DecidableEq ι] [Fintype F]
    (C : Submodule F (ι → F)) :
    ∀ {k q : ℕ} (S : Finset ι) (c₀ : ι → F) (hle : S.card + k ≤ q)
      (t : QueryTree ι F Bool k) {Q : {Q : Finset ι // Q.card ≤ q}},
      Q ∈ (walkTreeAux C S c₀ hle t).support → S ⊆ Q.val
  | _, _, S, _, _, .ret _, _, hQ => by
    simp only [walkTreeAux, PMF.support_pure, Set.mem_singleton_iff] at hQ
    exact hQ ▸ Subset.refl S
  | _, _, S, _, _, .query i _, _, hQ => by
    classical
    simp only [walkTreeAux] at hQ
    split_ifs at hQ with hfree
    · obtain ⟨_, _, hvQ⟩ := (PMF.mem_support_bind_iff ..).mp hQ
      exact (subset_insert i S).trans (subset_of_mem_support_walkTreeAux C _ _ _ _ hvQ)
    · exact (subset_insert i S).trans (subset_of_mem_support_walkTreeAux C _ _ _ _ hQ)

private def shiftedCoset (C : Submodule F (ι → F)) (S : Finset ι) (c₀ w : ι → F) : Set C :=
  {c : C | ∀ j ∈ S, w j + c.val j = c₀ j}

private theorem shiftedCoset_nonempty (C : Submodule F (ι → F)) {S : Finset ι}
    {c₀ w : ι → F} (hc₀ : c₀ ∈ C) (hw : ∃ g ∈ C, ∀ j ∈ S, g j = w j) :
    Nonempty (shiftedCoset C S c₀ w) :=
  let ⟨g, hg, hgw⟩ := hw
  ⟨⟨⟨c₀ - g, C.sub_mem hc₀ hg⟩, fun j hj => by simp only [Pi.sub_apply, hgw j hj, add_sub_cancel]⟩⟩

private theorem add_shift_self {a b u : F} (hu : u ≠ 0) : a + (b - a) * u⁻¹ * u = b := by
  rw [mul_assoc, inv_mul_cancel₀ hu, mul_one, add_sub_cancel]

private def shiftFreeCoset [DecidableEq ι] (C : Submodule F (ι → F))
    (S : Finset ι) (i : ι) {c₀ w u₀ : ι → F} (hu₀ : u₀ ∈ C) (hu₀S : ∀ j ∈ S, u₀ j = 0)
    (hu₀i : u₀ i ≠ 0) (v₁ v₂ : F)
    (c : shiftedCoset C (insert i S) (c₀ + ((v₁ - c₀ i) * (u₀ i)⁻¹) • u₀) w) :
    shiftedCoset C (insert i S) (c₀ + ((v₂ - c₀ i) * (u₀ i)⁻¹) • u₀) w :=
  ⟨⟨c.val.val + ((v₂ - v₁) * (u₀ i)⁻¹) • u₀, C.add_mem c.val.property (C.smul_mem _ hu₀)⟩,
    fun j hj => by
      rcases mem_insert.mp hj with rfl | hj
      · have h1 := c.property j (mem_insert_self j S)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_shift_self hu₀i] at h1 ⊢
        rw [← add_assoc, mul_assoc, inv_mul_cancel₀ hu₀i, mul_one]
        linear_combination h1
      · have hS := c.property j (mem_insert_of_mem hj)
        simp only [Pi.add_apply, Pi.smul_apply, hu₀S j hj, smul_zero, add_zero] at hS ⊢
        exact hS⟩

private noncomputable def freeCosetFiberEquiv [DecidableEq ι] (C : Submodule F (ι → F))
    (S : Finset ι) (i : ι) {c₀ w u₀ : ι → F} (hu₀ : u₀ ∈ C) (hu₀S : ∀ j ∈ S, u₀ j = 0)
    (hu₀i : u₀ i ≠ 0) (v : F) :
    shiftedCoset C (insert i S) (c₀ + ((0 - c₀ i) * (u₀ i)⁻¹) • u₀) w ≃
      shiftedCoset C (insert i S) (c₀ + ((v - c₀ i) * (u₀ i)⁻¹) • u₀) w where
  toFun := shiftFreeCoset C S i hu₀ hu₀S hu₀i 0 v
  invFun := shiftFreeCoset C S i hu₀ hu₀S hu₀i v 0
  left_inv c := Subtype.ext (Subtype.ext (funext fun j => by
    simp only [shiftFreeCoset, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring))
  right_inv c := Subtype.ext (Subtype.ext (funext fun j => by
    simp only [shiftFreeCoset, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring))

private noncomputable def freeCosetProdEquiv [DecidableEq ι] (C : Submodule F (ι → F))
    (S : Finset ι) (i : ι) {c₀ w u₀ : ι → F} (hu₀ : u₀ ∈ C) (hu₀S : ∀ j ∈ S, u₀ j = 0)
    (hu₀i : u₀ i ≠ 0) :
    F × shiftedCoset C (insert i S) (c₀ + ((0 - c₀ i) * (u₀ i)⁻¹) • u₀) w ≃
      shiftedCoset C S c₀ w where
  toFun p := ⟨(freeCosetFiberEquiv C S i hu₀ hu₀S hu₀i p.1 p.2).val, fun j hj => by
    have h := (freeCosetFiberEquiv C S i hu₀ hu₀S hu₀i p.1 p.2).property j (mem_insert_of_mem hj)
    simpa only [Pi.add_apply, Pi.smul_apply, hu₀S j hj, smul_zero, add_zero] using h⟩
  invFun c := (w i + c.val.val i, (freeCosetFiberEquiv C S i hu₀ hu₀S hu₀i (w i + c.val.val i)).symm
    ⟨c.val, fun j hj => by
      rcases mem_insert.mp hj with rfl | hj
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_shift_self hu₀i]
      · simp only [Pi.add_apply, Pi.smul_apply, hu₀S j hj, smul_zero, add_zero, c.property j hj]⟩)
  left_inv p := by
    obtain ⟨v, c⟩ := p
    have hv : w i + (freeCosetFiberEquiv C S i hu₀ hu₀S hu₀i v c).val.val i = v := by
      have h := (freeCosetFiberEquiv C S i hu₀ hu₀S hu₀i v c).property i (mem_insert_self i S)
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_shift_self hu₀i] using h
    refine Prod.ext hv (Subtype.ext (Subtype.ext (funext fun j => ?_)))
    change (c.val.val + ((v - 0) * (u₀ i)⁻¹) • u₀ +
      ((0 - (w i + (freeCosetFiberEquiv C S i hu₀ hu₀S hu₀i v c).val.val i)) * (u₀ i)⁻¹) • u₀) j =
      c.val.val j
    rw [hv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  right_inv c := Subtype.ext (Subtype.ext (funext fun j => by
    simp only [freeCosetFiberEquiv, shiftFreeCoset, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring))

private theorem uniform_shiftedCoset_free_step [DecidableEq ι] [Fintype F]
    (C : Submodule F (ι → F)) [Finite C] (S : Finset ι) (i : ι) {c₀ w u₀ : ι → F}
    (hc₀ : c₀ ∈ C) (hu₀ : u₀ ∈ C) (hu₀S : ∀ j ∈ S, u₀ j = 0) (hu₀i : u₀ i ≠ 0)
    (hw : ∃ g ∈ C, ∀ j ∈ S, g j = w j) (hwi : ∃ g ∈ C, ∀ j ∈ insert i S, g j = w j) :
    let c_v : F → ι → F := fun v => c₀ + ((v - c₀ i) * (u₀ i)⁻¹) • u₀
    letI : Fintype (shiftedCoset C S c₀ w) := Fintype.ofFinite _
    letI : Nonempty (shiftedCoset C S c₀ w) := shiftedCoset_nonempty C hc₀ hw
    letI : ∀ v : F, Fintype (shiftedCoset C (insert i S) (c_v v) w) := fun _ => Fintype.ofFinite _
    letI : ∀ v : F, Nonempty (shiftedCoset C (insert i S) (c_v v) w) := fun _ =>
      shiftedCoset_nonempty C (C.add_mem hc₀ (C.smul_mem _ hu₀)) hwi
    (uniformOfFintype (shiftedCoset C S c₀ w)).map Subtype.val =
      (uniformOfFintype F).bind fun v =>
        (uniformOfFintype (shiftedCoset C (insert i S) (c_v v) w)).map Subtype.val := by
  let e := freeCosetProdEquiv C S i (c₀ := c₀) (w := w) hu₀ hu₀S hu₀i
  let f := freeCosetFiberEquiv C S i (c₀ := c₀) (w := w) hu₀ hu₀S hu₀i
  let : Fintype (shiftedCoset C S c₀ w) := Fintype.ofFinite _
  let : Nonempty (shiftedCoset C S c₀ w) := shiftedCoset_nonempty C hc₀ hw
  let : ∀ v : F, Fintype (shiftedCoset C (insert i S) (c₀ + ((v - c₀ i) * (u₀ i)⁻¹) • u₀) w) :=
    fun _ => Fintype.ofFinite _
  let : ∀ v : F, Nonempty (shiftedCoset C (insert i S) (c₀ + ((v - c₀ i) * (u₀ i)⁻¹) • u₀) w) :=
    fun _ => shiftedCoset_nonempty C (C.add_mem hc₀ (C.smul_mem _ hu₀)) hwi
  dsimp only
  rw [← uniformOfFintype_map_equiv e, PMF.map_comp, ← uniformOfFintype_prod, PMF.map_bind]
  refine congrArg (PMF.bind (uniformOfFintype F)) (funext fun v => ?_)
  rw [← uniformOfFintype_map_equiv (f v), PMF.map_comp, PMF.map_comp]
  rfl

private theorem shiftedCoset_insert_iff_of_forced [DecidableEq ι] (C : Submodule F (ι → F))
    {S : Finset ι} {i : ι} {c₀ w : ι → F} (hc₀ : c₀ ∈ C)
    (hforced : ∀ u ∈ C, (∀ j ∈ S, u j = 0) → u i = 0)
    (hwi : ∃ g ∈ C, ∀ j ∈ insert i S, g j = w j) (c : C) :
    c ∈ shiftedCoset C (insert i S) c₀ w ↔ c ∈ shiftedCoset C S c₀ w := by
  refine ⟨fun h j hj => h j (mem_insert_of_mem hj), fun hS j hj => ?_⟩
  rcases mem_insert.mp hj with rfl | hj
  · obtain ⟨g', hg', hgw'⟩ := hwi
    have hu := hforced (c₀ - g' - c.val) (C.sub_mem (C.sub_mem hc₀ hg') c.property) fun k hk => by
      simp only [Pi.sub_apply, hgw' k (mem_insert_of_mem hk)]
      linear_combination -(hS k hk)
    simp only [Pi.sub_apply, hgw' j (mem_insert_self j S)] at hu
    linear_combination -hu
  · exact hS j hj

private theorem walkTreeAux_accept_le [DecidableEq ι] [Fintype F]
    (C : Submodule F (ι → F)) [Finite C] :
    ∀ {k q : ℕ} (S : Finset ι) (c₀ : ι → F) (hc₀ : c₀ ∈ C) (hle : S.card + k ≤ q)
      (t : QueryTree ι F Bool k)
      (_h1 : ∀ c ∈ C, (∀ j ∈ S, c j = c₀ j) → t.eval c = true)
      (w : ι → F) (hw : ∃ g ∈ C, ∀ j ∈ S, g j = w j),
      letI : Fintype (shiftedCoset C S c₀ w) := Fintype.ofFinite _
      letI : Nonempty (shiftedCoset C S c₀ w) := shiftedCoset_nonempty C hc₀ hw
      ((walkTreeAux C S c₀ hle t).map (CanonicalLinearTester.checkBool C w)) true ≤
        ((uniformOfFintype (shiftedCoset C S c₀ w)).map fun c => t.eval (w + c.val.val)) true
  | _, _, S, c₀, hc₀, _, .ret b, h1, w, hw => by
    obtain rfl : b = true := h1 c₀ hc₀ fun _ _ => rfl
    let : Fintype (shiftedCoset C S c₀ w) := Fintype.ofFinite _
    let : Nonempty (shiftedCoset C S c₀ w) := shiftedCoset_nonempty C hc₀ hw
    change _ ≤ ((uniformOfFintype (shiftedCoset C S c₀ w)).map (Function.const _ true)) true
    rw [PMF.map_const, PMF.pure_apply_self]
    exact PMF.coe_le_one _ true
  | _, _, S, c₀, hc₀, hle, .query i next, h1, w, hw => by
    let : Fintype (shiftedCoset C S c₀ w) := Fintype.ofFinite _
    let : Nonempty (shiftedCoset C S c₀ w) := shiftedCoset_nonempty C hc₀ hw
    simp only [walkTreeAux]
    split_ifs with hfree
    · let u₀ := Classical.choose hfree
      have hspec : u₀ ∈ C ∧ (∀ j ∈ S, u₀ j = 0) ∧ u₀ i ≠ 0 := Classical.choose_spec hfree
      obtain ⟨hu₀, hu₀S, hu₀i⟩ := hspec
      let c_v : F → ι → F := fun v => c₀ + ((v - c₀ i) * (u₀ i)⁻¹) • u₀
      have hcv_i : ∀ v, c_v v i = v := fun v => by
        simp only [c_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_shift_self hu₀i]
      have hwi : ∃ g ∈ C, ∀ j ∈ insert i S, g j = w j := by
        obtain ⟨g, hg, hgw⟩ := hw
        refine ⟨g + ((w i - g i) * (u₀ i)⁻¹) • u₀, C.add_mem hg (C.smul_mem _ hu₀), fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl | hj
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_shift_self hu₀i]
        · simp only [Pi.add_apply, Pi.smul_apply, hu₀S j hj, smul_zero, add_zero, hgw j hj]
      have havg := congrArg (PMF.map fun c : C => (QueryTree.query i next).eval (w + c.val))
        (uniform_shiftedCoset_free_step C S i hc₀ hu₀ hu₀S hu₀i hw hwi)
      simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at havg
      rw [PMF.map_bind, havg]
      refine bind_apply_mono_on_support _ true fun v _ =>
        (walkTreeAux_accept_le C (insert i S) (c_v v) (C.add_mem hc₀ (C.smul_mem _ hu₀))
          (card_insert_add_le i hle) (next v) (fun c hc hce => by
            simpa only [QueryTree.eval_query, hce i (mem_insert_self i S), hcv_i v] using
              h1 c hc fun j hj => by
                simpa only [c_v, Pi.add_apply, Pi.smul_apply, hu₀S j hj, smul_zero, add_zero] using
                  hce j (mem_insert_of_mem hj)) w hwi).trans_eq
          (congrArg (fun p : PMF Bool => p true) (map_congr_on_support _ _ _ fun c _ => by
            simp only [QueryTree.eval_query, Pi.add_apply, c.property i (mem_insert_self i S),
              hcv_i v]))
    · by_cases hwi : ∃ g ∈ C, ∀ j ∈ insert i S, g j = w j
      · let : Fintype (shiftedCoset C (insert i S) c₀ w) := Fintype.ofFinite _
        let : Nonempty (shiftedCoset C (insert i S) c₀ w) := shiftedCoset_nonempty C hc₀ hwi
        let e := Equiv.subtypeEquivRight (shiftedCoset_insert_iff_of_forced C hc₀
          (fun u hu huS => by_contra fun hne => hfree ⟨u, hu, huS, hne⟩) hwi)
        refine (walkTreeAux_accept_le C (insert i S) c₀ hc₀ (card_insert_add_le i hle)
          (next (c₀ i)) (fun c hc hce => by
            simpa only [QueryTree.eval_query, hce i (mem_insert_self i S)] using
              h1 c hc fun j hj => hce j (mem_insert_of_mem hj)) w hwi).trans_eq
          (congrArg (fun p : PMF Bool => p true) ?_)
        rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
        exact map_congr_on_support _ _ _ fun c _ => by
          simp only [Function.comp_apply, e, Equiv.subtypeEquivRight_apply_coe,
            QueryTree.eval_query, Pi.add_apply, c.property i (mem_insert_self i S)]
      · refine le_of_eq_of_le ?_ zero_le
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨Q, hQs, hQt⟩
        obtain ⟨g, hg, hgw⟩ := (mem_punctureLinear_subtype_iff ..).mp
          (@of_decide_eq_true _ (Classical.propDecidable _) hQt)
        exact hwi ⟨g, hg, fun j hj => hgw j (subset_of_mem_support_walkTreeAux C _ _ _ _ hQs hj)⟩

open Classical in
/-- **BSHR05 Theorem 11 transformation**: given a linear code `C` over a finite field `F` and an
adaptive `q`-query tester `T`, sample `t ~ T.dist` and run the random root-to-leaf walk on `t`
choosing uniform field symbols at free query nodes and the unique dual-forced symbol at constraint
nodes, returning the queried subset of size at most `q`
[BenSassonHarshaRaskhodnikova2005, Section 5, Theorem 11; Appendix A.2]. -/
noncomputable def AdaptiveCodeTester.toCanonical [Finite F] (C : Submodule F (ι → F)) {q : ℕ}
    (T : AdaptiveCodeTester ι F q) : CanonicalLinearTester C q where
  dist :=
    letI : Fintype F := Fintype.ofFinite F
    T.dist.bind fun t => walkTreeAux C ∅ 0 (by simp) t

/-- **BSHR05 Appendix A.2, Lemmas 20-21 (pointwise acceptance bound)**: if `T` has one-sided
completeness on `C`, then for every word `w`,
`(T.toCanonical C).acceptProb w ≤ 𝔼 c : C, T.acceptProb (w + c)`. -/
theorem AdaptiveCodeTester.acceptProb_toCanonical_le [Finite F]
    (C : Submodule F (ι → F)) [Fintype C] {q : ℕ} (T : AdaptiveCodeTester ι F q)
    (h1 : ∀ c ∈ C, T.acceptProb c = 1) (w : ι → F) :
    (T.toCanonical C).acceptProb w ≤ 𝔼 c : C, T.acceptProb (w + c.val) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hle : ((T.toCanonical C).dist.map (CanonicalLinearTester.checkBool C w)) true ≤
      ((uniformOfFintype C).bind fun c => T.dist.map fun t => t.eval (w + c.val)) true := by
    have hcomm : (T.dist.bind fun t => (uniformOfFintype C).map fun c => t.eval (w + c.val)) =
        (uniformOfFintype C).bind fun c => T.dist.map fun t => t.eval (w + c.val) := by
      simpa only [PMF.map, Function.comp_def] using
        PMF.bind_comm T.dist (uniformOfFintype C) fun t c => PMF.pure (t.eval (w + c.val))
    rw [toCanonical, PMF.map_bind, ← hcomm]
    refine bind_apply_mono_on_support T.dist true fun t ht => ?_
    have h0 : ∃ g ∈ C, ∀ j ∈ (∅ : Finset ι), g j = w j :=
      ⟨0, C.zero_mem, fun _ h => absurd h (notMem_empty _)⟩
    let : Fintype (shiftedCoset C ∅ 0 w) := Fintype.ofFinite _
    let : Nonempty (shiftedCoset C ∅ 0 w) := shiftedCoset_nonempty C C.zero_mem h0
    let e : shiftedCoset C ∅ 0 w ≃ C :=
      Equiv.subtypeUnivEquiv fun _ _ h => absurd h (notMem_empty _)
    refine (walkTreeAux_accept_le C ∅ 0 C.zero_mem (by rw [card_empty, zero_add]) t
      (fun c hc _ => (T.acceptProb_eq_one_iff c).mp (h1 c hc) t ht) w h0).trans_eq
      (congrArg (fun p : PMF Bool => p true) ?_)
    rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
    rfl
  simpa only [CanonicalLinearTester.acceptProb, AdaptiveCodeTester.acceptProb,
    toReal_uniformOfFintype_bind_apply] using ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

/-- **BSHR05 Theorem 11**: any adaptive one-sided `(ε, μ, q)`-tester for a linear code `C` over a
finite field `F` converts into a non-adaptive one-sided canonical `(ε, μ, q)`-tester for `C`
[BenSassonHarshaRaskhodnikova2005, Section 5, Theorem 11; Appendix A.2, Lemmas 20-21]. -/
theorem AdaptiveCodeTester.IsOneSidedTester.toCanonical [Fintype ι] [Finite F] [DecidableEq F]
    {C : Submodule F (ι → F)} {q : ℕ} {T : AdaptiveCodeTester ι F q} {ε μ : ℝ}
    (hT : T.IsOneSidedTester (C : Set (ι → F)) ε μ) :
    (T.toCanonical C).IsTester ε μ where
  eps_nonneg := hT.eps_nonneg
  mu_nonneg := hT.mu_nonneg
  sound w hw := by
    let : Fintype C := Fintype.ofFinite C
    exact (T.acceptProb_toCanonical_le C hT.complete w).trans <| by
      simpa only [Fintype.expect_const] using Finset.expect_le_expect (s := (univ : Finset C))
        fun c _ => hT.sound (w + c.val) ((isEpsFar_add_of_mem C w c.property ε).mpr hw)

/-- **BSHR05 Theorem 3**: any adaptive two-sided `(ε, μ, q)`-tester for a linear code `C` over a
finite field `F` converts into a non-adaptive one-sided canonical `(ε, 2 * μ, q)`-tester for `C`
[BenSassonHarshaRaskhodnikova2005, Section 3, Theorem 3]. -/
theorem AdaptiveCodeTester.IsTwoSidedTester.toCanonical [Fintype ι] [Finite F] [DecidableEq F]
    {C : Submodule F (ι → F)} {q : ℕ} {T : AdaptiveCodeTester ι F q} {ε μ : ℝ}
    (hT : T.IsTwoSidedTester (C : Set (ι → F)) ε μ) :
    ((T.toOneSided C).toCanonical C).IsTester ε (2 * μ) :=
  (AdaptiveCodeTester.IsTwoSidedTester.toOneSided hT).toCanonical

end Theorem11

/-! ### Section 5: BSHR05 Definition 1 & Theorem 2 - Separating local dual-basis lower bounds -/

section DualBasisLowerBound

variable {ι κ F : Type*} [Fintype ι] [Field F]

/-- A basis `b` for the dual code `Cslib.BitString.orthogonal C` is **`ε`-separating** when every
word `w` violating exactly one basis constraint (`w ⬝ᵥ b i ≠ 0` for a unique `i : κ`) is `ε`-far
from `C` (`Cslib.Hamming.IsEpsFar w (C : Set (ι → F)) ε`, using strict `<`)
[BenSassonHarshaRaskhodnikova2005, Section 3, Definition 1]. -/
def IsSeparatingDualBasis [DecidableEq F] (C : Submodule F (ι → F))
    (b : Module.Basis κ F (Cslib.BitString.orthogonal C)) (ε : ℝ) : Prop :=
  ∀ (w : ι → F) (i : κ), w ⬝ᵥ (b i).val ≠ 0 → (∀ j : κ, j ≠ i → w ⬝ᵥ (b j).val = 0) →
    Cslib.Hamming.IsEpsFar w (C : Set (ι → F)) ε

/-- Unfolding characterization of `IsSeparatingDualBasis`. -/
theorem isSeparatingDualBasis_iff [DecidableEq F] (C : Submodule F (ι → F))
    (b : Module.Basis κ F (Cslib.BitString.orthogonal C)) (ε : ℝ) :
    IsSeparatingDualBasis C b ε ↔
      ∀ (w : ι → F) (i : κ), w ⬝ᵥ (b i).val ≠ 0 → (∀ j : κ, j ≠ i → w ⬝ᵥ (b j).val = 0) →
        Cslib.Hamming.IsEpsFar w (C : Set (ι → F)) ε := by rfl

/-- `IsSeparatingDualBasis C b ε` is equivalent to every single-constraint-violating word having
relative Hamming weight strictly greater than `ε`. -/
theorem isSeparatingDualBasis_iff_lt_hammingNorm_div [DecidableEq F] (C : Submodule F (ι → F))
    (b : Module.Basis κ F (Cslib.BitString.orthogonal C)) (ε : ℝ) :
    IsSeparatingDualBasis C b ε ↔
      ∀ (w : ι → F) (i : κ), w ⬝ᵥ (b i).val ≠ 0 → (∀ j : κ, j ≠ i → w ⬝ᵥ (b j).val = 0) →
        ε < (hammingNorm w : ℝ) / Fintype.card ι := by
  refine ⟨fun h w i hi hother => by
    simpa only [Cslib.Hamming.relDist_eq, hammingDist_zero_right] using
      (Cslib.Hamming.isEpsFar_iff ..).mp (h w i hi hother) 0 C.zero_mem,
    fun h w i hi hother => (Cslib.Hamming.isEpsFar_iff ..).mpr fun c hc => ?_⟩
  have hc_dot : ∀ j : κ, c ⬝ᵥ (b j).val = 0 := fun j =>
    Cslib.BitString.mem_orthogonal.mp (b j).property c hc
  rw [Cslib.Hamming.relDist_eq, hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]
  exact h (w - c) i (by simpa only [sub_dotProduct, hc_dot i, sub_zero] using hi)
    fun j hj => by simp only [sub_dotProduct, hc_dot j, hother j hj, sub_self]

/-- A basis `b` for the dual code `Cslib.BitString.orthogonal C` is **`(q, μ)`-local** when every
dual vector formed from at least a `μ`-fraction of basis vectors (`μ * |κ| ≤ |(b.repr v).support|`)
has Hamming weight at least `q` [BenSassonHarshaRaskhodnikova2005, Section 3, Definition 1]. -/
def IsLocalDualBasis [Fintype κ] [DecidableEq F] (C : Submodule F (ι → F))
    (b : Module.Basis κ F (Cslib.BitString.orthogonal C)) (q : ℕ) (μ : ℝ) : Prop :=
  ∀ v : Cslib.BitString.orthogonal C,
    μ * Fintype.card κ ≤ ((b.repr v).support.card : ℝ) → q ≤ hammingNorm v.val

/-- Unfolding characterization of `IsLocalDualBasis`. -/
theorem isLocalDualBasis_iff [Fintype κ] [DecidableEq F] (C : Submodule F (ι → F))
    (b : Module.Basis κ F (Cslib.BitString.orthogonal C)) (q : ℕ) (μ : ℝ) :
    IsLocalDualBasis C b q μ ↔
      ∀ v : Cslib.BitString.orthogonal C,
        μ * Fintype.card κ ≤ ((b.repr v).support.card : ℝ) → q ≤ hammingNorm v.val := by rfl

/-- Contrapositive of `IsLocalDualBasis`: every dual codeword of Hamming weight strictly less than
`q` uses strictly fewer than `μ * |κ|` basis vectors. -/
theorem IsLocalDualBasis.card_support_repr_lt [Fintype κ] [DecidableEq F] {C : Submodule F (ι → F)}
    {b : Module.Basis κ F (Cslib.BitString.orthogonal C)} {q : ℕ} {μ : ℝ}
    (hb : IsLocalDualBasis C b q μ) {v : Cslib.BitString.orthogonal C}
    (hv : hammingNorm v.val < q) :
    ((b.repr v).support.card : ℝ) < μ * Fintype.card κ :=
  lt_of_not_ge fun hle => not_le_of_gt hv (hb v hle)

private theorem dual_val_eq_sum_repr [Fintype κ] {C : Submodule F (ι → F)}
    (b : Module.Basis κ F (Cslib.BitString.orthogonal C)) (v : Cslib.BitString.orthogonal C) :
    v.val = ∑ j : κ, b.repr v j • (b j).val := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _),
    Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b.sum_repr v).symm

/-- For any basis `b` of `orthogonal C` and any basis index `i : κ`, there exists a word `w : ι → F`
violating constraint `b i` (`w ⬝ᵥ b i = 1`) and satisfying all other basis constraints. -/
theorem exists_single_dualBasis_violation (C : Submodule F (ι → F))
    (b : Module.Basis κ F (Cslib.BitString.orthogonal C)) (i : κ) :
    ∃ w : ι → F, w ⬝ᵥ (b i).val = 1 ∧ ∀ j : κ, j ≠ i → w ⬝ᵥ (b j).val = 0 := by
  classical
  have : Finite κ := Module.Finite.finite_basis b
  let : Fintype κ := Fintype.ofFinite κ
  let M : (ι → F) →ₗ[F] (κ → F) :=
    { toFun := fun w j => w ⬝ᵥ (b j).val
      map_add' := fun x y => funext fun j => add_dotProduct x y (b j).val
      map_smul' := fun a x => funext fun j => smul_dotProduct a x (b j).val }
  have hker : LinearMap.ker M = C := by
    ext w
    rw [LinearMap.mem_ker, ← Cslib.BitString.orthogonal_orthogonal C,
      Cslib.BitString.mem_orthogonal]
    refine ⟨fun h v hv => ?_, fun h => funext fun j => by
      simpa only [M, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, dotProduct_comm] using
        h (b j).val (b j).property⟩
    rw [show v = (⟨v, hv⟩ : Cslib.BitString.orthogonal C).val from rfl, dual_val_eq_sum_repr b,
      sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm,
        show w ⬝ᵥ (b j).val = M w j from rfl, congrFun h j, Pi.zero_apply, mul_zero]
  have hrank : Module.finrank F (LinearMap.range M) = Module.finrank F (κ → F) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker M
    have horth := Cslib.BitString.finrank_orthogonal_add_finrank C
    have hdim := Module.finrank_eq_card_basis b
    rw [hker, Module.finrank_fintype_fun_eq_card] at hrk
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp
    (Submodule.eq_top_of_finrank_eq hrank ▸ Submodule.mem_top :
      (Pi.single i (1 : F) : κ → F) ∈ LinearMap.range M)
  exact ⟨w, by simpa [M] using congrFun hw i, fun j hj => by simpa [M, hj] using congrFun hw j⟩

/-- **Subspace support averaging identity**: the average Hamming weight of a uniformly random
vector in a linear subspace `W ≤ (κ → F)` over a finite field `F` equals
`((|F| - 1) / |F|) * |{i : κ | ∃ u ∈ W, u i ≠ 0}|`
[BenSassonHarshaRaskhodnikova2005, Section 4, Lemma 9]. -/
theorem expect_hammingNorm_submodule [Fintype κ] [Fintype F] [DecidableEq F]
    (W : Submodule F (κ → F)) [Fintype W] :
    open scoped Classical in
    𝔼 u : W, (hammingNorm u.val : ℝ) =
      ((Fintype.card F - 1 : ℝ) / Fintype.card F) * (#{i : κ | ∃ u ∈ W, u i ≠ 0} : ℝ) := by
  classical
  set S : Finset κ := univ.filter fun i : κ => ∃ u ∈ W, u i ≠ 0
  let emb : {i : κ // i ∈ S} ↪ κ := Function.Embedding.subtype (· ∈ S)
  let W' : Submodule F ({i : κ // i ∈ S} → F) := punctureLinear W emb
  let : Fintype W' := Fintype.ofFinite W'
  have hvanish : ∀ u ∈ W, ∀ i : κ, i ∉ S → u i = 0 := fun u hu i hi =>
    by_contra fun hne => hi (mem_filter.mpr ⟨mem_univ i, u, hu, hne⟩)
  have hext : ∀ u : W, extend emb (u.val ∘ emb) = u.val := fun u => funext fun i => by
    by_cases hi : i ∈ S
    · exact extend_emb emb (u.val ∘ emb) ⟨i, hi⟩
    · exact (extend_of_notMem emb _ fun j h => hi ((show j.val = i from h) ▸ j.property)).trans
        (hvanish u.val u.property i hi).symm
  let res : W → W' := fun u => ⟨u.val ∘ emb, mem_punctureLinear.mpr ⟨u.val, u.property, rfl⟩⟩
  let e : W ≃ W' := Equiv.ofBijective res
    ⟨fun u v huv => Subtype.ext <| by
      rw [← hext u, ← hext v]
      exact congrArg (extend emb) (congrArg Subtype.val huv),
     fun y =>
      let ⟨u, hu, huy⟩ := mem_punctureLinear.mp y.property
      ⟨⟨u, hu⟩, Subtype.ext huy⟩⟩
  have hfull : ∀ i : {i : κ // i ∈ S}, ∃ c : W', c.val i ≠ 0 := fun ⟨i, hi⟩ =>
    let ⟨u, hu, hui⟩ := (mem_filter.mp hi).2
    ⟨⟨u ∘ emb, mem_punctureLinear.mpr ⟨u, hu, rfl⟩⟩, hui⟩
  have hmom := card_mul_sum_hammingNorm_of_fullSupport W' hfull
  have hsum : ∑ u : W, hammingNorm u.val = ∑ c : W', hammingNorm c.val :=
    Fintype.sum_equiv e _ _ fun u =>
      (congrArg hammingNorm (hext u).symm).trans (hammingNorm_extend emb (u.val ∘ emb))
  rw [← hsum, Fintype.card_congr e.symm, Fintype.card_coe] at hmom
  have hmomR : (Fintype.card F : ℝ) * ∑ u : W, (hammingNorm u.val : ℝ) =
      (S.card : ℝ) * (Fintype.card F - 1 : ℝ) * Fintype.card W := by
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] using
      congrArg (Nat.cast (R := ℝ)) hmom
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hW : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, div_eq_div_iff hW hF]
  linarith

/-- **BSHR05 Section 4, Lemma 9**: given a `(q, μ)`-local basis `b` of `C⊥` and single-constraint
violating words `w i`, any coordinate set `Q` of size strictly less than `q` rejects strictly fewer
than `(|F| / (|F| - 1)) * μ` fraction of the `w i` under canonical linear checking
[BenSassonHarshaRaskhodnikova2005, Section 4, Lemma 9]. -/
theorem card_single_violation_rejected_div_lt [Fintype κ] [Fintype F] [DecidableEq F]
    {C : Submodule F (ι → F)} {b : Module.Basis κ F (Cslib.BitString.orthogonal C)}
    {q : ℕ} {μ : ℝ} (hb : IsLocalDualBasis C b q μ)
    (w : κ → ι → F) (hw : ∀ i : κ, w i ⬝ᵥ (b i).val ≠ 0 ∧ ∀ j : κ, j ≠ i → w i ⬝ᵥ (b j).val = 0)
    (Q : Finset ι) (hQ : Q.card < q) :
    open scoped Classical in
    (#{i : κ | (w i ∘ Function.Embedding.subtype (· ∈ Q)) ∉
        punctureLinear C (Function.Embedding.subtype (· ∈ Q))} : ℝ) / Fintype.card κ <
      ((Fintype.card F : ℝ) / (Fintype.card F - 1 : ℝ)) * μ := by
  classical
  have hzero_lt : (0 : ℝ) < μ * Fintype.card κ := by
    simpa using hb.card_support_repr_lt (v := 0) (by simpa using Nat.zero_lt_of_lt hQ)
  have hκ_pos : (0 : ℝ) < Fintype.card κ := by
    by_contra hle
    have h0 : Fintype.card κ = 0 := by
      exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    simp [h0] at hzero_lt
  have hF2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hF1_pos : (0 : ℝ) < Fintype.card F - 1 := by linarith
  have hF_pos : (0 : ℝ) < Fintype.card F := by linarith
  let VQ : Submodule F (Cslib.BitString.orthogonal C) :=
    { carrier := {v | ∀ x, x ∉ Q → v.val x = 0}, zero_mem' := fun _ _ => rfl,
      add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx],
      smul_mem' := fun _ _ hv x hx => by simp [hv x hx] }
  let WQ : Submodule F (κ → F) := VQ.map b.equivFun.toLinearMap
  let : Fintype WQ := Fintype.ofFinite WQ
  have hsub : (univ.filter fun i : κ =>
      (w i ∘ Function.Embedding.subtype (· ∈ Q)) ∉
        punctureLinear C (Function.Embedding.subtype (· ∈ Q))) ⊆
      (univ.filter fun i : κ => ∃ u ∈ WQ, u i ≠ 0) := fun i hi => by
    have hfail := (mem_filter.mp hi).2
    rw [comp_mem_punctureLinear_iff_forall_dotProduct_eq_zero] at hfail
    push Not at hfail
    obtain ⟨v, hv, hsupp, hdot⟩ := hfail
    refine mem_filter.mpr ⟨mem_univ i, b.equivFun ⟨v, hv⟩,
      Submodule.mem_map_of_mem (show (⟨v, hv⟩ : Cslib.BitString.orthogonal C) ∈ VQ from
        fun x hx => hsupp x (by simpa using hx)), ?_⟩
    have hwi_dot : w i ⬝ᵥ (⟨v, hv⟩ : Cslib.BitString.orthogonal C).val =
        b.repr ⟨v, hv⟩ i * (w i ⬝ᵥ (b i).val) := by
      rw [dual_val_eq_sum_repr b, dotProduct_sum, Finset.sum_eq_single i]
      · rw [dotProduct_smul, smul_eq_mul]
      · exact fun j _ hji => by rw [dotProduct_smul, smul_eq_mul, (hw i).2 j hji, mul_zero]
      · exact fun hi' => absurd (mem_univ i) hi'
    simpa only [Module.Basis.equivFun_apply] using left_ne_zero_of_mul (hwi_dot ▸ hdot)
  have havg_lt : 𝔼 u : WQ, (hammingNorm u.val : ℝ) < μ * Fintype.card κ := by
    have hsum := Finset.sum_lt_sum_of_nonempty (⟨0, mem_univ 0⟩ : (univ : Finset WQ).Nonempty)
      (f := fun u : WQ => (hammingNorm u.val : ℝ)) (g := fun _ : WQ => μ * Fintype.card κ)
      fun ⟨u, hu⟩ _ => by
        obtain ⟨v, hvQ, rfl⟩ := Submodule.mem_map.mp hu
        have hwt_v : hammingNorm v.val ≤ Q.card :=
          Finset.card_le_card fun x hx => by_contra fun hxQ => (mem_filter.mp hx).2 (hvQ x hxQ)
        have hnorm_eq : hammingNorm (b.equivFun.toLinearMap v) = (b.repr v).support.card := by
          rw [hammingNorm, Finset.card_filter]
          simp only [LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_apply,
            ← Finsupp.mem_support_iff, ← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
        exact hnorm_eq ▸ hb.card_support_repr_lt (lt_of_le_of_lt hwt_v hQ)
    rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (by exact_mod_cast Fintype.card_pos (α := WQ))]
    simpa only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_comm] using hsum
  rw [expect_hammingNorm_submodule] at havg_lt
  have hmul := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (div_pos hF1_pos hF_pos).le) havg_lt)
    (div_pos hF_pos hF1_pos)
  have hcancel : ((Fintype.card F : ℝ) / (Fintype.card F - 1 : ℝ)) *
      ((Fintype.card F - 1 : ℝ) / Fintype.card F) = 1 := by field_simp [hF_pos.ne', hF1_pos.ne']
  rw [div_lt_iff₀ hκ_pos]
  rwa [← mul_assoc, hcancel, one_mul, ← mul_assoc] at hmul

/-- **Sharp finite-field BSHR05 Theorem 2 (canonical non-adaptive lower bound)**: if `C⊥` has an
`ε`-separating `(q, μ)`-local basis `b`, then every canonical non-adaptive
`(ε, 1 - (|F| / (|F| - 1)) * μ, q')`-tester for `C` requires `q ≤ q'` queries
[BenSassonHarshaRaskhodnikova2005, Section 3, Theorem 2; Section 4]. -/
theorem CanonicalLinearTester.le_queries_of_separating_local_dualBasis_field [Fintype κ]
    [Fintype F] [DecidableEq F] {C : Submodule F (ι → F)}
    {b : Module.Basis κ F (Cslib.BitString.orthogonal C)} {ε μ : ℝ} {q q' : ℕ}
    (hsep : IsSeparatingDualBasis C b ε) (hloc : IsLocalDualBasis C b q μ)
    {L : CanonicalLinearTester C q'}
    (hL : L.IsTester ε (1 - ((Fintype.card F : ℝ) / (Fintype.card F - 1 : ℝ)) * μ)) :
    q ≤ q' := by
  classical
  by_contra hlt
  have hq' : q' < q := not_le.mp hlt
  have hzero_lt : (0 : ℝ) < μ * Fintype.card κ := by
    simpa using hloc.card_support_repr_lt (v := 0) (by simpa using Nat.zero_lt_of_lt hq')
  have : Nonempty κ := Fintype.card_pos_iff.mp <| by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hzero_lt
  choose w hw using fun i : κ => exists_single_dualBasis_violation C b i
  have hw' : ∀ i : κ, w i ⬝ᵥ (b i).val ≠ 0 ∧ ∀ j : κ, j ≠ i → w i ⬝ᵥ (b j).val = 0 :=
    fun i => ⟨(hw i).1.symm ▸ one_ne_zero, (hw i).2⟩
  set B := ((Fintype.card F : ℝ) / (Fintype.card F - 1 : ℝ)) * μ
  have hswap : 𝔼 i : κ, L.rejectProb (w i) =
      ∑ Q : {Q : Finset ι // Q.card ≤ q'}, (L.dist Q).toReal *
        ((#{i : κ | (w i ∘ Function.Embedding.subtype (· ∈ Q.val)) ∉
          punctureLinear C (Function.Embedding.subtype (· ∈ Q.val))} : ℝ) / Fintype.card κ) := by
    have hcomm : ((uniformOfFintype κ).bind fun i =>
        L.dist.map (CanonicalLinearTester.checkBool C (w i))) =
        L.dist.bind fun Q =>
          (uniformOfFintype κ).map fun i => CanonicalLinearTester.checkBool C (w i) Q := by
      simpa only [PMF.map, Function.comp_def] using PMF.bind_comm (uniformOfFintype κ) L.dist
        fun i Q => PMF.pure (CanonicalLinearTester.checkBool C (w i) Q)
    simp only [CanonicalLinearTester.rejectProb]
    rw [← toReal_uniformOfFintype_bind_apply
        (fun i : κ => L.dist.map (CanonicalLinearTester.checkBool C (w i))) false,
      hcomm, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun Q _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [ENNReal.toReal_mul, uniformOfFintype_map_apply, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact congrArg (fun n : ℕ => (L.dist Q).toReal * ((n : ℝ) / Fintype.card κ))
      (congrArg Finset.card (Finset.ext fun _ => by simp [CanonicalLinearTester.checkBool]))
  obtain ⟨Q₀, hQ₀⟩ := L.dist.support_nonempty
  have hrej_avg : 𝔼 i : κ, L.rejectProb (w i) < B := by
    rw [hswap]
    have hlt_sum := Finset.sum_lt_sum (s := (univ : Finset {Q : Finset ι // Q.card ≤ q'}))
      (fun Q _ => mul_le_mul_of_nonneg_left
        (card_single_violation_rejected_div_lt hloc w hw' Q.val (lt_of_le_of_lt Q.property hq')).le
        ENNReal.toReal_nonneg)
      ⟨Q₀, mem_univ Q₀, mul_lt_mul_of_pos_left
        (card_single_violation_rejected_div_lt hloc w hw' Q₀.val (lt_of_le_of_lt Q₀.property hq'))
        (ENNReal.toReal_pos ((L.dist.mem_support_iff Q₀).mp hQ₀) (PMF.apply_ne_top _ _))⟩
    simpa only [sum_toReal_mul_const] using hlt_sum
  have hlower : B ≤ 𝔼 i : κ, L.rejectProb (w i) := by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s := (univ : Finset κ))
      (f := fun _ : κ => B) (g := fun i => L.rejectProb (w i)) fun i _ => by
        have hacc := hL.sound (w i) (hsep (w i) i (hw' i).1 (hw' i).2)
        rw [L.rejectProb_eq_one_sub_acceptProb]
        linarith
  exact not_lt_of_ge hlower hrej_avg

/-- **BSHR05 Theorem 2 (canonical non-adaptive lower bound, universal `1 - 2 * μ` form)**: over any
finite field `F`, if `C⊥` has an `ε`-separating `(q, μ)`-local basis `b`, then every canonical
non-adaptive `(ε, 1 - 2 * μ, q')`-tester for `C` requires `q ≤ q'` queries
[BenSassonHarshaRaskhodnikova2005, Section 3, Theorem 2; Section 4]. -/
theorem CanonicalLinearTester.le_queries_of_separating_local_dualBasis [Fintype κ]
    [Finite F] [DecidableEq F] {C : Submodule F (ι → F)}
    {b : Module.Basis κ F (Cslib.BitString.orthogonal C)} {ε μ : ℝ} {q q' : ℕ}
    (hsep : IsSeparatingDualBasis C b ε) (hloc : IsLocalDualBasis C b q μ)
    {L : CanonicalLinearTester C q'} (hL : L.IsTester ε (1 - 2 * μ)) :
    q ≤ q' := by
  let : Fintype F := Fintype.ofFinite F
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Nat.zero_le q'
  · have hμ0 : 0 ≤ μ := by
      have h0 := hloc.card_support_repr_lt (v := 0) (by simpa using hq)
      simp only [map_zero, Finsupp.support_zero, card_empty, Nat.cast_zero] at h0
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
    have hF2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hratio : (Fintype.card F : ℝ) / (Fintype.card F - 1 : ℝ) ≤ 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact L.le_queries_of_separating_local_dualBasis_field hsep hloc (hL.mono le_rfl (by nlinarith))

/-- **BSHR05 Theorem 2 for uniform `LinearCheckTester` / `IsWeakLTC`**: over any finite field `F`,
if `C⊥` has an `ε`-separating `(q, μ)`-local basis `b`, then every uniform `LinearCheckTester`
achieving `(ε, 2 * μ)`-weak local testability for `C` makes at least `q` queries
[BenSassonHarshaRaskhodnikova2005, Section 3, Theorem 2]. -/
theorem LinearCheckTester.le_card_queries_of_separating_local_dualBasis {R Q : Type*} [Fintype κ]
    [Fintype R] [Fintype Q] [Finite F] [DecidableEq F] {C : Submodule F (ι → F)}
    {b : Module.Basis κ F (Cslib.BitString.orthogonal C)} {ε μ : ℝ} {q : ℕ}
    (hsep : IsSeparatingDualBasis C b ε) (hloc : IsLocalDualBasis C b q μ)
    {L : LinearCheckTester ι R Q F} (hC : L.code = C)
    (hL : L.toTester.IsWeakLTC (C : Set (ι → F)) ε (2 * μ)) :
    q ≤ Fintype.card Q := by
  subst hC
  have : Nonempty R :=
    L.toTester.nonempty_of_acceptProb_pos (hL.complete 0 L.code.zero_mem ▸ zero_lt_one)
  exact (L.toCanonical le_rfl).le_queries_of_separating_local_dualBasis hsep hloc
    ⟨hL.eps_nonneg, by linarith [hL.delta_le_one], fun w hw => by
      rw [L.acceptProb_toCanonical, L.toTester.acceptProb_eq_one_sub_rejectProb]
      linarith [hL.sound w hw]⟩

/-- **BSHR05 Theorems 2 + 11 (adaptive one-sided lower bound)**: over any finite field `F`, if `C⊥`
has an `ε`-separating `(q, μ)`-local basis `b`, then every adaptive one-sided
`(ε, 1 - 2 * μ, q')`-tester for `C` requires `q ≤ q'` queries
[BenSassonHarshaRaskhodnikova2005, Section 3, Theorem 2; Section 5, Theorem 11]. -/
theorem AdaptiveCodeTester.le_queries_of_oneSided_separating_local_dualBasis [Fintype κ]
    [Finite F] [DecidableEq F] {C : Submodule F (ι → F)}
    {b : Module.Basis κ F (Cslib.BitString.orthogonal C)} {ε μ : ℝ} {q q' : ℕ}
    (hsep : IsSeparatingDualBasis C b ε) (hloc : IsLocalDualBasis C b q μ)
    {T : AdaptiveCodeTester ι F q'} (hT : T.IsOneSidedTester (C : Set (ι → F)) ε (1 - 2 * μ)) :
    q ≤ q' :=
  (T.toCanonical C).le_queries_of_separating_local_dualBasis hsep hloc hT.toCanonical

/-- **BSHR05 Theorems 2 + 3 (adaptive two-sided lower bound)**: over any finite field `F`, if `C⊥`
has an `ε`-separating `(q, μ)`-local basis `b`, then every adaptive two-sided
`(ε, 1 / 2 - μ, q')`-tester for `C` requires `q ≤ q'` queries
[BenSassonHarshaRaskhodnikova2005, Section 3, Theorems 2-3]. -/
theorem AdaptiveCodeTester.le_queries_of_separating_local_dualBasis [Fintype κ]
    [Finite F] [DecidableEq F] {C : Submodule F (ι → F)}
    {b : Module.Basis κ F (Cslib.BitString.orthogonal C)} {ε μ : ℝ} {q q' : ℕ}
    (hsep : IsSeparatingDualBasis C b ε) (hloc : IsLocalDualBasis C b q μ)
    {T : AdaptiveCodeTester ι F q'} (hT : T.IsTwoSidedTester (C : Set (ι → F)) ε (1 / 2 - μ)) :
    q ≤ q' :=
  ((T.toOneSided C).toCanonical C).le_queries_of_separating_local_dualBasis hsep hloc
    ((show 2 * (1 / 2 - μ) = 1 - 2 * μ by ring) ▸ hT.toCanonical)

end DualBasisLowerBound

/-! ### Non-vacuity and sharp boundary witnesses -/

section Witnesses

private def evenParity3Code : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {w | w 0 + w 1 + w 2 = 0}
  zero_mem' := by decide
  add_mem' {x y} (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0) := by
    change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) = 0
    linear_combination hx + hy
  smul_mem' a x (hx : x 0 + x 1 + x 2 = 0) := by
    change a * x 0 + a * x 1 + a * x 2 = 0
    linear_combination a * hx

private theorem eq_of_add_eq_zero_zmod2 : ∀ {a b : ZMod 2}, a + b = 0 → a = b := by decide

private noncomputable def evenParity3DualBasis :
    Module.Basis (Fin 1) (ZMod 2) (Cslib.BitString.orthogonal evenParity3Code) :=
  Module.Basis.mk (v := fun _ => ⟨fun _ => (1 : ZMod 2),
      Cslib.BitString.mem_orthogonal.mpr fun w hw => by
        simpa [dotProduct, Fin.sum_univ_three, add_assoc] using (show w 0 + w 1 + w 2 = 0 from hw)⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      simpa [Fin.sum_univ_one] using congrFun (congrArg Subtype.val hg) 0)
    (by
      rintro ⟨v, hv⟩ _
      have hv01 : v 0 = v 1 := eq_of_add_eq_zero_zmod2 <| by
        simpa [dotProduct, Fin.sum_univ_three] using Cslib.BitString.mem_orthogonal.mp hv ![1, 1, 0]
          (show (![1, 1, 0] : Fin 3 → ZMod 2) 0 + ![1, 1, 0] 1 + ![1, 1, 0] 2 = 0 by decide)
      have hv12 : v 1 = v 2 := eq_of_add_eq_zero_zmod2 <| by
        simpa [dotProduct, Fin.sum_univ_three] using Cslib.BitString.mem_orthogonal.mp hv ![0, 1, 1]
          (show (![0, 1, 1] : Fin 3 → ZMod 2) 0 + ![0, 1, 1] 1 + ![0, 1, 1] 2 = 0 by decide)
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun _ => v 0, Subtype.ext (funext fun j => by fin_cases j <;> simp [hv01, hv12])⟩)

/-- Sharp witness at `q = 3` (`q' = 2` impossible, `q' = 3` achievable): `evenParity3DualBasis` is
`(1 / 4)`-separating and `(3, 1 / 4)`-local, so no adaptive two-sided `(1 / 4, 1 / 4, 2)`-tester
exists for `evenParity3Code`, while a 3-query canonical tester achieves `(1 / 4, 0, 3)`. -/
private example :
    (¬ ∃ T : AdaptiveCodeTester (Fin 3) (ZMod 2) 2,
        T.IsTwoSidedTester (evenParity3Code : Set (Fin 3 → ZMod 2)) (1 / 4) (1 / 4)) ∧
      ∃ L : CanonicalLinearTester evenParity3Code 3, L.IsTester (1 / 4) 0 := by
  have hsep : IsSeparatingDualBasis evenParity3Code evenParity3DualBasis (1 / 4) :=
    (isSeparatingDualBasis_iff_lt_hammingNorm_div ..).mpr fun w i hi _ => by
      have h1 : (1 : ℝ) ≤ hammingNorm w := by
        exact_mod_cast Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp fun h0 => hi (by simp [h0]))
      rw [Fintype.card_fin]
      linarith
  have hloc : IsLocalDualBasis evenParity3Code evenParity3DualBasis 3 (1 / 4) := fun v hv => by
    have hvne : v ≠ 0 := by
      rintro rfl
      simp only [map_zero, Finsupp.support_zero, card_empty, Nat.cast_zero, Fintype.card_fin,
        Nat.cast_one, mul_one] at hv
      norm_num at hv
    have hcoeff : evenParity3DualBasis.repr v 0 = 1 :=
      (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ fun hz => hvne <|
        evenParity3DualBasis.repr.map_eq_zero_iff.mp
          (Finsupp.ext fun j => (Subsingleton.elim j 0).symm ▸ hz)
    have hv0 := dual_val_eq_sum_repr evenParity3DualBasis v
    rw [Fin.sum_univ_one, hcoeff, one_smul, evenParity3DualBasis, Module.Basis.mk_apply] at hv0
    rw [hv0]
    decide
  refine ⟨fun ⟨T, hT⟩ => ?_, ⟨⟨PMF.pure ⟨univ, by simp⟩⟩, by norm_num, le_rfl, fun w hw => ?_⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hT' :
        T.IsTwoSidedTester (evenParity3Code : Set (Fin 3 → ZMod 2)) (1 / 4) (1 / 2 - 1 / 4) :=
      (show (1 / 2 - (1 / 4 : ℝ)) = 1 / 4 by norm_num).symm ▸ hT
    exact absurd (T.le_queries_of_separating_local_dualBasis hsep hloc hT') (by decide)
  have hnot : (w ∘ Function.Embedding.subtype (· ∈ (univ : Finset (Fin 3)))) ∉
      punctureLinear evenParity3Code (Function.Embedding.subtype (· ∈ (univ : Finset (Fin 3)))) :=
    (mem_punctureLinear_subtype_iff ..).not.mpr fun ⟨c, hc, hcw⟩ => by
      have h0 := (Cslib.Hamming.isEpsFar_iff ..).mp hw c hc
      have hcw' : c = w := funext fun j => hcw j (mem_univ j)
      simp only [hcw', Cslib.Hamming.relDist_eq, hammingDist_self, Nat.cast_zero, zero_div] at h0
      norm_num at h0
  classical
  simp only [CanonicalLinearTester.acceptProb, PMF.map, PMF.pure_bind, Function.comp_apply,
    CanonicalLinearTester.checkBool, decide_eq_false hnot]
  simp

/-- Boundary witness exercising repeated coordinate queries in `makeOneSidedTree` and the
forced-node repeated-query branch of `toCanonical` on both a codeword and a non-codeword. -/
private example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let T : AdaptiveCodeTester (Fin 3) (ZMod 2) 4 :=
      ⟨PMF.pure (.query 0 fun _ => .query 0 fun _ =>
        .query 1 fun _ => .query 2 fun _ => .ret true)⟩
    (T.toOneSided evenParity3Code).acceptProb ![1, 1, 0] = 1 ∧
      ((T.toOneSided evenParity3Code).toCanonical evenParity3Code).acceptProb ![1, 1, 0] = 1 ∧
      (T.toCanonical evenParity3Code).acceptProb ![1, 0, 0] = 0 := by
  have hmem : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ evenParity3Code :=
    show (![1, 1, 0] : Fin 3 → ZMod 2) 0 + ![1, 1, 0] 1 + ![1, 1, 0] 2 = 0 by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨AdaptiveCodeTester.toOneSided_complete evenParity3Code _ hmem,
    CanonicalLinearTester.complete _ hmem, ?_⟩
  rw [CanonicalLinearTester.acceptProb, ENNReal.toReal_eq_zero_iff]
  refine Or.inl ((PMF.apply_eq_zero_iff _ _).mpr ?_)
  rw [PMF.mem_support_map_iff]
  rintro ⟨Q, hQs, hQt⟩
  have hrep : ¬ ∃ u ∈ evenParity3Code, (∀ j ∈ ({0} : Finset (Fin 3)), u j = 0) ∧ u 0 ≠ 0 :=
    fun ⟨u, _, h0, hne⟩ => hne (h0 0 (mem_singleton_self 0))
  simp only [AdaptiveCodeTester.toCanonical, PMF.pure_bind, walkTreeAux, insert_empty_eq,
    hrep, ↓reduceDIte, PMF.bind_const, dite_eq_ite, ite_self, PMF.support_pure,
    Set.mem_singleton_iff] at hQs
  subst hQs
  obtain ⟨c, hc, hcw⟩ := (mem_punctureLinear_subtype_iff ..).mp
    (@of_decide_eq_true _ (Classical.propDecidable _) hQt)
  have hsum : c 0 + c 1 + c 2 = 0 := hc
  rw [hcw 0 (by simp), hcw 1 (by simp), hcw 2 (by simp)] at hsum
  simp at hsum

end Witnesses

end Cslib.Code
