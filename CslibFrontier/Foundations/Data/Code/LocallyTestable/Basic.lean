/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Hamming.PropertyDistance
public import CslibFrontier.Foundations.Data.LocalTest
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal
public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Code.Duality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Locally testable codes and canonical linear check testers

Defines strong and weak locally testable code (LTC) predicates on the canonical non-adaptive local
test structure `Cslib.PCP.LocalTest`, proves `k`-fold soundness amplification, and develops
canonical linear check testers with their dual-constraint violation characterization.

Built directly on `Cslib.PCP.LocalTest` (`CslibFrontier/Foundations/Data/LocalTest.lean`), a
nonempty code `C : Set (ι → α)` is tested with one-sided error as:

* a **`ρ`-strong LTC** (`Cslib.PCP.LocalTest.IsStrongLTC`) when `0 < ρ`, every codeword is accepted
  with probability `1`, and every word `w` is rejected with probability at least
  `ρ * relDistToProperty w C hC`
  [GoldreichSudan2006, Section 2.1; BenSassonSudan2006, Definition 2.1];
* an **`(ε, δ)`-weak LTC** (`Cslib.PCP.LocalTest.IsWeakLTC`) when `0 ≤ ε`, `0 < δ ≤ 1`, every
  codeword is accepted with probability `1`, and every word `ε`-far from `C`
  (`Cslib.Hamming.IsEpsFar w C ε`, using the strict inequality `ε < relDistToProperty w C hC` of
  [ODonnell2014, Definition 1.29] rather than the non-strict `≥` of
  [GoldreichSudan2006, Section 2.1, footnote 3]; in particular any `ε ≥ 1` makes `IsEpsFar w C ε`
  vacuously false for nonempty `C`) is rejected with probability at least `δ`.

For a linear code `C : Submodule F (ι → F)` over a field `F`, a `Cslib.Code.LinearCheckTester`
checks membership of the queried view in `Cslib.Code.punctureLinear C (query r)`. It has automatic
one-sided completeness, codeword-translation invariance, and the dual-constraint violation
characterization (generalizing [BenSassonHarshaRaskhodnikova2005, Claim 7] from `GF(2)` to any
field `F` via `Cslib.Code.orthogonal_punctureLinear`): a word fails the check on coins `r` iff
there is a dual codeword `v ∈ Cslib.BitString.orthogonal C` supported in `Set.range (query r)`
with `w ⬝ᵥ v ≠ 0`.

## Main definitions

* `Cslib.PCP.LocalTest.IsStrongLTC`, `Cslib.PCP.LocalTest.IsWeakLTC`: strong proportional and weak
  threshold locally testable code predicates on `Cslib.PCP.LocalTest`.
* `Cslib.Code.LinearCheckTester`, `Cslib.Code.LinearCheckTester.toTester`: canonical linear check
  tester checking membership in `punctureLinear`.

## Main results

* `Cslib.PCP.LocalTest.IsStrongLTC.toIsWeakLTC`: every `ρ`-strong LTC tester is an
  `(ε, min 1 (ρ * ε))`-weak LTC tester for every `ε > 0`.
* `Cslib.PCP.LocalTest.IsStrongLTC.repeatAll`, `Cslib.PCP.LocalTest.IsWeakLTC.repeatAll`: `k`-fold
  soundness amplification for strong and weak LTC testers.
* `Cslib.Code.relDistToProperty_add_of_mem`, `Cslib.Code.isEpsFar_add_of_mem`,
  `Cslib.Code.mem_punctureLinear_subtype_iff`, `Cslib.Code.LinearCheckTester.complete`,
  `Cslib.Code.LinearCheckTester.acceptProb_add_codeword`,
  `Cslib.Code.LinearCheckTester.rejectProb_add_codeword`: codeword-translation invariance of
  relative Hamming distance, `IsEpsFar`, and canonical linear check testers, punctured-subset
  membership, and automatic completeness.
* `Cslib.Code.not_mem_punctureLinear_iff_exists_dual_violation`,
  `Cslib.Code.comp_mem_punctureLinear_iff_forall_dotProduct_eq_zero`,
  `Cslib.Code.LinearCheckTester.not_passes_iff_exists_dual_violation`,
  `Cslib.Code.LinearCheckTester.exists_dual_violation_hammingNorm_le`: dual-constraint violation
  characterization over any field `F` ([BenSassonHarshaRaskhodnikova2005, Claim 7]).

## References

* [O. Goldreich, M. Sudan, *Locally Testable Codes and PCPs of Almost-Linear
  Length*][GoldreichSudan2006], ECCC TR02-050, Section 2.1 (pp. 3-4)
* [E. Ben-Sasson, P. Harsha, S. Raskhodnikova, *Some 3CNF Properties Are Hard to
  Test*][BenSassonHarshaRaskhodnikova2005], ECCC TR03-006, Section 4, Claim 7 (p. 5)
* [E. Ben-Sasson, M. Sudan, *Robust Locally Testable Codes and Products of
  Codes*][BenSassonSudan2006], ECCC TR04-046, Section 2, Definition 2.1 (p. 3)
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Definition 1.29
* Directly imports and builds on `CslibFrontier/Foundations/Data/LocalTest.lean` (Bolton Bailey,
  Samuel Schlesinger), `CslibFrontier/Foundations/Data/Hamming/PropertyDistance.lean`
  (Vincent Liew), `CslibFrontier/Foundations/LinearAlgebra/Matrix/DotProductOrthogonal.lean`
  (Christian Reitwiessner, Samuel Schlesinger), `CslibFrontier/Foundations/Data/Code/Duality.lean`
  (Abdulrahman Diaa), `CslibFrontier/Foundations/Analysis/BernoulliInequality.lean` (Samuel
  Schlesinger), `CslibFrontier/Foundations/Data/Code/Linear.lean` (Samuel Schlesinger), and
  `CslibFrontier/Init.lean` (Samuel Schlesinger).
-/

public section

open Finset
open scoped BigOperators Matrix

/-! ### Strong and weak locally testable codes -/

namespace Cslib.PCP.LocalTest

section LTC

variable {ι R Q α : Type*}

/-- Amplification lower bound on `rejectProb_repeatAll`: for every `k : ℕ`,
`k * p / (1 + k * p) ≤ (T.repeatAll k).rejectProb w` where `p = T.rejectProb w`. -/
private theorem mul_rejectProb_div_le_rejectProb_repeatAll [Fintype R]
    (T : LocalTest ι R Q α) (k : ℕ) (w : ι → α) :
    (k : ℝ) * T.rejectProb w / (1 + k * T.rejectProb w) ≤ (T.repeatAll k).rejectProb w := by
  have hp0 : 0 ≤ T.rejectProb w := T.rejectProb_nonneg w
  have hp1 : T.rejectProb w ≤ 1 := T.rejectProb_le_one w
  have hden : 0 < 1 + (k : ℝ) * T.rejectProb w := by positivity
  rw [rejectProb_repeatAll, div_le_iff₀ hden]
  have hber := Real.one_sub_pow_mul_one_add_mul_le_one hp1 k
  nlinarith

variable [Fintype ι] [Fintype R] [DecidableEq α]

/-- A non-adaptive local test `T` is a **`ρ`-strong locally testable code (LTC) tester** for a
nonempty code `C` (with one-sided error) when `0 < ρ`, every codeword is accepted with probability
`1`, and every word `w` is rejected with probability at least `ρ * relDistToProperty w C hC`
[GoldreichSudan2006, Section 2.1; BenSassonSudan2006, Definition 2.1]. -/
structure IsStrongLTC (T : LocalTest ι R Q α) (C : Set (ι → α))
    (hC : C.Nonempty) (ρ : ℝ) : Prop where
  /-- Positivity of the soundness constant `ρ`. -/
  rho_pos : 0 < ρ
  /-- One-sided completeness: every codeword is accepted with probability `1`. -/
  complete : ∀ w ∈ C, T.acceptProb w = 1
  /-- Strong proportional soundness: rejection probability is at least `ρ` times relative Hamming
  distance to `C`. -/
  sound : ∀ w : ι → α, ρ * Cslib.Hamming.relDistToProperty w C hC ≤ T.rejectProb w

/-- A non-adaptive local test `T` is an **`(ε, δ)`-weak locally testable code (LTC) tester** for a
code `C` (with one-sided error) when `0 ≤ ε`, `0 < δ ≤ 1`, every codeword is accepted with
probability `1`, and every word `ε`-far from `C` (`Cslib.Hamming.IsEpsFar w C ε`) is rejected with
probability at least `δ` [GoldreichSudan2006, Section 2.1, footnote 3].

Note on boundary convention: `Cslib.Hamming.IsEpsFar w C ε` uses strict inequality
`ε < relDistToProperty w C hC` [ODonnell2014, Definition 1.29] rather than `≥`. Because relative
Hamming distance is at most `1`, any `ε ≥ 1` makes `IsEpsFar w C ε` vacuously false for nonempty
`C`. -/
structure IsWeakLTC (T : LocalTest ι R Q α) (C : Set (ι → α))
    (ε δ : ℝ) : Prop where
  /-- Nonnegativity of the proximity parameter `ε`. -/
  eps_nonneg : 0 ≤ ε
  /-- Positivity of the rejection threshold `δ`. -/
  delta_pos : 0 < δ
  /-- Soundness threshold does not exceed `1`. -/
  delta_le_one : δ ≤ 1
  /-- One-sided completeness: every codeword is accepted with probability `1`. -/
  complete : ∀ w ∈ C, T.acceptProb w = 1
  /-- Weak soundness: every word `ε`-far from `C` is rejected with probability at least `δ`. -/
  sound : ∀ w : ι → α, Cslib.Hamming.IsEpsFar w C ε → δ ≤ T.rejectProb w

/-- Any strong LTC tester has a nonempty coin space (since `C` is nonempty and every codeword is
accepted with probability `1`). -/
theorem IsStrongLTC.nonempty_rand {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {ρ : ℝ} (hT : T.IsStrongLTC C hC ρ) :
    Nonempty R := by
  obtain ⟨c, hc⟩ := hC
  exact T.nonempty_of_acceptProb_pos (hT.complete c hc ▸ zero_lt_one)

/-- Every codeword passes a strong LTC tester on every random coin string. -/
theorem IsStrongLTC.passes_of_mem {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {ρ : ℝ} (hT : T.IsStrongLTC C hC ρ)
    {c : ι → α} (hc : c ∈ C) (r : R) : T.Passes c r := by
  have : Nonempty R := hT.nonempty_rand
  exact (T.acceptProb_eq_one_iff.mp (hT.complete c hc)) r

/-- Decreasing the positive soundness constant preserves strong local testability. -/
theorem IsStrongLTC.mono {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {ρ ρ' : ℝ}
    (hT : T.IsStrongLTC C hC ρ) (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) :
    T.IsStrongLTC C hC ρ' where
  rho_pos := hρ'
  complete := hT.complete
  sound w :=
    (mul_le_mul_of_nonneg_right hle (Cslib.Hamming.relDistToProperty_nonneg w C hC)).trans
      (hT.sound w)

/-- Raising the proximity threshold or lowering the rejection threshold preserves weak local
testability. -/
theorem IsWeakLTC.mono {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {ε ε' δ δ' : ℝ}
    (hT : T.IsWeakLTC C ε δ) (hε : ε ≤ ε') (hδ' : 0 < δ') (hδ : δ' ≤ δ) :
    T.IsWeakLTC C ε' δ' where
  eps_nonneg := hT.eps_nonneg.trans hε
  delta_pos := hδ'
  delta_le_one := hδ.trans hT.delta_le_one
  complete := hT.complete
  sound w hw := by
    refine hδ.trans (hT.sound w ?_)
    rw [Cslib.Hamming.isEpsFar_iff] at hw ⊢
    exact fun g hg => lt_of_le_of_lt hε (hw g hg)

/-- **Strong implies weak**: every `ρ`-strong LTC tester is an `(ε, min 1 (ρ * ε))`-weak LTC
tester for every `ε > 0` [GoldreichSudan2006, Section 2.1]. -/
theorem IsStrongLTC.toIsWeakLTC {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {ρ ε : ℝ}
    (hT : T.IsStrongLTC C hC ρ) (hε : 0 < ε) :
    T.IsWeakLTC C ε (min 1 (ρ * ε)) where
  eps_nonneg := hε.le
  delta_pos := lt_min zero_lt_one (mul_pos hT.rho_pos hε)
  delta_le_one := min_le_left _ _
  complete := hT.complete
  sound w hw := by
    have hfar : ε < Cslib.Hamming.relDistToProperty w C hC :=
      (Cslib.Hamming.isEpsFar_iff_lt_relDistToProperty hC ε).mp hw
    have hmul : ρ * ε ≤ ρ * Cslib.Hamming.relDistToProperty w C hC :=
      mul_le_mul_of_nonneg_left hfar.le hT.rho_pos.le
    exact (min_le_right 1 (ρ * ε)).trans (hmul.trans (hT.sound w))

/-- **`k`-fold soundness amplification for weak LTCs**: repeating an `(ε, δ)`-weak LTC tester
`k ≥ 1` times independently yields an `(ε, 1 - (1 - δ) ^ k)`-weak LTC tester. -/
theorem IsWeakLTC.repeatAll {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {ε δ : ℝ} (hT : T.IsWeakLTC C ε δ) {k : ℕ} (hk : 1 ≤ k) :
    (T.repeatAll k).IsWeakLTC C ε (1 - (1 - δ) ^ k) where
  eps_nonneg := hT.eps_nonneg
  delta_pos := by
    have hlt : (1 - δ) ^ k < 1 :=
      pow_lt_one₀ (by linarith [hT.delta_le_one]) (by linarith [hT.delta_pos]) (by omega)
    linarith
  delta_le_one := by
    have hnn : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith [hT.delta_le_one]) k
    linarith
  complete w hw := by
    rw [acceptProb_repeatAll, hT.complete w hw, one_pow]
  sound w hw := by
    have hp : δ ≤ T.rejectProb w := hT.sound w hw
    rw [rejectProb_repeatAll]
    have hpow : (1 - T.rejectProb w) ^ k ≤ (1 - δ) ^ k :=
      pow_le_pow_left₀ (by linarith [T.rejectProb_le_one w]) (by linarith) k
    linarith

/-- **`k`-fold soundness amplification for strong LTCs**: repeating a `ρ`-strong LTC tester
`k ≥ 1` times independently yields a `((k * ρ) / (1 + k * ρ))`-strong LTC tester. In particular,
whenever `1 ≤ k * ρ`, the repeated tester is `(1 / 2)`-strong. -/
theorem IsStrongLTC.repeatAll {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {ρ : ℝ}
    (hT : T.IsStrongLTC C hC ρ) {k : ℕ} (hk : 1 ≤ k) :
    (T.repeatAll k).IsStrongLTC C hC ((k : ℝ) * ρ / (1 + (k : ℝ) * ρ)) where
  rho_pos := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hρ := hT.rho_pos
    positivity
  complete w hw := by
    rw [acceptProb_repeatAll, hT.complete w hw, one_pow]
  sound w := by
    set d := Cslib.Hamming.relDistToProperty w C hC
    set p := T.rejectProb w
    have hd1 : d ≤ 1 := Cslib.Hamming.relDistToProperty_le_one w hC
    have hρ : 0 < ρ := hT.rho_pos
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hp0 : 0 ≤ p := T.rejectProb_nonneg w
    have hdp : ρ * d ≤ p := hT.sound w
    have h1 : 0 < 1 + (k : ℝ) * ρ := by positivity
    have h2 : 0 < 1 + (k : ℝ) * p := by positivity
    have hstep :
        (k : ℝ) * ρ / (1 + (k : ℝ) * ρ) * d ≤ (k : ℝ) * p / (1 + (k : ℝ) * p) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h1 h2]
      have hkd : (k : ℝ) * ρ * d ≤ (k : ℝ) * p := by
        nlinarith
      have hprod : (k : ℝ) * ρ * d * ((k : ℝ) * p) ≤ (k : ℝ) * p * ((k : ℝ) * ρ) := by
        have hkrp : 0 ≤ (k : ℝ) * ρ * ((k : ℝ) * p) := by positivity
        nlinarith
      linarith
    exact hstep.trans (mul_rejectProb_div_le_rejectProb_repeatAll T k w)

end LTC

end Cslib.PCP.LocalTest

/-! ### Codeword-translation invariance of distance and canonical linear check testers -/

namespace Cslib.Code

/-- For a linear code `C : Submodule R (ι → M)` and codeword `c ∈ C`, translating `w` by `c`
leaves the relative Hamming distance to `C` unchanged. -/
@[scoped grind =]
theorem relDistToProperty_add_of_mem {ι R M : Type*} [Fintype ι] [Ring R] [AddCommGroup M]
    [Module R M] [DecidableEq M] (C : Submodule R (ι → M)) (w : ι → M) {c : ι → M} (hc : c ∈ C) :
    Cslib.Hamming.relDistToProperty (w + c) (C : Set (ι → M)) ⟨0, C.zero_mem⟩ =
      Cslib.Hamming.relDistToProperty w (C : Set (ι → M)) ⟨0, C.zero_mem⟩ := by
  have hC : (C : Set (ι → M)).Nonempty := ⟨0, C.zero_mem⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, hwg⟩ := Cslib.Hamming.exists_mem_relDist_eq_relDistToProperty w hC
    calc Cslib.Hamming.relDistToProperty (w + c) (C : Set (ι → M)) hC
        ≤ Cslib.Hamming.relDist (w + c) (g + c) :=
          Cslib.Hamming.relDistToProperty_le hC (C.add_mem hg hc)
      _ = Cslib.Hamming.relDist w g := by
          rw [Cslib.Hamming.relDist_eq, Cslib.Hamming.relDist_eq, hammingDist_eq_hammingNorm,
            hammingDist_eq_hammingNorm, neg_add, add_add_add_comm, neg_add_cancel, add_zero]
      _ = Cslib.Hamming.relDistToProperty w (C : Set (ι → M)) hC := hwg
  · obtain ⟨g, hg, hwg⟩ := Cslib.Hamming.exists_mem_relDist_eq_relDistToProperty (w + c) hC
    calc Cslib.Hamming.relDistToProperty w (C : Set (ι → M)) hC
        ≤ Cslib.Hamming.relDist w (g - c) :=
          Cslib.Hamming.relDistToProperty_le hC (C.sub_mem hg hc)
      _ = Cslib.Hamming.relDist (w + c) g := by
          rw [Cslib.Hamming.relDist_eq, Cslib.Hamming.relDist_eq, hammingDist_eq_hammingNorm,
            hammingDist_eq_hammingNorm, neg_add, sub_eq_add_neg, add_comm g (-c), ← add_assoc]
      _ = Cslib.Hamming.relDistToProperty (w + c) (C : Set (ι → M)) hC := hwg

/-- Shifting a word by a codeword preserves `Cslib.Hamming.IsEpsFar` for a linear code. -/
@[scoped grind =]
theorem isEpsFar_add_of_mem {ι R M : Type*} [Fintype ι] [Ring R] [AddCommGroup M]
    [Module R M] [DecidableEq M] (C : Submodule R (ι → M)) (w : ι → M) {c : ι → M}
    (hc : c ∈ C) (ε : ℝ) :
    Cslib.Hamming.IsEpsFar (w + c) (C : Set (ι → M)) ε ↔
      Cslib.Hamming.IsEpsFar w (C : Set (ι → M)) ε := by
  have hC : (C : Set (ι → M)).Nonempty := ⟨0, C.zero_mem⟩
  rw [Cslib.Hamming.isEpsFar_iff_lt_relDistToProperty hC,
    Cslib.Hamming.isEpsFar_iff_lt_relDistToProperty hC, relDistToProperty_add_of_mem C w hc]

/-- Membership of `w ∘ subtype (· ∈ Q)` in `punctureLinear C (subtype (· ∈ Q))` means `w` agrees
with some codeword of `C` on every coordinate in `Q`. -/
theorem mem_punctureLinear_subtype_iff {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (C : Submodule R (ι → M)) (Q : Finset ι) (w : ι → M) :
    (w ∘ Function.Embedding.subtype (· ∈ Q)) ∈
        punctureLinear C (Function.Embedding.subtype (· ∈ Q)) ↔
      ∃ c ∈ C, ∀ i ∈ Q, c i = w i := by
  simp only [mem_punctureLinear]
  exact ⟨fun ⟨c, hc, hcw⟩ => ⟨c, hc, fun i hi => congrFun hcw ⟨i, hi⟩⟩,
    fun ⟨c, hc, hcw⟩ => ⟨c, hc, funext fun ⟨i, hi⟩ => hcw i hi⟩⟩

/-- A **canonical linear check tester** for a linear code `code : Submodule F (ι → F)`.
On random coins `r : R`, it reads `w` at coordinates `query r : Q → ι` and accepts iff the local
view lies in the punctured code `Cslib.Code.punctureLinear code (query r)`
[BenSassonHarshaRaskhodnikova2005, Section 4]. -/
structure LinearCheckTester (ι R Q F : Type*) [Semiring F] where
  /-- The linear code being tested. -/
  code : Submodule F (ι → F)
  /-- Coordinate queried by query index `q` on random coins `r`. -/
  query : R → Q → ι

namespace LinearCheckTester

variable {ι R Q F : Type*}

/-- View a canonical linear check tester as a `Cslib.PCP.LocalTest`. -/
def toTester [Semiring F] (L : LinearCheckTester ι R Q F) : Cslib.PCP.LocalTest ι R Q F where
  query := L.query
  Accepts r a := a ∈ punctureLinear L.code (L.query r)

/-- Query coordinates of `L.toTester`. -/
@[simp, scoped grind =]
theorem toTester_query [Semiring F] (L : LinearCheckTester ι R Q F) (r : R) (q : Q) :
    L.toTester.query r q = L.query r q := by
  rfl

/-- Acceptance predicate of `L.toTester`. -/
@[simp, scoped grind =]
theorem toTester_accepts [Semiring F] (L : LinearCheckTester ι R Q F) (r : R) (a : Q → F) :
    L.toTester.Accepts r a ↔ a ∈ punctureLinear L.code (L.query r) := by
  rfl

/-- `L.toTester` passes `w` on coins `r` iff `w ∘ L.query r ∈ punctureLinear L.code (L.query r)`.
-/
@[simp, scoped grind =]
theorem passes_toTester [Semiring F] (L : LinearCheckTester ι R Q F) (w : ι → F) (r : R) :
    L.toTester.Passes w r ↔ w ∘ L.query r ∈ punctureLinear L.code (L.query r) := by
  rfl

/-- **Automatic completeness** (per-coin): every codeword passes `L.toTester` on every random coin
string. -/
theorem toTester_passes_of_mem [Semiring F] (L : LinearCheckTester ι R Q F)
    {c : ι → F} (hc : c ∈ L.code) (r : R) : L.toTester.Passes c r :=
  (passes_toTester L c r).mpr (mem_punctureLinear.mpr ⟨c, hc, rfl⟩)

/-- **Automatic completeness**: over any nonempty finite coin space, every codeword is accepted
with probability `1`. -/
theorem complete [Semiring F] [Fintype R] [Nonempty R] (L : LinearCheckTester ι R Q F)
    {c : ι → F} (hc : c ∈ L.code) : L.toTester.acceptProb c = 1 :=
  L.toTester.acceptProb_eq_one_iff.mpr fun r => L.toTester_passes_of_mem hc r

/-- **Codeword-translation invariance** (per-coin): shifting `w` by a codeword `c ∈ L.code` does
not change whether `L.toTester` passes on coins `r`. -/
@[scoped grind =]
theorem passes_add_codeword [Ring F] (L : LinearCheckTester ι R Q F)
    (w : ι → F) {c : ι → F} (hc : c ∈ L.code) (r : R) :
    L.toTester.Passes (w + c) r ↔ L.toTester.Passes w r := by
  have hc' : c ∘ L.query r ∈ punctureLinear L.code (L.query r) :=
    mem_punctureLinear.mpr ⟨c, hc, rfl⟩
  have hcomp : (w + c) ∘ L.query r = w ∘ L.query r + c ∘ L.query r := rfl
  simp only [passes_toTester, hcomp]
  exact ⟨fun h => by simpa only [add_sub_cancel_right] using
      (punctureLinear L.code (L.query r)).sub_mem h hc',
    fun h => (punctureLinear L.code (L.query r)).add_mem h hc'⟩

/-- **Codeword-translation invariance** for acceptance probability. -/
@[scoped grind =]
theorem acceptProb_add_codeword [Ring F] [Fintype R] (L : LinearCheckTester ι R Q F)
    (w : ι → F) {c : ι → F} (hc : c ∈ L.code) :
    L.toTester.acceptProb (w + c) = L.toTester.acceptProb w := by
  classical
  simp only [Cslib.PCP.LocalTest.acceptProb, L.passes_add_codeword w hc]

/-- **Codeword-translation invariance** for rejection probability. -/
@[scoped grind =]
theorem rejectProb_add_codeword [Ring F] [Fintype R] (L : LinearCheckTester ι R Q F)
    (w : ι → F) {c : ι → F} (hc : c ∈ L.code) :
    L.toTester.rejectProb (w + c) = L.toTester.rejectProb w := by
  classical
  simp only [Cslib.PCP.LocalTest.rejectProb_eq, L.passes_add_codeword w hc]

end LinearCheckTester

/-! ### Dual-constraint violation characterization (`TR03-006` Claim 7) -/

section DualCharacterization

variable {ι Q F : Type*} [Fintype ι] [Field F]

/-- Puncturing membership along an embedding `emb : Q ↪ ι` is characterized by orthogonality to the
shortened dual code `shortenLinear (orthogonal C) emb`, via `Cslib.Code.orthogonal_punctureLinear`.
-/
private theorem mem_punctureLinear_iff_forall_shortenLinear_orthogonal [Fintype Q]
    (C : Submodule F (ι → F)) (emb : Q ↪ ι) (a : Q → F) :
    a ∈ punctureLinear C emb ↔
      ∀ u ∈ shortenLinear (Cslib.BitString.orthogonal C) emb, a ⬝ᵥ u = 0 := by
  rw [← Cslib.BitString.orthogonal_orthogonal (punctureLinear C emb),
    orthogonal_punctureLinear C emb, Cslib.BitString.mem_orthogonal]
  refine ⟨fun h u hu => dotProduct_comm u a ▸ h u hu, fun h u hu => dotProduct_comm a u ▸ h u hu⟩

/-- **Dual-constraint violation characterization along an embedding** (generalizing
[BenSassonHarshaRaskhodnikova2005, Claim 7] to any field `F`): `a ∉ punctureLinear C emb` iff
some shortened dual vector `u ∈ shortenLinear (orthogonal C) emb` has `a ⬝ᵥ u ≠ 0`. -/
theorem not_mem_punctureLinear_iff_exists_dual_violation [Fintype Q]
    (C : Submodule F (ι → F)) (emb : Q ↪ ι) (a : Q → F) :
    a ∉ punctureLinear C emb ↔
      ∃ u ∈ shortenLinear (Cslib.BitString.orthogonal C) emb, a ⬝ᵥ u ≠ 0 := by
  rw [mem_punctureLinear_iff_forall_shortenLinear_orthogonal]
  push Not
  rfl

/-- Restricting a word `w` along any coordinate map `q : Q → ι` lies in `punctureLinear C q` iff
`w` is orthogonal to every dual codeword supported in `Set.range q`. -/
theorem comp_mem_punctureLinear_iff_forall_dotProduct_eq_zero (C : Submodule F (ι → F))
    (q : Q → ι) (w : ι → F) :
    w ∘ q ∈ punctureLinear C q ↔
      ∀ v ∈ Cslib.BitString.orthogonal C, (∀ i, i ∉ Set.range q → v i = 0) → w ⬝ᵥ v = 0 := by
  classical
  let T : Finset ι := Finset.univ.filter (· ∈ Set.range q)
  let emb : T ↪ ι := Function.Embedding.subtype (· ∈ T)
  have hred : w ∘ q ∈ punctureLinear C q ↔ w ∘ emb ∈ punctureLinear C emb := by
    simp only [mem_punctureLinear]
    constructor
    · rintro ⟨c, hc, hcw⟩
      refine ⟨c, hc, funext fun ⟨i, hi⟩ => ?_⟩
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hi).2
      exact congrFun hcw j
    · rintro ⟨c, hc, hcw⟩
      refine ⟨c, hc, funext fun j => ?_⟩
      exact congrFun hcw ⟨q j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩⟩
  rw [hred, mem_punctureLinear_iff_forall_shortenLinear_orthogonal]
  constructor
  · intro h v hv hsupp
    let u : T → F := fun x => v x.val
    have hext : extend emb u = v := by
      funext i
      by_cases hi : i ∈ T
      · exact extend_emb emb u ⟨i, hi⟩
      · have hnot : i ∉ Set.range q := fun hmem =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
        rw [hsupp i hnot]
        exact extend_of_notMem emb u fun j hj => hi (hj ▸ j.property)
    have hu : u ∈ shortenLinear (Cslib.BitString.orthogonal C) emb := by
      rw [mem_shortenLinear, hext]
      exact hv
    rw [← hext, extend_eq, dotProduct_extend_zero emb.injective]
    exact h u hu
  · intro h u hu
    rw [← dotProduct_extend_zero emb.injective w u, ← extend_eq]
    refine h (extend emb u) ((mem_shortenLinear _ emb u).mp hu) fun i hi => ?_
    exact extend_of_notMem emb u fun ⟨j, hj⟩ hji => by
      subst hji
      exact hi (Finset.mem_filter.mp hj).2

/-- **Dual-constraint violation characterization for `LinearCheckTester`** (generalizing
[BenSassonHarshaRaskhodnikova2005, Claim 7] to any field `F` and arbitrary query maps):
`L.toTester` rejects `w` on coins `r` iff there exists a dual codeword
`v ∈ Cslib.BitString.orthogonal L.code` supported in `Set.range (L.query r)` with `w ⬝ᵥ v ≠ 0`. -/
theorem LinearCheckTester.not_passes_iff_exists_dual_violation {R : Type*}
    (L : LinearCheckTester ι R Q F) (w : ι → F) (r : R) :
    ¬ L.toTester.Passes w r ↔
      ∃ v ∈ Cslib.BitString.orthogonal L.code,
        (∀ i, i ∉ Set.range (L.query r) → v i = 0) ∧ w ⬝ᵥ v ≠ 0 := by
  rw [LinearCheckTester.passes_toTester, comp_mem_punctureLinear_iff_forall_dotProduct_eq_zero]
  push Not
  rfl

/-- Every rejection of a canonical linear check tester witnesses a violating dual codeword of
Hamming weight at most `|Q|`. -/
theorem LinearCheckTester.exists_dual_violation_hammingNorm_le {R : Type*} [Fintype Q]
    [DecidableEq F] (L : LinearCheckTester ι R Q F) {w : ι → F} {r : R}
    (h : ¬ L.toTester.Passes w r) :
    ∃ v ∈ Cslib.BitString.orthogonal L.code,
      hammingNorm v ≤ Fintype.card Q ∧ w ⬝ᵥ v ≠ 0 := by
  classical
  obtain ⟨v, hv, hsupp, hdot⟩ := (L.not_passes_iff_exists_dual_violation w r).mp h
  refine ⟨v, hv, ?_, hdot⟩
  have hsub : (Finset.univ.filter fun i : ι => v i ≠ 0) ⊆ Finset.univ.image (L.query r) := by
    intro i hi
    have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    exact hvi (hsupp i fun ⟨q, hq⟩ => hnot (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩))
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end DualCharacterization

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-degenerate 3-bit repetition code over `ZMod 2`: `{000, 111}`. -/
private def rep3Code : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {w | w 0 = w 1 ∧ w 1 = w 2}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' a x hx := ⟨by simp [hx.1], by simp [hx.2]⟩

/-- 2-query cyclic adjacent-pair linear check tester for `rep3Code`. -/
private def rep3LinearTester : LinearCheckTester (Fin 3) (Fin 3) (Fin 2) (ZMod 2) where
  code := rep3Code
  query r q := if q = 0 then r else r + 1

private theorem rep3_passes_iff (w : Fin 3 → ZMod 2) (r : Fin 3) :
    rep3LinearTester.toTester.Passes w r ↔ w r = w (r + 1) := by
  simp only [LinearCheckTester.passes_toTester, mem_punctureLinear]
  constructor
  · rintro ⟨c, ⟨hc01, hc12⟩, hcw⟩
    have h0 := congrFun hcw 0
    have h1 := congrFun hcw 1
    simp only [Function.comp_apply, rep3LinearTester, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one] at h0 h1
    rw [← h0, ← h1]
    fin_cases r <;> simp_all
  · intro h
    refine ⟨fun _ => w r, ⟨rfl, rfl⟩, funext fun q => ?_⟩
    fin_cases q
    · rfl
    · change w r = w (if (1 : Fin 2) = 0 then r else r + 1)
      simp [h]

private theorem rep3LinearTester_isStrongLTC :
    rep3LinearTester.toTester.IsStrongLTC (rep3Code : Set (Fin 3 → ZMod 2))
      ⟨0, rep3Code.zero_mem⟩ 1 := by
  classical
  have hC : (rep3Code : Set (Fin 3 → ZMod 2)).Nonempty := ⟨0, rep3Code.zero_mem⟩
  refine ⟨by norm_num, fun w hw => rep3LinearTester.complete hw, fun w => ?_⟩
  rw [one_mul]
  by_cases hw : w ∈ rep3Code
  · rw [Cslib.Hamming.relDistToProperty_of_mem hC hw]
    exact rep3LinearTester.toTester.rejectProb_nonneg w
  · have h01 : hammingDist w (fun _ => (0 : ZMod 2)) ≤ 1 ∨
        hammingDist w (fun _ => (1 : ZMod 2)) ≤ 1 := by
      simp only [hammingDist, Finset.card_filter, Fin.sum_univ_three]
      generalize w 0 = a
      generalize w 1 = b
      generalize w 2 = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    have hdist :
        Cslib.Hamming.relDistToProperty w (rep3Code : Set (Fin 3 → ZMod 2)) hC ≤ 1 / 3 := by
      rcases h01 with h | h
      · refine (Cslib.Hamming.relDistToProperty_le hC (show (fun _ => (0 : ZMod 2)) ∈ rep3Code from
          ⟨rfl, rfl⟩)).trans ?_
        rw [Cslib.Hamming.relDist_eq, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
      · refine (Cslib.Hamming.relDistToProperty_le hC (show (fun _ => (1 : ZMod 2)) ∈ rep3Code from
          ⟨rfl, rfl⟩)).trans ?_
        rw [Cslib.Hamming.relDist_eq, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
    have hrej : (1 / 3 : ℝ) ≤ rep3LinearTester.toTester.rejectProb w := by
      rw [Cslib.PCP.LocalTest.rejectProb_eq_card_div, Fintype.card_fin]
      have hex : ∃ r : Fin 3, ¬ rep3LinearTester.toTester.Passes w r := by
        by_contra hall
        push Not at hall
        exact hw ⟨(rep3_passes_iff w 0).mp (hall 0), (rep3_passes_iff w 1).mp (hall 1)⟩
      obtain ⟨r, hr⟩ := hex
      have hcard : 1 ≤ #{x : Fin 3 | ¬ rep3LinearTester.toTester.Passes w x} :=
        Finset.one_le_card.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    exact hdist.trans hrej

/-- Passing and failing `IsWeakLTC` witnesses at `ε = 1 / 4`: `rep3LinearTester.toTester` is a
`(1 / 4, 1 / 4)`-weak LTC tester, whereas the always-accept tester fails `IsWeakLTC` at `ε = 1 / 4`
for every `δ`. -/
private example (δ : ℝ) :
    rep3LinearTester.toTester.IsWeakLTC (rep3Code : Set (Fin 3 → ZMod 2)) (1 / 4) (1 / 4) ∧
      ¬ ({ query := fun (_ : Unit) (_ : Unit) => (0 : Fin 3), Accepts := fun _ _ => True } :
          Cslib.PCP.LocalTest (Fin 3) Unit Unit (ZMod 2)).IsWeakLTC
          (rep3Code : Set (Fin 3 → ZMod 2)) (1 / 4) δ := by
  refine ⟨?_, fun hT => ?_⟩
  · have hw := rep3LinearTester_isStrongLTC.toIsWeakLTC (ε := 1 / 4) (by norm_num)
    simpa only [one_mul, min_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 1)] using hw
  · let w : Fin 3 → ZMod 2 := Pi.single 0 1
    have hfar : Cslib.Hamming.IsEpsFar w (rep3Code : Set (Fin 3 → ZMod 2)) (1 / 4) := by
      rw [Cslib.Hamming.isEpsFar_iff]
      intro g ⟨hg01, hg12⟩
      rw [Cslib.Hamming.relDist_eq, Fintype.card_fin]
      have h1 : 1 ≤ hammingDist w g := by
        simp only [hammingDist, Finset.card_filter, Fin.sum_univ_three, w]
        have hg : g 1 = g 0 ∧ g 2 = g 0 := ⟨hg01.symm, hg12.symm.trans hg01.symm⟩
        rw [hg.1, hg.2]
        generalize g 0 = b
        fin_cases b <;> decide
      have h1' : (1 : ℝ) ≤ hammingDist w g := by exact_mod_cast h1
      linarith
    have hrej : ({ query := fun (_ : Unit) (_ : Unit) => (0 : Fin 3), Accepts := fun _ _ => True } :
        Cslib.PCP.LocalTest (Fin 3) Unit Unit (ZMod 2)).rejectProb w = 0 :=
      (Cslib.PCP.LocalTest.rejectProb_eq_zero_iff _).mpr fun _ => trivial
    have hsound := hT.sound w hfar
    rw [hrej] at hsound
    linarith [hT.delta_pos]

/-- Failing witness: the trivial always-accept tester fails `IsStrongLTC` for every `ρ` on
`rep3Code`. -/
private example (ρ : ℝ) :
    ¬ ({ query := fun (_ : Unit) (_ : Unit) => (0 : Fin 3), Accepts := fun _ _ => True } :
        Cslib.PCP.LocalTest (Fin 3) Unit Unit (ZMod 2)).IsStrongLTC
        (rep3Code : Set (Fin 3 → ZMod 2)) ⟨0, rep3Code.zero_mem⟩ ρ := by
  intro hT
  let w : Fin 3 → ZMod 2 := Pi.single 0 1
  have hw : w ∉ rep3Code := by
    rintro ⟨h01, -⟩
    have : (1 : ZMod 2) = 0 := by
      simp [w] at h01
    norm_num at this
  have hpos : 0 < Cslib.Hamming.relDistToProperty w (rep3Code : Set (Fin 3 → ZMod 2))
      ⟨0, rep3Code.zero_mem⟩ :=
    lt_of_le_of_ne (Cslib.Hamming.relDistToProperty_nonneg _ _ _)
      (Ne.symm (mt (Cslib.Hamming.relDistToProperty_eq_zero_iff _).mp hw))
  have hrej : ({ query := fun (_ : Unit) (_ : Unit) => (0 : Fin 3), Accepts := fun _ _ => True } :
      Cslib.PCP.LocalTest (Fin 3) Unit Unit (ZMod 2)).rejectProb w = 0 :=
    (Cslib.PCP.LocalTest.rejectProb_eq_zero_iff _).mpr fun _ => trivial
  have hsound := hT.sound w
  rw [hrej] at hsound
  linarith [mul_pos hT.rho_pos hpos]

/-- Boundary witness at `k = 0`: zero repetitions accept every word with probability `1`. -/
private example (w : Fin 3 → ZMod 2) :
    (rep3LinearTester.toTester.repeatAll 0).acceptProb w = 1 ∧
      (rep3LinearTester.toTester.repeatAll 0).rejectProb w = 0 := by
  have ha : (rep3LinearTester.toTester.repeatAll 0).acceptProb w = 1 := by
    rw [Cslib.PCP.LocalTest.acceptProb_repeatAll, pow_zero]
  exact ⟨ha, by rw [Cslib.PCP.LocalTest.rejectProb_eq_one_sub_acceptProb, ha, sub_self]⟩

/-- Dual-violation witness: `Pi.single 0 1` fails coin `0` of `rep3LinearTester`, witnessed by the
dual vector `![1, 1, 0]` of weight `2`. -/
private example :
    ∃ v ∈ Cslib.BitString.orthogonal rep3Code,
      hammingNorm v ≤ 2 ∧ (Pi.single 0 (1 : ZMod 2) : Fin 3 → ZMod 2) ⬝ᵥ v ≠ 0 := by
  have hfail : ¬ rep3LinearTester.toTester.Passes (Pi.single 0 (1 : ZMod 2)) 0 := by
    rw [rep3_passes_iff]
    decide
  simpa only [rep3LinearTester, Fintype.card_fin] using
    rep3LinearTester.exists_dual_violation_hammingNorm_le hfail

end Cslib.Code
