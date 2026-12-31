/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LocallyTestable.Basic
public import CslibFrontier.Foundations.Data.Hamming.PropertyDistance
public import CslibFrontier.Foundations.Data.LocalTest
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robust locally testable codes and Tanner product composition

Formalizes robust local testability and Tanner product code composition on the canonical
`Cslib.PCP.LocalTest` structure after Ben-Sasson and Sudan
[BenSassonSudan2006, Section 2 and Section 4.1]:

1. **Local-view robustness** (`Cslib.PCP.LocalTest.localView`,
   `Cslib.PCP.LocalTest.localViewDist`, `Cslib.PCP.LocalTest.expectedRobustness`,
   `Cslib.PCP.LocalTest.IsRobustTester`): for a non-adaptive local test `T`, the local robustness on
   random coins `r` is the relative Hamming distance from the queried view `T.localView w r` to the
   set `T.acceptedViews r` of views accepted on coins `r` (defaulting to `1` if `T.acceptedViews r`
   is empty, avoiding any `sInf ∅ = 0` junk value). The expected robustness `T.expectedRobustness w`
   is the uniform average over `r : R`, and `T` is `c`-robust for a nonempty code `C` when `0 < c`,
   `T` has perfect completeness on `C`, and
   `relDistToProperty w C hC ≤ c * T.expectedRobustness w`
   [BenSassonSudan2006, Definition 2.2].
2. **Robustness to strong local testability** (`expectedRobustness_le_rejectProb`,
   `IsRobustTester.toIsStrongLTC`, `IsStrongLTC.toIsRobustTester`, and
   `IsRobustTester.repeatAll_ceil_strongLTC`): every `c`-robust tester is `(1 / c)`-strong, and
   repeating it `⌈c⌉₊` times (or any `k ≥ c` times) yields a `(1 / 2)`-strong LTC tester
   [BenSassonSudan2006, Proposition 2.3]. Conversely, every `ρ`-strong `|Q|`-query LTC tester is
   `(|Q| / ρ)`-robust.
3. **Ordered bipartite views, Tanner product codes, and composition**
   (`Cslib.Code.OrderedBipartiteView`, `Cslib.Code.tannerProductCode`,
   `Cslib.Code.tannerProductSubmodule`, `Cslib.Code.OrderedBipartiteView.comp`,
   `Cslib.Code.OrderedBipartiteView.isRobustTester_comp`): composing a `c₁`-robust outer Tanner
   product code with a `c₂`-robust inner Tanner product code yields a `(c₁ * c₂)`-robust tester for
   the composed Tanner product code [BenSassonSudan2006, Lemma 4.1]. For left-regular
   (bi-regular) views `G.IsLeftRegular k`, expected robustness is bounded above by the global
   relative distance `relDistToProperty w (tannerProductCode G C_small) hC`, so `1 ≤ c` for any
   proper bi-regular Tanner product code.

## Main definitions

* `Cslib.PCP.LocalTest.localView`, `Cslib.PCP.LocalTest.acceptedViews`,
  `Cslib.PCP.LocalTest.localViewDist`, `Cslib.PCP.LocalTest.expectedRobustness`: local queried view,
  accepted-view set, per-coin robustness distance, and expected robustness.
* `Cslib.PCP.LocalTest.IsRobustTester`: `c`-robust local testability predicate
  ([BenSassonSudan2006, Definition 2.2]).
* `Cslib.Code.OrderedBipartiteView`, `Cslib.Code.OrderedBipartiteView.tester`,
  `Cslib.Code.OrderedBipartiteView.comp`, `Cslib.Code.OrderedBipartiteView.IsLeftRegular`:
  ordered bipartite view graphs, canonical Tanner testers, composition, and left-regularity.
* `Cslib.Code.tannerProductCode`, `Cslib.Code.tannerProductSubmodule`: general and linear Tanner
  product codes.

## Main results

* `Cslib.PCP.LocalTest.expectedRobustness_le_rejectProb`,
  `Cslib.PCP.LocalTest.rejectProb_div_card_le_expectedRobustness`: two-sided comparison between
  expected robustness and rejection probability.
* `Cslib.PCP.LocalTest.IsRobustTester.toIsStrongLTC`,
  `Cslib.PCP.LocalTest.IsStrongLTC.toIsRobustTester`: conversion between robust testers and strong
  LTC testers.
* `Cslib.PCP.LocalTest.IsRobustTester.repeatAll_strongLTC_of_le`,
  `Cslib.PCP.LocalTest.IsRobustTester.repeatAll_ceil_strongLTC`: repeating a `c`-robust tester
  `⌈c⌉₊` times yields a `(1 / 2)`-strong LTC ([BenSassonSudan2006, Proposition 2.3]).
* `Cslib.Code.tannerProductCode_comp`, `Cslib.Code.tannerProductSubmodule_comp`,
  `Cslib.Code.OrderedBipartiteView.isRobustTester_comp`: composition of `c₁`-robust and
  `c₂`-robust Tanner product codes is `(c₁ * c₂)`-robust ([BenSassonSudan2006, Lemma 4.1]).
* `Cslib.Code.OrderedBipartiteView.IsLeftRegular.sum_hammingDist_neighbor`,
  `Cslib.Code.OrderedBipartiteView.IsLeftRegular.expect_relDist_neighbor`,
  `Cslib.Code.OrderedBipartiteView.IsLeftRegular.expectedRobustness_tester_le_relDistToProperty`,
  `Cslib.Code.OrderedBipartiteView.IsLeftRegular.one_le_of_isRobustTester`: bi-regular distance
  averaging and the upper bound `expectedRobustness ≤ relDistToProperty`.

## References

* [E. Ben-Sasson, M. Sudan, *Robust Locally Testable Codes and Products of
  Codes*][BenSassonSudan2006], ECCC TR04-046, Section 2 (Definition 2.2, Proposition 2.3,
  pp. 3-5) and Section 4.1 (Lemma 4.1, p. 11)
* Directly imports and builds on `CslibFrontier/Foundations/Data/LocalTest.lean` (Bolton Bailey,
  Samuel Schlesinger), `CslibFrontier/Foundations/Data/Hamming/PropertyDistance.lean`
  (Vincent Liew), `CslibFrontier/Foundations/Data/Code/LocallyTestable/Basic.lean`
  (Samuel Schlesinger), `CslibFrontier/Foundations/Data/Finset/Expect.lean` (Samuel Schlesinger),
  and `CslibFrontier/Init.lean` (Samuel Schlesinger).
-/

public section

open Finset
open scoped BigOperators

/-! ### Local views, local view distance, and expected robustness -/

namespace Cslib.PCP.LocalTest

variable {ι ι' R Q α E : Type*} (T : LocalTest ι R Q α)

/-- The **local view** of word `w` read by tester `T` on random coins `r`. -/
def localView (w : ι → α) (r : R) : Q → α :=
  fun q => w (T.query r q)

/-- Evaluating `T.localView w r` at query index `q` gives `w (T.query r q)`. -/
@[simp, scoped grind =]
theorem localView_apply (w : ι → α) (r : R) (q : Q) :
    T.localView w r q = w (T.query r q) := by
  rfl

/-- `T` passes `w` on coins `r` iff `T.Accepts r` holds of `T.localView w r`. -/
@[scoped grind =]
theorem passes_iff_accepts_localView (w : ι → α) (r : R) :
    T.Passes w r ↔ T.Accepts r (T.localView w r) :=
  T.passes_iff w r

/-- Renaming coordinates composes with `localView`. -/
@[simp, scoped grind =]
theorem localView_map (f : ι → ι') (w : ι' → α) (r : R) :
    (T.map f).localView w r = T.localView (w ∘ f) r :=
  funext fun q => by simp only [localView_apply, map_query, Function.comp_apply]

/-- Local view of a uniform mixture on `(e, r)` equals that of component `T e` on `r`. -/
@[simp, scoped grind =]
theorem localView_mix (T : E → LocalTest ι R Q α) (w : ι → α) (p : E × R) :
    (mix T).localView w p = (T p.1).localView w p.2 :=
  funext fun q => by simp only [localView_apply, mix_query]

/-- The set of local views accepted by tester `T` on random coins `r`. -/
def acceptedViews (r : R) : Set (Q → α) :=
  {a | T.Accepts r a}

/-- Membership in `T.acceptedViews r` is `T.Accepts r`. -/
@[simp, scoped grind =]
theorem mem_acceptedViews (r : R) (a : Q → α) :
    a ∈ T.acceptedViews r ↔ T.Accepts r a := by
  rfl

/-- `T.localView w r` lies in `T.acceptedViews r` iff `T.Passes w r`. -/
@[scoped grind =]
theorem localView_mem_acceptedViews_iff (w : ι → α) (r : R) :
    T.localView w r ∈ T.acceptedViews r ↔ T.Passes w r :=
  (T.mem_acceptedViews r _).trans (T.passes_iff_accepts_localView w r).symm

/-- Accepted views are unchanged by coordinate renaming. -/
@[simp, scoped grind =]
theorem acceptedViews_map (f : ι → ι') (r : R) :
    (T.map f).acceptedViews r = T.acceptedViews r := by
  ext a
  simp only [mem_acceptedViews, map_accepts]

/-- Accepted views of a uniform mixture on `(e, r)` equal those of `T e` on `r`. -/
@[simp, scoped grind =]
theorem acceptedViews_mix (T : E → LocalTest ι R Q α) (p : E × R) :
    (mix T).acceptedViews p = (T p.1).acceptedViews p.2 := by
  ext a
  simp only [mem_acceptedViews, mix_accepts]

/-- The **local view distance** (per-coin robustness) of `T` on word `w` and random coins `r`:
the relative Hamming distance from `T.localView w r` to `T.acceptedViews r` when `T.acceptedViews r`
is nonempty, and `1` when `T.acceptedViews r` is empty (preventing an `sInf ∅ = 0` junk value)
[BenSassonSudan2006, Definition 2.2]. -/
noncomputable def localViewDist [Fintype Q] [DecidableEq α] (w : ι → α) (r : R) : ℝ :=
  open scoped Classical in
  if h : (T.acceptedViews r).Nonempty then
    Cslib.Hamming.relDistToProperty (T.localView w r) (T.acceptedViews r) h
  else
    1

section LocalViewDist

variable [Fintype Q] [DecidableEq α]

/-- When `T.acceptedViews r` is nonempty, `localViewDist` is `Cslib.Hamming.relDistToProperty`. -/
theorem localViewDist_eq_relDistToProperty (w : ι → α) {r : R}
    (h : (T.acceptedViews r).Nonempty) :
    T.localViewDist w r = Cslib.Hamming.relDistToProperty (T.localView w r) (T.acceptedViews r) h :=
  dite_eq_left h

/-- When `T.acceptedViews r` is empty, `localViewDist` equals `1`. -/
theorem localViewDist_of_empty (w : ι → α) {r : R} (h : T.acceptedViews r = ∅) :
    T.localViewDist w r = 1 :=
  dite_eq_right (by simp only [h, Set.not_nonempty_empty, not_false_eq_true])

/-- Local view distance is nonnegative. -/
theorem localViewDist_nonneg (w : ι → α) (r : R) : 0 ≤ T.localViewDist w r := by
  by_cases h : (T.acceptedViews r).Nonempty
  · rw [T.localViewDist_eq_relDistToProperty w h]
    exact Cslib.Hamming.relDistToProperty_nonneg _ _ h
  · rw [T.localViewDist_of_empty w (Set.not_nonempty_iff_eq_empty.mp h)]
    norm_num

/-- Local view distance is at most `1`. -/
theorem localViewDist_le_one (w : ι → α) (r : R) : T.localViewDist w r ≤ 1 := by
  by_cases h : (T.acceptedViews r).Nonempty
  · rw [T.localViewDist_eq_relDistToProperty w h]
    exact Cslib.Hamming.relDistToProperty_le_one _ h
  · rw [T.localViewDist_of_empty w (Set.not_nonempty_iff_eq_empty.mp h)]

scoped grind_pattern localViewDist_nonneg => T.localViewDist w r
scoped grind_pattern localViewDist_le_one => T.localViewDist w r

/-- Local view distance vanishes iff the tester passes on coins `r`. -/
theorem localViewDist_eq_zero_iff (w : ι → α) (r : R) :
    T.localViewDist w r = 0 ↔ T.Passes w r := by
  by_cases h : (T.acceptedViews r).Nonempty
  · rw [T.localViewDist_eq_relDistToProperty w h,
      Cslib.Hamming.relDistToProperty_eq_zero_iff h, localView_mem_acceptedViews_iff]
  · have hemp : T.acceptedViews r = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [T.localViewDist_of_empty w hemp, ← localView_mem_acceptedViews_iff, hemp]
    simp only [one_ne_zero, Set.mem_empty_iff_false]

/-- Passing on coins `r` implies `localViewDist = 0`. -/
theorem localViewDist_of_passes {w : ι → α} {r : R} (h : T.Passes w r) :
    T.localViewDist w r = 0 :=
  (T.localViewDist_eq_zero_iff w r).mpr h

/-- Local view distance is at most the relative Hamming distance to any accepted view. -/
theorem localViewDist_le_relDist {w : ι → α} {r : R} {a : Q → α} (ha : T.Accepts r a) :
    T.localViewDist w r ≤ Cslib.Hamming.relDist (T.localView w r) a := by
  have hne : (T.acceptedViews r).Nonempty := ⟨a, (T.mem_acceptedViews r a).mpr ha⟩
  rw [T.localViewDist_eq_relDistToProperty w hne]
  exact Cslib.Hamming.relDistToProperty_le hne ((T.mem_acceptedViews r a).mpr ha)

/-- Pointwise comparison with the rejection indicator: `localViewDist ≤ if Passes then 0 else 1`. -/
theorem localViewDist_le_ite_passes (w : ι → α) (r : R) :
    T.localViewDist w r ≤ open scoped Classical in if T.Passes w r then (0 : ℝ) else 1 := by
  classical
  by_cases hp : T.Passes w r
  · rw [ite_eq_left hp, T.localViewDist_of_passes hp]
  · rw [ite_eq_right hp]
    exact T.localViewDist_le_one w r

/-- On a nonempty query set `Q`, every rejection incurs local view distance at least `1 / |Q|`. -/
theorem inv_card_le_localViewDist_of_not_passes [Nonempty Q] {w : ι → α} {r : R}
    (h : ¬ T.Passes w r) :
    (1 : ℝ) / Fintype.card Q ≤ T.localViewDist w r := by
  by_cases hne : (T.acceptedViews r).Nonempty
  · rw [T.localViewDist_eq_relDistToProperty w hne, Cslib.Hamming.relDistToProperty_eq]
    have hnotmem : T.localView w r ∉ T.acceptedViews r :=
      mt (T.localView_mem_acceptedViews_iff w r).mp h
    have hnz : Cslib.Hamming.distToProperty (T.localView w r) (T.acceptedViews r) hne ≠ 0 :=
      mt (Cslib.Hamming.distToProperty_eq_zero_iff hne).mp hnotmem
    have h1 : 1 ≤ Cslib.Hamming.distToProperty (T.localView w r) (T.acceptedViews r) hne :=
      Nat.one_le_iff_ne_zero.mpr hnz
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _)
  · rw [T.localViewDist_of_empty w (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos (α := Q)) (Nat.cast_nonneg _)

/-- Renaming coordinates commutes with `localViewDist`. -/
@[simp, scoped grind =]
theorem localViewDist_map (f : ι → ι') (w : ι' → α) (r : R) :
    (T.map f).localViewDist w r = T.localViewDist (w ∘ f) r := by
  by_cases h : (T.acceptedViews r).Nonempty
  · have h' : ((T.map f).acceptedViews r).Nonempty := by
      rw [acceptedViews_map]
      exact h
    rw [(T.map f).localViewDist_eq_relDistToProperty w h',
      T.localViewDist_eq_relDistToProperty (w ∘ f) h]
    simp only [localView_map, acceptedViews_map]
  · have hemp : T.acceptedViews r = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [(T.map f).localViewDist_of_empty w (by rw [acceptedViews_map, hemp]),
      T.localViewDist_of_empty (w ∘ f) hemp]

/-- Local view distance of a uniform mixture on `(e, r)` equals that of `T e` on `r`. -/
@[simp, scoped grind =]
theorem localViewDist_mix (T : E → LocalTest ι R Q α) (w : ι → α) (p : E × R) :
    (mix T).localViewDist w p = (T p.1).localViewDist w p.2 := by
  by_cases h : ((T p.1).acceptedViews p.2).Nonempty
  · have h' : ((mix T).acceptedViews p).Nonempty := by
      rw [acceptedViews_mix]
      exact h
    rw [(mix T).localViewDist_eq_relDistToProperty w h',
      (T p.1).localViewDist_eq_relDistToProperty w h]
    simp only [localView_mix, acceptedViews_mix]
  · have hemp : (T p.1).acceptedViews p.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [(mix T).localViewDist_of_empty w (by rw [acceptedViews_mix, hemp]),
      (T p.1).localViewDist_of_empty w hemp]

/-- The **expected robustness** of `T` on word `w`: the uniform expectation of `T.localViewDist w r`
over random coins `r : R` [BenSassonSudan2006, Definition 2.2]. -/
noncomputable def expectedRobustness [Fintype R] (w : ι → α) : ℝ :=
  𝔼 r, T.localViewDist w r

/-- Formula for `expectedRobustness`. -/
theorem expectedRobustness_eq [Fintype R] (w : ι → α) :
    T.expectedRobustness w = 𝔼 r, T.localViewDist w r := by
  rfl

/-- Expected robustness is nonnegative. -/
theorem expectedRobustness_nonneg [Fintype R] (w : ι → α) : 0 ≤ T.expectedRobustness w :=
  expect_nonneg fun r _ => T.localViewDist_nonneg w r

/-- Expected robustness is at most `1`. -/
theorem expectedRobustness_le_one [Fintype R] (w : ι → α) : T.expectedRobustness w ≤ 1 := by
  rcases isEmpty_or_nonempty R with hemp | hne
  · simp only [expectedRobustness_eq, Finset.univ_eq_empty, Finset.expect_empty, zero_le_one]
  · exact expect_le Finset.univ_nonempty fun r _ => T.localViewDist_le_one w r

scoped grind_pattern expectedRobustness_nonneg => T.expectedRobustness w
scoped grind_pattern expectedRobustness_le_one => T.expectedRobustness w

/-- **Expected robustness is at most rejection probability**:
`T.expectedRobustness w ≤ T.rejectProb w` [BenSassonSudan2006, Section 2]. -/
theorem expectedRobustness_le_rejectProb [Fintype R] (w : ι → α) :
    T.expectedRobustness w ≤ T.rejectProb w := by
  classical
  rw [expectedRobustness_eq, rejectProb_eq]
  exact expect_le_expect fun r _ => T.localViewDist_le_ite_passes w r

/-- On a nonempty query set `Q`, rejection probability divided by `|Q|` is at most expected
robustness: `T.rejectProb w / |Q| ≤ T.expectedRobustness w`. -/
theorem rejectProb_div_card_le_expectedRobustness [Fintype R] [Nonempty Q] (w : ι → α) :
    T.rejectProb w / Fintype.card Q ≤ T.expectedRobustness w := by
  classical
  rw [expectedRobustness_eq, rejectProb_eq, expect_div]
  refine expect_le_expect fun r _ => ?_
  by_cases hp : T.Passes w r
  · rw [ite_eq_left hp, zero_div]
    exact T.localViewDist_nonneg w r
  · rw [ite_eq_right hp]
    exact T.inv_card_le_localViewDist_of_not_passes hp

/-- Expected robustness vanishes iff the tester passes on every random coin string. -/
theorem expectedRobustness_eq_zero_iff [Fintype R] {w : ι → α} :
    T.expectedRobustness w = 0 ↔ ∀ r, T.Passes w r := by
  rcases isEmpty_or_nonempty R with hemp | hne
  · simp only [expectedRobustness_eq, Finset.univ_eq_empty, Finset.expect_empty, true_iff]
    exact fun r => hemp.elim r
  · constructor
    · intro h r
      rw [← T.localViewDist_eq_zero_iff w r]
      rw [expectedRobustness_eq, Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at h
      have hcard : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsum : ∑ x : R, T.localViewDist w x = 0 := h.resolve_right hcard
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => T.localViewDist_nonneg w x).mp hsum r
        (Finset.mem_univ r)
    · intro h
      rw [expectedRobustness_eq]
      have h0 : ∀ r : R, T.localViewDist w r = 0 := fun r => T.localViewDist_of_passes (h r)
      simp only [h0, Finset.expect_const_zero]

/-- Expected robustness of `T.map f` equals that of `T` on `w ∘ f`. -/
@[simp, scoped grind =]
theorem expectedRobustness_map [Fintype R] (f : ι → ι') (w : ι' → α) :
    (T.map f).expectedRobustness w = T.expectedRobustness (w ∘ f) := by
  simp only [expectedRobustness_eq, localViewDist_map]

/-- Expected robustness of a uniform mixture is the average of the component expected robustnesses.
-/
@[simp, scoped grind =]
theorem expectedRobustness_mix [Fintype R] [Fintype E]
    (T : E → LocalTest ι R Q α) (w : ι → α) :
    (mix T).expectedRobustness w = 𝔼 e, (T e).expectedRobustness w := by
  simp only [expectedRobustness_eq, Fintype.expect_prod_type, localViewDist_mix]

end LocalViewDist

/-! ### `c`-robust testers and BSS06 Proposition 2.3 -/

section RobustTester

variable [Fintype ι] [Fintype R] [Fintype Q] [DecidableEq α]

/-- A non-adaptive local test `T` is a **`c`-robust tester** for a nonempty code `C` when `0 < c`,
every codeword is accepted with probability `1`, and every word `w` satisfies
`relDistToProperty w C hC ≤ c * T.expectedRobustness w`
[BenSassonSudan2006, Definition 2.2]. -/
structure IsRobustTester (T : LocalTest ι R Q α) (C : Set (ι → α))
    (hC : C.Nonempty) (c : ℝ) : Prop where
  /-- Positivity of the robustness constant `c`. -/
  c_pos : 0 < c
  /-- One-sided completeness: every codeword is accepted with probability `1`. -/
  complete : ∀ w ∈ C, T.acceptProb w = 1
  /-- Robustness inequality: global relative distance to `C` is at most `c` times expected
  local-view robustness. -/
  robust : ∀ w : ι → α,
    Cslib.Hamming.relDistToProperty w C hC ≤ c * T.expectedRobustness w

/-- Any robust tester has a nonempty coin space. -/
theorem IsRobustTester.nonempty_rand {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {c : ℝ} (hT : T.IsRobustTester C hC c) :
    Nonempty R := by
  obtain ⟨w, hw⟩ := hC
  exact T.nonempty_of_acceptProb_pos (hT.complete w hw ▸ zero_lt_one)

/-- Increasing the robustness constant preserves `IsRobustTester`. -/
theorem IsRobustTester.mono {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {c c' : ℝ}
    (hT : T.IsRobustTester C hC c) (hle : c ≤ c') :
    T.IsRobustTester C hC c' where
  c_pos := lt_of_lt_of_le hT.c_pos hle
  complete := hT.complete
  robust w :=
    (hT.robust w).trans (mul_le_mul_of_nonneg_right hle (T.expectedRobustness_nonneg w))

/-- Every `c`-robust tester is a `(1 / c)`-strong LTC tester
[BenSassonSudan2006, Section 2]. -/
theorem IsRobustTester.toIsStrongLTC {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {c : ℝ} (hT : T.IsRobustTester C hC c) :
    T.IsStrongLTC C hC (1 / c) where
  rho_pos := one_div_pos.mpr hT.c_pos
  complete := hT.complete
  sound w := by
    have h1 : (1 / c) * Cslib.Hamming.relDistToProperty w C hC ≤ T.expectedRobustness w := by
      rw [one_div_mul_eq_div, div_le_iff₀ hT.c_pos]
      simpa only [mul_comm] using hT.robust w
    exact h1.trans (T.expectedRobustness_le_rejectProb w)

/-- Conversely, every `ρ`-strong `|Q|`-query LTC tester (with nonempty `Q`) is `(|Q| / ρ)`-robust.
-/
theorem IsStrongLTC.toIsRobustTester [Nonempty Q] {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {ρ : ℝ} (hT : T.IsStrongLTC C hC ρ) :
    T.IsRobustTester C hC (Fintype.card Q / ρ) where
  c_pos := div_pos (by exact_mod_cast Fintype.card_pos (α := Q)) hT.rho_pos
  complete := hT.complete
  robust w := by
    have hq : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
    have h1 : Cslib.Hamming.relDistToProperty w C hC ≤ T.rejectProb w / ρ := by
      rw [le_div_iff₀ hT.rho_pos, mul_comm]
      exact hT.sound w
    have h2 : T.rejectProb w ≤ Fintype.card Q * T.expectedRobustness w := by
      rw [← div_le_iff₀' hq]
      exact T.rejectProb_div_card_le_expectedRobustness w
    calc Cslib.Hamming.relDistToProperty w C hC
        ≤ T.rejectProb w / ρ := h1
      _ ≤ (Fintype.card Q * T.expectedRobustness w) / ρ :=
          div_le_div_of_nonneg_right h2 hT.rho_pos.le
      _ = (Fintype.card Q / ρ) * T.expectedRobustness w := by ring

/-- **BSS06 Proposition 2.3 (general repetition count)** [BenSassonSudan2006, Proposition 2.3,
pp. 3-4]: repeating a `c`-robust tester `k` times independently for any `k ≥ c` yields a
`(1 / 2)`-strong LTC tester. -/
theorem IsRobustTester.repeatAll_strongLTC_of_le {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {c : ℝ} (hT : T.IsRobustTester C hC c)
    {k : ℕ} (hk : c ≤ k) :
    (T.repeatAll k).IsStrongLTC C hC (1 / 2) := by
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk
    linarith [hT.c_pos]
  have hrep := hT.toIsStrongLTC.repeatAll hk1
  refine hrep.mono (by norm_num) ?_
  have hkc : 1 ≤ (k : ℝ) * (1 / c) := by
    rw [mul_one_div, one_le_div hT.c_pos]
    exact hk
  have hden : 0 < 1 + (k : ℝ) * (1 / c) := by linarith
  rw [div_le_div_iff₀ (by norm_num) hden]
  linarith

/-- **BSS06 Proposition 2.3** [BenSassonSudan2006, Proposition 2.3, pp. 3-4]: repeating a `c`-robust
tester `⌈c⌉₊` times independently yields a `(1 / 2)`-strong LTC tester. -/
theorem IsRobustTester.repeatAll_ceil_strongLTC {T : LocalTest ι R Q α}
    {C : Set (ι → α)} {hC : C.Nonempty} {c : ℝ} (hT : T.IsRobustTester C hC c) :
    (T.repeatAll ⌈c⌉₊).IsStrongLTC C hC (1 / 2) :=
  hT.repeatAll_strongLTC_of_le (Nat.le_ceil c)

end RobustTester

end Cslib.PCP.LocalTest

/-! ### Ordered bipartite views, Tanner product codes, and BSS06 Lemma 4.1 -/

namespace Cslib.Code

/-- An **ordered bipartite view graph** with left vertices (codeword coordinates) `L`, right
vertices (local views / checks) `R`, and right-degree port index `D`: each right vertex `r : R`
reads the ordered tuple `fun d => w (neighbor r d)` of left symbols
[BenSassonSudan2006, Section 2, p. 5]. -/
structure OrderedBipartiteView (L R D : Type*) where
  /-- Left vertex incident to right vertex `r` at port `d`. -/
  neighbor : R → D → L

/-- The **Tanner product code** `tannerProductCode G C_small` consists of all words `w : L → α`
whose local view `fun d => w (G.neighbor r d)` at every right vertex `r : R` belongs to `C_small`
[BenSassonSudan2006, Section 2, p. 5]. -/
def tannerProductCode {L R D α : Type*} (G : OrderedBipartiteView L R D)
    (C_small : Set (D → α)) : Set (L → α) :=
  {w | ∀ r : R, (fun d => w (G.neighbor r d)) ∈ C_small}

/-- Membership characterization for `tannerProductCode`. -/
@[simp, scoped grind =]
theorem mem_tannerProductCode {L R D α : Type*} {G : OrderedBipartiteView L R D}
    {C_small : Set (D → α)} {w : L → α} :
    w ∈ tannerProductCode G C_small ↔ ∀ r : R, (fun d => w (G.neighbor r d)) ∈ C_small := by
  rfl

/-- The **linear Tanner product code** when `C_small` is a submodule of `D → M`. -/
def tannerProductSubmodule {L R D S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (G : OrderedBipartiteView L R D) (C_small : Submodule S (D → M)) :
    Submodule S (L → M) where
  carrier := tannerProductCode G (C_small : Set (D → M))
  zero_mem' _ := C_small.zero_mem
  add_mem' hx hy r := C_small.add_mem (hx r) (hy r)
  smul_mem' a _ hx r := C_small.smul_mem a (hx r)

/-- Membership characterization for `tannerProductSubmodule`. -/
@[simp, scoped grind =]
theorem mem_tannerProductSubmodule {L R D S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    {G : OrderedBipartiteView L R D} {C_small : Submodule S (D → M)} {w : L → M} :
    w ∈ tannerProductSubmodule G C_small ↔ ∀ r : R, (fun d => w (G.neighbor r d)) ∈ C_small := by
  rfl

/-- Coercing `tannerProductSubmodule G C_small` to a set yields `tannerProductCode`. -/
@[simp, scoped grind =]
theorem coe_tannerProductSubmodule {L R D S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (G : OrderedBipartiteView L R D) (C_small : Submodule S (D → M)) :
    (tannerProductSubmodule G C_small : Set (L → M)) =
      tannerProductCode G (C_small : Set (D → M)) := by
  rfl

namespace OrderedBipartiteView

variable {L R D R₁ D₁ R₂ D₂ α : Type*}

/-- The canonical non-adaptive local tester of an ordered bipartite view `G` with small code
`C_small`: on random right vertex `r : R`, query `G.neighbor r` and accept iff the view lies in
`C_small` [BenSassonSudan2006, Section 2, p. 5]. -/
def tester (G : OrderedBipartiteView L R D) (C_small : Set (D → α)) :
    Cslib.PCP.LocalTest L R D α where
  query := G.neighbor
  Accepts _ a := a ∈ C_small

/-- Query coordinates of `G.tester C_small`. -/
@[simp, scoped grind =]
theorem tester_query (G : OrderedBipartiteView L R D) (C_small : Set (D → α)) (r : R) (d : D) :
    (G.tester C_small).query r d = G.neighbor r d := by
  rfl

/-- Acceptance predicate of `G.tester C_small`. -/
@[simp, scoped grind =]
theorem tester_accepts (G : OrderedBipartiteView L R D) (C_small : Set (D → α))
    (r : R) (a : D → α) :
    (G.tester C_small).Accepts r a ↔ a ∈ C_small := by
  rfl

/-- `G.tester C_small` passes `w` at right vertex `r` iff the view lies in `C_small`. -/
@[simp, scoped grind =]
theorem passes_tester (G : OrderedBipartiteView L R D) (C_small : Set (D → α))
    (w : L → α) (r : R) :
    (G.tester C_small).Passes w r ↔ (fun d => w (G.neighbor r d)) ∈ C_small := by
  simp only [Cslib.PCP.LocalTest.passes_iff, tester_accepts, tester_query]

/-- Accepted views of `G.tester C_small` at any right vertex equal `C_small`. -/
@[simp, scoped grind =]
theorem acceptedViews_tester (G : OrderedBipartiteView L R D) (C_small : Set (D → α)) (r : R) :
    (G.tester C_small).acceptedViews r = C_small := by
  rfl

/-- Automatic completeness of `G.tester C_small` on `tannerProductCode G C_small`. -/
theorem tester_complete [Fintype R] [Nonempty R] (G : OrderedBipartiteView L R D)
    (C_small : Set (D → α)) {w : L → α} (hw : w ∈ tannerProductCode G C_small) :
    (G.tester C_small).acceptProb w = 1 :=
  (G.tester C_small).acceptProb_eq_one_iff.mpr fun r =>
    (passes_tester G C_small w r).mpr (mem_tannerProductCode.mp hw r)

/-- Local view distance of `G.tester C_small` when `C_small` is nonempty. -/
theorem localViewDist_tester [Fintype D] [DecidableEq α] (G : OrderedBipartiteView L R D)
    {C_small : Set (D → α)} (hS : C_small.Nonempty) (w : L → α) (r : R) :
    (G.tester C_small).localViewDist w r =
      Cslib.Hamming.relDistToProperty (fun d => w (G.neighbor r d)) C_small hS :=
  (G.tester C_small).localViewDist_eq_relDistToProperty w hS

/-- Codeword-translation invariance of `localViewDist` for linear Tanner product codes. -/
@[scoped grind =]
theorem localViewDist_tester_add_of_mem {S M : Type*} [Fintype D] [Ring S] [AddCommGroup M]
    [Module S M] [DecidableEq M] (G : OrderedBipartiteView L R D)
    (C_small : Submodule S (D → M)) (w : L → M) {c : L → M}
    (hc : c ∈ tannerProductSubmodule G C_small) (r : R) :
    (G.tester (C_small : Set (D → M))).localViewDist (w + c) r =
      (G.tester (C_small : Set (D → M))).localViewDist w r := by
  have hS : (C_small : Set (D → M)).Nonempty := ⟨0, C_small.zero_mem⟩
  rw [localViewDist_tester G hS, localViewDist_tester G hS]
  have hadd : (fun d => (w + c) (G.neighbor r d)) =
      (fun d => w (G.neighbor r d)) + (fun d => c (G.neighbor r d)) := rfl
  rw [hadd]
  exact relDistToProperty_add_of_mem C_small _ (mem_tannerProductSubmodule.mp hc r)

/-- Codeword-translation invariance of `expectedRobustness` for linear Tanner product codes. -/
@[scoped grind =]
theorem expectedRobustness_tester_add_of_mem {S M : Type*} [Fintype R] [Fintype D] [Ring S]
    [AddCommGroup M] [Module S M] [DecidableEq M] (G : OrderedBipartiteView L R D)
    (C_small : Submodule S (D → M)) (w : L → M) {c : L → M}
    (hc : c ∈ tannerProductSubmodule G C_small) :
    (G.tester (C_small : Set (D → M))).expectedRobustness (w + c) =
      (G.tester (C_small : Set (D → M))).expectedRobustness w := by
  simp only [Cslib.PCP.LocalTest.expectedRobustness_eq,
    localViewDist_tester_add_of_mem G C_small w hc]

/-- **Composition of ordered bipartite views** `G₁.comp G₂`: given `G₁` mapping right views
`R₁ × D₁ → L` and `G₂` mapping right views `R₂ × D₂ → D₁`, the composed view maps
`(R₁ × R₂) × D₂ → L` via `(r₁, r₂, d₂) ↦ G₁.neighbor r₁ (G₂.neighbor r₂ d₂)`
[BenSassonSudan2006, Section 4.1, p. 11]. -/
def comp (G₁ : OrderedBipartiteView L R₁ D₁) (G₂ : OrderedBipartiteView D₁ R₂ D₂) :
    OrderedBipartiteView L (R₁ × R₂) D₂ where
  neighbor r d₂ := G₁.neighbor r.1 (G₂.neighbor r.2 d₂)

/-- Neighbor function of `G₁.comp G₂`. -/
@[simp, scoped grind =]
theorem comp_neighbor (G₁ : OrderedBipartiteView L R₁ D₁) (G₂ : OrderedBipartiteView D₁ R₂ D₂)
    (r : R₁ × R₂) (d₂ : D₂) :
    (G₁.comp G₂).neighbor r d₂ = G₁.neighbor r.1 (G₂.neighbor r.2 d₂) := by
  rfl

/-- Composing Tanner product codes matches iterating `tannerProductCode`
[BenSassonSudan2006, Section 4.1, p. 11]. -/
@[simp, scoped grind =]
theorem _root_.Cslib.Code.tannerProductCode_comp
    (G₁ : OrderedBipartiteView L R₁ D₁) (G₂ : OrderedBipartiteView D₁ R₂ D₂)
    (C₂ : Set (D₂ → α)) :
    tannerProductCode (G₁.comp G₂) C₂ = tannerProductCode G₁ (tannerProductCode G₂ C₂) := by
  ext w
  simp only [mem_tannerProductCode, comp_neighbor, Prod.forall]

/-- Linear Tanner product submodule compatibility under view composition. -/
@[simp, scoped grind =]
theorem _root_.Cslib.Code.tannerProductSubmodule_comp {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] (G₁ : OrderedBipartiteView L R₁ D₁) (G₂ : OrderedBipartiteView D₁ R₂ D₂)
    (C₂ : Submodule S (D₂ → M)) :
    tannerProductSubmodule (G₁.comp G₂) C₂ =
      tannerProductSubmodule G₁ (tannerProductSubmodule G₂ C₂) := by
  ext w
  simp only [mem_tannerProductSubmodule, comp_neighbor, Prod.forall]

/-- Per-view local distance of the composed tester equals the inner local view distance applied to
the outer local view. -/
@[simp, scoped grind =]
theorem localViewDist_tester_comp [Fintype D₂] [DecidableEq α]
    (G₁ : OrderedBipartiteView L R₁ D₁) (G₂ : OrderedBipartiteView D₁ R₂ D₂)
    (C₂ : Set (D₂ → α)) (w : L → α) (p : R₁ × R₂) :
    ((G₁.comp G₂).tester C₂).localViewDist w p =
      (G₂.tester C₂).localViewDist (fun d₁ => w (G₁.neighbor p.1 d₁)) p.2 := by
  rfl

/-- Expected robustness of the composed tester is the outer expectation of the inner expected
robustness. -/
theorem expectedRobustness_tester_comp [Fintype R₁] [Fintype R₂] [Fintype D₂] [DecidableEq α]
    (G₁ : OrderedBipartiteView L R₁ D₁) (G₂ : OrderedBipartiteView D₁ R₂ D₂)
    (C₂ : Set (D₂ → α)) (w : L → α) :
    ((G₁.comp G₂).tester C₂).expectedRobustness w =
      𝔼 r₁ : R₁, (G₂.tester C₂).expectedRobustness (fun d₁ => w (G₁.neighbor r₁ d₁)) := by
  simp only [Cslib.PCP.LocalTest.expectedRobustness_eq, Fintype.expect_prod_type,
    localViewDist_tester_comp]

/-- **BSS06 Lemma 4.1 (Composition of robust Tanner product codes)**
[BenSassonSudan2006, Lemma 4.1, p. 11]: if `G₁.tester (tannerProductCode G₂ C₂)` is `c₁`-robust
for `tannerProductCode G₁ (tannerProductCode G₂ C₂)` and `G₂.tester C₂` is `c₂`-robust for
`tannerProductCode G₂ C₂`, then `(G₁.comp G₂).tester C₂` is `(c₁ * c₂)`-robust for
`tannerProductCode (G₁.comp G₂) C₂`. -/
theorem isRobustTester_comp [Fintype L] [Fintype R₁] [Fintype D₁] [Fintype R₂] [Fintype D₂]
    [DecidableEq α]
    (G₁ : OrderedBipartiteView L R₁ D₁) (G₂ : OrderedBipartiteView D₁ R₂ D₂)
    (C₂ : Set (D₂ → α))
    {hC : (tannerProductCode G₁ (tannerProductCode G₂ C₂)).Nonempty}
    {hC₁ : (tannerProductCode G₂ C₂).Nonempty}
    {c₁ c₂ : ℝ}
    (h₁ : (G₁.tester (tannerProductCode G₂ C₂)).IsRobustTester
      (tannerProductCode G₁ (tannerProductCode G₂ C₂)) hC c₁)
    (h₂ : (G₂.tester C₂).IsRobustTester (tannerProductCode G₂ C₂) hC₁ c₂) :
    ((G₁.comp G₂).tester C₂).IsRobustTester
      (tannerProductCode (G₁.comp G₂) C₂)
      (by rwa [tannerProductCode_comp]) (c₁ * c₂) where
  c_pos := mul_pos h₁.c_pos h₂.c_pos
  complete w hw := by
    have : Nonempty R₁ := h₁.nonempty_rand
    have : Nonempty R₂ := h₂.nonempty_rand
    exact (G₁.comp G₂).tester_complete C₂ hw
  robust w := by
    have hcomp : tannerProductCode (G₁.comp G₂) C₂ =
        tannerProductCode G₁ (tannerProductCode G₂ C₂) := tannerProductCode_comp G₁ G₂ C₂
    have hCcomp : (tannerProductCode (G₁.comp G₂) C₂).Nonempty := by rwa [hcomp]
    have hdist : Cslib.Hamming.relDistToProperty w (tannerProductCode (G₁.comp G₂) C₂) hCcomp =
        Cslib.Hamming.relDistToProperty w (tannerProductCode G₁ (tannerProductCode G₂ C₂)) hC := by
      refine le_antisymm ?_ ?_
      · obtain ⟨g, hg, hwg⟩ := Cslib.Hamming.exists_mem_relDist_eq_relDistToProperty w hC
        exact (Cslib.Hamming.relDistToProperty_le hCcomp (hcomp.symm ▸ hg)).trans_eq hwg
      · obtain ⟨g, hg, hwg⟩ := Cslib.Hamming.exists_mem_relDist_eq_relDistToProperty w hCcomp
        exact (Cslib.Hamming.relDistToProperty_le hC (hcomp ▸ hg)).trans_eq hwg
    rw [hdist, expectedRobustness_tester_comp]
    have hexp : (G₁.tester (tannerProductCode G₂ C₂)).expectedRobustness w ≤
        c₂ * 𝔼 r₁ : R₁, (G₂.tester C₂).expectedRobustness (fun d₁ => w (G₁.neighbor r₁ d₁)) := by
      rw [Cslib.PCP.LocalTest.expectedRobustness_eq, mul_expect]
      refine expect_le_expect fun r₁ _ => ?_
      rw [localViewDist_tester G₁ hC₁]
      exact h₂.robust (fun d₁ => w (G₁.neighbor r₁ d₁))
    calc Cslib.Hamming.relDistToProperty w (tannerProductCode G₁ (tannerProductCode G₂ C₂)) hC
        ≤ c₁ * (G₁.tester (tannerProductCode G₂ C₂)).expectedRobustness w := h₁.robust w
      _ ≤ c₁ * (c₂ * 𝔼 r₁ : R₁,
            (G₂.tester C₂).expectedRobustness (fun d₁ => w (G₁.neighbor r₁ d₁))) :=
          mul_le_mul_of_nonneg_left hexp h₁.c_pos.le
      _ = c₁ * c₂ * 𝔼 r₁ : R₁,
            (G₂.tester C₂).expectedRobustness (fun d₁ => w (G₁.neighbor r₁ d₁)) := by
          ring

/-! ### Left-regular (bi-regular) views and the robustness upper bound -/

/-- An ordered bipartite view `G` is **left-regular of degree `k`** when every left vertex `i : L`
appears in exactly `k` right-view slots `(r, d) : R × D`. Because every right vertex has degree
`|D|`, left-regularity makes `G` bi-regular [BenSassonSudan2006, Section 2]. -/
def IsLeftRegular [Fintype R] [Fintype D] [DecidableEq L]
    (G : OrderedBipartiteView L R D) (k : ℕ) : Prop :=
  ∀ i : L, #(Finset.univ.filter fun p : R × D => G.neighbor p.1 p.2 = i) = k

/-- Fiber-size characterization of `IsLeftRegular`. -/
theorem isLeftRegular_iff [Fintype R] [Fintype D] [DecidableEq L]
    (G : OrderedBipartiteView L R D) (k : ℕ) :
    G.IsLeftRegular k ↔
      ∀ i : L, #(Finset.univ.filter fun p : R × D => G.neighbor p.1 p.2 = i) = k := by
  rfl

/-- Double counting on a left-regular ordered bipartite view: `|L| * k = |R| * |D|`. -/
theorem IsLeftRegular.card_mul_eq [Fintype L] [Fintype R] [Fintype D] [DecidableEq L]
    {G : OrderedBipartiteView L R D} {k : ℕ} (hreg : G.IsLeftRegular k) :
    Fintype.card L * k = Fintype.card R * Fintype.card D := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (R × D))) (t := (Finset.univ : Finset L))
    (f := fun p : R × D => G.neighbor p.1 p.2) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_prod] at hsum
  have hfib : ∀ i : L, #(Finset.univ.filter fun p : R × D => G.neighbor p.1 p.2 = i) = k :=
    (G.isLeftRegular_iff k).mp hreg
  have hlhs : (∑ i : L, #(Finset.univ.filter fun p : R × D => G.neighbor p.1 p.2 = i)) =
      Fintype.card L * k := by
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact hlhs.symm.trans hsum.symm

/-- Composition of left-regular views is left-regular with degree `k₁ * k₂`. -/
theorem IsLeftRegular.comp [Fintype R₁] [Fintype D₁] [Fintype R₂] [Fintype D₂]
    [DecidableEq L] [DecidableEq D₁]
    {G₁ : OrderedBipartiteView L R₁ D₁} {G₂ : OrderedBipartiteView D₁ R₂ D₂} {k₁ k₂ : ℕ}
    (h₁ : G₁.IsLeftRegular k₁) (h₂ : G₂.IsLeftRegular k₂) :
    (G₁.comp G₂).IsLeftRegular (k₁ * k₂) := by
  intro i
  simp only [Finset.card_filter, Fintype.sum_prod_type, comp_neighbor]
  have hinner : ∀ r₁ : R₁,
      (∑ r₂ : R₂, ∑ d₂ : D₂, if G₁.neighbor r₁ (G₂.neighbor r₂ d₂) = i then 1 else 0) =
        ∑ d₁ : D₁, (if G₁.neighbor r₁ d₁ = i then 1 else 0) * k₂ := by
    intro r₁
    have hsplit : ∀ r₂ : R₂, ∀ d₂ : D₂,
        (if G₁.neighbor r₁ (G₂.neighbor r₂ d₂) = i then (1 : ℕ) else 0) =
          ∑ d₁ : D₁, if G₂.neighbor r₂ d₂ = d₁ then
            (if G₁.neighbor r₁ d₁ = i then 1 else 0) else 0 := by
      intro r₂ d₂
      rw [Finset.sum_eq_single (G₂.neighbor r₂ d₂)]
      · rw [ite_eq_left rfl]
      · intro d₁ _ hd₁
        rw [ite_eq_right (Ne.symm hd₁)]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsplit]
    conv_lhs =>
      arg 2
      ext r₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    have hreg2 := h₂ d₁
    simp only [Finset.card_filter, Fintype.sum_prod_type] at hreg2
    by_cases hd : G₁.neighbor r₁ d₁ = i
    · simp only [hd, ↓reduceIte, one_mul, hreg2]
    · simp only [hd, ↓reduceIte, ite_self, zero_mul, Finset.sum_const_zero]
  simp_rw [hinner, ← Finset.sum_mul]
  have hreg1 := h₁ i
  simp only [Finset.card_filter, Fintype.sum_prod_type] at hreg1
  rw [hreg1]

/-- Sum of local Hamming distances over a left-regular view of degree `k` equals `k` times the
global Hamming distance. -/
theorem IsLeftRegular.sum_hammingDist_neighbor [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq α]
    {G : OrderedBipartiteView L R D} {k : ℕ} (hreg : G.IsLeftRegular k) (w c : L → α) :
    (∑ r : R, hammingDist (fun d => w (G.neighbor r d)) (fun d => c (G.neighbor r d))) =
      k * hammingDist w c := by
  simp only [hammingDist, Finset.card_filter]
  have hsplit : ∀ r : R, ∀ d : D,
      (if w (G.neighbor r d) ≠ c (G.neighbor r d) then (1 : ℕ) else 0) =
        ∑ i : L, if G.neighbor r d = i then (if w i ≠ c i then 1 else 0) else 0 := by
    intro r d
    rw [Finset.sum_eq_single (G.neighbor r d)]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right (Ne.symm hi)]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsplit]
  conv_lhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hregi := hreg i
  simp only [Finset.card_filter, Fintype.sum_prod_type] at hregi
  by_cases hwc : w i ≠ c i
  · simp only [ite_eq_left hwc, mul_one, hregi]
  · simp only [ite_eq_right hwc, ite_self, mul_zero, Finset.sum_const_zero]

/-- **Bi-regular distance averaging**: on any left-regular view `G` of positive degree `k`, the
average local relative Hamming distance between two words equals their global relative Hamming
distance. -/
theorem IsLeftRegular.expect_relDist_neighbor [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq α]
    {G : OrderedBipartiteView L R D} {k : ℕ} (hreg : G.IsLeftRegular k) (hk : 0 < k)
    (w c : L → α) :
    𝔼 r : R, Cslib.Hamming.relDist (fun d => w (G.neighbor r d)) (fun d => c (G.neighbor r d)) =
      Cslib.Hamming.relDist w c := by
  have hcnt := hreg.card_mul_eq
  rcases isEmpty_or_nonempty L with hempL | hneL
  · have hzero : Fintype.card R * Fintype.card D = 0 := by
      rw [← hcnt, Fintype.card_eq_zero, zero_mul]
    rw [Cslib.Hamming.relDist_eq, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    rcases Nat.mul_eq_zero.mp hzero with hR0 | hD0
    · have : IsEmpty R := Fintype.card_eq_zero_iff.mp hR0
      simp only [Finset.univ_eq_empty, Finset.expect_empty]
    · simp only [Cslib.Hamming.relDist_eq, hD0, Nat.cast_zero, div_zero, Finset.expect_const_zero]
  · have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hsum_nat := hreg.sum_hammingDist_neighbor w c
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Cslib.Hamming.relDist_eq]
    have hsum_div :
        (∑ r : R, (hammingDist (fun d => w (G.neighbor r d)) (fun d => c (G.neighbor r d)) : ℝ) /
            Fintype.card D) =
          (∑ r : R, (hammingDist (fun d => w (G.neighbor r d)) (fun d => c (G.neighbor r d)) : ℝ)) /
            Fintype.card D := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum_div, div_div, ← Nat.cast_sum, hsum_nat, Nat.cast_mul]
    have hcntR : (Fintype.card D : ℝ) * Fintype.card R = (Fintype.card L : ℝ) * k := by
      have h' : (Fintype.card L : ℝ) * k = (Fintype.card R : ℝ) * Fintype.card D := by
        exact_mod_cast hcnt
      linarith
    rw [hcntR, mul_comm (Fintype.card L : ℝ), mul_div_mul_left _ _ hkne]

/-- **Bi-regular robustness upper bound**: on any left-regular ordered bipartite view `G`,
expected local-view robustness never exceeds the global relative Hamming distance to
`tannerProductCode G C_small`. -/
theorem IsLeftRegular.expectedRobustness_tester_le_relDistToProperty [Fintype L] [Fintype R]
    [Fintype D] [DecidableEq L] [DecidableEq α]
    {G : OrderedBipartiteView L R D} {k : ℕ} (hreg : G.IsLeftRegular k)
    (C_small : Set (D → α)) (hC : (tannerProductCode G C_small).Nonempty) (w : L → α) :
    (G.tester C_small).expectedRobustness w ≤
      Cslib.Hamming.relDistToProperty w (tannerProductCode G C_small) hC := by
  rcases isEmpty_or_nonempty R with hempR | hneR
  · simp only [Cslib.PCP.LocalTest.expectedRobustness_eq, Finset.univ_eq_empty,
      Finset.expect_empty]
    exact Cslib.Hamming.relDistToProperty_nonneg w _ hC
  · rcases isEmpty_or_nonempty D with hempD | hneD
    · have ⟨c, hc⟩ := hC
      have h0 : (G.tester C_small).expectedRobustness w = 0 := by
        rw [Cslib.PCP.LocalTest.expectedRobustness_eq_zero_iff]
        intro r
        rw [passes_tester]
        have heq : (fun d => w (G.neighbor r d)) = fun d => c (G.neighbor r d) :=
          Subsingleton.elim _ _
        rw [heq]
        exact mem_tannerProductCode.mp hc r
      rw [h0]
      exact Cslib.Hamming.relDistToProperty_nonneg w _ hC
    · have hk : 0 < k := by
        have hcnt := hreg.card_mul_eq
        have hpos : 0 < Fintype.card R * Fintype.card D :=
          Nat.mul_pos Fintype.card_pos Fintype.card_pos
        rw [← hcnt] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      obtain ⟨c, hc, hwc⟩ := Cslib.Hamming.exists_mem_relDist_eq_relDistToProperty w hC
      calc (G.tester C_small).expectedRobustness w
          = 𝔼 r : R, (G.tester C_small).localViewDist w r :=
            (G.tester C_small).expectedRobustness_eq w
        _ ≤ 𝔼 r : R, Cslib.Hamming.relDist (fun d => w (G.neighbor r d))
              (fun d => c (G.neighbor r d)) := by
            refine expect_le_expect fun r _ => ?_
            exact (G.tester C_small).localViewDist_le_relDist (mem_tannerProductCode.mp hc r)
        _ = Cslib.Hamming.relDist w c := hreg.expect_relDist_neighbor hk w c
        _ = Cslib.Hamming.relDistToProperty w (tannerProductCode G C_small) hC := hwc

/-- On a left-regular view with a proper Tanner product code (some word outside the code), every
`c`-robust Tanner tester satisfies `1 ≤ c`. -/
theorem IsLeftRegular.one_le_of_isRobustTester [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq α]
    {G : OrderedBipartiteView L R D} {k : ℕ} (hreg : G.IsLeftRegular k)
    {C_small : Set (D → α)} {hC : (tannerProductCode G C_small).Nonempty} {c : ℝ}
    (hT : (G.tester C_small).IsRobustTester (tannerProductCode G C_small) hC c)
    {w : L → α} (hw : w ∉ tannerProductCode G C_small) :
    1 ≤ c := by
  have hpos : 0 < Cslib.Hamming.relDistToProperty w (tannerProductCode G C_small) hC :=
    lt_of_le_of_ne (Cslib.Hamming.relDistToProperty_nonneg _ _ _)
      (Ne.symm (mt (Cslib.Hamming.relDistToProperty_eq_zero_iff hC).mp hw))
  have hup := hreg.expectedRobustness_tester_le_relDistToProperty C_small hC w
  have hrob := hT.robust w
  have hmul : Cslib.Hamming.relDistToProperty w (tannerProductCode G C_small) hC ≤
      c * Cslib.Hamming.relDistToProperty w (tannerProductCode G C_small) hC :=
    hrob.trans (mul_le_mul_of_nonneg_left hup hT.c_pos.le)
  nlinarith

end OrderedBipartiteView

/-! ### Non-vacuity and boundary witnesses -/

/-- Equality code on `Fin 2 → ZMod 2`: `{00, 11}`. -/
private def eq2Code : Set (Fin 2 → ZMod 2) :=
  {a | a 0 = a 1}

/-- Cyclic 3-edge ordered bipartite view on `Fin 3`, left-regular of degree `2`. -/
private def cycle3View : OrderedBipartiteView (Fin 3) (Fin 3) (Fin 2) where
  neighbor r d := if d = 0 then r else r + 1

private theorem cycle3View_tannerProductCode_nonempty :
    (tannerProductCode cycle3View eq2Code).Nonempty :=
  ⟨fun _ => 0, fun _ => rfl⟩

/-- Sharp passing witness: `cycle3View.tester eq2Code` is `1`-robust (hitting the bi-regular lower
bound `1 ≤ c` with equality). -/
private theorem cycle3View_isRobustTester :
    (cycle3View.tester eq2Code).IsRobustTester (tannerProductCode cycle3View eq2Code)
      cycle3View_tannerProductCode_nonempty 1 := by
  classical
  have hC := cycle3View_tannerProductCode_nonempty
  refine ⟨by norm_num, fun w hw => cycle3View.tester_complete eq2Code hw, fun w => ?_⟩
  rw [one_mul]
  by_cases hw : w ∈ tannerProductCode cycle3View eq2Code
  · rw [Cslib.Hamming.relDistToProperty_of_mem hC hw]
    exact (cycle3View.tester eq2Code).expectedRobustness_nonneg w
  · have h01 : hammingDist w (fun _ => (0 : ZMod 2)) ≤ 1 ∨
        hammingDist w (fun _ => (1 : ZMod 2)) ≤ 1 := by
      simp only [hammingDist, Finset.card_filter, Fin.sum_univ_three]
      generalize w 0 = a
      generalize w 1 = b
      generalize w 2 = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    have hdist :
        Cslib.Hamming.relDistToProperty w (tannerProductCode cycle3View eq2Code) hC ≤ 1 / 3 := by
      rcases h01 with h | h
      · refine (Cslib.Hamming.relDistToProperty_le hC
            (show (fun _ => (0 : ZMod 2)) ∈ tannerProductCode cycle3View eq2Code from
              fun _ => rfl)).trans ?_
        rw [Cslib.Hamming.relDist_eq, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
      · refine (Cslib.Hamming.relDistToProperty_le hC
            (show (fun _ => (1 : ZMod 2)) ∈ tannerProductCode cycle3View eq2Code from
              fun _ => rfl)).trans ?_
        rw [Cslib.Hamming.relDist_eq, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
    have hfail2 : 2 ≤ #{r : Fin 3 | ¬ (cycle3View.tester eq2Code).Passes w r} := by
      have hcard : #{r : Fin 3 | ¬ (cycle3View.tester eq2Code).Passes w r} =
          #{r : Fin 3 | w r ≠ w (r + 1)} := by
        congr 1
        ext r
        simp only [OrderedBipartiteView.passes_tester, eq2Code, Set.mem_ofPred_eq, cycle3View,
          ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      rw [hcard, Finset.card_filter, Fin.sum_univ_three]
      change 2 ≤ (if w 0 ≠ w 1 then 1 else 0) + (if w 1 ≠ w 2 then 1 else 0) +
        (if w 2 ≠ w 0 then 1 else 0)
      by_cases h01 : w 0 = w 1 <;> by_cases h12 : w 1 = w 2 <;> by_cases h20 : w 2 = w 0
      · exact absurd (fun r => by fin_cases r <;> assumption) hw
      all_goals grind
    have hrej : (2 / 3 : ℝ) ≤ (cycle3View.tester eq2Code).rejectProb w := by
      rw [Cslib.PCP.LocalTest.rejectProb_eq_card_div, Fintype.card_fin]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hfail2) (by norm_num)
    have hlow := (cycle3View.tester eq2Code).rejectProb_div_card_le_expectedRobustness w
    have hdiv : (2 / 3 : ℝ) / (Fintype.card (Fin 2) : ℝ) ≤
        (cycle3View.tester eq2Code).rejectProb w / (Fintype.card (Fin 2) : ℝ) :=
      div_le_div_of_nonneg_right hrej (Nat.cast_nonneg _)
    rw [Fintype.card_fin] at hdiv
    exact hdist.trans
      ((by norm_num : (1 / 3 : ℝ) = (2 / 3 : ℝ) / (2 : ℕ)).trans_le (hdiv.trans hlow))

/-- Two-check outer view on `Fin 3` (`|R₁| = 2`): check `0` reads the full word and check `1` reads
only coordinate `0` repeated, making the outer tester `2`-robust for `tannerProductCode cycle3View
eq2Code`. -/
private def outer2View : OrderedBipartiteView (Fin 3) (Fin 2) (Fin 3) where
  neighbor r d := if r = 0 then d else 0

/-- Bi-regularity and nontrivial BSS06 Lemma 4.1 / Proposition 2.3 witness: composing the `2`-robust
outer view `outer2View` (`|R₁| = 2`) with the `1`-robust inner view `cycle3View` (`|R₂| = 3`)
produces a `(2 * 1)`-robust tester whose `⌈2 * 1⌉₊ = 2`-fold repetition is a `(1 / 2)`-strong LTC
tester. -/
private example :
    cycle3View.IsLeftRegular 2 ∧
      (((outer2View.comp cycle3View).tester eq2Code).repeatAll
        ⌈(2 : ℝ) * 1⌉₊).IsStrongLTC
          (tannerProductCode (outer2View.comp cycle3View) eq2Code)
          (by
            rw [tannerProductCode_comp]
            exact ⟨fun _ => 0, fun _ _ => rfl⟩)
          (1 / 2) := by
  refine ⟨fun i => by fin_cases i <;> decide, ?_⟩
  let C₁ := tannerProductCode cycle3View eq2Code
  have hC₁ : C₁.Nonempty := cycle3View_tannerProductCode_nonempty
  have hcode : tannerProductCode outer2View C₁ = C₁ := by
    ext w
    simp only [mem_tannerProductCode, outer2View]
    refine ⟨fun h => by simpa only [↓reduceIte] using h 0, fun hw r => ?_⟩
    fin_cases r
    · exact hw
    · intro _
      rfl
  have hC : (tannerProductCode outer2View C₁).Nonempty := hcode.symm ▸ hC₁
  have houter : (outer2View.tester C₁).IsRobustTester (tannerProductCode outer2View C₁) hC 2 := by
    refine ⟨by norm_num, fun w hw => outer2View.tester_complete C₁ hw, fun w => ?_⟩
    rw [Cslib.PCP.LocalTest.expectedRobustness_eq, Fintype.expect_eq_sum_div_card,
      Fin.sum_univ_two, Fintype.card_fin]
    have h0 : (outer2View.tester C₁).localViewDist w 0 =
        Cslib.Hamming.relDistToProperty w (tannerProductCode outer2View C₁) hC := by
      rw [OrderedBipartiteView.localViewDist_tester outer2View hC₁]
      simp only [hcode]
      simp only [outer2View, ↓reduceIte]
    have h1 : 0 ≤ (outer2View.tester C₁).localViewDist w 1 :=
      (outer2View.tester C₁).localViewDist_nonneg w 1
    rw [h0]
    norm_num
    linarith
  exact (OrderedBipartiteView.isRobustTester_comp outer2View cycle3View eq2Code houter
    cycle3View_isRobustTester).repeatAll_ceil_strongLTC

/-- Empty-acceptance boundary witness: a tester with empty `acceptedViews` has `localViewDist = 1`
(never `0`) and fails `IsRobustTester` for every `c`. -/
private example (c : ℝ) :
    let T : Cslib.PCP.LocalTest (Fin 3) Unit (Fin 2) (ZMod 2) :=
      ⟨fun _ _ => 0, fun _ _ => False⟩
    T.localViewDist (fun _ => 0) () = 1 ∧
      ¬ T.IsRobustTester (tannerProductCode cycle3View eq2Code)
        cycle3View_tannerProductCode_nonempty c := by
  intro T
  have hemp : T.acceptedViews () = ∅ := by
    ext a
    simp [T]
  refine ⟨T.localViewDist_of_empty (fun _ => 0) hemp, fun hT => ?_⟩
  have h1 := hT.complete (fun _ => 0) (fun _ => rfl)
  have h0 : T.acceptProb (fun _ => 0) = 0 := by
    rw [Cslib.PCP.LocalTest.acceptProb, Fintype.expect_unique]
    have hnp : ¬ T.Passes (fun _ => 0) () := by
      rw [Cslib.PCP.LocalTest.passes_iff]
      exact id
    simp [hnp]
  linarith

end Cslib.Code
