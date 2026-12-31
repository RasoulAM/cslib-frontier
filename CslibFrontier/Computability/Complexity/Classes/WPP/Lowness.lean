/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.AWPP.Lowness
public import CslibFrontier.Computability.Complexity.Classes.AWPP.WPP
public import CslibFrontier.Computability.Complexity.Classes.WPP.FixedTarget
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.WeightedReplay
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle lowness of SPP, LWPP, and WPP

This module formalizes the oracle lowness hierarchy for the gap-definable counting classes `SPP`,
`LWPP`, and `WPP` following [Fenner, Fortnow and Kurtz, Section 5][FennerFortnowKurtz1994]:

* **Relativized gap-definable classes:** `SPPWithOracle` and `CeqPWithOracle` relativize `SPP`
  and `C=P` via `GapPWithOracle A enc`. This module re-exports `LWPPWithFixedTarget` and
  `WPPWithFixedTarget` from `WPP.FixedTarget`. They keep the target function in ordinary `FP`:
  eliminating oracle queries from the counting gap does not remove them from an `FP^A` target.
* **`SPP` is low for `GapP` (`GapPWithOracle_eq_GapP_of_mem_SPP`,
  [Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]):** an `SPP` oracle has a `0`/`1`
  characteristic `GapP` function (`D a = 1`), so instantiating
  `SharpPWithOracle.exists_clock_weightedReplay` (from `SharpP.WeightedReplay`) at `RingHom.id ℤ`
  gives `GapPWithOracle A enc = GapP enc`. Hence `SPP` is low for `SPP`, `C=P`, and `PP`
  (`SPP^SPP = SPP`, `C=P^SPP = C=P`, `PP^SPP = PP`), and low for the fixed-target wide-gap classes
  `LWPPWithFixedTarget` and `WPPWithFixedTarget`.
* **`LWPP` scaling simulation and lowness (`exists_mul_mem_GapP_of_mem_LWPP`,
  [Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]):** for an `LWPP` oracle with
  length-dependent nonzero target `f : ℕ → ℤ`, multiplying the oracle's gap on query `w` by the
  product of `f i` over all `i < τ(|a|)` with `i ≠ |w|` normalizes every query of length strictly
  less than the clock `τ(|a|)` to the common length-dependent denominator
  `D(|a|) = ∏_{i < τ(|a|)} f(i)`. Applying `SharpPWithOracle.exists_clock_weightedReplay` at
  `RingHom.id ℤ` shows that every `h ∈ GapPWithOracle A enc` can be scaled by a nonzero
  polynomial-time length-dependent factor `S(|a|)` into `GapP enc`. Hence `LWPP` is low for `C=P`
  and `PP` (`C=P^LWPP = C=P`, `PP^LWPP = PP`) and low for the fixed-target wide-gap classes
  `LWPPWithFixedTarget` and `WPPWithFixedTarget`.
* **`WPP` is low for `PP` (`PPWithOracle_eq_PP_of_mem_WPP`):** follows from `WPP ⊆ AWPP`
  (`WPP_subset_AWPP`) and `AWPP` lowness for `PP` (`PPWithOracle_eq_PP_of_mem_AWPP`).

All results use the library's strict polynomial-time adaptive function-oracle verifier model; no
nondeterministic oracle-machine counting characterization or `FP^A`-target wide-gap relativization
is claimed.

## Main definitions

* `Cslib.Complexity.SPPWithOracle`: `0`/`1` characteristic gaps in `GapPWithOracle`.
* `Cslib.Complexity.CeqPWithOracle`: zero sets of `GapPWithOracle` functions.

## Main results

* `Cslib.Complexity.SPP_subset_SPPWithOracle`,
  `Cslib.Complexity.LWPP_subset_LWPPWithFixedTarget`,
  `Cslib.Complexity.WPP_subset_WPPWithFixedTarget`,
  `Cslib.Complexity.CeqP_subset_CeqPWithOracle`,
  `Cslib.Complexity.SPPWithOracle_eq_SPP`,
  `Cslib.Complexity.LWPPWithFixedTarget_eq_LWPP`,
  `Cslib.Complexity.WPPWithFixedTarget_eq_WPP`,
  `Cslib.Complexity.CeqPWithOracle_eq_CeqP`: base inclusions and `P`-oracle eliminations.
* `Cslib.Complexity.GapPWithOracle_eq_GapP_of_mem_SPP`,
  `Cslib.Complexity.SPPWithOracle_eq_SPP_of_mem_SPP`,
  `Cslib.Complexity.LWPPWithFixedTarget_eq_LWPP_of_mem_SPP`,
  `Cslib.Complexity.WPPWithFixedTarget_eq_WPP_of_mem_SPP`,
  `Cslib.Complexity.CeqPWithOracle_eq_CeqP_of_mem_SPP`,
  `Cslib.Complexity.PPWithOracle_eq_PP_of_mem_SPP`.
* `Cslib.Complexity.exists_mul_mem_GapP_of_mem_LWPP`,
  `Cslib.Complexity.LWPPWithFixedTarget_eq_LWPP_of_mem_LWPP`,
  `Cslib.Complexity.WPPWithFixedTarget_eq_WPP_of_mem_LWPP`,
  `Cslib.Complexity.CeqPWithOracle_eq_CeqP_of_mem_LWPP`,
  `Cslib.Complexity.PPWithOracle_eq_PP_of_mem_LWPP`.
* `Cslib.Complexity.PPWithOracle_eq_PP_of_mem_WPP`.

## References

* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994],
  Section 5 (including Definition 5.13 and the fixed-target relativization discussion).
* [S. Fenner, L. Fortnow, S. Kurtz, L. Li, *An Oracle Builder's Toolkit*][FennerEtAl2003],
  Section 6.
* [S. Fenner, *PP-Lowness and a Simple Definition of AWPP*][Fenner2003].
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBits_apply encIntBin encProd encUnary)

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-! ### Relativized gap-definable decision classes -/

/-- Small-gap polynomial time relative to a language oracle `A`: languages whose characteristic
function belongs to `GapPWithOracle A enc`
[Fenner, Fortnow and Kurtz][FennerFortnowKurtz1994]. -/
def SPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ g ∈ GapPWithOracle A enc, (∀ a, g a = 0 ∨ g a = 1) ∧ ∀ a, a ∈ L ↔ g a = 1}

/-- Exact counting `C=P` relative to a language oracle `A`: zero sets of `GapPWithOracle A enc`
functions [Fenner, Fortnow and Kurtz][FennerFortnowKurtz1994]. -/
def CeqPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ g ∈ GapPWithOracle A enc, ∀ a, a ∈ L ↔ g a = 0}

/-- Ordinary `SPP` verifiers can ignore every oracle. -/
theorem SPP_subset_SPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    SPP enc ⊆ SPPWithOracle A enc := fun _ ⟨g, hg, hr, hL⟩ =>
  ⟨g, GapP_subset_GapPWithOracle A enc hg, hr, hL⟩

/-- Ordinary `C=P` verifiers can ignore every oracle. -/
theorem CeqP_subset_CeqPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    CeqP enc ⊆ CeqPWithOracle A enc := fun _ ⟨g, hg, hL⟩ =>
  ⟨g, GapP_subset_GapPWithOracle A enc hg, hL⟩

/-- A polynomial-time oracle adds no `SPP` languages. -/
theorem SPPWithOracle_eq_SPP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    SPPWithOracle A enc = SPP enc := by
  simp only [SPPWithOracle, GapPWithOracle_eq_GapP hA, SPP]

/-- A polynomial-time oracle adds no `LWPPWithFixedTarget` languages. -/
theorem LWPPWithFixedTarget_eq_LWPP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    LWPPWithFixedTarget A enc = LWPP enc := by
  simp only [LWPPWithFixedTarget, GapPWithOracle_eq_GapP hA, LWPP]

/-- A polynomial-time oracle adds no `WPPWithFixedTarget` languages. -/
theorem WPPWithFixedTarget_eq_WPP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    WPPWithFixedTarget A enc = WPP enc := by
  simp only [WPPWithFixedTarget, GapPWithOracle_eq_GapP hA, WPP]

/-- A polynomial-time oracle adds no `C=P` languages. -/
theorem CeqPWithOracle_eq_CeqP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    CeqPWithOracle A enc = CeqP enc := by
  simp only [CeqPWithOracle, GapPWithOracle_eq_GapP hA, CeqP]

/-! ### `SPP` oracle lowness (Fenner–Fortnow–Kurtz 1994, Section 5) -/

private theorem sharpPWithOracle_mem_GapP_of_mem_SPP (hA : A ∈ SPP encBits)
    {c : α → ℕ} (hc : c ∈ SharpPWithOracle A enc) :
    (fun a => (c a : ℤ)) ∈ GapP enc := by
  obtain ⟨g, hg, hrange, hmem⟩ := hA
  obtain ⟨τ, -, hsim⟩ := SharpPWithOracle.exists_clock_weightedReplay (RingHom.id ℤ) hc
  obtain ⟨G, hG, hG_eq⟩ := hsim (D := fun _ => 1) (H := fun x => g x.2)
    GapP.one_mem (GapP.comp_mem hg (by fun_prop))
  convert hG using 1
  funext a
  symm
  simpa only [RingHom.id_apply, one_pow, one_mul] using hG_eq a fun w _ => by
    simp only [RingHom.id_apply]
    split_ifs with hw
    · exact (hmem w).mp hw
    · exact (hrange w).resolve_right (mt (hmem w).mpr hw)

/-- **`SPP` is low for `GapP`** ([Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]):
every `SPP` oracle can be simulated exactly with unit denominator in `GapP`. -/
theorem GapPWithOracle_eq_GapP_of_mem_SPP (hA : A ∈ SPP encBits) (enc : α ↪ List Bool) :
    GapPWithOracle A enc = GapP enc := by
  apply Set.Subset.antisymm ?_ (GapP_subset_GapPWithOracle A enc)
  rintro g ⟨f₁, hf₁, f₂, hf₂, hg⟩
  convert GapP.sub_mem' (sharpPWithOracle_mem_GapP_of_mem_SPP hA hf₁)
    (sharpPWithOracle_mem_GapP_of_mem_SPP hA hf₂) using 1
  exact funext hg

/-- **`SPP` is self-low** (`SPP^SPP = SPP`,
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem SPPWithOracle_eq_SPP_of_mem_SPP (hA : A ∈ SPP encBits) (enc : α ↪ List Bool) :
    SPPWithOracle A enc = SPP enc := by
  simp only [SPPWithOracle, GapPWithOracle_eq_GapP_of_mem_SPP hA, SPP]

/-- **`SPP` is low for fixed-target `LWPP`** (`LWPPWithFixedTarget A enc = LWPP enc` for
`A ∈ SPP encBits`, where the outer target `f : ℕ → ℤ` is computable without `A`;
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem LWPPWithFixedTarget_eq_LWPP_of_mem_SPP (hA : A ∈ SPP encBits) (enc : α ↪ List Bool) :
    LWPPWithFixedTarget A enc = LWPP enc := by
  simp only [LWPPWithFixedTarget, GapPWithOracle_eq_GapP_of_mem_SPP hA, LWPP]

/-- **`SPP` is low for fixed-target `WPP`** (`WPPWithFixedTarget A enc = WPP enc` for
`A ∈ SPP encBits`, where the outer target `f : α → ℤ` is computable without `A`;
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem WPPWithFixedTarget_eq_WPP_of_mem_SPP (hA : A ∈ SPP encBits) (enc : α ↪ List Bool) :
    WPPWithFixedTarget A enc = WPP enc := by
  simp only [WPPWithFixedTarget, GapPWithOracle_eq_GapP_of_mem_SPP hA, WPP]

/-- **`SPP` is low for `C=P`** (`C=P^SPP = C=P`,
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem CeqPWithOracle_eq_CeqP_of_mem_SPP (hA : A ∈ SPP encBits) (enc : α ↪ List Bool) :
    CeqPWithOracle A enc = CeqP enc := by
  simp only [CeqPWithOracle, GapPWithOracle_eq_GapP_of_mem_SPP hA, CeqP]

/-- **`SPP` is low for `PP`** (`PP^SPP = PP`,
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem PPWithOracle_eq_PP_of_mem_SPP (hA : A ∈ SPP encBits) (enc : α ↪ List Bool) :
    PPWithOracle A enc = PP enc := by
  ext L
  rw [mem_PPWithOracle_iff_exists_GapPWithOracle, GapPWithOracle_eq_GapP_of_mem_SPP hA,
    mem_PP_iff_exists_GapP]

/-! ### `LWPP` scaling simulation and oracle lowness (FFK94, Section 5) -/

private theorem exists_mul_mem_GapP_of_sharpPWithOracle_of_mem_LWPP (hA : A ∈ LWPP encBits)
    {c : α → ℕ} (hc : c ∈ SharpPWithOracle A enc) :
    ∃ S : ℕ → ℤ, ComputableInPolyTime S encUnary encIntBin ∧
      (∀ n, S n ≠ 0) ∧ (fun a => S (enc a).length * (c a : ℤ)) ∈ GapP enc := by
  obtain ⟨g, hg, f, hf, hfn, hrange, hmem⟩ := mem_LWPP.mp hA
  obtain ⟨τ, hτ, hsim⟩ := SharpPWithOracle.exists_clock_weightedReplay (RingHom.id ℤ) hc
  let D : ℕ → ℤ := fun n => ((List.range (τ n)).map f).prod
  have hD : ComputableInPolyTime D encUnary encIntBin := by polytime [D]
  have hDn (n : ℕ) : D n ≠ 0 := List.prod_ne_zero (by simp [hfn])
  let S : ℕ → ℤ := fun n => D n ^ τ n
  -- elaborated without the expected type, which would unfold `S`
  have hS : ComputableInPolyTime S encUnary encIntBin :=
    (ComputableInPolyTime.intBin_pow' hD hτ :)
  let K : α × List Bool → ℤ := fun x =>
    (((List.range (τ (enc x.1).length)).filter (fun i => decide (i ≠ x.2.length))).map f).prod
  have hK : ComputableInPolyTime K (encProd enc encBits) encIntBin := by polytime [K]
  have hH : (fun x : α × List Bool => g x.2 * K x) ∈ GapP (encProd enc encBits) :=
    GapP.mul_mem (GapP.comp_mem hg (by fun_prop)) (mem_GapP_of_polyTime hK)
  obtain ⟨G, hG, hG_eq⟩ :=
    hsim (mem_GapP_of_polyTime (hD.comp (.encoding_length enc))) hH
  refine ⟨S, hS, fun n => pow_ne_zero (τ n) (hDn n), ?_⟩
  convert hG using 1
  funext a
  symm
  refine hG_eq a fun q hq => ?_
  simp only [RingHom.id_apply, Function.comp_apply]
  split_ifs with hqA
  · have hgq : g q = f q.length := by simpa only [encBits_apply] using (hmem q).mp hqA
    have herase :
        (List.range (τ (enc a).length)).filter (fun i => decide (i ≠ q.length)) =
          (List.range (τ (enc a).length)).erase q.length := by
      rw [List.nodup_range.erase_eq_filter]
      exact List.filter_congr fun i _ => by simp [bne, beq_eq_decide]
    rw [hgq]
    simpa only [K, D, herase] using List.prod_map_erase f (List.mem_range.mpr hq)
  · rw [(hrange q).resolve_right (mt (hmem q).mpr hqA), zero_mul]

/-- **`LWPP` scaling simulation for `GapPWithOracle`**
([Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]): for every `LWPP` oracle `A` and
every `h ∈ GapPWithOracle A enc`, there is a nonzero polynomial-time unary-length scaling function
`S : ℕ → ℤ` such that `a ↦ S (|enc a|) * h a` belongs to `GapP enc`. -/
theorem exists_mul_mem_GapP_of_mem_LWPP (hA : A ∈ LWPP encBits) {h : α → ℤ}
    (hh : h ∈ GapPWithOracle A enc) :
    ∃ S : ℕ → ℤ, ComputableInPolyTime S encUnary encIntBin ∧
      (∀ n, S n ≠ 0) ∧ (fun a => S (enc a).length * h a) ∈ GapP enc := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hh_eq⟩ := hh
  obtain ⟨S₁, hS₁, hS₁n, hG₁⟩ := exists_mul_mem_GapP_of_sharpPWithOracle_of_mem_LWPP hA hc₁
  obtain ⟨S₂, hS₂, hS₂n, hG₂⟩ := exists_mul_mem_GapP_of_sharpPWithOracle_of_mem_LWPP hA hc₂
  refine ⟨fun n => S₁ n * S₂ n, hS₁.intBin_mul' hS₂, fun n => mul_ne_zero (hS₁n n) (hS₂n n), ?_⟩
  convert GapP.sub_mem'
    (GapP.mul_mem (mem_GapP_of_polyTime (hS₂.comp (.encoding_length enc))) hG₁)
    (GapP.mul_mem (mem_GapP_of_polyTime (hS₁.comp (.encoding_length enc))) hG₂) using 1
  funext a
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hh_eq]; ring

/-- **`LWPP` is low for fixed-target `LWPP`** (`LWPPWithFixedTarget A enc = LWPP enc` for
`A ∈ LWPP encBits`, where the outer target `f : ℕ → ℤ` is computable without `A`;
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem LWPPWithFixedTarget_eq_LWPP_of_mem_LWPP (hA : A ∈ LWPP encBits) (enc : α ↪ List Bool) :
    LWPPWithFixedTarget A enc = LWPP enc := by
  apply Set.Subset.antisymm ?_ (LWPP_subset_LWPPWithFixedTarget A enc)
  rintro L ⟨g, hg, f, hf, hfn, hrange, hL⟩
  obtain ⟨S, hS, hSn, hSg⟩ := exists_mul_mem_GapP_of_mem_LWPP hA hg
  refine ⟨fun a => S (enc a).length * g a, hSg, fun n => S n * f n,
    hS.intBin_mul' hf, fun n => mul_ne_zero (hSn n) (hfn n),
    fun a => (hrange a).imp (mul_eq_zero_of_right _) (congrArg (S (enc a).length * ·)),
    fun a => (hL a).trans (mul_right_inj' (hSn (enc a).length)).symm⟩

/-- **`LWPP` is low for fixed-target `WPP`** (`WPPWithFixedTarget A enc = WPP enc` for
`A ∈ LWPP encBits`, where the outer target `f : α → ℤ` is computable without `A`;
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem WPPWithFixedTarget_eq_WPP_of_mem_LWPP (hA : A ∈ LWPP encBits) (enc : α ↪ List Bool) :
    WPPWithFixedTarget A enc = WPP enc := by
  apply Set.Subset.antisymm ?_ (WPP_subset_WPPWithFixedTarget A enc)
  rintro L ⟨g, hg, f, hf, hfn, hrange, hL⟩
  obtain ⟨S, hS, hSn, hSg⟩ := exists_mul_mem_GapP_of_mem_LWPP hA hg
  refine ⟨fun a => S (enc a).length * g a, hSg, fun a => S (enc a).length * f a,
    (hS.comp (.encoding_length enc)).intBin_mul' hf,
    fun a => mul_ne_zero (hSn (enc a).length) (hfn a),
    fun a => (hrange a).imp (mul_eq_zero_of_right _) (congrArg (S (enc a).length * ·)),
    fun a => (hL a).trans (mul_right_inj' (hSn (enc a).length)).symm⟩

/-- **`LWPP` is low for `C=P`** (`C=P^LWPP = C=P`,
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem CeqPWithOracle_eq_CeqP_of_mem_LWPP (hA : A ∈ LWPP encBits) (enc : α ↪ List Bool) :
    CeqPWithOracle A enc = CeqP enc := by
  apply Set.Subset.antisymm ?_ (CeqP_subset_CeqPWithOracle A enc)
  rintro L ⟨g, hg, hL⟩
  obtain ⟨S, -, hSn, hSg⟩ := exists_mul_mem_GapP_of_mem_LWPP hA hg
  refine ⟨fun a => S (enc a).length * g a, hSg, fun a => ?_⟩
  simp only [hL a, mul_eq_zero, hSn (enc a).length, false_or]

/-- **`WPP` is low for `PP`** (`PP^WPP = PP`, via `WPP ⊆ AWPP` and `AWPP` lowness for `PP`). -/
theorem PPWithOracle_eq_PP_of_mem_WPP (hA : A ∈ WPP encBits) (enc : α ↪ List Bool) :
    PPWithOracle A enc = PP enc :=
  PPWithOracle_eq_PP_of_mem_AWPP (WPP_subset_AWPP hA) enc

/-- **`LWPP` is low for `PP`** (`PP^LWPP = PP`,
[Fenner–Fortnow–Kurtz, Section 5][FennerFortnowKurtz1994]). -/
theorem PPWithOracle_eq_PP_of_mem_LWPP (hA : A ∈ LWPP encBits) (enc : α ↪ List Bool) :
    PPWithOracle A enc = PP enc :=
  PPWithOracle_eq_PP_of_mem_WPP (LWPP_subset_WPP hA) enc

end Cslib.Complexity
