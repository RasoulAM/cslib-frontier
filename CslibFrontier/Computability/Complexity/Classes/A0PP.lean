/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Complexity.Classes.CeqP
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Classes.SBP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Complexity.Classes.A0PP.Threshold
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Nat.Prime.Int

/-!
# Vyalyi's counting class A₀PP

[Vyalyi][Vyalyi2003], Definition 2, uses a GapP function and an input-dependent FP threshold.
The integer inequality `2 * g x < T x` expresses the strict half-threshold on nonmembers.
Subtracting the threshold gives the inclusion in PP. Doubling the count of an SBP language and
taking one less than twice its threshold gives the inclusion of SBP. The same threshold conversion
for an arbitrary language oracle is in `A0PP.Oracle.SBP`.

## Main definitions

* `Cslib.Complexity.A0PP`: the class A₀PP.

## Main results

* `Cslib.Complexity.exists_pos_threshold_of_mem_A0PP`: positive threshold witnesses.
* `Cslib.Complexity.SBP_subset_A0PP`, `Cslib.Complexity.A0PP_subset_PP`: `SBP ⊆ A₀PP ⊆ PP`.
* `Cslib.Complexity.AWPP_subset_A0PP`: `AWPP ⊆ A₀PP`.
* `Cslib.Complexity.coCeqP_subset_A0PP`: `coC=P ⊆ A₀PP`.

## References

* [M. Vyalyi, *QMA = PP implies that PP contains PH*][Vyalyi2003], ECCC TR03-021.
* [G. Kuperberg, *How hard is it to approximate the Jones polynomial?*][Kuperberg2015]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **A₀PP** [Vyalyi][Vyalyi2003], Definition 2. A GapP function exceeds a binary FP threshold
on members. On nonmembers it is nonnegative and strictly below half that threshold. -/
@[expose] def A0PP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ g ∈ GapP enc, ∃ T : α → ℤ, ComputableInPolyTime T enc encIntBin ∧
    ∀ a, (a ∈ A → T a < g a) ∧ (a ∉ A → 0 ≤ g a ∧ 2 * g a < T a)}

/-- Every A₀PP language has a strictly positive threshold witness. Where the original threshold
is nonpositive, the input must be a member, so use gap `2` and threshold `1`. -/
theorem exists_pos_threshold_of_mem_A0PP {A : Set α} (hA : A ∈ A0PP enc) :
    ∃ g ∈ GapP enc, ∃ T : α → ℤ, ComputableInPolyTime T enc encIntBin ∧
      ∀ a, 0 < T a ∧ (a ∈ A → T a < g a) ∧ (a ∉ A → 0 ≤ g a ∧ 2 * g a < T a) := by
  obtain ⟨g, hg, T, hT, h⟩ := hA
  let good (a : α) : Bool := decide (0 < T a)
  have hgood : ComputableInPolyTime good enc encBool := .intBin_lt' (.const 0) hT
  refine ⟨_, GapP.ite_mem hgood hg (mem_GapP_of_polyTime (.const 2)),
    _, hgood.ite' hT (.const 1), fun a => ?_⟩
  by_cases ht : 0 < T a
  · simpa only [good, ht, decide_true, ↓reduceIte] using And.intro ht (h a)
  · simp only [good, ht, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by decide, fun _ => by decide, fun ha => ?_⟩
    obtain ⟨hg0, hhalf⟩ := (h a).2 ha
    omega

/-- **A₀PP ⊆ PP** [Vyalyi][Vyalyi2003], following Definition 2. The difference of the gap
function and its FP threshold is positive exactly on members. -/
theorem A0PP_subset_PP : A0PP enc ⊆ PP enc := by
  rintro A ⟨g, hg, T, hT, hA⟩
  refine mem_PP_iff_exists_GapP.mpr ⟨_, GapP.sub_mem' hg (mem_GapP_of_polyTime hT), fun a => ?_⟩
  change a ∈ A ↔ 0 < g a - T a
  refine ⟨fun ha => sub_pos.mpr ((hA a).1 ha), fun h => by_contra fun ha => ?_⟩
  obtain ⟨hn, ht⟩ := (hA a).2 ha
  omega

/-- **SBP ⊆ A₀PP**. For an SBP count `f` with threshold `k`, the doubled count `2 f` exceeds the
threshold `2 k - 1` on members, where `k ≤ f`, and on nonmembers `2 f < k` gives
`2 * (2 f) < 2 k - 1`. This direct argument is our own. The inclusion is also a consequence of
`SBQP = A₀PP` [Kuperberg, Proposition 2.13][Kuperberg2015], as SBQP contains SBP. -/
theorem SBP_subset_A0PP : SBP enc ⊆ A0PP enc := by
  rintro A ⟨f, hf, k, hk, hA⟩
  refine ⟨_, SharpP.natCast_mem_GapP (SharpP.add_mem hf hf), fun a => 2 * (k a : ℤ) - 1,
    by fun_prop, fun a => ?_⟩
  simpa only [Pi.add_apply] using sbp_to_a0pp_bounds (hA a)

/-- **AWPP ⊆ A₀PP** [Vyalyi][Vyalyi2003], §1, p. 3, following Definition 2.
For the verifier-based AWPP ratio `g / N` with dyadic denominator `N`, use gap `3g` and
threshold `2N` instead of rounding the threshold as on p. 4. Neither `N` nor `2N` is
divisible by three, so both comparisons are strict. -/
theorem AWPP_subset_A0PP : AWPP enc ⊆ A0PP enc := by
  rintro A ⟨g, hg, p, hA⟩
  refine ⟨_, GapP.add_mem (GapP.add_mem hg hg) hg,
    fun a => 2 * (2 : ℤ) ^ p.eval (enc a).length, by fun_prop, fun a => ?_⟩
  obtain ⟨⟨h0, _⟩, hy, hn⟩ := hA a
  have h3 : ¬ (3 : ℤ) ∣ 2 ^ p.eval (enc a).length :=
    mt Int.prime_three.dvd_of_dvd_pow (by decide)
  simp only [Pi.add_apply]
  constructor
  · intro ha
    have := hy ha
    omega
  · intro ha
    have := hn ha
    omega

/-- **coC=P ⊆ A₀PP** [Vyalyi][Vyalyi2003], §1, pp. 3–4, following Definition 2.
Doubling the squared verifier-count gap puts every nonzero gap strictly above the constant
signed binary threshold `1`. -/
theorem coCeqP_subset_A0PP : coCeqP enc ⊆ A0PP enc := by
  intro L hL
  obtain ⟨g, hg, hL⟩ := mem_coCeqP_iff_exists_GapP.mp hL
  have hg_sq := GapP.mul_mem hg hg
  refine ⟨_, GapP.add_mem hg_sq hg_sq, fun _ => 1, .const 1, fun a => ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hs : 0 < g a * g a := by
      simpa only [pow_two] using sq_pos_iff.mpr ((hL a).mp ha)
    omega
  · have hz : g a = 0 := by
      by_contra hn
      exact ha ((hL a).mpr hn)
    simp [hz]

end Cslib.Complexity
