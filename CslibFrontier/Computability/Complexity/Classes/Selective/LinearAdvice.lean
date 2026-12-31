/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.Selective
import CslibFrontier.Computability.Complexity.Classes.Selective.Covering
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.Finset.Tournament
import Mathlib.Data.Set.Finite.List

/-!
# P-selective languages with `n + 1` advice bits

At each occupied length `n`, the advice names a member that every length-`n` member can reach in
two selector comparisons. One flag bit distinguishes an empty slice. The `NP` verifier guesses
the intermediate word of length `n` and checks both comparisons. Applying the construction to
the complement and complementing its pair language gives a separate `coNP` advice family.

## Main results

* `Cslib.Complexity.PSel_subset_WithAdvice_NP_succ`: `PSel ⊆ NP/(n + 1)` on binary languages.
* `Cslib.Complexity.PSel_subset_WithAdvice_coNP_succ`: `PSel ⊆ coNP/(n + 1)` on binary languages.

## References

* [L. A. Hemaspaandra and L. Torenvliet, *Optimal Advice*, Rochester TR 527, July 1994,
  Definition 2.1 and Corollary 3.2, pp. 3–4][HemaspaandraTorenvliet1994OptimalAdvice].
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

private def checkAdvicePath (g : List Bool × List Bool → Bool) (advice x z : List Bool) : Bool :=
  advice.headD false && (decide (z.length = x.length) &&
    (selectorCovers g x z && selectorCovers g z advice.tail))

private def advisedMembers (g : List Bool × List Bool → Bool) : Set (List Bool × List Bool) :=
  {p | ∃ z, checkAdvicePath g p.1 p.2 z = true}

private theorem advisedMembers_mem_NP {g : List Bool × List Bool → Bool}
    (hg : ComputableInPolyTime g (encProd encBits encBits) encBool) :
    advisedMembers g ∈ NP (encProd encBits encBits) := by
  let check : ((List Bool × List Bool) × List Bool) → Bool :=
    fun p => checkAdvicePath g p.1.1 p.1.2 p.2
  let W : Set ((List Bool × List Bool) × List Bool) := {p | check p = true}
  refine mem_NP_iff_polyBalanced.2 ⟨W, ⟨id, PolynomiallyBounded.id, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨advice, x⟩, z⟩ hz
    change checkAdvicePath g advice x z = true at hz
    simp only [checkAdvicePath, Bool.and_eq_true, decide_eq_true_eq] at hz
    change z.length ≤ (encProd encBits encBits (advice, x)).length
    rw [hz.2.1]
    exact length_le_encProd_right encBits encBits (advice, x)
  · have hcover : ComputableInPolyTime (fun p => selectorCovers g p.1 p.2)
        (encProd encBits encBits) encBool :=
      bool_or' hg (bool_not.comp (hg.comp ((snd encBits encBits).prod (fst encBits encBits))))
    have hpair := fst (encProd encBits encBits) encBits
    have ha := hpair.fst'
    have hx := hpair.snd'
    have hz := snd (encProd encBits encBits) encBits
    have hflag := (headD (encA := encBool) (encL := encBits) false).comp ha
    have hlen := decide_eq' (length_bits.comp hz) (length_bits.comp hx)
    have hy := bitsTail.comp ha
    exact ⟨check, bool_and' hflag (bool_and' hlen
      (bool_and' (hcover.comp (hx.prod hz)) (hcover.comp (hz.prod hy)))), fun _ => Iff.rfl⟩
  · ext p
    constructor
    · rintro ⟨⟨q, z⟩, hz, hq⟩
      change q = p at hq
      subst q
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨(p, z), hz, rfl⟩

/-- Every P-selective binary language is in `NP` with exactly `n + 1` bits of advice at length `n`.
The advice is paired with the input using `WithAdvice`'s advice-first framing. -/
theorem PSel_subset_WithAdvice_NP_succ :
    PSel encBits ⊆ WithAdvice NP encBits (fun n => n + 1) := by
  classical
  intro A hA
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hA
  have existsAdvice (n : ℕ) : ∃ advice : List Bool, advice.length = n + 1 ∧
      ∀ x : List Bool, x.length = n → (x ∈ A ↔ (advice, x) ∈ advisedMembers g) := by
    let T := ((List.finite_length_eq Bool n).inter_of_left A).toFinset
    have hT (x : List Bool) : x ∈ T ↔ x.length = n ∧ x ∈ A := by
      simp only [T, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hn : T.Nonempty
    · obtain ⟨y, hy, hpaths⟩ := ForMathlib.Finset.exists_forall_rel_comp_of_total T
        (fun x z => selectorCovers g x z = true) (fun x _ z _ => selectorCovers_total g x z) hn
      refine ⟨true :: y, congrArg (· + 1) ((hT y).1 hy).1, fun x hx => ?_⟩
      change x ∈ A ↔ ∃ z, checkAdvicePath g (true :: y) x z = true
      simp only [checkAdvicePath, List.headD_cons, List.tail_cons, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨fun hxA => ?_, fun ⟨_, _, hxz, hzy⟩ =>
        selectorCovers_mem hsel hxz (selectorCovers_mem hsel hzy ((hT y).1 hy).2)⟩
      obtain ⟨z, hz, hxz, hzy⟩ := hpaths x ((hT x).2 ⟨hx, hxA⟩)
      exact ⟨z, ((hT z).1 hz).1.trans hx.symm, hxz, hzy⟩
    · refine ⟨false :: List.replicate n false,
        by simp only [List.length_cons, List.length_replicate], fun x hx => ?_⟩
      refine ⟨fun hxA => (hn ⟨x, (hT x).2 ⟨hx, hxA⟩⟩).elim, ?_⟩
      rintro ⟨z, hz⟩
      change checkAdvicePath g (false :: List.replicate n false) x z = true at hz
      simp [checkAdvicePath] at hz
  choose advice hlen hmem using existsAdvice
  exact ⟨advice, hlen, advisedMembers g, advisedMembers_mem_NP hg, fun x => hmem x.length x rfl⟩

/-- Every P-selective binary language is in `coNP` with exactly `n + 1` bits of advice at length
`n`, using the advice for its complement and complementing the `NP` pair language. -/
theorem PSel_subset_WithAdvice_coNP_succ :
    PSel encBits ⊆ WithAdvice coNP encBits (fun n => n + 1) := by
  intro A hA
  obtain ⟨advice, hlen, B, hB, hmem⟩ := PSel_subset_WithAdvice_NP_succ (compl_mem_PSel hA)
  exact ⟨advice, hlen, Bᶜ, mem_coNP.2 (by simpa only [compl_compl] using hB),
    fun x => by simpa only [Set.mem_compl_iff, not_not] using not_congr (hmem x)⟩

-- At length zero the flag alone distinguishes the two slices.
private example (g : List Bool × List Bool → Bool) : ([true], []) ∈ advisedMembers g :=
  ⟨[], by simp [checkAdvicePath, selectorCovers_refl]⟩

private example (g : List Bool × List Bool → Bool) : ([false], []) ∉ advisedMembers g := by
  simp [advisedMembers, checkAdvicePath]

-- A witness still needs one bit at length one, even when both comparisons would succeed.
private example : checkAdvicePath (fun _ => true) [true, true] [true] [] = false := by
  decide

-- When 0 beats 1 but not conversely, the outward king 0 cannot certify input 1.
private example :
    ([true, false], [true]) ∉ advisedMembers (fun p => !p.1.headD false) := by
  rintro ⟨z, hz⟩
  change checkAdvicePath (fun p => !p.1.headD false) [true, false] [true] z = true at hz
  simp [checkAdvicePath, selectorCovers] at hz

end Cslib.Complexity
