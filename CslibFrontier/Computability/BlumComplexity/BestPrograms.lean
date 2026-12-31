/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BlumComplexity.Basic
import CslibFrontier.Computability.BlumComplexity.BoundedEval
import CslibFrontier.Computability.BlumComplexity.Honesty
import CslibFrontier.Foundations.Computability.PartialSups

/-!
# Best programs for measured families

For a family of partial functions with one computable graph predicate, each member has a
program whose cost is eventually bounded by a computable function of the input and the cost
of any competing program. The bound is shared across the family, and each member's program
is chosen before its competitor.

The source starts with a computable enumeration of program indices. Here a `Primcodable`
index and the graph test suffice: `exists_isHonest_of_measured` compiles the search for an
output uniformly at each valid encoded index. The numbering is Mathlib's fixed
`Nat.Partrec.Code`, and both programs compute exactly the same partial function, including
where it diverges.

For a given input and budget, take the maximum output of the programs numbered at most the
input that halt within budget, using zero if none succeed. This bounds the output of each
competitor once the input reaches its code number. Compose this output bound with the
running maximum of the shared honesty bound in its output argument.

## Main results

* `Cslib.BlumComplexity.BlumMeasure.exists_best_program_of_measured`: one computable modulus
  for best programs in a measured family.

## References

* [P. Odifreddi, *Classical Recursion Theory, Volume II*][Odifreddi1999], Proposition VII.2.15
  (printed pp. 36–37, author PDF pp. 47–48).
-/

public section

namespace Cslib.BlumComplexity.BlumMeasure

open Encodable Denumerable Filter
open Nat.Partrec (Code)
open Cslib.ForMathlib (computable_partialSups)

variable (Φ : BlumMeasure)

/-- Every member of a measured family has a best program modulo a shared computable bound
[Odifreddi1999, Proposition VII.2.15]. For each `i`, a single `b` computes `f i` and, for every
`e` computing `f i`, eventually the cost of `b` is at most `g x k` whenever `e` costs `k` on `x`.
On divergent inputs both costs are undefined, so the comparison imposes no condition. -/
theorem exists_best_program_of_measured {ι : Type*} [Primcodable ι] {f : ι → ℕ →. ℕ}
    (hgr : ComputablePred fun (i, x, z) => z ∈ f i x) :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ i : ι,
      ∃ b : Code, b.eval = f i ∧ ∀ e : Code, e.eval = f i →
        ∀ᶠ x in atTop, ∀ k ∈ Φ.cost e x, ∀ m ∈ Φ.cost b x, m ≤ g x k := by
  let output (q : ℕ × ℕ) (j : ℕ) := (Φ.evalWithin (ofNat Code j) q.1 q.2).getD 0
  have houtput : Computable₂ output :=
    Computable.option_getD
      (Φ.computable_evalWithin ((Computable.ofNat Code).comp Computable.snd)
        (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      (Computable.const 0)
  let outputBound (x k : ℕ) := partialSups (output (x, k)) x
  have hbound : Computable₂ outputBound :=
    (computable_partialSups houtput).comp Computable.id Computable.fst
  obtain ⟨h, hh, hhon⟩ := Φ.exists_isHonest_of_measured hgr
  refine ⟨fun x k => partialSups (h x) (outputBound x k),
    (computable_partialSups hh).comp Computable.fst hbound, fun i => ?_⟩
  obtain ⟨b, hb, hcost⟩ := isHonest_iff.1 (hhon i)
  refine ⟨b, hb, fun e he => ?_⟩
  filter_upwards [hcost, eventually_ge_atTop (encode e)] with x hx hn k hk m hm
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.1
    ((Φ.dom_cost_iff e x).1 (Part.dom_iff_mem.2 ⟨k, hk⟩))
  have heval : Φ.evalWithin e x k = some z :=
    evalWithin_eq_some_iff.2 ⟨⟨k, hk, le_rfl⟩, hz⟩
  have hzbound : z ≤ outputBound x k := by
    have hle := le_partialSups_of_le (output (x, k)) hn
    change (Φ.evalWithin (ofNat Code (encode e)) x k).getD 0 ≤ outputBound x k at hle
    simpa only [ofNat_encode, heval, Option.getD_some] using hle
  have hzi : z ∈ f i x := by rwa [he] at hz
  exact (hx z hzi m hm).trans (le_partialSups_of_le (h x) hzbound)

end Cslib.BlumComplexity.BlumMeasure
