/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.DichotomyExists
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.HardTable
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Refinement
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.S2P
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.DichotomyCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWinInst

/-!
# A uniform characterization of `P^{NP[1]} = P^{NP[2]}`

[Fortnow2026, Theorem 15]: the following are equivalent.

* (a) `P^{NP[1]} = P^{NP[2]}` (`Cslib.Complexity.TwoQueries.TwoQueryHypothesis`);
* (b) there are a `SAT` search algorithm `D` and a scaled proof system `P` such that at every
  scale `n`, either `D` does not miss or `P` is complete
  (`Cslib.Complexity.TwoQueries.Dichotomy`), where `D` returns satisfying assignments
  (`Cslib.Complexity.TwoQueries.Dichotomy.Finds`).

The direction (b) ⇒ (a) is elementary and needs only the decision form of `D`
(`Cslib.Complexity.TwoQueries.Dichotomy.twoQueryHypothesis`). The direction (a) ⇒ (b) uses
Theorem 1 of the paper (`Cslib.Complexity.TwoQueries.PH_eq_PNPOne_of_twoQueryHypothesis`), which is
conditional on parts of its Theorems 2 and 3, published results taken as hypotheses: the
unrelativized collapse `P^{NP} = P^{NP[1]}` of Buhrman and Fortnow (`PNPCollapse`) and
`Σ₂ ⊆ S₂P` of Fortnow, Pavan and Sengupta, both under the two-queries hypothesis, and the
pseudorandom generator from a hard truth table (`HardTablePRG`). Cai's `S₂P ⊆ ZPP^{NP}` and
Lemma 10 are proved in the library.

## Main results

* `Cslib.Complexity.TwoQueries.exists_finds_of_twoQueryHypothesis`: (a) ⇒ (b).
* `Cslib.Complexity.TwoQueries.twoQueryHypothesis_iff_exists_finds`: Theorem 15.
* `Cslib.Complexity.TwoQueries.coNP_eq_union_of_twoQueryHypothesis`: Corollary 16 as printed,
  from `P^{NP[1]} = P^{NP[2]}`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- **[Fortnow2026, Theorem 15, (a) ⇒ (b)]: the two-queries hypothesis gives a search algorithm,
which returns satisfying assignments, and a scaled proof system that cannot both fail.**

This is conditional on the parts of Theorems 2 and 3 of the paper that are not proved here, which
the hypotheses state, as for Theorem 1 (`PH_eq_PNPOne_of_twoQueryHypothesis`). -/
theorem exists_finds_of_twoQueryHypothesis (HBF : TwoQueryHypothesis → PNPCollapse)
    (HS : TwoQueryHypothesis → SigmaP 2 encBits ⊆ S2P encBits) (HG : HardTablePRG)
    (H : TwoQueryHypothesis) : ∃ d : Dichotomy, d.Finds :=
  exists_finds_of_PH_subset (PH_eq_PNPOne_of_twoQueryHypothesis HBF HS HG H).subset

/-- **[Fortnow2026, Theorem 15]: `P^{NP[1]} = P^{NP[2]}` holds exactly when there are a `SAT`
search algorithm, which returns satisfying assignments, and a scaled proof system that cannot
both fail at any scale.**

Conditional on the parts of Theorems 2 and 3 of the paper that are not proved here, which the
hypotheses state; the direction (b) ⇒ (a) needs none of them. -/
theorem twoQueryHypothesis_iff_exists_finds (HBF : TwoQueryHypothesis → PNPCollapse)
    (HS : TwoQueryHypothesis → SigmaP 2 encBits ⊆ S2P encBits) (HG : HardTablePRG) :
    TwoQueryHypothesis ↔ ∃ d : Dichotomy, d.Finds :=
  ⟨exists_finds_of_twoQueryHypothesis HBF HS HG, fun ⟨d, _⟩ => d.twoQueryHypothesis⟩

/-- **[Fortnow2026, Corollary 16] as printed** (Question 3 of Buhrman and Fortnow's *Two
queries*): if `P^{NP[1]} = P^{NP[2]}`, every `A ∈ coNP` is the union of `B ∈ NP` and
`C ∈ P/1`, where at every input length `A` agrees with `B` or with `C`
(`Dichotomy.coNP_eq_union` for the pair of Theorem 15).

Conditional on the parts of Theorems 2 and 3 of the paper that are not proved here, which the
hypotheses state. -/
theorem coNP_eq_union_of_twoQueryHypothesis (HBF : TwoQueryHypothesis → PNPCollapse)
    (HS : TwoQueryHypothesis → SigmaP 2 encBits ⊆ S2P encBits) (HG : HardTablePRG)
    (H : TwoQueryHypothesis) {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ coNP enc) :
    ∃ B ∈ NP enc, ∃ C ∈ WithAdvice P enc (fun _ => 1), A = B ∪ C ∧
      ∀ n, (∀ a, (enc a).length = n → (a ∈ A ↔ a ∈ B)) ∨
        ∀ a, (enc a).length = n → (a ∈ A ↔ a ∈ C) :=
  (exists_finds_of_twoQueryHypothesis HBF HS HG H).elim fun d _ => d.coNP_eq_union hA

end Cslib.Complexity.TwoQueries
