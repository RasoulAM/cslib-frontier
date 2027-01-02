/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ShannonCapacity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Clique partitions and strong powers

Exercise 6.14(2–3) of [GuruswamiRudraSudan2025]. Label each coordinate with the index of
its part. Any collision of label vectors would confound two codewords.
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

/-- A coloring of the complement partitions the original graph into at most `c` cliques. -/
theorem indepNum_strongPow_le_of_colorable_compl {V : Type*} {G : SimpleGraph V}
    {c : ℕ} (hc : Gᶜ.Colorable c) (n : ℕ) : (strongPow G n).indepNum ≤ c ^ n := by
  classical
  obtain ⟨f⟩ := hc
  obtain ⟨S, hS⟩ := (strongPow G n).exists_isNIndepSet_indepNum
  have hi : Function.Injective (fun x : S => f ∘ x.val) := by
    intro x y h
    apply Subtype.ext
    by_contra hn
    apply hS.isIndepSet x.property y.property hn
    refine ⟨hn, fun i => ?_⟩
    by_contra! ha
    exact f.valid (show Gᶜ.Adj (x.val i) (y.val i) from ⟨ha.1, ha.2⟩) (congrFun h i)
  simpa only [Fintype.card_coe, hS.card_eq, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi

/-- The four-cycle has two distinguishable symbols per use, even with block coding. -/
theorem shannonCapacity_cycleGraph_four : (cycleGraph 4).shannonCapacity = 2 := by
  have hc : (cycleGraph 4)ᶜ.Colorable 2 :=
    ⟨Coloring.mk ![0, 0, 1, 1] (by decide)⟩
  have hi : (cycleGraph 4).IsIndepSet (↑({0, 2} : Finset (Fin 4))) := by decide
  refine le_antisymm (shannonCapacity_le fun k => ?_) (le_trans ?_ indepNum_le_shannonCapacity)
  · exact_mod_cast indepNum_strongPow_le_of_colorable_compl hc (k + 1)
  · exact_mod_cast (show 2 ≤ (cycleGraph 4).indepNum by
      simpa using hi.card_le_indepNum)

end Cslib.ForMathlib.SimpleGraph
