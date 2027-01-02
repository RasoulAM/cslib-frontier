/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator
import CslibFrontier.Logics.FirstOrder.FiniteVariable.WeisfeilerLeman

/-!
# Cai–Fürer–Immerman separation of `C^{k+1}` and `k`-WL from graph isomorphism

For every `k : ℕ`, the uncolored Cai–Fürer–Immerman graphs `SimpleGraph.cfiEven k` and
`SimpleGraph.cfiOdd k` over `K_{2k + 4}` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI`)
are finite, nonempty, and non-isomorphic (`SimpleGraph.isEmpty_iso_cfiEven_cfiOdd`), yet
indistinguishable by `(k + 1)`-variable counting logic `C^{k+1}`, `(k + 1)`-variable first-order
logic `FO^{k+1}`, and `k`-dimensional Weisfeiler–Leman (`k`-WL) ([CaiFurerImmerman1992], Section 6).

* **Specialization of the haven lower bound to `K_m`.** Whenever `2d + 4 ≤ m`, the complete graph
  `⊤ : SimpleGraph (Fin m)` is connected and carries the canonical haven `SimpleGraph.Haven.top` of
  order `2d + 3 ≤ m`, so the general results of
  `CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator` directly yield Duplicator's win
  in the infinite `(d + 1)`-pebble bijective game (`bijPebbleWinsForever_cfiGraph_zero_single`),
  `d`-WL histogram equality (`wlHistogram_cfiGraph_eq`), and the same-vertex-type separation
  (`exists_nonisomorphic_wlHistogram_eq`).
* **Logical and `k`-WL consequences.** Specializing `m = 2k + 4` gives Duplicator's win in the
  infinite `(k + 1)`-pebble bijective game on `cfiEven k` and `cfiOdd k`
  (`bijPebbleWinsForever_cfiEven_cfiOdd`), hence agreement on all `C^{k+1}` and `FO^{k+1}` sentences
  (`realize_countingFormula_cfiEven_iff_cfiOdd`, `realize_formula_cfiEven_iff_cfiOdd`) and equality
  of `d`-WL histograms in every round for all `d ≤ k` (`wlHistogram_cfiEven_eq_cfiOdd_of_le`,
  `wlHistogram_cfiEven_eq_cfiOdd`). Using complete base graphs `K_{2k + 4}` yields graphs of size
  exponential in `k` rather than the `O(k)`-vertex expander construction of [CaiFurerImmerman1992].

## Main results

* `Cslib.Logic.FO.bijPebbleWinsForever_cfiGraph_zero_single`,
  `Cslib.Logic.FO.bijPebbleWinsForever_cfiEven_cfiOdd_of_le`,
  `Cslib.Logic.FO.bijPebbleWinsForever_cfiEven_cfiOdd`,
  `Cslib.Logic.FO.bijPebbleWins_cfiEven_cfiOdd`,
  `Cslib.Logic.FO.pebbleWinsForever_cfiEven_cfiOdd`: Duplicator wins the `(k + 1)`-pebble bijective
  and ordinary pebble games on `cfiEven k` and `cfiOdd k`.
* `Cslib.Logic.FO.realize_countingFormula_cfiEven_iff_cfiOdd`,
  `Cslib.Logic.FO.realize_formula_cfiEven_iff_cfiOdd`: `cfiEven k` and `cfiOdd k` satisfy the same
  `C^{k+1}` and `FO^{k+1}` sentences.
* `Cslib.Logic.FO.wlHistogram_cfiGraph_eq`, `Cslib.Logic.FO.wlHistogram_cfiEven_eq_cfiOdd_of_le`,
  `Cslib.Logic.FO.wlHistogram_cfiEven_eq_cfiOdd`, `Cslib.Logic.FO.colorHistogram_cfiEven_eq_cfiOdd`:
  `k`-WL (and `1`-WL color refinement for `1 ≤ k`) cannot distinguish `cfiEven k` from `cfiOdd k`.
* `Cslib.Logic.FO.bijPebbleWinsForever_cfiGraph_empty`,
  `Cslib.Logic.FO.realize_countingFormula_cfiGraph_iff`: any two twist functions on `K_m` (`2d + 4 ≤
  m`) yield `(d + 1)`-pebble bijectively equivalent and `C^{d+1}`-equivalent CFI graphs.
* `Cslib.Logic.FO.exists_nonisomorphic_wlHistogram_eq`: for every `k : ℕ`, there exist two
  non-isomorphic simple graphs on the same finite nonempty vertex type that agree on `k`-WL in every
  round and on every `C^{k+1}` sentence.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6.
-/

public section

open FirstOrder Language Structure SimpleGraph

namespace Cslib.Logic.FO

/-! ### Bijective pebble game, counting logic, and `k`-WL on CFI graphs -/

section MainResults

/-- Whenever `2 * d + 4 ≤ m`, Duplicator wins the infinite `(d + 1)`-pebble bijective game from `∅`
between `cfiGraph m 0` and `cfiGraph m (Pi.single u₀ 1)`. -/
theorem bijPebbleWinsForever_cfiGraph_zero_single {d m : ℕ} (hm : 2 * d + 4 ≤ m) (u₀ : Fin m)
    (a : Fin (d + 1) → CFIVertex m 0) (b : Fin (d + 1) → CFIVertex m (Pi.single u₀ 1)) :
    (letI := (cfiGraph m 0).structure; letI := (cfiGraph m (Pi.single u₀ 1)).structure
      BijPebbleWinsForever Language.graph ∅ a b) := by
  have ht : 2 * d + 3 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    omega
  exact bijPebbleWinsForever_cfiGraphOn_zero_single (Haven.top (2 * d + 3) ht) le_rfl (by simp) a b

/-- For every `d ≤ k`, Duplicator wins the infinite `(d + 1)`-pebble bijective game from `∅` between
`cfiEven k` and `cfiOdd k`. -/
theorem bijPebbleWinsForever_cfiEven_cfiOdd_of_le {d k : ℕ} (hd : d ≤ k)
    (a : Fin (d + 1) → CFIVertex (2 * k + 4) 0)
    (b : Fin (d + 1) → CFIVertex (2 * k + 4) (Pi.single 0 1)) :
    (letI := (cfiEven k).structure; letI := (cfiOdd k).structure
      BijPebbleWinsForever Language.graph ∅ a b) :=
  bijPebbleWinsForever_cfiGraph_zero_single (by omega) 0 a b

/-- **Cai–Fürer–Immerman pebble-game lower bound** ([CaiFurerImmerman1992], Section 6): Duplicator
wins the infinite `(k + 1)`-pebble bijective game from `∅` between `cfiEven k` and `cfiOdd k`. -/
theorem bijPebbleWinsForever_cfiEven_cfiOdd (k : ℕ)
    (a : Fin (k + 1) → CFIVertex (2 * k + 4) 0)
    (b : Fin (k + 1) → CFIVertex (2 * k + 4) (Pi.single 0 1)) :
    (letI := (cfiEven k).structure; letI := (cfiOdd k).structure
      BijPebbleWinsForever Language.graph ∅ a b) :=
  bijPebbleWinsForever_cfiEven_cfiOdd_of_le le_rfl a b

/-- Finite-round form of `bijPebbleWinsForever_cfiEven_cfiOdd`: Duplicator wins every `n`-round
`(k + 1)`-pebble bijective game from `∅` between `cfiEven k` and `cfiOdd k`. -/
theorem bijPebbleWins_cfiEven_cfiOdd (k n : ℕ)
    (a : Fin (k + 1) → CFIVertex (2 * k + 4) 0)
    (b : Fin (k + 1) → CFIVertex (2 * k + 4) (Pi.single 0 1)) :
    (letI := (cfiEven k).structure; letI := (cfiOdd k).structure
      BijPebbleWins Language.graph n ∅ a b) := by
  let := (cfiEven k).structure
  let := (cfiOdd k).structure
  exact (bijPebbleWinsForever_cfiEven_cfiOdd k a b).genPebbleWins n

/-- Duplicator wins the infinite ordinary `(k + 1)`-pebble game from `∅` between `cfiEven k` and
`cfiOdd k`. -/
theorem pebbleWinsForever_cfiEven_cfiOdd (k : ℕ)
    (a : Fin (k + 1) → CFIVertex (2 * k + 4) 0)
    (b : Fin (k + 1) → CFIVertex (2 * k + 4) (Pi.single 0 1)) :
    (letI := (cfiEven k).structure; letI := (cfiOdd k).structure
      PebbleWinsForever Language.graph ∅ a b) := by
  let := (cfiEven k).structure
  let := (cfiOdd k).structure
  exact (bijPebbleWinsForever_cfiEven_cfiOdd k a b).pebbleWinsForever

/-- **Cai–Fürer–Immerman `C^{k+1}` lower bound** ([CaiFurerImmerman1992], Section 6): the
non-isomorphic graphs `cfiEven k` and `cfiOdd k` satisfy the same `(k + 1)`-variable counting
sentences. -/
theorem realize_countingFormula_cfiEven_iff_cfiOdd {k : ℕ}
    {φ : FiniteVariable.CountingFormula Language.graph (k + 1)} (hφ : φ.freeVars = ∅)
    (a : Fin (k + 1) → CFIVertex (2 * k + 4) 0)
    (b : Fin (k + 1) → CFIVertex (2 * k + 4) (Pi.single 0 1)) :
    (letI := (cfiEven k).structure; φ.Realize a) ↔
      (letI := (cfiOdd k).structure; φ.Realize b) := by
  let := (cfiEven k).structure
  let := (cfiOdd k).structure
  exact (bijPebbleWinsForever_cfiEven_cfiOdd k a b).realize_iff (by simp [hφ])

/-- The non-isomorphic graphs `cfiEven k` and `cfiOdd k` satisfy the same `(k + 1)`-variable
first-order sentences (`FO^{k+1}`). -/
theorem realize_formula_cfiEven_iff_cfiOdd {k : ℕ}
    {φ : FiniteVariable.Formula Language.graph (k + 1)} (hφ : φ.freeVars = ∅)
    (a : Fin (k + 1) → CFIVertex (2 * k + 4) 0)
    (b : Fin (k + 1) → CFIVertex (2 * k + 4) (Pi.single 0 1)) :
    (letI := (cfiEven k).structure; φ.Realize a) ↔
      (letI := (cfiOdd k).structure; φ.Realize b) := by
  let := (cfiEven k).structure
  let := (cfiOdd k).structure
  exact (pebbleWinsForever_cfiEven_cfiOdd k a b).realize_iff (by simp [hφ])

/-- Whenever `2 * d + 4 ≤ m`, any two twist functions `f, g : Fin m → ZMod 2` produce CFI graphs
with identical `d`-WL histograms in every round `n`. -/
theorem wlHistogram_cfiGraph_eq {d m : ℕ} (hm : 2 * d + 4 ≤ m) (f g : Fin m → ZMod 2) (n : ℕ) :
    (cfiGraph m f).wlHistogram d n = (cfiGraph m g).wlHistogram d n := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have ht : 2 * d + 3 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    omega
  exact wlHistogram_cfiGraphOn_eq connected_top (Haven.top (2 * d + 3) ht) le_rfl f g n

/-- For every `d ≤ k` and every round `n`, `cfiEven k` and `cfiOdd k` have the same `d`-WL
histogram. -/
theorem wlHistogram_cfiEven_eq_cfiOdd_of_le {d k : ℕ} (hd : d ≤ k) (n : ℕ) :
    (cfiEven k).wlHistogram d n = (cfiOdd k).wlHistogram d n :=
  wlHistogram_cfiGraph_eq (by omega) _ _ n

/-- **Cai–Fürer–Immerman `k`-WL lower bound** ([CaiFurerImmerman1992], Section 6): for every
dimension `k` and round `n`, `cfiEven k` and `cfiOdd k` have the same `k`-WL histogram while being
non-isomorphic (`SimpleGraph.not_nonempty_iso_cfiEven_cfiOdd k`). -/
theorem wlHistogram_cfiEven_eq_cfiOdd (k n : ℕ) :
    (cfiEven k).wlHistogram k n = (cfiOdd k).wlHistogram k n :=
  wlHistogram_cfiEven_eq_cfiOdd_of_le le_rfl n

/-- When `1 ≤ k`, `1`-dimensional color refinement (`SimpleGraph.colorHistogram`) agrees on
`cfiEven k` and `cfiOdd k` in every round `n`. -/
theorem colorHistogram_cfiEven_eq_cfiOdd {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (cfiEven k).colorHistogram (fun _ => ()) n = (cfiOdd k).colorHistogram (fun _ => ()) n :=
  forall_wlHistogram_one_eq_iff.1 (wlHistogram_cfiEven_eq_cfiOdd_of_le hk) n

/-- Whenever `2 * d + 4 ≤ m`, Duplicator wins the infinite `(d + 1)`-pebble bijective game from `∅`
between `cfiGraph m f` and `cfiGraph m g` for arbitrary twist functions `f, g : Fin m → ZMod 2`. -/
theorem bijPebbleWinsForever_cfiGraph_empty {d m : ℕ} (hm : 2 * d + 4 ≤ m)
    {f g : Fin m → ZMod 2} (a : Fin (d + 1) → CFIVertex m f) (b : Fin (d + 1) → CFIVertex m g) :
    (letI := (cfiGraph m f).structure; letI := (cfiGraph m g).structure
      BijPebbleWinsForever Language.graph ∅ a b) :=
  bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq.2 (wlHistogram_cfiGraph_eq hm f g)

/-- Whenever `2 * d + 4 ≤ m`, `cfiGraph m f` and `cfiGraph m g` satisfy the same `C^{d+1}`
sentences for arbitrary twist functions `f, g : Fin m → ZMod 2`. -/
theorem realize_countingFormula_cfiGraph_iff {d m : ℕ} (hm : 2 * d + 4 ≤ m)
    {f g : Fin m → ZMod 2} {φ : FiniteVariable.CountingFormula Language.graph (d + 1)}
    (hφ : φ.freeVars = ∅) (a : Fin (d + 1) → CFIVertex m f) (b : Fin (d + 1) → CFIVertex m g) :
    (letI := (cfiGraph m f).structure; φ.Realize a) ↔
      (letI := (cfiGraph m g).structure; φ.Realize b) :=
  realize_countingFormula_iff_of_wlHistogram_eq (wlHistogram_cfiGraph_eq hm f g φ.quantifierRank)
    le_rfl hφ a b

/-- **Cai–Fürer–Immerman separation of `k`-WL and `C^{k+1}` from graph isomorphism.** For every
`k : ℕ`, there exist two non-isomorphic simple graphs on the same finite nonempty vertex type whose
`k`-WL histograms agree in every round and which satisfy the same `C^{k+1}` sentences. -/
theorem exists_nonisomorphic_wlHistogram_eq (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G H : SimpleGraph V),
      IsEmpty (G ≃g H) ∧
        (∀ n, G.wlHistogram k n = H.wlHistogram k n) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph (k + 1),
          φ.freeVars = ∅ →
            ∀ a b : Fin (k + 1) → V,
              ((letI := G.structure; φ.Realize a) ↔ (letI := H.structure; φ.Realize b)) := by
  have ht : 2 * k + 3 ≤ Fintype.card (Fin (2 * k + 4)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨G, H, hne, -, hwl, hC⟩ :=
    exists_nonisomorphic_cfiGraphOn_of_haven connected_top (Haven.top (2 * k + 3) ht) le_rfl
  exact ⟨_, inferInstance, ⟨⟨0, Fintype.card_pos⟩⟩, G, H, hne, hwl, hC⟩

end MainResults

end Cslib.Logic.FO
