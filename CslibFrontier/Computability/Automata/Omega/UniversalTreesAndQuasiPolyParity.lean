/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.Basic
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.JLTree
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.LowerBound
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.ValueIter
public import CslibFrontier.Init

/-!
# Universal Trees, Combinatorial Value Iteration, and the Tight Universal-Tree Pincer

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the universal-tree combinatorial step after [JurdzinskiLazic2017] and the
matching universal-tree lower bound ([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]), with
[CaludeJainKhoussainovLiStephan2017] cited for background on the quasipolynomial parity-game
breakthrough.

## Scope

* **Algorithmic attribution:** Formalizes the universal-tree progress-measure and value-iteration
  combinatorial step after [JurdzinskiLazic2017] (and the matching universal-tree lower bound of
  [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]); it does **not** formalize the play-summary
  algorithm of [CaludeJainKhoussainovLiStephan2017].
* **Cost-model scope:** `ParityGame.treeValueIter_correct_and_liftOutDegSum_le` and
  `ParityGame.treeValueIter_jlTree_liftOutDegSum_le` bound only the combinatorial lifted-vertex
  out-degree sum `(res.2.map G.outDeg).sum`, **not** a `WordRAM`/`MultiTapeTM` machine running-time
  theorem and not literal scan steps in `treeValueIterFrom` or `liftEdge`.
* **Materialized tree representation:** No succinct or nearly-linear-space data structure is
  formalized; `jlTree` and `OrdTree.leaves` are explicitly materialized and linearly scanned in
  `liftEdge`.
* **Uncompressed priority parameter `h`:** Value-iteration bounds take an uncompressed priority
  bound `hPrio : ∀ u, G.prio u < 2 * h` without priority compression to `≤ |V|`, so the `jlTree`
  lift-trace bound is quasipolynomial in `|V| + h` (unary priorities) and quasipolynomial in `|V|`
  only after compressing priorities to `h ≤ poly(|V|)`.

## Module structure

* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.Basic`: uniform-depth ordered rooted
  trees (`OrdTree`, `OrdTree.WellTrimmed`, `OrdTree.leaves`), ordered and unordered embeddings
  (`OrdTree.Embeds`, `OrdTree.UnorderedEmbeds`), `(n, h)`-universality (`IsUniversalTree`,
  `IsUnorderedUniversalTree`), and `leafCount_le_of_unorderedEmbeds`.
* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.JLTree`: Jurdziński-Lazić balanced
  universal tree (`jlTree`), universality (`jlTree_isUniversalTree`), sharp binomial leaf bound
  (`jlTree_leafCount_le_choose`), and quasipolynomial / logarithmic-priority leaf bounds
  (`jlTree_leafCount_quasipoly_and_logPoly`).
* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.LowerBound`: Czerwiński et al.
  recursive lower bound (`universalTreeLB`, `universalTreeLB_le_leafCount`), canonical minimal
  unordered universal tree (`unorderedUnivTree`, `unorderedUnivTree_isUniversal_and_exact`), and
  two-sided binomial pincer and superpolynomial barrier (`universalTree_tight_quasipoly_pincer`).
* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.ValueIter`: universal-tree progress
  measures (`TreeMeasure`, `ParityGame.IsTreeProgressMeasure`), completeness
  (`ParityGame.mem_winEven_iff_treeProgressMeasure`), deterministic value iteration
  (`ParityGame.treeValueIter`, `ParityGame.treeValueIter_correct_and_liftOutDegSum_le`), and the
  `jlTree` combinatorial lift-trace bound (`ParityGame.treeValueIter_jlTree_liftOutDegSum_le`).

## Main definitions

* `Cslib.Automata.Omega.OrdTree`, `Cslib.Automata.Omega.OrdTree.leafCount`,
  `Cslib.Automata.Omega.OrdTree.WellTrimmed`, `Cslib.Automata.Omega.OrdTree.leaves`:
  uniform-depth finite ordered rooted trees and their reverse-lex leaf lists.
* `Cslib.Automata.Omega.OrdTree.Embeds`, `Cslib.Automata.Omega.OrdTree.UnorderedEmbeds`,
  `Cslib.Automata.Omega.IsUniversalTree`, `Cslib.Automata.Omega.IsUnorderedUniversalTree`:
  ordered and unordered tree embeddings and `(n, h)`-universality predicates.
* `Cslib.Automata.Omega.TreeMeasure`, `Cslib.Automata.Omega.ParityGame.IsTreeProgressMeasure`,
  `Cslib.Automata.Omega.ParityGame.treeValueIter`: universal-tree progress measures and
  deterministic choice-free monotone value iteration.
* `Cslib.Automata.Omega.jlTree`, `Cslib.Automata.Omega.universalTreeLB`,
  `Cslib.Automata.Omega.unorderedUnivTree`: Jurdziński-Lazić balanced universal trees (explicitly
  materialized), Czerwiński et al. recursive lower bound, and canonical minimal unordered universal
  trees.

## Main results

* `Cslib.Automata.Omega.ParityGame.mem_winEven_iff_treeProgressMeasure`: completeness of
  universal-tree progress measures.
* `Cslib.Automata.Omega.ParityGame.treeValueIter_correct_and_liftOutDegSum_le`: correctness and
  combinatorial lifted-vertex out-degree sum bound for `ParityGame.treeValueIter`.
* `Cslib.Automata.Omega.jlTree_isUniversalTree`, `Cslib.Automata.Omega.jlTree_leafCount_le_choose`,
  `Cslib.Automata.Omega.jlTree_leafCount_quasipoly_and_logPoly`,
  `Cslib.Automata.Omega.ParityGame.treeValueIter_jlTree_liftOutDegSum_le`: Jurdziński-Lazić
  balanced tree bounds and combinatorial lift-trace bound in `|V|` and uncompressed `h`.
* `Cslib.Automata.Omega.universalTreeLB_le_leafCount`,
  `Cslib.Automata.Omega.unorderedUnivTree_isUniversal_and_exact`,
  `Cslib.Automata.Omega.universalTree_tight_quasipoly_pincer`: Czerwiński et al. matching
  unordered lower bound, sharpness, and superpolynomial barrier.

## References

* [CaludeJainKhoussainovLiStephan2017]
* [JurdzinskiLazic2017]
* [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]
* [Jurdzinski2000]
-/

assert_not_exists Real
assert_not_exists Complex
