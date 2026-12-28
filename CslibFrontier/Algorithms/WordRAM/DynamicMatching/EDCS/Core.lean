/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Spec
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Layout
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Primitives
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.DLList
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.HandlePool
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.UnlinkFree

/-!
# Core Specification and Word-RAM Layout for Dynamic EDCS Matching

Umbrella module re-exporting the parameter regime, relational state-transition specification,
Word-RAM memory layout, reusable data-structure primitives, representation invariants,
initialization routine, and handle-pool / doubly-linked-list subroutines for deterministic fully
dynamic `(3/2 + ε)`-approximate maximum bipartite matching via an **Edge-Degree Constrained
Subgraph (EDCS)** ([BernsteinStein2015]; [BernsteinStein2016]; [AssadiBernstein2019]), lazy
periodic epoch rebuilding ([GuptaPeng2013]), and truncated `K`-phase Hopcroft-Karp
augmentation ([HopcroftKarp1973]; [CLRS2009], Problem 26-6).

The pure combinatorial EDCS definitions, approximation/sparsity bounds, `3/2` sharpness witness,
truncated Hopcroft-Karp guarantee, and lazy epoch preservation lemma are reused from
`CslibFrontier.Algorithms.Lean.MaxFlow.EDCS`. Together with `EDCS.Maintenance`, this core layer
certifies the `Basis.standard` memory layout, initialization, handle-pool operations, and
lazy-scan maintenance-potential invariants only; top-level Hopcroft-Karp epoch assembly, operation
dispatch, and an end-to-end `StateTransitionImpl` certifying `charge` are not yet formalized. The
`balancedParams` instantiation targets a deterministic lazy-scan `O(invEps^2 * √(max nL nR))`
amortized update budget in static `O((nL + nR) * √(max nL nR) + maxEdges)` space, distinct from
the `O(m^{1/4} * ε^{-2.5})` update bound of [BernsteinStein2015] and [BernsteinStein2016].

## Submodules

* `EDCS.Core.Spec`: `Params`, `balancedParams`, `balancedParams_approx`, `balancedParams_charge_le`,
  `AbstractState`, `Op`, `spec`, `initState`, and `charge`.
* `EDCS.Core.Layout`: 48-register allocation, 58-word header slots, contiguous array base
  addresses (`aUEnd` .. `aHK`, `ptrSlotVal`), and header/array load-store step combinators.
* `EDCS.Core.Primitives`: finite-range pigeonhole and potential sum-update identities, guarded
  work-stack (`StackInv`, `pushStackCode`), and swap-with-last active-vertex set (`ActInv`,
  `actAddCode`, `actRemCode`).
* `EDCS.Core.DLList`: 1-based doubly-linked chains (`DLChain`, `optSucc`) and prepend/unlink
  subroutines (`dlInsertCode`, `dlUnlinkCode`).
* `EDCS.Core.Invariants`: memory invariants (`HdrInv`, `PoolInv`, `SubgraphInv`, `EDCSMaintInv`,
  `MatchInv`, `EpochInv`, `QuiescentInv`, `Rep`), exact integer potentials (`memPotMaint`,
  `memPotEpoch`, `memPot`), combinatorial EDCS/matching bridges, and congruence lemmas (`*.of_eq`).
* `EDCS.Core.Init`: `O(1)` memory-span allocation (`allocSpanCode`) and fresh header initialization
  (`initSetupCode`, `exec_initSetupCode`).
* `EDCS.Core.HandlePool`: shared edge-operation frame helpers, handle allocation, and
  `G`-adjacency linking (`allocAndLinkGCode`, `exec_allocAndLinkGCode`).
* `EDCS.Core.UnlinkFree`: `G`-adjacency unlinking and handle recycling (`unlinkAndFreeGCode`,
  `exec_unlinkAndFreeGCode`).

## Implementation notes

This file re-exports the split `EDCS.Core.*` submodules via `public import` so downstream clients
(`EDCS.Maintenance`, tests, and future top-level assembly) keep a stable single import path while
the underlying definitions and proofs compile in parallel across focused submodules.

## References

* [A. Bernstein and C. Stein, *Fully Dynamic Matching in Bipartite Graphs*, ICALP 2015,
  LNCS 9134, pp. 167-179][BernsteinStein2015]
* [A. Bernstein and C. Stein, *Faster Fully Dynamic Matchings with Small Approximation Ratios*,
  SODA 2016, pp. 692-711][BernsteinStein2016]
* [S. Assadi and A. Bernstein, *Towards a Unified Theory of Sparsification for Matching Problems*,
  SOSA 2019, OASIcs 69, pp. 11:1-11:20][AssadiBernstein2019]
* [M. Gupta and R. Peng, *Fully Dynamic (1 + ε)-Approximate Matchings*, FOCS 2013,
  pp. 548-557][GuptaPeng2013]
* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [D. König, *Gráfok és mátrixok*][Koenig1931]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17 & Problem 26-6][CLRS2009]
* [J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*][Reynolds2002]
-/
