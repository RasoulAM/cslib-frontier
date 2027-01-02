/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.MonotoneCircuits
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.TseitinLowerBounds

/-!
# DAG-like Query-to-Communication Lifting (Garg–Göös–Kamath–Sokolov)

Umbrella module re-exporting the DAG-like query-to-communication lifting theorem of Garg, Göös,
Kamath, and Sokolov [GargGoosKamathSokolov2020] and its applications to monotone Boolean circuits
and unrestricted-weight Cutting Planes refutations.

## Submodules

* `CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs`: `CnfSearch`, `TriangleDag`,
  `RectangleDag`, `RectangleDag.toTriangleDag`, and expanding `DagProtocol`s into binary
  triangle-DAGs (`DagProtocol.Solves.exists_triangleDag`).
* `CslibFrontier.Computability.Communication.Lifting.DagLifting.ErrorSets`: internal bottom-up
  density peeling and Bob quantile error sets (`cumErrors`) consumed by `Lifting`.
* `CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting`: top-down invariant
  descent and the GGKS lifting theorems from `CNF.DuplicatorStrategy` / Resolution width to
  `TriangleDag`, `RectangleDag`, and `DagProtocol` size
  (`two_pow_lt_triangleDag_of_duplicatorStrategy`).
* `CslibFrontier.Computability.Communication.Lifting.DagLifting.MonotoneCircuits`: monotone CSP
  encodings (`liftedMonoFn`, `aliceEncode`, `bobEncode`), compilation of monotone circuits to
  depth-`3` `DagProtocol`s (`exists_dagProtocol_of_monotone_circuit`), and exponential monotone
  circuit lower bounds (`two_pow_lt_monotone_circuit_size_of_duplicatorStrategy`).
* `CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes`: binary-encoded
  lifted CNFs (`liftedCNF`, `liftedClause`), compilation of semantic and syntactic Cutting Planes
  refutations to `TriangleDag`s (`exists_triangleDag_of_isSemanticRefutation_ineq`), and
  exponential refutation size lower bounds
  (`two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF`).
* `CslibFrontier.Computability.Communication.Lifting.DagLifting.TseitinLowerBounds`: unconditional
  `2 ^ (N ^ Ω(1))` monotone Boolean circuit and semantic/syntactic Cutting Planes lower bounds on
  non-constructively obtained lifted expander Tseitin formulas
  (`exists_tseitinExpander_monotone_circuit_lb`, `exists_tseitinExpander_cuttingPlanes_lb`).

## Implementation notes

This file re-exports the five public submodules under `DagLifting/` (keeping `ErrorSets` internal
to `Lifting`) so downstream callers importing
`CslibFrontier.Computability.Communication.Lifting.DagLifting` retain the full public API
unchanged.

## References

* [A. Atserias and V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/
