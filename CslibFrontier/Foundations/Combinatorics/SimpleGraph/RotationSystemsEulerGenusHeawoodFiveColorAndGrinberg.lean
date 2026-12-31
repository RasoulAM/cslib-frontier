/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.CycleCover
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.Grinberg46
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.GrinbergIdentity
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.HeawoodColoring
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.HeawoodCrossing
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.PlanarGenusBounds
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.ToroidalAndPlatonic

/-!
# Combinatorial Rotation Systems, Orientable and Euler Genus, Platonic Maps, Heawood, and Grinberg

Umbrella module re-exporting the computable (`0` `noncomputable` public declarations), zero-`Real`,
zero-`Complex`, and zero-topology development of orientable combinatorial map theory on polymorphic
finite simple graphs `SimpleGraph V`:

* `RotationSystems`: computable permutation orbits, connected components, `GraphRotationSystem`,
  face orbits (`faceNext`, `dartFaceSet`, `faceCount`), `eulerGenus` (`2 c - χ`),
  `orientableGenus` (`g`), and basic handshake laws.
* `EulerPoincare`: single-edge deletion (`deleteEdgeRot`) and the unconditional Euler–Poincaré
  identity `V + F + 2 g = E + 2 c` with its edge-deletion trichotomy.
* `PlanarGenusBounds`: `IsCombPlanar`, edge-closed component splitting, planar and bounded-genus
  edge and minimum-degree inequalities, and subgraph/vertex-deletion genus monotonicity.
* `CycleCover`: computable cyclic-table rotation constructors and fast face-cycle cover
  certificates (`faceSet_of_cycle_cover`).
* `ToroidalAndPlatonic`: nonplanarity and minimal toroidal genus `1` of `K_5`, `K_{3,3}`, and
  `K_7`, plus the complete Schläfli classification (`iff`) and realizations of all five Platonic
  spherical maps (`IsPlatonicSphericalMap`).
* `HeawoodCrossing` & `HeawoodColoring`: pure rotation-system proof of Heawood's Planar Five-Color
  Theorem and the all-genus `heawoodNumber g` map-coloring theorem (sharp on toroidal `K_7`).
* `GrinbergIdentity` & `Grinberg46`: Grinberg's planar Hamiltonian face-partition identity and the
  `46`-vertex `3`-connected cubic planar non-Hamiltonian Grinberg graph.

This module works natively on polymorphic finite `SimpleGraph V`, complementing the listed-graph
complexity module `CslibFrontier/Computability/Complexity/Problems/Graph/RotationSystem.lean`.
-/
