/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntryCertificate
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkCorrect

/-!
# Tests for the incidence network and entries of Lemma D.2

`enc_structure` word-preservation guards (`encBlock`, `encRowDesc`, `encColDesc`, `encRowCtx`),
hand-checked row/column entries (including sign cancellations and invalid-index / empty-monomial
boundaries), array indexing (including zero-group, unit-radix, and dead-array boundaries),
zero-width block indexing, and assignment counting edge cases.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkIncidence

open Cslib.Circuits.Frontier Cslib.Circuits.Frontier.IncidenceNetwork Turing.MultiTapeTM

/-! ### `enc_structure` word-preservation guards -/

example (b : Block) : encBlock b =
    encProd encIncidences encUnary (b.incidences, b.selected) := rfl

example (r : RowDesc) : encRowDesc r =
    encProd encUnary (encProd encUnary (encProd (encList (encList (encList encNat)))
      (encList encBlock))) (r.P, r.ℓ, r.tests, r.blocks) := rfl

example (c : ColDesc) : encColDesc c =
    encProd encUnary (encProd (encList encNat) (encList encBlock))
      (c.P, c.vars, c.blocks) := rfl

example (ctx : RowCtx) : encRowCtx ctx =
    encProd encUnary (encProd encUnary (encProd (encList (encList (encList encNat))) encIncidences))
      (ctx.P, ctx.ℓ, ctx.tests, ctx.sel) := rfl

/-! ### Entries and sign cancellation -/

private abbrev b₁ : Block := ⟨[(0, 0), (0, 1)], 1⟩
private abbrev b₂ : Block := ⟨[(1, 0), (1, 1), (1, 2)], 2⟩
private abbrev entrySys : List (List (List ℕ)) := [[[0], [1]], [[2], [2, 3]]]
private abbrev blk : Block := ⟨[(0, 0), (0, 1), (1, 2), (1, 3)], 3⟩
private abbrev row : RowDesc := ⟨4, 2, entrySys, [blk]⟩

example : blockWires b₁ = 1 ∧ blockWires b₂ = 2 ∧
    blockIndices [b₁, b₂] [true, false, true] = [1, 2] ∧
    selected [b₁, b₂] [1, 2] = [(0, 0), (1, 0), (1, 1)] ∧
    validIndices [b₁, b₂] [1, 2] = true ∧ validIndices [b₁, b₂] [1, 3] = false ∧
    colEntry ⟨3, [0, 1, 2], [b₁]⟩ [true] = [4] ∧
    rowEntry row [true, true] = [0, 10] ∧
    rowEntry row [false, false] = [1, 10] ∧
    rowEntry row [false, true] = [0, 0] := by
  decide

example : rowEntry ⟨2, 1, [[[0]]], [b₂]⟩ [true, true] = [] :=
  rowEntry_of_not_valid (by decide)

example :
    validIndices [⟨[], 1⟩] [] = false ∧
    validIndices [b₁, b₂] [] = false ∧
    validIndices [b₁, b₂] [1] = false ∧
    validIndices [b₁, b₂] [1, 2, 999] = false ∧
    validIndices [] [999] = false ∧
    validIndices [] [] = true ∧
    validIndices [b₁, b₂] [1, 2] = true := by
  decide

/-! ### Incidence network structure and boundaries -/

private abbrev netSys : List (List (List ℕ)) := [[[0, 1], [2]], [[1]], [[0], [1, 2]]]
private abbrev netG : ℕ × DescribedNetwork Desc := network 4 4 2 4 6 3 netSys [1, 1, 0, 1]

example : pairInc 2 netSys 0 0 = [(0, 0), (0, 2), (1, 0), (1, 2)] ∧
    pairInc 2 netSys 1 0 = [] ∧ numInc netSys = 7 ∧
    arrayOfIndex 2 4 131 = [1, 1, 0, 1] ∧
    arrayOfIndex 0 4 0 = [] ∧ arrayOfIndex 2 0 0 = [0, 0, 0, 0] ∧
    live 2 4 [1, 1, 0, 1] = true ∧ live 2 2 [1, 1, 0, 1] = false ∧
    numWires 2 netSys [1, 1, 0, 1] = 3 ∧
    netG.1 = 5 ∧ netG.2.numEdges = 6 ∧ netG.2.vertices.length = 10 ∧
    [0, 1, 2].map (wireIndex (fun b => [1, 0, 2].getD b 0) [true, false, true]) = [1, 0, 2] := by
  decide

-- Exceeding cap and empty-pair boundaries both contract to zero.
example : (network 4 4 2 1 6 3 netSys (arrayOfIndex 2 1 3)).2.polyContraction incEntry = 0 :=
  polyContraction_network_of_not_live (by decide)

example : (network 4 4 2 1 6 3 netSys (arrayOfIndex 2 1 4)).2.polyContraction incEntry = 0 :=
  polyContraction_network_of_lt_degree (g := 1) (h := 0) (by decide) (by decide) (by decide)

-- Absent variable stays free; constant-one test leaves no assignments.
example : incidenceCount (5, 2, [[[0]]]) = 2 := by
  rw [incidenceCount_eq_rootCount 1 5 2 (by decide) [[[0]]]
    (by simp [Cslib.Complexity.IsCanonicalEquation, Cslib.Complexity.IsCanonicalMonomial])
    (by simp) (by simp) (by decide)]
  decide

example : incidenceCount (0, 1, [[[]]]) = 0 := by
  rw [incidenceCount_eq_rootCount 0 0 1 (by decide) [[[]]]
    (by simp [Cslib.Complexity.IsCanonicalEquation, Cslib.Complexity.IsCanonicalMonomial])
    (by simp) (by simp) (by decide)]
  decide

end CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkIncidence
