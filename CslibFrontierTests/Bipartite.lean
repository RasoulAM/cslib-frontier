/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching
import CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching.Separation
import CslibFrontier.Computability.Complexity.Problems.Bipartite.LogSpace
import CslibFrontier.Computability.Complexity.Problems.Bipartization
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership

/-!
# Bipartiteness and bipartite perfect matching tests

Consolidated logspace bipartiteness, monotone matching reduction, and polynomial-time bipartite
perfect matching decider tests.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.Bipartite

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Bipartite

open Cslib Cslib.Complexity Cslib.Complexity.Bipartite

/-- The single edge `0 — 1`. -/
private def edge : UGraphInstance where
  n := 2
  adj a b := decide (a ≠ b)
  symm a b := by simp [ne_comm]
  loopless a := by simp

/-- The single edge is bipartite: colour each vertex by itself. -/
private theorem edge_mem : edge ∈ Bipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => v) fun {a b} h => by
    have h' : edge.adj a b = true := h
    simpa [edge] using h'⟩

example : edge ∈ Bipartite := edge_mem

example : triangle ∉ Bipartite := triangle_notMem

-- The shared triangle needs exactly one deletion in each problem.
example :
    OddCycleTransversal.ValidOutput ⟨triangle, 0⟩ [false] ∧
      EdgeBipartization.ValidOutput ⟨triangle, 0⟩ [false] := by
  exact ⟨.inl ⟨rfl, mt OddCycleTransversal.mem_zero_iff.mp triangle_notMem⟩,
    .inl ⟨rfl, mt EdgeBipartization.mem_zero_iff.mp triangle_notMem⟩⟩

-- Delete vertex 0 and give vertices 1 and 2 opposite colours.
example : OddCycleTransversal.ValidOutput ⟨triangle, 1⟩
    (true :: (Cslib.Encoding.delimit [true, false, false] ++ [false, false, true])) := by
  refine .inr ⟨{(0 : Fin 3)}, fun i => decide (i.val = 2), ⟨by decide, ?_⟩, by decide⟩
  simp only [UGraphInstance.graph_adj]
  decide

-- Deleting just the edge {0, 1} sets two bits in the answer matrix.
example : EdgeBipartization.ValidOutput ⟨triangle, 1⟩
    (true :: [false, true, false, true, false, false, false, false, false]) := by
  refine .inr ⟨{⟨s((0 : Fin 3), (1 : Fin 3)), rfl⟩}, by decide, ?_, by decide⟩
  refine ⟨fun i => if i.val = 2 then 1 else 0, ?_⟩
  simp only [Finset.coe_singleton, Set.image_singleton, SimpleGraph.deleteEdges_adj,
    UGraphInstance.graph_adj, Set.mem_singleton_iff]
  decide

example : empty ∈ Bipartite := empty_mem

/-- The encoding of the single edge: the header `1 1 0` and the matrix `0 1 1 0`. -/
example : encUGraph edge = [true, true, false, false, true, true, false] := by decide

/-- The instance has `2 n² + 2` vertices: `20` for the triangle. -/
example : (oddCycleInstance triangle).n = 20 := rfl

/-- The vertex `(v, b)` of the copy `x` is `2 + 2 n x + 2 v + b`; it decodes back. -/
example : copyVertex 3 1 2 true = 13 ∧ copy 3 13 = 1 ∧ vert 3 13 = 2 ∧ side 13 = 1 := by decide

/-- The triangle has an odd cycle, so the source reaches the target. -/
example : oddCycleInstance triangle ∈ USTCON :=
  (oddCycleInstance_mem_iff triangle).2 triangle_notMem

/-- The single edge has no odd cycle, so the source does not reach the target. -/
example : oddCycleInstance edge ∉ USTCON :=
  fun h => (oddCycleInstance_mem_iff edge).1 h edge_mem

/-- USTCON keeps its former header and matrix words for every instance. -/
example (I : USTCONInstance) : encUSTCON I = encSTCON ⟨I.n, I.adj, I.s, I.t⟩ := rfl

/-- Forgetting terminals preserves adjacency, through the shared matrix graph. -/
example (I : USTCONInstance) (a b : Fin I.n) :
    I.graph.Adj a b ↔ I.toUGraphInstance.graph.Adj a b := Iff.rfl

/-- The edge in a numbered copy agrees with Mathlib's double cover. -/
example : (oddCycleInstance edge).graph.Adj
    (cv edge (x := 0) (v := 0) (by decide) (by decide) false)
    (cv edge (x := 0) (v := 1) (by decide) (by decide) true) :=
  adj_cv edge (x := 0) (by decide) (u := ⟨0, by decide⟩) (v := ⟨1, by decide⟩)
    (by change decide ((0 : Fin 2) ≠ 1) = true; decide) false

/-- The headline: bipartiteness is in `L`, and non-bipartiteness and undirected connectivity
reduce to each other in logarithmic space. -/
example : Bipartite ∈ L encUGraph := mem_L

example : LogSpaceReducible encUGraph encUSTCON Bipartiteᶜ USTCON :=
  compl_logSpaceReducible_USTCON

example : LogSpaceReducible encUSTCON encUGraph USTCON Bipartiteᶜ :=
  USTCON_logSpaceReducible_compl

end CslibFrontierTests.Bipartite

end CslibFrontierTests.Merged.Bipartite

namespace CslibFrontierTests.Merged.BipartiteMatching

namespace CslibFrontierTests.BipartiteMatching

open Cslib Cslib.Circuits Cslib.Circuits.BipartiteMatching Cslib.Communication

/-! ### The function -/

-- The complete bipartite graph `K_{3,3}` has a perfect matching, the empty graph has none,
-- `bipartitePerfectMatching 4` is monotone, and Hall's theorem characterizes `K_{2,2}` graphs.
example :
    bipartitePerfectMatching 3 (fun _ => true) = true ∧
      bipartitePerfectMatching 3 (fun _ => false) = false ∧
      Monotone (bipartitePerfectMatching 4) ∧
      ¬HasPerfectMatching (fun _ : Fin 2 × Fin 2 => false) ∧
      HasPerfectMatching (fun e : Fin 2 × Fin 2 => decide (e ≠ (0, 0))) := by
  refine ⟨bipartitePerfectMatching_eq_true_iff.mpr ⟨Equiv.refl _, fun _ => rfl⟩, ?_,
    monotone_bipartitePerfectMatching, ?_,
    (hasPerfectMatching_iff_forall_card_le _).2 (by decide)⟩
  · rw [Bool.eq_false_iff]
    rintro h
    obtain ⟨σ, hσ⟩ := bipartitePerfectMatching_eq_true_iff.mp h
    exact Bool.false_ne_true (hσ 0)
  · rw [hasPerfectMatching_iff_forall_card_le]
    intro h
    simpa using h {0}

/-! ### The graphs of the reduction -/

-- Alice's graph has a perfect matching, Bob's graph has none, and the matching edges at `b₀` and
-- `b₂` are missing from Bob's graph when `x = y = {1, 2}` and `i₀ = 0`.
example :
    HasPerfectMatching (RazWigderson.aliceGraph (e := 1) (![true, false, true] : BitString 3)) ∧
      ¬HasPerfectMatching (RazWigderson.bobGraph (e := 1) (1 : Fin 3) ![false, true, true]) ∧
      RazWigderson.aliceGraph (e := 0) (![false, true, true] : BitString 3)
        (.inl (.inl 2), RazWigderson.aliceMatching ![false, true, true] (.inl (.inl 2))) = true ∧
      RazWigderson.bobGraph (e := 0) (0 : Fin 3) ![false, true, true]
        (.inl (.inl 2), RazWigderson.aliceMatching ![false, true, true] (.inl (.inl 2))) =
          false :=
  ⟨RazWigderson.hasPerfectMatching_aliceGraph _,
    RazWigderson.not_hasPerfectMatching_bobGraph _ _,
    by decide⟩

/-! ### Lower bounds -/

-- Public-coin communication reduction from disjointness, finiteness of monotone formula depth,
-- and the concrete depth lower bound `126 ≤ eformulaDepth (bipartitePerfectMatching (2 ^ 20))`.
example :
    PublicCoin.ecomplexityFun (1 / 2 ^ 1) (disjointness : BitString 1 → BitString 1 → Bool) ≤
      1 * (Protocol.ecomplexity ExceedsAt {x | bipartitePerfectMatching 2 x = true}
        {y | bipartitePerfectMatching 2 y = false} + 1) ∧
    Monotone.eformulaDepth (bipartitePerfectMatching (2 ^ 20)) ≠ ⊤ ∧
    (126 : ℕ∞) ≤ Monotone.eformulaDepth (bipartitePerfectMatching (2 ^ 20)) := by
  refine ⟨ecomplexityFun_disjointness_le_mul_ecomplexity_bipartitePerfectMatching (by norm_num),
    Monotone.eformulaDepth_ne_top_iff.2 monotone_bipartitePerfectMatching, ?_⟩
  have h := Monotone.le_mul_eformulaDepth_bipartitePerfectMatching_add (2 ^ 20)
  cases hd : Monotone.eformulaDepth (bipartitePerfectMatching (2 ^ 20)) using ENat.recTopCoe with
  | top => exact le_top
  | coe d =>
    rw [hd] at h
    have : 2 ^ 20 ≤ 2 ^ 13 * d + 2 ^ 14 := by exact_mod_cast h
    exact_mod_cast (show 126 ≤ d by omega)

end CslibFrontierTests.BipartiteMatching

end CslibFrontierTests.Merged.BipartiteMatching

namespace CslibFrontierTests.Merged.BipartitePerfectMatchingP

namespace CslibFrontierTests.BipartitePerfectMatchingP

open Cslib Cslib.Complexity Cslib.Complexity.BipartitePerfectMatching Cslib.Circuits
open Turing.MultiTapeTM (encBits)

/-! ### The decider on small matrices -/

-- The empty word is the `0 × 0` matrix, whose empty graph has the empty perfect matching.
example : decider [] = true := by decide +kernel

-- The `2 × 2` identity and anti-identity matrices have perfect matchings.
example : decider [true, false, false, true] = true := by decide +kernel
example : decider [false, true, true, false] = true := by decide +kernel

-- Left vertex `1` has no edges.
example : decider [true, true, false, false] = false := by decide +kernel

-- Words of non-square length are rejected, even when every bit is one.
example : decider [true, true, true] = false := by decide +kernel
example : decider [true, true, true, true, true] = false := by decide +kernel

/-- A `3 × 3` matrix where the first round matches `(0, 0)`, the second reroutes along the
augmenting path `1 → 0 → 0 → 1`, and the third adds `(2, 2)`. -/
def rerouted : List Bool := [true, true, false, true, false, false, false, false, true]

example : maximumMatching rerouted 3 = [(2, 2), (1, 0), (0, 1)] := by decide +kernel
example : decider rerouted = true := by decide +kernel

-- Left vertices `0` and `1` are adjacent only to right vertex `0`, violating Hall's condition.
example : decider [true, false, false, true, false, false, true, true, true] = false := by
  decide +kernel

/-! ### Membership in the language -/

example : rerouted ∈ BipartitePerfectMatching := (decider_eq_true_iff _).mp (by decide +kernel)

example : [true, true, false, false] ∉ BipartitePerfectMatching := by
  rw [← decider_eq_true_iff]
  decide +kernel

-- An explicit perfect matching certifies membership directly.
example : [false, true, true, false] ∈ BipartitePerfectMatching :=
  (mem_iff_of_length_eq (n := 2) rfl).mpr ⟨Equiv.swap 0 1, by decide⟩

/-! ### Slices -/

example : BipartitePerfectMatching.slice (3 * 3) = bipartitePerfectMatching 3 := slice_mul_self 3

example (x : Fin 3 → Bool) : BipartitePerfectMatching.slice 3 x = false := by
  refine slice_eq_false_of_ne (fun n hn => ?_) x
  have : n ≤ 2 := by nlinarith
  rcases (by omega : n ≤ 1 ∨ n = 2) with h | rfl
  · have := Nat.mul_le_mul h h
    omega
  · omega

/-! ### Monotone versus general circuits -/

-- The hypothesis `⌊log₂ n⌋ ≥ 320` of the lower bound holds at `n = 2 ^ 320`, where it gives more
-- than `2 ^ 400` gates.
example :
    ((2 ^ (20 ^ 2) : ℕ) : ℕ∞) <
      ecomplexity Monotone.interpretation
        (single (BipartitePerfectMatching.slice (2 ^ 320 * 2 ^ 320))) := by
  have h := two_pow_sq_lt_ecomplexity_slice (n := 2 ^ 320) (by rw [Nat.log_pow (by norm_num)])
  have e : (320 / 16) ^ 2 = 20 ^ 2 := by norm_num
  rw [Nat.log_pow (by norm_num), e] at h
  exact h

-- For every `k` some side length `n` makes the monotone circuit complexity exceed `(n * n) ^ k`.
example (k : ℕ) : ∃ n, (((n * n) ^ k : ℕ) : ℕ∞) <
    ecomplexity Monotone.interpretation (single (BipartitePerfectMatching.slice (n * n))) :=
  (eventually_pow_lt_ecomplexity_slice k).exists

-- The separation is witnessed by a language that is also in `P/poly`.
example : BipartitePerfectMatching ∈ Circuits.Boolean.PPoly := mem_PPoly

example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧
    ∀ k, ∃ n, (((n * n) ^ k : ℕ) : ℕ∞) <
      ecomplexity Monotone.interpretation (single (L.slice (n * n))) := by
  obtain ⟨L, hL, -, h⟩ := exists_monotone_mem_P_superpolynomial_ecomplexity
  exact ⟨L, hL, fun k => (h k).exists⟩

end CslibFrontierTests.BipartitePerfectMatchingP

end CslibFrontierTests.Merged.BipartitePerfectMatchingP
