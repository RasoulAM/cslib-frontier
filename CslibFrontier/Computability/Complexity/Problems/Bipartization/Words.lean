/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Bipartization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Tactic.PolyTime

/-!
# Decoding bipartization instances

Read the unary graph order and the row-major matrix. Clearing the diagonal and
intersecting the matrix with its transpose gives a simple graph on every word.
The strict decoder then checks the whole input against the reconstructed encoding.
It rejects malformed headers, asymmetric matrices, loops and noncanonical budgets.

## Main definitions

* `Cslib.Complexity.BipartizationInstance.decoder` decodes exactly the common input
  language for Odd Cycle Transversal and Edge Bipartization in polynomial time.

## References

Adapted from the [OCT formalization][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeCodec.lean
-/

public section

namespace Cslib.Complexity.BipartizationInstance

open Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def count (w : List Bool) : ℕ := w.findIdx (!·)

private def cell (w : List Bool) (i j : ℕ) : Bool :=
  w.getD (count w + 1 + (i * count w + j)) false

private def entry (g : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  decide (i ≠ j) && (g i j && g j i)

private def make (n : ℕ) (g : ℕ → ℕ → Bool) : UGraphInstance where
  n := n
  adj i j := entry g i j
  symm i j := by simp [entry, ne_comm, Bool.and_comm]
  loopless i := by simp [entry]

private def read (w : List Bool) := make (count w) (cell w)

private theorem read_count (G : UGraphInstance) : count (encUGraph G) = G.n := by
  change (List.replicate G.n true ++ false :: adjacencyMatrix G.adj).findIdx (!·) = G.n
  rw [List.findIdx_append, List.findIdx_eq_length_of_false (by simp [List.mem_replicate])]
  simp [List.findIdx_cons]

private theorem read_cell (G : UGraphInstance) (i j : Fin G.n) :
    cell (encUGraph G) i j = G.adj i j := by
  rw [cell, read_count, encUGraph_apply, List.getD_eq_getElem?_getD,
    G.getElem?_encode_matrix i.isLt j.isLt]
  rfl

private theorem read_graph (G : UGraphInstance) : read (encUGraph G) = G := by
  rw [read, read_count]
  change make G.n (cell (encUGraph G)) = ⟨G.n, G.adj, G.symm, G.loopless⟩
  simp only [make, UGraphInstance.mk.injEq, heq_eq_eq, true_and]
  funext i j
  simp only [entry, read_cell, G.symm j i, Bool.and_self]
  by_cases h : i = j
  · subst j
    simp [G.loopless]
  · simp [show i.val ≠ j.val from fun he => h (Fin.ext he)]

/-- Framed word and unary row index, paired with the unary column index. -/
private abbrev triple := encProd (encProd encBits encUnary) encUnary

private theorem read_poly : ComputableInPolyTime read encBits encUGraph := by
  have size : ComputableInPolyTime count encBits encUnary :=
    findIdxWithInput (pred := fun _ b => !b) bitsToList (by fun_prop)
  have value : ComputableInPolyTime
      (fun x : (List Bool × ℕ) × ℕ => entry (cell x.1.1) x.1.2 x.2) triple encBool := by
    polytime [entry, cell, triple]
  have rows := range.comp size
  have matrix : ComputableInPolyTime (fun t =>
      (List.range (count t)).flatMap fun i => (List.range (count t)).map (entry (cell t) i))
      encBits encBits :=
    flatMapToBitsWithInput rows
      (mapToBitsWithInput (f := fun z : List Bool × ℕ => entry (cell z.1) z.2)
        (rows.comp (fst encBits encUnary)) value)
  refine (bitsAppend ((bitsReplicate true).comp size)
    (bitsAppend (const [false]) matrix)).of_enc_eq ?_
  intro t
  change List.replicate (count t) true ++ false :: adjacencyMatrix (read t).adj = _
  exact congrArg (fun b => List.replicate (count t) true ++ false :: b)
    (adjacencyMatrix_eq_flatMap (read t).adj (entry (cell t)) (fun _ _ => rfl))

private def graphDecoder : Decoder encUGraph where
  decode := read
  decode_enc := read_graph
  computable := read_poly.exists_degree

/-- Strict decoding of a delimited graph followed by its binary deletion budget. -/
def decoder : PartialDecoder encBipartizationInstance :=
  PartialDecoder.ofDecoder ((Decoder.pair graphDecoder Decoder.nat).map
    (fun p => BipartizationInstance.mk p.1 p.2) (fun z => (z.G, z.k))
    (fun _ => rfl) (fun _ => rfl))

-- Even the graph of order zero needs a header and framing.
private example : decoder.decode [] = none := by
  rw [decoder.decode_eq_none_iff]
  rintro ⟨z, hz⟩
  have h := encBipartizationInstance_G_length_le z
  rw [hz, List.length_nil, encUGraph_apply, UGraphInstance.length_encode] at h
  omega

end Cslib.Complexity.BipartizationInstance
