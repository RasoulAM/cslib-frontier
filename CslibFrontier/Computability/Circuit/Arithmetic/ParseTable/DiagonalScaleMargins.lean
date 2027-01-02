/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeDiagramEvaluator
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowWriter
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedColumnResources
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSites
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyCapacity
public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedGraph
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyDiagramAdvice
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowBounds
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAdviceSlice
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Scalar margins of the diagonal verifier

The diagonal verifier of Section 19 of [OpenAI2026HamiltonianPermanent] reserves `R` active
words, a short clock `⌊R n^(1-b)⌋` and a large clock `U` for the coefficient parser. This file
collects the scalar margins that make these reservations consistent before any graph advice is
chosen: a polynomial padding of the static store, a margin for the short-clock exponent `b`, the
cost of the advice windows, the parser's clock and lane capacity, and the word width of every
monomial query. It also fixes the parser's link count from the empty advice slice, so
that its initial registers are the same for every advice list of a given length.

## Main definitions

* `diagonalPrefixBudget`: the words reserved for the shared header of every literal window.
* `diagonalLinkCount`: the number of linker records of the coefficient parser, computed from
  the empty advice slice.

## Main results

* `freeWindowConstPrefix_length_le_diagonalPrefixBudget`: `diagonalPrefixBudget` bounds the
  shared window header.
* `exists_diagonal_padding`: a polynomial padding whose quarter holds the layout tables and
  whose rest holds the store's fixed header.
* `diagonal_exponent_margins`: an exponent `b ≤ ε / (4 * d + 200)` keeps `5 * b / 2` below
  `ε / d` and `ε / 80`.
* `eventually_window_advice_le`: the advice-dependent window cost fits in a sixteenth of the
  short clock.
* `exists_diagonal_parser_capacity`: for small reservation exponents, the large clock eventually
  pays for the parser and its literal tape.
* `diagonal_start_regs`: the parser's initial registers do not depend on the advice.
* `diagonal_freeDiagram_fits`: every monomial query of the diagram fits the word width.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §19, proof of Theorem 12.2 (pp. 75–76)][OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly (laneBits capacity_laneBits)

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords
open Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck
open RecordWords RecordWords.NativeLinked Filter

section Store

/-- The words reserved for the header `freeWindowConstPrefix` that every literal window shares.
It bounds that header when its two unary fields have length at most `wc` and its numbers and
at most `rV + 2` start-row words fit `wc + 1` bits
(`freeWindowConstPrefix_length_le_diagonalPrefixBudget`). -/
@[expose] def diagonalPrefixBudget (rV wc : ℕ) : ℕ :=
  2 * wc + 2 * wc + 12 * (wc + 1) + 9 + (rV + 2) * (4 * (wc + 1) + 2)

/-- **Window prefix budget.** The header shared by every literal window fits in
`diagonalPrefixBudget rV wc` words when `w ≤ wc`, the start row has at most `rV + 2` words, and
every number of the header fits `wc + 1` bits. -/
theorem freeWindowConstPrefix_length_le_diagonalPrefixBudget {w n t pc adviceLen R sz wc rV : ℕ}
    {row : List ℕ} (hw : w ≤ wc) (hrow : row.length ≤ rV + 2) (hn : Fits (wc + 1) n)
    (ht : Fits (wc + 1) t) (hpc : Fits (wc + 1) pc) (hAdv : Fits (wc + 1) adviceLen)
    (hR : Fits (wc + 1) R) (hSz : Fits (wc + 1) sz) (hRow : ∀ x ∈ row, Fits (wc + 1) x) :
    (freeWindowConstPrefix w n t pc row adviceLen R sz wc).length ≤ diagonalPrefixBudget rV wc := by
  have hb {a : ℕ} (ha : Fits (wc + 1) a) : a.bits.length ≤ wc + 1 :=
    (Nat.size_eq_bits_len a).trans_le (Nat.size_le.mpr ha)
  refine (freeWindowConstPrefix_length_le w n t pc row adviceLen R sz wc (wc + 1) (hb hn) (hb ht)
    (hb hpc) (hb hAdv) (hb hR) (hb hSz) fun x hx => hb (hRow x hx)).trans ?_
  have := Nat.mul_le_mul_right (4 * (wc + 1) + 2) hrow
  unfold diagonalPrefixBudget
  omega

/-- **Padding of the static store.** For a polynomial `budget` there is a polynomial padding
`pad` whose quarter `pad M / 4` is at least `4 * ((degree + 20) * (M + 1) ^ 2)`, and such that
`pad M / 4` plus the header below is at most `pad M` for every `depth ≤ M + 1` and every
`wc ≤ M`. The header is `95 + rV + 2 * (depth * stages) + card + (2 * card * card + card) +
4 * (wc + 1) + diagonalPrefixBudget rV wc + 6 * budget M`; the diagonal verifier reads these
terms as the fixed words of its static store. -/
theorem exists_diagonal_padding (rV card degree stages : ℕ) {budget : ℕ → ℕ}
    (hb : PolynomiallyBounded budget) :
    ∃ pad : ℕ → ℕ, PolynomiallyBounded pad ∧ ∀ M,
      4 * ((degree + 20) * (M + 1) ^ 2) ≤ pad M / 4 ∧
      ∀ depth wc, depth ≤ M + 1 → wc ≤ M →
        95 + rV + 2 * (depth * stages) + card + (2 * card * card + card) +
          4 * (wc + 1) + diagonalPrefixBudget rV wc + 6 * budget M + pad M / 4 ≤ pad M := by
  let header (depth wc M : ℕ) := 95 + rV + 2 * (depth * stages) + card +
    (2 * card * card + card) + 4 * (wc + 1) + diagonalPrefixBudget rV wc + 6 * budget M
  let pad (M : ℕ) := 4 * (header (M + 1) M M + 4 * ((degree + 20) * (M + 1) ^ 2))
  refine ⟨pad, ?_, fun M => ⟨?_, ?_⟩⟩
  · unfold pad header diagonalPrefixBudget
    fun_prop
  · grind
  · intro depth wc hd hw
    have h : header depth wc M ≤ header (M + 1) M M := by
      unfold header diagonalPrefixBudget
      gcongr
    change header depth wc M + pad M / 4 ≤ pad M
    unfold pad
    omega

end Store

section Exponents

/-- **Exponent margin.** An exponent `b ≤ ε / (4 * d + 200)` keeps `5 * b / 2` below both
`ε / d` and `ε / 80`. -/
theorem diagonal_exponent_margins {ε b d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hb : b ≤ ε / (4 * d + 200)) : 5 * b / 2 < ε / d ∧ 5 * b / 2 < ε / 80 := by
  have h : 5 * b / 2 ≤ 5 / 2 * (ε / (4 * d + 200)) := by linarith only [hb]
  constructor
  all_goals
    apply h.trans_lt
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hε, hd]

/-- **Cost of the advice windows.** For polynomial `w` and `desc`, and any exponents
`0 < σ < ρ`, eventually every advice length `L ≤ desc M` at the auxiliary size
`M = ⌊2 ^ n ^ σ⌋ + n + w n` has window cost `C * (w n + 1) ^ 4 * ((6 * n + 144) * L)` at most a
sixteenth of the short clock `⌊R n^(1-b)⌋` of the reservation `R = 2 ^ ⌈n ^ ρ⌉`, for every
exponent `b`. -/
theorem eventually_window_advice_le (b : ℝ) {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    {w desc : ℕ → ℕ} (hw : PolynomiallyBounded w) (hd : PolynomiallyBounded desc) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + w n
      ∀ L ≤ desc M, C * (w n + 1) ^ 4 * ((6 * n + 144) * L) ≤
        ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊ / 16 := by
  -- Pay for the factor `n ^ (b - 1)` of a long clock with `k` more powers of `M + 1`.
  let k := ⌈b - 1⌉₊
  let p (M : ℕ) := 16 * (C * (M + 1) ^ 4 * ((6 * M + 144) * desc M)) * (M + 1) ^ k
  have hp : PolynomiallyBounded p := by unfold p; fun_prop
  filter_upwards [eventually_border_resource_le hσ hσρ hw hp 1, eventually_ge_atTop 1]
    with n hr hn
  intro R M L hL
  have hwM : w n ≤ M := by unfold M; omega
  have hnM : n ≤ M := by unfold M; omega
  have hpM : 16 * (C * (w n + 1) ^ 4 * ((6 * n + 144) * L)) * n ^ k ≤ p M := by
    unfold p
    gcongr
    omega
  have h := hpM.trans (by simpa only [one_mul] using hr)
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
  apply Nat.le_floor
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : ((n : ℝ) ^ k)⁻¹ ≤ (n : ℝ) ^ (1 - b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by linarith only [Nat.le_ceil (b - 1)])
  have hR : ((16 * (C * (w n + 1) ^ 4 * ((6 * n + 144) * L)) : ℕ) : ℝ) * (n : ℝ) ^ k ≤ R := by
    exact_mod_cast h
  calc ((16 * (C * (w n + 1) ^ 4 * ((6 * n + 144) * L)) : ℕ) : ℝ)
      = ((16 * (C * (w n + 1) ^ 4 * ((6 * n + 144) * L)) : ℕ) : ℝ) * (n : ℝ) ^ k *
          ((n : ℝ) ^ k)⁻¹ := by field_simp
    _ ≤ R * (n : ℝ) ^ (1 - b) := by gcongr

end Exponents

section Parser

/-- **Eventual parser capacity.** For a short-clock exponent `0 < b` there is `η > 0` such that,
for all exponents `0 < σ < ρ < η`, eventually the large clock `U = ⌈R * n ^ (1 + b)⌉₊` pays for
the parser over the `columnParameterBudget M` dense parameters at the auxiliary size
`M = ⌊2 ^ n ^ σ⌋₊ + n + wc`, and the parser's literal tape fits beside `U` in the lane capacity
`2 ^ (laneBits (2 * U) low + low)` of every `low`. Here `R = 2 ^ ⌈n ^ ρ⌉₊` and `wc` is the word
width `⌈20 * logb 2 (n * R)⌉₊`. The clock bound is `exists_border_scan_large_clock` at the word
cost `84 * wc + 418` and the dense parameters; the tape needs only `13 * R * n` more ticks. -/
theorem exists_diagonal_parser_capacity {b : ℝ} (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ σ : ℝ, 0 < σ → σ < ρ →
      ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let wc := ⌈20 * Real.logb 2 ((n : ℝ) * (R : ℝ))⌉₊
        let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + wc
        let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
        R * n * (84 * wc + 418) + 14 * columnParameterBudget M + 21 ≤ U ∧
          ∀ low, R * (2 * n - 1) * 6 + R * n + columnParameterBudget M + U ≤
            2 ^ (laneBits (2 * U) low + low) := by
  obtain ⟨η, hη, scan⟩ := exists_border_scan_large_clock hb (cost := fun w => 84 * w + 418)
    (by fun_prop)
  refine ⟨η, hη, fun ρ hρ hρη σ hσ hσρ => ?_⟩
  filter_upwards [scan ρ hρ hρη σ hσ hσρ (fun M => 14 * columnParameterBudget M + 21)
    (by fun_prop)] with n hn
  intro R wc M U
  have hn : R * n * (84 * wc + 418) + (14 * columnParameterBudget M + 21) ≤ U := hn
  -- `omega` reaches the recursion limit unless the product is named first.
  have h13 : R * n * 13 ≤ R * n * (84 * wc + 418) := Nat.mul_le_mul_left _ (by omega)
  have h2n : R * (2 * n - 1) ≤ 2 * (R * n) :=
    (Nat.mul_le_mul_left R (Nat.sub_le _ _)).trans_eq (by ring)
  generalize R * n * (84 * wc + 418) = A at hn h13 ⊢
  refine ⟨by omega, fun low => le_trans ?_ (capacity_laneBits (2 * U) low).1⟩
  omega

/-- The length of the linker pass computed from the empty advice slice: twice the consumers at
the root of the slice's DAG, plus the `processorCount (w + 1) n t * (n / 8)` stream bits and the
free exterior sites. It is available before the static table holding the initial register row
is serialized. -/
@[expose] def diagonalLinkCount
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ)
    (dst : Fin 23) (adviceLen : ℕ) : ℕ :=
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  2 * (D.cache.arity D.root + D.cache.outputCount D.root) +
    processorCount (w + 1) n t * (n / 8) +
      augmentedFreeSiteCount r (w + 1) n t pc (D.cache.size D.root)

/-- **The parser's start row does not depend on the advice.** Every advice list gives the same
initial registers of the coefficient parser, including its link counter, as the empty memory
with `diagonalLinkCount` links at the advice's length. This permits storing that row in the
advice itself. -/
theorem diagonal_start_regs
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (wc sz k R src base : ℕ) (mem : ℕ → ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let links := 2 * (consumerLayout C base).count + processorCount (w + 1) n t * (n / 8)
    let free := augmentedFreeSiteCount r (w + 1) n t s.pc C.size
    (start wc sz n k R (links + free) src mem).regs =
      (start wc sz n k R
        (diagonalLinkCount emit addr sel cmp family alu w n t p s.pc dst advice.length) src
        (fun _ => 0)).regs := by
  intro C links free
  obtain ⟨hsize, hcount⟩ := augmentedDagSlice_cache_root emit addr sel cmp family alu w n t p dst
    s advice h 0 [] []
  have heq : diagonalLinkCount emit addr sel cmp family alu w n t p s.pc dst advice.length =
      links + free := by
    unfold diagonalLinkCount
    dsimp only
    rw [hsize, hcount]
    rfl
  rw [heq, ← start_replace_mem (mem := fun _ => 0)]

/-- **Uniform word width of the queries.** If the parser's workspace fits the word width `wc`,
so does the number of leaves of its literal tape, and every monomial query `ν` of exponents at
most `R * (2 * n - 1) * 6` and the initial memory `freeDiagramInput` of the diagram on that
query fit `wc`. -/
theorem diagonal_freeDiagram_fits {n R links free sz wc : ℕ} (F : FreeDiagram R n links free)
    (hspace : Fits wc (NativeVerifier.space sz n (2 * n - 1) R)) :
    Fits wc (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves ∧
      ∀ ν : Param (n * 2) sz n →₀ ℕ, (∀ a, ν a ≤ R * (2 * n - 1) * 6) →
        (∀ a, Fits wc (ν a)) ∧ ∀ a, Fits wc (freeDiagramInput (2 * n - 1) F ν a) := by
  have hrec : Fits wc (R * (2 * n - 1) * 6) := NativeVerifier.records_fit hspace
  refine ⟨hspace.of_le (adviceLength_bounds wc sz n (2 * n - 1) R (links + free)).1,
    fun ν hν => ?_⟩
  have hq : ∀ a, Fits wc (ν a) := fun a => hrec.of_le (hν a)
  refine ⟨hq, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Without slots there are no endpoints, so every cell is a cell of the input image.
    intro a
    unfold freeDiagramInput diagramImage
    split
    · exact (F.endpointSlot (⟨a / 4, ‹_›⟩, 0)).2.elim0
    · exact NativeVerifier.inputMemory_fits _ _ _
        (hspace.of_le (by unfold NativeVerifier.space; omega)) hq a
  have hR : R ≤ R * (2 * n - 1) * 6 :=
    (Nat.le_mul_of_pos_right R (by omega)).trans (Nat.le_mul_of_pos_right _ (by decide))
  exact diagramImage.fits_of_space wc _ F.endpointSlot F.diagram.literal ν (hrec.of_le hR)
    hspace hq

end Parser

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
