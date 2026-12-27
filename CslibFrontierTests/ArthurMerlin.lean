/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PerfectCompleteness

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Collapse
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.GraphNonIsomorphism
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Operators
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.RoundCollapse
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.SetLowerBound
import CslibFrontier.Computability.Complexity.Classes.BPP
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial

/-! Concrete clients for the Arthur–Merlin classes, public-coin games, and the native `BP·NP`
operator: nonempty classes, echo game move-order separation, perfect completeness/soundness
verifiers, and reductions. -/

public section

namespace CslibFrontierTests.ArthurMerlin

open Cslib Cslib.Complexity Turing.MultiTapeTM

private theorem head_mem_P : {w : List Bool | w.headD false = true} ∈ P encBits :=
  ⟨fun w => w.headD false, by fun_prop, fun _ => Iff.rfl⟩

private theorem head_mem_MA : {w : List Bool | w.headD false = true} ∈ MA encBits :=
  BPP_subset_MA (P_subset_BPP head_mem_P)

/-- An explicit verifier with a one-bit proof and one coin, both ignored. -/
private theorem head_mem_MA_direct : {w : List Bool | w.headD false = true} ∈ MA encBits := by
  have hcard (w : List Bool) : 2 * 2 ^ (1 : Polynomial ℕ).eval (encBits w).length ≤
      3 * (Finset.univ :
        Finset (Fin ((1 : Polynomial ℕ).eval (encBits w).length) → Bool)).card := by
    rw [Finset.card_univ, BitString.card, Polynomial.eval_one]
    decide
  refine ⟨1, 1, fun x => x.1.headD false, by fun_prop, fun w => ⟨fun hw => ?_, fun hw y => ?_⟩⟩
  · refine ⟨fun _ => true, ?_⟩
    dsimp only [BoundedErrorAt]
    rw [Finset.filter_true_of_mem fun r _ => by simpa using hw]
    exact hcard w
  · dsimp only [BoundedErrorAt]
    rw [Finset.filter_true_of_mem fun r _ => by simpa using hw]
    exact hcard w

private theorem tail_reduces_head : PolyTimeReducible encBits encBits
    {w : List Bool | w.tail.headD false = true} {w | w.headD false = true} :=
  ⟨List.tail, by fun_prop, fun _ => Iff.rfl⟩

/-- `MA`, `AM`, `SBP`, `Σ₂`, and `Π₂` containments and reduction pullbacks on bit-string, `SAT`,
and `GraphNonIsomorphism` witnesses. -/
example :
    ({w : List Bool | w.headD false = true} ∈ AM encBits ∧
      {w : List Bool | w.headD false = true} ∈ SBP encBits ∧
      {w : List Bool | w.headD false = true} ∈ SigmaP 2 encBits ∩ PiP 2 encBits ∧
      {w : List Bool | w.headD false = true}ᶜ ∈ MA encBits) ∧
    (SAT ∈ MA encCNF ∧ SAT ∈ AM encCNF ∧ SAT ∈ PiP 2 encCNF) ∧
    ({w : List Bool | w.tail.headD false = true} ∈ MA encBits ∧
      {w : List Bool | w.tail.headD false = true} ∈ AM encBits) ∧
    ({w : List Bool | w.headD false = true} ∈ AM encBits ∧
      GraphNonIsomorphism ∈ PiP 2 encGraphIsomorphism) :=
  ⟨⟨MA_subset_AM head_mem_MA_direct,
    MA_subset_SBP head_mem_MA,
    MA_subset_SigmaP_two_inter_PiP_two head_mem_MA,
    BPP_subset_MA (compl_mem_BPP (P_subset_BPP head_mem_P))⟩,
   ⟨NP_subset_MA SAT.mem_NP,
    NP_subset_AM SAT.mem_NP,
    AM_subset_PiP_two (NP_subset_AM SAT.mem_NP)⟩,
   ⟨tail_reduces_head.mem_MA head_mem_MA_direct,
    tail_reduces_head.mem_AM (MA_subset_AM head_mem_MA_direct)⟩,
   ⟨SBP_subset_AM (MA_subset_SBP head_mem_MA),
    AM_subset_PiP_two GraphNonIsomorphism.mem_AM⟩⟩

/-- The error-exponent conditions are satisfiable, for every error exponent. -/
example (e : Polynomial ℕ) :
    (∃ q : Polynomial ℕ, ∀ e : Polynomial ℕ, ∃ (p : Polynomial ℕ)
      (V : List Bool × List Bool → Bool),
      ComputableInPolyTime V (encProd encBits encBits) encBool ∧
        IsMerlinArthurVerifierWithErrorExponent encBits e q p V
          {w : List Bool | w.headD false = true}) ∧
    (∃ (p q : Polynomial ℕ) (V : _ × List Bool → Bool),
      ComputableInPolyTime V (encProd encCNF encBits) encBool ∧
        IsArthurMerlinVerifierWithErrorExponent encCNF e p q V SAT) :=
  ⟨mem_MA_iff_exists_forall_errorExponent.mp head_mem_MA_direct,
   mem_AM_iff_forall_errorExponent.mp (NP_subset_AM SAT.mem_NP) e⟩

/-- Projecting an `AM` problem on pairs: the words whose first bit, followed by one more bit, is
`true`. -/
example : {w : List Bool | ∃ v : List Bool, v.length = (1 : Polynomial ℕ).eval (encBits w).length ∧
    (w, v) ∈ {y : List Bool × List Bool | y.1.headD false = true}} ∈ AM encBits := by
  refine mem_AM_of_exists (MA_subset_AM (BPP_subset_MA (P_subset_BPP ?_))) 1
  exact ⟨fun y => y.1.headD false, by fun_prop, fun _ => Iff.rfl⟩

/-- The threshold `2 n!` of the protocol for graph non-isomorphism, computed in binary. -/
example : ComputableInPolyTime (fun n : ℕ => 2 * n.factorial) encUnary encNat :=
  (ComputableInPolyTime.const 2).binary_mul' ComputableInPolyTime.binary_factorial

/-- The hypothesis of the graph-isomorphism collapse follows from a reduction of `SAT` to graph
isomorphism, placing `GraphNonIsomorphism` in `Σ₂`. -/
example (h : PolyTimeReducible encCNF encGraphIsomorphism SAT GraphIsomorphism) :
    GraphNonIsomorphism ∈ SigmaP 2 encGraphIsomorphism :=
  PH_eq_SigmaP_two_of_npComplete_GraphIsomorphism
    ⟨GraphIsomorphism.mem_NP, CookLevin.SAT_npHard.trans h⟩ ▸
    PiP_subset_PH 2 (AM_subset_PiP_two GraphNonIsomorphism.mem_AM)

/-- The draft's form of the collapse: under the same hypothesis, `GraphNonIsomorphism`, which is in
`Π₂`, is also in `Σ₂` by the level-two equality. -/
example (h : PolyTimeReducible encCNF encGraphIsomorphism SAT GraphIsomorphism) :
    GraphNonIsomorphism ∈ SigmaP 2 encGraphIsomorphism :=
  SigmaP_two_eq_PiP_two_of_npComplete_GraphIsomorphism
    ⟨GraphIsomorphism.mem_NP, CookLevin.SAT_npHard.trans h⟩ ▸
    AM_subset_PiP_two GraphNonIsomorphism.mem_AM

/-- `IsArthurMerlinVerifier` and `IsArthurMerlinVerifierWithErrorExponent` reduce to `BPP`'s
bounded-error and error-exponent predicates on `arthurMerlinSlice`. -/
example : ∃ (p q : Polynomial ℕ) (V : _ × List Bool → Bool),
    ComputableInPolyTime V (encProd encCNF encBits) encBool ∧
      DecidesWithBoundedError encCNF p (arthurMerlinSlice encCNF q V) SAT := by
  obtain ⟨p, q, V, hV, hAM⟩ := NP_subset_AM SAT.mem_NP
  exact ⟨p, q, V, hV, isArthurMerlinVerifier_iff_decidesWithBoundedError.mp hAM⟩

example (e : Polynomial ℕ) : ∃ (p q : Polynomial ℕ) (V : _ × List Bool → Bool),
    ComputableInPolyTime V (encProd encCNF encBits) encBool ∧
      DecidesWithErrorExponent encCNF e p (arthurMerlinSlice encCNF q V) SAT := by
  obtain ⟨p, q, V, hV, hAM⟩ :=
    mem_AM_iff_forall_errorExponent.mp (NP_subset_AM SAT.mem_NP) e
  exact ⟨p, q, V, hV, isArthurMerlinVerifierWithErrorExponent_iff_decidesWithErrorExponent.mp hAM⟩

/-- A concrete randomized (`p = 1`) Merlin–Arthur verifier with perfect completeness (`1`) and
tight soundness error (`1 / 2`), reduced to standard `(2 / 3, 1 / 3)` bounded error by
`IsMerlinArthurOneVerifier.merlinArthurRepeat_one`. -/
theorem head_isMerlinArthurOneVerifier :
    IsMerlinArthurOneVerifier encBits 1 1
      (fun (w, yr) => w.headD false || (yr.drop 1).headD false)
      {w : List Bool | w.headD false = true} := by
  intro w
  generalize hm : (1 : Polynomial ℕ).eval (encBits w).length = m
  obtain rfl : m = 1 := hm.symm.trans Polynomial.eval_one
  refine ⟨fun hw => ⟨fun _ => true, fun r => ?_⟩, fun hw y => ?_⟩
  · have hw' : w.headD false = true := hw
    simp only [hw', Bool.true_or]
  · have hwfalse : w.headD false = false := Bool.eq_false_iff.mpr hw
    simp only [hwfalse, Bool.false_or]
    revert y
    decide

example : IsMerlinArthurVerifier encBits 1 (2 * 1 * 1)
    (merlinArthurRepeat encBits 1 1 1 (fun (w, yr) => w.headD false || (yr.drop 1).headD false))
    {w : List Bool | w.headD false = true} :=
  head_isMerlinArthurOneVerifier.merlinArthurRepeat_one

/-- A concrete randomized (`p = 1`) Merlin–Arthur verifier with completeness `1 / 2` and perfect
soundness (`0`), turned into a deterministic `NP` verifier of certificate length `1 + 1` by
`IsMerlinArthurZeroVerifier.isVerifier`. -/
theorem head_isMerlinArthurZeroVerifier :
    IsMerlinArthurZeroVerifier encBits 1 1
      (fun (w, yr) => w.headD false && (yr.drop 1).headD false)
      {w : List Bool | w.headD false = true} := by
  intro w
  generalize hm : (1 : Polynomial ℕ).eval (encBits w).length = m
  obtain rfl : m = 1 := hm.symm.trans Polynomial.eval_one
  refine ⟨fun hw => ⟨fun _ => true, ?_⟩, fun hw y r => ?_⟩
  · have hw' : w.headD false = true := hw
    simp only [hw', Bool.true_and]
    decide
  · have hwfalse : w.headD false = false := Bool.eq_false_iff.mpr hw
    simp only [hwfalse, Bool.false_and]

example : ∀ a, a ∈ {w : List Bool | w.headD false = true} ↔ ∃ w : List Bool,
    w.length = (1 + 1 : Polynomial ℕ).eval (encBits a).length ∧
      (a.headD false && (w.drop 1).headD false) = true :=
  head_isMerlinArthurZeroVerifier.isVerifier

section Games

example : GamePlayer.alternating .verifier 3 = [.verifier, .prover, .verifier] ∧
    GamePlayer.alternating .prover 4 = [.prover, .verifier, .prover, .verifier] ∧
    GameShape.verifierBits [(.prover, 2), (.verifier, 3), (.prover, 1), (.verifier, 4)] = 7 :=
  ⟨rfl, rfl, rfl⟩

/-- Merlin wins when his bit echoes Arthur's coin. -/
private def echo (t : List Bool) : Bool := t.getD 0 false == t.getD 1 false

private theorem evalShape_one (x y : GamePlayer) (n : ℕ) :
    GameShape.evalShape [(x, (1 : Polynomial ℕ)), (y, 1)] n = [(x, 1), (y, 1)] := by
  simp [GameShape.evalShape]

/-- The echo verifier accepts every instance as an `A M` game. -/
example : IsAMGameVerifier encBits [(.verifier, 1), (.prover, 1)] (fun x => echo x.2) Set.univ := by
  intro a
  refine ⟨fun _ => ?_, fun h => absurd (Set.mem_univ a) h⟩
  rw [evalShape_one]
  exact (by decide : 2 * 2 ^ GameShape.verifierBits [(.verifier, 1), (.prover, 1)] ≤
    3 * GameShape.evalNat [(.verifier, 1), (.prover, 1)] fun t => (echo t).toNat)

/-- With the moves swapped, the same verifier accepts only half of the coins. -/
example :
    ¬ IsAMGameVerifier encBits [(.prover, 1), (.verifier, 1)] (fun x => echo x.2) Set.univ := by
  intro h
  have := (h []).1 (Set.mem_univ _)
  rw [evalShape_one] at this
  exact absurd this (by decide)

private theorem head_mem_MAMA : {w : List Bool | w.headD false = true} ∈
    AMGameClass encBits [.prover, .verifier, .prover, .verifier] := by
  rw [AMGameClass_eq_AM (by decide)]
  exact MA_subset_AM head_mem_MA_direct

example (e : Polynomial ℕ) : ∃ (G : List (GamePlayer × Polynomial ℕ))
    (V : List Bool × List Bool → Bool), G.map Prod.fst = [.prover, .verifier, .prover, .verifier] ∧
      ComputableInPolyTime V (encProd encBits encBits) encBool ∧
        IsAMGameVerifierWithErrorExponent encBits e G V {w : List Bool | w.headD false = true} :=
  mem_AMGameClass_iff_forall_errorExponent.1 head_mem_MAMA e

example : IsAMGameVerifier encBits [(.verifier, 2)]
    (fun x => if x.1.headD false then !(x.2.getD 0 false && x.2.getD 1 false)
      else (x.2.getD 0 false && x.2.getD 1 false))
    {w : List Bool | w.headD false = true} := by
  rw [isAMGameVerifier_arthur_iff]
  intro w
  have hev : (2 : Polynomial ℕ).eval (encBits w).length = 2 := by simp
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hw' : w.headD false = true := hw
    rw [boundedErrorAt_true_iff, hev, acceptCount_congr (W := fun x =>
      !(x.2.getD 0 false && x.2.getD 1 false)) fun u => ite_eq_left hw']
    exact (by decide : 2 * 2 ^ 2 ≤
      3 * acceptCount (fun x : Unit × List Bool => !(x.2.getD 0 false && x.2.getD 1 false)) () 2)
  · rw [boundedErrorAt_false_iff, hev, acceptCount_congr (W := fun x =>
      x.2.getD 0 false && x.2.getD 1 false) fun u => ite_eq_right hw]
    exact (by decide : 3 * acceptCount
      (fun x : Unit × List Bool => x.2.getD 0 false && x.2.getD 1 false) () 2 ≤ 2 ^ 2)

example : IsAMGameVerifier encBits [(.prover, 1)]
    (fun x => x.1.headD false == x.2.headD false) Set.univ :=
  isAMGameVerifier_merlin_iff.2 fun w =>
    ⟨fun _ => ⟨[w.headD false], by simp, by simp⟩, fun _ => Set.mem_univ w⟩

example : {w : List Bool | ∃ u : List Bool, u.length = (1 : Polynomial ℕ).eval (encBits w).length ∧
    (w, u) ∈ {p : List Bool × List Bool | p.1.headD false = p.2.headD false}} ∈ NP encBits := by
  rw [← AMGameClass_merlin]
  refine mem_AMGameClass_cons_merlin ?_ 1
  rw [AMGameClass_nil]
  exact ⟨fun p => p.1.headD false == p.2.headD false, by fun_prop, fun _ => by simp⟩

end Games

section Operators

private theorem univ_mem_AM {α : Type} (enc : α ↪ List Bool) (p q : Polynomial ℕ) :
    Set.univ ∈ AM enc := by
  refine ⟨p, q, fun _ => true, ComputableInPolyTime.const true, ?_⟩
  intro a
  constructor
  · intro _
    simp
  · simp

-- Both nonconstant and empty coin/reply blocks are allowed at non-identity encodings.
example : Set.univ ∈ BPOp encUnary (NP (encProd encUnary encBits)) := by
  rw [BPOp_NP]
  exact univ_mem_AM encUnary Polynomial.X (Polynomial.X ^ 2 + 1)

example : Set.univ ∈ BPOp encUnary (NP (encProd encUnary encBits)) := by
  rw [BPOp_NP]
  exact univ_mem_AM encUnary 0 0

example : (∅ : Set ℕ) ∈ AM encUnary := by
  refine ⟨Polynomial.X + 1, Polynomial.X ^ 2, fun _ => false,
    ComputableInPolyTime.const false, ?_⟩
  intro a
  constructor
  · simp
  · intro _
    rw [Finset.filter_true_of_mem (fun _ _ => fun _ => rfl)]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp

end Operators

section GraphNonIsomorphismCheck

open GraphNonIsomorphism PublicCoin

private def adj1 : Bool → ℕ → ℕ → Bool := fun _ _ _ => false

private def g2Edge : List Bool := [false, true, true, false]

private def adj2 : Bool → ℕ → ℕ → Bool := fun b i j =>
  if b then false else g2Edge.getD (i * 2 + j) false

/-- Honest `PublicCoin.check` acceptance across `n = 0`, `n = 1` (exact and zero-padded `E`), and
`n = 2` with a swap automorphism and swap relabelling certificate. -/
example :
    check 0 0 adj1 [] [false] = true ∧
    check 0 2 adj1 [false, false] [true] = true ∧
    check 1 2 adj1 [false, true] [false, true] = true ∧
    check 1 4 adj1 [false, true, false, false] [false, true] = true ∧
    check 2 8 adj2 (g2Edge ++ [false, true, true, false])
      [false, false, true, true, false] = true := by
  decide

/-- Malformed certificate matrix rows (all-zero rows, multi-one rows, non-injective rows, and wrong
graph selector bit) are rejected by `PublicCoin.check`. -/
example :
    check 1 2 adj1 [false, true] [false, false] = false ∧
    check 2 8 adj2 (g2Edge ++ [true, false, false, true])
      [false, false, false, false, true] = false ∧
    check 2 8 adj2 (g2Edge ++ [true, false, false, true])
      [false, true, true, false, true] = false ∧
    check 2 8 adj2 (g2Edge ++ [true, false, false, true])
      [false, false, true, true, true] = false ∧
    check 2 8 adj2 (g2Edge ++ [true, false, false, true])
      [false, true, false, true, false] = false ∧
    check 2 8 adj2 (g2Edge ++ [true, false, false, true])
      [true, true, false, false, true] = false := by
  decide

/-- Truncated and oversized element words `u`, truncated and oversized certificates `v`, nonzero
trailing padding bits in `u`, and under-sized `E < 2 * (n * n)` are rejected by
`PublicCoin.check`. -/
example :
    check 1 5 adj1 [false, true] [false, true] = false ∧
    check 2 12 adj2 (g2Edge ++ [true, false, false, true])
      [false, true, false, false, true] = false ∧
    check 1 2 adj1 [false, true, false] [false, true] = false ∧
    check 1 2 adj1 [false, true, true] [false, true] = false ∧
    check 1 2 adj1 [false, true] [] = false ∧
    check 1 2 adj1 [false, true] [false] = false ∧
    check 2 8 adj2 (g2Edge ++ [true, false, false, true]) [false, false, true] = false ∧
    check 1 2 adj1 [false, true] [false, true, false] = false ∧
    check 1 2 adj1 [false, true] [false, true, true, true] = false ∧
    check 1 3 adj1 [false, true, true] [false, true] = false ∧
    check 2 7 adj1 [false, false, false, false, false, true, true]
      [false, true, false, false, true] = false := by
  decide

/-- `PublicCoin.check_eq_true_iff_exists` witnesses exact canonical framing lengths on every
accepted pair `(u, v)`. -/
example {n E : ℕ} {adj : Bool → ℕ → ℕ → Bool} {u v : List Bool}
    (h : check n E adj u v = true) :
    2 * (n * n) ≤ E ∧ u.length = E ∧ v.length = 1 + n * n := by
  obtain ⟨hE, M, σ, τ, b, -, -, rfl, rfl⟩ := check_eq_true_iff_exists.1 h
  exact ⟨hE, List.length_ofFn, List.length_ofFn⟩

/-- Non-droppability witness for `hE : 2 * (n * n) ≤ E` in `PublicCoin.card_filter_check`: at
`n = 1, E = 1 < 2`, no `1`-bit string passes `check`, whereas `pairs` has `1! = 1` element. -/
example :
    (Finset.univ.filter fun x : BitString 1 =>
        ∃ z : BitString (1 + 1 * 1),
          check 1 1 adj1 (List.ofFn x) (List.ofFn z) = true).card ≠
      (pairs (Matrix.of fun i j : Fin 1 => adj1 false i j) ∪
        pairs (Matrix.of fun i j : Fin 1 => adj1 true i j)).card := by
  have hL : (Finset.univ.filter fun x : BitString 1 =>
      ∃ z : BitString (1 + 1 * 1),
        check 1 1 adj1 (List.ofFn x) (List.ofFn z) = true) = ∅ := by
    refine Finset.filter_false_of_mem fun x _ ⟨z, hz⟩ => ?_
    obtain ⟨hE, -⟩ := check_eq_true_iff.1 hz
    omega
  rw [hL, Finset.card_empty, card_pairs_union]
  split_ifs <;> decide

/-- `PublicCoin.test` slices the `(1 + n * n)`-bit certificate prefix from padded set-lower-bound
witnesses, rejects truncated certificate suffixes, and accepts vertex-count mismatches. -/
example :
    test 2 (⟨⟨[0], []⟩, ⟨[0], []⟩⟩, [false, true, false, true, false, false]) = true ∧
    test 2 (⟨⟨[0], []⟩, ⟨[0], []⟩⟩, [false, true, false]) = false ∧
    test 2 (⟨⟨[], []⟩, ⟨[0], []⟩⟩, []) = true := by
  simp only [test, Polynomial.eval_ofNat]
  decide

end GraphNonIsomorphismCheck

end CslibFrontierTests.ArthurMerlin
