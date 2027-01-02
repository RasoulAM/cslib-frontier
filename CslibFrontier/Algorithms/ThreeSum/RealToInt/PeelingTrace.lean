/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.Reduction

/-!
# Multi-Round Stage-2 Peeling Trace and Discrete `HasSolution` Oracle Query Bounds (§5.1, §5.3-§5.6)

This module composes the single Stage-2 peeling round (`conv3Sum_peeling_round`, `ConvToInt.lean`)
with the constructive Lemma 5.2 integer-3SUM listing (`listing_to_decision_via_hasSolution`,
`Reduction.lean`) and the canonical Real Convolution bridge
(`hasRealConvolution_iff_hasSymmRealConv`, `ConvBridge.lean`) into a complete multi-round peeling
trace after Theorem 5.1 (§5 intro, p. 24; §5.3-§5.6, pp. 26-34) and Lemma 5.2 (§5.1, p. 25) of
[FischerPolakSchmidt2026] (`arXiv:2610.10153v1`). It records discrete
`Cslib.Algorithms.ThreeSum.HasSolution` oracle query traces, round counts, and Type-3 Fredman
candidate work bounds; it does not certify a Stage-1 + Stage-2 comparison-addition machine running
time for Theorem 1.1.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep`: single Stage-2 peeling round packaging
  the Lemma 5.3 threshold bracket, Corollary 5.5 `P ⊔ Q ⊔ U` decomposition, Type-1 and Type-2
  composed popular + linear hashes with Lemma 3.9 and Bertrand bounds, Lemma 5.6 progress bound,
  Lemma 5.9 Fredman work bound, and 4-type cover.
* `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep.a_rem`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep.type1Boxes`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep.type1Out`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep.type2Boxes`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep.type2Out`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep.fredmanWork`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingRoundStep.HasWitness`: per-round remainder sequence,
  Lemma 5.2 listing boxes/outputs, Type-3 candidate count, and single-round witness predicate.
* `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace`: inductive multi-round Stage-2 peeling trace
  terminating at either dense `1 / K` exact zero-sum triples or fewer than `#(convIdxTriples n) / K`
  active triples.
* `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.numRounds`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.peeledSets`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.terminalSeq`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.terminalBoxes`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.terminalOut`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.totalFredmanWork`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.SeedSchedule`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.oracleQueries`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.HasRoundWitness`,
  `Cslib.Algorithms.ThreeSum.RealToInt.PeelingTrace.HasTerminalWitness`: trace statistics,
  sparse-terminal Lemma 5.2 listing boxes/outputs, seed schedules, concatenated `HasSolution`
  oracle query transcripts, and round/terminal witnesses.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.exists_peelingTrace`: existence of a terminating multi-round
  Stage-2 peeling trace for any partial sequence `a` on `[-n, n]` under `1 ≤ K`, `L ≤ M`, and
  `20736 * K ^ 2 ≤ L`.
* `Cslib.Algorithms.ThreeSum.RealToInt.peelingTrace_numRounds_sq_le`: round-count bound
  `t.numRounds ^ 2 ≤ 8 * K` via pairwise-disjoint peeled popular sets and `peeling_rounds_sq_le`.
* `Cslib.Algorithms.ThreeSum.RealToInt.peelingTrace_totalFredmanWork_le`: aggregate Type-3 Fredman
  candidate work bound `M * t.totalFredmanWork ^ 2 ≤ 72 * K * (2 * n + 1) ^ 8`.
* `Cslib.Algorithms.ThreeSum.RealToInt.peelingTrace_oracleQueries_bounds`: total `HasSolution`
  oracle query count and per-query array-length bounds across all rounds under any `SeedSchedule`.
* `Cslib.Algorithms.ThreeSum.RealToInt.peelingTrace_iff_hasSymmRealConv`: exact equivalence between
  `HasSymmRealConv n a` and the disjunction of round and terminal witnesses of `t`.
* `Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_to_peelingTrace`: end-to-end Stage-2
  peeling trace reduction from canonical `Cslib.Query.ThreeSum.HasRealConvolution` via
  `oneArrayToSymmConv`.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], Theorem 5.1 (§5 intro, p. 24; §5.3-§5.6, pp. 26-34) and
  Lemma 5.2 (§5.1, p. 25).
-/

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Algorithms.ThreeSum Cslib.Query.ThreeSum

public section

/-- One Stage-2 peeling round on a partial sequence `a : ℤ → Option ℝ` over `[-n, n]`
([FischerPolakSchmidt2026], §5.3–§5.6, Theorem 5.1, pp. 24, 26–34). -/
structure PeelingRoundStep (n K L M : ℕ) (a : ℤ → Option ℝ) where
  /-- Positive approximation threshold `Δ > 0` satisfying Lemma 5.3's bracket. -/
  Δ : ℝ
  /-- Positivity of `Δ`. -/
  hΔ : 0 < Δ
  /-- Lower bracket `K * #(approxConvTriples n a Δ) < #(convIdxTriples n)`. -/
  hΔ_lt : K * #(approxConvTriples n a Δ) < #(convIdxTriples n)
  /-- Upper bracket `#(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))`. -/
  h2Δ : #(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))
  /-- Corollary 5.5 `P ⊔ Q ⊔ U` decomposition of `activeDom n a`. -/
  d : ConvPQUDecomp n L M a Δ (seqEmbedScale n a Δ)
  /-- Type-1 composed popular + linear hash on `d.P`. -/
  H₁ : ComposedPopHash (Δ / 100) 1 (2 * (27 * 25 ^ 3) * 50 * (2 * n + 1) ^ 3 + 1)
    (d.P.image (embedVal (seqEmbedScale n a Δ) a))
  /-- Type-2 composed popular + linear hash on `d.P ∪ d.Q`. -/
  H₂ : ComposedPopHash (Δ / 100) 1 (2 * (27 * 25 ^ 3) * 50 * (2 * n + 1) ^ 3 + 1)
    ((d.P ∪ d.Q).image (embedVal (seqEmbedScale n a Δ) a))
  /-- Lemma 3.9 inner-hash range bound for Type 1. -/
  hH₁_bound : H₁.popHash.bound ≤ convPopHashBound (4 * L) #d.P
  /-- Bertrand-bounded seed cardinality for Type 1. -/
  hH₁_seed : Fintype.card H₁.Seed ≤
    75 ^ #d.P * (2 * max (4 * convPopHashBound (4 * L) #d.P + 1)
      (2 * (27 * 25 ^ 3) * 50 * (2 * n + 1) ^ 3 + 1)) ^ 2
  /-- Lemma 3.9 inner-hash range bound for Type 2. -/
  hH₂_bound : H₂.popHash.bound ≤ convPopHashBound (4 * M) #(d.P ∪ d.Q)
  /-- Bertrand-bounded seed cardinality for Type 2. -/
  hH₂_seed : Fintype.card H₂.Seed ≤
    75 ^ #(d.P ∪ d.Q) * (2 * max (4 * convPopHashBound (4 * M) #(d.P ∪ d.Q) + 1)
      (2 * (27 * 25 ^ 3) * 50 * (2 * n + 1) ^ 3 + 1)) ^ 2
  /-- Lemma 5.6 progress lower bound on `#d.P`. -/
  hP_lb : (n + 1) ^ 2 ≤ 2 * K * (#d.P) ^ 2
  /-- Lemma 5.9 Type-3 Fredman candidate work bound. -/
  hFredman_work : M * (∑ gh ∈ idxDom (2 * n) ×ˢ idxDom (2 * n),
    #(fredmanCandidates n a d.U Δ gh.1 gh.2)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8
  /-- Complete 4-type cover for this peeling round. -/
  hCover : HasSymmRealConv n a →
    (∃ i ∈ d.P, ∃ j ∈ d.P, ∃ k ∈ d.P,
      i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
      Fintype.card H₁.Seed ≤ (2 * 27 * 25 ^ 3) *
        #(Finset.univ.filter fun ω : H₁.Seed =>
          H₁.eval ω (embedVal (seqEmbedScale n a Δ) a i) +
            H₁.eval ω (embedVal (seqEmbedScale n a Δ) a j) +
            H₁.eval ω (embedVal (seqEmbedScale n a Δ) a k) = 0 ∧
          K * #((d.P ×ˢ d.P ×ˢ d.P).filter fun (u, v, w) =>
            H₁.eval ω (embedVal (seqEmbedScale n a Δ) a u) +
              H₁.eval ω (embedVal (seqEmbedScale n a Δ) a v) +
              H₁.eval ω (embedVal (seqEmbedScale n a Δ) a w) = 0) < #(convIdxTriples n))) ∨
    (∃ i ∈ d.P ∪ d.Q, ∃ j ∈ d.Q, ∃ k ∈ d.P ∪ d.Q,
      i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
      Fintype.card H₂.Seed ≤ (2 * 27 * 25 ^ 3) *
        #(Finset.univ.filter fun ω : H₂.Seed =>
          H₂.eval ω (embedVal (seqEmbedScale n a Δ) a i) +
            H₂.eval ω (embedVal (seqEmbedScale n a Δ) a j) +
            H₂.eval ω (embedVal (seqEmbedScale n a Δ) a k) = 0 ∧
          L * (#(((d.P ∪ d.Q) ×ˢ d.Q ×ˢ (d.P ∪ d.Q)).filter fun (u, v, w) =>
            H₂.eval ω (embedVal (seqEmbedScale n a Δ) a u) +
              H₂.eval ω (embedVal (seqEmbedScale n a Δ) a v) +
              H₂.eval ω (embedVal (seqEmbedScale n a Δ) a w) = 0)) ^ 2 ≤
            9 * (2 * n + 1) ^ 4)) ∨
    (∃ i ∈ d.P, ∃ j ∈ d.U, ∃ k ∈ activeDom n a,
      i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
      (#d.P) ^ 2 ≤ 4 * L *
        #((idxDom (2 * n) ×ˢ idxDom (2 * n)).filter fun (g, h) =>
          (j, k) ∈ fredmanCandidates n a d.U Δ g h)) ∨
    HasSymmRealConv n (fun i => if i ∈ d.P then none else a i)

/-- Peeled remainder sequence obtained by deleting `r.d.P` from `a`. -/
@[expose] def PeelingRoundStep.a_rem {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a) : ℤ → Option ℝ :=
  fun i => if i ∈ r.d.P then none else a i

-- Matches `a_rem` in `[FischerPolakSchmidt2026]` §5.6, `ConvToInt.lean`, and `Reduction.lean`.
attribute [nolint defsWithUnderscore] PeelingRoundStep.a_rem

/-- Type-1 `listThreeSumBoxes` boxes and discrete `HasSolution` oracle query list for seed `ω`. -/
@[expose] noncomputable def PeelingRoundStep.type1Boxes {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) (ω : r.H₁.Seed) :
    List (ThreeSets (Finset ℤ)) × List (ThreeSets (Finset ℤ)) :=
  let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  let S₁ := r.d.P.image fun u => r.H₁.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
  listThreeSumBoxes oracle #r.d.P (#(convIdxTriples n) / K) S₁ S₁ S₁

/-- Type-1 `listThreeSumOut` listed hashed integer triples for seed `ω`. -/
@[expose] noncomputable def PeelingRoundStep.type1Out {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) (ω : r.H₁.Seed) :
    Finset (ℤ × ℤ × ℤ) :=
  let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  let S₁ := r.d.P.image fun u => r.H₁.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
  listThreeSumOut oracle #r.d.P (#(convIdxTriples n) / K) S₁ S₁ S₁

/-- Type-2 `listThreeSumBoxes` boxes and discrete `HasSolution` oracle query list for seed `ω`. -/
@[expose] noncomputable def PeelingRoundStep.type2Boxes {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) (ω : r.H₂.Seed) :
    List (ThreeSets (Finset ℤ)) × List (ThreeSets (Finset ℤ)) :=
  let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  let S₂ := (r.d.P ∪ r.d.Q).image fun u => r.H₂.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
  let Q₂ := r.d.Q.image fun u => r.H₂.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
  listThreeSumBoxes oracle (2 * n + 1) (Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)) S₂ Q₂ S₂

/-- Type-2 `listThreeSumOut` listed hashed integer triples for seed `ω`. -/
@[expose] noncomputable def PeelingRoundStep.type2Out {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) (ω : r.H₂.Seed) :
    Finset (ℤ × ℤ × ℤ) :=
  let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  let S₂ := (r.d.P ∪ r.d.Q).image fun u => r.H₂.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
  let Q₂ := r.d.Q.image fun u => r.H₂.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
  listThreeSumOut oracle (2 * n + 1) (Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)) S₂ Q₂ S₂

/-- Total Type-3 Fredman candidate count summed over all shift pairs `(g, h)` in this round. -/
@[expose] noncomputable def PeelingRoundStep.fredmanWork {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a) : ℕ :=
  ∑ gh ∈ idxDom (2 * n) ×ˢ idxDom (2 * n), #(fredmanCandidates n a r.d.U r.Δ gh.1 gh.2)

open Classical in
/-- Single-round witness predicate (Type 1 via `type1Out`/`type1Boxes`, Type 2 via
`type2Out`/`type2Boxes`, or Type 3 via `fredmanCandidates`) for a `PeelingRoundStep`. -/
@[expose] def PeelingRoundStep.HasWitness {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a) (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) : Prop :=
  let T₁ := #(convIdxTriples n) / K
  let T₂ := Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)
  let N := 2 * n + 1
  (∃ i ∈ r.d.P, ∃ j ∈ r.d.P, ∃ k ∈ r.d.P,
    i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
    Fintype.card r.H₁.Seed ≤ (2 * 27 * 25 ^ 3) *
      #(Finset.univ.filter fun ω : r.H₁.Seed =>
        let f := fun u => r.H₁.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
        let k₁ := Nat.sqrt T₁ + 1
        let blk₁ := (#r.d.P + k₁ - 1) / k₁ + 1
        K * #((r.d.P ×ˢ r.d.P ×ˢ r.d.P).filter fun (u, v, w) => f u + f v + f w = 0) <
          #(convIdxTriples n) ∧
        (f i, f j, f k) ∈ r.type1Out intOracle ω ∧
        #(r.type1Out intOracle ω) ≤ T₁ ∧
        (r.type1Boxes intOracle ω).2.length ≤ 3 * k₁ ^ 2 + 2 * T₁ * Nat.clog 2 blk₁ ∧
        (∀ q ∈ (r.type1Boxes intOracle ω).2, #q.first + #q.second + #q.third ≤ 3 * blk₁))) ∨
  (∃ i ∈ r.d.P ∪ r.d.Q, ∃ j ∈ r.d.Q, ∃ k ∈ r.d.P ∪ r.d.Q,
    i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
    Fintype.card r.H₂.Seed ≤ (2 * 27 * 25 ^ 3) *
      #(Finset.univ.filter fun ω : r.H₂.Seed =>
        let f := fun u => r.H₂.eval ω (embedVal (seqEmbedScale n a r.Δ) a u)
        let k₂ := Nat.sqrt T₂ + 1
        let blk₂ := (N + k₂ - 1) / k₂ + 1
        L * (#(((r.d.P ∪ r.d.Q) ×ˢ r.d.Q ×ˢ (r.d.P ∪ r.d.Q)).filter fun (u, v, w) =>
          f u + f v + f w = 0)) ^ 2 ≤ 9 * N ^ 4 ∧
        (f i, f j, f k) ∈ r.type2Out intOracle ω ∧
        #(r.type2Out intOracle ω) ≤ T₂ ∧
        (r.type2Boxes intOracle ω).2.length ≤ 3 * k₂ ^ 2 + 2 * T₂ * Nat.clog 2 blk₂ ∧
        (∀ q ∈ (r.type2Boxes intOracle ω).2, #q.first + #q.second + #q.third ≤ 3 * blk₂))) ∨
  (∃ i ∈ r.d.P, ∃ j ∈ r.d.U, ∃ k ∈ activeDom n a,
    i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
    (#r.d.P) ^ 2 ≤ 4 * L *
      #((idxDom (2 * n) ×ˢ idxDom (2 * n)).filter fun (g, h) =>
        (j, k) ∈ fredmanCandidates n a r.d.U r.Δ g h))

/-- Complete multi-round Stage-2 peeling trace from `a` to a terminal sequence where either at least
a `1 / K` fraction of index triples are exact zero-sums or (`1 ≤ K` and) fewer than
`#(convIdxTriples n) / K` active triples remain ([FischerPolakSchmidt2026], §5.6, Theorem 5.1,
pp. 24, 33-34). -/
inductive PeelingTrace (n K L M : ℕ) : (ℤ → Option ℝ) → Type
  | done (a : ℤ → Option ℝ)
      (hterm : #(convIdxTriples n) ≤ K * #(approxConvTriples n a 0) ∨
        (1 ≤ K ∧ K * #(validConvTriples n a) < #(convIdxTriples n))) :
      PeelingTrace n K L M a
  | step {a : ℤ → Option ℝ} (r : PeelingRoundStep n K L M a)
      (rest : PeelingTrace n K L M r.a_rem) :
      PeelingTrace n K L M a

/-- Number of peeling rounds executed by `t`. -/
@[expose] def PeelingTrace.numRounds {n K L M : ℕ} : ∀ {a : ℤ → Option ℝ},
    PeelingTrace n K L M a → ℕ
  | _, .done _ _ => 0
  | _, .step _ rest => 1 + rest.numRounds

/-- List of peeled popular sets `P_1, ..., P_I` across all rounds of `t`. -/
@[expose] def PeelingTrace.peeledSets {n K L M : ℕ} : ∀ {a : ℤ → Option ℝ},
    PeelingTrace n K L M a → List (Finset ℤ)
  | _, .done _ _ => []
  | _, .step r rest => r.d.P :: rest.peeledSets

/-- Terminal remainder sequence reached after all peeling rounds of `t`. -/
@[expose] def PeelingTrace.terminalSeq {n K L M : ℕ} : ∀ {a : ℤ → Option ℝ},
    PeelingTrace n K L M a → (ℤ → Option ℝ)
  | _, .done a _ => a
  | _, .step _ rest => rest.terminalSeq

/-- Sparse-terminal `listThreeSumBoxes` boxes and discrete `HasSolution` oracle query list on
`A := activeDom n t.terminalSeq` with size bound `#A` and cap `#(convIdxTriples n) / K`
([FischerPolakSchmidt2026], Theorem 5.1, p. 34; Lemma 5.2, §5.1, p. 25). -/
@[expose] noncomputable def PeelingTrace.terminalBoxes {n K L M : ℕ} {a : ℤ → Option ℝ}
    (t : PeelingTrace n K L M a)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) :
    List (ThreeSets (Finset ℤ)) × List (ThreeSets (Finset ℤ)) :=
  let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  let A := activeDom n t.terminalSeq
  listThreeSumBoxes oracle #A (#(convIdxTriples n) / K) A A A

/-- Sparse-terminal `listThreeSumOut` listed integer zero-sum index triples on
`A := activeDom n t.terminalSeq` with size bound `#A` and cap `#(convIdxTriples n) / K`
([FischerPolakSchmidt2026], Theorem 5.1, p. 34; Lemma 5.2, §5.1, p. 25). -/
@[expose] noncomputable def PeelingTrace.terminalOut {n K L M : ℕ} {a : ℤ → Option ℝ}
    (t : PeelingTrace n K L M a)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) :
    Finset (ℤ × ℤ × ℤ) :=
  let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  let A := activeDom n t.terminalSeq
  listThreeSumOut oracle #A (#(convIdxTriples n) / K) A A A

/-- Total Type-3 Fredman candidate work summed across all rounds of `t`. -/
@[expose] noncomputable def PeelingTrace.totalFredmanWork {n K L M : ℕ} : ∀ {a : ℤ → Option ℝ},
    PeelingTrace n K L M a → ℕ
  | _, .done _ _ => 0
  | _, .step r rest => r.fredmanWork + rest.totalFredmanWork

/-- Choice of Type-1 and Type-2 hash seeds for each peeling round of `t`. -/
@[expose] def PeelingTrace.SeedSchedule {n K L M : ℕ} : ∀ {a : ℤ → Option ℝ},
    PeelingTrace n K L M a → Type
  | _, .done _ _ => Unit
  | _, .step r rest => (r.H₁.Seed × r.H₂.Seed) × rest.SeedSchedule

/-- Concatenated list of all discrete integer-3SUM `HasSolution` oracle queries emitted across all
peeling rounds of `t` under seed schedule `sched`, followed by the sparse-terminal
`terminalBoxes` query list when `t.terminalSeq` terminates in the sparse branch. -/
@[expose] noncomputable def PeelingTrace.oracleQueries {n K L M : ℕ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) :
    ∀ {a : ℤ → Option ℝ} (t : PeelingTrace n K L M a),
      t.SeedSchedule → List (ThreeSets (Finset ℤ))
  | _, .done a hterm, _ =>
      if K * #(validConvTriples n a) < #(convIdxTriples n) then
        ((PeelingTrace.done a hterm : PeelingTrace n K L M a).terminalBoxes intOracle).2
      else []
  | _, .step r rest, sched =>
      let ((ω₁, ω₂), sRest) : (r.H₁.Seed × r.H₂.Seed) × rest.SeedSchedule := sched
      (r.type1Boxes intOracle ω₁).2 ++ (r.type2Boxes intOracle ω₂).2 ++
        rest.oracleQueries intOracle sRest

/-- Disjunction of single-round witnesses across all peeling rounds of `t`. -/
@[expose] def PeelingTrace.HasRoundWitness {n K L M : ℕ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) :
    ∀ {a : ℤ → Option ℝ}, PeelingTrace n K L M a → Prop
  | _, .done _ _ => False
  | _, .step r rest => r.HasWitness intOracle ∨ rest.HasRoundWitness intOracle

/-- Terminal witness on `t.terminalSeq`: either at least a `1 / K` fraction of index triples are
exact zero-sums, or fewer than `#(convIdxTriples n) / K` active triples remain and
`t.terminalOut intOracle` lists an active zero-sum index triple whose real values sum to zero. -/
@[expose] def PeelingTrace.HasTerminalWitness {n K L M : ℕ} {a : ℤ → Option ℝ}
    (t : PeelingTrace n K L M a) (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool) : Prop :=
  #(convIdxTriples n) ≤ K * #(approxConvTriples n t.terminalSeq 0) ∨
  (K * #(validConvTriples n t.terminalSeq) < #(convIdxTriples n) ∧
    let A := activeDom n t.terminalSeq
    #(t.terminalOut intOracle) ≤ #(convIdxTriples n) / K ∧
    ∃ i j k : ℤ, (i, j, k) ∈ t.terminalOut intOracle ∧
      i ∈ A ∧ j ∈ A ∧ k ∈ A ∧
      (t.terminalSeq i).getD 0 + (t.terminalSeq j).getD 0 +
        (t.terminalSeq k).getD 0 = 0)

end

/-! ### Internal Structural Invariants and Single-Round Lemmas -/

/-- Active-domain inclusion, disjointness, and strict cardinality drop across a single peeling
round (`r.hP_lb` forces `r.d.P` nonempty since `1 ≤ (n + 1) ^ 2`). -/
private theorem peelingRoundStep_activeDom_spec {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a) :
    r.d.P ⊆ activeDom n a ∧
    activeDom n r.a_rem ⊆ activeDom n a ∧
    Disjoint r.d.P (activeDom n r.a_rem) ∧
    #(activeDom n r.a_rem) < #(activeDom n a) := by
  have hP : r.d.P ⊆ activeDom n a :=
    r.d.union_eq ▸ subset_union_left.trans subset_union_left
  have hrem_eq : activeDom n r.a_rem = activeDom n a \ r.d.P := by
    ext i
    rw [mem_sdiff, activeDom, activeDom, mem_filter, mem_filter, PeelingRoundStep.a_rem]
    by_cases hi : i ∈ r.d.P <;> simp [hi]
  have hP_ne : r.d.P.Nonempty := ne_empty_iff_nonempty.mp fun h => by
    have hlb := r.hP_lb
    simp [h] at hlb
  rw [hrem_eq]
  exact ⟨hP, sdiff_subset, disjoint_sdiff_self_right, card_lt_card (sdiff_ssubset hP hP_ne)⟩

/-- Sub-sequence preservation of `HasSymmRealConv` when deleting `r.d.P`. -/
private theorem hasSymmRealConv_of_a_rem {n K L M : ℕ} {a : ℤ → Option ℝ}
    (r : PeelingRoundStep n K L M a) :
    HasSymmRealConv n r.a_rem → HasSymmRealConv n a := by
  have hsub {u : ℤ} {v : ℝ} (h : r.a_rem u = some v) : a u = some v := by
    dsimp only [PeelingRoundStep.a_rem] at h
    split_ifs at h
    exact h
  rintro ⟨i, hi, j, hj, k, hk, hijk, x, y, z, hxi, hyj, hzk, hxyz⟩
  exact ⟨i, hi, j, hj, k, hk, hijk, x, y, z, hsub hxi, hsub hyj, hsub hzk, hxyz⟩

/-- Lifting any zero-sum triple of active indices to `HasSymmRealConv n a`. -/
private theorem hasSymmRealConv_of_validConvTriple {n : ℕ} {a : ℤ → Option ℝ} {i j k : ℤ}
    (hi : i ∈ activeDom n a) (hj : j ∈ activeDom n a) (hk : k ∈ activeDom n a)
    (hijk : i + j + k = 0) (hsum : (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0) :
    HasSymmRealConv n a := by
  simp only [activeDom, idxDom, mem_filter, Option.isSome_iff_exists] at hi hj hk
  obtain ⟨hi_mem, x, hx⟩ := hi
  obtain ⟨hj_mem, y, hy⟩ := hj
  obtain ⟨hk_mem, z, hz⟩ := hk
  exact ⟨i, hi_mem, j, hj_mem, k, hk_mem, hijk, x, y, z, hx, hy, hz, by
    simpa only [hx, hy, hz, Option.getD_some] using hsum⟩

/-- Packaging `conv3Sum_peeling_round` into a `PeelingRoundStep` from a positive threshold `Δ`. -/
private theorem peelingRoundStep_of_threshold {n K L M : ℕ} {a : ℤ → Option ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hLM : L ≤ M) (hLK : 20736 * K ^ 2 ≤ L)
    (hΔ_lt : K * #(approxConvTriples n a Δ) < #(convIdxTriples n))
    (h2Δ : #(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))) :
    Nonempty (PeelingRoundStep n K L M a) := by
  obtain ⟨d, H₁, H₂, hH₁_bound, hH₁_seed, hH₂_bound, hH₂_seed,
    hP_lb, _, _, hFredman_work, hCover⟩ :=
    conv3Sum_peeling_round hΔ.le hLM hLK hΔ_lt h2Δ
  exact ⟨{
    Δ, hΔ, hΔ_lt, h2Δ, d, H₁, H₂,
    hH₁_bound, hH₁_seed, hH₂_bound, hH₂_seed,
    hP_lb, hFredman_work, hCover
  }⟩

/-- Structural invariants of `t.peeledSets`: length equals `t.numRounds`, every peeled set lies in
`activeDom n a`, the list is pairwise disjoint, and every set satisfies Lemma 5.6's lower bound. -/
private theorem peelingTrace_peeledSets_spec {n K L M : ℕ} {a : ℤ → Option ℝ}
    (t : PeelingTrace n K L M a) :
    t.peeledSets.length = t.numRounds ∧
    (∀ P ∈ t.peeledSets, P ⊆ activeDom n a) ∧
    t.peeledSets.Pairwise Disjoint ∧
    ∀ P ∈ t.peeledSets, (n + 1) ^ 2 ≤ 2 * K * (#P) ^ 2 := by
  induction t with
  | done _ _ =>
    exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | step r rest ih =>
    obtain ⟨hP_sub, hrem_sub, hdisj, _⟩ := peelingRoundStep_activeDom_spec r
    obtain ⟨hlen, hsub, hpw, hlb⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [PeelingTrace.peeledSets, PeelingTrace.numRounds, List.length_cons, hlen, Nat.add_comm]
    · exact fun P hP =>
        (List.mem_cons.mp hP).elim (· ▸ hP_sub) fun h => (hsub P h).trans hrem_sub
    · exact List.pairwise_cons.mpr ⟨fun P hP => hdisj.mono_right (hsub P hP), hpw⟩
    · exact fun P hP => (List.mem_cons.mp hP).elim (· ▸ r.hP_lb) (hlb P)

/-- Pure-`ℕ` maximum-round Fredman work invariant: some `w` upper-bounds every round's Fredman work
while still satisfying Lemma 5.9's bound `M * w ^ 2 ≤ 9 * (2 * n + 1) ^ 8`. -/
private theorem peelingTrace_exists_max_fredmanWork {n K L M : ℕ} {a : ℤ → Option ℝ}
    (t : PeelingTrace n K L M a) :
    ∃ w : ℕ, t.totalFredmanWork ≤ t.numRounds * w ∧ M * w ^ 2 ≤ 9 * (2 * n + 1) ^ 8 := by
  induction t with
  | done _ _ => exact ⟨0, Nat.le_refl 0, Nat.zero_le _⟩
  | step r rest ih =>
    obtain ⟨w, hwork, hbound⟩ := ih
    refine ⟨max r.fredmanWork w, ?_, ?_⟩
    · calc
        r.fredmanWork + rest.totalFredmanWork
          ≤ max r.fredmanWork w + rest.numRounds * max r.fredmanWork w :=
            Nat.add_le_add (le_max_left _ _)
              (hwork.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
        _ = (1 + rest.numRounds) * max r.fredmanWork w := by rw [Nat.add_mul, Nat.one_mul]
    · rcases max_choice r.fredmanWork w with hmax | hmax <;> rw [hmax]
      · exact r.hFredman_work
      · exact hbound

/-- Oracle-agnostic query count and per-query set-size bounds for any Type-1-capped
`listThreeSumBoxes` call sized by `m ≤ 2 * n + 1`. -/
private theorem type1_listThreeSumBoxes_queries_bounds {n K m : ℕ}
    (intOracle : ∀ {k : ℕ}, (Fin k → ℤ) → Bool)
    (hm : m ≤ 2 * n + 1) (A B C : Finset ℤ) :
    let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
      fun X Y Z => intOracle (threeSetsToArray X Y Z)
    let T₁ := #(convIdxTriples n) / K
    let k₁ := Nat.sqrt T₁ + 1
    let blk₁Max := (2 * n + 1 + k₁ - 1) / k₁ + 1
    (listThreeSumBoxes oracle m T₁ A B C).2.length ≤
      3 * k₁ ^ 2 + 2 * T₁ * Nat.clog 2 blk₁Max ∧
    ∀ q ∈ (listThreeSumBoxes oracle m T₁ A B C).2,
      #q.first ≤ blk₁Max ∧ #q.second ≤ blk₁Max ∧ #q.third ≤ blk₁Max := by
  set oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  set T₁ := #(convIdxTriples n) / K
  set k₁ := Nat.sqrt T₁ + 1
  set blk₁ := (m + k₁ - 1) / k₁ + 1
  set blk₁Max := (2 * n + 1 + k₁ - 1) / k₁ + 1
  have hblk₁ : blk₁ ≤ blk₁Max :=
    Nat.add_le_add_right
      (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hm k₁) 1)) 1
  have h₁ := listThreeSumBoxes_queries_bounds oracle m T₁ A B C
  refine ⟨h₁.1.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hblk₁)) _), fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h₁.2 q hq
  exact ⟨h1.trans hblk₁, h2.trans hblk₁, h3.trans hblk₁⟩

/-- Single-round `HasSolution` oracle query count and query-length bounds for Type 1 and Type 2
combined, using `#r.d.P ≤ 2 * n + 1` and `listThreeSumBoxes_queries_bounds` for any Boolean
oracle. -/
private theorem peelingRoundStep_oracleQueries_bounds {n K L M : ℕ} {a : ℤ → Option ℝ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (r : PeelingRoundStep n K L M a) (ω₁ : r.H₁.Seed) (ω₂ : r.H₂.Seed) :
    let T₁ := #(convIdxTriples n) / K
    let T₂ := Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)
    let N := 2 * n + 1
    let k₁ := Nat.sqrt T₁ + 1
    let k₂ := Nat.sqrt T₂ + 1
    let blk₁Max := (N + k₁ - 1) / k₁ + 1
    let blk₂ := (N + k₂ - 1) / k₂ + 1
    ((r.type1Boxes intOracle ω₁).2 ++ (r.type2Boxes intOracle ω₂).2).length ≤
      (3 * k₁ ^ 2 + 2 * T₁ * Nat.clog 2 blk₁Max) +
        (3 * k₂ ^ 2 + 2 * T₂ * Nat.clog 2 blk₂) ∧
    ∀ q ∈ (r.type1Boxes intOracle ω₁).2 ++ (r.type2Boxes intOracle ω₂).2,
      #q.first + #q.second + #q.third ≤ 3 * max blk₁Max blk₂ := by
  dsimp only [PeelingRoundStep.type1Boxes, PeelingRoundStep.type2Boxes]
  set oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
    fun X Y Z => intOracle (threeSetsToArray X Y Z)
  set T₁ := #(convIdxTriples n) / K
  set T₂ := Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)
  set N := 2 * n + 1
  set k₁ := Nat.sqrt T₁ + 1
  set k₂ := Nat.sqrt T₂ + 1
  set blk₁Max := (N + k₁ - 1) / k₁ + 1
  set blk₂ := (N + k₂ - 1) / k₂ + 1
  have hP : #r.d.P ≤ N :=
    (card_le_card (peelingRoundStep_activeDom_spec r).1).trans (card_activeDom_le n a)
  have h₁ := type1_listThreeSumBoxes_queries_bounds (K := K) intOracle hP
    (r.d.P.image fun u => r.H₁.eval ω₁ (embedVal (seqEmbedScale n a r.Δ) a u))
    (r.d.P.image fun u => r.H₁.eval ω₁ (embedVal (seqEmbedScale n a r.Δ) a u))
    (r.d.P.image fun u => r.H₁.eval ω₁ (embedVal (seqEmbedScale n a r.Δ) a u))
  have h₂ := listThreeSumBoxes_queries_bounds oracle N T₂
    ((r.d.P ∪ r.d.Q).image fun u => r.H₂.eval ω₂ (embedVal (seqEmbedScale n a r.Δ) a u))
    (r.d.Q.image fun u => r.H₂.eval ω₂ (embedVal (seqEmbedScale n a r.Δ) a u))
    ((r.d.P ∪ r.d.Q).image fun u => r.H₂.eval ω₂ (embedVal (seqEmbedScale n a r.Δ) a u))
  refine ⟨?_, fun q hq => ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add h₁.1 h₂.1
  · have hsum {b : ℕ} (hqb : #q.first ≤ b ∧ #q.second ≤ b ∧ #q.third ≤ b)
        (hb : b ≤ max blk₁Max blk₂) :
        #q.first + #q.second + #q.third ≤ 3 * max blk₁Max blk₂ := by
      omega
    exact (List.mem_append.mp hq).elim
      (fun hq₁ => hsum (h₁.2 q hq₁) (le_max_left _ _))
      (fun hq₂ => hsum (h₂.2 q hq₂) (le_max_right _ _))

/-- Soundness of a single-round witness (Type 1, Type 2, or Type 3). -/
private theorem peelingRoundStep_hasWitness_sound {n K L M : ℕ} {a : ℤ → Option ℝ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (r : PeelingRoundStep n K L M a) :
    r.HasWitness intOracle → HasSymmRealConv n a := by
  have hPQ : r.d.P ∪ r.d.Q ⊆ activeDom n a := r.d.union_eq ▸ subset_union_left
  have hP : r.d.P ⊆ activeDom n a := subset_union_left.trans hPQ
  have hQ : r.d.Q ⊆ activeDom n a := subset_union_right.trans hPQ
  have hU : r.d.U ⊆ activeDom n a := r.d.union_eq ▸ subset_union_right
  rintro (⟨i, hi, j, hj, k, hk, hijk, hsum, -⟩ |
          ⟨i, hi, j, hj, k, hk, hijk, hsum, -⟩ |
          ⟨i, hi, j, hj, k, hk, hijk, hsum, -⟩)
  · exact hasSymmRealConv_of_validConvTriple (hP hi) (hP hj) (hP hk) hijk hsum
  · exact hasSymmRealConv_of_validConvTriple (hPQ hi) (hQ hj) (hPQ hk) hijk hsum
  · exact hasSymmRealConv_of_validConvTriple (hP hi) (hU hj) hk hijk hsum

/-- Soundness of a terminal witness on `t.terminalSeq` (using `(0, 0, 0) ∈ convIdxTriples n` in the
dense exact-zero-sum branch and `listing_to_decision_via_hasSolution` in the sparse branch). -/
private theorem peelingTrace_hasTerminalWitness_sound {n K L M : ℕ} {a : ℤ → Option ℝ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x)
    (t : PeelingTrace n K L M a) :
    t.HasTerminalWitness intOracle → HasSymmRealConv n t.terminalSeq := by
  rintro (h1 | ⟨_, _, i, j, k, hmem, hi, hj, hk, hsum⟩)
  · have h0 : (0 : ℤ) ∈ idxDom n := mem_Icc.mpr ⟨by omega, by omega⟩
    have hpos : 0 < #(convIdxTriples n) := card_pos.mpr ⟨(0, 0, 0),
      mem_filter.mpr ⟨mem_product.mpr ⟨h0, mem_product.mpr ⟨h0, h0⟩⟩, rfl⟩⟩
    obtain ⟨⟨i, j, k⟩, ht⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hpos.trans_le h1))
    simp only [approxConvTriples, validConvTriples, mem_filter, mem_product,
      abs_nonpos_iff] at ht
    exact hasSymmRealConv_of_validConvTriple ht.1.1.1 ht.1.1.2.1 ht.1.1.2.2 ht.1.2 ht.2
  · have hsub := (listing_to_decision_via_hasSolution intOracle hintOracle
      (A := activeDom n t.terminalSeq) (B := activeDom n t.terminalSeq)
      (C := activeDom n t.terminalSeq) (n := #(activeDom n t.terminalSeq))
      (T := #(convIdxTriples n) / K) le_rfl le_rfl le_rfl).2.2.2.1
    exact hasSymmRealConv_of_validConvTriple hi hj hk (mem_filter.mp (hsub hmem)).2 hsum

/-- Single-round completeness: upgrading `r.hCover` into `r.HasWitness intOracle` (for Types 1-3)
or `HasSymmRealConv n r.a_rem` (for Type 4) via `listing_mem_of_image_preimage_le`, deriving
`1 ≤ K` and `1 ≤ L` internally from `r.hP_lb` and `r.d.pop_P`. -/
private theorem peelingRoundStep_hasWitness_or_a_rem {n K L M : ℕ} {a : ℤ → Option ℝ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x)
    (r : PeelingRoundStep n K L M a) :
    HasSymmRealConv n a → r.HasWitness intOracle ∨ HasSymmRealConv n r.a_rem := by
  intro hconv
  have hlb : 0 < 2 * K * (#r.d.P) ^ 2 := lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos n)) r.hP_lb
  have hP_pos : 0 < #r.d.P := Nat.pos_of_mul_pos_left (sq #r.d.P ▸ Nat.pos_of_mul_pos_left hlb)
  have hK_pos : 0 < K := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hlb)
  have hL_pos : 0 < L := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hP_pos
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
      (lt_of_lt_of_le (Nat.pow_pos hP_pos) (r.d.pop_P p hp)))
  have hsub_idx {S : Finset ℤ} (hS : S ⊆ activeDom n a) : #S ≤ 2 * n + 1 :=
    (card_le_card hS).trans (card_activeDom_le n a)
  have hPQ_sub : r.d.P ∪ r.d.Q ⊆ activeDom n a := r.d.union_eq ▸ subset_union_left
  rcases r.hCover hconv with
    ⟨i, hi, j, hj, k, hk, hijk, hsum, hseed⟩ | ⟨i, hi, j, hj, k, hk, hijk, hsum, hseed⟩ | h3 | h4
  · refine Or.inl (Or.inl ⟨i, hi, j, hj, k, hk, hijk, hsum,
      hseed.trans (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_))⟩)
    obtain ⟨hωu, hf, hKlt⟩ := mem_filter.mp hω
    exact mem_filter.mpr ⟨hωu, hKlt, listing_mem_of_image_preimage_le intOracle hintOracle
      (N := #r.d.P) (T := #(convIdxTriples n) / K) _ le_rfl le_rfl le_rfl
      ((Nat.le_div_iff_mul_le hK_pos).mpr (mul_comm _ K ▸ hKlt.le)) hi hj hk hf⟩
  · refine Or.inl (Or.inr (Or.inl ⟨i, hi, j, hj, k, hk, hijk, hsum,
      hseed.trans (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_))⟩))
    obtain ⟨hωu, hf, hLle⟩ := mem_filter.mp hω
    exact mem_filter.mpr ⟨hωu, hLle, listing_mem_of_image_preimage_le intOracle hintOracle
      (N := 2 * n + 1) (T := Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)) _
      (hsub_idx hPQ_sub) (hsub_idx (subset_union_right.trans hPQ_sub)) (hsub_idx hPQ_sub)
      (Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hL_pos).mpr
        (by simpa only [mul_comm, ← sq] using hLle))) hi hj hk hf⟩
  · exact Or.inl (Or.inr (Or.inr h3))
  · exact Or.inr h4

/-! ### Headline Theorems -/

public section

/-- Existence of a complete multi-round Stage-2 peeling trace for any partial sequence `a` on
`[-n, n]` under `1 ≤ K`, `L ≤ M`, and `20736 * K ^ 2 ≤ L` ([FischerPolakSchmidt2026], §5.6,
Theorem 5.1, pp. 24, 33–34). -/
theorem exists_peelingTrace {n K L M : ℕ} {a : ℤ → Option ℝ}
    (hK : 1 ≤ K) (hLM : L ≤ M) (hLK : 20736 * K ^ 2 ≤ L) :
    Nonempty (PeelingTrace n K L M a) := by
  suffices h : ∀ m : ℕ, ∀ b : ℤ → Option ℝ, #(activeDom n b) = m →
      Nonempty (PeelingTrace n K L M b) from h #(activeDom n a) a rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b hb
    rcases exists_approx_threshold n b hK with hdense | hsparse | ⟨Δ, hΔ, hΔ_lt, h2Δ⟩
    · exact ⟨.done b (Or.inl hdense)⟩
    · exact ⟨.done b (Or.inr ⟨hK, hsparse⟩)⟩
    · obtain ⟨r⟩ := peelingRoundStep_of_threshold hΔ hLM hLK hΔ_lt h2Δ
      obtain ⟨rest⟩ := ih #(activeDom n r.a_rem)
        (hb ▸ (peelingRoundStep_activeDom_spec r).2.2.2) r.a_rem rfl
      exact ⟨.step r rest⟩

/-- Multi-round peeling count bound `t.numRounds ^ 2 ≤ 8 * K` ([FischerPolakSchmidt2026], §5.6,
p. 34). -/
theorem peelingTrace_numRounds_sq_le {n K L M : ℕ} {a : ℤ → Option ℝ}
    (t : PeelingTrace n K L M a) :
    t.numRounds ^ 2 ≤ 8 * K := by
  obtain ⟨hlen, hsub, hpw, hlb⟩ := peelingTrace_peeledSets_spec t
  exact hlen ▸ peeling_rounds_sq_le (fun P hP => (hsub P hP).trans (filter_subset _ _)) hpw hlb

/-- Aggregate Type-3 Fredman candidate work bound across all peeling rounds of `t`
([FischerPolakSchmidt2026], Lemma 5.9 & §5.6, pp. 31–34). -/
theorem peelingTrace_totalFredmanWork_le {n K L M : ℕ} {a : ℤ → Option ℝ}
    (t : PeelingTrace n K L M a) :
    M * t.totalFredmanWork ^ 2 ≤ 72 * K * (2 * n + 1) ^ 8 := by
  obtain ⟨w, hwork, hbound⟩ := peelingTrace_exists_max_fredmanWork t
  calc
    M * t.totalFredmanWork ^ 2
      ≤ M * (t.numRounds * w) ^ 2 :=
        Nat.mul_le_mul_left M (Nat.pow_le_pow_left hwork 2)
    _ = t.numRounds ^ 2 * (M * w ^ 2) := by rw [mul_pow, mul_left_comm]
    _ ≤ (8 * K) * (9 * (2 * n + 1) ^ 8) :=
        Nat.mul_le_mul (peelingTrace_numRounds_sq_le t) hbound
    _ = 72 * K * (2 * n + 1) ^ 8 := by
      rw [mul_mul_mul_comm, ← mul_assoc]
      rfl

/-- Total `HasSolution` oracle query count and per-query array-size bounds across all peeling
rounds plus the sparse-terminal listing call of `t` under any `SeedSchedule`
([FischerPolakSchmidt2026], Lemma 5.2, §5.1, p. 25; §5.6, pp. 33-34). -/
theorem peelingTrace_oracleQueries_bounds {n K L M : ℕ} {a : ℤ → Option ℝ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (t : PeelingTrace n K L M a) (sched : t.SeedSchedule) :
    let T₁ := #(convIdxTriples n) / K
    let T₂ := Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)
    let N := 2 * n + 1
    let k₁ := Nat.sqrt T₁ + 1
    let k₂ := Nat.sqrt T₂ + 1
    let blk₁Max := (N + k₁ - 1) / k₁ + 1
    let blk₂ := (N + k₂ - 1) / k₂ + 1
    (t.oracleQueries intOracle sched).length ≤
      (t.numRounds + 1) * (3 * k₁ ^ 2 + 2 * T₁ * Nat.clog 2 blk₁Max) +
        t.numRounds * (3 * k₂ ^ 2 + 2 * T₂ * Nat.clog 2 blk₂) ∧
    ∀ q ∈ t.oracleQueries intOracle sched,
      #q.first + #q.second + #q.third ≤ 3 * max blk₁Max blk₂ := by
  induction t with
  | done a hterm =>
    dsimp only [PeelingTrace.oracleQueries, PeelingTrace.numRounds, PeelingTrace.terminalBoxes,
      PeelingTrace.terminalSeq]
    split_ifs
    · have hterm_b := type1_listThreeSumBoxes_queries_bounds (K := K) intOracle
        (card_activeDom_le n a) (activeDom n a) (activeDom n a) (activeDom n a)
      refine ⟨by simpa only [Nat.zero_add, one_mul, zero_mul, add_zero] using hterm_b.1,
        fun q hq => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hterm_b.2 q hq
      have hle := le_max_left ((2 * n + 1 + (Nat.sqrt (#(convIdxTriples n) / K) + 1) - 1) /
        (Nat.sqrt (#(convIdxTriples n) / K) + 1) + 1)
        ((2 * n + 1 + (Nat.sqrt (Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)) + 1) - 1) /
          (Nat.sqrt (Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)) + 1) + 1)
      omega
    · exact ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  | step r rest ih =>
    obtain ⟨⟨ω₁, ω₂⟩, sRest⟩ := sched
    obtain ⟨hlen_r, hq_r⟩ := peelingRoundStep_oracleQueries_bounds intOracle r ω₁ ω₂
    obtain ⟨hlen_rest, hq_rest⟩ := ih sRest
    refine ⟨?_, fun q hq => ?_⟩
    · rw [PeelingTrace.oracleQueries, PeelingTrace.numRounds, List.length_append]
      have hadd := Nat.add_le_add hlen_r hlen_rest
      linarith
    · exact (List.mem_append.mp hq).elim (hq_r q) (hq_rest q)

/-- Exact equivalence between symmetric Real Convolution 3SUM `HasSymmRealConv n a` and the
disjunction of round and terminal witnesses of a peeling trace `t` ([FischerPolakSchmidt2026],
Theorem 5.1, p. 24; Lemma 5.2, §5.1, p. 25; §5.3-§5.6, pp. 26-34). -/
theorem peelingTrace_iff_hasSymmRealConv {n K L M : ℕ} {a : ℤ → Option ℝ}
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x)
    (t : PeelingTrace n K L M a) :
    HasSymmRealConv n a ↔ t.HasRoundWitness intOracle ∨ t.HasTerminalWitness intOracle := by
  induction t with
  | done a hterm =>
    refine ⟨fun hconv => Or.inr (hterm.elim Or.inl fun ⟨hK, hsparse⟩ => ?_),
      fun h => h.elim False.elim (peelingTrace_hasTerminalWitness_sound intOracle hintOracle _)⟩
    obtain ⟨i, hi, j, hj, k, hk, hijk, x, y, z, hxi, hyj, hzk, hxyz⟩ := hconv
    let mkA {u : ℤ} {v : ℝ} (hu : u ∈ idxDom n) (hv : a u = some v) : u ∈ activeDom n a :=
      mem_filter.mpr ⟨hu, Option.isSome_iff_exists.mpr ⟨v, hv⟩⟩
    have hT : #((activeDom n a ×ˢ activeDom n a ×ˢ activeDom n a).filter fun (u, v, w) =>
        id u + id v + id w = 0) ≤ #(convIdxTriples n) / K :=
      (Nat.le_div_iff_mul_le hK).mpr (mul_comm _ K ▸ hsparse.le)
    have hlist := listing_mem_of_image_preimage_le intOracle hintOracle
      (N := #(activeDom n a)) (T := #(convIdxTriples n) / K) id
      le_rfl le_rfl le_rfl hT (mkA hi hxi) (mkA hj hyj) (mkA hk hzk) hijk
    simp only [image_id, id_eq] at hlist
    exact Or.inr ⟨hsparse, hlist.2.1, i, j, k, hlist.1, mkA hi hxi, mkA hj hyj, mkA hk hzk,
      by simpa only [PeelingTrace.terminalSeq, hxi, hyj, hzk, Option.getD_some] using hxyz⟩
  | step r rest ih =>
    refine ⟨fun hconv => (peelingRoundStep_hasWitness_or_a_rem intOracle hintOracle r hconv).elim
        (Or.inl ∘ Or.inl) fun hrem => (ih.mp hrem).elim (Or.inl ∘ Or.inr) Or.inr, ?_⟩
    rintro ((hw | hw_rest) | hw_term)
    · exact peelingRoundStep_hasWitness_sound intOracle r hw
    · exact hasSymmRealConv_of_a_rem r (ih.mpr (Or.inl hw_rest))
    · exact hasSymmRealConv_of_a_rem r (ih.mpr (Or.inr hw_term))

/-- End-to-end Stage-2 peeling trace reduction from canonical
`Cslib.Query.ThreeSum.HasRealConvolution` to discrete `HasSolution` oracle queries and
Fredman/terminal work bounds via `oneArrayToSymmConv` ([FischerPolakSchmidt2026], Theorem 5.1,
p. 24; Lemma 5.2, §5.1, p. 25; §5.3-§5.6, pp. 26-34; discrete oracle query and work trace without
a comparison-addition machine runtime bound). -/
theorem hasRealConvolution_to_peelingTrace {N K L M : ℕ} (x : Fin N → ℝ)
    (hK : 1 ≤ K) (hLM : L ≤ M) (hLK : 20736 * K ^ 2 ≤ L)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x) :
    let n := 3 * N + 2
    let T₁ := #(convIdxTriples n) / K
    let T₂ := Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)
    let k₁ := Nat.sqrt T₁ + 1
    let k₂ := Nat.sqrt T₂ + 1
    let blk₁Max := ((2 * n + 1) + k₁ - 1) / k₁ + 1
    let blk₂ := ((2 * n + 1) + k₂ - 1) / k₂ + 1
    ∃ t : PeelingTrace n K L M (oneArrayToSymmConv x),
      t.numRounds ^ 2 ≤ 8 * K ∧
      M * t.totalFredmanWork ^ 2 ≤ 72 * K * (6 * N + 5) ^ 8 ∧
      (HasRealConvolution x ↔ t.HasRoundWitness intOracle ∨ t.HasTerminalWitness intOracle) ∧
      ∀ sched : t.SeedSchedule,
        (t.oracleQueries intOracle sched).length ≤
          (t.numRounds + 1) * (3 * k₁ ^ 2 + 2 * T₁ * Nat.clog 2 blk₁Max) +
            t.numRounds * (3 * k₂ ^ 2 + 2 * T₂ * Nat.clog 2 blk₂) ∧
        ∀ q ∈ t.oracleQueries intOracle sched,
          #q.first + #q.second + #q.third ≤ 3 * max blk₁Max blk₂ := by
  obtain ⟨t⟩ := exists_peelingTrace (n := 3 * N + 2) (a := oneArrayToSymmConv x) hK hLM hLK
  exact ⟨t, peelingTrace_numRounds_sq_le t,
    (show 2 * (3 * N + 2) + 1 = 6 * N + 5 by omega) ▸ peelingTrace_totalFredmanWork_le t,
    (hasRealConvolution_iff_hasSymmRealConv x).trans
      (peelingTrace_iff_hasSymmRealConv intOracle hintOracle t),
    peelingTrace_oracleQueries_bounds intOracle t⟩

/-! ### Inline Non-Vacuity & Boundary Examples -/

open Classical in
private example :
    let x : Fin 3 → ℝ := ![1, 2, 4]
    let oracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool := fun y => decide (HasSolution y)
    ∃ t : PeelingTrace (3 * 3 + 2) 1 20736 20736 (oneArrayToSymmConv x),
      t.numRounds ^ 2 ≤ 8 * 1 ∧
      (t.HasRoundWitness oracle ∨ t.HasTerminalWitness oracle) := by
  intro x oracle
  obtain ⟨t, hrounds, _, hiff, _⟩ :=
    hasRealConvolution_to_peelingTrace (K := 1) (L := 20736) (M := 20736) x
      le_rfl le_rfl (by decide) oracle (fun _ => decide_eq_true_iff)
  exact ⟨t, hrounds, hiff.mp ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by
    dsimp only [x]
    norm_num⟩⟩

open Classical in
private example :
    let x : Fin 2 → ℝ := ![1, 1]
    let oracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool := fun y => decide (HasSolution y)
    ∃ t : PeelingTrace (3 * 2 + 2) 1 20736 20736 (oneArrayToSymmConv x),
      t.numRounds ^ 2 ≤ 8 * 1 ∧
      ¬(t.HasRoundWitness oracle ∨ t.HasTerminalWitness oracle) := by
  intro x oracle
  obtain ⟨t, hrounds, _, hiff, _⟩ :=
    hasRealConvolution_to_peelingTrace (K := 1) (L := 20736) (M := 20736) x
      le_rfl le_rfl (by decide) oracle (fun _ => decide_eq_true_iff)
  refine ⟨t, hrounds, fun h => ?_⟩
  obtain ⟨i, j, hij, hsum⟩ := hiff.mpr h
  have hi : x i = 1 := by fin_cases i <;> rfl
  have hj : x j = 1 := by fin_cases j <;> rfl
  have hk : x ⟨i.val + j.val, hij⟩ = 1 := by
    have : (⟨i.val + j.val, hij⟩ : Fin 2) = 0 ∨ (⟨i.val + j.val, hij⟩ : Fin 2) = 1 := by omega
    rcases this with heq | heq <;> rw [heq] <;> rfl
  linarith

/-- Shared helper: `runHalvingRounds` preserves the empty box list. -/
private theorem runHalvingRounds_nil
    (o : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (T r : ℕ) :
    (runHalvingRounds o T r []).1 = [] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [runHalvingRounds, halveRound, List.map_nil, List.flatMap_nil, List.take_nil, ih]

/-- Shared `K = 2` sparse-terminal setup on `a` supported at `{-2, 1} ⊆ [-2, 2]` (`3` valid
triples, `2 * 3 < 19`), showing every peeling trace terminates at `0` rounds with nonempty
`intOracle` listing queries and `(1, 1, -2) ∈ t.terminalOut intOracle`. -/
private theorem sparse_terminal_K2_setup (v1 v2 : ℝ)
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x) :
    let a : ℤ → Option ℝ := fun i =>
      if i = -2 then some v1 else if i = 1 then some v2 else none
    #(validConvTriples 2 a) = 3 ∧
    ∃ t : PeelingTrace 2 2 82944 82944 a,
      t.numRounds = 0 ∧
      t.terminalSeq = a ∧
      (1, 1, -2) ∈ t.terminalOut intOracle ∧
      ∀ sched : t.SeedSchedule, t.oracleQueries intOracle sched ≠ [] := by
  intro a
  have hact : activeDom 2 a = {-2, 1} := by
    ext i
    simp only [activeDom, idxDom, mem_filter, mem_Icc, mem_insert, mem_singleton]
    dsimp only [a]
    split_ifs <;> simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
      and_false, and_true, false_iff] <;> omega
  have hval : #(validConvTriples 2 a) = 3 := by
    simp only [validConvTriples, hact]
    decide
  have hconv : #(convIdxTriples 2) = 19 := by decide
  have hsparse : 2 * #(validConvTriples 2 a) < #(convIdxTriples 2) := by omega
  obtain ⟨t⟩ := exists_peelingTrace (n := 2) (K := 2) (L := 82944) (M := 82944) (a := a)
    (by decide) le_rfl (by decide)
  cases t with
  | step r _ =>
    have hle : #(approxConvTriples 2 a (2 * r.Δ)) ≤ #(validConvTriples 2 a) :=
      card_filter_le _ _
    have := r.h2Δ
    omega
  | done _ hterm =>
    have hT : #((activeDom 2 a ×ˢ activeDom 2 a ×ˢ activeDom 2 a).filter fun (u, v, w) =>
        id u + id v + id w = 0) ≤ #(convIdxTriples 2) / 2 := by
      change #(validConvTriples 2 a) ≤ #(convIdxTriples 2) / 2
      omega
    have h1 : (1 : ℤ) ∈ activeDom 2 a := by
      rw [hact]
      decide
    have hm2 : (-2 : ℤ) ∈ activeDom 2 a := by
      rw [hact]
      decide
    have hmem :
        (1, 1, -2) ∈ (PeelingTrace.done a hterm : PeelingTrace 2 2 82944 82944 a).terminalOut
          intOracle := by
      have hlist := listing_mem_of_image_preimage_le intOracle hintOracle
        (N := #(activeDom 2 a)) (T := #(convIdxTriples 2) / 2) id le_rfl le_rfl le_rfl hT
        h1 h1 hm2 rfl
      simpa only [PeelingTrace.terminalOut, PeelingTrace.terminalSeq, image_id, id_eq] using hlist.1
    refine ⟨hval, PeelingTrace.done a hterm, rfl, rfl, hmem, fun sched hnil => ?_⟩
    simp only [PeelingTrace.oracleQueries, hsparse, ↓reduceIte, PeelingTrace.terminalBoxes,
      PeelingTrace.terminalSeq, listThreeSumBoxes, List.append_eq_nil_iff] at hnil
    unfold PeelingTrace.terminalOut PeelingTrace.terminalSeq listThreeSumOut listThreeSumBoxes
      at hmem
    dsimp only at hmem
    rw [hnil.1, List.filter_nil, List.take_nil, runHalvingRounds_nil, List.map_nil,
      List.foldr_nil] at hmem
    exact notMem_empty _ hmem

-- Positive `K = 2` sparse-terminal witness: `activeDom 2 a = {-2, 1}` has only `3` valid index
-- triples (`2 * 3 < 19`), forcing `t.numRounds = 0`, nonempty `intOracle` listing queries,
-- `t.HasTerminalWitness oracle`, and failure under a constant-`false` oracle.
open Classical in
private example :
    let a : ℤ → Option ℝ := fun i =>
      if i = -2 then some (-2) else if i = 1 then some 1 else none
    let oracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool := fun y => decide (HasSolution y)
    ∃ t : PeelingTrace 2 2 82944 82944 a,
      t.numRounds = 0 ∧
      t.HasTerminalWitness oracle ∧
      ¬ t.HasTerminalWitness (fun _ => false) ∧
      ∀ sched : t.SeedSchedule, t.oracleQueries oracle sched ≠ [] := by
  intro a oracle
  obtain ⟨hval, t, hrounds, hseq, _, hne⟩ :=
    sparse_terminal_K2_setup (-2) 1 oracle (fun _ => decide_eq_true_iff)
  have hsym : HasSymmRealConv 2 a :=
    ⟨1, by decide, 1, by decide, -2, by decide, by decide, 1, 1, -2, rfl, rfl, rfl, by norm_num⟩
  have hw := (peelingTrace_iff_hasSymmRealConv oracle (fun _ => decide_eq_true_iff) t).mp hsym
  have hterm : t.HasTerminalWitness oracle := by
    cases t with
    | done _ _ => exact hw.resolve_left id
    | step _ _ => exact absurd hrounds (by simp [PeelingTrace.numRounds])
  refine ⟨t, hrounds, hterm, ?_, hne⟩
  rintro (hdense | ⟨_, _, i, j, k, hmem, _⟩)
  · have hconv : #(convIdxTriples 2) = 19 := by decide
    have hle : #(approxConvTriples 2 t.terminalSeq 0) ≤ #(validConvTriples 2 a) := by
      rw [hseq]
      exact card_filter_le _ _
    change #(validConvTriples 2 a) = 3 at hval
    omega
  · unfold PeelingTrace.terminalOut listThreeSumOut listThreeSumBoxes at hmem
    dsimp only at hmem
    rw [List.filter_false, List.take_nil, runHalvingRounds_nil, List.map_nil,
      List.foldr_nil] at hmem
    exact notMem_empty _ hmem

-- Negative `K = 2` sparse-terminal witness: `a (-2) = some 1`, `a 1 = some 1` has the same sparse
-- active domain `{-2, 1}` (`t.numRounds = 0`, nonempty `intOracle` listing queries), yet fails
-- both `HasRoundWitness` and `HasTerminalWitness`.
open Classical in
private example :
    let a : ℤ → Option ℝ := fun i =>
      if i = -2 then some 1 else if i = 1 then some 1 else none
    let oracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool := fun y => decide (HasSolution y)
    ∃ t : PeelingTrace 2 2 82944 82944 a,
      t.numRounds = 0 ∧
      ¬ (t.HasRoundWitness oracle ∨ t.HasTerminalWitness oracle) ∧
      ∀ sched : t.SeedSchedule, t.oracleQueries oracle sched ≠ [] := by
  intro a oracle
  obtain ⟨_, t, hrounds, _, _, hne⟩ :=
    sparse_terminal_K2_setup 1 1 oracle (fun _ => decide_eq_true_iff)
  refine ⟨t, hrounds, fun hw => ?_, hne⟩
  obtain ⟨i, _, j, _, k, _, _, x, y, z, hxi, hyj, hzk, hxyz⟩ :=
    (peelingTrace_iff_hasSymmRealConv oracle (fun _ => decide_eq_true_iff) t).mpr hw
  have hval {u : ℤ} {v : ℝ} (hu : a u = some v) : v = 1 := by
    dsimp only [a] at hu
    split_ifs at hu <;> cases hu
    · rfl
    · rfl
  linarith [hval hxi, hval hyj, hval hzk]

end

end Cslib.Algorithms.ThreeSum.RealToInt
