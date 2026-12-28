/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DualLPN
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.BitString.List.AppendXor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security, reductions, and attacks for regular dual LPN

Equips regular-noise dual LPN (`CslibFrontier.Crypto.Computational.DualLPN`,
[BoyleCouteauGilboaIshaiKohlScholl2019], §3.3, Definition 7 & Remarks 8–9, p. 16 of the full
version `hal-03373123v1`) with original library-level reductions and refutation companions:

1. **PPT syndrome sampling (`isPPTOn_syndromeSample`)**: uniform strict-PPT sampling for efficient
   `RegularCode`s, consumed by `appendBlocksDistinguisher`, `multiHybridDistinguisher`, and
   `DualLPN.multiDualLPN`.
2. **Code-transformation and multi-sample composition reductions (original library infrastructure:
   `truncate`, `appendBlocks`, `MultiDualLPN`)**: exact advantage relations, adversary- and
   error-independent `ControlProfile` lifts (`prepareControlProfile`, `samplePrepareControlProfile`,
   and `oneCallControlProfile` via `Cslib.Crypto.sequenceTest` and
   `exists_oneCallWrapper_controlTime`), `Game.IndistinguishableWithin` transfers, and asymptotic
   `DualLPN` / `MultiDualLPN` closure.
3. **Witness-given linear parity-check refutation companion (`parityCheckDistinguisher`)**: exact
   advantage `1 / 2` and concrete finite-control (`WithinDistinguisherControl`, taking caller
   admissibility `hB`) and asymptotic (`¬ DualLPN`, frequently valid caller-supplied polytime `v`)
   refutations after `[BoyleCouteauGilboaIshaiKohlScholl2019]` Remark 8 (p. 16); unlike a full
   linear-algebraic Remark 8 theorem, these take the nonzero orthogonal vector `v` as input.
4. **Low-entropy / brute-force enumerator refutations (original library results:
   `syndromeImageFinset`, `bruteForceDistinguisher`)**: at-most-`2 ^ (t * d)` support-cardinality
   upper bound, quantitative advantage lower bound `1 - 2 ^ (t * d) / 2 ^ m`, finite-control
   refutation taking caller `WithinDistinguisherControl` witness `hB` (no general
   `2 ^ (t * d)`-time `ControlProfile` witness is proved;
   `exists_withinDistinguisherControl_bruteForce` only discharges `hB` when `2 ^ (t * d)` is
   polynomially bounded), and asymptotic refutation whenever `C.IsEfficient`,
   `PolynomiallyBounded (fun n => 2 ^ (C.blocks n * C.blockDepth n))` (the `t * d = O(log n)`
   offset-bit-length regime, so `DualLPN` is not refuted for superlogarithmic `t * d`), and
   `∃ᶠ n in Filter.atTop, C.blocks n * C.blockDepth n + 1 ≤ C.length n`.

## Main definitions

* `Cslib.Crypto.RegularCode.truncate`, `Cslib.Crypto.RegularCode.truncateDistinguisher`:
  syndrome coordinate truncation and its deterministic reduction distinguisher.
* `Cslib.Crypto.RegularCode.appendBlocks`, `Cslib.Crypto.RegularCode.appendBlocksDistinguisher`:
  block-additive code extension and its XOR-rerandomization reduction distinguisher.
* `Cslib.Crypto.RegularCode.multiSyndromeSample`, `Cslib.Crypto.RegularCode.multiUniformSample`,
  `Cslib.Crypto.RegularCode.MultiDualLPN`, `Cslib.Crypto.RegularCode.multiHybridDistinguisher`:
  `k`-sample regular dual LPN (`encList encBits`-framed) and its hybrid reduction distinguisher
  wrapping `Cslib.Crypto.sequenceTest`.
* `Cslib.Crypto.RegularCode.parityCheckDistinguisher`: linear parity-check distinguisher via
  `Cslib.BitString.listDot`.
* `Cslib.Crypto.RegularCode.syndromeImageFinset`,
  `Cslib.Crypto.RegularCode.bruteForceDistinguisher`:
  enumerated syndrome-image support set and brute-force membership distinguisher.

## Main results

* `Cslib.Crypto.RegularCode.isPPTOn_syndromeSample`: uniform strict-PPT sampling for efficient
  `RegularCode`s.
* `Cslib.Crypto.RegularCode.truncateDistinguisher_apply`,
  `Cslib.Crypto.RegularCode.isPPT_truncateDistinguisher`,
  `Cslib.Crypto.RegularCode.advantage_truncateDistinguisher_eq`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_truncate`,
  `Cslib.Crypto.RegularCode.exists_indistinguishableWithin_truncate`,
  `Cslib.Crypto.RegularCode.DualLPN.truncate`: specification, polynomial-time efficiency witness,
  exact advantage identity, finite-control lift, concrete security transfer, and asymptotic
  `DualLPN` closure under truncation.
* `Cslib.Crypto.RegularCode.appendBlocksDistinguisher_apply`,
  `Cslib.Crypto.RegularCode.isPPT_appendBlocksDistinguisher`,
  `Cslib.Crypto.RegularCode.advantage_appendBlocksDistinguisher_eq`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_appendBlocks`,
  `Cslib.Crypto.RegularCode.exists_indistinguishableWithin_appendBlocks`,
  `Cslib.Crypto.RegularCode.DualLPN.appendBlocks`: specification, polynomial-time efficiency
  witness, exact advantage identity, finite-control lift, concrete security transfer, and
  asymptotic `DualLPN` closure under appending efficient blocks.
* `Cslib.Crypto.RegularCode.isPPT_multiHybridDistinguisher`,
  `Cslib.Crypto.RegularCode.advantage_multiHybridDistinguisher_eq`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_multiHybrid`,
  `Cslib.Crypto.RegularCode.exists_indistinguishableWithin_multiDualLPN`,
  `Cslib.Crypto.RegularCode.DualLPN.multiDualLPN`: polynomial-time efficiency witness, hybrid
  advantage identity, finite-control lift, concrete `dyadicSize (k n)` transfer, and asymptotic
  `MultiDualLPN` closure.
* `Cslib.Crypto.RegularCode.parityCheckDistinguisher_apply`,
  `Cslib.Crypto.RegularCode.isPPT_parityCheckDistinguisher`,
  `Cslib.Crypto.RegularCode.advantage_parityCheckDistinguisher_eq_half`,
  `Cslib.Crypto.RegularCode.not_indistinguishableWithin_dualLPN_of_parityCheck`,
  `Cslib.Crypto.RegularCode.not_dualLPN_of_parityCheck`: specification, efficiency, exact `1 / 2`
  advantage, and witness-given finite-control and asymptotic refutations.
* `Cslib.Crypto.RegularCode.mem_support_syndromeSample_iff`,
  `Cslib.Crypto.RegularCode.mem_syndromeImageFinset_iff`,
  `Cslib.Crypto.RegularCode.mem_syndromeImageFinset_of_mem_support`,
  `Cslib.Crypto.RegularCode.card_syndromeImageFinset_le`,
  `Cslib.Crypto.RegularCode.bruteForceDistinguisher_eq_decide`,
  `Cslib.Crypto.RegularCode.isPPT_bruteForceDistinguisher`,
  `Cslib.Crypto.RegularCode.le_advantage_bruteForceDistinguisher`,
  `Cslib.Crypto.RegularCode.half_le_advantage_bruteForceDistinguisher`,
  `Cslib.Crypto.RegularCode.not_indistinguishableWithin_dualLPN_of_compression`,
  `Cslib.Crypto.RegularCode.not_dualLPN_of_compression`: support, cardinality bound,
  specification, advantage lower bounds, and low-entropy finite-control and asymptotic refutations.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §3.3 (Definition 7, Remarks 8 and 9, p. 16 of the full version `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.RegularCode

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open Cslib.ProbComp
open scoped NNReal

/-! ### PPT syndrome sampling -/

/-- For an efficient `RegularCode`, sampling a uniform regular syndrome is uniform strict PPT. -/
theorem isPPTOn_syndromeSample {C : RegularCode} (hC : C.IsEfficient) :
    IsPPTOn encUnary encBits C.syndromeSample := by
  have _ := hC.blocks
  have _ := hC.blockDepth
  have _ := hC.syndrome
  realize_ppt [RegularCode.syndromeSample]

/-! ### Syndrome truncation reduction -/

/-- Truncate each column of `C` to the first `m' n` syndrome bits. -/
@[expose] def truncate (C : RegularCode) (m' : ℕ → ℕ) : RegularCode where
  blocks := C.blocks
  blockDepth := C.blockDepth
  length := m'
  column n j x := (C.column n j x).take (m' n)

/-- Truncating to a polynomial-time length schedule preserves `RegularCode.IsEfficient`. -/
theorem IsEfficient.truncate {C : RegularCode} (hC : C.IsEfficient) {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary) :
    (C.truncate m').IsEfficient where
  blocks := hC.blocks
  blockDepth := hC.blockDepth
  length := hm'
  column := by
    have _ := hC.column
    realize_ppt [RegularCode.truncate]

private theorem take_listXor {m m' : ℕ} (hle : m' ≤ m) (words : List (List Bool)) :
    BitString.listXor m' (words.map (List.take m')) = (BitString.listXor m words).take m' := by
  apply List.ext_getElem
  · simp [BitString.length_listXor, hle]
  intro i hi₁ hi₂
  simp only [BitString.length_listXor] at hi₁
  have hbit : ∀ word : List Bool, (word.take m')[i]? = word[i]? := fun word =>
    List.getElem?_take_of_lt hi₁
  simp only [BitString.listXor, List.getElem_take, List.getElem_map, List.getElem_range,
    List.map_map, Function.comp_def, hbit]

/-- Truncating `C` to `m' n ≤ C.length n` truncates every syndrome word. -/
theorem syndrome_truncate (C : RegularCode) (m' : ℕ → ℕ) {n : ℕ} (hle : m' n ≤ C.length n)
    (offsets : List (List Bool)) :
    (C.truncate m').syndrome n offsets = (C.syndrome n offsets).take (m' n) := by
  rw [RegularCode.syndrome, RegularCode.syndrome, RegularCode.truncate, ← take_listXor hle,
    List.map_map]
  rfl

/-- Truncating `C` to `m' n ≤ C.length n` pushes forward `syndromeSample` by `List.take (m' n)`. -/
theorem eval_syndromeSample_truncate (C : RegularCode) (m' : ℕ → ℕ) {n : ℕ}
    (hle : m' n ≤ C.length n) :
    ProbComp.eval ((C.truncate m').syndromeSample n) =
      (ProbComp.eval (C.syndromeSample n)).map (List.take (m' n)) := by
  simp only [RegularCode.syndromeSample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
  refine congrArg _ (funext fun offsets => ?_)
  rw [PMF.map, PMF.pure_bind, syndrome_truncate C m' hle offsets]
  rfl

/-- Reduction distinguisher against `C` from a distinguisher against `C.truncate m'`. -/
noncomputable def truncateDistinguisher (m' : ℕ → ℕ) (adversary : Distinguisher) :
    Distinguisher :=
  fun n word => adversary n (word.take (m' n))

/-- Pointwise evaluation equation for `truncateDistinguisher`. -/
theorem truncateDistinguisher_apply (m' : ℕ → ℕ) (adversary : Distinguisher) (n : ℕ)
    (word : List Bool) :
    truncateDistinguisher m' adversary n word = adversary n (word.take (m' n)) := by
  rfl

/-- `truncateDistinguisher m' adversary` is uniform strict PPT whenever `m'` and `adversary` are.
-/
theorem isPPT_truncateDistinguisher {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (truncateDistinguisher m' adversary) := by
  have _ := hadversary.on
  realize_ppt [truncateDistinguisher]

/-- Exact `1:1` advantage identity between `C.truncate m'` and `C` via `truncateDistinguisher`
whenever `m' n ≤ C.length n`. -/
theorem advantage_truncateDistinguisher_eq (C : RegularCode) (m' : ℕ → ℕ)
    (adversary : Distinguisher) {n : ℕ} (hle : m' n ≤ C.length n) :
    Game.advantage
        (distinguishingGame (ProbComp.eval ((C.truncate m').syndromeSample n)) (adversary n))
        (distinguishingGame (BitString.uniformList ((C.truncate m').length n)) (adversary n)) =
      Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (truncateDistinguisher m' adversary n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (truncateDistinguisher m' adversary n)) := by
  have hL :
      distinguishingGame (ProbComp.eval ((C.truncate m').syndromeSample n)) (adversary n) =
        distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (truncateDistinguisher m' adversary n) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind,
      eval_syndromeSample_truncate C m' hle]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
    rfl
  have hR :
      distinguishingGame (BitString.uniformList ((C.truncate m').length n)) (adversary n) =
        distinguishingGame (BitString.uniformList (C.length n))
          (truncateDistinguisher m' adversary n) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    change (BitString.uniformList (m' n)).bind (fun w => ProbComp.eval (adversary n w)) = _
    rw [← BitString.uniformList_take hle, PMF.bind_map]
    rfl
  rw [hL, hR]

/-- Adversary-independent finite-control lift for `truncateDistinguisher`. -/
theorem exists_withinDistinguisherControl_truncate {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          (truncateDistinguisher m' adversary) := by
  have hmap : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (m' p.1))
      (encProd encUnary encBits) encBits := by
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof, -⟩ := exists_withinDistinguisherControl_map hmap
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => hprof n B adversary hB⟩

/-- Concrete finite-control `DualLPN` transfer under syndrome truncation, with
`(kGlue, sGlue, c, d)` independent of `ε` and the input indistinguishability hypothesis. -/
theorem exists_indistinguishableWithin_truncate {C : RegularCode} {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary) (hle : ∀ n, m' n ≤ C.length n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
          (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            distinguishingGame (ProbComp.eval ((C.truncate m').syndromeSample n))
              (adversary n))
          (fun adversary n =>
            distinguishingGame (BitString.uniformList ((C.truncate m').length n)) (adversary n))
          WithinDistinguisherControl
            (fun n B => ε n (prepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := exists_withinDistinguisherControl_truncate hm'
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun hconc n B adversary hB => ?_⟩
  rw [advantage_truncateDistinguisher_eq C m' adversary (hle n)]
  exact hconc n (prepareControlProfile kGlue sGlue c d B) (truncateDistinguisher m' adversary)
    (hctrl n B adversary hB)

/-- Truncating syndromes eventually to a polynomial-time prefix `m' n ≤ C.length n` preserves
`DualLPN`. -/
theorem DualLPN.truncate {C : RegularCode} (hLPN : C.DualLPN) {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary)
    (hle : ∀ᶠ n in Filter.atTop, m' n ≤ C.length n) :
    (C.truncate m').DualLPN := by
  intro adversary hadversary
  have hadv := hLPN (truncateDistinguisher m' adversary)
    (isPPT_truncateDistinguisher hm' hadversary)
  refine negligible_of_eventually_le hadv (hle.mono fun n hn => ?_)
  exact (advantage_truncateDistinguisher_eq C m' adversary hn).le

/-! ### Block-additive extension reduction -/

/-- Concatenate the blocks of `C₁` and `C₂` into a regular code of weight
`C₁.blocks n + C₂.blocks n`, block depth `C₁.blockDepth`, and length `C₁.length`. -/
@[expose] def appendBlocks (C₁ C₂ : RegularCode) : RegularCode where
  blocks n := C₁.blocks n + C₂.blocks n
  blockDepth := C₁.blockDepth
  length := C₁.length
  column n j x :=
    if j < C₁.blocks n then C₁.column n j x else C₂.column n (j - C₁.blocks n) x

/-- Extending an efficient code by another efficient code preserves `RegularCode.IsEfficient`. -/
theorem IsEfficient.appendBlocks {C₁ C₂ : RegularCode} (hC₁ : C₁.IsEfficient)
    (hC₂ : C₂.IsEfficient) :
    (C₁.appendBlocks C₂).IsEfficient where
  blocks := hC₁.blocks.unary_add' hC₂.blocks
  blockDepth := hC₁.blockDepth
  length := hC₁.length
  column := by
    have _ := hC₁.blocks
    have _ := hC₁.column
    have _ := hC₂.column
    realize_ppt [RegularCode.appendBlocks]

private theorem listXor_pair_right_listXor_of_le {m k : ℕ} (hle : m ≤ k) (u : List Bool)
    (cols : List (List Bool)) :
    BitString.listXor m [u, BitString.listXor k cols] =
      BitString.listXor m [u, BitString.listXor m cols] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [BitString.length_listXor] at hi
  simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil]
  rw [List.getElem?_map, List.getElem?_range (lt_of_lt_of_le hi hle),
    List.getElem?_map, List.getElem?_range hi]

/-- When `C₂` matches `C₁` in block depth and has syndrome length at least `C₁.length n` at `n`,
`(C₁.appendBlocks C₂)` samples the width-`C₁.length n` XOR of independent `C₁` and `C₂` regular
syndromes. -/
theorem eval_syndromeSample_appendBlocks (C₁ C₂ : RegularCode) {n : ℕ}
    (hdepth : C₂.blockDepth n = C₁.blockDepth n) (hle : C₁.length n ≤ C₂.length n) :
    ProbComp.eval ((C₁.appendBlocks C₂).syndromeSample n) =
      ProbComp.eval (do
        let y₁ ← C₁.syndromeSample n
        let y₂ ← C₂.syndromeSample n
        return BitString.listXor (C₁.length n) [y₁, y₂]) := by
  simp only [RegularCode.syndromeSample, appendBlocks, OracleComp.replicate_add,
    ProbComp.eval_bind, ProbComp.eval_pure, bind_assoc, pure_bind, hdepth]
  refine PMF.bind_congr_on_support _ _ _ fun o₁ ho₁ => ?_
  have ho₁len : o₁.length = C₁.blocks n := ((ProbComp.mem_support_replicate_iff _ _ _).mp ho₁).1
  refine congrArg (ProbComp.eval (OracleComp.replicate (C₂.blocks n)
    (BitString.sampleList (C₁.blockDepth n)))).bind (funext fun o₂ => ?_)
  congr 1
  simp only [RegularCode.syndrome]
  have hzip : ((o₁ ++ o₂).zipIdx.map fun p =>
      if p.2 < C₁.blocks n then C₁.column n p.2 p.1 else C₂.column n (p.2 - C₁.blocks n) p.1) =
      (o₁.zipIdx.map fun p => C₁.column n p.2 p.1) ++
      (o₂.zipIdx.map fun p => C₂.column n p.2 p.1) := by
    rw [List.zipIdx_append, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map, List.length_zipIdx] at hj
      have hlt : j < C₁.blocks n := by omega
      simp [List.getElem_map, List.getElem_zipIdx, hlt]
    · refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map, List.length_zipIdx] at hj
      simp [List.getElem_map, List.getElem_zipIdx, ho₁len]
  rw [hzip, BitString.listXor_append,
    ← listXor_pair_right_listXor_of_le hle _ (o₂.zipIdx.map fun p => C₂.column n p.2 p.1)]

/-- Reduction distinguisher against `C₁` from a distinguisher against `C₁.appendBlocks C₂`:
samples an independent `C₂` regular syndrome `y₂` and XORs it with the challenge at width
`word.length`. -/
noncomputable def appendBlocksDistinguisher (C₂ : RegularCode)
    (adversary : Distinguisher) : Distinguisher :=
  fun n word => do
    let y₂ ← C₂.syndromeSample n
    adversary n (BitString.listXor word.length [word, y₂])

/-- Pointwise evaluation equation for `appendBlocksDistinguisher`. -/
theorem appendBlocksDistinguisher_apply (C₂ : RegularCode) (adversary : Distinguisher)
    (n : ℕ) (word : List Bool) :
    appendBlocksDistinguisher C₂ adversary n word =
      (do
        let y₂ ← C₂.syndromeSample n
        adversary n (BitString.listXor word.length [word, y₂])) := by
  rfl

/-- `appendBlocksDistinguisher C₂ adversary` is uniform strict PPT whenever `C₂` is efficient and
`adversary` is uniform strict PPT. -/
theorem isPPT_appendBlocksDistinguisher {C₂ : RegularCode} (hC₂ : C₂.IsEfficient)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (appendBlocksDistinguisher C₂ adversary) := by
  have _ := isPPTOn_syndromeSample hC₂
  have _ := hadversary.on
  realize_ppt [appendBlocksDistinguisher]

/-- Exact `1:1` advantage identity between `C₁.appendBlocks C₂` and `C₁` via
`appendBlocksDistinguisher` whenever `C₂` matches `C₁` in block depth and has syndrome length at
least `C₁.length n`. -/
theorem advantage_appendBlocksDistinguisher_eq (C₁ C₂ : RegularCode)
    (adversary : Distinguisher) {n : ℕ}
    (hdepth : C₂.blockDepth n = C₁.blockDepth n) (hle : C₁.length n ≤ C₂.length n) :
    Game.advantage
        (distinguishingGame (ProbComp.eval ((C₁.appendBlocks C₂).syndromeSample n))
          (adversary n))
        (distinguishingGame (BitString.uniformList ((C₁.appendBlocks C₂).length n))
          (adversary n)) =
      Game.advantage
        (distinguishingGame (ProbComp.eval (C₁.syndromeSample n))
          (appendBlocksDistinguisher C₂ adversary n))
        (distinguishingGame (BitString.uniformList (C₁.length n))
          (appendBlocksDistinguisher C₂ adversary n)) := by
  refine congrArg₂ Game.advantage ?_ ?_
  · rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind,
      eval_syndromeSample_appendBlocks C₁ C₂ hdepth hle]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_bind,
      PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    obtain ⟨offsets, _, -, rfl⟩ := by
      simpa only [RegularCode.syndromeSample, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] using hw
    simp [appendBlocksDistinguisher, RegularCode.syndrome, BitString.length_listXor]
  · simp only [distinguishingGame_eq_bind, appendBlocksDistinguisher, RegularCode.appendBlocks,
      rhl_inline]
    rhl_swap right y₂ to_front
    refine (PMF.bind_const (ProbComp.eval (C₂.syndromeSample n)) _).symm.trans <|
      congrArg (PMF.bind _) (funext fun y₂ => ?_)
    exact (congrArg (PMF.bind · fun w => ProbComp.eval (adversary n w))
      (BitString.uniformList_map_listXor_length (C₁.length n) y₂).symm).trans
      (PMF.bind_map _ _ _)

/-- Adversary-independent finite-control lift for `appendBlocksDistinguisher`. -/
theorem exists_withinDistinguisherControl_appendBlocks {C₂ : RegularCode}
    (hC₂ : C₂.IsEfficient) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (appendBlocksDistinguisher C₂ adversary) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => C₂.syndromeSample p.1) :=
    (isPPTOn_syndromeSample hC₂).preprocess (ComputableInPolyTime.fst _ _)
  have hprep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (q.1.1, BitString.listXor q.1.2.length [q.1.2, q.2]))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB =>
    hwrap n B (fun p => adversary p.1 p.2) hB⟩

/-- Concrete finite-control `DualLPN` transfer under appending efficient noise blocks `C₂`, with
`(kGlue, sGlue, c, d)` independent of `ε` and the input indistinguishability hypothesis. -/
theorem exists_indistinguishableWithin_appendBlocks {C₁ C₂ : RegularCode}
    (hC₂ : C₂.IsEfficient) (hdepth : ∀ n, C₂.blockDepth n = C₁.blockDepth n)
    (hle : ∀ n, C₁.length n ≤ C₂.length n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun adversary n =>
            distinguishingGame (ProbComp.eval (C₁.syndromeSample n)) (adversary n))
          (fun adversary n =>
            distinguishingGame (BitString.uniformList (C₁.length n)) (adversary n))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            distinguishingGame (ProbComp.eval ((C₁.appendBlocks C₂).syndromeSample n))
              (adversary n))
          (fun adversary n =>
            distinguishingGame (BitString.uniformList ((C₁.appendBlocks C₂).length n))
              (adversary n))
          WithinDistinguisherControl
          (fun n B => ε n (samplePrepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ :=
    exists_withinDistinguisherControl_appendBlocks hC₂
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun hconc n B adversary hB => ?_⟩
  rw [advantage_appendBlocksDistinguisher_eq C₁ C₂ adversary (hdepth n) (hle n)]
  exact hconc n (samplePrepareControlProfile kGlue sGlue c d B)
    (appendBlocksDistinguisher C₂ adversary) (hctrl n B adversary hB)

/-- Appending independent efficient blocks of matching eventual block depth and syndrome length at
least `C₁.length n` preserves `DualLPN`. -/
theorem DualLPN.appendBlocks {C₁ C₂ : RegularCode} (hLPN : C₁.DualLPN)
    (hC₂ : C₂.IsEfficient) (hdepth : ∀ᶠ n in Filter.atTop, C₂.blockDepth n = C₁.blockDepth n)
    (hle : ∀ᶠ n in Filter.atTop, C₁.length n ≤ C₂.length n) :
    (C₁.appendBlocks C₂).DualLPN := by
  intro adversary hadversary
  have hadv := hLPN (appendBlocksDistinguisher C₂ adversary)
    (isPPT_appendBlocksDistinguisher hC₂ hadversary)
  refine negligible_of_eventually_le hadv ((hdepth.and hle).mono fun n ⟨hd, hl⟩ => ?_)
  exact (advantage_appendBlocksDistinguisher_eq C₁ C₂ adversary hd hl).le

/-! ### Multi-sample direct-sum hybrid reduction -/

/-- `k n` independent regular syndromes encoded as a bit-string list. -/
@[expose] noncomputable def multiSyndromeSample (C : RegularCode) (k : ℕ → ℕ)
    (n : ℕ) : ProbComp (List Bool) :=
  encList encBits <$> OracleComp.replicate (k n) (C.syndromeSample n)

/-- `k n` independent uniform words of length `m n`, encoded as a bit-string list. Note that this
ideal baseline distribution depends only on `(m, k)` and not on `RegularCode`. -/
@[expose] noncomputable def multiUniformSample (m k : ℕ → ℕ) (n : ℕ) :
    ProbComp (List Bool) :=
  encList encBits <$> OracleComp.replicate (k n) (BitString.sampleList (m n))

/-- Multi-sample regular dual LPN across `k n` independent syndrome samples of `C`, framed as a
single `encList encBits`-encoded challenge list against `multiUniformSample C.length k` for uniform
strict-PPT distinguishers (`ComputationallyIndistinguishable`). -/
@[expose] def MultiDualLPN (C : RegularCode) (k : ℕ → ℕ) : Prop :=
  ComputationallyIndistinguishable
    (fun n => ProbComp.eval (C.multiSyndromeSample k n))
    (fun n => ProbComp.eval (multiUniformSample C.length k n))

/-- Single-sample hybrid distinguisher for the `k n`-sample direct-sum reduction wrapping
`Cslib.Crypto.sequenceTest`. -/
noncomputable def multiHybridDistinguisher (C : RegularCode) (k : ℕ → ℕ)
    (adversary : Distinguisher) : Distinguisher :=
  fun n challenge =>
    sequenceTest (BitString.sampleList (C.length n)) (C.syndromeSample n) (k n)
      (fun xs => adversary n (encList encBits xs)) challenge

/-- `multiHybridDistinguisher C k adversary` is uniform strict PPT whenever `C` is efficient and
`k` and `adversary` are polynomial-time / uniform strict PPT. -/
theorem isPPT_multiHybridDistinguisher {C : RegularCode} {k : ℕ → ℕ}
    (hC : C.IsEfficient) (hk : ComputableInPolyTime k encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (multiHybridDistinguisher C k adversary) := by
  have _ := hC.length
  have _ := isPPTOn_syndromeSample hC
  have _ := hadversary.on
  realize_ppt [multiHybridDistinguisher]

/-- Exact `dyadicSize (k n)` advantage equation for the `k n`-sample direct-sum hybrid
reduction `multiHybridDistinguisher`, delegated to `Cslib.Crypto.sequenceTest_advantage`
(holding uniformly for all `k n`, including `k n = 0`). -/
theorem advantage_multiHybridDistinguisher_eq (C : RegularCode) (k : ℕ → ℕ)
    (adversary : Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (ProbComp.eval (C.multiSyndromeSample k n)) (adversary n))
        (distinguishingGame (ProbComp.eval (multiUniformSample C.length k n)) (adversary n)) =
      (dyadicSize (k n) : ℝ≥0) *
        Game.advantage
          (distinguishingGame (ProbComp.eval (C.syndromeSample n))
            (multiHybridDistinguisher C k adversary n))
          (distinguishingGame (BitString.uniformList (C.length n))
            (multiHybridDistinguisher C k adversary n)) := by
  have hseq := sequenceTest_advantage (BitString.sampleList (C.length n)) (C.syndromeSample n)
    (k n) (fun xs => adversary n (encList encBits xs))
  simp only [Experiment.advantage, distinguishingGame_eq_bind, multiSyndromeSample,
    multiUniformSample, multiHybridDistinguisher, ProbComp.eval_map, ProbComp.eval_bind,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, BitString.eval_sampleList] at hseq ⊢
  exact hseq

/-- Adversary-independent finite-control lift for `multiHybridDistinguisher` via
`Cslib.Crypto.exists_oneCallWrapper_controlTime` and `Cslib.Crypto.oneCallControlProfile`. -/
theorem exists_withinDistinguisherControl_multiHybrid {C : RegularCode} {k : ℕ → ℕ}
    (hC : C.IsEfficient) (hk : ComputableInPolyTime k encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (multiHybridDistinguisher C k adversary) := by
  let samp : ℕ × List Bool → ProbComp (ℕ × List (List Bool)) := fun p => do
    let split ← ProbComp.sampleDyadicIndex (k p.1)
    if split < k p.1 then
      let front ← OracleComp.replicate split (BitString.sampleList (C.length p.1))
      let back ← OracleComp.replicate (k p.1 - split - 1) (C.syndromeSample p.1)
      return (split, front ++ p.2 :: back)
    else
      return (split, [])
  let prep : (ℕ × List Bool) × (ℕ × List (List Bool)) → ℕ × List Bool :=
    fun ⟨p, _, rows⟩ => (p.1, encList encBits rows)
  let post : ((ℕ × List Bool) × (ℕ × List (List Bool))) × Bool → Bool :=
    fun ⟨⟨p, split, _⟩, accept⟩ => if split < k p.1 then accept else false
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encUnary (encList encBits)) samp := by
    have _ := hC.length
    have _ := isPPTOn_syndromeSample hC
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encProd encUnary (encList encBits)))
      (encProd encUnary encBits) := by
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) (encProd encUnary (encList encBits))) encBool)
      encBool := by
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_oneCallWrapper_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => (hwrap n B adversary hB).congr ?_⟩
  rintro ⟨m, challenge⟩
  simp only [samp, prep, post, multiHybridDistinguisher, sequenceTest, spliceTest,
    ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun split => ?_)
  by_cases hlt : split < k m
  · simp only [hlt, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    refine congrArg _ (funext fun front => congrArg _ (funext fun back => ?_))
    simp only [PMF.bind_pure]
  · simp [hlt, ProbComp.eval_pure, PMF.bind_const]

/-- Concrete finite-control multi-sample `DualLPN` bound from single-sample
`WithinDistinguisherControl` security, with `(kGlue, sGlue, c, d)` independent of `ε` and the
input indistinguishability hypothesis.
-/
theorem exists_indistinguishableWithin_multiDualLPN {C : RegularCode} {k : ℕ → ℕ}
    (hC : C.IsEfficient) (hk : ComputableInPolyTime k encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
          (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun adversary n => distinguishingGame (ProbComp.eval (C.multiSyndromeSample k n))
            (adversary n))
          (fun adversary n => distinguishingGame (ProbComp.eval (multiUniformSample C.length k n))
            (adversary n))
          WithinDistinguisherControl
          (fun n B => (dyadicSize (k n) : ℝ≥0) *
            ε n (oneCallControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := exists_withinDistinguisherControl_multiHybrid hC hk
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun hconc n B adversary hB => ?_⟩
  rw [advantage_multiHybridDistinguisher_eq C k adversary n]
  exact mul_le_mul_of_nonneg_left
    (hconc n (oneCallControlProfile kGlue sGlue c d B)
      (multiHybridDistinguisher C k adversary) (hctrl n B adversary hB)) zero_le

/-- Asymptotic `k n`-sample `MultiDualLPN` security for any efficient `DualLPN` code and
polynomial-time sample count `k`. -/
theorem DualLPN.multiDualLPN {C : RegularCode} (hLPN : C.DualLPN) (hC : C.IsEfficient)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary) :
    C.MultiDualLPN k := by
  have _ := hC.length
  have h1 := isPPTOn_syndromeSample hC
  have h2 : IsPPTOn encUnary encBits (fun n => BitString.sampleList (C.length n)) := by
    realize_ppt
  have hp : IsPPTOn (encProd encUnary (encList encBits)) encBits
      (fun p : ℕ × List (List Bool) => pure (encList encBits p.2)) := by
    realize_ppt
  have hLPN' : ComputationallyIndistinguishable (fun n => ProbComp.eval (C.syndromeSample n))
      (fun n => ProbComp.eval (BitString.sampleList (C.length n))) := by
    simpa only [RegularCode.DualLPN, BitString.eval_sampleList] using hLPN
  simpa only [MultiDualLPN, multiSyndromeSample, multiUniformSample, map_eq_bind_pure_comp] using
    ComputationallyIndistinguishable.replicate_bind h1 h2 hLPN' hk hp

/-! ### Support characterization and parity-check (deficient-rank) attack companion -/

/-- Exact support characterization of `C.syndromeSample n`. -/
theorem mem_support_syndromeSample_iff (C : RegularCode) (n : ℕ) (word : List Bool) :
    word ∈ (ProbComp.eval (C.syndromeSample n)).support ↔
      ∃ offsets : List (List Bool),
        offsets.length = C.blocks n ∧ (∀ x ∈ offsets, x.length = C.blockDepth n) ∧
          C.syndrome n offsets = word := by
  simp only [RegularCode.syndromeSample, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨offsets, ho, rfl⟩
    obtain ⟨hlen, hwords⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp ho
    exact ⟨offsets, hlen, fun x hx =>
      BitString.length_of_mem_support_uniformList (by
        simpa only [BitString.eval_sampleList] using hwords x hx), rfl⟩
  · rintro ⟨offsets, hlen, hwords, rfl⟩
    refine ⟨offsets, (ProbComp.mem_support_replicate_iff _ _ _).mpr ⟨hlen, fun x hx => ?_⟩, rfl⟩
    simpa only [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] using hwords x hx

private theorem listDot_listXor_eq_false {m : ℕ} {v : List Bool} {cols : List (List Bool)}
    (hv_len : v.length ≤ m) (hcols : ∀ c ∈ cols, BitString.listDot v c = false) :
    BitString.listDot v (BitString.listXor m cols) = false := by
  have hxor : BitString.listXor m cols =
      List.ofFn (∑ k : Fin cols.length, BitString.ofList m cols[k.val]) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := cols)]
    exact BitString.listXor_eq_ofFn_sum m (fun k : Fin cols.length => cols[k.val])
  rw [hxor, BitString.listDot_eq_sum_getD]
  have hterm (i : Fin v.length) :
      v.getD i.val false *
        (List.ofFn (∑ k : Fin cols.length, BitString.ofList m cols[k.val])).getD i.val false =
      ∑ k : Fin cols.length, v.getD i.val false * cols[k.val].getD i.val false := by
    have him : i.val < m := lt_of_lt_of_le i.isLt hv_len
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, him, ↓reduceDIte, Option.getD_some,
      Finset.sum_apply, BitString.ofList, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← BitString.listDot_eq_sum_getD v cols[k.val], hcols _ (List.getElem_mem k.isLt)]
  rfl

private theorem listDot_ofFn_left {m : ℕ} (u : BitString m) (v : List Bool) :
    BitString.listDot (List.ofFn u) v = ∑ i : Fin m, u i * v.getD i.val false := by
  induction m generalizing v with
  | zero => simp [Bool.zero_eq_false]
  | succ m ih =>
    cases v with
    | nil => simp [← Bool.zero_eq_false]
    | cons b v => simp [List.ofFn_succ, Fin.sum_univ_succ, ih (fun i => u i.succ) v]

private theorem map_listDot_uniformList {m : ℕ} {v : List Bool} (hv_ne : true ∈ v.take m) :
    (BitString.uniformList m).map (BitString.listDot v) = PMF.uniformOfFintype Bool := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun i => v.getD i.val false = true
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv_ne
    rw [List.length_take] at hi
    have him : i < m := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hivl : i < v.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    refine ⟨⟨i, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hivl] using hiv
  have hfun : (BitString.listDot v ∘ List.ofFn : BitString m → Bool) = fun u => ∑ i ∈ s, u i := by
    funext u
    have hcomm : BitString.listDot v (List.ofFn u) = BitString.listDot (List.ofFn u) v := by
      have h (a b : List Bool) : BitString.listDot a b = BitString.listDot b a := by
        induction a generalizing b with
        | nil => simp
        | cons x a ih => cases b with | nil => simp | cons y b => simp [ih b, mul_comm]
      exact h _ _
    rw [Function.comp_apply, hcomm, listDot_ofFn_left]
    have hcongr : ∑ i : Fin m, u i * v.getD i.val false = ∑ i : Fin m, if i ∈ s then u i else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases his : i ∈ s
        · have hvt : v.getD i.val false = true := (Finset.mem_filter.mp his).2
          rw [hvt]
          simp [his, Bool.mul_eq_and]
        · have hvf : v.getD i.val false = false :=
            Bool.eq_false_iff.mpr fun ht => his (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          rw [hvf]
          simp [his, Bool.mul_eq_and, Bool.zero_eq_false]
    rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]
  simpa only [BitString.uniformList, PMF.map_comp, hfun] using
    PMF.uniformOfFintype_map_sum (ι := Fin m) (G := Bool) s hs

/-- Linear parity-check distinguisher testing whether `⟨v n, word⟩ ≡ 0 (mod 2)`
(witness-given distinguisher after `[BoyleCouteauGilboaIshaiKohlScholl2019]`, Remark 8, p. 16 of
the full version `hal-03373123v1`). -/
def parityCheckDistinguisher (v : ℕ → List Bool) : Distinguisher :=
  fun n word => pure !(BitString.listDot (v n) word)

/-- Pointwise evaluation equation for `parityCheckDistinguisher`. -/
theorem parityCheckDistinguisher_apply (v : ℕ → List Bool) (n : ℕ) (word : List Bool) :
    parityCheckDistinguisher v n word = pure !(BitString.listDot (v n) word) := by
  rfl

/-- `parityCheckDistinguisher v` is uniform strict PPT whenever `v` is computable in polynomial
time. -/
theorem isPPT_parityCheckDistinguisher {v : ℕ → List Bool}
    (hv : ComputableInPolyTime v encUnary encBits) :
    IsPPT encBool (parityCheckDistinguisher v) := by
  realize_ppt [parityCheckDistinguisher]

/-- Every polynomial-time parity-check distinguisher runs within a polynomially bounded
`ControlProfile` under `WithinDistinguisherControl`. -/
theorem exists_withinDistinguisherControl_parityCheck {v : ℕ → List Bool}
    (hv : ComputableInPolyTime v encUnary encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (parityCheckDistinguisher v) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_parityCheckDistinguisher hv).on

/-- At any security parameter `n` where `v n` has length `≤ C.length n`, contains `true`, and is
orthogonal to every valid column of `C`, `parityCheckDistinguisher v` achieves exact advantage
`1 / 2`. -/
theorem advantage_parityCheckDistinguisher_eq_half (C : RegularCode) (v : ℕ → List Bool) (n : ℕ)
    (hv_len : (v n).length ≤ C.length n) (hv_ne : true ∈ v n)
    (hv_orth : ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
      BitString.listDot (v n) (C.column n j x) = false) :
    Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n)) (parityCheckDistinguisher v n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (parityCheckDistinguisher v n)) = 1 / 2 := by
  have hreal :
      distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (parityCheckDistinguisher v n) = PMF.pure true := by
    rw [distinguishingGame_eq_bind]
    have hconst : ∀ w ∈ (ProbComp.eval (C.syndromeSample n)).support,
        ProbComp.eval (parityCheckDistinguisher v n w) = PMF.pure true := by
      intro w hw
      obtain ⟨offsets, hlen, hwords, rfl⟩ := (mem_support_syndromeSample_iff C n w).mp hw
      have hcols : ∀ c ∈ offsets.zipIdx.map (fun p => C.column n p.2 p.1),
          BitString.listDot (v n) c = false := by
        rintro c hc
        rcases List.mem_map.mp hc with ⟨⟨x, j⟩, hmem, rfl⟩
        obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hidx hget
        have hlt : j < C.blocks n := by simpa [hlen] using hidx
        exact hv_orth j hlt x (hwords x (hget ▸ List.getElem_mem hidx))
      simp [parityCheckDistinguisher, RegularCode.syndrome,
        listDot_listXor_eq_false hv_len hcols]
    exact (PMF.bind_congr_on_support _ _ _ hconst).trans (PMF.bind_const _ _)
  have hunif :
      distinguishingGame (BitString.uniformList (C.length n))
          (parityCheckDistinguisher v n) = PMF.uniformOfFintype Bool := by
    rw [distinguishingGame_eq_bind]
    have hne_take : true ∈ (v n).take (C.length n) := by
      rwa [List.take_of_length_le hv_len]
    calc
      (BitString.uniformList (C.length n)).bind
          (fun w => ProbComp.eval (parityCheckDistinguisher v n w)) =
          ((BitString.uniformList (C.length n)).map (BitString.listDot (v n))).map Bool.not := by
          simp [parityCheckDistinguisher, PMF.map, Function.comp_def]
      _ = PMF.uniformOfFintype Bool := by
          rw [map_listDot_uniformList hne_take]
          exact PMF.uniformOfFintype_map_equiv (Function.Involutive.toPerm _ Bool.not_not)
  rw [hreal, hunif]
  apply NNReal.eq
  rw [Game.coe_advantage_pure_true_left]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  norm_num

/-- Witness-given finite-control refutation from a caller-supplied parity-check vector `v` valid at
`n`: no `Game.IndistinguishableWithin` bound with `ε n B < 1 / 2` can hold under any
`ControlProfile` admitting `parityCheckDistinguisher v` across all `(n', word)`
(`WithinDistinguisherControl`, which quantifies a single machine independently of its `n`
parameter). -/
theorem not_indistinguishableWithin_dualLPN_of_parityCheck {C : RegularCode}
    {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ} {B : ControlProfile} {v : ℕ → List Bool}
    (hv_len : (v n).length ≤ C.length n) (hv_ne : true ∈ v n)
    (hv_orth : ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
      BitString.listDot (v n) (C.column n j x) = false)
    (hB : WithinDistinguisherControl n B (parityCheckDistinguisher v))
    (hε : ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
      WithinDistinguisherControl ε := by
  refine Game.IndistinguishableWithin.not_of_lt n B (parityCheckDistinguisher v) hB ?_
  rwa [advantage_parityCheckDistinguisher_eq_half C v n hv_len hv_ne hv_orth]

/-- Witness-given asymptotic `¬ C.DualLPN` refutation step (after
`[BoyleCouteauGilboaIshaiKohlScholl2019]`, Remark 8, p. 16 of the full version `hal-03373123v1`)
whenever a caller-supplied polynomial-time parity-check vector `v` infinitely often has length
`≤ C.length n`, contains `true`, and is orthogonal to every valid column of `C`. -/
theorem not_dualLPN_of_parityCheck {C : RegularCode} {v : ℕ → List Bool}
    (hv : ComputableInPolyTime v encUnary encBits)
    (hf : ∃ᶠ n in Filter.atTop,
      (v n).length ≤ C.length n ∧ true ∈ v n ∧
        ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
          BitString.listDot (v n) (C.column n j x) = false) :
    ¬ C.DualLPN := by
  intro hLPN
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_
    (hLPN (parityCheckDistinguisher v) (isPPT_parityCheckDistinguisher hv))
  exact hf.mono fun n ⟨hv_len, hv_ne, hv_orth⟩ =>
    (advantage_parityCheckDistinguisher_eq_half C v n hv_len hv_ne hv_orth).symm.le

/-! ### Syndrome-image cardinality bound and brute-force enumerator -/

/-- Finite set of all syndromes of `C` at security parameter `n`, enumerated from flat `(t * d)`-bit
offset words. -/
def syndromeImageFinset (C : RegularCode) (n : ℕ) : Finset (List Bool) :=
  ((BitString.enumList (C.blocks n * C.blockDepth n)).map fun flat =>
    C.syndrome n (BitString.listRows (C.blocks n) (C.blockDepth n) flat)).toFinset

/-- Exact membership specification for `syndromeImageFinset C n` in terms of valid regular
offset lists. -/
theorem mem_syndromeImageFinset_iff {C : RegularCode} {n : ℕ} {word : List Bool} :
    word ∈ syndromeImageFinset C n ↔
      ∃ offsets : List (List Bool),
        offsets.length = C.blocks n ∧ (∀ x ∈ offsets, x.length = C.blockDepth n) ∧
          C.syndrome n offsets = word := by
  simp only [syndromeImageFinset, List.mem_toFinset, List.mem_map, BitString.mem_enumList]
  constructor
  · rintro ⟨flat, hflat, rfl⟩
    exact ⟨BitString.listRows (C.blocks n) (C.blockDepth n) flat, BitString.length_listRows _ _ _,
      fun _ hx => BitString.length_of_mem_listRows hx, rfl⟩
  · rintro ⟨offsets, hlen, hwords, rfl⟩
    refine ⟨offsets.flatten, ?_, ?_⟩
    · rw [List.length_flatten, List.map_congr_left hwords, List.map_const', List.sum_replicate,
        smul_eq_mul, hlen]
    · rw [← hlen, BitString.listRows_flatten offsets hwords]

/-- Every syndrome in the support of `C.syndromeSample n` belongs to `syndromeImageFinset C n`. -/
theorem mem_syndromeImageFinset_of_mem_support {C : RegularCode} {n : ℕ} {word : List Bool}
    (hw : word ∈ (ProbComp.eval (C.syndromeSample n)).support) :
    word ∈ syndromeImageFinset C n :=
  mem_syndromeImageFinset_iff.mpr ((mem_support_syndromeSample_iff C n word).mp hw)

/-- **Syndrome-image cardinality bound**: at most `2 ^ (C.blocks n * C.blockDepth n)` syndromes can
be produced by `C.syndromeSample n`. -/
theorem card_syndromeImageFinset_le (C : RegularCode) (n : ℕ) :
    (syndromeImageFinset C n).card ≤ 2 ^ (C.blocks n * C.blockDepth n) := by
  rw [syndromeImageFinset]
  exact (List.toFinset_card_le _).trans (by simp [BitString.length_enumList])

/-- Brute-force enumerator distinguisher testing whether `word` lies in the syndrome image of `C`
at security parameter `n` (size at most `2 ^ (t * d)`). -/
def bruteForceDistinguisher (C : RegularCode) : Distinguisher :=
  fun n word =>
    pure ((BitString.enumList (C.blocks n * C.blockDepth n)).any fun flat =>
      C.syndrome n (BitString.listRows (C.blocks n) (C.blockDepth n) flat) == word)

/-- `bruteForceDistinguisher C n word` decides membership in `syndromeImageFinset C n`. -/
theorem bruteForceDistinguisher_eq_decide (C : RegularCode) (n : ℕ) (word : List Bool) :
    bruteForceDistinguisher C n word = pure (decide (word ∈ syndromeImageFinset C n)) := by
  dsimp only [bruteForceDistinguisher]
  apply congrArg (pure : Bool → ProbComp Bool)
  apply Bool.eq_iff_iff.mpr
  simp only [syndromeImageFinset, List.mem_toFinset, List.mem_map, List.any_eq_true, beq_iff_eq,
    decide_eq_true_eq]

/-- `bruteForceDistinguisher C` is uniform strict PPT whenever `C.IsEfficient` holds and
`2 ^ (C.blocks n * C.blockDepth n)` is polynomially bounded in `n`. -/
theorem isPPT_bruteForceDistinguisher {C : RegularCode} (hC : C.IsEfficient)
    (hpoly : PolynomiallyBounded fun n => 2 ^ (C.blocks n * C.blockDepth n)) :
    IsPPT encBool (bruteForceDistinguisher C) := by
  have _ := hC.blocks
  have _ := hC.blockDepth
  have _ := hC.syndrome
  have hcount : ComputableInPolyTime (fun p : ℕ × List Bool => C.blocks p.1 * C.blockDepth p.1)
      (encProd encUnary encBits) encUnary := by
    fun_prop
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  have hbudget : PolyBounded (fun p : ℕ × List Bool => (encProd encUnary encBits p).length)
      (fun p : ℕ × List Bool => 2 ^ (C.blocks p.1 * C.blockDepth p.1)) := by
    refine PolyBounded.of_forall_le c d fun p => (hcd p.1).trans ?_
    have hlen_le : p.1 ≤ (encProd encUnary encBits p).length := by
      have : (encUnary p.1).length ≤ (encProd encUnary encBits p).length := by
        enc_len
      simpa using this
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hlen_le) d)
  have henum : ComputableInPolyTime
      (fun p : ℕ × List Bool => BitString.enumList (C.blocks p.1 * C.blockDepth p.1))
      (encProd encUnary encBits) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hcount hbudget
  have hrows : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        BitString.listRows (C.blocks q.1.1) (C.blockDepth q.1.1) q.2)
      (encProd (encProd encUnary encBits) encBits) (encList encBits) := by
    fun_prop
  have hany : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (BitString.enumList (C.blocks p.1 * C.blockDepth p.1)).any fun flat =>
          C.syndrome p.1 (BitString.listRows (C.blocks p.1) (C.blockDepth p.1) flat) == p.2)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.anyWithInput henum (by realize_ppt)
  realize_ppt [bruteForceDistinguisher]

/-- Every polynomial-time brute-force enumerator runs within a polynomially bounded
`ControlProfile` under `WithinDistinguisherControl`. -/
theorem exists_withinDistinguisherControl_bruteForce {C : RegularCode} (hC : C.IsEfficient)
    (hpoly : PolynomiallyBounded fun n => 2 ^ (C.blocks n * C.blockDepth n)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (bruteForceDistinguisher C) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_bruteForceDistinguisher hC hpoly).on

/-- **Quantitative low-entropy lower bound**: at every security parameter `n`,
`bruteForceDistinguisher C` distinguishes `C.syndromeSample n` from uniform `C.length n`-bit
words with advantage at least `1 - 2 ^ (C.blocks n * C.blockDepth n) / 2 ^ (C.length n)`. -/
theorem le_advantage_bruteForceDistinguisher (C : RegularCode) (n : ℕ) :
    (1 : ℝ≥0) - ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) ≤
      Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n)) (bruteForceDistinguisher C n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (bruteForceDistinguisher C n)) := by
  have hreal :
      distinguishingGame (ProbComp.eval (C.syndromeSample n)) (bruteForceDistinguisher C n) =
        PMF.pure true := by
    rw [distinguishingGame_eq_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun w hw => ?_).trans (PMF.bind_const _ _)
    simp [bruteForceDistinguisher_eq_decide, mem_syndromeImageFinset_of_mem_support hw]
  have hunif :
      Game.succProbability
          (distinguishingGame (BitString.uniformList (C.length n))
            (bruteForceDistinguisher C n)) ≤
        ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) := by
    rw [Game.succProbability_le_iff_apply_true_le, ENNReal.coe_div (by positivity),
      distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    simp only [bruteForceDistinguisher_eq_decide, ProbComp.eval_pure]
    rw [Probability.PMF.bind_pure_decide_apply_true]
    have hset : {w | w ∈ syndromeImageFinset C n} = (syndromeImageFinset C n : Set (List Bool)) :=
      rfl
    rw [hset]
    calc
      (BitString.uniformList (C.length n)).toOuterMeasure (syndromeImageFinset C n) ≤
          ((syndromeImageFinset C n).card : ENNReal) * ((1 : ENNReal) / 2 ^ (C.length n)) :=
        BitString.toOuterMeasure_uniformList_finset_le _ _
      _ ≤ ((2 : ENNReal) ^ (C.blocks n * C.blockDepth n)) * ((1 : ENNReal) / 2 ^ (C.length n)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_syndromeImageFinset_le C n) (by simp)
      _ = ((2 : ENNReal) ^ (C.blocks n * C.blockDepth n)) / ((2 : ENNReal) ^ (C.length n)) := by
        rw [mul_one_div]
      _ = _ := by simp only [ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact Game.tsub_le_advantage_of_le (by simp [hreal, Game.succProbability]) hunif

/-- Whenever `C.blocks n * C.blockDepth n + 1 ≤ C.length n`, `bruteForceDistinguisher C` achieves
advantage at least `1 / 2` against `C`. -/
theorem half_le_advantage_bruteForceDistinguisher (C : RegularCode) {n : ℕ}
    (hgap : C.blocks n * C.blockDepth n + 1 ≤ C.length n) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n)) (bruteForceDistinguisher C n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (bruteForceDistinguisher C n)) := by
  have hratio : ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) ≤
      1 / 2 := by
    have hpow : (2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n) * 2 ≤ (2 : ℝ≥0) ^ (C.length n) := by
      have hnat : 2 ^ (C.blocks n * C.blockDepth n) * 2 ≤ 2 ^ (C.length n) := by
        simpa [pow_succ] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgap
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using hpow
  have hsub : (1 / 2 : ℝ≥0) ≤
      1 - ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) := by
    have : (1 / 2 : ℝ≥0) = 1 - (1 / 2 : ℝ≥0) := by
      apply NNReal.coe_injective
      norm_num
    rw [this]
    exact tsub_le_tsub_left hratio 1
  exact hsub.trans (le_advantage_bruteForceDistinguisher C n)

/-- Witness-given finite-control low-entropy refutation: no `Game.IndistinguishableWithin` bound
with `ε n B < 1 - 2 ^ (t * d) / 2 ^ m` can hold under any `ControlProfile` admitting
`bruteForceDistinguisher C` across all `(n', word)` (`WithinDistinguisherControl`, taking caller
witness `hB`, with no general `2 ^ (t * d)`-time `ControlProfile` witness proved; see
`exists_withinDistinguisherControl_bruteForce` in the `t * d = O(log n)` regime where
`2 ^ (t * d)` is polynomially bounded). -/
theorem not_indistinguishableWithin_dualLPN_of_compression {C : RegularCode}
    {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ} {B : ControlProfile}
    (hB : WithinDistinguisherControl n B (bruteForceDistinguisher C))
    (hε : ε n B <
      1 - ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n))) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
      WithinDistinguisherControl ε :=
  Game.IndistinguishableWithin.not_of_lt n B (bruteForceDistinguisher C) hB
    (lt_of_lt_of_le hε (le_advantage_bruteForceDistinguisher C n))

/-- Asymptotic `¬ C.DualLPN` refutation when `C` is efficient, `2 ^ (C.blocks n * C.blockDepth n)`
is polynomially bounded in `n`, and the code infinitely often stretches `t * d` offset bits into
strictly longer syndromes (`t * d + 1 ≤ m`). -/
theorem not_dualLPN_of_compression {C : RegularCode} (hC : C.IsEfficient)
    (hpoly : PolynomiallyBounded fun n => 2 ^ (C.blocks n * C.blockDepth n))
    (hgap : ∃ᶠ n in Filter.atTop, C.blocks n * C.blockDepth n + 1 ≤ C.length n) :
    ¬ C.DualLPN := by
  intro hLPN
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_
    (hLPN (bruteForceDistinguisher C) (isPPT_bruteForceDistinguisher hC hpoly))
  exact hgap.mono fun n hn => half_le_advantage_bruteForceDistinguisher C hn

end Cslib.Crypto.RegularCode
