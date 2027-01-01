/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition.Concrete
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security for randomized prefix-free PRF precomposition

This module provides concrete resource-indexed (`Game.IndistinguishableWithin`) conditional
reduction steps and concrete collision/extension breaks for randomized prefix-free precomposition
([BonehShoup2023], Section 6.7, Theorem 6.9).

For positive security, `randomizedPrecomposition_indistinguishableWithin_of_reduction_within` and
`randomizedBlockPrecomposition_indistinguishableWithin_of_reduction_within` are conditional
algebraic reduction steps parameterized by admissibility hypotheses (`hmapB`, `hmapC`) on
`guardedReduction` and `guardedConflictDistinguisher`, and carry no encoded TM/Word-RAM running-time
or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`). Instantiating `WithinPfx` with
pure `Game.WithinQueries` inherits the `2`-query Shannon key-length barrier on `prfRealGameOn`
(`Cslib.Crypto.PRF.advantage_prfOnTwoQueryKeyEnumDist_ge` in
`CslibFrontier/Crypto/Computational/PseudorandomFunction/TwoQueryCollapse.lean`).
The explicit fixed-level Theorem 6.9 eq. (6.22) bound (`advantage_randomizedPrecomposition_le`) and
uniform strict oracle-PPT endpoints (`randomizedPrecomposition_indistinguishable`,
`randomizedBlockPrecomposition_indistinguishable`) live in `RandomizedPrefixFree.lean`. Negative
breaks use `twoQueryRelationDistinguisher` over arbitrary `{Within}`.

## Main results

* `Cslib.Crypto.PRF.randomizedPrecomposition_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.PRF.randomizedBlockPrecomposition_indistinguishableWithin_of_reduction_within`:
  conditional concrete `Game.IndistinguishableWithin` transfer steps with explicit
  `2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n` loss over arbitrary `{Within}`,
  charged explicitly to `guardedReduction` and `guardedConflictDistinguisher`.
* `Cslib.Crypto.PRF.not_randomizedPrecomposition_indistinguishableWithin_of_extension`,
  `Cslib.Crypto.PRF.not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb`:
  concrete `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹` extension and `p - ((2 : ℝ≥0) ^ outLen n)⁻¹`
  seed-collision breaks (including zero-randomness or small-seed collisions) refuting
  `Game.IndistinguishableWithin` over any `{Within}` containing `twoQueryRelationDistinguisher`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.7, Theorem 6.9, printed pp. 237–238, equation (6.22).
-/

public section

namespace Cslib.Crypto.PRF

open Probability Cslib.Crypto
open scoped ENNReal NNReal

/-! ### Conditional `{Within}` reduction steps -/

/-- Conditional algebraic reduction step for randomized prefix-free precomposition
(`randomizedPrecompositionRealGame` vs `prfIdealGameOn`), parameterized by `hmapB` and `hmapC` over
`{WithinSrc}` and `{WithinPfx}` on `guardedReduction` and `guardedConflictDistinguisher` (toward
[BonehShoup2023], v0.6, Section 6.7, Theorem 6.9, printed pp. 237–238, eq. (6.22)). This helper is
not the cited Theorem 6.9 endpoint and carries no encoded TM/Word-RAM running-time or `#5285`
description-size certificate (`#4088`, `#5285`, `#5293`); instantiating `{WithinSrc}`/`{WithinPfx}`
with unbounded-description computational classes does not resolve asymptotic satisfiability. -/
theorem randomizedPrecomposition_indistinguishableWithin_of_reduction_within
    {Resource TargetResource : Type*}
    {WithinSrc : ℕ → Resource → OracleDistinguisher → Prop}
    {WithinPfx : ℕ → TargetResource → OracleDistinguisher → Prop}
    {mapRes : ℕ → Resource → TargetResource} {qBound : ℕ → Resource → ℕ}
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    {δ : ℕ → TargetResource → ℝ≥0}
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε n : ℝ≥0∞))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length ≤ outLen k.length)
    (hQuery : ∀ n r A, WithinSrc n r A → (A n []).IsQueryBounded (qBound n r))
    (hmapB : ∀ n r A, WithinSrc n r A →
      WithinPfx n (mapRes n r) (guardedReduction seed valid encode outLen A))
    (hmapC : ∀ n r A, WithinSrc n r A →
      WithinPfx n (mapRes n r) (guardedConflictDistinguisher seed valid encode outLen A))
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) WithinPfx δ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinSrc (fun n r => 2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n) := by
  intro n r A hw
  have hadv := advantage_randomizedPrecomposition_le (F := F) (outLen := outLen) (ε n)
    (hrpf n) (htarget n)
    (fun k q hk hq => by simpa only [← hk] using hwidth k q (by simpa only [← hk] using hq))
    (hQuery n r A hw)
  have hB_le := hPfx n (mapRes n r) _ (hmapB n r A hw)
  have hC_le := hPfx n (mapRes n r) _ (hmapC n r A hw)
  calc Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
        (ProbComp.eval (prfIdealGameOn valid outLen A n))
      ≤ Game.advantage
            (ProbComp.eval (prfRealGameOn targetValid F
              (guardedReduction seed valid encode outLen A) n))
            (ProbComp.eval (prfIdealGameOn targetValid outLen
              (guardedReduction seed valid encode outLen A) n)) +
          Game.advantage
            (ProbComp.eval (prfRealGameOn targetValid F
              (guardedConflictDistinguisher seed valid encode outLen A) n))
            (ProbComp.eval (prfIdealGameOn targetValid outLen
              (guardedConflictDistinguisher seed valid encode outLen A) n)) +
          ((qBound n r).choose 2 : ℝ≥0) * ε n := hadv
    _ ≤ δ n (mapRes n r) + δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n :=
        add_le_add (add_le_add hB_le hC_le) le_rfl
    _ = 2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n := by ring

/-- Conditional algebraic reduction step for bounded-block randomized prefix-free precomposition,
parameterized by `hmapB` and `hmapC` over `{WithinSrc}` and `{WithinPfx}` on `guardedReduction`
and `guardedConflictDistinguisher` (toward [BonehShoup2023], v0.6, Section 6.7, Theorem 6.9). This
helper is not the cited Theorem 6.9 endpoint and carries no encoded TM/Word-RAM running-time or
`#5285` description-size certificate (`#4088`, `#5285`, `#5293`); instantiating
`{WithinSrc}`/`{WithinPfx}` with unbounded-description computational classes does not resolve
asymptotic satisfiability. -/
theorem randomizedBlockPrecomposition_indistinguishableWithin_of_reduction_within
    {Resource TargetResource : Type*}
    {WithinSrc : ℕ → Resource → OracleDistinguisher → Prop}
    {WithinPfx : ℕ → TargetResource → OracleDistinguisher → Prop}
    {mapRes : ℕ → Resource → TargetResource} {qBound : ℕ → Resource → ℕ}
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {blockWidth maxBlocks outLen : ℕ → ℕ}
    (hwidth : ∀ n q, valid n q = true → 0 < blockWidth n)
    {rpf : ∀ n, List Bool → {w : List Bool // valid n w = true} →
      {blocks : List (BitString (blockWidth n)) // blocks.length ≤ maxBlocks n}}
    {encode : ℕ → List Bool → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0} {δ : ℕ → TargetResource → ℝ≥0}
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key msg => (rpf n key msg).val) (ε n : ℝ≥0∞))
    (hencode : ∀ n key msg, encode n key msg.val = (rpf n key msg).val.flatMap List.ofFn)
    (hlen : ∀ k q, nonemptyBlockWordValid blockWidth maxBlocks k.length q = true →
      (F k q).length ≤ outLen k.length)
    (hQuery : ∀ n r A, WithinSrc n r A → (A n []).IsQueryBounded (qBound n r))
    (hmapB : ∀ n r A, WithinSrc n r A →
      WithinPfx n (mapRes n r) (guardedReduction seed valid encode outLen A))
    (hmapC : ∀ n r A, WithinSrc n r A →
      WithinPfx n (mapRes n r) (guardedConflictDistinguisher seed valid encode outLen A))
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid blockWidth maxBlocks) F B n))
      (fun B n =>
        ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid blockWidth maxBlocks) outLen B n))
      WithinPfx δ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinSrc (fun n r => 2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n) :=
  let hflat (n : ℕ) := isRandPrefixFreeEncoding_flatMap_ofFn (hwidth n) (hrpf n) (hencode n)
  randomizedPrecomposition_indistinguishableWithin_of_reduction_within hflat
    (fun n key _ msg hmsg =>
      targetValid_flatMap_ofFn (hencode n) key msg hmsg ((hflat n).ne_nil key ⟨msg, hmsg⟩))
    hlen hQuery hmapB hmapC hPfx

/-! ### Concrete collision and prefix-extension breaks -/

private theorem eval_randomizedPrecomposition_twoQueryRelation_eq
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {x₀ x₁ : ℕ → List Bool}
    {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) :
    ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F
        (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true =
      ∑' (k : List Bool), BitString.uniformList n k *
        ∑' (key : List Bool), ProbComp.eval (seed n) key *
          (if (F k (encode n key (x₁ n))).take (outLen n) ==
              ext n ((F k (encode n key (x₀ n))).take (outLen n))
            then 1 else 0) := by
  simp only [randomizedPrecompositionRealGame, twoQueryRelationDistinguisher, ProbComp.eval_bind,
    ProbOracleComp.eval_run, BitString.eval_sampleList, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query, hv₀, hv₁,
    ↓reduceIte, ProbComp.eval_pure, PMF.bind_apply]
  refine tsum_congr fun k => congrArg _ <| tsum_congr fun key => congrArg _ ?_
  by_cases h : (F k (encode n key (x₁ n))).take (outLen n) =
      ext n ((F k (encode n key (x₀ n))).take (outLen n)) <;> simp [h]

/-- **Extension/prefix break for randomized precomposition**: if on all supported seeds `key` and
keys `k` of length `n` the outputs at distinct valid inputs `(x₀ n, x₁ n)` satisfy
`F k (encode n key (x₁ n)) = ext n (F k (encode n key (x₀ n)))`, then
`twoQueryRelationDistinguisher` achieves advantage at least `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹`,
refuting `Game.IndistinguishableWithin` over any `{Within}` containing it. -/
theorem not_randomizedPrecomposition_indistinguishableWithin_of_extension
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hlen : ∀ key ∈ (ProbComp.eval (seed n)).support, ∀ k, k.length = n →
      (F k (encode n key (x₀ n))).length ≤ outLen n ∧
      (F k (encode n key (x₁ n))).length ≤ outLen n)
    (hext : ∀ key ∈ (ProbComp.eval (seed n)).support, ∀ k, k.length = n →
      F k (encode n key (x₁ n)) = ext n (F k (encode n key (x₀ n))))
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ ext))
    (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε := by
  have hreal : (1 : ℝ≥0∞) ≤ ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F
      (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true := by
    rw [eval_randomizedPrecomposition_twoQueryRelation_eq hv₀ hv₁]
    refine le_of_eq (Eq.symm ?_)
    calc ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key * _
        = ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key * 1 := by
          refine tsum_congr fun k => ?_
          by_cases hk : k ∈ (BitString.uniformList n).support
          · refine congrArg _ <| tsum_congr fun key => ?_
            by_cases hkey : key ∈ (ProbComp.eval (seed n)).support
            · have hklen := BitString.length_of_mem_support_uniformList hk
              have ⟨hl₀, hl₁⟩ := hlen key hkey k hklen
              have hrel := hext key hkey k hklen
              rw [List.take_of_length_le hl₀, List.take_of_length_le hl₁, hrel]
              simp
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hkey, zero_mul, zero_mul]
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul, zero_mul]
      _ = 1 := by simp only [mul_one, PMF.tsum_coe]
  exact Game.IndistinguishableWithin.not_of_lt n r _ hw (lt_of_lt_of_le hlt
    (twoQueryRelation_advantage_ge_of_eval_ge (valid := valid) (outLen := outLen)
      (realGame := randomizedPrecompositionRealGame seed valid encode F)
      (x₀ := x₀) (x₁ := x₁) (ext := ext) (p := 1) hv₁ hne hreal))

/-- **Probabilistic seed-collision break**: when `encode n key (x₀ n) = encode n key (x₁ n)` occurs
under `seed n` with probability at least `p` (for instance `p = 2 ^ (-r)` for `r`-bit seeds, or
`p = 1` when `r = 0`), `twoQueryRelationDistinguisher` achieves advantage at least
`p - ((2 : ℝ≥0) ^ outLen n)⁻¹`, refuting `Game.IndistinguishableWithin` over any `{Within}`
containing it whenever `ε n r < p - ((2 : ℝ≥0) ^ outLen n)⁻¹`. -/
theorem not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0}
    {x₀ x₁ : ℕ → List Bool} {p : ℝ≥0} {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hprob : (p : ℝ≥0∞) ≤ ((ProbComp.eval (seed n)).map fun key =>
      decide (encode n key (x₀ n) = encode n key (x₁ n))) true)
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)))
    (hlt : ε n r < p - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε := by
  have hreal_ge : (p : ℝ≥0∞) ≤ ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F
      (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n) true := by
    refine hprob.trans ?_
    rw [eval_randomizedPrecomposition_twoQueryRelation_eq hv₀ hv₁]
    calc ((ProbComp.eval (seed n)).map fun key =>
            decide (encode n key (x₀ n) = encode n key (x₁ n))) true
        = ∑' key, ProbComp.eval (seed n) key *
            (if encode n key (x₀ n) = encode n key (x₁ n) then 1 else 0) := by
          rw [PMF.map_apply]
          refine tsum_congr fun key => ?_
          by_cases h : encode n key (x₀ n) = encode n key (x₁ n) <;> simp [h]
      _ = ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key *
            (if encode n key (x₀ n) = encode n key (x₁ n) then 1 else 0) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key * _ :=
          tsum_le_tsum fun k => mul_le_mul_right (tsum_le_tsum fun key =>
            mul_le_mul_right (by by_cases hc : encode n key (x₀ n) = encode n key (x₁ n) <;>
              simp [hc]) _) _
  exact Game.IndistinguishableWithin.not_of_lt n r _ hw (lt_of_lt_of_le hlt
    (twoQueryRelation_advantage_ge_of_eval_ge (valid := valid) (outLen := outLen)
      (realGame := randomizedPrecompositionRealGame seed valid encode F)
      (x₀ := x₀) (x₁ := x₁) (ext := fun _ y => y) (p := p) hv₁ hne hreal_ge))

end Cslib.Crypto.PRF
