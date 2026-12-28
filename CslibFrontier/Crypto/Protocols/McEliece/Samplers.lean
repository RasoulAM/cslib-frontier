/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Probabilistic.Sampling.FisherYates
public import CslibFrontier.Computability.Probabilistic.Sampling.SubsetUnranking
public import CslibFrontier.Crypto.Protocols.McEliece.GF2LinAlg
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.NonsingularMatrix
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Samplers for `GL_k(𝔽₂)`, `Sₙ`, and Weight-`t` Error Words

Executable strict polynomial-time (`IsPPTOn`) samplers and exponential total-variation closeness
bounds (`Cslib.Probability.CloseTo`) for the distributions required by word-level McEliece and
Niederreiter PKE: `sampleGLBits` for invertible `k × k` matrices, `samplePermList` for
permutations in `Equiv.Perm (Fin n)`, and `Cslib.Probability.sampleSubsetProgram` for uniform
weight-`t` error words of length `n`.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.sampleGLBits`: strict-PPT uniform `GL_k(𝔽₂)` sampler returning
  `Option (List Bool)` (`some` `k × k` row-major bits, or `none` on retry exhaustion) via
  `OracleComp.retry` on `isFullRankBits k k`.
* `Cslib.Crypto.Protocols.McEliece.samplePermList`: strict-PPT permutation-list sampler returning
  `Option (List ℕ)` (`some` completed Fisher-Yates permutation, or `none` on incomplete
  exhaustion) via iterating `fyBatch` for `fuel` batches.
* `Cslib.Crypto.Protocols.McEliece.uniformWeightVecPMF`: uniform distribution over
  Hamming-weight-`t` vectors in `Fin n → ZMod 2`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.mem_support_sampleGLBits`,
  `Cslib.Crypto.Protocols.McEliece.eval_sampleGLBits_none_le`,
  `Cslib.Crypto.Protocols.McEliece.eval_sampleGLBits_some_eq`,
  `Cslib.Crypto.Protocols.McEliece.closeTo_sampleGLBits_uniform`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_sampleGLBits`: support, `(3 / 4) ^ fuel` failure and
  TV-distance bounds, exact zero-bias pointwise law, and `IsPPTOn` certificate for `sampleGLBits`.
* `Cslib.Crypto.Protocols.McEliece.mem_support_samplePermList`,
  `Cslib.Crypto.Protocols.McEliece.eval_samplePermList_none_le`,
  `Cslib.Crypto.Protocols.McEliece.eval_samplePermList_some_le`,
  `Cslib.Crypto.Protocols.McEliece.closeTo_samplePermList_uniform`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_samplePermList`: support, `(2⁻¹) ^ fuel` failure and
  TV-distance bounds, `(n!)⁻¹` pointwise cap, and `IsPPTOn` certificate for `samplePermList`.
* `Cslib.Crypto.Protocols.McEliece.hammingNorm_bitsToZMod_eq_count`,
  `Cslib.Crypto.Protocols.McEliece.mem_support_sampleSubsetProgram_bits`,
  `Cslib.Crypto.Protocols.McEliece.closeTo_sampleSubsetProgram_uniform`: Hamming-weight bitstring
  bridge, support, and `(n.choose t) / 2 ^ width` TV-distance bound for
  `Cslib.Probability.sampleSubsetProgram`.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.OracleComp Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal BigOperators

/-! ### 1. Matrix invertibility and uniform `GL_k(𝔽₂)` sampling -/

section GLBits

private theorem isFullRankBits_square_iff_isUnit_det (k : ℕ) (Mbits : List Bool) :
    isFullRankBits k k Mbits = true ↔
      Mbits.length = k * k ∧ IsUnit (matFromBits k k Mbits).det := by
  rw [isFullRankBits_eq_true_iff, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]

private def equivBitMatrix (k : ℕ) :
    Cslib.BitString (k * k) ≃ Matrix (Fin k) (Fin k) (ZMod 2) where
  toFun f := matFromBits k k (List.ofFn f)
  invFun A := Cslib.BitString.ofList (k * k) (matToBits A)
  left_inv f := by dsimp; rw [matToBits_matFromBits (by simp), Cslib.BitString.ofList_ofFn]
  right_inv A := by dsimp; rw [Cslib.BitString.ofFn_ofList (by simp), matFromBits_matToBits]

private noncomputable def sampleGLAttempt (k : ℕ) : ProbComp (ℕ × List Bool) := do
  let Mbits ← Cslib.BitString.sampleList (k * k)
  return (k, Mbits)

private noncomputable def sampleGLRaw (k fuel : ℕ) : ProbComp (Option (ℕ × List Bool)) :=
  OracleComp.retry (fun p => isFullRankBits p.1 p.1 p.2) (sampleGLAttempt k) fuel

/-- Strict-PPT uniform `GL_k(𝔽₂)` sampler: runs `fuel` independent full-rank attempts and returns
`some Mbits` on the first invertible draw, or `none` if all attempts fail (never falling back to
the identity matrix `I_k`). -/
noncomputable def sampleGLBits (k fuel : ℕ) : ProbComp (Option (List Bool)) :=
  Option.map Prod.snd <$> sampleGLRaw k fuel

private noncomputable def sampleGLOpt (k : ℕ) : ProbComp (Option (List Bool)) := do
  let Mbits ← Cslib.BitString.sampleList (k * k)
  return if isFullRankBits k k Mbits then some Mbits else none

private theorem sampleGLBits_eval_eq (k fuel : ℕ) :
    ProbComp.eval (sampleGLBits k fuel) = ProbComp.eval (retrySome (sampleGLOpt k) fuel) := by
  induction fuel with
  | zero => simp [sampleGLBits, sampleGLRaw, retrySome]
  | succ fuel ih =>
    simp only [sampleGLBits, sampleGLRaw, sampleGLAttempt, retrySome, sampleGLOpt,
      OracleComp.retry_succ, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind] at ih ⊢
    congr 1 with Mbits : 1
    by_cases hfull : isFullRankBits k k Mbits = true
    · simp [hfull]
    · simpa [hfull] using ih

/-- With zero retry fuel, `sampleGLBits k 0` deterministically returns `none` rather than falling
back to the identity matrix `I_k`. -/
@[simp] theorem sampleGLBits_zero (k : ℕ) :
    ProbComp.eval (sampleGLBits k 0) = PMF.pure none := by
  simp [sampleGLBits_eval_eq, retrySome]

/-- Every accepted output `some Mbits` of `sampleGLBits k fuel` has length `k * k` and is full
rank (`IsUnit det`). -/
theorem mem_support_sampleGLBits {k fuel : ℕ} {Mbits : List Bool}
    (hM : some Mbits ∈ (ProbComp.eval (sampleGLBits k fuel)).support) :
    Mbits.length = k * k ∧ isFullRankBits k k Mbits = true ∧
      IsUnit (matFromBits k k Mbits).det := by
  rw [sampleGLBits_eval_eq] at hM
  have hatt := mem_support_eval_retrySome hM
  supp_cases hatt [sampleGLOpt] with ⟨bits, _, hite⟩
  split_ifs at hite with hfull
  cases hite
  obtain ⟨hlen, hdet⟩ := (isFullRankBits_square_iff_isUnit_det k Mbits).mp hfull
  exact ⟨hlen, hfull, hdet⟩

private theorem eval_sampleGLOpt_eq (k : ℕ) :
    ProbComp.eval (sampleGLOpt k) =
      (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).map
        (fun A => if A.det = 1 then some (matToBits A) else none) := by
  rw [← PMF.uniformOfFintype_map_equiv (equivBitMatrix k), PMF.map_comp, ← PMF.bind_pure_comp]
  simp only [sampleGLOpt, Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map]
  congr 1 with f : 1
  simp [equivBitMatrix, isFullRankBits_square_iff_isUnit_det, matToBits_matFromBits]

private theorem eval_sampleGLOpt_none_le (k : ℕ) :
    ProbComp.eval (sampleGLOpt k) none ≤ (3 / 4 : ℝ≥0∞) := by
  rw [eval_sampleGLOpt_eq, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    show (fun A : Matrix (Fin k) (Fin k) (ZMod 2) =>
        if A.det = 1 then some (matToBits A) else none) ⁻¹' {none} = {A | ¬ IsUnit A.det} from
      Set.ext fun A => by by_cases hA : A.det = 1 <;> simp [hA]]
  ennreal_to_real
  change Cslib.Probability.PMF.singularMatrixProb (ZMod 2) k ≤ 3 / 4
  linarith [Cslib.Probability.PMF.quarter_le_one_sub_singularMatrixProb (ZMod 2) k]

/-- Failure probability bound for `sampleGLBits`: exhaustion (`none`) occurs with probability at
most `(3 / 4) ^ fuel`. -/
theorem eval_sampleGLBits_none_le (k fuel : ℕ) :
    (ProbComp.eval (sampleGLBits k fuel) none).toNNReal ≤ (3 / 4 : ℝ≥0) ^ fuel := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    sampleGLBits_eval_eq, eval_retrySome_none, ENNReal.coe_pow]
  refine pow_le_pow_left ((eval_sampleGLOpt_none_le k).trans_eq ?_) fuel
  rw [ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_ofNat]

private theorem exists_some_mem_support_sampleGLOpt (k : ℕ) :
    ∃ o ∈ ({o : Option (List Bool) | o.isSome = true} : Set (Option (List Bool))),
      o ∈ (ProbComp.eval (sampleGLOpt k)).support :=
  ⟨some (matToBits (1 : Matrix (Fin k) (Fin k) (ZMod 2))), rfl,
    eval_sampleGLOpt_eq k ▸ (PMF.mem_support_map_iff ..).mpr
      ⟨1, Probability.PMF.mem_support_uniformOfFintype _, by simp⟩⟩

private theorem totalConditionedSome_sampleGLOpt (k : ℕ) :
    totalConditionedSome (sampleGLOpt k) =
      (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map fun u => some (matToBits u.val) := by
  let ψ (A : Matrix (Fin k) (Fin k) (ZMod 2)) := if A.det = 1 then some (matToBits A) else none
  let E : Finset (Matrix (Fin k) (Fin k) (ZMod 2)) := Finset.univ.filter fun A => A.det = 1
  have h1 : ∃ A ∈ ψ ⁻¹' {o | o.isSome = true},
      A ∈ (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).support :=
    ⟨1, by simp [ψ], Probability.PMF.mem_support_uniformOfFintype _⟩
  rw [totalConditionedSome_of_exists _ (exists_some_mem_support_sampleGLOpt k), conditionedSome]
  simp only [eval_sampleGLOpt_eq k]
  rw [Probability.PMF.filter_map _ ψ _ (h' := h1)]
  have hfilt : (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).filter
        (ψ ⁻¹' {o | o.isSome = true}) h1 =
      (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map Units.val := by
    refine (Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const (E := E) ⟨1, by simp [E]⟩
      (c := (PMF.uniformOfFintype _).filter (ψ ⁻¹' {o | o.isSome = true}) h1 1) fun A => by
        by_cases hA : A.det = 1 <;> simp [PMF.filter_apply, E, ψ, hA]).trans
      (Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const (E := E) ⟨1, by simp [E]⟩
        (c := (Fintype.card (GL (Fin k) (ZMod 2)) : ℝ≥0∞)⁻¹) fun A => ?_).symm
    by_cases hA : A.det = 1
    · let hu := ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_eq_one.mpr hA)).unit
      rw [PMF.map_apply, tsum_eq_single hu fun v hv => by
        simp only [show A ≠ v.val from fun h => hv (Units.ext h.symm), ↓reduceIte]]
      simp [E, hA, hu]
    · have hne : ∀ u : GL (Fin k) (ZMod 2), A ≠ u.val := fun u h =>
        hA (h ▸ isUnit_iff_eq_one.mp ((Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit))
      simp [E, hA, PMF.map_apply, hne]
  rw [hfilt, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  have hdet : u.val.det = 1 :=
    isUnit_iff_eq_one.mp ((Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit)
  simp [ψ, hdet]

/-- Exact zero-bias pointwise law of `sampleGLBits`: every invertible matrix `u : GL_k(𝔽₂)`
receives identical probability `(1 - Pr[none]) * |GL_k(𝔽₂)|⁻¹`, with zero retry-exhaustion bias
toward the identity matrix. -/
theorem eval_sampleGLBits_some_eq (k fuel : ℕ) (u : GL (Fin k) (ZMod 2)) :
    (ProbComp.eval (sampleGLBits k fuel) (some (matToBits u.val))).toNNReal =
      (1 - (ProbComp.eval (sampleGLBits k fuel) none).toNNReal) *
        (Fintype.card (GL (Fin k) (ZMod 2)) : ℝ≥0)⁻¹ := by
  have hgood := exists_some_mem_support_sampleGLOpt k
  have hcard0 : (Fintype.card (GL (Fin k) (ZMod 2)) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply ENNReal.coe_inj.mp
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_mul, ENNReal.coe_sub,
    ENNReal.coe_one, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_inv hcard0,
    ENNReal.coe_natCast, sampleGLBits_eval_eq, eval_retrySome_none,
    eval_retrySome_some_eq_conditioned (sampleGLOpt k) hgood fuel (matToBits u.val),
    ← totalConditionedSome_of_exists (sampleGLOpt k) hgood, totalConditionedSome_sampleGLOpt k,
    Probability.PMF.map_apply_of_injective _ (fun u v h => Units.ext <| by
      simpa using congrArg (matFromBits k k) (Option.some.inj h)) u,
    PMF.uniformOfFintype_apply]

/-- **Exponential closeness of `sampleGLBits` to uniform `GL_k(𝔽₂)`:** for every `k` and `fuel`,
`sampleGLBits k fuel` is within statistical distance `(3 / 4) ^ fuel` of `some`-embedded uniform
`GL (Fin k) (ZMod 2)` bitstrings. -/
theorem closeTo_sampleGLBits_uniform (k fuel : ℕ) :
    CloseTo (ProbComp.eval (sampleGLBits k fuel))
      ((PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map fun u => some (matToBits u.val))
      ((3 / 4 : ℝ≥0∞) ^ fuel) := by
  have hclose := closeTo_retrySome_totalConditionedSome (sampleGLOpt k) fuel
    (eval_sampleGLOpt_none_le k)
  rw [totalConditionedSome_sampleGLOpt] at hclose
  rwa [sampleGLBits_eval_eq]

/-- Four retries per bit of security reduce the failure error below `2⁻κ`:
`(3 / 4) ^ (4 * κ) ≤ (2⁻¹) ^ κ`. -/
theorem three_quarters_pow_four_mul_le_inv_two_pow (κ : ℕ) :
    ((3 / 4 : ℝ≥0∞) ^ (4 * κ)) ≤ (2⁻¹ : ℝ≥0∞) ^ κ := by
  rw [pow_mul]
  gcongr
  ennreal_to_real
  norm_num

/-- **Strict-PPT certificate for `sampleGLBits`:** for polynomial-time unary `(k, fuel)`,
`sampleGLBits (k a) (fuel a)` is uniformly `IsPPTOn` with `encSilentOption encBits`. -/
@[fun_prop]
theorem isPPTOn_sampleGLBits {α : Type} {input : α ↪ List Bool} {k fuel : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input (encSilentOption encBits) (fun a => sampleGLBits (k a) (fuel a)) := by
  exact (((by realize_ppt [sampleGLAttempt] :
      IsPPTOn input (encProd encUnary encBits) (fun a => sampleGLAttempt (k a))).retry
      (good := fun p => isFullRankBits p.1 p.1 p.2) (by fun_prop) hfuel).map
      (f := Option.map Prod.snd) (by realize_ppt))

end GLBits

/-! ### 2. Uniform `Sₙ` permutation list sampling (`samplePermList`) -/

section PermBits

/-- Decode a list of natural numbers as a permutation in `Equiv.Perm (Fin n)` via
`permOfEquiv`, falling back to `1` if `l` is not a valid `permOfEquiv` image. -/
private noncomputable def permFromList (n : ℕ) (l : List ℕ) : Equiv.Perm (Fin n) :=
  letI := Classical.propDecidable
  Function.extend (permOfEquiv (n := n)) id (fun _ => 1) l

private theorem permFromList_permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permFromList n (permOfEquiv π) = π := by
  classical
  exact (permOfEquiv_injective n).extend_apply id (fun _ => 1) π

private noncomputable def fyLoopStep (n : ℕ) (st : ℕ × List ℕ) : ProbComp (ℕ × List ℕ) :=
  if st.1 < n then fyBatch n st.1 st.2 else pure st

private noncomputable def samplePermState (n fuel : ℕ) : ProbComp (ℕ × List ℕ) :=
  OracleComp.iterate fuel (fyLoopStep n) (0, List.range n)

/-- Strict-PPT uniform permutation-list sampler in `Option (List ℕ)`: iterates `fyBatch` for
`fuel` batches and returns `some st.2` only when Fisher-Yates reaches step `n` (`st.1 == n`), or
`none` on incomplete exhaustion (never falling back to `List.range n` or emitting a partial
shuffle). -/
noncomputable def samplePermList (n fuel : ℕ) : ProbComp (Option (List ℕ)) :=
  (fun st => if st.1 == n then some st.2 else none) <$> samplePermState n fuel

/-- For `n > 0` and zero retry fuel, `samplePermList n 0` deterministically returns `none` rather
than falling back to the unshuffled identity list `List.range n`. -/
theorem samplePermList_zero_of_pos {n : ℕ} (hn : 0 < n) :
    ProbComp.eval (samplePermList n 0) = PMF.pure none := by
  simp [samplePermList, samplePermState, Nat.ne_of_lt hn]

private theorem fyLoopStep_support {n : ℕ} {i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (ProbComp.eval (fyLoopStep n (i, permOfEquiv π))).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  intro st' hst'
  unfold fyLoopStep at hst'
  split_ifs at hst'
  · exact fyBatch_support hi π st' hst'
  · exact ⟨i, π, hi, by simpa using hst'⟩

private theorem samplePermState_support (n fuel : ℕ) :
    ∀ st' ∈ (ProbComp.eval (samplePermState n fuel)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') :=
  ProbComp.iterate_invariant fuel (fyLoopStep n) (0, List.range n)
    (fun _ st => ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st = (i', permOfEquiv π'))
    ⟨0, 1, Nat.zero_le n, by rw [permOfEquiv_one]⟩
    fun _ _ _ ⟨i, π, hi, hst⟩ next hnext => fyLoopStep_support hi π next (hst ▸ hnext)

/-- Every accepted output `some perm` of `samplePermList n fuel` represents an
`Equiv.Perm (Fin n)`. -/
theorem mem_support_samplePermList {n fuel : ℕ} {perm : List ℕ}
    (hp : some perm ∈ (ProbComp.eval (samplePermList n fuel)).support) :
    ∃ π : Equiv.Perm (Fin n), perm = permOfEquiv π := by
  obtain ⟨st, hst, hcond⟩ := (PMF.mem_support_map_iff ..).mp (ProbComp.eval_map .. ▸ hp)
  obtain ⟨i, π, _, rfl⟩ := samplePermState_support n fuel st hst
  split_ifs at hcond
  cases hcond
  exact ⟨π, rfl⟩

private theorem toOuterMeasure_samplePermState_lt_le (n fuel : ℕ) :
    (ProbComp.eval (samplePermState n fuel)).toOuterMeasure {p | p.1 < n} ≤
      (2⁻¹ : ℝ≥0∞) ^ fuel := by
  induction fuel with
  | zero => simpa using Probability.PMF.toOuterMeasure_le_one _ _
  | succ fuel ih =>
    rw [samplePermState, OracleComp.iterate_succ, ProbComp.eval_bind, pow_succ]
    refine Probability.PMF.toOuterMeasure_bind_le_mul_ennreal
      (ProbComp.eval (samplePermState n fuel)) (fun st => ProbComp.eval (fyLoopStep n st))
      {p | p.1 < n} {p | p.1 < n} ih
      (fun st _ hlt => by
        simpa [fyLoopStep, show st.1 < n from hlt] using fyBatch_retry_le_half n st.1 st.2)
      (fun st _ hge => by
        simp [fyLoopStep, show ¬ st.1 < n from hge, PMF.toOuterMeasure_pure_apply])

private theorem samplePermState_bind_fisherYatesTarget (n fuel : ℕ) :
    (ProbComp.eval (samplePermState n fuel)).bind
        (fun st => fisherYatesTarget n st.1 (permFromList n st.2)) =
      PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
  induction fuel with
  | zero => simp [samplePermState, ← permOfEquiv_one n, fisherYatesTarget_zero,
      permFromList_permOfEquiv]
  | succ fuel ih =>
    rw [samplePermState, OracleComp.iterate_succ, ProbComp.eval_bind, PMF.bind_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans ih
    obtain ⟨i, π, hi, rfl⟩ := samplePermState_support n fuel st hst
    simp only [fyLoopStep]
    split_ifs with hlt
    · simpa [permFromList_permOfEquiv] using fyBatch_harmonic hi π _ fun _ _ _ => by
        simp [permFromList_permOfEquiv]
    · simp

/-- **Exponential closeness of `samplePermList` to uniform `Sₙ`:** for every `n` and `fuel`,
`samplePermList n fuel` is within statistical distance `(2⁻¹) ^ fuel` of `some`-embedded uniform
`Equiv.Perm (Fin n)` encoded via `permOfEquiv`. -/
theorem closeTo_samplePermList_uniform (n fuel : ℕ) :
    CloseTo (ProbComp.eval (samplePermList n fuel))
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π => some (permOfEquiv π))
      ((2⁻¹ : ℝ≥0∞) ^ fuel) := by
  have huni := congrArg (PMF.map fun π => some (permOfEquiv π))
    (samplePermState_bind_fisherYatesTarget n fuel)
  rw [PMF.map_bind] at huni
  rw [← huni, samplePermList, ProbComp.eval_map, ← PMF.bind_pure_comp]
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on _ _ _ {p | p.1 < n} fun st hst hge => ?_).mono
    (toOuterMeasure_samplePermState_lt_le n fuel)
  obtain ⟨i, π, hi, rfl⟩ := samplePermState_support n fuel st hst
  obtain rfl : i = n := le_antisymm hi (not_lt.mp hge)
  simp [permFromList_permOfEquiv, fisherYatesTarget_of_ge le_rfl]

/-- Failure probability bound for `samplePermList`: incomplete exhaustion (`none`) occurs with
probability at most `(2⁻¹) ^ fuel`. -/
theorem eval_samplePermList_none_le (n fuel : ℕ) :
    (ProbComp.eval (samplePermList n fuel) none).toNNReal ≤ (2⁻¹ : ℝ≥0) ^ fuel := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_pow,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  simpa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] using
    closeTo_samplePermList_uniform n fuel {none}

/-- Pointwise uniform cap for `samplePermList`: every permutation `π : Equiv.Perm (Fin n)`
(including `List.range n = permOfEquiv 1`) is returned with probability at most `(n!)⁻¹`. -/
theorem eval_samplePermList_some_le (n fuel : ℕ) (π : Equiv.Perm (Fin n)) :
    (ProbComp.eval (samplePermList n fuel) (some (permOfEquiv π))).toNNReal ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0)⁻¹ := by
  have hcard0 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_inv hcard0, ENNReal.coe_natCast]
  have hmap : ProbComp.eval (samplePermList n fuel) (some (permOfEquiv π)) =
      ProbComp.eval (samplePermState n fuel) (n, permOfEquiv π) :=
    ProbComp.eval_map .. ▸ Probability.PMF.map_apply_eq_of_unique _ (by simp) fun st _ h => by
      split_ifs at h with h1
      exact Prod.ext (beq_iff_eq.mp h1) (Option.some.inj h)
  rw [hmap, ← PMF.uniformOfFintype_apply π, ← samplePermState_bind_fisherYatesTarget n fuel,
    PMF.bind_apply]
  refine le_trans ?_ (le_tsum (f := _) (n, permOfEquiv π))
  simp [permFromList_permOfEquiv, fisherYatesTarget_of_ge le_rfl]

/-- **Strict-PPT certificate for `samplePermList`:** for polynomial-time unary `(n, fuel)`,
`samplePermList (n a) (fuel a)` is uniformly `IsPPTOn` with `encSilentOption encPermList`. -/
@[fun_prop]
theorem isPPTOn_samplePermList {α : Type} {input : α ↪ List Bool} {n fuel : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input (encSilentOption encPermList) (fun a => samplePermList (n a) (fuel a)) := by
  have := hn.polyBounded
  have := isPPTOn_fyBatch
  exact (IsPPTOn.iterateWith_spec (input := input)
    (stateEncoding := encProd encUnary encPermList) (initial := fun a => (0, List.range (n a)))
    (step := fun a => fyLoopStep (n a)) hfuel (by realize_ppt) (by realize_ppt [fyLoopStep])
    (fun a _ st => ∃ (i : ℕ) (π : Equiv.Perm (Fin (n a))), i ≤ n a ∧ st = (i, permOfEquiv π))
    (fun a => ⟨0, 1, Nat.zero_le _, by rw [permOfEquiv_one]⟩)
    (fun a _ st _ ⟨i, π, hi, hst⟩ next hnext => fyLoopStep_support hi π next (hst ▸ hnext))
    (size := fun a => 2 * n a + 2 + n a * (2 * n a + 1)) (by growth_poly)
    (fun a _ st _ ⟨i, π, hi, hst⟩ => by
      subst hst
      have hlist : (encPermList (permOfEquiv π)).length ≤ n a * (2 * n a + 1) := by
        rw [length_encList]
        refine (List.sum_le_sum (g := fun _ => 2 * n a + 1) fun x hx => ?_).trans_eq (by simp)
        rcases List.mem_ofFn.mp hx with ⟨u, rfl⟩
        enc_len
      have hprod : (encProd encUnary encPermList (i, permOfEquiv π)).length =
          2 * i + 1 + (encPermList (permOfEquiv π)).length := by enc_len
      omega)).1.map_with (f := fun a st => if st.1 == n a then some st.2 else none)
    (by realize_ppt)

end PermBits

/-! ### 3. Weight-`t` error vector sampling (`sampleSubsetProgram`) -/

section WeightBits

/-- Convert a subset `S : Finset (Fin n)` to its indicator vector in `Fin n → ZMod 2`. -/
private def vecOfSupport (n : ℕ) (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private theorem hammingNorm_vecOfSupport {n : ℕ} (S : Finset (Fin n)) :
    hammingNorm (vecOfSupport n S) = S.card := by
  simp [hammingNorm, vecOfSupport]

private theorem vecOfSupport_supportOfList (n : ℕ) (w : List Bool) :
    vecOfSupport n (Cslib.BitString.supportOfList n w) = Cslib.BitString.bitsToZMod n w := by
  ext i
  simp only [vecOfSupport, Cslib.BitString.mem_supportOfList, Cslib.BitString.bitsToZMod]
  cases w.getD i.val false <;>
    simp [Cslib.BitString.bitEquiv_symm_false, Cslib.BitString.bitEquiv_symm_true]

/-- The Hamming weight of `Cslib.BitString.bitsToZMod n w` equals `w.count true` for any
bitstring `w` of length `n`. -/
theorem hammingNorm_bitsToZMod_eq_count {n : ℕ} {w : List Bool} (hw : w.length = n) :
    hammingNorm (Cslib.BitString.bitsToZMod n w) = w.count true := by
  rw [← vecOfSupport_supportOfList, hammingNorm_vecOfSupport,
    Cslib.BitString.card_supportOfList_of_length hw]

/-- Every output of `sampleSubsetProgram n t width` (for `t ≤ n`) has length `n`, bit weight
`t`, and decodes to a vector of Hamming weight `t`. -/
theorem mem_support_sampleSubsetProgram_bits {n t width : ℕ} (ht : t ≤ n) {w : List Bool}
    (hw : w ∈ (ProbComp.eval (sampleSubsetProgram n t width)).support) :
    w.length = n ∧ w.count true = t ∧ hammingNorm (Cslib.BitString.bitsToZMod n w) = t := by
  obtain ⟨hlen, hcnt⟩ := mem_support_sampleSubsetProgram ht hw
  exact ⟨hlen, hcnt, (hammingNorm_bitsToZMod_eq_count hlen).trans hcnt⟩

/-- Exact uniform distribution on weight-`t` vectors in `Fin n → ZMod 2`. -/
noncomputable def uniformWeightVecPMF (n t : ℕ) (ht : t ≤ n) : PMF (Fin n → ZMod 2) :=
  (@PMF.uniformOfFintype {S : Finset (Fin n) // S.card = t} _
    ⟨(Cslib.BitString.subsetEquiv n t).symm ⟨0, Nat.choose_pos ht⟩⟩).map
    (fun S => vecOfSupport n S.val)

theorem hammingNorm_eq_of_mem_uniformWeightVecPMF {n t : ℕ} (ht : t ≤ n) {e : Fin n → ZMod 2}
    (he : e ∈ (uniformWeightVecPMF n t ht).support) : hammingNorm e = t := by
  obtain ⟨S, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  simpa [hammingNorm_vecOfSupport] using S.property

/-- **Statistical distance bound for `sampleSubsetProgram`:** mapped to `Fin n → ZMod 2`,
`sampleSubsetProgram n t width` is within `ENNReal.ofReal ((n.choose t : ℝ) / 2 ^ width)` of
`uniformWeightVecPMF n t ht`. -/
theorem closeTo_sampleSubsetProgram_uniform {n t width : ℕ} (ht : t ≤ n) :
    CloseTo ((ProbComp.eval (sampleSubsetProgram n t width)).map (Cslib.BitString.bitsToZMod n))
      (uniformWeightVecPMF n t ht)
      (ENNReal.ofReal ((n.choose t : ℝ) / (2 : ℝ) ^ width)) := by
  simpa only [uniformWeightVecPMF, PMF.map_comp, Function.comp_def,
    vecOfSupport_supportOfList] using
    (closeTo_of_dist_le_ofReal (dist_eval_sampleSubsetProgram_le (width := width) ht)).map
      (vecOfSupport n)

/-- Choosing `width := n + κ` makes `(n.choose t : ℝ) / 2 ^ (n + κ) ≤ (2⁻¹) ^ κ`. -/
theorem choose_div_two_pow_add_le (n t κ : ℕ) :
    (n.choose t : ℝ) / (2 : ℝ) ^ (n + κ) ≤ (2⁻¹ : ℝ) ^ κ := by
  rw [pow_add, inv_pow, ← one_div, div_mul_eq_div_div,
    div_le_div_iff_of_pos_right (by positivity), div_le_one (by positivity)]
  exact_mod_cast Nat.choose_le_two_pow n t

end WeightBits

end Cslib.Crypto.Protocols.McEliece
