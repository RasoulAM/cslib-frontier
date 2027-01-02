/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.CFN

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingCodeReduction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Key PRF Soundness Proof for Chor–Fiat–Naor + Boneh–Shaw Traitor Tracing

Internal 3-hop soundness reduction (multi-key PRF → ideal random tables → one-time pads up to
nonce collision → ideal column permutation + Boneh–Shaw soundness) proving negligible
false-accusation probability (`cfn_soundness_negligible`) and zero completeness failure
(`cfn_statefulCompletenessFailure_eq_zero`) for `cfnUniformTraitorTracing`.
Re-exported by `CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing`.
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Cslib.Privacy

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

section CFNSoundness

/-- Pure-`ℕ` Boneh–Shaw tracing algorithm returning the first `i < n` with
`b + n * count(i) ≤ n * count(i + 1)` (equivalent to `bonehShawTraceFin`). -/
private def bonehShawTraceNat (n b : ℕ) (perm : List ℕ) (w : List Bool) : Option ℕ :=
  (List.range n).find? fun i =>
    decide (b + n * bonehShawBlockCountList n b perm i w ≤
      n * bonehShawBlockCountList n b perm (i + 1) w)

private theorem bonehShawTraceNat_eq_map_fin {n b : ℕ} (perm : List ℕ)
    (w : Fin ((n + 1) * b) → Bool) :
    bonehShawTraceNat n b perm (List.ofFn w) =
      (bonehShawTraceFin n b perm w).map Fin.val := by
  unfold bonehShawTraceNat bonehShawTraceFin
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [hrange, List.find?_map]
  rfl

private theorem finProdFinEquiv_symm_fst_val {a b : ℕ} (x : Fin (a * b)) :
    (finProdFinEquiv.symm x).fst.val = x.val / b := rfl

/-- `cfnCodebookBit` on `permOfEquiv π` matches `permuteCodebookCols` of `bonehShawBaseMatrix`. -/
private theorem cfnCodebookBit_permOfEquiv {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (i : Fin n) (j : Fin ((n + 1) * b)) :
    cfnCodebookBit b (permOfEquiv π) i.val j.val =
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm i j := by
  simp only [cfnCodebookBit, permOfEquiv, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt,
    ↓reduceDIte, Option.getD_some, permuteCodebookCols, Equiv.symm_symm, bonehShawBaseMatrix,
    finProdFinEquiv_symm_fst_val, Fin.eta]
  rfl

private theorem bonehShawBlockCountList_permOfEquiv {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (k : Fin (n + 1)) (w : Fin ((n + 1) * b) → Bool) :
    (bonehShawBlockCountList n b (permOfEquiv π) k.val (List.ofFn w) : ℝ) =
      ∑ j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) k,
        ((w j).toNat : ℝ) := by
  let C := permuteCodebookCols (bonehShawBaseMatrix n b) π.symm
  have hsum_card : (∑ j ∈ bonehShawBlock C k, ((w j).toNat : ℝ)) =
      ((bonehShawBlock C k |>.filter fun j => w j = true).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases w j <;> simp
  rw [hsum_card]
  congr 1
  unfold bonehShawBlockCountList
  have hlist : ((List.range ((n + 1) * b)).filter fun j =>
      decide ((permOfEquiv π).getD j 0 / b = k.val) && (List.ofFn w).getD j false).length =
      (Finset.univ.filter fun j : Fin ((n + 1) * b) =>
        (π j).val / b = k.val ∧ w j = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    refine Finset.card_bij (fun j hj => ⟨j, by
        exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩)
      (fun j hj => by
        obtain ⟨hr, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
        have hlt := List.mem_range.mp hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, permOfEquiv, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some] at hcond
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
      (fun _ _ _ _ h => Fin.mk.inj h)
      (fun j hj => by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
        refine ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, ?_⟩),
          Fin.eta j _⟩
        simp [permOfEquiv, List.getD_eq_getElem?_getD, j.isLt, h1, h2])
  rw [hlist]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, C, mem_bonehShawBlock_permuteCols,
    Equiv.symm_symm, Fin.ext_iff, finProdFinEquiv_symm_fst_val]

/-- Agreement of the computable pure-`ℕ` tracer `bonehShawTraceFin` with `bonehShawTrace` for
every permutation `π` and `1 ≤ b`. -/
private theorem bonehShawTraceFin_permOfEquiv {n b : ℕ} (hb : 1 ≤ b)
    (π : Equiv.Perm (Fin ((n + 1) * b))) (w : Fin ((n + 1) * b) → Bool) :
    bonehShawTraceFin n b (permOfEquiv π) w =
      bonehShawTrace n b (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) w := by
  have hiff (i : Fin n) :
      b + n * bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) ≤
        n * bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w) ↔
      1 / (n : ℝ) ≤
        bonehShawBlockAvg (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) i.succ w -
          bonehShawBlockAvg (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm)
            i.castSucc w := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [bonehShawBlockAvg, bonehShawBlockAvg, bonehShawBlock_card_permuteCols,
      bonehShawBlock_card_permuteCols,
      ← bonehShawBlockCountList_permOfEquiv π i.succ w,
      ← bonehShawBlockCountList_permOfEquiv π i.castSucc w,
      ← sub_div, le_div_iff₀ hb_pos]
    rw [← mul_le_mul_iff_right₀ hn_pos,
      show (n : ℝ) * (1 / (n : ℝ) * (b : ℝ)) = (b : ℝ) by field_simp [hn_pos.ne'],
      mul_sub, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro h
      have hR : (b : ℝ) + (n : ℝ) *
          (bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) : ℝ) ≤
          (n : ℝ) *
            (bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w) : ℝ) := by
        exact_mod_cast h
      linarith
    · intro h
      have hR :
          ((b + n * bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) : ℕ) : ℝ) ≤
          ((n * bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w) : ℕ) :
            ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
  cases hfin : bonehShawTraceFin n b (permOfEquiv π) w with
  | none =>
    symm
    rw [bonehShawTrace_eq_none_iff]
    intro i
    have hnot : ¬ (b + n * bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) ≤
        n * bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w)) := by
      rw [bonehShawTraceFin, List.find?_eq_none] at hfin
      simpa [List.mem_finRange] using hfin i (List.mem_finRange i)
    exact lt_of_not_ge (fun hle => hnot ((hiff i).mpr hle))
  | some i =>
    symm
    rw [bonehShawTrace_eq_some_iff]
    rw [bonehShawTraceFin, List.find?_eq_some_iff_getElem] at hfin
    obtain ⟨hi, idx, hidx, hget, hbef⟩ := hfin
    have hidx_eq : idx = i.val := by
      have := congrArg Fin.val hget
      simpa only [List.getElem_finRange, Fin.val_cast, Fin.val_mk] using this
    refine ⟨(hiff i).mp (by simpa only [decide_eq_true_eq] using hi), fun j hj => ?_⟩
    have hnb := hbef j.val (hidx_eq ▸ hj)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
      decide_eq_false_iff_not] at hnb
    exact lt_of_not_ge (fun hle => hnb ((hiff j).mpr hle))

private theorem cfnCodebookBit_block_zero {n b : ℕ} (π : Equiv.Perm (Fin ((n + 1) * b)))
    {j : Fin ((n + 1) * b)}
    (hj : j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) 0)
    (i : Fin n) : cfnCodebookBit b (permOfEquiv π) i.val j.val = false := by
  rw [cfnCodebookBit_permOfEquiv]
  rw [bonehShawBlock, Finset.mem_filter] at hj
  have hcard0 : (Finset.univ.filter fun u : Fin n =>
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm u j = true) = ∅ :=
    Finset.card_eq_zero.mp hj.2
  by_contra hne
  exact Finset.notMem_empty i (hcard0 ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, Bool.eq_true_of_not_eq_false hne⟩)

private theorem cfnCodebookBit_block_last {n b : ℕ} (π : Equiv.Perm (Fin ((n + 1) * b)))
    {j : Fin ((n + 1) * b)}
    (hj : j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) (Fin.last n))
    (i : Fin n) : cfnCodebookBit b (permOfEquiv π) i.val j.val = true := by
  rw [cfnCodebookBit_permOfEquiv]
  rw [bonehShawBlock, Finset.mem_filter] at hj
  have huniv : (Finset.univ.filter fun u : Fin n =>
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm u j = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (hj.2.trans (Fintype.card_fin n).symm)
  have hi : i ∈ Finset.univ.filter fun u : Fin n =>
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm u j = true :=
    huniv.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-- **Zero completeness failure for `cfnScheme` + `cfnTracer`**: for every `1 ≤ n`, `1 ≤ b`,
every coalition `S`, and every (even computationally unbounded) stateful pirate `P`, a cooperative
pirate never causes `cfnTracer` to output `none`. -/
theorem cfn_statefulCompletenessFailure_eq_zero (family : List Bool → List Bool → List Bool)
    {d n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (S : Finset (Fin n))
    (P : (S → List Bool) → (Fin ((n + 1) * b) → List (List Bool)) →
      PMF (Fin ((n + 1) * b) → Bool)) :
    (cfnScheme family d n).statefulCompletenessFailure (cfnTracer family d n b) S P = 0 := by
  unfold TraitorTracingScheme.statefulCompletenessFailure
  suffices hzero :
      ((cfnScheme family d n).statefulExperiment (cfnTracer family d n b) S P).toOuterMeasure
        {o | IsCooperative (cfnScheme family d n).enc o.bk o.ciphertexts o.answers ∧
          o.accused = none} = 0 by
    rw [hzero, ENNReal.toReal_zero]
  refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
    fun o ho ⟨hcoop, hnone⟩ => ?_
  unfold TraitorTracingScheme.statefulExperiment cfnScheme cfnTracer at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨keys, bk, tk⟩, hgen, ho⟩ := ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨perm, cs⟩, htrq, ho⟩ := ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨w, _, ho⟩ := ho
  obtain ⟨acc, hacc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  dsimp only at hcoop hnone
  rw [PMF.mem_support_pure_iff] at hacc
  rw [PMF.mem_support_bind_iff] at htrq
  obtain ⟨permOpt, hpermOpt, htrq⟩ := htrq
  obtain ⟨rs, _, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp htrq
  obtain ⟨π, hperm_eq⟩ : ∃ π : Equiv.Perm (Fin ((n + 1) * b)),
      permOpt.getD (List.range ((n + 1) * b)) = permOfEquiv π := by
    cases permOpt with
    | none => exact ⟨1, (permOfEquiv_one _).symm⟩
    | some l => exact mem_support_samplePermList hpermOpt
  have htk_bk : bk = tk := by
    obtain ⟨sks, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hgen
    exact (congrArg (fun p => p.2.1) hEq.symm).trans (congrArg (fun p => p.2.2) hEq)
  have hperm_fst : perm = permOfEquiv π := (congrArg Prod.fst hpair).symm.trans hperm_eq
  have hcs_eq (j : Fin ((n + 1) * b)) :
      cs j = List.ofFn fun i : Fin n =>
        List.ofFn (rs j i) ++
          [((family (bk i) (List.ofFn (rs j i))).headD false) ^^
            cfnCodebookBit b (permOfEquiv π) i.val j.val] := by
    have h2 := congrFun (congrArg Prod.snd hpair).symm j
    simpa only [htk_bk, hperm_eq] using h2
  have hcoop_of (j : Fin ((n + 1) * b)) (m : Bool)
      (hbit : ∀ i : Fin n, cfnCodebookBit b (permOfEquiv π) i.val j.val = m) : w j = m := by
    refine hcoop j m ?_
    rw [cfnScheme, PMF.mem_support_map_iff]
    refine ⟨rs j, (PMF.mem_support_iff _ _).mpr (by simp), ?_⟩
    rw [hcs_eq j]
    exact congrArg List.ofFn (funext fun i => by rw [hbit i])
  have havg0 :
      bonehShawBlockAvg (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) 0 w = 0 := by
    rw [bonehShawBlockAvg, bonehShawBlock_card_permuteCols,
      Finset.sum_eq_zero fun j hj => by simp [hcoop_of j false (cfnCodebookBit_block_zero π hj)],
      zero_div]
  have havgn : bonehShawBlockAvg
      (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) (Fin.last n) w = 1 := by
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
    rw [bonehShawBlockAvg, bonehShawBlock_card_permuteCols,
      Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun j hj => by
        simp [hcoop_of j true (cfnCodebookBit_block_last π hj)],
      Finset.sum_const, bonehShawBlock_card_permuteCols, nsmul_eq_mul, mul_one, div_self hb_ne]
  have hsome := bonehShawTrace_isSome_of_extremes hn havg0 havgn
  rw [← bonehShawTraceFin_permOfEquiv hb π w, ← hperm_fst, ← hacc, hnone] at hsome
  simp at hsome

/-- Deterministic completeness implies negligible completeness failure for every coalition
sampler and stateful pirate. -/
theorem cfn_completeness_negligible
    (family : List Bool → List Bool → List Bool) {n : ℕ → ℕ} (hn_pos : ∀ d, 1 ≤ n d)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) :
    Negligible fun d =>
      (((ProbComp.eval (coalGen d)).bind fun mask =>
        ((cfnUniformTraitorTracing family n).scheme d).statefulExperiment
          ((cfnUniformTraitorTracing family n).tracer d)
          (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask)
          (uniformPirateToFin (P d)
            (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask))
        |>.map fun o => (mask, o)).toOuterMeasure
        {p | IsCooperative ((cfnUniformTraitorTracing family n).scheme d).enc
          p.2.bk p.2.ciphertexts p.2.answers ∧ p.2.accused = none}).toNNReal := by
  have hzero : (fun d => (((ProbComp.eval (coalGen d)).bind fun mask =>
      ((cfnUniformTraitorTracing family n).scheme d).statefulExperiment
        ((cfnUniformTraitorTracing family n).tracer d)
        (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask)
        (uniformPirateToFin (P d)
          (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask))
      |>.map fun o => (mask, o)).toOuterMeasure
      {p | IsCooperative ((cfnUniformTraitorTracing family n).scheme d).enc
        p.2.bk p.2.ciphertexts p.2.answers ∧ p.2.accused = none}).toNNReal) = fun _ => 0 := by
    funext d
    change (((ProbComp.eval (coalGen d)).bind fun mask =>
        (((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o))
        ).toOuterMeasure
        {p | IsCooperative (cfnScheme family d (n d)).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none}).toNNReal = 0
    have h0 : ((ProbComp.eval (coalGen d)).bind fun mask =>
        (((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o))
        ).toOuterMeasure
        {p | IsCooperative (cfnScheme family d (n d)).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none} = 0 := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_zero_iff]
      intro mask
      rw [PMF.toOuterMeasure_map_apply]
      have hcomp0 := cfn_statefulCompletenessFailure_eq_zero family (d := d) (hn_pos d)
        (one_le_cfnBlockLen (hn_pos d)) (maskToFinset (n d) mask)
        (uniformPirateToFin (P d) (maskToFinset (n d) mask))
      unfold TraitorTracingScheme.statefulCompletenessFailure at hcomp0
      have heq0 : ((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).toOuterMeasure
          {o | IsCooperative (cfnScheme family d (n d)).enc o.bk o.ciphertexts o.answers ∧
            o.accused = none} = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hcomp0 |>.resolve_right (PMF.toOuterMeasure_ne_top _ _)
      simp only [Set.preimage_ofPred_eq, heq0, mul_zero]
    rw [h0, ENNReal.toNNReal_zero]
  rw [hzero, Cslib.Crypto.negligible_iff_coe]
  intro c
  simp


/-! ### 4b. Multi-Key PRF Soundness Proof and Theorem 6.4 -/

/-- Bundled parameters for oracle-PPT ciphertext construction in the CFN soundness reduction. -/
private structure CfnBuildCtx where
  /-- Security parameter (PRF key and nonce bit-length). -/
  d : ℕ
  /-- Number of users. -/
  n : ℕ
  /-- Boneh–Shaw block length. -/
  b : ℕ
  /-- Coalition membership mask. -/
  mask : List Bool
  /-- Concatenated `d`-bit local PRF keys for coalition members. -/
  localKeyWord : List Bool
  /-- Column permutation list of length `(n + 1) * b`. -/
  perm : List ℕ
  /-- Concatenated `d`-bit nonces for all `((n + 1) * b) * n` ciphertext slots. -/
  nonceWord : List Bool

/-- Structure encoding for `CfnBuildCtx`. -/
private enc_structure encCfnBuildCtx : CfnBuildCtx where
  d : encUnary, n : encUnary, b : encUnary, mask : encBits, localKeyWord : encBits,
  perm : encPermList, nonceWord : encBits

/-- Oracle-PPT ciphertext-vector builder for the multi-key PRF reduction: encrypts the permuted
Boneh–Shaw codebook using `localKeyWord` for coalition members (`mask.getD i false = true`) and
the multi-key oracle for honest users (`mask.getD i false = false`). -/
private noncomputable def cfnBuildCiphertexts
    (family : List Bool → List Bool → List Bool)
    (ctx : CfnBuildCtx) : FunctionOracleComp Unit (List (List (List Bool))) :=
  (List.range ((ctx.n + 1) * ctx.b)).mapM fun j =>
    (List.range ctx.n).mapM fun i =>
      if ctx.mask.getD i false then
        let r := BitString.listRow ctx.d (j * ctx.n + i) ctx.nonceWord
        let sk := BitString.listRow ctx.d i ctx.localKeyWord
        pure (r ++ [((family sk r).headD false) ^^ cfnCodebookBit ctx.b ctx.perm i j])
      else
        let r := BitString.listRow ctx.d (j * ctx.n + i) ctx.nonceWord
        let bit := cfnCodebookBit ctx.b ctx.perm i j
        (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
          (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (i, r)))

/-- Coalition key view built directly from `(n, d, mask, localKeyWord)` for the PRF reduction. -/
private def cfnCoalitionViewFromWord (d n : ℕ) (mask localKeyWord : List Bool) :
    List (Option (List Bool)) :=
  (List.range n).map fun i =>
    if mask.getD i false then
      some (encodeUserKey n i (BitString.listRow d i localKeyWord))
    else none

/-- Final false-accusation indicator computed in polynomial time by the PRF distinguisher. -/
private def cfnFalseAccuseIndicator (n b : ℕ) (mask : List Bool) (perm : List ℕ)
    (ans : List Bool) : Bool :=
  match bonehShawTraceNat n b perm ans with
  | none => false
  | some i => !(mask.getD i false)

/-- Multi-key PRF distinguisher realizing the soundness experiment of `cfnUniformTraitorTracing`
against a uniform strict-PPT coalition sampler `coalGen` and stateful pirate `P`. -/
private noncomputable def cfnSoundnessDistinguisher
    (family : List Bool → List Bool → List Bool)
    (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) :
    OracleDistinguisher := fun d _aux => do
  let mask ← ProbOracleComp.sample (coalGen d)
  let localKeyWord ← ProbOracleComp.sample (BitString.sampleList (n d * d))
  let permOpt ← ProbOracleComp.sample (samplePermList (cfnQueryCount n d) d)
  let perm := permOpt.getD (List.range (cfnQueryCount n d))
  let nonceWord ← ProbOracleComp.sample (BitString.sampleList (cfnQueryCount n d * n d * d))
  let cs ← cfnBuildCiphertexts family
    ⟨d, n d, cfnBlockLen n d, mask, localKeyWord, perm, nonceWord⟩
  let ans ← ProbOracleComp.sample (P d (cfnCoalitionViewFromWord d (n d) mask localKeyWord) cs)
  pure (cfnFalseAccuseIndicator (n d) (cfnBlockLen n d) mask perm ans)

private theorem computableInPolyTime_cfnCodebookBit {α : Type} {input : α ↪ List Bool}
    {b i j : α → ℕ} {perm : α → List ℕ}
    (hb : ComputableInPolyTime b input encUnary)
    (hperm : ComputableInPolyTime perm input (encList encUnary))
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => cfnCodebookBit (b a) (perm a) (i a) (j a)) input encBool := by
  have heq : (fun a => cfnCodebookBit (b a) (perm a) (i a) (j a)) =
      fun a => decide (i a < ((perm a)[j a]?.getD 0) / b a) := by
    funext a
    simp [cfnCodebookBit, List.getD_eq_getElem?_getD]
  rw [heq]
  polytime

/-- `cfnFalseAccuseIndicator` is computable in polynomial time. -/
private theorem computableInPolyTime_cfnFalseAccuseIndicator {α : Type} {input : α ↪ List Bool}
    {n b : α → ℕ} {mask ans : α → List Bool} {perm : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hb : ComputableInPolyTime b input encUnary)
    (hmask : ComputableInPolyTime mask input encBits)
    (hperm : ComputableInPolyTime perm input (encList encUnary))
    (hans : ComputableInPolyTime ans input encBits) :
    ComputableInPolyTime
      (fun a => cfnFalseAccuseIndicator (n a) (b a) (mask a) (perm a) (ans a)) input encBool := by
  have hcount : ComputableInPolyTime
      (fun p : α × ℕ => bonehShawBlockCountList (n p.1) (b p.1) (perm p.1) p.2 (ans p.1))
      (encProd input encUnary) encUnary := by
    have heq : (fun p : α × ℕ =>
          bonehShawBlockCountList (n p.1) (b p.1) (perm p.1) p.2 (ans p.1)) =
        fun p => ((List.range ((n p.1 + 1) * b p.1)).filter fun j =>
          decide ((((perm p.1)[j]?.getD 0) / b p.1) = p.2) &&
            ((ans p.1)[j]?.getD false)).length := by
      funext p
      simp [bonehShawBlockCountList, List.getD_eq_getElem?_getD]
    rw [heq]
    polytime
  have htrace : ComputableInPolyTime
      (fun a => bonehShawTraceNat (n a) (b a) (perm a) (ans a))
      input (encSilentOption encUnary) := by
    unfold bonehShawTraceNat
    polytime
  have hind : (fun a => cfnFalseAccuseIndicator (n a) (b a) (mask a) (perm a) (ans a)) =
      fun a =>
        let o := bonehShawTraceNat (n a) (b a) (perm a) (ans a)
        o.isSome && !((mask a)[o.getD 0]?.getD false) := by
    funext a
    unfold cfnFalseAccuseIndicator
    cases bonehShawTraceNat (n a) (b a) (perm a) (ans a) <;> simp [List.getD_eq_getElem?_getD]
  rw [hind]
  polytime

/-- `cfnCoalitionViewFromWord` is computable in polynomial time. -/
private theorem computableInPolyTime_cfnCoalitionViewFromWord {α : Type} {input : α ↪ List Bool}
    {d n : α → ℕ} {mask localKeyWord : α → List Bool}
    (hd : ComputableInPolyTime d input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hmask : ComputableInPolyTime mask input encBits)
    (hkeys : ComputableInPolyTime localKeyWord input encBits) :
    ComputableInPolyTime
      (fun a => cfnCoalitionViewFromWord (d a) (n a) (mask a) (localKeyWord a))
      input (encList (encSilentOption encBits)) := by
  have heq : (fun a => cfnCoalitionViewFromWord (d a) (n a) (mask a) (localKeyWord a)) =
      fun a => (List.range (n a)).map fun i =>
        if (mask a)[i]?.getD false then
          some (BitString.lowBits (Nat.log 2 (n a + 1) + 1) i ++
            BitString.listRow (d a) i (localKeyWord a))
        else none := by
    funext a
    simp [cfnCoalitionViewFromWord, encodeUserKey, cfnIdxWidth, List.getD_eq_getElem?_getD]
  rw [heq]
  have hw : ComputableInPolyTime (fun p : α × ℕ => Nat.log 2 (n p.1 + 1) + 1)
      (encProd input encUnary) encUnary :=
    (ComputableInPolyTime.unary_log_two.comp (by polytime)).unary_add' (.const 1)
  have hibin : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd input encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hlow : ComputableInPolyTime
      (fun p : α × ℕ => BitString.lowBits (Nat.log 2 (n p.1 + 1) + 1) p.2)
      (encProd input encUnary) encBits :=
    ComputableInPolyTime.bitsLow hw hibin
  polytime

/-- `cfnBuildCiphertexts` is oracle-PPT in `CfnBuildCtx`. -/
private theorem isOraclePPTOn_cfnBuildCiphertexts
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn encCfnBuildCtx (encList (encList encBits))
      (cfnBuildCiphertexts family) := by
  have hitem : IsOraclePPTOn (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits
      (fun q : (CfnBuildCtx × ℕ) × ℕ =>
        if q.1.1.mask.getD q.2 false then
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let sk := BitString.listRow q.1.1.d q.2 q.1.1.localKeyWord
          pure (r ++ [((family sk r).headD false) ^^
            cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2])
        else
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let bit := cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2
          (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
            (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (q.2, r)))) := by
    have hcond : ComputableInPolyTime
        (fun q : (CfnBuildCtx × ℕ) × ℕ => decide (q.1.1.mask.getD q.2 false = true))
        (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBool := by
      have heq : (fun q : (CfnBuildCtx × ℕ) × ℕ => decide (q.1.1.mask.getD q.2 false = true)) =
          fun q => (q.1.1.mask[q.2]?.getD false) := by
        funext q
        simp [List.getD_eq_getElem?_getD]
      rw [heq]
      polytime
    have hbit := computableInPolyTime_cfnCodebookBit
      (input := encProd (encProd encCfnBuildCtx encUnary) encUnary)
      (b := fun q : (CfnBuildCtx × ℕ) × ℕ => q.1.1.b)
      (perm := fun q => q.1.1.perm) (i := fun q => q.2) (j := fun q => q.1.2)
      (by polytime) (by polytime) (by polytime) (by polytime)
    have hpure : ComputableInPolyTime
        (fun q : (CfnBuildCtx × ℕ) × ℕ =>
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let sk := BitString.listRow q.1.1.d q.2 q.1.1.localKeyWord
          r ++ [((family sk r).headD false) ^^ cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2])
        (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits := by polytime
    have hreq : ComputableInPolyTime
        (fun q : (CfnBuildCtx × ℕ) × ℕ =>
          encMultiKeyRequest
            (q.2, BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord))
        (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits := by
      unfold encMultiKeyRequest
      polytime
    have horacle : IsOraclePPTOn (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits
        (fun q : (CfnBuildCtx × ℕ) × ℕ =>
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let bit := cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2
          (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
            (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (q.2, r)))) :=
      (IsOraclePPTOn.query_take () hreq (.const 1)).map_with (by polytime)
    exact IsOraclePPTOn.ite hcond hpure.isOraclePPTOn horacle
  have hinner : IsOraclePPTOn (encProd encCfnBuildCtx encUnary) (encList encBits)
      (fun p : CfnBuildCtx × ℕ => (List.range p.1.n).mapM fun i =>
        if p.1.mask.getD i false then
          let r := BitString.listRow p.1.d (p.2 * p.1.n + i) p.1.nonceWord
          let sk := BitString.listRow p.1.d i p.1.localKeyWord
          pure (r ++ [((family sk r).headD false) ^^ cfnCodebookBit p.1.b p.1.perm i p.2])
        else
          let r := BitString.listRow p.1.d (p.2 * p.1.n + i) p.1.nonceWord
          let bit := cfnCodebookBit p.1.b p.1.perm i p.2
          (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
            (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (i, r)))) :=
    IsOraclePPTOn.mapMWith (by polytime) hitem
  exact IsOraclePPTOn.mapMWith (by polytime) hinner

private abbrev encDistStep1 := encProd encUnary encBits
private abbrev encDistStep2 := encProd encDistStep1 encBits
private abbrev encDistStep3 := encProd encDistStep2 encBits
private abbrev encDistStep4 := encProd encDistStep3 (encSilentOption (encList encUnary))
private abbrev encDistStep5 := encProd encDistStep4 encBits
private abbrev encDistStep6 := encProd encDistStep5 (encList (encList encBits))

private theorem isOraclePPT_cfnSoundnessDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary)
    {coalGen : ℕ → ProbComp (List Bool)} (hcoal : IsPPTOn encUnary encBits coalGen)
    {P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)}
    (hP : IsPPTOn (encStatefulPirateInput (encList encBits)) encBits (fun x => P x.1 x.2.1 x.2.2)) :
    IsOraclePPT encBool (cfnSoundnessDistinguisher family n coalGen P) := by
  have hb := computableInPolyTime_cfnBlockLen hn
  have hk := computableInPolyTime_cfnQueryCount hn
  have hbuild := isOraclePPTOn_cfnBuildCiphertexts hfamily
  have h1 : IsOraclePPTOn (Operation := Unit) encDistStep1 encBits
      (fun x => ProbOracleComp.sample (coalGen x.1)) :=
    (hcoal.preprocess (by polytime)).isOraclePPTOn (Operation := Unit)
  have h2 : IsOraclePPTOn (Operation := Unit) encDistStep2 encBits
      (fun x => ProbOracleComp.sample (BitString.sampleList (n x.1.1 * x.1.1))) :=
    (by realize_ppt : IsPPTOn encDistStep2 encBits
      (fun x => BitString.sampleList (n x.1.1 * x.1.1))).isOraclePPTOn (Operation := Unit)
  have h3 : IsOraclePPTOn (Operation := Unit) encDistStep3 (encSilentOption (encList encUnary))
      (fun x => ProbOracleComp.sample
        (samplePermList (cfnQueryCount n x.1.1.1) x.1.1.1)) :=
    (isPPTOn_samplePermList (by polytime) (by polytime)).isOraclePPTOn
      (Operation := Unit)
  have h4 : IsOraclePPTOn (Operation := Unit) encDistStep4 encBits
      (fun x => ProbOracleComp.sample
        (BitString.sampleList (cfnQueryCount n x.1.1.1.1 * n x.1.1.1.1 * x.1.1.1.1))) :=
    (by realize_ppt : IsPPTOn encDistStep4 encBits
      (fun x => BitString.sampleList
        (cfnQueryCount n x.1.1.1.1 * n x.1.1.1.1 * x.1.1.1.1))).isOraclePPTOn (Operation := Unit)
  have h5 : IsOraclePPTOn (Operation := Unit) encDistStep5 (encList (encList encBits))
      (fun x => cfnBuildCiphertexts family
        ⟨x.1.1.1.1.1, n x.1.1.1.1.1, cfnBlockLen n x.1.1.1.1.1, x.1.1.1.2, x.1.1.2,
          x.1.2.getD (List.range (cfnQueryCount n x.1.1.1.1.1)), x.2⟩) :=
    hbuild.preprocess (by polytime)
  have h6 : IsOraclePPTOn (Operation := Unit) encDistStep6 encBits
      (fun x => ProbOracleComp.sample
        (P x.1.1.1.1.1.1
          (cfnCoalitionViewFromWord x.1.1.1.1.1.1 (n x.1.1.1.1.1.1) x.1.1.1.1.2 x.1.1.1.2)
          x.2)) := by
    have hview := computableInPolyTime_cfnCoalitionViewFromWord (input := encDistStep6)
      (d := fun x => x.1.1.1.1.1.1) (n := fun x => n x.1.1.1.1.1.1)
      (mask := fun x => x.1.1.1.1.2) (localKeyWord := fun x => x.1.1.1.2)
      (by polytime) (by polytime) (by polytime) (by polytime)
    exact (hP.preprocess
      (prepare := fun x : ((((((ℕ × List Bool) × List Bool) × List Bool) × Option (List ℕ)) ×
          List Bool) × List (List (List Bool))) =>
        (x.1.1.1.1.1.1,
          cfnCoalitionViewFromWord x.1.1.1.1.1.1 (n x.1.1.1.1.1.1) x.1.1.1.1.2 x.1.1.1.2,
          x.2)) (by polytime)).isOraclePPTOn (Operation := Unit)
  have h7 := computableInPolyTime_cfnFalseAccuseIndicator
    (input := encProd encDistStep6 encBits)
    (n := fun x => n x.1.1.1.1.1.1.1) (b := fun x => cfnBlockLen n x.1.1.1.1.1.1.1)
    (mask := fun x => x.1.1.1.1.1.2)
    (perm := fun x => x.1.1.1.2.getD (List.range (cfnQueryCount n x.1.1.1.1.1.1.1)))
    (ans := fun x => x.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact h1.bind_with (h2.bind_with (h3.bind_with (h4.bind_with (h5.bind_with
    (h6.bind_with (h7.isOraclePPTOn (Operation := Unit)))))))

private theorem evalWith_mapM_pure {α β : Type} {Operation : Type}
    (O : Operation × List Bool → PMF (List Bool))
    (xs : List α) (prog : α → FunctionOracleComp Operation β) (g : α → β)
    (hpure : ∀ x ∈ xs,
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle O) (prog x) =
        PMF.pure (g x)) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle O) (xs.mapM prog) =
      PMF.pure (xs.map g) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, OracleComp.evalWith_bind,
      hpure x (List.mem_cons_self ..), PMF.pure_bind,
      ih (fun y hy => hpure y (List.mem_cons_of_mem _ hy)), OracleComp.evalWith_pure,
      List.map_cons]

private theorem evalWith_cfnBuildCiphertexts_pure
    (family : List Bool → List Bool → List Bool)
    (f : Unit × List Bool → List Bool) (d n b : ℕ)
    (mask localKeyWord : List Bool) (perm : List ℕ) (nonceWord : List Bool) :
    OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool => PMF.pure (f req))
        (cfnBuildCiphertexts family ⟨d, n, b, mask, localKeyWord, perm, nonceWord⟩) =
      PMF.pure (List.ofFn fun j : Fin ((n + 1) * b) => List.ofFn fun i : Fin n =>
        let r := BitString.listRow d (j.val * n + i.val) nonceWord
        let bit := cfnCodebookBit b perm i.val j.val
        if mask.getD i.val false then
          r ++ [((family (BitString.listRow d i.val localKeyWord) r).headD false) ^^ bit]
        else
          r ++ [((f ((), encMultiKeyRequest (i.val, r))).headD false) ^^ bit]) := by
  unfold cfnBuildCiphertexts
  rw [evalWith_mapM_pure _ _ _ (fun j => (List.range n).map fun i =>
        let r := BitString.listRow d (j * n + i) nonceWord
        let bit := cfnCodebookBit b perm i j
        if mask.getD i false then
          r ++ [((family (BitString.listRow d i localKeyWord) r).headD false) ^^ bit]
        else
          r ++ [((f ((), encMultiKeyRequest (i, r))).headD false) ^^ bit])]
  · congr 1
    rw [List.map_range_eq_ofFn]
    congr 1
    funext j
    rw [List.map_range_eq_ofFn]
  · intro j _
    refine evalWith_mapM_pure _ _ _ _ fun i _ => ?_
    dsimp only
    by_cases hm : mask.getD i false = true
    · simp only [ite_eq_left hm, OracleComp.evalWith_pure]
    · simp only [ite_eq_right hm, OracleComp.evalWith_eq_interpret, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, PMF.monad_map_eq_map, PMF.pure_map]
      cases f ((), encMultiKeyRequest (i, BitString.listRow d (j * n + i) nonceWord)) <;> rfl

private theorem bonehShawBlockCountList_ofFn_getD {n b : ℕ} (perm : List ℕ) (k : ℕ)
    (ans : List Bool) :
    bonehShawBlockCountList n b perm k
        (List.ofFn fun j : Fin ((n + 1) * b) => ans.getD j.val false) =
      bonehShawBlockCountList n b perm k ans := by
  unfold bonehShawBlockCountList
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hlt := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, hlt]

private theorem cfnFalseAccuseIndicator_eq_decide {n b : ℕ} (mask : List Bool) (perm : List ℕ)
    (ans : List Bool) :
    cfnFalseAccuseIndicator n b mask perm ans =
      decide (∃ i : Fin n, i ∉ maskToFinset n mask ∧
        bonehShawTraceFin n b perm (fun j => ans.getD j.val false) = some i) := by
  have hnat : bonehShawTraceNat n b perm ans =
      (bonehShawTraceFin n b perm (fun j => ans.getD j.val false)).map Fin.val := by
    rw [← bonehShawTraceNat_eq_map_fin]
    unfold bonehShawTraceNat
    congr 1
    funext i
    simp only [bonehShawBlockCountList_ofFn_getD]
  unfold cfnFalseAccuseIndicator
  rw [hnat]
  cases h : bonehShawTraceFin n b perm (fun j => ans.getD j.val false) with
  | none => simp
  | some i =>
    simp only [Option.map_some, Option.some.injEq, maskToFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases hm : mask.getD i.val false
    · simp only [List.getD_eq_getElem?_getD] at hm ⊢
      simp [hm]
    · simp only [List.getD_eq_getElem?_getD] at hm ⊢
      simp [hm]

private theorem cfnCoalitionViewFromWord_eq {d n : ℕ} (mask : List Bool) (sks : Fin n → BitString d)
    (localKeyWord : List Bool)
    (hsk : ∀ i : Fin n, BitString.listRow d i.val localKeyWord = List.ofFn (sks i)) :
    cfnCoalitionViewFromWord d n mask localKeyWord =
      coalitionView (maskToFinset n mask)
        (fun i => encodeUserKey n i.val (List.ofFn (sks i))) := by
  unfold cfnCoalitionViewFromWord coalitionView
  rw [List.map_range_eq_ofFn]
  congr 1
  funext i
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, hsk i]

private def swapMaskKeys {m d : ℕ} (mask : List Bool) :
    Equiv.Perm ((Fin m → BitString d) × (Fin m → BitString d)) where
  toFun p :=
    (fun i => if mask.getD i.val false then p.2 i else p.1 i,
     fun i => if mask.getD i.val false then p.1 i else p.2 i)
  invFun p :=
    (fun i => if mask.getD i.val false then p.2 i else p.1 i,
     fun i => if mask.getD i.val false then p.1 i else p.2 i)
  left_inv p := by
    ext i b <;> dsimp <;> cases mask.getD i.val false <;> simp
  right_inv p := by
    ext i b <;> dsimp <;> cases mask.getD i.val false <;> simp

private theorem uniform_swapMaskKeys_bind {m d : ℕ} {α : Type*} (mask : List Bool)
    (cont : (Fin m → BitString d) → PMF α) :
    ((PMF.uniformOfFintype (Fin m → BitString d)).bind fun oracleKeys =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun localKeys =>
        cont (fun i => if mask.getD i.val false then localKeys i else oracleKeys i)) =
      (PMF.uniformOfFintype (Fin m → BitString d)).bind cont := by
  have hprod : PMF.uniformOfFintype ((Fin m → BitString d) × (Fin m → BitString d)) =
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun a =>
        (PMF.uniformOfFintype (Fin m → BitString d)).map fun b => (a, b) :=
    (Probability.PMF.uniformOfFintype_prod _ _).symm
  have hinv := PMF.uniformOfFintype_map_equiv (swapMaskKeys (m := m) (d := d) mask)
  have hsw :
      ((PMF.uniformOfFintype ((Fin m → BitString d) × (Fin m → BitString d))).map
        (swapMaskKeys mask)).bind (fun p => cont p.1) =
      (PMF.uniformOfFintype (Fin m → BitString d)).bind cont := by
    rw [hinv, hprod, PMF.bind_bind]
    congr 1
    funext sks
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_const]
  rw [← hsw, hprod, PMF.map_bind, PMF.bind_bind]
  congr 1
  funext oracleKeys
  rw [PMF.map_comp, PMF.bind_map]
  rfl

private theorem uniformList_map_curry_nonces (k m d : ℕ) :
    (BitString.uniformList (k * m * d)).map
        ((Equiv.curry (Fin k) (Fin m) (BitString d)) ∘
          fun w p => BitString.ofList d (BitString.listRow d (finProdFinEquiv p).val w)) =
      PMF.uniformOfFintype (Fin k → Fin m → BitString d) := by
  rw [← PMF.map_comp, BitString.uniformList_map_listRow_equiv (finProdFinEquiv (m := k) (n := m)) d,
    PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin k) (Fin m) (BitString d))]

private theorem listRow_nonce_eq_ofFn {k m d : ℕ} (nonceWord : List Bool) (j : Fin k) (i : Fin m) :
    BitString.listRow d (j.val * m + i.val) nonceWord =
      List.ofFn (BitString.ofList d
        (BitString.listRow d (finProdFinEquiv (j, i)).val nonceWord)) := by
  have heval : (finProdFinEquiv (j, i)).val = j.val * m + i.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [heval]
  exact (BitString.ofFn_ofList (BitString.length_listRow d _ nonceWord)).symm

private theorem toOuterMeasure_cfnFalseAccuse_eq {m b : ℕ} {α : Type*}
    (mask : List Bool) (perm : List ℕ) (μ : PMF (List Bool))
    (g : List Bool → α) (E : Set α)
    (hE : ∀ ans : List Bool,
      g ans ∈ E ↔
        ∃ i : Fin m, i ∉ maskToFinset m mask ∧
          bonehShawTraceFin m b perm (fun j => ans.getD j.val false) = some i) :
    μ.toOuterMeasure ((fun ans => cfnFalseAccuseIndicator m b mask perm ans) ⁻¹' {true}) =
      ∑' ans : List Bool, μ ans * (PMF.pure (g ans)).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun ans => ?_
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases hacc : ∃ i : Fin m, i ∉ maskToFinset m mask ∧
      bonehShawTraceFin m b perm (fun j => ans.getD j.val false) = some i
  · have hmemL : ans ∈ (fun a => cfnFalseAccuseIndicator m b mask perm a) ⁻¹' {true} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, cfnFalseAccuseIndicator_eq_decide,
        decide_eq_true_eq]
      exact hacc
    rw [Set.indicator_of_mem hmemL, ite_eq_left ((hE ans).mpr hacc), mul_one]
  · have hmemL : ans ∉ (fun a => cfnFalseAccuseIndicator m b mask perm a) ⁻¹' {true} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, cfnFalseAccuseIndicator_eq_decide,
        decide_eq_true_eq]
      exact hacc
    rw [Set.indicator_of_notMem hmemL, ite_eq_right (mt (hE ans).mp hacc), mul_zero]

/-- Exact evaluation law of the real multi-key PRF game on `cfnSoundnessDistinguisher`. -/
private theorem eval_prfPolyMultiRealGame_cfn
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) (d : ℕ) :
    let m := n d
    let b := cfnBlockLen n d
    let k := (m + 1) * b
    ProbComp.eval (prfPolyMultiRealGame id n family
      (cfnSoundnessDistinguisher family n coalGen P) d) =
    (ProbComp.eval (coalGen d)).bind fun mask =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
        (ProbComp.eval (samplePermList k d)).bind fun permOpt =>
          let perm := permOpt.getD (List.range k)
          (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
            let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
              List.ofFn (rs j i) ++
                [((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                  cfnCodebookBit b perm i.val j.val]
            (ProbComp.eval (P d
              (coalitionView (maskToFinset m mask)
                (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
              (List.ofFn cs))).map fun ans =>
              cfnFalseAccuseIndicator m b mask perm ans := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  rw [eval_prfPolyMultiRealGame]
  simp only [← OracleComp.evalWith_eq_interpret, cfnSoundnessDistinguisher, id_eq,
    OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    BitString.eval_sampleList, OracleComp.evalWith_pure, evalWith_cfnBuildCiphertexts_pure,
    PMF.pure_bind, pmf_norm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun mask => ?_)
  conv_rhs => rw [← uniform_swapMaskKeys_bind mask]
  refine congrArg (PMF.bind _) (funext fun oracleKeys => ?_)
  conv_rhs => rw [← BitString.uniformList_map_listRow_equiv (.refl (Fin m)) d, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun localKeyWord _ => ?_
  refine congrArg (PMF.bind _) (funext fun permOpt => ?_)
  conv_rhs => rw [← uniformList_map_curry_nonces k m d, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun nonceWord _ => ?_
  have hlk_row (i : Fin m) :
      BitString.listRow d i.val localKeyWord =
        List.ofFn (BitString.ofList d (BitString.listRow d i.val localKeyWord)) :=
    (BitString.ofFn_ofList (BitString.length_listRow d i.val localKeyWord)).symm
  have hview : cfnCoalitionViewFromWord d m mask localKeyWord =
      coalitionView (maskToFinset m mask) (fun i =>
        encodeUserKey m i.val (List.ofFn (if mask.getD i.val false then
          BitString.ofList d (BitString.listRow d i.val localKeyWord) else oracleKeys i))) := by
    rw [cfnCoalitionViewFromWord_eq mask _ localKeyWord hlk_row]
    refine congrArg List.ofFn (funext fun i => ?_)
    by_cases hm : i ∈ maskToFinset m mask
    · simp only [ite_eq_left hm, ite_eq_left (Finset.mem_filter.mp hm).2]
    · simp only [ite_eq_right hm]
  rw [hview]
  refine congrArg (PMF.map _) (congrArg ProbComp.eval (congrArg (P d _)
    (congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun i => ?_)))))
  simp only [Function.comp_def, Equiv.curry_apply, Function.curry_apply, Equiv.refl_apply]
  rw [← listRow_nonce_eq_ofFn nonceWord j i]
  by_cases hm : mask.getD i.val false = true
  · simp only [ite_eq_left hm, ← hlk_row i]
    rfl
  · simp only [ite_eq_right hm, decodeMultiKeyRequest_encode, i.isLt,
      ↓reduceDIte, prfOracle, BitString.length_listRow, ↓reduceIte, Fin.eta]
    rfl

/-- **Hop 0**: the real multi-key PRF game on `cfnSoundnessDistinguisher` has success probability
identically equal to the soundness failure probability of `cfnUniformTraitorTracing`. -/
private theorem succProbability_prfPolyMultiRealGame_cfn
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) (d : ℕ) :
    Game.succProbability
        (ProbComp.eval (prfPolyMultiRealGame id n family
          (cfnSoundnessDistinguisher family n coalGen P) d)) =
      (((ProbComp.eval (coalGen d)).bind fun mask =>
        ((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | ∃ i ∉ maskToFinset (n d) p.1, p.2.accused = some i}).toNNReal := by
  rw [Game.succProbability, eval_prfPolyMultiRealGame_cfn, ← PMF.toOuterMeasure_apply_singleton]
  congr 1
  simp only [TraitorTracingScheme.statefulExperiment, cfnScheme, cfnTracer, uniformPirateToFin,
    coalitionView, dite_eq_ite, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_map,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply, Function.comp_def]
  refine tsum_congr fun mask => congrArg _ <| tsum_congr fun sks => congrArg _ <|
    tsum_congr fun permOpt => congrArg _ <| tsum_congr fun rs => congrArg _ ?_
  refine toOuterMeasure_cfnFalseAccuse_eq mask
    (permOpt.getD (List.range ((n d + 1) * cfnBlockLen n d))) _ _ _ fun _ => ?_
  rfl

/-- Pointwise nonce-collision bound: for `j₁ ≠ j₂` and any `i`, uniform `d`-bit nonces collide
at `(j₁, i)` and `(j₂, i)` with probability `(2 ^ d : ℝ≥0∞)⁻¹`. -/
private theorem prob_nonce_pair_eq {k m d : ℕ} (i : Fin m) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).toOuterMeasure
      {rs | rs j₁ i = rs j₂ i} = ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ := by
  have heq := PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin k) (Fin m) (BitString d))
  rw [← heq, PMF.toOuterMeasure_map_apply]
  have hpair := Probability.PMF.toOuterMeasure_uniformOfFintype_pi_eq_pair
    (ι := Fin k × Fin m) (α := BitString d) (r₀ := (j₁, i)) (r₁ := (j₂, i))
    (fun h => hne (congrArg Prod.fst h))
  simpa [Equiv.curry, BitString] using hpair

/-- Union bound for nonce collisions across all `m` users and `k` queries:
`Pr[∃ i j₁ j₂, j₁ ≠ j₂ ∧ rs j₁ i = rs j₂ i] ≤ (m * k ^ 2 : ℝ) / 2 ^ d`. -/
private theorem prob_not_injective_nonces_le (k m d : ℕ) :
    ((PMF.uniformOfFintype (Fin k → Fin m → BitString d)).toOuterMeasure
      {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)}).toReal ≤
      (m : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ d := by
  let idx : Finset (Fin m × Fin k × Fin k) := Finset.univ.filter fun t => t.2.1 ≠ t.2.2
  let B (t : Fin m × Fin k × Fin k) : Set (Fin k → Fin m → BitString d) :=
    {rs | rs t.2.1 t.1 = rs t.2.2 t.1}
  have hle := Probability.PMF.toOuterMeasure_toReal_le_card_mul
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)) idx B
    (E := {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)})
    (fun rs hrs => by
      push Not at hrs
      obtain ⟨i, hni⟩ := hrs
      rw [Function.Injective] at hni
      push Not at hni
      obtain ⟨j₁, j₂, heq, hne⟩ := hni
      exact ⟨(i, j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩)
    (c := ((2 : ℝ) ^ d)⁻¹) (fun t ht => by
      have hne := (Finset.mem_filter.mp ht).2
      rw [prob_nonce_pair_eq t.1 hne, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
        Nat.cast_ofNat])
  have hcard : (idx.card : ℝ) ≤ (m : ℝ) * (k : ℝ) ^ 2 := by
    have h1 : idx.card ≤ m * k * k := by
      have := Finset.card_le_univ idx
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      linarith [mul_assoc m k k]
    have h2 : (idx.card : ℝ) ≤ ((m * k * k : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [show (m : ℝ) * (k : ℝ) ^ 2 = (m : ℝ) * (k : ℝ) * (k : ℝ) by ring]
  refine hle.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **Non-adaptive OTP pushforward**: if `0 < d` and for every user `i` the nonces `j ↦ rs j i`
are pairwise distinct, then evaluating `m` independent uniform random functions at `(i, rs j i)`
and XORing bit `0` with any fixed matrix `B : Fin k → Fin m → Bool` produces the exact uniform
distribution `PMF.uniformOfFintype (Fin k → Fin m → Bool)`. -/
private theorem map_uniform_tables_eq_uniform_pads {k m d : ℕ} (hd : 0 < d)
    {rs : Fin k → Fin m → BitString d}
    (hinj : ∀ i : Fin m, Function.Injective (fun j => rs j i))
    (B : Fin k → Fin m → Bool) :
    (PMF.uniformOfFintype (Fin m → BitString d → BitString d)).map
        (fun tables j i => (tables i (rs j i) ⟨0, hd⟩) ^^ B j i) =
      PMF.uniformOfFintype (Fin k → Fin m → Bool) := by
  let bz : Bool ≃ ZMod 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun z => decide (z = 1)
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun z => by fin_cases z <;> rfl }
  let eDom : ((Fin m × BitString d × Fin d) → ZMod 2) ≃ (Fin m → BitString d → BitString d) :=
    { toFun := fun f i x idx => bz.symm (f (i, x, idx))
      invFun := fun t p => bz (t p.1 p.2.1 p.2.2)
      left_inv := fun f => funext fun ⟨i, x, idx⟩ => by simp
      right_inv := fun t => funext fun i => funext fun x => funext fun idx => by simp }
  let g : (Fin k × Fin m) → (Fin m × BitString d × Fin d) := fun p => (p.2, rs p.1 p.2, ⟨0, hd⟩)
  have hg : Function.Injective g := fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h => by
    have hi : i₁ = i₂ := congrArg Prod.fst h
    subst hi
    exact Prod.ext (hinj i₁ (congrArg (fun p => p.2.1) h)) rfl
  let eOut : ((Fin k × Fin m) → ZMod 2) ≃ (Fin k → Fin m → Bool) :=
    { toFun := fun f j i => bz.symm (f (j, i)) ^^ B j i
      invFun := fun p q => bz (p q.1 q.2 ^^ B q.1 q.2)
      left_inv := fun f => funext fun ⟨j, i⟩ => by simp
      right_inv := fun p => funext fun j => funext fun i => by simp }
  rw [← PMF.uniformOfFintype_map_equiv eDom, PMF.map_comp]
  have hcomp :
      ((fun tables : Fin m → BitString d → BitString d =>
          fun j i => (tables i (rs j i) ⟨0, hd⟩) ^^ B j i) ∘ eDom) =
        eOut ∘ (fun f : (Fin m × BitString d × Fin d) → ZMod 2 => f ∘ g) := by
    funext f j i
    rfl
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_comp hg,
    PMF.uniformOfFintype_map_equiv eOut]

/-- OTP hybrid experiment (Hop 2): replaces all honest-user ciphertexts (`i ∉ S`) with independent
uniform random bits `pads j i`, completely independent of the permuted Boneh–Shaw codebook bits
for `i ∉ S`. -/
private noncomputable def cfnOTPExperiment
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    (d : ℕ) : PMF Bool :=
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  (ProbComp.eval (coalGen d)).bind fun mask =>
    (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
      (ProbComp.eval (samplePermList k d)).bind fun permOpt =>
        let perm := permOpt.getD (List.range k)
        (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
          (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
            let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
              List.ofFn (rs j i) ++
                [if mask.getD i.val false then
                  ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                    cfnCodebookBit b perm i.val j.val
                else pads j i]
            (ProbComp.eval (P d
              (coalitionView (maskToFinset m mask)
                (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
              (List.ofFn cs))).map fun ans =>
              cfnFalseAccuseIndicator m b mask perm ans

/-- Law of the ideal multi-key PRF game on `cfnSoundnessDistinguisher` for `0 < d`, with all
randomness reordered so the uniform random functions appear inside the nonce draw. -/
private theorem eval_prfPolyMultiIdealGame_cfn
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    {d : ℕ} (hd : 0 < d) :
    let m := n d
    let b := cfnBlockLen n d
    let k := (m + 1) * b
    ProbComp.eval (prfPolyMultiIdealGame id id n
      (cfnSoundnessDistinguisher family n coalGen P) d) =
    (ProbComp.eval (coalGen d)).bind fun mask =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
        (ProbComp.eval (samplePermList k d)).bind fun permOpt =>
          let perm := permOpt.getD (List.range k)
          (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
            ((PMF.uniformOfFintype (Fin m → BitString d → BitString d)).map
              (fun tables j i => (tables i (rs j i) ⟨0, hd⟩) ^^
                cfnCodebookBit b perm i.val j.val)).bind fun pads =>
              let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
                List.ofFn (rs j i) ++
                  [if mask.getD i.val false then
                    ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                      cfnCodebookBit b perm i.val j.val
                  else pads j i]
              (ProbComp.eval (P d
                (coalitionView (maskToFinset m mask)
                  (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
                (List.ofFn cs))).map fun ans =>
                cfnFalseAccuseIndicator m b mask perm ans := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  simp only [prfPolyMultiIdealGame, cfnSoundnessDistinguisher, id_eq, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.eval_run, ProbComp.eval_pure,
    ← OracleComp.evalWith_eq_interpret, OracleComp.evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, BitString.eval_sampleList,
    OracleComp.evalWith_pure, evalWith_cfnBuildCiphertexts_pure, PMF.pure_bind, pmf_norm]
  rw [PMF.bind_comm]
  congr 1
  funext mask
  rw [← BitString.uniformList_map_listRow_equiv (.refl (Fin m)) d, PMF.bind_comm]
  simp only [PMF.bind_map, Function.comp_def, Equiv.refl_apply]
  refine PMF.bind_congr_on_support _ _ _ fun localKeyWord _ => ?_
  rw [PMF.bind_comm]
  congr 1
  funext permOpt
  rw [← uniformList_map_curry_nonces k m d, PMF.bind_comm]
  simp only [PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun nonceWord _ => ?_
  congr 1
  funext tables
  have hlk_row (i : Fin m) : BitString.listRow d i.val localKeyWord =
      List.ofFn (BitString.ofList d (BitString.listRow d i.val localKeyWord)) :=
    (BitString.ofFn_ofList (BitString.length_listRow d i.val localKeyWord)).symm
  rw [cfnCoalitionViewFromWord_eq mask _ localKeyWord hlk_row]
  refine congrArg (PMF.map _) (congrArg ProbComp.eval (congrArg (P d _) ?_))
  congr 1
  funext j
  congr 1
  funext i
  simp only [Equiv.curry_apply, Function.curry_apply]
  rw [← listRow_nonce_eq_ofFn nonceWord j i]
  by_cases hm : mask.getD i.val false = true
  · simp only [ite_eq_left hm, ← hlk_row i]
    rfl
  · simp only [ite_eq_right hm, decodeMultiKeyRequest_encode, i.isLt,
      ↓reduceDIte, randomFunctionOracle, BitString.length_listRow, ↓reduceIte, Fin.eta]
    have hhead : (List.ofFn (tables i (BitString.ofList d
        (BitString.listRow d (j.val * m + i.val) nonceWord)))).headD false =
        tables i (BitString.ofList d (BitString.listRow d (finProdFinEquiv (j, i)).val nonceWord))
          ⟨0, hd⟩ := by
      have heval : (finProdFinEquiv (j, i)).val = j.val * m + i.val := by
        simp only [finProdFinEquiv, Equiv.coe_fn_mk]
        ring
      rw [heval]
      cases d with
      | zero => omega
      | succ d' => simp [List.ofFn_succ]
    rw [hhead]
    rfl

/-- **Hop 1 → 2**: the ideal multi-key PRF game success probability exceeds `cfnOTPExperiment` by
at most the nonce-collision probability `(n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / 2 ^ d`. -/
private theorem succProbability_prfPolyMultiIdealGame_le_otp
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    {d : ℕ} (hn : 1 ≤ n d) :
    (Game.succProbability
        (ProbComp.eval (prfPolyMultiIdealGame id id n
          (cfnSoundnessDistinguisher family n coalGen P) d)) : ℝ) ≤
      (Game.succProbability (cfnOTPExperiment family n coalGen P d) : ℝ) +
        (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n
        (cfnSoundnessDistinguisher family n coalGen P) 0)) : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one _
    have hm1 : (1 : ℝ) ≤ (n 0 : ℝ) := by exact_mod_cast hn
    have hk1 : (1 : ℝ) ≤ (cfnQueryCount n 0 : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (one_le_cfnBlockLen hn)
    have hnn : (0 : ℝ) ≤ (Game.succProbability (cfnOTPExperiment family n coalGen P 0) : ℝ) :=
      NNReal.coe_nonneg _
    rw [pow_zero, div_one]
    nlinarith
  · have hclose : CloseTo
        (ProbComp.eval (prfPolyMultiIdealGame id id n
          (cfnSoundnessDistinguisher family n coalGen P) d))
        (cfnOTPExperiment family n coalGen P d)
        ((PMF.uniformOfFintype (Fin k → Fin m → BitString d)).toOuterMeasure
          {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)}) := by
      rw [eval_prfPolyMultiIdealGame_cfn family n coalGen P hd, cfnOTPExperiment]
      refine CloseTo.bind_right _ fun mask _ => CloseTo.bind_right _ fun sks _ =>
        CloseTo.bind_right _ fun permOpt _ => ?_
      let bad : Set (Fin k → Fin m → BitString d) :=
        {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)}
      let perm := permOpt.getD (List.range k)
      let contPads (rs : Fin k → Fin m → BitString d) (pads : Fin k → Fin m → Bool) : PMF Bool :=
        let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
          List.ofFn (rs j i) ++
            [if mask.getD i.val false then
              ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                cfnCodebookBit b perm i.val j.val
            else pads j i]
        (ProbComp.eval (P d
          (coalitionView (maskToFinset m mask)
            (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
          (List.ofFn cs))).map fun ans => cfnFalseAccuseIndicator m b mask perm ans
      intro E
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply,
        ← tsum_add]
      refine tsum_le_tsum fun rs => ?_
      by_cases hbad : rs ∈ bad
      · rw [Set.indicator_of_mem hbad]
        exact (mul_le_of_le_one_right zero_le (PMF.toOuterMeasure_le_one _ E)).trans le_add_self
      · rw [Set.indicator_of_notMem hbad, add_zero]
        exact le_of_eq (congrArg (fun ν : PMF (Fin k → Fin m → Bool) =>
          (PMF.uniformOfFintype (Fin k → Fin m → BitString d)) rs *
            (ν.bind (contPads rs)).toOuterMeasure E)
          (map_uniform_tables_eq_uniform_pads hd (not_not.mp hbad)
            (fun j i => cfnCodebookBit b perm i.val j.val)))
    have hE := hclose {true}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hE
    ennreal_to_real at hE
    have hcoll := prob_not_injective_nonces_le k m d
    have hkq : (m : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ d =
        (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d := rfl
    linarith [Game.coe_succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n
        (cfnSoundnessDistinguisher family n coalGen P) d)),
      Game.coe_succProbability (cfnOTPExperiment family n coalGen P d)]

/-- Exact Boneh–Shaw fingerprinting reduction for fixed `(mask, sks)` under an ideal uniform
column permutation (used in Hop 2 → 3). -/
private theorem cfnOTP_idealPerm_le_bonehShaw
    (family : List Bool → List Bool → List Bool) {d m b : ℕ} (hb : 1 ≤ b)
    (P : List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    (mask : List Bool) (sks : Fin m → BitString d) :
    let k := (m + 1) * b
    (((PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun π => some (permOfEquiv π)).bind
      fun permOpt =>
        let perm := permOpt.getD (List.range k)
        (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
          (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
            let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
              List.ofFn (rs j i) ++
                [if mask.getD i.val false then
                  ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                    cfnCodebookBit b perm i.val j.val
                else pads j i]
            (ProbComp.eval (P
              (coalitionView (maskToFinset m mask)
                (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
              (List.ofFn cs))).map fun ans =>
              cfnFalseAccuseIndicator m b mask perm ans).toOuterMeasure {true} ≤
      ENNReal.ofReal ((m : ℝ) * Real.exp (-(b : ℝ) / (2 * (m : ℝ) ^ 2))) := by
  let k := (m + 1) * b
  set S := maskToFinset m mask
  let P_fp : (S → Fin k → Bool) → PMF (Fin k → Bool) := fun C_S =>
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
      (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
        let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
          List.ofFn (rs j i) ++
            [if hi : i ∈ S then
              ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^ C_S ⟨i, hi⟩ j
            else pads j i]
        (ProbComp.eval (P (coalitionView S (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
          (List.ofFn cs))).map fun ans j => ans.getD j.val false
  refine le_of_eq_of_le ?_ ((ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _)
    (by positivity)).mpr ((bonehShawCode_isStronglySecure hb).soundness S P_fp))
  rw [PMF.bind_map, ← PMF.uniformOfFintype_map_equiv (Equiv.inv (Equiv.Perm (Fin k))),
    PMF.bind_map]
  simp only [FingerprintingCode.experiment, bonehShawCode, bonehShawGen_eq_map, PMF.bind_map,
    PMF.pure_map, PMF.bind_bind, P_fp, Function.comp_def, Option.getD_some,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine tsum_congr fun π => congrArg _ <| tsum_congr fun rs => congrArg _ <|
    tsum_congr fun pads => congrArg _ ?_
  have hcs :
      (List.ofFn fun j : Fin k => List.ofFn fun i : Fin m =>
        List.ofFn (rs j i) ++
          [if mask.getD i.val false then
            ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
              cfnCodebookBit b (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π)) i.val j.val
          else pads j i]) =
      (List.ofFn fun j : Fin k => List.ofFn fun i : Fin m =>
        List.ofFn (rs j i) ++
          [if hi : i ∈ S then
            ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
              coalitionSubmatrix (permuteCodebookCols (bonehShawBaseMatrix m b) π) S ⟨i, hi⟩ j
          else pads j i]) := by
    refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun i => ?_))
    have hbit :
        cfnCodebookBit b (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π)) i.val j.val =
        permuteCodebookCols (bonehShawBaseMatrix m b) π i j := by
      simpa [Equiv.Perm.inv_def] using cfnCodebookBit_permOfEquiv π.symm i j
    by_cases hi : i ∈ S
    · simp only [ite_eq_left (Finset.mem_filter.mp hi).2, dite_eq_left hi, hbit,
        coalitionSubmatrix]
    · have hm : ¬ mask.getD i.val false = true := fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp only [ite_eq_right hm, dite_eq_right hi]
  rw [hcs]
  refine toOuterMeasure_cfnFalseAccuse_eq mask
    (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π)) _ _ _ fun ans => ?_
  have htr : bonehShawTraceFin m b (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π))
        (fun j => ans.getD j.val false) =
      bonehShawTrace m b (permuteCodebookCols (bonehShawBaseMatrix m b) π)
        (fun j => ans.getD j.val false) := by
    simpa [Equiv.Perm.inv_def] using
      bonehShawTraceFin_permOfEquiv hb π.symm (fun j => ans.getD j.val false)
  simp only [Set.mem_ofPred_eq, htr, S]
  rfl

/-- **Hop 2 → 3**: `cfnOTPExperiment` has success probability at most
`(2⁻¹ : ℝ) ^ d + (n d : ℝ) * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))`, via
`closeTo_samplePermList_uniform` and `(bonehShawCode_isStronglySecure hb).soundness`. -/
private theorem succProbability_cfnOTP_le_bonehShaw_add_perm
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    {d : ℕ} (hn : 1 ≤ n d) :
    (Game.succProbability (cfnOTPExperiment family n coalGen P d) : ℝ) ≤
      (2⁻¹ : ℝ) ^ d + (n d : ℝ) * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2)) := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  have hb : 1 ≤ b := one_le_cfnBlockLen hn
  let cont (mask : List Bool) (sks : Fin m → BitString d) (permOpt : Option (List ℕ)) : PMF Bool :=
    let perm := permOpt.getD (List.range k)
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
      (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
        let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
          List.ofFn (rs j i) ++
            [if mask.getD i.val false then
              ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                cfnCodebookBit b perm i.val j.val
            else pads j i]
        (ProbComp.eval (P d
          (coalitionView (maskToFinset m mask)
            (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
          (List.ofFn cs))).map fun ans =>
          cfnFalseAccuseIndicator m b mask perm ans
  let idealPermExp : PMF Bool :=
    (ProbComp.eval (coalGen d)).bind fun mask =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
        ((PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun π => some (permOfEquiv π)).bind
          (cont mask sks)
  have hclose : CloseTo (cfnOTPExperiment family n coalGen P d) idealPermExp
      ((2⁻¹ : ℝ≥0∞) ^ d) :=
    CloseTo.bind_right _ fun mask _ => CloseTo.bind_right _ fun sks _ =>
      (closeTo_samplePermList_uniform k d).bind_left (cont mask sks)
  have hstep1 := hclose {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hstep1
  ennreal_to_real at hstep1
  have hstep2 : (idealPermExp true).toReal ≤
      (m : ℝ) * Real.exp (-(b : ℝ) / (2 * (m : ℝ) ^ 2)) := by
    rw [← PMF.toOuterMeasure_apply_singleton,
      ← ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun mask =>
      Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun sks =>
        cfnOTP_idealPerm_le_bonehShaw family hb (P d) mask sks
  have hexp_eq : -(b : ℝ) / (2 * (m : ℝ) ^ 2) = -((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    simp only [b, m, cfnBlockLen, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
    field_simp [hm0]
  rw [hexp_eq] at hstep2
  linarith [Game.coe_succProbability (cfnOTPExperiment family n coalGen P d)]

/-- Super-polynomial decay of `exp (-(⌊log₂(d + 2)⌋ + 1)²)`: negligible in `d`, proved via
`Cslib.Crypto.negligible_rpow_neg_log` shifted by `2`. -/
private theorem negligible_exp_neg_sq_log :
    Negligible (fun d => (Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))).toNNReal) := by
  have hshift : Negligible (fun d => ((d + 2 : ℕ) : ℝ≥0) ^ (-Real.log ((d + 2 : ℕ) : ℝ))) := by
    rw [Cslib.Crypto.negligible_iff_coe]
    intro c
    have h0 := (Cslib.Crypto.negligible_iff_coe.mp Cslib.Crypto.negligible_rpow_neg_log c).comp
      (Filter.tendsto_add_atTop_nat 2)
    refine squeeze_zero (fun _ => by positivity) (fun d => ?_) h0
    dsimp only [Function.comp_def]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right d 2) c) (by positivity)
  refine negligible_of_le hshift fun d => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_rpow,
    NNReal.coe_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((d + 2 : ℕ) : ℝ))]
  apply Real.exp_le_exp.mpr
  have hpow : ((d + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (d + 2) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (d + 2)
  have hln := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hln
  have hln2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog_lt : Real.log ((d + 2 : ℕ) : ℝ) < (Nat.log 2 (d + 2) + 1 : ℝ) := by
    have hcast : ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) = (Nat.log 2 (d + 2) + 1 : ℝ) := by
      push_cast
      rfl
    rw [hcast] at hln
    nlinarith [show (0 : ℝ) < (Nat.log 2 (d + 2) + 1 : ℝ) by positivity]
  nlinarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d + 2) :
    (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ))]

/-- **Soundness of `cfnUniformTraitorTracing`**: negligible false-accusation probability for
every uniform strict-PPT coalition sampler and stateful pirate.

Proof-length rationale (503L combined private chain across 11 modular steps, each ≤ 60L):
- **Route:** 3-hop hybrid reduction (`real multi-key PRF game → ideal random tables → non-adaptive
  OTP hybrid up to nonce collision → ideal column permutation + Boneh–Shaw soundness`) plus the
  explicit uniform oracle-PPT certificate for the multi-key PRF distinguisher.
- **Facts:** `PseudorandomFunctionOver.multiKey`, `toOuterMeasure_uniformOfFintype_pi_eq_pair`,
  `uniformOfFintype_map_comp`, `closeTo_samplePermList_uniform`, `bonehShawCode_isStronglySecure`,
  `negligible_inv_two_pow`, and `negligible_rpow_neg_log`.
- **Tactics:** Each hop and polytime/oracle-PPT certificate is isolated as its own ≤ 60L step
  (`polytime`, `realize_ppt`, `ennreal_to_real`); the multi-stage hybrid structure cannot be
  collapsed below 100L without omitting oracle-PPT realization or one of the three game hops. -/
theorem cfn_soundness_negligible
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d)
    {coalGen : ℕ → ProbComp (List Bool)} (hcoal : IsPPTOn encUnary encBits coalGen)
    {P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)}
    (hP : IsPPTOn (encStatefulPirateInput (encList encBits)) encBits (fun x => P x.1 x.2.1 x.2.2)) :
    Negligible fun d =>
      (((ProbComp.eval (coalGen d)).bind fun mask =>
        ((cfnUniformTraitorTracing family n).scheme d).statefulExperiment
          ((cfnUniformTraitorTracing family n).tracer d)
          (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask)
          (uniformPirateToFin (P d)
            (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask))
        |>.map fun o => (mask, o)).toOuterMeasure
        {p | ∃ i ∉ maskToFinset ((cfnUniformTraitorTracing family n).userCount d) p.1,
          p.2.accused = some i}).toNNReal := by
  let D := cfnSoundnessDistinguisher family n coalGen P
  have hprf_neg := hprf.multiKey (by polytime) hn_poly D
    (isOraclePPT_cfnSoundnessDistinguisher hprf.polyTime hn_poly hcoal hP)
  have hn_pb := hn_poly.polynomiallyBounded
  have hk_pb := (computableInPolyTime_cfnQueryCount hn_poly).polynomiallyBounded
  have hinv2 : Negligible (fun d => ((2⁻¹ : ℝ≥0) ^ d)) := by
    simpa only [inv_pow] using Cslib.Crypto.negligible_inv_two_pow
  have hcoll_neg : Negligible (fun d =>
      ((n d * (cfnQueryCount n d) ^ 2 : ℕ) : ℝ≥0) * ((2⁻¹ : ℝ≥0) ^ d)) :=
    hinv2.polynomiallyBounded_mul (by fun_prop)
  have hbs_neg : Negligible (fun d =>
      (n d : ℝ≥0) * (Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))).toNNReal) :=
    negligible_exp_neg_sq_log.polynomiallyBounded_mul hn_pb
  refine negligible_of_le
    (hprf_neg.add_fun (hcoll_neg.add_fun (hinv2.add_fun hbs_neg))) fun d => ?_
  rw [← NNReal.coe_le_coe]
  have h0 := succProbability_prfPolyMultiRealGame_cfn family n coalGen P d
  have h1 := succProbability_prfPolyMultiIdealGame_le_otp family n coalGen P (hn_pos d)
  have h2 := succProbability_cfnOTP_le_bonehShaw_add_perm family n coalGen P (hn_pos d)
  have hadv : (Game.succProbability (ProbComp.eval (prfPolyMultiRealGame id n family D d)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) +
        (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
          (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := by
    have := le_abs_self
      ((Game.succProbability (ProbComp.eval (prfPolyMultiRealGame id n family D d)) : ℝ) -
        (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ))
    rw [← Game.coe_advantage] at this
    linarith
  change ((((ProbComp.eval (coalGen d)).bind fun mask =>
      ((cfnScheme family d (n d)).statefulExperiment
        (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
        (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | ∃ i ∉ maskToFinset (n d) p.1, p.2.accused = some i}).toNNReal : ℝ) ≤ _
  rw [← h0]
  calc (Game.succProbability (ProbComp.eval (prfPolyMultiRealGame id n family D d)) : ℝ)
      ≤ (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) +
          (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
            (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := hadv
    _ ≤ (Game.succProbability (cfnOTPExperiment family n coalGen P d) : ℝ) +
          (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d +
          (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
            (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := by linarith [h1]
    _ ≤ ((2⁻¹ : ℝ) ^ d + (n d : ℝ) * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))) +
          (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d +
          (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
            (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := by linarith [h2]
    _ = _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_inv, NNReal.coe_ofNat, Real.coe_toNNReal _ (Real.exp_pos _).le,
          Nat.cast_mul, Nat.cast_pow, inv_pow, div_eq_mul_inv]
        ring


end CFNSoundness

end Cslib.Privacy
