/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.DecryptionCircuit
public import CslibFrontier.Crypto.Computational.LWE.SubExp
public import CslibFrontier.Crypto.Computational.SubExp.StatHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.BitString.SubsetSum.Matrix
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Statistical hiding and base IND-CPA security for prime-modulus GSW

This module proves statistical key-generation closeness, unconditional single- and multi-bit
uniform-matrix hiding, sub-exponential IND-CPA for base `PrimeGSW` from
`PrimeLWE.SubExpPrimeDecisionLWE`, and standard adaptive uniform `Encryption.INDCPA` from
standard `PrimeLWE.PrimeDecisionLWE`.

## Main definitions

* `Cslib.Crypto.Homomorphic.PrimeGSW.idealKeyGen`, `.uniformPkLaw`: exact-law key-pair and uniform
  public-matrix distributions over `ZMod p`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.encMatrixToPublicWord`: polynomial-time conversion from
  `PrimeLWE.encMatrix` to flat fixed-width binary `PrimeGSW` public keys.
* `Cslib.Crypto.Homomorphic.PrimeGSW.idealUniformCt`, `.idealUniformBits`: independent uniform
  decomposed ciphertext distributions.
* `Cslib.Crypto.Homomorphic.PrimeGSW.baseIdealEncEnsemble`, `.baseEncEnsemble`, `.baseEncWidth`:
  base `PrimeGSW` encryption challenge ensembles and width bound.

## Main results

* `Cslib.Crypto.Homomorphic.PrimeGSW.closeTo_keyGenSerialized_idealKeyGen`,
  `.closeTo_keyGenSerialized_eval`, `.closeTo_idealKeyGen_noise`: statistical closeness of PPT key
  generation to `idealKeyGen` via `PMF.iid` and `CloseTo.iid`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.closeTo_uniformEncryptSingle_ideal`,
  `.closeTo_uniformEncryptList_ideal`: unconditional single- and multi-bit statistical hiding under
  a uniform public matrix via `BitString.SubsetSum.dist_mul_le`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.baseScheme_indCPA`: standard adaptive uniform
  `Encryption.INDCPA` for base `PrimeGSW` from standard `PrimeLWE.PrimeDecisionLWE`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.baseIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE`,
  `.baseEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE`: sub-exponential IND-CPA for base
  `PrimeGSW` from `SubExpPrimeDecisionLWE`.

## References

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
-/

public section

namespace Cslib.Crypto.Homomorphic.PrimeGSW

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.SubExp
open Turing.MultiTapeTM Filter
open scoped _root_.Matrix NNReal ENNReal

/-! ### Ideal key generation and statistical closeness of `keyGenSerialized` -/

/-- Exact-law `PrimeGSW` key pair distribution: uniform secret `s`, uniform matrix `B`, and i.i.d.
noise vector `e` from `noiseLaw`, serialized identically to `keyGenSerialized`. -/
@[expose] noncomputable def idealKeyGen (k m p : ℕ) [NeZero p] (noiseLaw : PMF (ZMod p)) :
    PMF (List Bool × List Bool) := do
  let s ← PMF.uniformOfFintype (Fin k → ZMod p)
  let B ← PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (ZMod p))
  let e ← PMF.pi fun _ : Fin m => noiseLaw
  return (serializePublicMatrix (LWE.publicMatrix B s e), serializeSecret s)

/-- Exact-law uniform public matrix word distribution. -/
@[expose] noncomputable def uniformPkLaw (k m p : ℕ) [NeZero p] : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod p))).map serializePublicMatrix

/-- The public-key marginal of `idealKeyGen` equals `LWE.publicMatrixLaw` serialized. -/
theorem idealKeyGen_map_fst (k m p : ℕ) [NeZero p] (noiseLaw : PMF (ZMod p)) :
    (idealKeyGen k m p noiseLaw).map Prod.fst =
      (LWE.publicMatrixLaw k m noiseLaw).map serializePublicMatrix := by
  simp only [idealKeyGen, LWE.publicMatrixLaw, PMF.map_bind, PMF.pure_map, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]

/-- Binding a function of the public key alone over `idealKeyGen` reduces to `LWE.publicMatrixLaw`.
-/
theorem idealKeyGen_bind_fst {α : Type*} (k m p : ℕ) [NeZero p] (noiseLaw : PMF (ZMod p))
    (f : List Bool → PMF α) :
    (idealKeyGen k m p noiseLaw).bind (fun pair => f pair.1) =
      (LWE.publicMatrixLaw k m noiseLaw).bind fun M => f (serializePublicMatrix M) := by
  change (idealKeyGen k m p noiseLaw).bind (f ∘ Prod.fst) = _
  rw [← PMF.bind_map, idealKeyGen_map_fst, PMF.bind_map]
  rfl

/-- Every key pair in the support of `idealKeyGen` has exact public and secret bit-widths. -/
theorem lengths_of_mem_support_idealKeyGen {k m p : ℕ} [NeZero p] {noiseLaw : PMF (ZMod p)}
    {pair : List Bool × List Bool} (h : pair ∈ (idealKeyGen k m p noiseLaw).support) :
    pair.1.length = m * (k + 1) * bitWidth p ∧ pair.2.length = secretWidth k p := by
  simp only [idealKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact ⟨length_serializePublicMatrix .., length_serializeSecret ..⟩

/-- Every key pair in the support of `keyGenSerialized` has exact public and secret bit-widths. -/
theorem lengths_of_mem_support_keyGenSerialized {k m p prec : ℕ} {samp : ProbComp (ZMod p)}
    {pair : List Bool × List Bool}
    (h : pair ∈ (ProbComp.eval (keyGenSerialized k m p prec samp)).support) :
    pair.1.length = m * (k + 1) * bitWidth p ∧ pair.2.length = secretWidth k p := by
  simp only [keyGenSerialized, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact ⟨length_publicMatrixWord .., length_secretWord ..⟩

private theorem serializePublicMatrix_eq_publicMatrixWord {k m p : ℕ}
    (bRows : List (List ℕ)) (sVals eVals : List ℕ) :
    publicMatrixWord k m p bRows sVals eVals =
      serializePublicMatrix
        (LWE.publicMatrix
          (fun (i : Fin m) (j : Fin k) => ((bRows.getD i.val []).getD j.val 0 : ZMod p))
          (fun j : Fin k => (sVals.getD j.val 0 : ZMod p))
          (fun i : Fin m => (eVals.getD i.val 0 : ZMod p))) := by
  unfold publicMatrixWord serializePublicMatrix
  have hfn : ∀ (i : Fin m) (j : Fin (k + 1)),
      (if j.val = 0 then
          (((List.range k).map fun t => (bRows.getD i.val []).getD t 0 * sVals.getD t 0).sum +
            eVals.getD i.val 0) % p
        else (bRows.getD i.val []).getD (j.val - 1) 0 % p) =
      (LWE.publicMatrix
        (fun (i : Fin m) (j : Fin k) => ((bRows.getD i.val []).getD j.val 0 : ZMod p))
        (fun j : Fin k => (sVals.getD j.val 0 : ZMod p))
        (fun i : Fin m => (eVals.getD i.val 0 : ZMod p)) i j).val := by
    intro i j
    refine Fin.cases ?_ (fun c => ?_) j
    · simp only [Fin.val_zero, ↓reduceIte, LWE.publicMatrix, Fin.cons_zero, _root_.Matrix.mulVec,
        dotProduct, ← ZMod.val_natCast, Nat.cast_add, List.map_range_eq_ofFn, List.sum_ofFn,
        Nat.cast_sum, Nat.cast_mul]
    · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, LWE.publicMatrix, Fin.cons_succ, ZMod.val_natCast]
  simp only [Cslib.Matrix.buildBinary, List.flatMap_def]
  rw [List.map_range_eq_ofFn m, List.map_range_eq_ofFn m]
  congr 2; funext i
  rw [List.map_range_eq_ofFn (k + 1), List.map_range_eq_ofFn (k + 1)]
  congr 2; funext j
  rw [hfn i j]
  simp [i.isLt, j.isLt]

private theorem serializeSecret_eq_secretWord {k p : ℕ} (sVals : List ℕ) :
    secretWord k p sVals = serializeSecret (fun j : Fin k => (sVals.getD j.val 0 : ZMod p)) := by
  unfold secretWord serializeSecret Cslib.Matrix.buildBinary
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  congr 2; funext i; congr 2; funext j
  simp [j.isLt, ZMod.val_natCast]

private theorem closeTo_eval_replicate_pi {α β : Type} [Finite β] (n : ℕ)
    (samp : ProbComp α) (d : α) (f : α → β) (law : PMF β) {err : ℝ≥0∞}
    (hclose : CloseTo ((ProbComp.eval samp).map f) law err) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate n samp)).map
        fun xs (i : Fin n) => f (xs.getD i.val d))
      (PMF.pi fun _ : Fin n => law) ((n : ℝ≥0∞) * err) := by
  have heq :
      ((ProbComp.eval (OracleComp.replicate n samp)).map
        fun xs (i : Fin n) => f (xs.getD i.val d)) =
      PMF.iid ((ProbComp.eval samp).map f) n := by
    rw [ProbComp.eval_replicate_iid, PMF.map_comp, PMF.iid_map]
    congr 1 with v : 1
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [heq, ← PMF.iid_eq_pi]
  exact hclose.iid n

/-- Serialized key generation `keyGenSerialized` is statistically close to `idealKeyGen` with error
`((k + m * k) : ℝ≥0) / 2 ^ prec + m * err`. -/
theorem closeTo_keyGenSerialized_idealKeyGen {k m p prec : ℕ} [NeZero p]
    {samp : ProbComp (ZMod p)} {law : PMF (ZMod p)} {err : ℝ≥0}
    (hnoise : CloseTo (ProbComp.eval samp) law err) :
    CloseTo
      (ProbComp.eval (keyGenSerialized k m p prec samp))
      (idealKeyGen k m p law)
      ((((k + m * k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec + (m : ℝ≥0) * err : ℝ≥0)) := by
  have hfact : ProbComp.eval (keyGenSerialized k m p prec samp) =
      ((ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p))).map
          fun sVals (j : Fin k) => (sVals.getD j.val 0 : ZMod p)).bind fun s =>
        ((ProbComp.eval (OracleComp.replicate m
            (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p)))).map
            fun rs => Matrix.of fun (i : Fin m) (j : Fin k) =>
              ((rs.getD i.val []).getD j.val 0 : ZMod p)).bind fun B =>
          ((ProbComp.eval (OracleComp.replicate m (ZMod.val <$> samp))).map
              fun eVals (i : Fin m) => (eVals.getD i.val 0 : ZMod p)).map fun e =>
            (serializePublicMatrix (LWE.publicMatrix B s e), serializeSecret s) := by
    simp only [keyGenSerialized, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, serializePublicMatrix_eq_publicMatrixWord,
      serializeSecret_eq_secretWord]
    rfl
  rw [hfact]
  have h1 : CloseTo
      ((ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p))).map
        fun xs (j : Fin k) => (xs.getD j.val 0 : ZMod p))
      (PMF.uniformOfFintype (Fin k → ZMod p)) ((k : ℝ≥0∞) * (1 / 2 ^ prec)) := by
    rw [← PMF.pi_uniformOfFintype]
    exact closeTo_eval_replicate_pi k _ 0 Nat.cast _
      (closeTo_uniform_sampleModNat_residue p prec).symm
  have h2 : CloseTo
      ((ProbComp.eval (OracleComp.replicate m
          (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p)))).map
        fun rs => Matrix.of fun (i : Fin m) (j : Fin k) =>
          ((rs.getD i.val []).getD j.val 0 : ZMod p))
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (ZMod p)))
      ((m : ℝ≥0∞) * ((k : ℝ≥0∞) * (1 / 2 ^ prec))) := by
    have hrows := closeTo_eval_replicate_pi m
      (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p)) []
      (fun r (j : Fin k) => (r.getD j.val 0 : ZMod p))
      (PMF.uniformOfFintype (Fin k → ZMod p)) h1
    rw [PMF.pi_uniformOfFintype] at hrows
    have hmat := hrows.map Matrix.of
    rwa [PMF.map_comp, PMF.uniformOfFintype_map_equiv Matrix.of] at hmat
  have h3 := closeTo_eval_replicate_pi m (ZMod.val <$> samp) 0 (Nat.cast : ℕ → ZMod p) law (by
    rw [ProbComp.eval_map, PMF.map_comp]
    have hid : ((Nat.cast : ℕ → ZMod p) ∘ ZMod.val) = id := funext ZMod.natCast_zmod_val
    rw [hid, PMF.map_id]
    exact hnoise)
  have hcomb := h1.bind fun s _ => h2.bind fun B _ => h3.map fun e =>
    (serializePublicMatrix (LWE.publicMatrix B s e), serializeSecret s)
  refine hcomb.mono ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, div_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
    one_mul, Nat.cast_add, Nat.cast_mul, mul_assoc, add_mul, add_assoc, le_refl]

/-- Statistical distance between `keyGenSerialized` and `idealKeyGen` using the sampler's own
output law (isolating uniform rejection-sampling error from noise approximation error). -/
theorem closeTo_keyGenSerialized_eval {k m p prec : ℕ} [NeZero p] (samp : ProbComp (ZMod p)) :
    CloseTo (ProbComp.eval (keyGenSerialized k m p prec samp))
      (idealKeyGen k m p (ProbComp.eval samp))
      ((((k + m * k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
  have hc := closeTo_keyGenSerialized_idealKeyGen (k := k) (m := m) (p := p) (prec := prec)
    (samp := samp) (err := 0) (by rw [ENNReal.coe_zero]; exact CloseTo.refl _)
  simpa only [mul_zero, add_zero] using hc

/-- Replacing the noise law inside `idealKeyGen` scales total-variation distance by `m`. -/
theorem closeTo_idealKeyGen_noise {k m p : ℕ} [NeZero p] {law₁ law₂ : PMF (ZMod p)} {err : ℝ≥0}
    (h : CloseTo law₁ law₂ err) :
    CloseTo (idealKeyGen k m p law₁) (idealKeyGen k m p law₂) (((m : ℝ≥0) * err : ℝ≥0)) := by
  have hpi : CloseTo (PMF.pi fun _ : Fin m => law₁) (PMF.pi fun _ : Fin m => law₂)
      ((m : ℝ≥0∞) * err) := by
    rw [← PMF.iid_eq_pi, ← PMF.iid_eq_pi]
    exact h.iid m
  exact (CloseTo.bind_right _ fun s _ => CloseTo.bind_right _ fun B _ => hpi.map _).mono (by simp)

/-! ### Polynomial-time conversion from `PrimeLWE.encMatrix` to flat binary public keys -/

/-- Convert a `PrimeLWE.encMatrix`-encoded `m × (k + 1)` matrix over `ZMod p` to the flat
fixed-width binary public-key word used by `PrimeGSW`. -/
def encMatrixToPublicWord (k m p : ℕ) (word : List Bool) : List Bool :=
  let matRows := PrimeLWE.decodeZModRows p word
  Cslib.Matrix.buildBinary m (k + 1) (bitWidth p) fun i j => (matRows.getD i []).getD j 0 % p

/-- `encMatrixToPublicWord` always outputs `m * (k + 1) * bitWidth p` bits. -/
@[simp] theorem length_encMatrixToPublicWord (k m p : ℕ) (word : List Bool) :
    (encMatrixToPublicWord k m p word).length = m * (k + 1) * bitWidth p := by
  simp [encMatrixToPublicWord, Cslib.Matrix.length_buildBinary, Nat.mul_assoc]

/-- Converting `PrimeLWE.encMatrix m (k + 1) p M` recovers `serializePublicMatrix M`. -/
theorem encMatrixToPublicWord_encMatrix {k m p : ℕ} [Fact (Nat.Prime p)]
    (M : Matrix (Fin m) (Fin (k + 1)) (ZMod p)) :
    encMatrixToPublicWord k m p (PrimeLWE.encMatrix m (k + 1) p M) =
      serializePublicMatrix M := by
  unfold encMatrixToPublicWord serializePublicMatrix
  rw [PrimeLWE.decodeZModRows_encMatrix]
  simp only [Cslib.Matrix.buildBinary, List.flatMap_def, List.map_range_eq_ofFn]
  congr 2; funext i; congr 2; funext j
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, ↓reduceDIte,
    Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- `encMatrixToPublicWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encMatrixToPublicWord {α : Type} {input : α ↪ List Bool}
    {k m p : α → ℕ} {word : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hp : ComputableInPolyTime p input encNat) (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => encMatrixToPublicWord (k a) (m a) (p a) (word a))
      input encBits := by
  open ComputableInPolyTime in
  unfold encMatrixToPublicWord
  have h1 := fst (encProd input encUnary) encUnary
  have ha := (fst input encUnary).comp' h1
  have hi := (snd input encUnary).comp' h1
  have hj := snd (encProd input encUnary) encUnary
  have hrows := PrimeLWE.computableInPolyTime_decodeZModRows (hp.comp' ha) (hword.comp' ha)
  exact matrixBuildBinary hm (unary_add' hk (const 1)) (computableInPolyTime_bitWidth hp)
    (binary_mod' (listGetDWithInput (listGetDWithInput hrows hi []) hj 0) (hp.comp' ha))

/-! ### Unconditional multi-bit statistical hiding under a uniform public matrix -/

private theorem uniform_decomposeMatrix_add {k p : ℕ} [NeZero p]
    (shift : Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin (k + 1)) (ZMod p)) :
    (PMF.uniformOfFintype
        (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin (k + 1)) (ZMod p))).map
      (fun U => decomposeMatrix p (shift + U)) =
    (PMF.uniformOfFintype
        (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin (k + 1)) (ZMod p))).map
      (decomposeMatrix p) := by
  conv_rhs => rw [← PMF.uniformOfFintype_map_add_left shift, PMF.map_comp]
  rfl

private noncomputable def uniformEncryptBits (k m p L : ℕ) [NeZero p] (bits : Fin L → Bool) :
    PMF (List Bool × List (List Bool)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod p))
  let Rs ← PMF.pi fun _ : Fin L =>
    PMF.uniformOfFintype (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool)
  return (serializePublicMatrix A,
    List.ofFn fun t : Fin L => GSW.serializeCiphertext (encryptWithCoins A (bits t) (Rs t)))

/-- Independent uniform decomposed ciphertext distribution (message-independent). -/
@[expose] noncomputable def idealUniformCt (k p : ℕ) [NeZero p] : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin (k + 1)) (ZMod p))).map
    fun U => GSW.serializeCiphertext ⟨decomposeMatrix p U⟩

/-- Independent uniform decomposed `L`-ciphertext vector paired with a uniform public matrix. -/
@[expose] noncomputable def idealUniformBits (k m p L : ℕ) [NeZero p] :
    PMF (List Bool × List (List Bool)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod p))
  let Us ← PMF.pi fun _ : Fin L =>
    PMF.uniformOfFintype (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin (k + 1)) (ZMod p))
  return (serializePublicMatrix A,
    List.ofFn fun t : Fin L => GSW.serializeCiphertext ⟨decomposeMatrix p (Us t)⟩)

private def blockMatrixEquiv {L m r c : ℕ} {α : Type*} :
    (Fin L → Matrix (Fin r × Fin c) (Fin m) α) ≃ Matrix (Fin L × (Fin r × Fin c)) (Fin m) α where
  toFun f := Matrix.of fun ⟨t, rc⟩ j => f t rc j
  invFun M t := Matrix.of fun rc j => M (t, rc) j
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniformEncryptBits_eq_map_mul {k m p L : ℕ} [NeZero p] (bits : Fin L → Bool) :
    uniformEncryptBits k m p L bits =
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod p))).bind fun A =>
        (PMF.uniformOfFintype (Matrix (Fin L × (Fin (k + 1) × Fin (bitWidth p))) (Fin m) Bool)).map
          fun R => (A, R.map (fun b => (b.toNat : ZMod p)) * A)).map
        (fun pair => (serializePublicMatrix pair.1,
          List.ofFn fun t : Fin L => GSW.serializeCiphertext
            ⟨decomposeMatrix p (((bits t).toNat : ZMod p) • gadgetMatrix k p +
              Matrix.of fun rc j => pair.2 (t, rc) j)⟩)) := by
  have heqR : (PMF.pi fun _ : Fin L =>
      PMF.uniformOfFintype (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool)) =
      (PMF.uniformOfFintype
          (Matrix (Fin L × (Fin (k + 1) × Fin (bitWidth p))) (Fin m) Bool)).map
        blockMatrixEquiv.symm := by
    rw [PMF.pi_uniformOfFintype, ← PMF.uniformOfFintype_map_equiv blockMatrixEquiv.symm]
  unfold uniformEncryptBits
  rw [PMF.map_bind]
  congr 1 with A : 1
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [heqR, PMF.bind_map, PMF.map_comp]
  simp only [PMF.map, Function.comp_def, encryptWithCoins_eq_decomposeMatrix]
  congr 1 with R : 1

private theorem idealUniformBits_eq_map_shift {k m p L : ℕ} [NeZero p] (bits : Fin L → Bool) :
    idealUniformBits k m p L =
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod p))).bind fun A =>
        (PMF.uniformOfFintype
            (Matrix (Fin L × (Fin (k + 1) × Fin (bitWidth p))) (Fin (k + 1)) (ZMod p))).map
          (A, ·)).map
        (fun pair => (serializePublicMatrix pair.1,
          List.ofFn fun t : Fin L => GSW.serializeCiphertext
            ⟨decomposeMatrix p (((bits t).toNat : ZMod p) • gadgetMatrix k p +
              Matrix.of fun rc j => pair.2 (t, rc) j)⟩)) := by
  let shift : Matrix (Fin L × (Fin (k + 1) × Fin (bitWidth p))) (Fin (k + 1)) (ZMod p) :=
    Matrix.of fun ⟨t, rc⟩ j => (((bits t).toNat : ZMod p) • gadgetMatrix k p) rc j
  have heqU : (PMF.pi fun _ : Fin L =>
      PMF.uniformOfFintype (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin (k + 1)) (ZMod p))) =
      (PMF.uniformOfFintype
          (Matrix (Fin L × (Fin (k + 1) × Fin (bitWidth p))) (Fin (k + 1)) (ZMod p))).map
        blockMatrixEquiv.symm := by
    rw [PMF.pi_uniformOfFintype, ← PMF.uniformOfFintype_map_equiv blockMatrixEquiv.symm]
  unfold idealUniformBits
  rw [PMF.map_bind]
  congr 1 with A : 1
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [heqU, PMF.bind_map, PMF.map_comp]
  conv_lhs => rw [← PMF.uniformOfFintype_map_add_left shift, PMF.bind_map]
  simp only [PMF.map, Function.comp_def]
  congr 1 with U : 1

private theorem closeTo_uniformEncryptBits_ideal {k m p L : ℕ} [NeZero p] (bits : Fin L → Bool) :
    CloseTo (uniformEncryptBits k m p L bits) (idealUniformBits k m p L)
      (Real.toNNReal (((L * rows k p : ℕ) : ℝ) *
        Real.sqrt ((p : ℝ) ^ (k + 1) / (2 : ℝ) ^ m) / 2)) := by
  rw [uniformEncryptBits_eq_map_mul, idealUniformBits_eq_map_shift bits]
  have hdist := BitString.SubsetSum.dist_mul_le (q := p) (m := m) (d := k + 1)
    (Rows := Fin L × (Fin (k + 1) × Fin (bitWidth p)))
  have hcard : (Fintype.card (Fin L × (Fin (k + 1) × Fin (bitWidth p))) : ℝ) =
      ((L * rows k p : ℕ) : ℝ) := by
    simp [rows, Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hdist
  exact (closeTo_of_dist_le_ofReal hdist).map _

private theorem mul_sqrt_div_pow_samples_le (k p κ L : ℕ) :
    ((L * rows k p : ℕ) : ℝ) *
        Real.sqrt ((p : ℝ) ^ (k + 1) / (2 : ℝ) ^ samples k p κ) / 2 ≤
      ((L * rows k p : ℕ) : ℝ) / (2 : ℝ) ^ κ := by
  have hp : (p : ℝ) ≤ (2 : ℝ) ^ bitWidth p := by exact_mod_cast (lt_pow_bitWidth p).le
  have hpow : (p : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ rows k p := by
    calc (p : ℝ) ^ (k + 1) ≤ ((2 : ℝ) ^ bitWidth p) ^ (k + 1) := by gcongr
      _ = (2 : ℝ) ^ rows k p := by rw [← pow_mul, rows, Nat.mul_comm]
  have hdiv : (p : ℝ) ^ (k + 1) / (2 : ℝ) ^ samples k p κ ≤ ((2 : ℝ) ^ κ)⁻¹ ^ 2 := by
    rw [samples, pow_add (2 : ℝ), ← div_div, inv_pow, ← pow_mul, mul_comm κ 2]
    calc (p : ℝ) ^ (k + 1) / (2 : ℝ) ^ rows k p / (2 : ℝ) ^ (2 * κ)
        ≤ 1 / (2 : ℝ) ^ (2 * κ) := by gcongr; exact (div_le_one (by positivity)).mpr hpow
      _ = ((2 : ℝ) ^ (2 * κ))⁻¹ := one_div _
  have hsqrt : Real.sqrt ((p : ℝ) ^ (k + 1) / (2 : ℝ) ^ samples k p κ) ≤ ((2 : ℝ) ^ κ)⁻¹ := by
    calc Real.sqrt _ ≤ Real.sqrt (((2 : ℝ) ^ κ)⁻¹ ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = ((2 : ℝ) ^ κ)⁻¹ := Real.sqrt_sq (by positivity)
  have h1 : ((L * rows k p : ℕ) : ℝ) *
      Real.sqrt ((p : ℝ) ^ (k + 1) / (2 : ℝ) ^ samples k p κ) ≤
      ((L * rows k p : ℕ) : ℝ) / (2 : ℝ) ^ κ := by
    calc ((L * rows k p : ℕ) : ℝ) * Real.sqrt _
        ≤ ((L * rows k p : ℕ) : ℝ) * ((2 : ℝ) ^ κ)⁻¹ := by gcongr
      _ = ((L * rows k p : ℕ) : ℝ) / (2 : ℝ) ^ κ := (div_eq_mul_inv ..).symm
  linarith [show (0 : ℝ) ≤ ((L * rows k p : ℕ) : ℝ) / (2 : ℝ) ^ κ by positivity]

private theorem closeTo_uniformEncryptBits_ideal_samples {k p κ L : ℕ} [NeZero p]
    (bits : Fin L → Bool) :
    CloseTo (uniformEncryptBits k (samples k p κ) p L bits)
      (idealUniformBits k (samples k p κ) p L)
      ((((L * rows k p : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0)) := by
  refine (closeTo_uniformEncryptBits_ideal bits).mono ?_
  rw [ENNReal.coe_le_coe]
  refine Real.toNNReal_le_iff_le_coe.mpr ?_
  simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using
    mul_sqrt_div_pow_samples_le k p κ L

private theorem eval_encryptSerialized_serializePublicMatrix {k m p : ℕ} [NeZero p]
    (A : Matrix (Fin m) (Fin (k + 1)) (ZMod p)) (μ : Bool) :
    ProbComp.eval (encryptSerialized k m p (serializePublicMatrix A) μ) =
      (PMF.uniformOfFintype (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool)).map
        fun R => GSW.serializeCiphertext (encryptWithCoins A μ R) := by
  simp only [encryptSerialized, ProbComp.eval_bind, ProbComp.eval_pure,
    GSW.eval_sampleCoinsSerialized, GSW.eval_sampleCoins, PMF.bind_map, Function.comp_def,
    encryptWithCoinsSerialized_eq, decode_serializePublicMatrix, GSW.decode_serializeCoins]
  rfl

private theorem eval_encryptBits_serializePublicMatrix {k m p : ℕ} [NeZero p]
    (A : Matrix (Fin m) (Fin (k + 1)) (ZMod p)) (bits : List Bool) :
    ProbComp.eval (bits.mapM fun μ => encryptSerialized k m p (serializePublicMatrix A) μ) =
      (PMF.pi fun _ : Fin bits.length =>
        PMF.uniformOfFintype (Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool)).map
        fun Rs => List.ofFn fun t : Fin bits.length =>
          GSW.serializeCiphertext (encryptWithCoins A (bits[t.val]'t.isLt) (Rs t)) := by
  induction bits with
  | nil =>
    simp only [List.mapM_nil, ProbComp.eval_pure, List.length_nil]
    ext x
    simp only [PMF.map_apply, PMF.pure_apply, List.ofFn_zero]
    by_cases hx : x = []
    · subst hx; simp [tsum_fintype, PMF.pi_apply]
    · simp [hx]
  | cons b bs ih =>
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, List.length_cons,
      eval_encryptSerialized_serializePublicMatrix, ih, PMF.pi_fin_succ, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    congr 1 with R0 : 1; congr 1 with Rs : 1
    simp [List.ofFn_succ]

/-! ### Base `PrimeGSW` sub-exponential IND-CPA and uniform `Encryption.INDCPA` -/

/-- Exact-law base `(pk, encrypt pk μ)` challenge word ensemble. -/
@[expose] noncomputable def baseIdealEncEnsemble (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (μ : Bool) (κ : ℕ) : PMF (List Bool) :=
  (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ)).bind fun pair =>
    (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) pair.1 μ)).map
      fun ct => encProd encBits encBits (pair.1, ct)

/-- Strict-PPT base `(pk, encrypt pk μ)` challenge word ensemble. -/
@[expose] noncomputable def baseEncEnsemble (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (μ : Bool) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval ((baseScheme k p noise).keyGen κ)).bind fun pair =>
    (ProbComp.eval ((baseScheme k p noise).encrypt κ pair.1 μ)).map
      fun ct => encProd encBits encBits (pair.1, ct)

/-- Word-length upper bound for base `(pk, ct)` challenge words. -/
@[expose] def baseEncWidth (k p : ℕ → ℕ) (κ : ℕ) : ℕ :=
  2 * (samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ)) + 1 + ciphertextWidth (k κ) (p κ)

private structure BaseChallengeAux where
  k : ℕ
  m : ℕ
  p : ℕ
  μ : Bool
  coins : GSW.SerializedCoins

private enc_structure encBaseChallengeAux : BaseChallengeAux where
  k : encUnary,
  m : encUnary,
  p : encNat,
  μ : encBool,
  coins : GSW.encSerializedCoins

private def baseChallengeTransform (x : BaseChallengeAux × List Bool) : List Bool :=
  let a := x.1
  let pk := encMatrixToPublicWord a.k a.m a.p x.2
  encProd encBits encBits (pk, encryptWithCoinsSerialized a.k a.m a.p pk a.μ a.coins)

private theorem computableInPolyTime_baseChallengeTransform :
    ComputableInPolyTime baseChallengeTransform (encProd encBaseChallengeAux encBits) encBits := by
  open ComputableInPolyTime in
  have haux := fst encBaseChallengeAux encBits
  have hk := encBaseChallengeAux_k_polyTime haux
  have hm := encBaseChallengeAux_m_polyTime haux
  have hp := encBaseChallengeAux_p_polyTime haux
  have hpk := computableInPolyTime_encMatrixToPublicWord hk hm hp (snd encBaseChallengeAux encBits)
  have hct := computableInPolyTime_encryptWithCoinsSerialized hk hm hp hpk
    (encBaseChallengeAux_μ_polyTime haux) (encBaseChallengeAux_coins_polyTime haux)
  exact (delimit.comp hpk).bitsAppend hct

/-- Length bound on `GSW.encSerializedCoins` for every supported coin matrix. -/
theorem length_encSerializedCoins_of_mem {k m w : ℕ} {c : GSW.SerializedCoins}
    (hc : c ∈ (ProbComp.eval (GSW.sampleCoinsSerialized k m w)).support) :
    (GSW.encSerializedCoins c).length ≤ (k + 1) * (2 * (w * (2 * m + 1)) + 1) := by
  rw [GSW.eval_sampleCoinsSerialized, PMF.mem_support_map_iff] at hc
  obtain ⟨R, _, rfl⟩ := hc
  unfold GSW.encSerializedCoins GSW.serializeCoins
  refine length_encList_le_mul (encList encBits) (by simp) fun row hrow => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  refine length_encList_le_mul encBits (by simp) fun inner hinner => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hinner
  simp [Turing.MultiTapeTM.encBits_apply]

/-- Single-bit encryption under a uniform public matrix is `((rows k p : ℝ≥0) / 2 ^ κ)`-close
to an independent uniform decomposed ciphertext paired with the public key. -/
theorem closeTo_uniformEncryptSingle_ideal (k p κ : ℕ) [NeZero p] (μ : Bool) :
    CloseTo
      ((uniformPkLaw k (samples k p κ) p).bind fun pk0 =>
        (ProbComp.eval (encryptSerialized k (samples k p κ) p pk0 μ)).map (pk0, ·))
      ((uniformPkLaw k (samples k p κ) p).bind fun pk0 =>
        (idealUniformCt k p).map (pk0, ·))
      ((((rows k p : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0)) := by
  have h1 := (closeTo_uniformEncryptBits_ideal_samples (k := k) (p := p) (κ := κ) (L := 1)
    (fun _ => μ)).map fun q => (q.1, q.2.headD [])
  have heqL : (uniformEncryptBits k (samples k p κ) p 1 (fun _ => μ)).map
      (fun q => (q.1, q.2.headD [])) =
      (uniformPkLaw k (samples k p κ) p).bind fun pk0 =>
        (ProbComp.eval (encryptSerialized k (samples k p κ) p pk0 μ)).map (pk0, ·) := by
    simp only [uniformEncryptBits, uniformPkLaw, PMF.map_bind, PMF.bind_map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_map, Function.comp_def,
      eval_encryptSerialized_serializePublicMatrix]
    congr 1 with A : 1
    rw [PMF.pi_fin_succ]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, List.ofFn_succ,
      List.headD_cons, Fin.cons_zero]
    congr 1 with R0 : 1
    exact PMF.bind_const _ _
  have heqR : (idealUniformBits k (samples k p κ) p 1).map (fun q => (q.1, q.2.headD [])) =
      (uniformPkLaw k (samples k p κ) p).bind fun pk0 => (idealUniformCt k p).map (pk0, ·) := by
    simp only [idealUniformBits, uniformPkLaw, idealUniformCt, PMF.map_bind, PMF.bind_map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_map, Function.comp_def]
    congr 1 with A : 1
    rw [PMF.pi_fin_succ]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, List.ofFn_succ,
      List.headD_cons, Fin.cons_zero]
    congr 1 with U0 : 1
    exact PMF.bind_const _ _
  simpa only [heqL, heqR, one_mul] using h1

/-- Multi-bit list encryption under a uniform public matrix is
`((bits.length * rows k p : ℝ≥0) / 2 ^ κ)`-close to `idealUniformBits`. -/
theorem closeTo_uniformEncryptList_ideal (k p κ : ℕ) [NeZero p] (bits : List Bool) :
    CloseTo
      ((uniformPkLaw k (samples k p κ) p).bind fun pk =>
        (ProbComp.eval (bits.mapM fun μ => encryptSerialized k (samples k p κ) p pk μ)).map
          (pk, ·))
      (idealUniformBits k (samples k p κ) p bits.length)
      ((((bits.length * rows k p : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0)) := by
  have heqL : (uniformPkLaw k (samples k p κ) p).bind (fun pk =>
      (ProbComp.eval (bits.mapM fun μ => encryptSerialized k (samples k p κ) p pk μ)).map
        (pk, ·)) =
      uniformEncryptBits k (samples k p κ) p bits.length (fun t => bits[t.val]'t.isLt) := by
    simp only [uniformPkLaw, uniformEncryptBits, PMF.bind_map,
      eval_encryptBits_serializePublicMatrix, PMF.map_comp, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, Function.comp_def]
    simp only [PMF.map, Function.comp_def]
  rw [heqL]
  exact closeTo_uniformEncryptBits_ideal_samples (k := k) (p := p) (κ := κ) (L := bits.length)
    (fun t => bits[t.val]'t.isLt)

private theorem length_baseEnc_of_pkLen {k p : ℕ → ℕ} {P : ℕ → PMF (List Bool × List Bool)}
    (μ : Bool)
    (hP : ∀ κ pair, pair ∈ (P κ).support →
      pair.1.length = samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ)) :
    ∀ κ, ∀ bs ∈ ((P κ).bind fun pair =>
      (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) pair.1 μ)).map
        fun ct => encProd encBits encBits (pair.1, ct)).support,
      bs.length ≤ baseEncWidth k p κ := by
  intro κ bs hbs
  rw [PMF.mem_support_bind_iff] at hbs
  obtain ⟨pair, hpair, hct⟩ := hbs
  rw [PMF.mem_support_map_iff] at hct
  obtain ⟨ct, hct, rfl⟩ := hct
  simp only [encryptSerialized, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨coins, _, rfl⟩ := hct
  simp only [baseEncWidth, length_encProd, Turing.MultiTapeTM.encBits_apply, hP κ pair hpair,
    length_encryptWithCoinsSerialized, le_refl]

private theorem baseIdeal_step_eq {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (μ : Bool) (κ : ℕ) :
    let μAux : PMF BaseChallengeAux :=
      (ProbComp.eval (GSW.sampleCoinsSerialized (k κ) (samples (k κ) (p κ) κ) (bitWidth (p κ)))).map
        fun c => ⟨k κ, samples (k κ) (p κ) κ, p κ, μ, c⟩
    baseIdealEncEnsemble k p noise μ κ =
      μAux.bind (fun a => (PrimeLWE.realEnsemble k (fun κ => samples (k κ) (p κ) κ)
        p noise.law κ).map fun bs => baseChallengeTransform (a, bs)) ∧
    ((uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)).bind fun pk =>
      (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) pk μ)).map
        fun ct => encProd encBits encBits (pk, ct)) =
      μAux.bind (fun a => (PrimeLWE.uniformEnsemble k (fun κ => samples (k κ) (p κ) κ)
        p κ).map fun bs => baseChallengeTransform (a, bs)) := by
  dsimp only
  constructor
  · unfold baseIdealEncEnsemble
    rw [idealKeyGen_bind_fst (k := k κ) (m := samples (k κ) (p κ) κ) (p := p κ) (noise.law κ)
      (fun pk => (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) pk μ)).map
        fun ct => encProd encBits encBits (pk, ct))]
    simp only [PrimeLWE.realEnsemble, baseChallengeTransform, encryptSerialized,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, encMatrixToPublicWord_encMatrix]
    rw [PMF.bind_comm]
    congr 1 with M : 1
    simp only [PMF.map, PMF.pure_bind, Function.comp_def]
  · simp only [uniformPkLaw, PrimeLWE.uniformEnsemble, baseChallengeTransform, encryptSerialized,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, encMatrixToPublicWord_encMatrix]
    rw [PMF.bind_comm]
    congr 1 with M : 1
    simp only [PMF.map, PMF.pure_bind, Function.comp_def]

private theorem baseIdealEncEnsemble_to_target {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    {noise : PrimeLWE.BoundedPrimeNoise p} {wIn : ℕ → ℕ} {d : ℕ}
    (hkPoly : PolynomiallyBounded k) (hpsize : PolynomiallyBounded fun κ => bitWidth (p κ))
    (hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ)
    (hwInPoly : PolynomiallyBounded wIn)
    (hLWEind : SubExpCircuitIndistinguishableWithExp d wIn
      (PrimeLWE.realEnsemble k (fun κ => samples (k κ) (p κ) κ) p noise.law)
      (PrimeLWE.uniformEnsemble k (fun κ => samples (k κ) (p κ) κ) p)) (μ : Bool) :
    SubExpCircuitIndistinguishableWithExp (d + 2) (baseEncWidth k p)
      (baseIdealEncEnsemble k p noise μ)
      (fun κ => (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)).bind fun pk =>
        (idealUniformCt (k κ) (p κ)).map fun ct => encProd encBits encBits (pk, ct)) := by
  let target (κ : ℕ) := (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)).bind fun pk =>
    (idealUniformCt (k κ) (p κ)).map fun ct => encProd encBits encBits (pk, ct)
  let unifEnc (κ : ℕ) := (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)).bind fun pk =>
    (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) pk μ)).map
      fun ct => encProd encBits encBits (pk, ct)
  let H (κ : ℕ) : ℕ → PMF (List Bool) | 0 => baseIdealEncEnsemble k p noise μ κ | _ => target κ
  let μAux (κ _ : ℕ) : PMF BaseChallengeAux :=
    (ProbComp.eval (GSW.sampleCoinsSerialized (k κ) (samples (k κ) (p κ) κ) (bitWidth (p κ)))).map
      (⟨k κ, samples (k κ) (p κ) κ, p κ, μ, ·⟩)
  let auxBound (κ : ℕ) := 2 * k κ + 1 + (2 * samples (k κ) (p κ) κ + 1 + (2 * bitWidth (p κ) + 1 +
    (2 * 1 + 1 + (k κ + 1) * (2 * (bitWidth (p κ) * (2 * samples (k κ) (p κ) κ + 1)) + 1))))
  refine subExp_of_polyHybrid_stat (encAux := encBaseChallengeAux) (d := d)
    (wIn := wIn) (wOut := baseEncWidth k p) (hops := fun _ => 1) (auxMaxLen := auxBound)
    (P := fun κ => rows (k κ) (p κ)) H (fun κ _ => unifEnc κ) μAux baseChallengeTransform
    computableInPolyTime_baseChallengeTransform hLWEind hwInPoly
    (by unfold baseEncWidth ciphertextWidth rows; fun_prop) (by fun_prop)
    (by unfold auxBound; fun_prop) (by unfold rows; fun_prop)
    (fun κ bs hbs => by
      simp only [H, target, uniformPkLaw, idealUniformCt, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff] at hbs
      obtain ⟨_, ⟨A, _, rfl⟩, _, ⟨U, _, rfl⟩, rfl⟩ := hbs
      simp [Turing.MultiTapeTM.encBits_apply, length_serializePublicMatrix,
        GSW.length_serializeCiphertext, baseEncWidth, ciphertextWidth, rows, sq])
    (fun κ j _ a ha => by
      obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      have hcLen := length_encSerializedCoins_of_mem hc
      have hpLen : (encNat (p κ)).length = bitWidth (p κ) :=
        Turing.MultiTapeTM.encNat_apply (p κ) ▸ Nat.size_eq_bits_len (p κ)
      simp only [encBaseChallengeAux_apply, encBaseChallengeAuxFields, length_encProd,
        encUnary_apply, List.length_replicate, Turing.MultiTapeTM.encBool_apply,
        List.length_singleton, hpLen, auxBound]
      omega)
    (fun κ j hj => Nat.lt_one_iff.mp hj ▸ baseIdeal_step_eq noise μ κ)
    (fun κ j _ a ha => by
      obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      have hlen (w : List Bool) :
          (baseChallengeTransform (⟨k κ, samples (k κ) (p κ) κ, p κ, μ, c⟩, w)).length ≤
            baseEncWidth k p κ := by
        simp [baseChallengeTransform, baseEncWidth, Turing.MultiTapeTM.encBits_apply,
          length_encMatrixToPublicWord, length_encryptWithCoinsSerialized]
      exact ⟨fun w _ => hlen w, fun w _ => hlen w⟩)
    (fun κ _ _ => by
      simpa only [H, target, unifEnc, PMF.map_bind, PMF.map_comp, Function.comp_def] using
        (closeTo_uniformEncryptSingle_ideal (k κ) (p κ) κ μ).map (encProd encBits encBits))

/-- Base exact-law `PrimeGSW` achieves sub-exponential IND-CPA directly from
`SubExpPrimeDecisionLWE`. -/
theorem baseIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE {k p : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    {noise : PrimeLWE.BoundedPrimeNoise p} {ε : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE p k noise ε) :
    SubExpCircuitIndistinguishable (baseEncWidth k p)
      (baseIdealEncEnsemble k p noise false) (baseIdealEncEnsemble k p noise true) := by
  obtain ⟨_, _, hkPoly, hratio, _, _, hsec⟩ := hLWE
  have hpsize : PolynomiallyBounded fun κ => bitWidth (p κ) :=
    PrimeLWE.polynomiallyBounded_size_of_subExpRatio hkPoly noise.bound_poly hratio
  have hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ := by
    unfold samples rows; fun_prop
  obtain ⟨wIn, hwInPoly, hLWEind⟩ := hsec _ hmPoly
  have h0 := baseIdealEncEnsemble_to_target hkPoly hpsize hmPoly hwInPoly hLWEind false
  have h1 := baseIdealEncEnsemble_to_target hkPoly hpsize hmPoly hwInPoly hLWEind true
  exact (h0.trans h1.symm).subExp

/-- Strict-PPT base `PrimeGSW` achieves sub-exponential IND-CPA from `SubExpPrimeDecisionLWE`
whenever the noise sampler's total-variation error `noise.tvErr` decays sub-exponentially. -/
theorem baseEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE {k p : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    {noise : PrimeLWE.BoundedPrimeNoise p} {ε : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE p k noise ε)
    (htv : SubExpTVErr noise.tvErr) :
    SubExpCircuitIndistinguishable (baseEncWidth k p)
      (baseEncEnsemble k p noise false) (baseEncEnsemble k p noise true) := by
  have ⟨_, _, hkPoly, hratio, _, _, _⟩ := hLWE
  have hpsize : PolynomiallyBounded fun κ => bitWidth (p κ) :=
    PrimeLWE.polynomiallyBounded_size_of_subExpRatio hkPoly noise.bound_poly hratio
  have hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ := by
    unfold samples rows; fun_prop
  have hP1 : PolynomiallyBounded fun κ => k κ + samples (k κ) (p κ) κ * k κ := by fun_prop
  have hclose (μ : Bool) : SubExpCircuitIndistinguishable (baseEncWidth k p)
      (baseEncEnsemble k p noise μ) (baseIdealEncEnsemble k p noise μ) := by
    let mid (κ : ℕ) : PMF (List Bool) :=
      (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (ProbComp.eval (noise.sample κ))).bind
        fun pair => (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ)
          pair.1 μ)).map fun ct => encProd encBits encBits (pair.1, ct)
    have h1 : SubExpCircuitIndistinguishable (baseEncWidth k p)
        (baseEncEnsemble k p noise μ) mid :=
      (subExp_of_closeTo_exp hP1
        (length_baseEnc_of_pkLen μ fun _ _ h => (lengths_of_mem_support_keyGenSerialized h).1)
        (length_baseEnc_of_pkLen μ fun _ _ h => (lengths_of_mem_support_idealKeyGen h).1)
        (Eventually.of_forall fun κ =>
          (closeTo_keyGenSerialized_eval (k := k κ) (m := samples (k κ) (p κ) κ)
            (p := p κ) (prec := κ) (noise.sample κ)).bind_left _)).subExp
    have h2 : SubExpCircuitIndistinguishable (baseEncWidth k p)
        mid (baseIdealEncEnsemble k p noise μ) :=
      subExp_of_closeTo_poly_mul hmPoly htv
        (length_baseEnc_of_pkLen μ fun _ _ h => (lengths_of_mem_support_idealKeyGen h).1)
        (length_baseEnc_of_pkLen μ fun _ _ h => (lengths_of_mem_support_idealKeyGen h).1)
        (Eventually.of_forall fun κ =>
          (closeTo_idealKeyGen_noise (k := k κ) (m := samples (k κ) (p κ) κ) (p := p κ)
            (noise.sample_closeTo κ)).bind_left _)
    exact h1.trans h2
  exact ((hclose false).trans
    (baseIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE hLWE)).trans (hclose true).symm

private theorem advantage_publicKeyGame_uniform_le {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (adversary : Encryption.Adversary) (κ : ℕ) :
    Game.advantage
        (Encryption.publicKeyGame (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ))
          (baseScheme k p noise).encrypt adversary false κ)
        (Encryption.publicKeyGame (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ))
          (baseScheme k p noise).encrypt adversary true κ) ≤
      ((2 * rows (k κ) (p κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  set m := samples (k κ) (p κ) κ
  let idealG : Game := (uniformPkLaw (k κ) m (p κ)).bind fun pk =>
    (ProbComp.eval (adversary.choose κ pk)).bind fun ch =>
      (idealUniformCt (k κ) (p κ)).bind fun ct => ProbComp.eval (adversary.guess κ ch.state ct)
  have hbit (bit : Bool) : Game.advantage (Encryption.publicKeyGame (uniformPkLaw (k κ) m (p κ))
      (baseScheme k p noise).encrypt adversary bit κ) idealG ≤
      ((rows (k κ) (p κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
    let cont (A : Matrix (Fin m) (Fin (k κ + 1)) (ZMod (p κ)))
        (M : Matrix (Fin (k κ + 1) × Fin (bitWidth (p κ))) (Fin (k κ + 1)) (ZMod (p κ))) : Game :=
      (ProbComp.eval (adversary.choose κ (serializePublicMatrix A))).bind fun ch =>
        ProbComp.eval (adversary.guess κ ch.state (GSW.serializeCiphertext ⟨decomposeMatrix (p κ)
          (((if bit then ch.msg₁ else ch.msg₀).toNat : ZMod (p κ)) • gadgetMatrix (k κ) (p κ) +
            M)⟩))
    have hreal : Encryption.publicKeyGame (uniformPkLaw (k κ) m (p κ))
        (baseScheme k p noise).encrypt adversary bit κ =
        (PMF.uniformOfFintype _).bind fun A => (PMF.uniformOfFintype _).bind
          fun (R : Matrix (Fin (k κ + 1) × Fin (bitWidth (p κ))) (Fin m) Bool) =>
            cont A (R.map (fun b => (b.toNat : ZMod (p κ))) * A) := by
      simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte, uniformPkLaw,
        baseScheme, PMF.bind_map, Function.comp_def, eval_encryptSerialized_serializePublicMatrix,
        encryptWithCoins_eq_decomposeMatrix, cont, PMF.monad_bind_eq_bind]
      congr 1 with A : 1
      pmf_swap
    have hideal : idealG = (PMF.uniformOfFintype _).bind fun A =>
        (PMF.uniformOfFintype _).bind fun U => cont A U := by
      simp only [idealG, uniformPkLaw, idealUniformCt, cont, PMF.bind_map, Function.comp_def]
      congr 1 with A : 1
      conv_rhs => rw [PMF.bind_comm]
      congr 1 with ch : 1
      have hu := (uniform_decomposeMatrix_add
        (((if bit then ch.msg₁ else ch.msg₀).toNat : ZMod (p κ)) • gadgetMatrix (k κ) (p κ))).symm
      simpa only [PMF.bind_map, Function.comp_def] using congrArg
        (·.bind fun M =>
          ProbComp.eval (adversary.guess κ ch.state (GSW.serializeCiphertext ⟨M⟩))) hu
    rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist, hreal, hideal]
    have hdm := BitString.SubsetSum.dist_bind_mul_le (q := p κ) (m := m) (d := k κ + 1)
      (Rows := Fin (k κ + 1) × Fin (bitWidth (p κ))) cont
    rw [show (Fintype.card (Fin (k κ + 1) × Fin (bitWidth (p κ))) : ℝ) = (rows (k κ) (p κ) : ℝ) by
      simp [rows, Fintype.card_prod, Fintype.card_fin]] at hdm
    exact hdm.trans (by
      simpa only [one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
        using mul_sqrt_div_pow_samples_le (k κ) (p κ) κ 1)
  refine (Game.advantage_triangle _ idealG _).trans ?_
  rw [Game.advantage_comm idealG]
  exact (add_le_add (hbit false) (hbit true)).trans_eq
    (by rw [← add_div, ← two_mul, Nat.cast_mul, Nat.cast_ofNat])

private theorem baseScheme_indCPA_pointwise {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (adversary : Encryption.Adversary) (κ : ℕ) :
    let lweDist : Distinguisher := fun κ word =>
      Encryption.keyDistinguisher (baseScheme k p noise).encrypt adversary κ
        (encMatrixToPublicWord (k κ) (samples (k κ) (p κ) κ) (p κ) word)
    Encryption.advantage
        (Encryption.game (baseScheme k p noise).keyGen (baseScheme k p noise).encrypt adversary) κ ≤
      2 * (((k κ + samples (k κ) (p κ) κ * k κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
          (samples (k κ) (p κ) κ : ℝ≥0) * noise.tvErr κ) +
        (2 * Game.advantage
            (distinguishingGame
              (PrimeLWE.realEnsemble k (fun κ => samples (k κ) (p κ) κ) p noise.law κ)
              (lweDist κ))
            (distinguishingGame
              (PrimeLWE.uniformEnsemble k (fun κ => samples (k κ) (p κ) κ) p κ) (lweDist κ)) +
          ((2 * rows (k κ) (p κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
  intro lweDist
  set m := samples (k κ) (p κ) κ
  simp only [Encryption.advantage, Encryption.eval_game_eq_publicKeyGame]
  let pkIdeal := (LWE.publicMatrixLaw (k κ) m (noise.law κ)).map serializePublicMatrix
  have hclose : CloseTo ((ProbComp.eval ((baseScheme k p noise).keyGen κ)).map Prod.fst) pkIdeal
      ((((k κ + m * k κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (m : ℝ≥0) * noise.tvErr κ : ℝ≥0)) := by
    rw [show pkIdeal = (idealKeyGen (k κ) m (p κ) (noise.law κ)).map Prod.fst from
      (idealKeyGen_map_fst (k κ) m (p κ) (noise.law κ)).symm]
    exact (closeTo_keyGenSerialized_idealKeyGen (k := k κ) (m := m) (p := p κ) (prec := κ)
      (noise.sample_closeTo κ)).map Prod.fst
  have hdist (μ : PMF (Matrix (Fin m) (Fin (k κ + 1)) (ZMod (p κ)))) :
      distinguishingGame (μ.map serializePublicMatrix)
        (Encryption.keyDistinguisher (baseScheme k p noise).encrypt adversary κ) =
      distinguishingGame (μ.map (PrimeLWE.encMatrix m (k κ + 1) (p κ))) (lweDist κ) := by
    simp only [distinguishingGame_eq_bind, lweDist, m, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, encMatrixToPublicWord_encMatrix]
  have hstep2 := Encryption.advantage_publicKeyGame_le pkIdeal (uniformPkLaw (k κ) m (p κ))
    (baseScheme k p noise).encrypt adversary κ
  rw [hdist _, uniformPkLaw, hdist (PMF.uniformOfFintype _)] at hstep2
  have hmid := hstep2.trans
    (add_le_add le_rfl (advantage_publicKeyGame_uniform_le noise adversary κ))
  have htri2 := (Game.advantage_triangle _ _ _).trans
    (add_le_add hmid (Game.advantage_comm _ _ ▸ Game.advantage_bind_le_of_closeTo hclose _))
  calc _ ≤ _ + _ := Game.advantage_triangle _ _ _
    _ ≤ _ := add_le_add (Game.advantage_bind_le_of_closeTo hclose _) htri2
    _ = _ := by simp only [PrimeLWE.realEnsemble, PrimeLWE.uniformEnsemble, m]; ring

/-- Standard adaptive two-stage uniform `Encryption.INDCPA` for `baseScheme k p noise` from
standard `PrimeLWE.PrimeDecisionLWE` (requiring only the built-in `noise.tvErr_negligible`). -/
theorem baseScheme_indCPA {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    {noise : PrimeLWE.BoundedPrimeNoise p}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat)
    (hLWE : PrimeLWE.PrimeDecisionLWE k (fun κ => samples (k κ) (p κ) κ) p noise.law) :
    Encryption.INDCPA (baseScheme k p noise).keyGen (baseScheme k p noise).encrypt := by
  intro adversary hadversary
  have hkPoly : PolynomiallyBounded k := hk.polynomiallyBounded
  have hpsize : PolynomiallyBounded fun κ => bitWidth (p κ) :=
    (computableInPolyTime_bitWidth hp).polynomiallyBounded
  have hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ :=
    (computableInPolyTime_samples hk hp ComputableInPolyTime.id').polynomiallyBounded
  let lweDist : Distinguisher := fun κ word =>
    Encryption.keyDistinguisher (baseScheme k p noise).encrypt adversary κ
      (encMatrixToPublicWord (k κ) (samples (k κ) (p κ) κ) (p κ) word)
  have hLWEneg := hLWE lweDist <| by
    have hκ := ComputableInPolyTime.fst encUnary encBits
    exact (Encryption.isPPT_keyDistinguisher (isPPTOn_baseScheme_encrypt noise hk hp)
      hadversary).on.preprocess (prepare := fun q : ℕ × List Bool =>
        (q.1, encMatrixToPublicWord (k q.1) (samples (k q.1) (p q.1) q.1) (p q.1) q.2))
      (hκ.prod (computableInPolyTime_encMatrixToPublicWord (hk.comp' hκ)
        (computableInPolyTime_samples (hk.comp' hκ) (hp.comp' hκ) hκ) (hp.comp' hκ)
        (ComputableInPolyTime.snd encUnary encBits)))
  exact negligible_of_le
    ((((Cslib.PolynomiallyBounded.negligible_div_two_pow
          (by fun_prop : PolynomiallyBounded fun κ => k κ + samples (k κ) (p κ) κ * k κ)).add
        (noise.tvErr_negligible.polynomiallyBounded_mul hmPoly)).const_mul 2).add
      ((hLWEneg.const_mul 2).add
        (Cslib.PolynomiallyBounded.negligible_div_two_pow (by unfold rows; fun_prop))))
    (baseScheme_indCPA_pointwise noise adversary)

end Cslib.Crypto.Homomorphic.PrimeGSW
