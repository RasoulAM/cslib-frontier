/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.CenteredBinomial
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.CenteredBinomial
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Generic LWE key generation, sampling, and serialization

Uniform power-of-two residue sampling, centered-binomial error sampling, LWE public matrix
generation `[B * t + e | B]`, flat uniform random tapes, serialized list/word codecs, exact
distributional bridges to `DecisionLWE`, and uniform strict polynomial-time certificates.

Source-deviation note relative to [Regev2009, Section 5] and [GentrySahaiWaters2013, Sections 2
and 3.1]: `keyGen` checks `if A = 0` on `A = publicMatrixInt inputs.publicPart inputs.secret
inputs.error` (and `keyGenSerialized` checks `if pk.any id`), replacing any `A = 0` draw with
`(clampPublicMatrix n m w 0, fallbackSecret n w)` (serialized as `(clampPublicWord n m w [],
secretSerialized n w [1])`). Specifically:
* When `m = 0 ∨ w = 0`, every public matrix is `0`, so `clampPublicMatrix n m w 0 = 0` and
  `clampPublicWord n m w` always returns `[]`, while `keyGen` still replaces `inputs.secret` with
  `fallbackSecret n w` (nontrivial when `0 < n` and `0 < w`).
* When `n = 0`, `0 < m`, and `0 < w`, `clampPublicMatrix 0 m w 0` is nonzero with `(0, 0)` entry
  `fallbackEntry w`, corresponding to nonzero LWE error `fallbackEntry w` rather than zero error.
* When `0 < n`, `0 < m`, and `0 < w`, `(clampPublicMatrix n m w 0, fallbackSecret n w)` equals
  `(publicMatrixInt (fallbackEntry w • E_{0,0}) (fallbackSecret n w) 0, fallbackSecret n w)`: a
  fixed, publicly known, zero-error, non-confidential fallback key pair. Generated public keys are
  nonzero and decrypt with zero error under `fallbackSecret n w`; IND-CPA and LoR-CPA hold not
  because the fallback key is confidential, but because `A = 0` is a single matrix event whose
  extremal `±1` distinguishing gap is already covered by the uniform leftover-hash bound
  (`Game.advantage_uniformOfFintype_bind_ite_le`) after pre-composing Decision-LWE reductions with
  `clampPublicWord`.
Unfiltered LWE sample pairs for query-mask protocols are exposed separately as `samplePair` and
`samplePairSerialized`.

## Main definitions

* `Cslib.Crypto.LWE.secretVector`: the expanded secret `(1, -t)`.
* `Cslib.Crypto.LWE.publicMatrixInt`: `[B * t + e | B]` with integer errors cast modulo `2 ^ w`.
* `Cslib.Crypto.LWE.sampleResidue`, `Cslib.Crypto.LWE.sampleVector`,
  `Cslib.Crypto.LWE.sampleMatrix`: uniform modular samplers.
* `Cslib.Crypto.LWE.KeyInputs`, `Cslib.Crypto.LWE.sampleKeyInputs`,
  `Cslib.Crypto.LWE.samplePair`, `Cslib.Crypto.LWE.fallbackEntry`,
  `Cslib.Crypto.LWE.fallbackSecret`, `Cslib.Crypto.LWE.clampPublicMatrix`,
  `Cslib.Crypto.LWE.keyGen`: typed LWE sample generation, nonzero public-matrix clamping, and
  nonzero-clamped PKE key generation.
* `Cslib.Crypto.LWE.noiseLaw`: scalar centered-binomial modular error distribution.
* `Cslib.Crypto.LWE.SerializedKeyInputs`, `Cslib.Crypto.LWE.encSerializedKeyInputs`,
  `Cslib.Crypto.LWE.sampleKeyInputsSerialized`, `Cslib.Crypto.LWE.serializeKeyInputs`,
  `Cslib.Crypto.LWE.decodeKeyInputs`: serialized random key inputs, encoding, and defaulted
  decoders.
* `Cslib.Crypto.LWE.serializePublicMatrix`, `Cslib.Crypto.LWE.serializeSecret`,
  `Cslib.Crypto.LWE.decodeSecret`: bit-word encodings for LWE matrices and secrets.
* `Cslib.Crypto.LWE.secretProductResidue`: signed binary row inner product with `(1, -secret)`.
* `Cslib.Crypto.LWE.publicRowHead`, `Cslib.Crypto.LWE.publicMatrixSerialized`,
  `Cslib.Crypto.LWE.secretSerialized`, `Cslib.Crypto.LWE.samplePairSerialized`,
  `Cslib.Crypto.LWE.validPublicWord`, `Cslib.Crypto.LWE.clampPublicWord`,
  `Cslib.Crypto.LWE.keyGenSerialized`: executable bit-word sample generation, public-word
  validation and nonzero clamping, and PKE key generation.

## Main results

* `Cslib.Crypto.LWE.publicMatrix_mulVec_secretVector`,
  `Cslib.Crypto.LWE.publicMatrixInt_mulVec_secretVector`,
  `Cslib.Crypto.LWE.publicMatrixInt_zero`: exact inner-product error identity and zero-input
  normalization.
* `Cslib.Crypto.LWE.secretProductResidue_eq`,
  `Cslib.Crypto.LWE.secretProductResidue_eq_dotProduct`: exact `ZMod.val` characterization of
  `secretProductResidue`.
* `Cslib.Crypto.LWE.mem_support_sampleKeyInputs_iff`,
  `Cslib.Crypto.LWE.fst_ne_zero_of_mem_support_keyGen`,
  `Cslib.Crypto.LWE.exists_keyInputs_of_mem_support_keyGen`,
  `Cslib.Crypto.LWE.validPublicWord_of_mem_support_keyGenSerialized`: coordinatewise error bound,
  nonzero supported public keys for `0 < m` and `0 < w`, valid key-input witnesses for `0 < n`, and
  `validPublicWord` acceptance on `keyGenSerialized` support for `0 < m` and `0 < w`.
* `Cslib.Crypto.LWE.exists_uniform_seed_sampleKeyInputs`: flat uniform bit-tape realization.
* `Cslib.Crypto.LWE.noiseLaw_zero`, `Cslib.Crypto.LWE.pi_noiseLaw_zero`: zero-parameter
  centered-binomial modular noise and its independent product are the point mass at `0`.
* `Cslib.Crypto.LWE.eval_samplePair_publicMatrix`,
  `Cslib.Crypto.LWE.eval_samplePairSerialized_publicWord`,
  `Cslib.Crypto.LWE.eval_keyGen_publicMatrix`, `Cslib.Crypto.LWE.eval_keyGen_publicWord`,
  `Cslib.Crypto.LWE.eval_keyGenSerialized_publicWord`: distributional bridges to
  `LWE.publicMatrixLaw` and `LWE.realEnsemble`.
* `Cslib.Crypto.LWE.map_toBinary_matrix_uniform`,
  `Cslib.Crypto.LWE.map_toBinary_rowVec_uniform`, `Cslib.Crypto.LWE.map_ofRowWord_uniformList`:
  bit-word pushforward equalities between uniform `ZMod (2 ^ w)` matrices/vectors and
  `BitString.uniformList`.
* `Cslib.Crypto.LWE.isPPTOn_sampleKeyInputsSerialized`,
  `Cslib.Crypto.LWE.computableInPolyTime_publicMatrixSerialized`,
  `Cslib.Crypto.LWE.computableInPolyTime_secretSerialized`,
  `Cslib.Crypto.LWE.computableInPolyTime_secretProductResidue`,
  `Cslib.Crypto.LWE.computableInPolyTime_validPublicWord`,
  `Cslib.Crypto.LWE.computableInPolyTime_clampPublicWord`,
  `Cslib.Crypto.LWE.isPPTOn_samplePairSerialized`,
  `Cslib.Crypto.LWE.isPPTOn_keyGenSerialized`: uniform strict polynomial-time certificates.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*]
  [Regev2009]
* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  Sections 2 and 3.1.
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, Algorithm 8][NISTFIPS203]
  for the finite centered-binomial error distribution.
-/

@[expose] public section

namespace Cslib.Crypto.LWE

open ProbComp Probability BitString Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### Secret vectors and LWE matrix identities -/

/-- The secret vector has leading coordinate one, followed by the negated secret entries. -/
def secretVector {n w : ℕ} (t : Fin n → ZMod (2 ^ w)) : Fin (n + 1) → ZMod (2 ^ w) :=
  Fin.cons 1 (-t)

/-- Multiplying `[B * t + error | B]` by `(1, -t)` recovers the modular error vector. -/
theorem publicMatrix_mulVec_secretVector {n m w : ℕ}
    (B : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (t : Fin n → ZMod (2 ^ w)) (error : Fin m → ZMod (2 ^ w)) :
    publicMatrix B t error *ᵥ secretVector t = error := by
  ext i
  simp [publicMatrix, secretVector, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The LWE public matrix `[B * t + error | B]`, with integer errors cast modulo `2 ^ w`. -/
def publicMatrixInt {n m w : ℕ} (B : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (t : Fin n → ZMod (2 ^ w)) (error : Fin m → ℤ) :
    _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) :=
  publicMatrix B t fun i => (error i : ZMod (2 ^ w))

/-- Multiplying `[B * t + error | B]` by `(1, -t)` recovers the cast integer errors. -/
theorem publicMatrixInt_mulVec_secretVector {n m w : ℕ}
    (B : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (t : Fin n → ZMod (2 ^ w)) (error : Fin m → ℤ) :
    publicMatrixInt B t error *ᵥ secretVector t = fun i => (error i : ZMod (2 ^ w)) :=
  publicMatrix_mulVec_secretVector B t _

/-- All-zero matrix, secret, and integer error inputs produce the zero LWE public matrix. -/
@[simp] theorem publicMatrixInt_zero (n m w : ℕ) :
    publicMatrixInt (0 : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) 0 0 = 0 := by
  ext i j
  refine Fin.cases ?_ (fun _ => ?_) j <;> simp [publicMatrixInt, publicMatrix]

/-! ### Typed LWE key sampling -/

/-- Sample a uniformly random residue modulo `2 ^ w` from `w` fair bits. -/
noncomputable def sampleResidue (w : ℕ) : ProbComp (ZMod (2 ^ w)) :=
  ((↑) : ℕ → ZMod (2 ^ w)) <$> sampleBinaryNat w

/-- A uniform residue sample has the uniform finite-ring law modulo `2 ^ w`. -/
@[simp] theorem eval_sampleResidue (w : ℕ) :
    ProbComp.eval (sampleResidue w) = PMF.uniformOfFintype (ZMod (2 ^ w)) := by
  rw [sampleResidue, ProbComp.eval_map, eval_sampleBinaryNat_eq_map_val, PMF.map_comp]
  simp only [Function.comp_def, ZMod.natCast_zmod_val, ← Function.id_def, PMF.map_id]

/-- Sample a uniformly random residue vector of length `count` modulo `2 ^ w`. -/
noncomputable def sampleVector (count w : ℕ) : ProbComp (Fin count → ZMod (2 ^ w)) :=
  OracleComp.replicateFin count (sampleResidue w)

/-- A uniform residue vector sample has the uniform product law modulo `2 ^ w`. -/
@[simp] theorem eval_sampleVector (count w : ℕ) :
    ProbComp.eval (sampleVector count w) =
      PMF.uniformOfFintype (Fin count → ZMod (2 ^ w)) := by
  simp only [sampleVector, ProbComp.eval_replicateFin, eval_sampleResidue,
    PMF.pi_uniformOfFintype]

/-- Sample a uniformly random `rows × cols` matrix modulo `2 ^ w`. -/
noncomputable def sampleMatrix (rows cols w : ℕ) :
    ProbComp (_root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) :=
  OracleComp.replicateFin rows (sampleVector cols w)

/-- A uniform matrix sample has the uniform finite-matrix law modulo `2 ^ w`. -/
@[simp] theorem eval_sampleMatrix (rows cols w : ℕ) :
    ProbComp.eval (sampleMatrix rows cols w) =
      PMF.uniformOfFintype (_root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) := by
  unfold _root_.Matrix
  simp only [sampleMatrix, ProbComp.eval_replicateFin, eval_sampleVector,
    PMF.pi_uniformOfFintype]
  congr 1

/-- The separately sampled secret, public-matrix part, and integer errors. -/
structure KeyInputs (n m w : ℕ) where
  /-- Uniform secret entries. -/
  secret : Fin n → ZMod (2 ^ w)
  /-- Uniform public matrix entries. -/
  publicPart : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))
  /-- Independent bounded integer errors. -/
  error : Fin m → ℤ

/-- Draw the three inputs independently, using the specified finite centered-binomial error law. -/
noncomputable def sampleKeyInputs (n m w η : ℕ) : ProbComp (KeyInputs n m w) := do
  let secret ← sampleVector n w
  let publicPart ← sampleMatrix m n w
  let error ← OracleComp.replicateFin m (sampleCenteredBinomial η)
  return ⟨secret, publicPart, error⟩

/-- The complete joint law retains the independence of the secret, public part, and errors. -/
theorem eval_sampleKeyInputs (n m w η : ℕ) :
    ProbComp.eval (sampleKeyInputs n m w η) = (do
      let secret ← PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
      let publicPart ← PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
      let error ← ProbComp.eval (OracleComp.replicateFin m (sampleCenteredBinomial η))
      pure (KeyInputs.mk secret publicPart error)) := by
  simp only [pmf_norm, sampleKeyInputs, eval_sampleVector, eval_sampleMatrix]

/-- Every secret and public part is possible; the exact error restriction is coordinatewise. -/
theorem mem_support_sampleKeyInputs_iff (n m w η : ℕ) (inputs : KeyInputs n m w) :
    inputs ∈ (ProbComp.eval (sampleKeyInputs n m w η)).support ↔
      ∀ i, (inputs.error i).natAbs ≤ η := by
  cases inputs
  simp only [sampleKeyInputs, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleVector,
    eval_sampleMatrix, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    PMF.mem_support_uniformOfFintype, true_and, KeyInputs.mk.injEq,
    ProbComp.mem_support_replicateFin_iff, mem_support_sampleCenteredBinomial_iff]
  exact ⟨fun ⟨_, _, _, h, rfl, rfl, rfl⟩ => h, fun h => ⟨_, _, _, h, rfl, rfl, rfl⟩⟩

/-- Sample an unfiltered LWE matrix `[B * t + e | B]` paired with the sampled secret `t`. Use
`keyGen` for public-key encryption key generation, which excludes all-zero public matrices. -/
noncomputable def samplePair (n m w η : ℕ) :
    ProbComp (_root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))) := do
  let inputs ← sampleKeyInputs n m w η
  return (publicMatrixInt inputs.publicPart inputs.secret inputs.error, inputs.secret)

/-- Canonical fallback residue for `clampPublicMatrix` and `clampPublicWord`: `1` for `w ≤ 2` and
`2 ^ (w - 1) + 1` for `w ≥ 3`, setting both the low bit and (for `w ≥ 3`) the half-modulus bit so
fresh encryptions under the fixed publicly known fallback matrix mask bit `0` and do not decrypt
under an all-zero secret key across positive modulus widths. -/
def fallbackEntry (w : ℕ) : ℕ :=
  if w ≤ 2 then 1 else 2 ^ (w - 1) + 1

/-- Canonical publicly known fallback secret vector `(1, 0, …, 0)` paired with
`clampPublicMatrix n m w 0` whenever `keyGen` draws `A = 0`. -/
def fallbackSecret (n w : ℕ) : Fin n → ZMod (2 ^ w) :=
  fun k => if k.val = 0 then 1 else 0

/-- Replace `A = 0` with the canonical fallback matrix (nonzero when `0 < m` and `0 < w`, and `0`
when `m = 0 ∨ w = 0`). For `0 < n`, the fallback equals
`publicMatrixInt (fallbackEntry w • E_{0,0}) (fallbackSecret n w) 0` (zero error under the fixed
publicly known secret `fallbackSecret n w`); at `n = 0` (`0 < m`, `0 < w`), its `(0, 0)` entry
corresponds to nonzero error `fallbackEntry w`. -/
def clampPublicMatrix (n m w : ℕ)
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) :=
  if A = 0 then
    _root_.Matrix.of fun i j =>
      if i.val = 0 ∧ j.val ≤ 1 then (fallbackEntry w : ZMod (2 ^ w)) else 0
  else A

/-- Clamping produces a nonzero public matrix whenever `0 < m` and `0 < w`. -/
theorem clampPublicMatrix_ne_zero {n m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) :
    clampPublicMatrix n m w A ≠ 0 := by
  unfold clampPublicMatrix
  by_cases hA : A = 0
  · simp only [hA, ↓reduceIte]
    intro hzero
    have hentry : (_root_.Matrix.of fun (i : Fin m) (j : Fin (n + 1)) =>
        if i.val = 0 ∧ j.val ≤ 1 then (fallbackEntry w : ZMod (2 ^ w)) else 0)
          ⟨0, hm⟩ 0 = 0 := by
      rw [hzero]
      rfl
    simp only [_root_.Matrix.of_apply, Fin.val_zero, zero_le, and_self, ↓reduceIte] at hentry
    have hval := congrArg ZMod.val hentry
    have hlt : 0 < fallbackEntry w ∧ fallbackEntry w < 2 ^ w := by
      unfold fallbackEntry
      by_cases hw2 : w ≤ 2
      · simp only [hw2, ↓reduceIte]
        exact ⟨Nat.one_pos, Nat.one_lt_two_pow hw.ne'⟩
      · simp only [hw2, ↓reduceIte]
        have hpow : 1 < 2 ^ (w - 1) := Nat.one_lt_two_pow (by omega)
        have htwo : 2 ^ w = 2 * 2 ^ (w - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hw]
          rw [pow_succ, Nat.mul_comm]
        omega
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt.2] at hval
    exact hlt.1.ne' hval
  · simp only [hA, ↓reduceIte, ne_eq, not_false_eq_true]

/-- When `m = 0` or `w = 0`, the matrix space is a singleton, so clamping is the identity. -/
theorem clampPublicMatrix_eq_self_of_zero {n m w : ℕ} (h : m = 0 ∨ w = 0)
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) :
    clampPublicMatrix n m w A = A := by
  rcases h with rfl | rfl
  · ext i
    exact i.elim0
  · have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    ext i j
    exact Subsingleton.elim _ _

/-- Generate an LWE public matrix `A = [B * t + e | B]` paired with the sampled secret `t`,
checking `if A = 0` and replacing any `A = 0` draw with the fixed publicly known fallback pair
`(clampPublicMatrix n m w 0, fallbackSecret n w)` (nonzero when `0 < m` and `0 < w`, zero-error and
non-confidential for `0 < n`, having nonzero error `fallbackEntry w` at `n = 0` when `0 < m` and
`0 < w`, and still replacing `inputs.secret` with `fallbackSecret n w` when `m = 0 ∨ w = 0`). -/
noncomputable def keyGen (n m w η : ℕ) :
    ProbComp (_root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))) := do
  let inputs ← sampleKeyInputs n m w η
  let A := publicMatrixInt inputs.publicPart inputs.secret inputs.error
  return if A = 0 then (clampPublicMatrix n m w 0, fallbackSecret n w) else (A, inputs.secret)

/-- Every public matrix in the support of `keyGen n m w η` is nonzero when `0 < m` and `0 < w`. -/
theorem fst_ne_zero_of_mem_support_keyGen {n m w η : ℕ} (hm : 0 < m) (hw : 0 < w)
    {keys : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))}
    (hkeys : keys ∈ (ProbComp.eval (keyGen n m w η)).support) :
    keys.1 ≠ 0 := by
  supp_cases hkeys [keyGen] with ⟨inputs, _, rfl⟩
  by_cases hA : publicMatrixInt inputs.publicPart inputs.secret inputs.error = 0
  · simp only [hA, ↓reduceIte]
    exact clampPublicMatrix_ne_zero hm hw 0
  · simp only [hA, ↓reduceIte, ne_eq, not_false_eq_true]

/-- When `0 < n`, every key pair in the support of `keyGen n m w η` arises from some supported
`KeyInputs n m w` draw with `|error i| ≤ η` (including the clamped fallback pair, which uses
`fallbackSecret n w` and zero error). -/
theorem exists_keyInputs_of_mem_support_keyGen {n m w η : ℕ} (hn : 0 < n)
    {keys : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))}
    (hkeys : keys ∈ (ProbComp.eval (keyGen n m w η)).support) :
    ∃ inputs ∈ (ProbComp.eval (sampleKeyInputs n m w η)).support,
      keys = (publicMatrixInt inputs.publicPart inputs.secret inputs.error, inputs.secret) := by
  supp_cases hkeys [keyGen] with ⟨inputs, hinputs, rfl⟩
  by_cases hA : publicMatrixInt inputs.publicPart inputs.secret inputs.error = 0
  · simp only [hA, ↓reduceIte]
    let fb : KeyInputs n m w :=
      ⟨fallbackSecret n w,
        _root_.Matrix.of fun i j =>
          if i.val = 0 ∧ j.val = 0 then (fallbackEntry w : ZMod (2 ^ w)) else 0,
        0⟩
    refine ⟨fb, ?_, Prod.ext ?_ rfl⟩
    · rw [mem_support_sampleKeyInputs_iff]
      intro _
      exact Nat.zero_le η
    · ext i j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [fb, clampPublicMatrix, ↓reduceIte, _root_.Matrix.of_apply, Fin.val_zero, zero_le,
          and_true, publicMatrixInt, publicMatrix, Fin.cons_zero, _root_.Matrix.mulVec, dotProduct,
          fallbackSecret, Pi.zero_apply, Int.cast_zero, add_zero]
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro b _ hb
          have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
          simp [hb0]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · have hle : (k.val + 1 ≤ 1) ↔ (k.val = 0) := by omega
        simp [fb, clampPublicMatrix, publicMatrixInt, publicMatrix, hle]
  · simp only [hA, ↓reduceIte]
    exact ⟨inputs, hinputs, rfl⟩

/-! ### Flat uniform tapes for key sampling -/

/-- A residue uses a uniform word of exactly its binary width. -/
theorem exists_uniform_seed_sampleResidue (w : ℕ) :
    ∃ evaluate : List Bool → ZMod (2 ^ w),
      ProbComp.eval (sampleResidue w) = (BitString.uniformList w).map evaluate := by
  refine ⟨fun bits => (BitString.binaryValue bits : ZMod (2 ^ w)), ?_⟩
  simp only [pmf_norm, sampleResidue, sampleBinaryNat, BitString.eval_sampleList]

/-- Independent residues use disjoint width-sized blocks. -/
theorem exists_uniform_seed_sampleVector (count w : ℕ) :
    ∃ evaluate : List Bool → Fin count → ZMod (2 ^ w),
      ProbComp.eval (sampleVector count w) =
        (BitString.uniformList (count * w)).map evaluate := by
  obtain ⟨evaluate, hlaw⟩ := exists_uniform_seed_sampleResidue w
  exact ⟨_, ProbComp.eval_replicateFin_of_uniformList count w _ evaluate hlaw⟩

/-- Independent rows use disjoint row-sized blocks. -/
theorem exists_uniform_seed_sampleMatrix (rows cols w : ℕ) :
    ∃ evaluate : List Bool → _root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)),
      ProbComp.eval (sampleMatrix rows cols w) =
        (BitString.uniformList (rows * (cols * w))).map evaluate := by
  obtain ⟨evaluate, hlaw⟩ := exists_uniform_seed_sampleVector cols w
  exact ⟨_, ProbComp.eval_replicateFin_of_uniformList rows (cols * w) _ evaluate hlaw⟩

/-- All key-generation inputs are independent functions of disjoint parts of one finite tape. -/
theorem exists_uniform_seed_sampleKeyInputs (n m w η : ℕ) :
    ∃ evaluate : List Bool → KeyInputs n m w,
      ProbComp.eval (sampleKeyInputs n m w η) =
        (BitString.uniformList (n * w + m * (n * w) + m * (2 * η))).map evaluate := by
  obtain ⟨secret, hsecret⟩ := exists_uniform_seed_sampleVector n w
  obtain ⟨publicPart, hpublicPart⟩ := exists_uniform_seed_sampleMatrix m n w
  have herror := ProbComp.eval_replicateFin_of_uniformList m (2 * η)
    (sampleCenteredBinomial η) _ (eval_sampleCenteredBinomial_eq_map η)
  have hrest (t : Fin n → ZMod (2 ^ w)) :=
    ProbComp.eval_bind_of_uniformList (m * (n * w)) (m * (2 * η))
      (sampleMatrix m n w)
      (fun B => KeyInputs.mk t B <$> OracleComp.replicateFin m (sampleCenteredBinomial η))
      publicPart _ hpublicPart (fun B => by rw [ProbComp.eval_map, herror, PMF.map_comp])
  have hfull := ProbComp.eval_bind_of_uniformList (n * w) (m * (n * w) + m * (2 * η))
    (sampleVector n w) _ secret _ hsecret hrest
  exact ⟨_, by simpa only [sampleKeyInputs, bind_pure_comp, Nat.add_assoc] using hfull⟩

/-! ### Serialized random inputs, key serialization, and Decision-LWE bridges -/

/-- Secret entries, public-matrix rows, and signed errors, without dependent dimensions. -/
@[ext]
structure SerializedKeyInputs where
  /-- List of secret vector residue representatives. -/
  secret : List ℕ
  /-- List of public-matrix rows (`m` rows of `n` residue representatives). -/
  publicPart : List (List ℕ)
  /-- List of signed integer errors. -/
  error : List ℤ
  deriving DecidableEq, Repr

/-- Binary residues and signed binary errors, with all list and pair framing. -/
enc_structure encSerializedKeyInputs : SerializedKeyInputs where
  secret : (encList encNat), publicPart : (encList (encList encNat)), error : (encList encIntBin)

attribute [fun_prop] encSerializedKeyInputs_secret_polyTime
  encSerializedKeyInputs_publicPart_polyTime encSerializedKeyInputs_error_polyTime
  encSerializedKeyInputs_mk_polyTime

/-- Independently sample every key-input entry using binary residues and signed errors. -/
noncomputable def sampleKeyInputsSerialized (n m w η : ℕ) : ProbComp SerializedKeyInputs := do
  let secret ← OracleComp.replicate n (sampleBinaryNat w)
  let publicPart ← OracleComp.replicate m (OracleComp.replicate n (sampleBinaryNat w))
  let error ← OracleComp.replicate m (sampleCenteredBinomial η)
  return { secret, publicPart, error }

/-- List every residue's canonical representative and every signed error in coordinate order. -/
def serializeKeyInputs {n m w : ℕ} (inputs : KeyInputs n m w) : SerializedKeyInputs where
  secret := List.ofFn fun i => (inputs.secret i).val
  publicPart := List.ofFn fun i => List.ofFn fun j => (inputs.publicPart i j).val
  error := List.ofFn inputs.error

/-- Read fixed dimensions from arbitrary lists, padding absent entries with zero and reducing
natural representatives modulo `2 ^ w`. Excess entries are ignored. -/
def decodeKeyInputs (n m w : ℕ) (inputs : SerializedKeyInputs) : KeyInputs n m w :=
  ⟨fun i => (inputs.secret.getD i.val 0 : ZMod (2 ^ w)),
    fun i j => ((inputs.publicPart.getD i.val []).getD j.val 0 : ZMod (2 ^ w)),
    fun i => inputs.error.getD i.val 0⟩

/-- Canonical lists decode to their original typed key inputs, including empty dimensions. -/
@[simp] theorem decode_serializeKeyInputs {n m w : ℕ} (inputs : KeyInputs n m w) :
    decodeKeyInputs n m w (serializeKeyInputs inputs) = inputs := by
  cases inputs
  simp only [decodeKeyInputs, serializeKeyInputs, List.getD_ofFn, ZMod.natCast_zmod_val]

/-- The efficient key-input sampler has exactly the typed sampler's joint law, including the
independence of the secret, public-matrix part, and signed errors. -/
theorem eval_sampleKeyInputsSerialized (n m w η : ℕ) :
    ProbComp.eval (sampleKeyInputsSerialized n m w η) =
      (ProbComp.eval (sampleKeyInputs n m w η)).map serializeKeyInputs := by
  have herror := ProbComp.eval_replicateFin_map
    (PMF.map_id (ProbComp.eval (sampleCenteredBinomial η))).symm m
  rw [eval_sampleKeyInputs]
  simp only [pmf_norm, sampleKeyInputsSerialized, eval_replicate_sampleBinaryNat,
    eval_replicate_replicate_sampleBinaryNat, herror, _root_.Matrix, serializeKeyInputs, id]

/-- Decoding the efficient sampled lists recovers the mathematical key-input sampler. -/
theorem eval_decodeKeyInputs_sampleKeyInputsSerialized (n m w η : ℕ) :
    ProbComp.eval (decodeKeyInputs n m w <$> sampleKeyInputsSerialized n m w η) =
      ProbComp.eval (sampleKeyInputs n m w η) := by
  rw [ProbComp.eval_map, eval_sampleKeyInputsSerialized, PMF.map_comp]
  simp only [Function.comp_def, decode_serializeKeyInputs, ← Function.id_def, PMF.map_id]

/-- Canonical public matrices use the generic fixed-width row-major representation. -/
def serializePublicMatrix {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) : List Bool :=
  Cslib.Matrix.toBinary A

/-- Canonical secret residues are consecutive low-order-first words. -/
def serializeSecret {n w : ℕ} (secret : Fin n → ZMod (2 ^ w)) : List Bool :=
  Cslib.Matrix.toBinary (fun _ : Fin 1 => secret)

/-- Total secret decoding reads the declared number of residue words, padding with zero bits. -/
def decodeSecret (n w : ℕ) (word : List Bool) : Fin n → ZMod (2 ^ w) :=
  Cslib.Matrix.ofBinary 1 n w word 0

/-- Canonical secret words retain every residue. -/
@[simp] theorem decode_serializeSecret {n w : ℕ} (secret : Fin n → ZMod (2 ^ w)) :
    decodeSecret n w (serializeSecret secret) = secret := by
  exact congrArg (fun A => A 0) (Cslib.Matrix.ofBinary_toBinary (fun _ : Fin 1 => secret))

/-- The canonical representative of a decoded secret residue is the corresponding word entry, for
every word. -/
theorem val_decodeSecret (n w : ℕ) (word : List Bool) (k : Fin n) :
    (decodeSecret n w word k).val = Cslib.Matrix.binaryEntry n w word 0 k.val := by
  simp only [decodeSecret, Cslib.Matrix.ofBinary_apply, ZMod.val_natCast, Fin.val_zero]
  exact Nat.mod_eq_of_lt (Cslib.Matrix.binaryEntry_lt n w word 0 k.val)

/-- Entry `k` of a canonical secret word is the canonical representative of the `k`-th residue. -/
theorem binaryEntry_serializeSecret {n w : ℕ} (secret : Fin n → ZMod (2 ^ w)) (k : Fin n) :
    Cslib.Matrix.binaryEntry n w (serializeSecret secret) 0 k.val = (secret k).val := by
  rw [← val_decodeSecret, decode_serializeSecret]

/-- Compute the canonical residue modulo `2 ^ w` of row `row` of an `(n + 1)`-column binary matrix
`ciphertextWord` multiplied by `secretVector (decodeSecret n w secretWord)` using signed binary
subtraction. -/
def secretProductResidue (n w row : ℕ) (secretWord ciphertextWord : List Bool) : ℕ :=
  (((Cslib.Matrix.binaryEntry (n + 1) w ciphertextWord row 0 : ℤ) -
    (((List.range n).map fun j =>
      Cslib.Matrix.binaryEntry (n + 1) w ciphertextWord row (j + 1) *
        Cslib.Matrix.binaryEntry n w secretWord 0 j).sum : ℕ)) % (2 ^ w : ℤ)).toNat

/-- At width zero, `secretProductResidue` reduces modulo `1` and returns `0`. -/
@[simp] theorem secretProductResidue_zero (n row : ℕ) (secretWord ciphertextWord : List Bool) :
    secretProductResidue n 0 row secretWord ciphertextWord = 0 := by
  simp [secretProductResidue]

/-- Signed word arithmetic computes the canonical residue of row `row` paired with
`(1, -secret)`. -/
theorem secretProductResidue_eq (n w row : ℕ) (secretWord ciphertextWord : List Bool) :
    secretProductResidue n w row secretWord ciphertextWord =
      ((Cslib.Matrix.binaryEntry (n + 1) w ciphertextWord row 0 : ZMod (2 ^ w)) -
        ∑ j : Fin n,
          (Cslib.Matrix.binaryEntry (n + 1) w ciphertextWord row (j.val + 1) : ZMod (2 ^ w)) *
            decodeSecret n w secretWord j).val := by
  unfold secretProductResidue
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← Nat.cast_two, ← Nat.cast_pow,
    ← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  simp [decodeSecret, Cslib.Matrix.ofBinary_apply]

/-- For `row : Fin r`, `secretProductResidue` computes the canonical residue of row `row` of
`Matrix.ofBinary r (n + 1) w ciphertextWord` dotted with
`secretVector (decodeSecret n w secretWord)`. -/
theorem secretProductResidue_eq_dotProduct {r : ℕ} (n w : ℕ) (row : Fin r)
    (secretWord ciphertextWord : List Bool) :
    secretProductResidue n w row.val secretWord ciphertextWord =
      (Cslib.Matrix.ofBinary r (n + 1) w ciphertextWord row ⬝ᵥ
        secretVector (decodeSecret n w secretWord)).val := by
  rw [secretProductResidue_eq]
  congr 1
  simp [secretVector, dotProduct, Fin.sum_univ_succ, Cslib.Matrix.ofBinary_apply, sub_eq_add_neg]

/-- A serialized public matrix has exact bit length `m * (n + 1) * w`. -/
@[simp] theorem length_serializePublicMatrix {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) :
    (serializePublicMatrix A).length = m * (n + 1) * w :=
  Cslib.Matrix.length_toBinary A

/-- A serialized secret vector has exact bit length `n * w`. -/
@[simp] theorem length_serializeSecret {n w : ℕ} (secret : Fin n → ZMod (2 ^ w)) :
    (serializeSecret secret).length = n * w := by
  simpa only [serializeSecret, Nat.one_mul] using
    Cslib.Matrix.length_toBinary (fun _ : Fin 1 => secret)

private def matrixBitsEquiv (rows cols w : ℕ) :
    _root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)) ≃ (Fin (rows * cols * w) → Bool) where
  toFun M k := (Cslib.Matrix.toBinary M)[k.val]'(by simp)
  invFun b := Cslib.Matrix.ofBinary rows cols w (List.ofFn b)
  left_inv M := by
    have h : List.ofFn (fun k : Fin (rows * cols * w) =>
        (Cslib.Matrix.toBinary M)[k.val]'(by simp)) = Cslib.Matrix.toBinary M :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    dsimp only
    rw [h, Cslib.Matrix.ofBinary_toBinary]
  right_inv b := by
    have hlen : (List.ofFn b).length = rows * cols * w := by simp
    have h : Cslib.Matrix.toBinary (Cslib.Matrix.ofBinary rows cols w (List.ofFn b)) =
        List.ofFn b :=
      Cslib.Matrix.toBinary_ofBinary hlen
    funext k
    simp [h]

/-- Serializing a uniform `rows × cols` matrix over `ZMod (2 ^ w)` via `Cslib.Matrix.toBinary`
yields `BitString.uniformList (rows * cols * w)`. -/
theorem map_toBinary_matrix_uniform (rows cols w : ℕ) :
    (PMF.uniformOfFintype (_root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)))).map
        Cslib.Matrix.toBinary =
      BitString.uniformList (rows * cols * w) := by
  unfold BitString.uniformList
  relabel_uniform (matrixBitsEquiv rows cols w) with M
  exact (List.ext_getElem (by simp) fun i _ _ => by simp [matrixBitsEquiv]).symm

/-- Serializing a uniform `m`-dimensional vector over `ZMod (2 ^ w)` produces
`BitString.uniformList (m * w)`. -/
theorem map_toBinary_rowVec_uniform (m w : ℕ) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))).map serializeSecret =
      BitString.uniformList (m * w) := by
  have h := map_toBinary_matrix_uniform 1 m w
  rw [Nat.one_mul] at h
  rw [← h]
  relabel_uniform (Equiv.funUnique (Fin 1) (Fin m → ZMod (2 ^ w))).symm

/-- Decoding a uniform bit word of length `m * w` produces the uniform `m`-dimensional vector over
`ZMod (2 ^ w)`. -/
theorem map_ofRowWord_uniformList (m w : ℕ) :
    (BitString.uniformList (m * w)).map (decodeSecret m w) =
      PMF.uniformOfFintype (Fin m → ZMod (2 ^ w)) := by
  rw [← map_toBinary_rowVec_uniform m w, PMF.map_comp]
  simp only [Function.comp_def, decode_serializeSecret, ← Function.id_def, PMF.map_id]

/-- Compute the leading entry `B * secret + error` of a public row in binary arithmetic. -/
def publicRowHead (n w : ℕ) (inputs : SerializedKeyInputs) (i : ℕ) : ℕ :=
  (((((List.range n).map fun j =>
    (inputs.publicPart.getD i []).getD j 0 * inputs.secret.getD j 0).sum : ℕ) +
      inputs.error.getD i 0 : ℤ) % (2 ^ w : ℤ)).toNat

/-- Compute the public word from arbitrary serialized sampled inputs. -/
def publicMatrixSerialized (n m w : ℕ) (inputs : SerializedKeyInputs) : List Bool :=
  (List.range m).flatMap fun i =>
    lowBits w (publicRowHead n w inputs i) ++
      (List.range n).flatMap fun j =>
        lowBits w ((inputs.publicPart.getD i []).getD j 0 % 2 ^ w)

/-- Normalize and serialize an arbitrary secret list to the declared dimensions. -/
def secretSerialized (n w : ℕ) (secret : List ℕ) : List Bool :=
  (List.range n).flatMap fun j => lowBits w (secret.getD j 0 % 2 ^ w)

/-- Sample random key inputs and compute the unfiltered serialized LWE sample and secret words. -/
noncomputable def samplePairSerialized (n m w η : ℕ) : ProbComp (List Bool × List Bool) := do
  let inputs ← sampleKeyInputsSerialized n m w η
  return (publicMatrixSerialized n m w inputs, secretSerialized n w inputs.secret)

/-- A serialized LWE public-key word is valid when it has exact bit length `m * (n + 1) * w` and
contains at least one `true` bit. -/
def validPublicWord (n m w : ℕ) (word : List Bool) : Bool :=
  (word.length == m * (n + 1) * w) && word.any id

/-- A canonical serialized public matrix passes `validPublicWord` if and only if the matrix is
nonzero. -/
theorem validPublicWord_toBinary {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) :
    validPublicWord n m w (Cslib.Matrix.toBinary A) = decide (A ≠ 0) := by
  simp only [validPublicWord, Cslib.Matrix.length_toBinary, beq_self_eq_true, Bool.true_and,
    Cslib.Matrix.any_toBinary_eq_decide_ne_zero]

/-- Return `word` if it satisfies `validPublicWord n m w`; otherwise build the canonical fallback
public word (nonzero of length `m * (n + 1) * w` when `0 < m` and `0 < w`, and `[]` when
`m = 0 ∨ w = 0`). -/
def clampPublicWord (n m w : ℕ) (word : List Bool) : List Bool :=
  if validPublicWord n m w word then word
  else Cslib.Matrix.buildBinary m (n + 1) w fun i j =>
    if i = 0 ∧ j ≤ 1 then fallbackEntry w else 0

private theorem toBinary_clampPublicMatrix_zero (n m w : ℕ) :
    Cslib.Matrix.toBinary (clampPublicMatrix n m w 0) = clampPublicWord n m w [] := by
  have hword : clampPublicWord n m w [] =
      Cslib.Matrix.buildBinary m (n + 1) w (fun i j =>
        if i = 0 ∧ j ≤ 1 then fallbackEntry w else 0) := by
    simp [clampPublicWord, validPublicWord]
  have hof : Cslib.Matrix.ofBinary m (n + 1) w (clampPublicWord n m w []) =
      clampPublicMatrix n m w 0 := by
    rw [hword, Cslib.Matrix.ofBinary_buildBinary]
    ext i j
    simp only [clampPublicMatrix, ↓reduceIte, _root_.Matrix.of_apply]
    split_ifs <;> simp
  rw [← hof]
  refine Cslib.Matrix.toBinary_ofBinary ?_
  rw [hword, Cslib.Matrix.length_buildBinary]

/-- Word-level public-key clamping commutes unconditionally with `Cslib.Matrix.toBinary`. -/
theorem clampPublicWord_toBinary {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) :
    clampPublicWord n m w (Cslib.Matrix.toBinary A) =
      Cslib.Matrix.toBinary (clampPublicMatrix n m w A) := by
  by_cases hA : A = 0
  · subst hA
    rw [toBinary_clampPublicMatrix_zero, clampPublicWord, validPublicWord_toBinary]
    simp [clampPublicWord, validPublicWord]
  · unfold clampPublicWord clampPublicMatrix
    simp only [validPublicWord_toBinary, ne_eq, hA, not_false_eq_true, decide_true, ↓reduceIte]

/-- Sample random key inputs and run the serialized public-key computation `pk`, returning
`(pk, secretSerialized n w inputs.secret)` when `pk.any id` holds (`A ≠ 0`) and otherwise
returning the fixed publicly known fallback pair
`(clampPublicWord n m w [], secretSerialized n w [1])` (which yields `[]` for the public word and
still replaces `inputs.secret` when `m = 0 ∨ w = 0`). -/
noncomputable def keyGenSerialized (n m w η : ℕ) : ProbComp (List Bool × List Bool) := do
  let inputs ← sampleKeyInputsSerialized n m w η
  let pk := publicMatrixSerialized n m w inputs
  return if pk.any id then (pk, secretSerialized n w inputs.secret)
    else (clampPublicWord n m w [], secretSerialized n w [1])

/-- The binary signed-remainder computation returns the canonical leading public residue. -/
theorem publicRowHead_eq {n m w : ℕ} (inputs : SerializedKeyInputs) (i : Fin m) :
    publicRowHead n w inputs i.val =
      (publicMatrixInt (decodeKeyInputs n m w inputs).publicPart
        (decodeKeyInputs n m w inputs).secret (decodeKeyInputs n m w inputs).error i 0).val := by
  unfold publicRowHead publicMatrixInt publicMatrix decodeKeyInputs
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← Nat.cast_two, ← Nat.cast_pow,
    ← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  simp [_root_.Matrix.mulVec, dotProduct]

/-- The total public-key computation is exactly the typed public matrix of the decoded inputs. -/
theorem publicMatrixSerialized_eq (n m w : ℕ) (inputs : SerializedKeyInputs) :
    publicMatrixSerialized n m w inputs = serializePublicMatrix
      (publicMatrixInt (decodeKeyInputs n m w inputs).publicPart
        (decodeKeyInputs n m w inputs).secret (decodeKeyInputs n m w inputs).error) := by
  simp only [publicMatrixSerialized, serializePublicMatrix, Cslib.Matrix.toBinary_eq,
    List.flatMap_def, List.map_range_eq_ofFn, lowBits_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  rw [List.ofFn_succ, List.flatten_cons, publicRowHead_eq inputs i]
  simp [publicMatrixInt, publicMatrix, decodeKeyInputs, ZMod.val_natCast]

/-- The total secret computation agrees with the same padded and modularly normalized inputs. -/
theorem secretSerialized_eq (n w : ℕ) (secret : List ℕ) :
    secretSerialized n w secret =
      serializeSecret (fun i : Fin n => (secret.getD i.val 0 : ZMod (2 ^ w))) := by
  simp only [secretSerialized, serializeSecret, Cslib.Matrix.toBinary, ofFn_blocksEquiv_symm,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatMap_def, List.map_range_eq_ofFn, lowBits_eq_ofFn, ZMod.val_natCast]

/-- Canonical sampled inputs produce exactly the original typed public key. -/
theorem publicMatrixSerialized_serializeKeyInputs {n m w : ℕ} (inputs : KeyInputs n m w) :
    publicMatrixSerialized n m w (serializeKeyInputs inputs) =
      serializePublicMatrix (publicMatrixInt inputs.publicPart inputs.secret inputs.error) := by
  rw [publicMatrixSerialized_eq, decode_serializeKeyInputs]

/-- Canonical sampled inputs produce exactly the original typed secret key. -/
theorem secretSerialized_serializeKeyInputs {n m w : ℕ} (inputs : KeyInputs n m w) :
    secretSerialized n w (serializeKeyInputs inputs).secret = serializeSecret inputs.secret := by
  rw [secretSerialized_eq]
  congr 1 with i : 1
  simp [serializeKeyInputs]

/-- Every arbitrary input produces the complete declared public word. -/
theorem length_publicMatrixSerialized (n m w : ℕ) (inputs : SerializedKeyInputs) :
    (publicMatrixSerialized n m w inputs).length = m * (n + 1) * w := by
  simp [publicMatrixSerialized, List.length_flatMap, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc, Nat.add_comm]

/-- Secret normalization retains exactly the declared number of residue bits. -/
theorem length_secretSerialized (n w : ℕ) (secret : List ℕ) :
    (secretSerialized n w secret).length = n * w := by
  simp [secretSerialized, List.length_flatMap]

/-- The unfiltered serialized sample-pair generator retains the joint law of `samplePair`. -/
theorem eval_samplePairSerialized (n m w η : ℕ) :
    ProbComp.eval (samplePairSerialized n m w η) = (ProbComp.eval (samplePair n m w η)).map
      (fun keys => (serializePublicMatrix keys.1, serializeSecret keys.2)) := by
  simp only [pmf_norm, samplePairSerialized, samplePair, eval_sampleKeyInputsSerialized,
    publicMatrixSerialized_serializeKeyInputs, secretSerialized_serializeKeyInputs]

private theorem secretSerialized_singleton_one (n w : ℕ) :
    secretSerialized n w [1] = serializeSecret (fallbackSecret n w) := by
  rw [secretSerialized_eq]
  congr 1
  funext i
  rcases i with ⟨_ | k, _⟩ <;> simp [fallbackSecret]

/-- The efficient key sampler retains the typed construction's complete public/secret joint law. -/
theorem eval_keyGenSerialized (n m w η : ℕ) :
    ProbComp.eval (keyGenSerialized n m w η) = (ProbComp.eval (keyGen n m w η)).map
      (fun keys => (serializePublicMatrix keys.1, serializeSecret keys.2)) := by
  simp only [pmf_norm, keyGenSerialized, keyGen, eval_sampleKeyInputsSerialized,
    publicMatrixSerialized_serializeKeyInputs, secretSerialized_serializeKeyInputs]
  refine congrArg (PMF.bind _) (funext fun inputs => ?_)
  rw [serializePublicMatrix, Cslib.Matrix.any_toBinary_eq_decide_ne_zero]
  by_cases hA : publicMatrixInt inputs.publicPart inputs.secret inputs.error = 0
  · simp only [hA, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      serializePublicMatrix, toBinary_clampPublicMatrix_zero, secretSerialized_singleton_one]
  · simp only [hA, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, serializePublicMatrix]

/-- Every public-key word in the support of `keyGenSerialized n m w η` passes
`validPublicWord` whenever `0 < m` and `0 < w`. -/
theorem validPublicWord_of_mem_support_keyGenSerialized {n m w η : ℕ} (hm : 0 < m) (hw : 0 < w)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenSerialized n m w η)).support) :
    validPublicWord n m w keys.1 = true := by
  rw [eval_keyGenSerialized, PMF.mem_support_map_iff] at hkeys
  obtain ⟨typedKeys, htyped, rfl⟩ := hkeys
  rw [serializePublicMatrix, validPublicWord_toBinary, decide_eq_true_eq]
  exact fst_ne_zero_of_mem_support_keyGen hm hw htyped

/-! ### Decision-LWE error law and public-word ensembles -/

/-- Reduce the difference of two independent `η`-bit counts modulo `2 ^ w`. -/
noncomputable def noiseLaw (w η : ℕ) : PMF (ZMod (2 ^ w)) :=
  (ProbComp.eval (sampleCenteredBinomial η)).map (fun error : ℤ => (error : ZMod (2 ^ w)))

/-- Zero-parameter centered-binomial modular noise is the point mass at `0`. -/
@[simp] theorem noiseLaw_zero (w : ℕ) : noiseLaw w 0 = PMF.pure 0 := by
  simp [noiseLaw]

/-- Reducing independent integer errors preserves the complete independent modular error law. -/
theorem eval_errorVector_mod (m w η : ℕ) :
    (ProbComp.eval (OracleComp.replicateFin m (sampleCenteredBinomial η))).map
      (fun error i => (error i : ZMod (2 ^ w))) =
        PMF.pi (fun _ : Fin m => noiseLaw w η) := by
  rw [← ProbComp.eval_replicateFin_map_coords, ProbComp.eval_replicateFin]
  simp only [noiseLaw, ProbComp.eval_map]

/-- An independent vector of zero-parameter modular errors is the point mass at `0`. -/
theorem pi_noiseLaw_zero (m w : ℕ) :
    PMF.pi (fun _ : Fin m => noiseLaw w 0) = PMF.pure 0 := by
  rw [← eval_errorVector_mod]
  simp only [ProbComp.sampleCenteredBinomial_zero, OracleComp.replicateFin, ProbComp.eval_pi_pure,
    PMF.pure_map, Int.cast_zero]
  rfl

/-- The unfiltered sample pair's public matrix has the exact decision-LWE law `publicMatrixLaw`. -/
theorem eval_samplePair_publicMatrix (n m w η : ℕ) :
    (ProbComp.eval (samplePair n m w η)).map Prod.fst =
      publicMatrixLaw n m (noiseLaw w η) := by
  simp only [pmf_norm, samplePair, eval_sampleKeyInputs, publicMatrixLaw,
    ← eval_errorVector_mod m w η, PMF.bind_map, Function.comp_def]
  rfl

/-- The unfiltered serialized sample-pair generator has public marginal `realEnsemble`. -/
theorem eval_samplePairSerialized_publicWord (n m w η : ℕ → ℕ) (security : ℕ) :
    (ProbComp.eval
      (samplePairSerialized (n security) (m security) (w security) (η security))).map Prod.fst =
        realEnsemble n m w (fun k => noiseLaw (w k) (η k)) security := by
  rw [eval_samplePairSerialized, PMF.map_comp, realEnsemble, ← eval_samplePair_publicMatrix,
    PMF.map_comp]
  rfl

/-- The generated public matrix is a decision-LWE sample mapped through `clampPublicMatrix`. -/
theorem eval_keyGen_publicMatrix (n m w η : ℕ) :
    (ProbComp.eval (keyGen n m w η)).map Prod.fst =
      (publicMatrixLaw n m (noiseLaw w η)).map (clampPublicMatrix n m w) := by
  rw [← eval_samplePair_publicMatrix n m w η, PMF.map_comp]
  simp only [pmf_norm, keyGen, samplePair, clampPublicMatrix, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun inputs => ?_)
  by_cases hA : publicMatrixInt inputs.publicPart inputs.secret inputs.error = 0 <;>
    simp only [hA, ↓reduceIte]

/-- Encoding the generated public marginal gives `realEnsemble` mapped through
`clampPublicWord`. -/
theorem eval_keyGen_publicWord (n m w η : ℕ → ℕ) (security : ℕ) :
    (ProbComp.eval (keyGen (n security) (m security) (w security) (η security))).map
      (fun keys => Cslib.Matrix.toBinary keys.1) =
        (realEnsemble n m w (fun k => noiseLaw (w k) (η k)) security).map
          (clampPublicWord (n security) (m security) (w security)) := by
  rw [realEnsemble, PMF.map_comp]
  have hfst := congrArg (PMF.map Cslib.Matrix.toBinary)
    (eval_keyGen_publicMatrix (n security) (m security) (w security) (η security))
  simp only [PMF.map_comp, Function.comp_def, clampPublicWord_toBinary] at hfst ⊢
  exact hfst

/-- The serialized key generator has public marginal `realEnsemble` mapped through
`clampPublicWord`. -/
theorem eval_keyGenSerialized_publicWord (n m w η : ℕ → ℕ) (security : ℕ) :
    (ProbComp.eval
      (keyGenSerialized (n security) (m security) (w security) (η security))).map Prod.fst =
        (realEnsemble n m w (fun k => noiseLaw (w k) (η k)) security).map
          (clampPublicWord (n security) (m security) (w security)) := by
  rw [eval_keyGenSerialized, PMF.map_comp]
  exact eval_keyGen_publicWord n m w η security

/-! ### Uniform polynomial-time certificates for LWE key generation -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool} {n m w η i : α → ℕ}

/-- Uniform strict PPT generation of every serialized key input. -/
@[fun_prop]
theorem isPPTOn_sampleKeyInputsSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary) :
    IsPPTOn input encSerializedKeyInputs
      (fun a => sampleKeyInputsSerialized (n a) (m a) (w a) (η a)) := by
  have := isPPTOn_sampleCenteredBinomial
  realize_ppt [sampleKeyInputsSerialized]

/-- Compute a public row's leading residue from arbitrary binary inputs and signed errors. -/
@[fun_prop]
theorem computableInPolyTime_publicRowHead {inputs : α → SerializedKeyInputs}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hinputs : ComputableInPolyTime inputs input encSerializedKeyInputs)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => publicRowHead (n a) (w a) (inputs a) (i a))
      input encNat := by
  have _ := ComputableInPolyTime.intBin_natCast
  unfold publicRowHead
  simp only [show ∀ k : ℕ, (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) from fun k => by norm_cast]
  realize_ppt

/-- Construct the entire public word, charging the runtime number and width of every entry. -/
@[fun_prop]
theorem computableInPolyTime_publicMatrixSerialized {inputs : α → SerializedKeyInputs}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hinputs : ComputableInPolyTime inputs input encSerializedKeyInputs) :
    ComputableInPolyTime
      (fun a => publicMatrixSerialized (n a) (m a) (w a) (inputs a)) input encBits := by
  realize_ppt [publicMatrixSerialized]

/-- Normalize and write the declared number of binary secret coordinates. -/
@[fun_prop]
theorem computableInPolyTime_secretSerialized {secret : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecret : ComputableInPolyTime secret input (encList encNat)) :
    ComputableInPolyTime (fun a => secretSerialized (n a) (w a) (secret a))
      input encBits := by
  realize_ppt [secretSerialized]

/-- Compute the modular row inner product `secretProductResidue` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_secretProductResidue {secretWord ciphertextWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hsecret : ComputableInPolyTime secretWord input encBits)
    (hciphertext : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime
      (fun a => secretProductResidue (n a) (w a) (i a) (secretWord a) (ciphertextWord a))
      input encNat := by
  unfold secretProductResidue
  simp only [show ∀ k : ℕ, (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) from fun k => by norm_cast]
  realize_ppt

/-- The unfiltered serialized sample-pair generator is uniform strict PPT. -/
@[fun_prop]
theorem isPPTOn_samplePairSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary) :
    IsPPTOn input (encProd encBits encBits)
      (fun a => samplePairSerialized (n a) (m a) (w a) (η a)) := by
  have := isPPTOn_sampleKeyInputsSerialized hn hm hw hη
  realize_ppt [samplePairSerialized]

/-- Validate a serialized LWE public-key word in polynomial time for unary dimensions. -/
@[fun_prop]
theorem computableInPolyTime_validPublicWord {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => validPublicWord (n a) (m a) (w a) (word a)) input encBool := by
  have hlen : ComputableInPolyTime
      (fun a => decide ((word a).length = m a * (n a + 1) * w a)) input encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hany : ComputableInPolyTime (fun a => (word a).any id) input encBool := by
    realize_ppt
  refine (show ComputableInPolyTime
      (fun a => decide ((word a).length = m a * (n a + 1) * w a) && (word a).any id)
      input encBool by realize_ppt).of_enc_eq fun a => by
    exact congrArg encBool (Bool.eq_iff_iff.mpr (by simp [validPublicWord]))

/-- Public-word nonzero clamping is computable in polynomial time for unary dimensions. -/
@[fun_prop]
theorem computableInPolyTime_clampPublicWord {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => clampPublicWord (n a) (m a) (w a) (word a)) input encBits := by
  have hfb : ComputableInPolyTime
      (fun a => Cslib.Matrix.buildBinary (m a) (n a + 1) (w a) fun i j =>
        if i = 0 ∧ j ≤ 1 then fallbackEntry (w a) else 0) input encBits :=
    ComputableInPolyTime.matrixBuildBinary hm (by fun_prop) hw (by realize_ppt [fallbackEntry])
  realize_ppt [clampPublicWord]

/-- The complete key generator is strict PPT for arbitrary efficient runtime dimensions. -/
@[fun_prop]
theorem isPPTOn_keyGenSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary) :
    IsPPTOn input (encProd encBits encBits)
      (fun a => keyGenSerialized (n a) (m a) (w a) (η a)) := by
  have := isPPTOn_sampleKeyInputsSerialized hn hm hw hη
  realize_ppt [keyGenSerialized]

end PolyTime

end Cslib.Crypto.LWE
