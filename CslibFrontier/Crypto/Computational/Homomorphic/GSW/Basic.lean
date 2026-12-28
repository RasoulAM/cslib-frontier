/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Noise
public import CslibFrontier.Crypto.Computational.LWE.Decoding
public import CslibFrontier.Crypto.Computational.LWE.KeyGen
import CslibFrontier.Foundations.Data.Fin.FoldSum

/-!
# The deterministic GSW encryption core

This module constructs the actual public matrix, encryption with explicit binary coins, and
NAND operation of [Gentry, Sahai and Waters][GentrySahaiWaters2013]. The modulus is `2 ^ w`,
with `w` digits per secret coordinate and `N = (n + 1) * w` ciphertext rows and columns.
As documented in `GSW.Gadget`, this omits the paper's redundant top digit at this modulus.
Ciphertexts are Boolean matrices, so encryption and NAND preserve their dimensions and binary
entry invariant by construction. Integer errors witness the modular approximate-eigenvector
equations; their magnitudes are bounded separately.

The inputs to key construction and encryption are explicit. No distribution, computational
security, native complexity bound, admissible parameter family or bootstrappability theorem is
asserted here. In particular, the pointwise error bounds do not follow merely from a negligible
probability of excessive noise.

## Main definitions

* `Ciphertext`, `gadgetMatrix`: the bit-matrix ciphertext type and gadget matrix.
* `encryptWithCoins`, `nand`, `decrypt`: the actual deterministic algorithms.
* `nandImpl`: materialized `Vector`-backed compiler implementation of `nand`.
* `HasError`: the modular equation witnessed by an explicit integer error vector.

## Main results

* `encryptWithCoins_hasError`: the encryption error is the integer subset sum `R * error`.
* `recomposeMatrix_encryptWithCoins`: the public ciphertext recomposes to `μ * G + R * A`.
* `encryptWithCoins_eq_decomposeMatrix`: the ciphertext is the bit decomposition of that matrix.
* `nand_eq_nandImpl`: `@[csimp]` compiler-replacement equality for `nand`.
* `nand_hasError`: the actual NAND operation has the stated propagated integer error.
* `decrypt_eq_of_hasError`: the decoder recovers a bit below its explicit noise threshold.
* `decrypt_encryptWithCoins`, `decrypt_nand`: correctness from input noise bounds.

## References

* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Sections 3.1--3.4]
  [GentrySahaiWaters2013]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open _root_.Matrix
open scoped _root_.Matrix

/-- A square Boolean ciphertext with `(n + 1) * w` rows and columns.
Represented as a `structure` rather than a bare `Matrix` alias so compiled homomorphic operations
(`nand`) materialize ciphertext entries eagerly per gate instead of stacking unmemoized closures. -/
@[ext]
structure Ciphertext (n w : ℕ) where
  /-- The underlying `(n + 1) * w × (n + 1) * w` Boolean ciphertext matrix. -/
  matrix : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1) × Fin w) Bool

instance {n w : ℕ} :
    CoeFun (Ciphertext n w) (fun _ => Fin (n + 1) × Fin w → Fin (n + 1) × Fin w → Bool) where
  coe C := C.matrix

instance {n w : ℕ} : DecidableEq (Ciphertext n w) :=
  fun a b => decidable_of_iff (a.matrix = b.matrix) Ciphertext.ext_iff.symm

/-- The public gadget matrix obtained by recomposing the identity. -/
def gadgetMatrix (n w : ℕ) : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w)) :=
  recomposeMatrix w 1

/-- A gadget row contains its binary place value at its original coordinate and zero elsewhere. -/
theorem gadgetMatrix_apply {n w : ℕ} (i : Fin (n + 1)) (k : Fin w) (j : Fin (n + 1)) :
    gadgetMatrix n w (i, k) j = if i = j then 2 ^ k.val else 0 := by
  classical
  by_cases h : i = j <;>
    simp [gadgetMatrix, recomposeMatrix, bitCompose, _root_.Matrix.one_apply, h]

/-- Encrypt using only the public matrix, the Boolean message, and binary coins. -/
def encryptWithCoins {n m w : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))
    (μ : Bool) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) : Ciphertext n w :=
  ⟨flattenMatrix w ((μ.toNat : ZMod (2 ^ w)) • 1 +
    bitMatrix (ZMod (2 ^ w)) (decomposeMatrix w (bitMatrix (ZMod (2 ^ w)) R * A)))⟩

/-- The actual ciphertext is the canonical decomposition of its message shift and subset sums. -/
theorem encryptWithCoins_eq_decomposeMatrix {n m w : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (μ : Bool)
    (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    encryptWithCoins A μ R = ⟨decomposeMatrix w
      ((μ.toNat : ZMod (2 ^ w)) • gadgetMatrix n w + bitMatrix (ZMod (2 ^ w)) R * A)⟩ := by
  simp only [encryptWithCoins, flattenMatrix, recomposeMatrix_add, recomposeMatrix_smul,
    recomposeMatrix_decomposeMatrix, gadgetMatrix]

/-- Homomorphic NAND, with dimensions and binary output entries preserved structurally.
Compiled code replaces this definition with `nandImpl` via `@[csimp]` so chained gates
materialize matrix entries eagerly instead of stacking unmemoized closures. -/
def nand {n w : ℕ} (C₁ C₂ : Ciphertext n w) : Ciphertext n w :=
  ⟨flattenMatrix w (1 - bitMatrix (ZMod (2 ^ w)) C₁.matrix * bitMatrix (ZMod (2 ^ w)) C₂.matrix)⟩

/-- The ciphertext's modular product equals the encoded message plus an explicit integer error.
This relation does not impose a size bound on the error. -/
def HasError {n w : ℕ} (t : Fin n → ZMod (2 ^ w)) (C : Ciphertext n w)
    (μ : Bool) (error : Fin (n + 1) × Fin w → ℤ) : Prop :=
  bitMatrix (ZMod (2 ^ w)) C.matrix *ᵥ powersOfTwo w (LWE.secretVector t) =
    (μ.toNat : ZMod (2 ^ w)) • powersOfTwo w (LWE.secretVector t) +
      fun i => (error i : ZMod (2 ^ w))

/-- Decode the highest digit of the leading secret coordinate. Width zero returns `false`. -/
def decrypt {n w : ℕ} (t : Fin n → ZMod (2 ^ w)) (C : Ciphertext n w) : Bool :=
  if hw : 0 < w then
    LWE.decode w ((bitMatrix (ZMod (2 ^ w)) C.matrix *ᵥ powersOfTwo w (LWE.secretVector t))
      (0, ⟨w - 1, by omega⟩))
  else false

/-- Recomposition exposes the exact public form used by the later security reduction. -/
theorem recomposeMatrix_encryptWithCoins {n m w : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (μ : Bool)
    (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) (encryptWithCoins A μ R).matrix) =
      (μ.toNat : ZMod (2 ^ w)) • gadgetMatrix n w + bitMatrix (ZMod (2 ^ w)) R * A := by
  rw [encryptWithCoins, recomposeMatrix_flattenMatrix, recomposeMatrix_add,
    recomposeMatrix_smul, recomposeMatrix_decomposeMatrix]
  rfl

/-- Encryption with the actual public key has the exact integer error selected by its coins. -/
theorem encryptWithCoins_hasError {n m w : ℕ}
    (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (t : Fin n → ZMod (2 ^ w))
    (error : Fin m → ℤ) (μ : Bool) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    HasError t (encryptWithCoins (LWE.publicMatrixInt B t error) μ R) μ
      (encryptionError R error) := by
  unfold HasError encryptWithCoins
  rw [flattenMatrix_mulVec, add_mulVec, smul_mulVec, one_mulVec, decomposeMatrix_mulVec,
    ← mulVec_mulVec, LWE.publicMatrixInt_mulVec_secretVector, bitMatrix_mulVec_intCast]

/-- The actual NAND formula has error `-μ₂ * error₁ - C₁ * error₂` over the integers. -/
theorem nand_hasError {n w : ℕ} (t : Fin n → ZMod (2 ^ w))
    (C₁ C₂ : Ciphertext n w) (μ₁ μ₂ : Bool)
    (error₁ error₂ : Fin (n + 1) × Fin w → ℤ)
    (hC₁ : HasError t C₁ μ₁ error₁) (hC₂ : HasError t C₂ μ₂ error₂) :
    HasError t (nand C₁ C₂) (!(μ₁ && μ₂)) (nandError C₁.matrix μ₂ error₁ error₂) := by
  unfold HasError at hC₁ hC₂ ⊢
  rw [nand, flattenMatrix_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, hC₂,
    mulVec_add, mulVec_smul, hC₁, bitMatrix_mulVec_intCast]
  funext i
  cases μ₁ <;> cases μ₂ <;> simp [nandError, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Every Boolean ciphertext satisfying the actual modular equation decrypts correctly under
the strict integer noise margin, whether it is fresh or produced by prior NAND operations. -/
theorem decrypt_eq_of_hasError {n w : ℕ} (hw : 0 < w)
    (t : Fin n → ZMod (2 ^ w)) (C : Ciphertext n w) (μ : Bool)
    (error : Fin (n + 1) × Fin w → ℤ) (hC : HasError t C μ error)
    (herror : ∀ i, 4 * (error i).natAbs < 2 ^ w) : decrypt t C = μ := by
  let i : Fin (n + 1) × Fin w := (0, ⟨w - 1, by omega⟩)
  simp only [decrypt, dite_eq_left hw]
  rw [hC]
  simpa [i, powersOfTwo, LWE.secretVector] using
    LWE.decode_eq_of_error hw μ (error i) (herror i)

/-- Fresh encryption is correct whenever the sum bound on its integer errors fits below
one quarter of the modulus. This holds for every binary choice of encryption coins. -/
theorem decrypt_encryptWithCoins {n m w bound : ℕ}
    (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (t : Fin n → ZMod (2 ^ w))
    (error : Fin m → ℤ) (μ : Bool) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)
    (hw : 0 < w) (herror : ∀ j, (error j).natAbs ≤ bound)
    (hmargin : 4 * (m * bound) < 2 ^ w) :
    decrypt t (encryptWithCoins (LWE.publicMatrixInt B t error) μ R) = μ := by
  apply decrypt_eq_of_hasError hw t _ μ _ (encryptWithCoins_hasError B t error μ R)
  intro i
  exact (Nat.mul_le_mul_left 4 (by simpa using encryptionError_natAbs_le R error herror i)).trans_lt
    hmargin

/-- NAND is correct under its actual propagated noise bound. The inputs can themselves be
outputs of earlier operations, provided their integer error equations and bounds hold. -/
theorem decrypt_nand {n w bound₁ bound₂ : ℕ}
    (t : Fin n → ZMod (2 ^ w)) (C₁ C₂ : Ciphertext n w) (μ₁ μ₂ : Bool)
    (error₁ error₂ : Fin (n + 1) × Fin w → ℤ)
    (hC₁ : HasError t C₁ μ₁ error₁) (hC₂ : HasError t C₂ μ₂ error₂)
    (hw : 0 < w)
    (herror₁ : ∀ i, (error₁ i).natAbs ≤ bound₁)
    (herror₂ : ∀ i, (error₂ i).natAbs ≤ bound₂)
    (hmargin : 4 * (bound₁ + ((n + 1) * w) * bound₂) < 2 ^ w) :
    decrypt t (nand C₁ C₂) = !(μ₁ && μ₂) := by
  apply decrypt_eq_of_hasError hw t _ _ _ (nand_hasError t C₁ C₂ μ₁ μ₂ error₁ error₂ hC₁ hC₂)
  intro i
  exact (Nat.mul_le_mul_left 4
    (by simpa using nandError_natAbs_le C₁.matrix μ₂ error₁ error₂ herror₁ herror₂ i)).trans_lt
      hmargin

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Materialized compiler implementation of NAND -/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open _root_.Matrix
open scoped _root_.Matrix

/-- Materialize the row-recomposed residues of `C` into nested `Vector`s, reading each entry of
`C` once. -/
private def recomposeVec {n w : ℕ} (C : Ciphertext n w) :
    Vector (Vector (Vector ℕ (n + 1)) w) (n + 1) :=
  Vector.ofFn fun r => Vector.ofFn fun t => Vector.ofFn fun j =>
    Fin.foldl w (fun acc b => if C.matrix (r, t) (j, b) then acc + (1 <<< b.val) else acc) 0

private theorem recomposeVec_getElem {n w : ℕ} (C : Ciphertext n w)
    (r : Fin (n + 1)) (t : Fin w) (j : Fin (n + 1)) :
    ((recomposeVec C)[r.val][t.val][j.val] : ZMod (2 ^ w)) =
      recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C.matrix) (r, t) j := by
  have hstep :
      (fun acc (b : Fin w) => if C.matrix (r, t) (j, b) then acc + (1 <<< b.val) else acc) =
        (fun acc (b : Fin w) => acc + if C.matrix (r, t) (j, b) then 1 <<< b.val else 0) := by
    funext acc b
    split_ifs <;> simp
  simp only [recomposeVec, Vector.getElem_ofFn, hstep, Cslib.ForMathlib.Fin.foldl_add,
    zero_add, Nat.cast_sum, recomposeMatrix, bitCompose]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases h : C.matrix (r, t) (j, b) <;> simp [h, Nat.shiftLeft_eq]

/-- Materialized `Vector`-backed compiler implementation of `nand`.
Recomputes `recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C₂.matrix)` once into a `Vector` table and
materializes all `(n + 1) * w * (n + 1)` output residues of `gadgetMatrix - C₁ * recompose(C₂)`
once per call, avoiding exponential closure blowup across chained NAND gates. -/
def nandImpl {n w : ℕ} (C₁ C₂ : Ciphertext n w) : Ciphertext n w :=
  let q : ℕ := 1 <<< w
  let mask : ℕ := q - 1
  let recomposed₂ := recomposeVec C₂
  let residues : Vector (Vector (Vector ℕ (n + 1)) w) (n + 1) :=
    Vector.ofFn fun i => Vector.ofFn fun k =>
      let row₁ : Vector (Vector Bool w) (n + 1) :=
        Vector.ofFn fun r => Vector.ofFn fun t => C₁.matrix (i, k) (r, t)
      Vector.ofFn fun j =>
        let prod : ℕ :=
          Fin.foldl (n + 1) (fun acc r =>
            Fin.foldl w (fun acc t =>
              if row₁[r.val][t.val] then acc + recomposed₂[r.val][t.val][j.val] else acc)
              acc) 0
        let gadget : ℕ := if i = j then 1 <<< k.val else 0
        (q + gadget - (prod &&& mask)) &&& mask
  ⟨fun i j => (residues[i.1.val][i.2.val][j.1.val]).testBit j.2.val⟩

/-- Compiled code replaces `nand` with `nandImpl`, preventing exponential `Matrix` closure blowup
across chained homomorphic NAND gates. -/
@[csimp] theorem nand_eq_nandImpl : @nand = @nandImpl := by
  funext n w C₁ C₂
  ext ⟨i, k⟩ ⟨j, l⟩
  have hnand : (nand C₁ C₂).matrix = decomposeMatrix w
      (gadgetMatrix n w - bitMatrix (ZMod (2 ^ w)) C₁.matrix *
        recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C₂.matrix)) := by
    rw [nand, flattenMatrix, recomposeMatrix_sub, recomposeMatrix_mul]
    rfl
  rw [hnand]
  simp only [decomposeMatrix, bitDecomp, nandImpl, Vector.getElem_ofFn]
  congr 1
  let prod : ℕ := Fin.foldl (n + 1) (fun acc r =>
    Fin.foldl w (fun acc t =>
      if C₁.matrix (i, k) (r, t) then acc + (recomposeVec C₂)[r.val][t.val][j.val] else acc) acc) 0
  have hinner (r : Fin (n + 1)) (acc : ℕ) :
      Fin.foldl w (fun a t =>
        if C₁.matrix (i, k) (r, t) then a + (recomposeVec C₂)[r.val][t.val][j.val] else a) acc =
        acc + ∑ t : Fin w,
          if C₁.matrix (i, k) (r, t) then (recomposeVec C₂)[r.val][t.val][j.val] else 0 := by
    have hstep :
        (fun a (t : Fin w) =>
          if C₁.matrix (i, k) (r, t) then a + (recomposeVec C₂)[r.val][t.val][j.val] else a) =
        (fun a (t : Fin w) =>
          a + if C₁.matrix (i, k) (r, t) then (recomposeVec C₂)[r.val][t.val][j.val] else 0) := by
      funext a t
      split_ifs <;> simp
    rw [hstep, Cslib.ForMathlib.Fin.foldl_add]
  have hprod_cast : (prod : ZMod (2 ^ w)) =
      (bitMatrix (ZMod (2 ^ w)) C₁.matrix *
        recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C₂.matrix)) (i, k) j := by
    simp only [prod, hinner, Cslib.ForMathlib.Fin.foldl_add, zero_add, Nat.cast_sum,
      _root_.Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    cases h : C₁.matrix (i, k) (r, t) <;> simp [h, recomposeVec_getElem]
  have hq : 1 <<< w = 2 ^ w := by simp [Nat.shiftLeft_eq]
  have hlt : prod % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hval : ((2 ^ w + (if i = j then 1 <<< k.val else 0) - prod % 2 ^ w) % 2 ^ w : ℕ) =
      ((gadgetMatrix n w - bitMatrix (ZMod (2 ^ w)) C₁.matrix *
        recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C₂.matrix)) (i, k) j).val := by
    rw [← ZMod.val_natCast (2 ^ w), Nat.cast_sub (by omega), Nat.cast_add,
      ZMod.natCast_self, zero_add, ZMod.natCast_mod, hprod_cast,
      _root_.Matrix.sub_apply, gadgetMatrix_apply]
    congr 1
    by_cases hij : i = j <;> simp [hij, Nat.shiftLeft_eq]
  simpa only [hq, Nat.and_two_pow_sub_one_eq_mod, prod] using hval.symm

-- Positive witness: `nandImpl` matches the full NAND truth table and evaluates a depth-6 iterated
-- NAND chain on 4x4 ciphertexts (`n = 1, w = 2`) with zero noise.
private example :
    let B : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) := fun _ _ => 1
    let t : Fin 1 → ZMod (2 ^ 2) := fun _ => 1
    let A := LWE.publicMatrixInt B t (fun _ => 0)
    let R : Matrix (Fin 2 × Fin 2) (Fin 1) Bool := fun _ _ => true
    let ct (μ : Bool) : Ciphertext 1 2 := encryptWithCoins A μ R
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    pairs.map (fun (a, b) => decrypt t (nandImpl (ct a) (ct b))) =
      [true, true, true, false] ∧
    decrypt t ((fun c => nandImpl c c)^[5] (ct true)) = false ∧
    decrypt t ((fun c => nandImpl c c)^[6] (ct true)) = true := by
  decide +kernel

-- Negative and boundary witness: at width zero (`w = 0`), `nandImpl` agrees with `nand` and
-- `decrypt` returns `false ≠ !(false && false)` (showing `0 < w` in `decrypt_nand` is needed);
-- at `n = 1, w = 2`, a single-unit error at the quarter-modulus boundary `4 * 1 = 2 ^ 2` causes
-- `decrypt` of `nandImpl` to return the wrong bit (`true ≠ !(true && true)`).
private example :
    let c0 : Ciphertext 1 0 := ⟨fun _ _ => false⟩
    let t0 : Fin 1 → ZMod (2 ^ 0) := fun _ => 0
    let B : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) := fun _ _ => 0
    let t : Fin 1 → ZMod (2 ^ 2) := fun _ => 0
    let c1 : Ciphertext 1 2 :=
      encryptWithCoins (LWE.publicMatrixInt B t (fun _ => -1)) true (fun _ _ => true)
    let c2 : Ciphertext 1 2 :=
      encryptWithCoins (LWE.publicMatrixInt B t (fun _ => 0)) true (fun _ _ => false)
    nandImpl c0 c0 = nand c0 c0 ∧
    decrypt t0 (nandImpl c0 c0) ≠ !(false && false) ∧
    HasError t c1 true (fun _ => -1) ∧
    HasError t c2 true (fun _ => 0) ∧
    nandError c1.matrix true (fun _ => -1) (fun _ => 0) (0, ⟨1, by decide⟩) = 1 ∧
    decrypt t (nandImpl c1 c2) ≠ !(true && true) := by
  refine ⟨Ciphertext.ext (funext fun ⟨_, k⟩ => Fin.elim0 k), ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · exact (funext (by decide +kernel :
        ∀ i, encryptionError (fun (_ : Fin 2 × Fin 2) (_ : Fin 1) => true) (fun _ => -1) i = -1)) ▸
      encryptWithCoins_hasError (fun _ _ : Fin 1 => (0 : ZMod (2 ^ 2)))
        (fun _ => 0) (fun _ => -1) true (fun _ _ => true)
  · exact (funext (by decide +kernel :
        ∀ i, encryptionError (fun (_ : Fin 2 × Fin 2) (_ : Fin 1) => false) (fun _ => 0) i = 0)) ▸
      encryptWithCoins_hasError (fun _ _ : Fin 1 => (0 : ZMod (2 ^ 2)))
        (fun _ => 0) (fun _ => 0) true (fun _ _ => false)
  · decide +kernel
  · decide +kernel

end Cslib.Crypto.Homomorphic.GSW

end
