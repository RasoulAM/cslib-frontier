/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldArithmetic
public import CslibFrontier.Foundations.FieldTheory.Finite.HornerCoordinates
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.BigOperators.Field

/-!
# Transcendental-Free Harnik–Raz Parameters and Polynomial-Graph Families

Defines the explicit, transcendental-free integer parameter schedule (`hrL`, `hrM`, `hrB`, `hrR`,
`hrBits`, `hrQ`, `hrD`, `hrCol`, `hrN`, `hrEll`) and the computable binary-field polynomial-graph
evaluation and probability primitives (`gf2Equiv`, `hrPolyEval`, `hrColElem`, `hrGraph`, `padToN`,
`hrPolyProb`) for the Harnik-Raz [HarnikRaz2000] construction over `Cslib.BinaryField`
(`𝔽₂[X] / (leastIrreducible b)` in its canonical power basis). The monotone Boolean family
`harnikRazFn` and circuit lower bounds are assembled in `HarnikRazLowerBound`,
`HarnikRazAsymptotics`, and `HarnikRazTriangleDAG`.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.hrL`, `Cslib.Circuits.Monotone.RealWPluck.hrM`,
  `Cslib.Circuits.Monotone.RealWPluck.hrB`, `Cslib.Circuits.Monotone.RealWPluck.hrR`,
  `Cslib.Circuits.Monotone.RealWPluck.hrBits`, `Cslib.Circuits.Monotone.RealWPluck.hrQ`,
  `Cslib.Circuits.Monotone.RealWPluck.hrD`, `Cslib.Circuits.Monotone.RealWPluck.hrCol`,
  `Cslib.Circuits.Monotone.RealWPluck.hrN`, `Cslib.Circuits.Monotone.RealWPluck.hrEll`:
  explicit Harnik-Raz integer parameter schedule.
* `Cslib.Circuits.Monotone.RealWPluck.gf2Equiv`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyEval`,
  `Cslib.Circuits.Monotone.RealWPluck.hrColElem`,
  `Cslib.Circuits.Monotone.RealWPluck.hrGraph`,
  `Cslib.Circuits.Monotone.RealWPluck.padToN`: canonical `BinaryField` bijection, computable
  Horner polynomial graphs, and active-coordinate padding into `Fin N`.
* `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb`: uniform polynomial-graph event probability.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.gf2Equiv_zero`,
  `Cslib.Circuits.Monotone.RealWPluck.gf2Equiv_one`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyEval_eq_binaryField`: canonicality of `gf2Equiv` and
  algebraic soundness of computable `hrPolyEval` over `BinaryField (hrBits k ℓ)`.
* `Cslib.Circuits.Monotone.RealWPluck.hrQ_pos`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_nonneg`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_mono`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_false`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_true`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_or_le`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_exists_finset_le`: basic probability and union
  bounds for uniform polynomial graphs.

## References

* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Transcendental-free Harnik–Raz integer parameters -/

/-- `L(ℓ) = ⌊log_2 ℓ⌋`. -/
@[expose] def hrL (ℓ : ℕ) : ℕ := Nat.log 2 ℓ

/-- `M(k, ℓ) = L(ℓ) + k + 12`. -/
@[expose, scoped grind =] def hrM (k ℓ : ℕ) : ℕ := hrL ℓ + k + 12

/-- `B(k, ℓ) = ⌊log_2 M(k, ℓ)⌋`. -/
@[expose] def hrB (k ℓ : ℕ) : ℕ := Nat.log 2 (hrM k ℓ)

/-- Integer spread parameter `r_k(ℓ) = 24 ℓ (M + B)`. -/
@[expose] def hrR (k ℓ : ℕ) : ℕ := 24 * ℓ * (hrM k ℓ + hrB k ℓ)

/-- Field extension degree `b_k(ℓ) = k(k - 1)/2 + 2 + ⌈log_2 r_k(ℓ)⌉`. -/
@[expose, scoped grind =] def hrBits (k ℓ : ℕ) : ℕ := k * (k - 1) / 2 + 2 + Nat.clog 2 (hrR k ℓ)

/-- The field extension degree `hrBits k ℓ` is always at least `2`. -/
theorem hrBits_ge_two (k ℓ : ℕ) : 2 ≤ hrBits k ℓ := by grind

/-- Finite field order `q_k(ℓ) = 2^{b_k(ℓ)}`. -/
@[expose] def hrQ (k ℓ : ℕ) : ℕ := 2 ^ hrBits k ℓ

/-- Polynomial degree bound `d_k(ℓ) = k ℓ`. -/
@[expose] def hrD (k ℓ : ℕ) : ℕ := k * ℓ

/-- Number of columns `m_k(ℓ) = k ℓ b_k(ℓ)`. -/
@[expose] def hrCol (k ℓ : ℕ) : ℕ := k * ℓ * hrBits k ℓ

/-- Active variable count `n_k(ℓ) = m_k(ℓ) q_k(ℓ)`. -/
@[expose] def hrN (k ℓ : ℕ) : ℕ := hrCol k ℓ * hrQ k ℓ

/-- Largest integer `ℓ ≥ max 10 k` with `n_k(ℓ) ≤ N` (defaulting to `max 10 k` below threshold). -/
@[expose] def hrEll (k N : ℕ) : ℕ :=
  if 2 ≤ k ∧ hrN k (max 10 k) ≤ N then
    ((Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N)).sup id
  else max 10 k

/-! ### Finite-field polynomial graphs and uniform probability -/

/-- Canonical power-basis bijection `Fin (2 ^ b) ≃ BinaryField b` for `b ≠ 0`, sending each code
`c < 2 ^ b` to the class of `polyOfCode c` in `𝔽₂[X] / (leastIrreducible b)`. -/
@[expose] noncomputable def gf2Equiv (b : ℕ) (hb : b ≠ 0) : Fin (2 ^ b) ≃ BinaryField b :=
  (BinaryField.equivFin hb).symm

/-- The canonical bijection `gf2Equiv b hb` sends `0` to `0 : BinaryField b`. -/
@[simp]
theorem gf2Equiv_zero (b : ℕ) (hb : b ≠ 0) :
    gf2Equiv b hb 0 = 0 := by
  rw [gf2Equiv, BinaryField.equivFin_symm_eq_mk_polyOfCode, Fin.val_zero, polyOfCode_zero,
    map_zero]

/-- The canonical bijection `gf2Equiv b hb` sends `1` to `1 : BinaryField b`. -/
@[simp]
theorem gf2Equiv_one (b : ℕ) (hb : b ≠ 0) :
    gf2Equiv b hb 1 = 1 := by
  rw [gf2Equiv, BinaryField.equivFin_symm_eq_mk_polyOfCode, Fin.val_one',
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb), polyOfCode_one, map_one]

/-- Computable Horner evaluation of `P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)` at `x : Fin (hrQ k ℓ)`
using a precomputed binary modulus word `g` for `BinaryField (hrBits k ℓ)`. -/
@[expose] def hrPolyEvalMod (k ℓ : ℕ) (g : List Bool) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (x : Fin (hrQ k ℓ)) : Fin (hrQ k ℓ) :=
  ⟨BitString.lsbValue (BinaryField.hornerBits (hrBits k ℓ) (BinaryField.fieldMulMod g)
      (BitString.lowBits (hrBits k ℓ) x.val)
      (fun j => BitString.lowBits (hrBits k ℓ) (P j).val)),
    (BitString.lsbValue_lt _).trans_le (Nat.pow_le_pow_right (Nat.succ_pos 1) (by
      generalize hrD k ℓ = d at P ⊢
      revert P
      cases d with
      | zero =>
        intro P
        simp only [BinaryField.hornerBits_zero, List.length_nil, Nat.zero_le]
      | succ _ =>
        intro P
        simp only [BinaryField.hornerBits_succ, BitString.length_listXor, le_rfl]))⟩

/-- Computable evaluation of a polynomial `P ∈ F_{q_k}[t]_{< d_k}` (encoded by its coefficient
vector `Fin (hrD k ℓ) → Fin (hrQ k ℓ)`) at a field point `x : Fin (hrQ k ℓ)` in the canonical
power-basis representation of `BinaryField (hrBits k ℓ)`. -/
@[expose] def hrPolyEval (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (x : Fin (hrQ k ℓ)) : Fin (hrQ k ℓ) :=
  hrPolyEvalMod k ℓ (BinaryField.modulusBitsScan (hrBits k ℓ)) P x

/-- `hrPolyEval` agrees with algebraic polynomial evaluation in `BinaryField (hrBits k ℓ)` under
the canonical power-basis bijection `gf2Equiv`. -/
theorem hrPolyEval_eq_binaryField (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (x : Fin (hrQ k ℓ)) :
    hrPolyEval k ℓ P x =
      let e := gf2Equiv (hrBits k ℓ)
        (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (hrBits_ge_two k ℓ)))
      e.symm (∑ j : Fin (hrD k ℓ), e (P j) * (e x) ^ j.val) := by
  have hb : hrBits k ℓ ≠ 0 := by grind
  set b := hrBits k ℓ
  let B := BinaryField.basis hb
  let g := BinaryField.modulusBitsScan b
  have hlow (y : Fin (2 ^ b)) : BinaryField.fieldOfBits B (BitString.lowBits b y.val) =
      gf2Equiv b hb y := by
    rw [BitString.lowBits_eq_ofFn_equivFin_symm, BinaryField.fieldOfBits_ofFn, gf2Equiv,
      BinaryField.equivFin, Equiv.symm_trans_apply]
    rfl
  have hmul (u v : List Bool) :
      BinaryField.fieldOfBits B (BinaryField.fieldMulMod g u v) =
        BinaryField.fieldOfBits B u * BinaryField.fieldOfBits B v := by
    rw [show g = BinaryField.modulusBits b from BinaryField.modulusBitsScan_eq b,
      BinaryField.fieldOfBits_fieldMulMod hb]
  have hlsb (w : List Bool) :
      BinaryField.fieldOfBits B (BitString.lowBits b (BitString.lsbValue w)) =
        BinaryField.fieldOfBits B w := by
    exact congrArg (BinaryField.ofBits B) <| funext fun u => by
      simp [BitString.lowBits, List.getD_eq_getElem?_getD, u.isLt]
  set w := BinaryField.hornerBits b (BinaryField.fieldMulMod g)
    (BitString.lowBits b x.val) (fun j => BitString.lowBits b (P j).val)
  apply (gf2Equiv b hb).injective
  rw [Equiv.apply_symm_apply]
  calc gf2Equiv b hb (hrPolyEval k ℓ P x)
      = BinaryField.fieldOfBits B (BitString.lowBits b (BitString.lsbValue w)) :=
          (hlow (hrPolyEval k ℓ P x)).symm
    _ = BinaryField.fieldOfBits B w := hlsb w
    _ = ∑ j : Fin (hrD k ℓ),
          BinaryField.fieldOfBits B (BitString.lowBits b (P j).val) *
            BinaryField.fieldOfBits B (BitString.lowBits b x.val) ^ j.val :=
          BinaryField.fieldOfBits_hornerBits B hmul _ _
    _ = ∑ j : Fin (hrD k ℓ), gf2Equiv b hb (P j) * (gf2Equiv b hb x) ^ j.val :=
          Finset.sum_congr rfl fun j _ => by rw [hlow (P j), hlow x]

/-- Canonical column point in `Fin (hrQ k ℓ)` (exact embedding `i ↦ i` when `m_k(ℓ) < q_k(ℓ)`). -/
@[expose] def hrColElem (k ℓ : ℕ) (i : Fin (hrCol k ℓ)) : Fin (hrQ k ℓ) :=
  ⟨i.val % hrQ k ℓ, Nat.mod_lt _ (pow_pos (by norm_num) _)⟩

/-- Computable graph `Γ(P) = {(i, P(i)) : i ∈ [m_k]} ⊆ [m_k] × F_{q_k}` of `P ∈ P_k`. -/
@[expose] def hrGraph (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) :=
  let g := BinaryField.modulusBitsScan (hrBits k ℓ)
  Finset.univ.image (fun i : Fin (hrCol k ℓ) =>
    (i, hrPolyEvalMod k ℓ g P (hrColElem k ℓ i)))

/-- Membership characterization for the polynomial graph `hrGraph k ℓ P`. -/
@[simp]
theorem mem_hrGraph {k ℓ : ℕ} {P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)}
    {p : Fin (hrCol k ℓ) × Fin (hrQ k ℓ)} :
    p ∈ hrGraph k ℓ P ↔ hrPolyEval k ℓ P (hrColElem k ℓ p.1) = p.2 := by
  simp only [hrGraph, hrPolyEval, Finset.mem_image, Finset.mem_univ, true_and, Prod.ext_iff,
    exists_eq_left]

/-- Embed `z ⊆ Fin m × Fin q` into `Fin N` via `(i, j) ↦ i * q + j`, padding all dummy
coordinates `≥ m * q` with `0` (exact injection whenever `m * q ≤ N`). -/
@[expose] def padToN {m q : ℕ} (N : ℕ) (z : Finset (Fin m × Fin q)) : Finset (Fin N) :=
  Finset.univ.filter (fun idx : Fin N =>
    ∃ (i : Fin m) (j : Fin q), (i, j) ∈ z ∧ i.val * q + j.val = idx.val)

/-- Membership characterization for the padded subset `padToN N z`. -/
@[simp]
theorem mem_padToN {m q N : ℕ} {z : Finset (Fin m × Fin q)} {idx : Fin N} :
    idx ∈ padToN N z ↔
      ∃ (i : Fin m) (j : Fin q), (i, j) ∈ z ∧ i.val * q + j.val = idx.val := by
  simp only [padToN, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Uniform probability of an event over `P ~ Unif(P_k)`. -/
@[expose] noncomputable def hrPolyProb (k ℓ : ℕ)
    (E : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) : ℝ :=
  open Classical in
  (∑ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), if E P then (1 : ℝ) else 0) /
    ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))

/-! ### Uniform polynomial-graph probability basics -/

/-- The finite field order `hrQ k ℓ = 2^{hrBits k ℓ}` is strictly positive. -/
theorem hrQ_pos (k ℓ : ℕ) : 0 < hrQ k ℓ :=
  Nat.pow_pos (by norm_num)

/-- Uniform polynomial event probability is nonnegative. -/
theorem hrPolyProb_nonneg (k ℓ : ℕ) (E : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    0 ≤ hrPolyProb k ℓ E := by
  classical
  exact div_nonneg (Finset.sum_nonneg fun P _ => by split_ifs <;> norm_num) (by positivity)

/-- Pointwise equivalence congruence for `hrPolyProb`. -/
theorem hrPolyProb_congr (k ℓ : ℕ) {E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop}
    (h : ∀ P, E₁ P ↔ E₂ P) :
    hrPolyProb k ℓ E₁ = hrPolyProb k ℓ E₂ :=
  congrArg (hrPolyProb k ℓ) (funext fun P => propext (h P))

/-- Monotonicity of uniform polynomial event probability under implication. -/
theorem hrPolyProb_mono (k ℓ : ℕ) {E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop}
    (h : ∀ P, E₁ P → E₂ P) :
    hrPolyProb k ℓ E₁ ≤ hrPolyProb k ℓ E₂ := by
  classical
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) (by positivity)
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact absurd (h P ‹_›) ‹_›

/-- Uniform probability of `False` is `0`. -/
@[simp]
theorem hrPolyProb_false (k ℓ : ℕ) : hrPolyProb k ℓ (fun _ => False) = 0 := by
  simp only [hrPolyProb, ↓reduceIte, Finset.sum_const_zero, zero_div]

/-- Uniform probability of `True` is `1`. -/
@[simp]
theorem hrPolyProb_true (k ℓ : ℕ) : hrPolyProb k ℓ (fun _ => True) = 1 := by
  have hpos : (0 : ℝ) < (hrQ k ℓ : ℝ) := Nat.cast_pos.mpr (hrQ_pos k ℓ)
  simp only [hrPolyProb, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact div_self (by positivity)

/-- Binary union bound under uniform polynomial probability. -/
theorem hrPolyProb_or_le (k ℓ : ℕ) (E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    hrPolyProb k ℓ (fun P => E₁ P ∨ E₂ P) ≤ hrPolyProb k ℓ E₁ + hrPolyProb k ℓ E₂ := by
  classical
  rw [hrPolyProb, hrPolyProb, hrPolyProb, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) (by positivity)
  by_cases h1 : E₁ P <;> by_cases h2 : E₂ P <;> simp [h1, h2]

/-- Finite union bound over a `Finset α` under uniform polynomial probability. -/
theorem hrPolyProb_exists_finset_le {α : Type*} (k ℓ : ℕ) (s : Finset α)
    (E : α → (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    hrPolyProb k ℓ (fun P => ∃ a ∈ s, E a P) ≤ ∑ a ∈ s, hrPolyProb k ℓ (E a) := by
  classical
  simp only [hrPolyProb, ← Finset.sum_div]
  rw [Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) (by positivity)
  split_ifs with h
  · obtain ⟨a₀, ha₀, hE⟩ := h
    simpa only [hE, ↓reduceIte] using
      Finset.single_le_sum (f := fun a => if E a P then (1 : ℝ) else 0)
        (fun a _ => by split_ifs <;> norm_num) ha₀
  · exact Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num

end Cslib.Circuits.Monotone.RealWPluck
