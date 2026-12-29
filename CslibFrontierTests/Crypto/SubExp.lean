/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.ComplexityLeveraging
public import CslibFrontier.Crypto.Computational.SubExp.LeakageSim
public import CslibFrontier.Probability.PMF.Coin
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity and boundary tests for sub-exponential circuit indistinguishability

Exercises `Cslib.Crypto.CircuitIndistinguishableAt`,
`Cslib.Crypto.SubExpCircuitIndistinguishableWithExp`,
`Cslib.Crypto.SubExpCircuitIndistinguishable`, `Hybrid`, `ComplexityLeveraging`, and `LeakageSim` on
concrete positive, negative, and boundary instances:

1. **Non-vacuity refutation**: `not_subExpCircuitIndistinguishable_pure_uniform` refutes
   `SubExpCircuitIndistinguishable` between `PMF.pure (List.replicate n false)` and
   `BitString.uniformList n` using a zero-gate projection circuit achieving exact advantage `1 / 2`.
2. **Framing and length-cap soundness**: `[false]` and `[false, false]` are distinguished at width
   `2` by a zero-gate framing-marker circuit with advantage `1`, and exceeding the declared width
   cap `w = 0` (`[false]` vs `[true]`, or `[]` vs `[false]`) refutes `CircuitIndistinguishableAt`
   instead of holding vacuously via silent truncation.
3. **Empty-word (`n = 0`) boundary**: `PMF.pure []` and `BitString.uniformList 0` are
   indistinguishable at `w = 0` with error `0`, and `toFixedBitString 0 []` round-trips through
   `Cslib.Encoding.undelimit`.
4. **Concrete `Hybrid` and `ComplexityLeveraging` witnesses**: exercises `hybrid_pow_two` at
   `n = 2` (`4` hops with concrete advantage bound `1 / 4 < 1`),
   `SubExpCircuitIndistinguishableWithExp.of_complexityLeveraging` at `d = 2, e = 3, n λ = λ` on
   distinct `biasedBitDist` ensembles (genuinely consuming the inner security bound), and
   `SubExpCircuitIndistinguishableWithExp.of_pow_two_hybrid`.
5. **Concrete and boundary `LeakageSim` witnesses**: exercises `exists_leakageSim`,
   `exists_leakageSim_det`, `exists_leakageSim_bit`, `exists_leakageSim_bit_det`,
   `exists_leakageSim_bit_of_indistinguishable`, `leakageSimRounds`, and `leakageSimSize` on
   empty-input (`w = 0, ell = 1`), zero-leakage (`w = 1, ell = 0`), 1-bit parity (`w = 2, ell = 1`),
   2-bit deterministic (`w = 2, ell = 2`), biased-bit hybrid transfer (reusing `biasedBitDist`),
   and exact concrete gate-count evaluations.
-/

public section

namespace CslibFrontierTests.Crypto.SubExp

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Encoding Filter
open scoped NNReal unitInterval

/-! ### 1. Non-vacuity refutation: all-`false` vs uniform `n`-bit strings -/

/-- Zero-gate circuit projecting the first data bit (wire `1`) of a framed word of max width
`n ≥ 1`. -/
def firstDataBitCircuit (n : ℕ) (hn : 1 ≤ n) : Circuit signature (2 * n + 1) 1 :=
  Circuit.wiring signature fun _ => ⟨1, by omega⟩

private theorem eval_firstDataBitCircuit {n : ℕ} (hn : 1 ≤ n) (bs : List Bool) :
    (firstDataBitCircuit n hn).eval interpretation (toFixedBitString n bs) 0 = bs.getD 0 false := by
  simpa [firstDataBitCircuit] using toFixedBitString_odd (w := n) (i := 0) bs (by omega)

/-- For `1 ≤ n`, a zero-gate projection circuit distinguishes `PMF.pure (List.replicate n false)`
from `BitString.uniformList n` with exact advantage `1 / 2`. -/
theorem circuitDistinguishingAdvantage_pure_uniform {n : ℕ} (hn : 1 ≤ n) :
    circuitDistinguishingAdvantage (firstDataBitCircuit n hn)
      (PMF.pure (List.replicate n false)) (Cslib.BitString.uniformList n) = 1 / 2 := by
  have hreal : (PMF.pure (List.replicate n false)).map
      (fun bs => (firstDataBitCircuit n hn).eval interpretation (toFixedBitString n bs) 0) =
      PMF.pure false := by
    simp only [PMF.pure_map, eval_firstDataBitCircuit]
    cases n with
    | zero => omega
    | succ m => rfl
  have hideal : (Cslib.BitString.uniformList n).map
      (fun bs => (firstDataBitCircuit n hn).eval interpretation (toFixedBitString n bs) 0) =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
    simp only [eval_firstDataBitCircuit]
    cases n with
    | zero => omega
    | succ m =>
      rw [Cslib.BitString.uniformList_succ]
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, List.getD_cons_zero,
        PMF.bind_const, PMF.bind_pure]
  apply NNReal.eq
  rw [coe_circuitDistinguishingAdvantage, hreal, hideal]
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Concrete refutation: `PMF.pure [false]` and `BitString.uniformList 1` are not
`CircuitIndistinguishableAt 1 0 (1 / 4)`. -/
theorem not_circuitIndistinguishableAt_one :
    ¬ CircuitIndistinguishableAt 1 0 (1 / 4)
      (PMF.pure [false]) (Cslib.BitString.uniformList 1) := by
  rintro ⟨-, -, h⟩
  have hle := h (firstDataBitCircuit 1 le_rfl) (by simp [firstDataBitCircuit])
  have hval : circuitDistinguishingAdvantage (firstDataBitCircuit 1 le_rfl)
      (PMF.pure [false]) (Cslib.BitString.uniformList 1) = 1 / 2 :=
    circuitDistinguishingAdvantage_pure_uniform (n := 1) le_rfl
  rw [hval, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- **Non-vacuity of `SubExpCircuitIndistinguishableWithExp`**: for every `d`,
`PMF.pure (List.replicate n false)` is not `SubExpCircuitIndistinguishableWithExp d`-close to
`BitString.uniformList n`. -/
theorem not_subExpCircuitIndistinguishableWithExp_pure_uniform (d : ℕ) :
    ¬ SubExpCircuitIndistinguishableWithExp d id
      (fun n => PMF.pure (List.replicate n false))
      (fun n => Cslib.BitString.uniformList n) := by
  rintro ⟨-, -, -, hsec⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsec
  let κ := max N (2 ^ d)
  have hκN : N ≤ κ := le_max_left _ _
  have hκ2 : 2 ^ d ≤ κ := le_max_right _ _
  have hκ1 : 1 ≤ κ := (Nat.one_le_pow d 2 (by omega)).trans hκ2
  obtain ⟨-, -, hind⟩ := hN κ hκN 2 hκ2
  have hle := hind (firstDataBitCircuit κ hκ1) (by simp [firstDataBitCircuit])
  rw [circuitDistinguishingAdvantage_pure_uniform hκ1, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- **Non-vacuity of `SubExpCircuitIndistinguishable`**: `PMF.pure (List.replicate n false)` is
never sub-exponentially circuit-indistinguishable from `BitString.uniformList n`. -/
theorem not_subExpCircuitIndistinguishable_pure_uniform :
    ¬ SubExpCircuitIndistinguishable id
      (fun n => PMF.pure (List.replicate n false))
      (fun n => Cslib.BitString.uniformList n) :=
  fun ⟨d, hd⟩ => not_subExpCircuitIndistinguishableWithExp_pure_uniform d hd

/-! ### 2. Framing and length-cap soundness -/

/-- Zero-gate circuit inspecting the second framing marker (wire `2`) at max width `2`, separating
`[false]` (marker `false`) from `[false, false]` (marker `true`) with exact advantage `1`. -/
theorem not_circuitIndistinguishableAt_false_vs_falseFalse :
    ¬ CircuitIndistinguishableAt 2 0 (1 / 2)
      (PMF.pure [false]) (PMF.pure [false, false]) := by
  rintro ⟨-, -, h⟩
  let D : Circuit signature (2 * 2 + 1) 1 := Circuit.wiring signature fun _ => ⟨2, by omega⟩
  have hle := h D (by simp [D])
  have h1 : D.eval interpretation (toFixedBitString 2 [false]) 0 = false := by
    simpa [D] using toFixedBitString_even (w := 2) (i := 1) [false] (by omega)
  have h2 : D.eval interpretation (toFixedBitString 2 [false, false]) 0 = true := by
    simpa [D] using toFixedBitString_even (w := 2) (i := 1) [false, false] (by omega)
  have hadv :
      circuitDistinguishingAdvantage D (PMF.pure [false]) (PMF.pure [false, false]) = 1 := by
    apply NNReal.eq
    rw [coe_circuitDistinguishingAdvantage]
    simp [PMF.pure_map, h1, h2]
  rw [hadv, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- Exceeding the declared length cap refutes `CircuitIndistinguishableAt` instead of holding
vacuously through silent truncation of `toFixedBitString`. -/
theorem not_circuitIndistinguishableAt_length_zero (sizeBound : ℕ) :
    ¬ CircuitIndistinguishableAt 0 sizeBound 0 (PMF.pure [false]) (PMF.pure [true]) := by
  rintro ⟨hX, -, -⟩
  exact absurd (hX [false] (by simp)) (by decide)

/-- Exceeding the declared length cap on the second distribution alone also refutes
`CircuitIndistinguishableAt`. -/
theorem not_circuitIndistinguishableAt_length_zero_right (sizeBound : ℕ) :
    ¬ CircuitIndistinguishableAt 0 sizeBound 0 (PMF.pure []) (PMF.pure [false]) := by
  rintro ⟨-, hY, -⟩
  exact absurd (hY [false] (by simp)) (by decide)

/-! ### 3. Empty-word (`n = 0`) boundary witness -/

/-- At width `0`, `toFixedBitString 0 []` round-trips cleanly through `undelimit` and `PMF.pure []`
is `(sizeBound, 0)`-indistinguishable from `BitString.uniformList 0` for every size bound. -/
theorem emptyWord_boundary (sizeBound : ℕ) :
    undelimit (List.ofFn (toFixedBitString 0 [])) = [] ∧
      CircuitIndistinguishableAt 0 sizeBound 0
        (PMF.pure []) (Cslib.BitString.uniformList 0) := by
  refine ⟨undelimit_ofFn_toFixedBitString (w := 0) (bs := []) le_rfl, ?_⟩
  rw [Cslib.BitString.uniformList_zero]
  exact CircuitIndistinguishableAt.refl (by simp)

/-! ### 4. Concrete `Hybrid` and `ComplexityLeveraging` witnesses -/

/-- Explicit biased 1-bit distribution outputting `[true]` with probability `p` and `[false]` with
probability `1 - p` (for `p ∈ [0, 1]`), built from `Cslib.Probability.PMF.coin`. -/
noncomputable def biasedBitDist (p : I) : PMF (List Bool) :=
  (Cslib.Probability.PMF.coin p).map fun b => [b]

private theorem support_biasedBitDist (p : I) :
    ∀ bs ∈ (biasedBitDist p).support, bs.length ≤ 1 := by
  intro bs hbs
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
  simp

/-- Two biased 1-bit distributions whose `true` probabilities differ by at most `ε` satisfy
`CircuitIndistinguishableAt 1 sizeBound ε` for every circuit size bound. -/
private theorem circuitIndistinguishableAt_biasedBitDist {sizeBound : ℕ} {ε : ℝ≥0}
    {p q : I} (hdiff : |(p : ℝ) - q| ≤ ε) :
    CircuitIndistinguishableAt 1 sizeBound ε
      (biasedBitDist p) (biasedBitDist q) := by
  refine ⟨support_biasedBitDist p, support_biasedBitDist q, fun D _ => ?_⟩
  let bT := D.eval interpretation (toFixedBitString 1 [true]) 0
  let bF := D.eval interpretation (toFixedBitString 1 [false]) 0
  have heval (r : I) :
      ((biasedBitDist r).map fun bs =>
        D.eval interpretation (toFixedBitString 1 bs) 0) true =
        (if bT = true then ENNReal.ofReal (r : ℝ) else 0) +
          (if bF = true then ENNReal.ofReal (1 - (r : ℝ)) else 0) := by
    simp only [biasedBitDist, PMF.map_comp, PMF.map_apply, tsum_bool,
      Cslib.Probability.PMF.coin_apply, Function.comp_apply, bT, bF, eq_comm (a := true),
      ↓reduceIte, Bool.false_eq_true]
    exact add_comm _ _
  apply NNReal.coe_le_coe.mp
  rw [coe_circuitDistinguishingAdvantage, heval p, heval q]
  cases bT <;> cases bF
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ENNReal.toReal_zero, sub_self, abs_zero]
    exact ε.coe_nonneg
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
      ENNReal.toReal_ofReal (sub_nonneg.mpr q.property.2), sub_sub_sub_cancel_left]
    simpa only [abs_sub_comm] using hdiff
  · simp only [↓reduceIte, Bool.false_eq_true, add_zero,
      ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal q.property.1]
    exact hdiff
  · simp only [↓reduceIte, ← ENNReal.ofReal_add p.property.1 (sub_nonneg.mpr p.property.2),
      ← ENNReal.ofReal_add q.property.1 (sub_nonneg.mpr q.property.2), add_sub_cancel,
      ENNReal.ofReal_one, ENNReal.toReal_one, sub_self, abs_zero]
    exact ε.coe_nonneg

/-- Concrete `2 ^ 2 = 4`-step hybrid witness: interpolating from `p = 0` (`[false]` w.p. `1`) to
`p = 1 / 4` in `4` steps of `1 / 16` via `CircuitIndistinguishableAt.hybrid_pow_two` yields a
nontrivial concrete bound `4 * (1 / 16) = 1 / 4 < 1`. -/
theorem concrete_hybrid_pow_two_witness (sizeBound : ℕ) :
    CircuitIndistinguishableAt 1 sizeBound (1 / 4)
      (biasedBitDist ⟨0, by norm_num, by norm_num⟩)
      (biasedBitDist ⟨1 / 4, by norm_num, by norm_num⟩) := by
  let prob (i : ℕ) : I :=
    ⟨min ((i : ℝ) / 16) 1, le_min (by positivity) (by norm_num), min_le_right _ _⟩
  let H (i : ℕ) : PMF (List Bool) := biasedBitDist (prob i)
  have hH0 : H 0 = biasedBitDist ⟨0, by norm_num, by norm_num⟩ :=
    congrArg biasedBitDist (Subtype.ext (by simp [prob]))
  have hH4 : H (2 ^ 2) = biasedBitDist ⟨1 / 4, by norm_num, by norm_num⟩ :=
    congrArg biasedBitDist (Subtype.ext (by
      dsimp only [prob]
      norm_num))
  rw [← hH0, ← hH4]
  have hhyb := CircuitIndistinguishableAt.hybrid_pow_two (w := 1) (sizeBound := sizeBound) H 2
    (1 / 16) fun i hi => by
      refine circuitIndistinguishableAt_biasedBitDist ?_
      have hi4 : i < 4 := by simpa using hi
      have hp1 : (i : ℝ) / 16 ≤ 1 := by
        have : (i : ℝ) ≤ 3 := by exact_mod_cast (by omega : i ≤ 3)
        linarith
      have hp2 : ((i + 1 : ℕ) : ℝ) / 16 ≤ 1 := by
        have : (i : ℝ) ≤ 3 := by exact_mod_cast (by omega : i ≤ 3)
        push_cast
        linarith
      simp only [prob, min_eq_left hp1, min_eq_left hp2]
      push_cast
      norm_num [show (i : ℝ) / 16 - ((i : ℝ) + 1) / 16 = -(1 / 16) by ring]
  have hbound : ((2 : ℝ≥0) ^ 2) * (1 / 16 : ℝ≥0) = 1 / 4 := by
    apply NNReal.eq
    norm_num
  rwa [hbound] at hhyb

/-- Unit-interval bias `2 ^ (-k)` for `k : ℕ`. -/
noncomputable def invTwoPowBias (k : ℕ) : I :=
  ⟨((2 : ℝ) ^ k)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow k 2 (by omega))⟩

private theorem subExp_zero_vs_invTwoPowBias :
    SubExpCircuitIndistinguishableWithExp 2 (fun _ => 1)
      (fun _ => biasedBitDist ⟨0, by norm_num, by norm_num⟩)
      (fun k => biasedBitDist (invTwoPowBias k)) := by
  refine ⟨by omega, fun _ => support_biasedBitDist _, fun _ => support_biasedBitDist _,
    Eventually.of_forall fun k m hm => circuitIndistinguishableAt_biasedBitDist ?_⟩
  have hmk : m ≤ k := (Nat.le_self_pow (by omega) m).trans hm
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hmk
  have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  simp only [invTwoPowBias, zero_sub, abs_neg, abs_of_nonneg hnonneg,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  exact inv_anti₀ (by positivity) hpow

/-- Concrete small-parameter witness exercising
`SubExpCircuitIndistinguishableWithExp.of_complexityLeveraging` on distinct `biasedBitDist`
ensembles (`0` vs `2 ^ (-(2 * λ) ^ 3)`) at `d = 2, e = 3, d' = 1`, `n λ = λ`, `κ₂ λ = (2 * λ) ^ 3`,
genuinely consuming the inner security bound rather than discarding it. -/
theorem concrete_complexityLeveraging_witness :
    SubExpCircuitIndistinguishableWithExp 1 (fun _ => 1)
      (fun _ => biasedBitDist ⟨0, by norm_num, by norm_num⟩)
      (fun l => biasedBitDist (invTwoPowBias ((l + l) ^ 3))) := by
  refine SubExpCircuitIndistinguishableWithExp.of_complexityLeveraging
    (d := 2) (e := 3) (d' := 1) (by omega) Nat.one_pos
    (n := id) (κ₂ := fun l => (l + l) ^ 3)
    (mulOverhead := fun l => l + 1) (addOverhead := fun l => l ^ 2)
    (loss := fun l => l + 1) (poly := fun u => u ^ 2 + u + 1)
    subExp_zero_vs_invTwoPowBias (Eventually.of_forall fun _ => le_rfl)
    (fun _ => support_biasedBitDist _) (fun _ => support_biasedBitDist _)
    (by fun_prop)
    (Eventually.of_forall fun l => by dsimp only [id]; nlinarith)
    (Eventually.of_forall fun l => by dsimp only [id]; nlinarith)
    (Eventually.of_forall fun l => by dsimp only [id]; nlinarith)
    (Eventually.of_forall fun l S ε h => h.mono (by nlinarith) ?_)
  have h1 : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ l := by
    exact_mod_cast Nat.one_le_pow l 2 (by omega)
  have h2 : (1 : ℝ≥0) ≤ ((l + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.succ_pos l
  have hprod : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ l * ((l + 1 : ℕ) : ℝ≥0) := by
    simpa only [one_mul] using mul_le_mul' h1 h2
  simpa only [id, one_mul] using mul_le_mul' hprod (le_rfl : ε ≤ ε)

/-- Concrete witness exercising `SubExpCircuitIndistinguishableWithExp.of_pow_two_hybrid` across
`2 ^ l` hops of step `2 ^ (-(2 * l) ^ 3)` between `biasedBitDist 0` and
`biasedBitDist (min (2 ^ l * 2 ^ (-(2 * l) ^ 3)) 1)`. -/
theorem concrete_of_pow_two_hybrid_witness :
    let prob (l i : ℕ) : I :=
      ⟨min ((i : ℝ) * ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹) 1,
        le_min (by positivity) (by norm_num), min_le_right _ _⟩
    SubExpCircuitIndistinguishableWithExp 1 (fun _ => 1)
      (fun l => biasedBitDist (prob l 0))
      (fun l => biasedBitDist (prob l (2 ^ l))) := by
  intro prob
  let H (l i : ℕ) : PMF (List Bool) := biasedBitDist (prob l i)
  refine SubExpCircuitIndistinguishableWithExp.of_pow_two_hybrid
    (α := Unit) (d := 2) (e := 3) (d' := 1) (by omega) Nat.one_pos
    (n := id) (κ₂ := fun l => (l + l) ^ 3) (width := fun _ => 1) (redSize := fun _ => 0)
    (poly := fun _ => 1) H (fun _ _ => 1) (fun _ _ => PMF.pure ())
    (fun l i _ => H l i) (fun l i _ => H l (i + 1)) (fun _ _ _ => id)
    (Eventually.of_forall fun _ => le_rfl)
    (fun _ => support_biasedBitDist _) (fun _ => support_biasedBitDist _)
    (by fun_prop) (Eventually.of_forall fun _ => Nat.zero_le 1)
    (Eventually.of_forall fun l i _ => by simp [PMF.map_id])
    (Eventually.of_forall fun l i _ _ _ => ⟨support_biasedBitDist _, support_biasedBitDist _⟩)
    (Eventually.of_forall fun l i _ _ _ =>
      ⟨Circuit.id signature 3, by simp, fun _ _ => by simp, fun _ _ => by simp⟩)
    (Eventually.of_forall fun l M hM i _ _ _ => circuitIndistinguishableAt_biasedBitDist ?_)
  have hMk : M ≤ (l + l) ^ 3 := (Nat.le_self_pow (by omega) M).trans hM
  have hstep : |(prob l i : ℝ) - (prob l (i + 1) : ℝ)| ≤ ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹ := by
    have hle1 : (prob l i : ℝ) ≤ (prob l (i + 1) : ℝ) := by
      dsimp only [prob]
      gcongr
      exact_mod_cast Nat.le_succ i
    have hdiff : (prob l (i + 1) : ℝ) - (prob l i : ℝ) ≤ ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹ := by
      dsimp only [prob]
      have hinc : ((i + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹ =
          (i : ℝ) * ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹ + ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹ := by
        push_cast
        ring
      rcases le_total ((i : ℝ) * ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹) 1 with h1 | h1
      · rw [min_eq_left h1]
        linarith [min_le_left (((i + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹) 1]
      · have h2 : 1 ≤ ((i + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹ := by
          have : (0 : ℝ) ≤ ((2 : ℝ) ^ ((l + l) ^ 3))⁻¹ := by positivity
          linarith
        rw [min_eq_right h1, min_eq_right h2, sub_self]
        positivity
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
    exact hdiff
  refine hstep.trans ?_
  simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hMk)

/-! ### 5. Concrete and boundary `LeakageSim` witnesses -/

section LeakageSim

open Cslib Cslib.Crypto.SubExp

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- At `w = 0`, `ell = 1`, a 1-bit biased leakage law paired with the unique 0-bit input admits a
bounded-size distribution-over-circuits simulator fooling size-`4` distinguishers within `1 / 4`. -/
theorem emptyInput_oneBit_boundary :
    let X0 : BitString 0 := fun i => i.elim0
    let μ : PMF (BitString 0 × Bool) :=
      (Cslib.Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩).map fun b => (X0, b)
    ∃ sim : RandomizedCircuitSim 0 1,
      sim.sizeBound = leakageSimSize 1 4 (leakageSimRounds 1 (1 / 4)) ∧
      (sim.sizeBound : ℝ) ≤ 10600 ∧
      CircuitIndistinguishableAt 1 4 (1 / 4)
        (μ.map fun p => List.ofFn p.1 ++ [p.2])
        ((μ.map Prod.fst).bind fun x =>
          sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  intro X0 μ
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_bit μ 4 (ε := 1 / 4) (by norm_num)
  refine ⟨sim, hsize, ?_, hind⟩
  rw [hsize]
  have hle := leakageSimSize_one_rounds_le 4 (ε := 1 / 4) (by norm_num)
  have hlog : Real.log 2 ≤ 1 := log_two_le_one
  have hcoe : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  rw [hcoe] at hle
  refine hle.trans ?_
  norm_num
  linarith

/-- Concrete 1-bit leakage on uniform `BitString 2` (`f(x) = x₀ ⊕ x₁`) at tolerance `ε = 1 / 10`
and distinguisher size `s = 8`, with explicit gate bound `≤ 52000`. -/
theorem concrete_twoBit_parity_leakage :
    let X : PMF (BitString 2) := Cslib.Probability.PMF.uniformOfFintype (BitString 2)
    let f : BitString 2 → Bool := fun x => xor (x 0) (x 1)
    ∃ sim : RandomizedCircuitSim 2 1,
      sim.sizeBound = leakageSimSize 1 8 (leakageSimRounds 1 (1 / 10)) ∧
      (sim.sizeBound : ℝ) ≤ 52000 ∧
      CircuitIndistinguishableAt 3 8 (1 / 10)
        (X.map fun x => List.ofFn x ++ [f x])
        (X.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  intro X f
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_bit_det X f 8 (ε := 1 / 10) (by norm_num)
  refine ⟨sim, hsize, ?_, hind⟩
  rw [hsize]
  have hle := leakageSimSize_one_rounds_le 8 (ε := 1 / 10) (by norm_num)
  have hlog : Real.log 2 ≤ 1 := log_two_le_one
  have hcoe : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by norm_num
  rw [hcoe] at hle
  refine hle.trans ?_
  norm_num
  linarith

/-- Concrete 2-bit deterministic leakage `f(x) = (x₀ ⊕ x₁, x₀ ∧ x₁)` on uniform `BitString 2` at
`s = 4`, `ε = 1 / 4`, verifying `CircuitIndistinguishableAt 4 4 (1 / 4)` and explicit gate bound
`≤ 37000`. -/
theorem concrete_multiBit_leakage :
    let X : PMF (BitString 2) := Cslib.Probability.PMF.uniformOfFintype (BitString 2)
    let f : BitString 2 → BitString 2 := fun x i => if i = 0 then xor (x 0) (x 1) else x 0 && x 1
    ∃ sim : RandomizedCircuitSim 2 2,
      sim.sizeBound = leakageSimSize 2 4 (leakageSimRounds 2 (1 / 4)) ∧
      (sim.sizeBound : ℝ) ≤ 37000 ∧
      CircuitIndistinguishableAt 4 4 (1 / 4)
        (X.map fun x => jointPairWord (x, f x)) (sim.jointWordDist X) := by
  intro X f
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_det X f 4 (ε := 1 / 4) (by norm_num)
  refine ⟨sim, hsize, ?_, hind⟩
  rw [hsize]
  have hle := leakageSimSize_rounds_le 2 4 (ε := 1 / 4) (by norm_num)
  have hlog : Real.log 2 ≤ 1 := log_two_le_one
  have hcoe : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  rw [hcoe] at hle
  refine hle.trans ?_
  norm_num
  linarith

/-- At `ell = 0`, `leakageSimRounds 0 (1 / 2)` is exactly `1`, and `exists_leakageSim` produces a
size-`≤ leakageSimSize 0 3 1` simulator with `CircuitIndistinguishableAt 1 3 (1 / 2)`. -/
theorem zeroLeakage_boundary :
    leakageSimRounds 0 (1 / 2) = 1 ∧
      let μ : PMF (BitString 1 × BitString 0) :=
        Cslib.Probability.PMF.uniformOfFintype (BitString 1 × BitString 0)
      ∃ sim : RandomizedCircuitSim 1 0,
        sim.sizeBound = leakageSimSize 0 3 1 ∧
        CircuitIndistinguishableAt 1 3 (1 / 2)
          (jointLeakageDist μ) (sim.jointWordDist (μ.map Prod.fst)) := by
  have hrounds : leakageSimRounds 0 (1 / 2) = 1 := leakageSimRounds_zero (1 / 2)
  refine ⟨hrounds, ?_⟩
  intro μ
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim μ 3 (ε := 1 / 2) (by norm_num)
  rw [hrounds] at hsize
  exact ⟨sim, hsize, hind⟩

/-- Concrete hybrid transfer witness exercising `exists_leakageSim_bit_of_indistinguishable` on two
distinct biased 1-bit distributions (`p = 0` vs `q = 1 / 16`, reusing `biasedBitDist` and
`circuitIndistinguishableAt_biasedBitDist`) with correlated 1-bit leakage `flag(x) = !(x 0)`. -/
theorem concrete_hybrid_bit_transfer_witness :
    let X : PMF (BitString 1) :=
      (biasedBitDist ⟨0, by norm_num, by norm_num⟩).map (BitString.ofList 1)
    let Y : PMF (BitString 1) :=
      (biasedBitDist ⟨1 / 16, by norm_num, by norm_num⟩).map (BitString.ofList 1)
    let μ : PMF (BitString 1 × Bool) := X.map fun x => (x, !(x 0))
    ∃ sim : RandomizedCircuitSim 1 1,
      sim.sizeBound = leakageSimSize 1 4 (leakageSimRounds 1 (1 / 4)) ∧
      CircuitIndistinguishableAt 2 4 (1 / 4 + 1 / 16)
        (μ.map fun p => List.ofFn p.1 ++ [p.2])
        (Y.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  intro X Y μ
  have hmap (r : I) :
      ((biasedBitDist r).map (BitString.ofList 1)).map List.ofFn = biasedBitDist r := by
    simp only [biasedBitDist, PMF.map_comp, Function.comp_def, List.ofFn_succ, List.ofFn_zero,
      BitString.ofList]
    rfl
  have hfst : μ.map Prod.fst = X := by
    simp only [μ, PMF.map_comp]
    exact PMF.map_id X
  refine exists_leakageSim_bit_of_indistinguishable (ε := 1 / 4) (δ := 1 / 16)
    (by norm_num) μ Y ?_
  rw [hfst, hmap, hmap]
  exact circuitIndistinguishableAt_biasedBitDist (by norm_num)

/-- Exact concrete gate-count evaluation of `leakageSimSize` and `leakageSimSize_le_linear` at
`ell = 1`, `s = 10`, `k = 10`. -/
theorem leakageSimSize_concrete_check :
    leakageSimSize 1 10 10 = 10515 ∧
      leakageSimSize 1 10 10 ≤ 2 ^ 1 * (10 * (10 + 475) + 3 * 1 + 483) := by
  constructor
  · decide
  · exact leakageSimSize_le_linear 1 10 10

end LeakageSim

end CslibFrontierTests.Crypto.SubExp
