/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserMethod
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Laser.FixedLength
import CslibFrontier.Probability.Entropy.MaxEntropyStability
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueOps

/-!
# The laser method for a tight tensor

A step of the proof of the laser method without penalty ([Le Gall][LeGall2014],
arXiv:1401.7714v1, Theorem 4.1 with `Γ_S(P) = 0`), after Appendix A.3 of that paper and
[Coppersmith and Winograd][CoppersmithWinograd1990], §§6–7. Le Gall does not state this
unsymmetrized form; the split is this library's own route. For a tensor
`S` with a tight block decomposition and a distribution `P` that has the largest entropy among
the distributions on the nonzero blocks with its three marginals, if `h`
is at most the entropy of each marginal of `P` and `v(s) ≤ log₂ V_ρ(S_s)` on the support of `P`,
then `h + ∑_s P(s) v(s) ≤ log₂ V_ρ(S)`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.leLogValue_of_isTight`).

The proof rounds `P` to `n`-types `c_n` (`Cslib.Probability.PMF.roundCount`) and applies the
fixed-length bound
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.leLogValue_of_card_compat_le`). The
number `D` of compatible sequences over a marginal sequence is bounded through the stability of
the zero-penalty condition
(`Cslib.Probability.PMF.exists_entropy_le_of_marginals_close`):
for large `n` every compatible type has entropy at most `H(P) + δ`, so
`D ≤ (n + 1)^{O(1)} 2^{n (H(P) - h + 2 δ)}`. The type class of `c_n` has at least
`2^{n (H(P) - δ)} / (n + 1)^{O(1)}` elements, and the remaining losses are `O(√n)`.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.leLogValue_of_isTight`: the laser bound
  `h + ∑_s P(s) v(s) ≤ log₂ V_ρ(S)` for a distribution of maximal entropy given its marginals.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  §4.1, Theorem 4.1, and Appendix A.3
* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §§6–7
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser

open Finset Filter Topology Cslib.Tensor Cslib.Probability.PMF

/-- The losses of the laser method at length `n`: `(A log₂ (n + 1) + B + 4 √(C n) / ln 2) / n`. -/
private noncomputable def loss (A B C : ℝ) (n : ℕ) : ℝ :=
  (A * Real.logb 2 ((n : ℝ) + 1) + B + 4 * Real.sqrt (C * n) / Real.log 2) / n

/-- The losses of the laser method are `o(1)`. -/
private theorem tendsto_loss (A B C : ℝ) : Tendsto (loss A B C) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr fun n => by simp
  have h₂ : Tendsto (fun n : ℕ => Real.sqrt (C / n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat C)
  have h := ((h₁.div_const (Real.log 2)).const_mul A).add
    ((tendsto_const_div_atTop_nhds_zero_nat B).add (h₂.const_mul (4 / Real.log 2)))
  simp only [zero_div, mul_zero, add_zero] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [loss, Real.logb, show C / n = C * n / n ^ 2 by field_simp, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq hn'.le]
  field_simp
  ring

variable {K X Y Z I J L : Type*} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

private theorem empiricalPMF_congr {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 0 < n) {c₁ c₂ : Ω → ℕ}
    (h₁ : ∑ ω, c₁ ω = n) (h₂ : ∑ ω, c₂ ω = n) (h : c₁ = c₂) :
    empiricalPMF n hn c₁ h₁ = empiricalPMF n hn c₂ h₂ := by
  subst h
  rfl

/-- The marginal along `f` of the type of a sequence `σ` whose image has the pushed-forward type
of `c` is the marginal of `c`. -/
private theorem map_empiricalPMF_occurrenceCount {Ω₁ : Type*} [Fintype Ω₁] [DecidableEq Ω₁] {n : ℕ}
    (hn : 0 < n) {c : I × J × L → ℕ} (hsum : ∑ s, c s = n) {σ : Fin n → I × J × L}
    (f : I × J × L → Ω₁) (hf : f ∘ σ ∈ typeClass n (pushCount f c)) :
    (empiricalPMF n hn (occurrenceCount σ) (sum_occurrenceCount σ)).map f =
      (empiricalPMF n hn c hsum).map f := by
  rw [empiricalPMF_map, empiricalPMF_map]
  exact empiricalPMF_congr hn _ _ ((mem_typeClass_iff_occurrenceCount.1
    (comp_mem_typeClass_pushCount (mem_typeClass_iff_occurrenceCount.2 rfl) f)).symm.trans
      (mem_typeClass_iff_occurrenceCount.1 hf))

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- **Compatible types have nearly maximal entropy**: if the marginals of the `n`-type `c` are
`θ`-close to those of `P`, then the type of every compatible sequence has entropy at most
`H(P) + δ`. -/
private theorem entropy_occurrenceCount_le (S : Tensor K X Y Z) (lx : X → I) (ly : Y → J)
    (lz : Z → L) {P : PMF (I × J × L)} {θ δ : ℝ}
    (hΓθ : ∀ Q : PMF (I × J × L), (∀ s, Q s ≠ 0 → s ∈ {s | levelBlock lx ly lz s S ≠ 0}) →
      (∀ a, |((Q.map Prod.fst) a).toReal - ((P.map Prod.fst) a).toReal| < θ) →
      (∀ a, |((Q.map (Prod.fst ∘ Prod.snd)) a).toReal -
        ((P.map (Prod.fst ∘ Prod.snd)) a).toReal| < θ) →
      (∀ a, |((Q.map (Prod.snd ∘ Prod.snd)) a).toReal -
        ((P.map (Prod.snd ∘ Prod.snd)) a).toReal| < θ) → entropy Q ≤ entropy P + δ)
    {n : ℕ} (hn : 0 < n) {c : I × J × L → ℕ} (hsum : ∑ s, c s = n)
    (hc₁ : ∀ a, |(((empiricalPMF n hn c hsum).map Prod.fst) a).toReal -
      ((P.map Prod.fst) a).toReal| < θ)
    (hc₂ : ∀ a, |(((empiricalPMF n hn c hsum).map (Prod.fst ∘ Prod.snd)) a).toReal -
      ((P.map (Prod.fst ∘ Prod.snd)) a).toReal| < θ)
    (hc₃ : ∀ a, |(((empiricalPMF n hn c hsum).map (Prod.snd ∘ Prod.snd)) a).toReal -
      ((P.map (Prod.snd ∘ Prod.snd)) a).toReal| < θ) :
    ∀ σ ∈ compatSeqs S lx ly lz n c,
      entropy (empiricalPMF n hn (occurrenceCount σ) (sum_occurrenceCount σ)) ≤ entropy P + δ := by
  intro σ hσ
  obtain ⟨hblk, h₁, h₂, h₃⟩ := mem_compatSeqs_iff.mp hσ
  refine hΓθ _ (fun s hs => ?_) (by rw [map_empiricalPMF_occurrenceCount hn hsum _ h₁]; exact hc₁)
    (by rw [map_empiricalPMF_occurrenceCount hn hsum _ h₂]; exact hc₂)
    (by rw [map_empiricalPMF_occurrenceCount hn hsum _ h₃]; exact hc₃)
  have hs' : occurrenceCount σ s ≠ 0 := fun h0 => hs (by rw [empiricalPMF_apply, h0]; simp)
  rw [occurrenceCount_eq_card] at hs'
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs')
  rw [(mem_filter.mp ht).2.symm]
  exact hblk t

/-- The `n`-type `c` of a type class bounds its size below: `n H(c) - |Ω| log₂ (n + 1)`. -/
private theorem logb_card_typeClass_ge {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    (hn : 0 < n) {c : Ω → ℕ} (hsum : ∑ ω, c ω = n) :
    (n : ℝ) * entropy (empiricalPMF n hn c hsum) -
        (Fintype.card Ω : ℝ) * Real.logb 2 ((n : ℝ) + 1) ≤
      Real.logb 2 (typeClass n c).card := by
  have hT := (typeClass_entropy_sandwich n hn c hsum).1
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hT
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_inv, Real.logb_pow,
    Real.logb_rpow (by norm_num) (by norm_num)] at this
  linarith

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- **The size bound of the laser method**: under the entropy bound on compatible types and the
entropy bound on the marginal along `f`, at most `⌈(n + 1)^{|Ω| + κ} 2^{n (H - h + 2 δ)}⌉`
compatible sequences share the image under `f` of a good sequence, for `|Ω₁| ≤ κ`. -/
private theorem card_filter_compatSeqs_le (S : Tensor K X Y Z) (lx : X → I) (ly : Y → J)
    (lz : Z → L) {n : ℕ} (hn : 0 < n) {c : I × J × L → ℕ} (hsum : ∑ s, c s = n) {H h δ : ℝ}
    (hC : ∀ σ ∈ compatSeqs S lx ly lz n c,
      entropy (empiricalPMF n hn (occurrenceCount σ) (sum_occurrenceCount σ)) ≤ H + δ)
    {Ω₁ : Type*} [Fintype Ω₁] [DecidableEq Ω₁] (f : I × J × L → Ω₁) {κ : ℕ}
    (hκ : Fintype.card Ω₁ ≤ κ) (hf : h - δ ≤ entropy ((empiricalPMF n hn c hsum).map f))
    {τ : Fin n → I × J × L} (hτ : τ ∈ typeClass n c) :
    ((compatSeqs S lx ly lz n c).filter fun σ => f ∘ σ = f ∘ τ).card ≤
      ⌈((n : ℝ) + 1) ^ (Fintype.card (I × J × L) + κ) *
        (2 : ℝ) ^ ((n : ℝ) * (H - h + 2 * δ))⌉₊ := by
  rw [empiricalPMF_map] at hf
  refine Nat.cast_le.mp (((card_filter_comp_eq_le hn _ hC f _ hf
    (comp_mem_typeClass_pushCount hτ f)).trans ?_).trans (Nat.le_ceil _))
  rw [pow_add, show H + δ - (h - δ) = H - h + 2 * δ by ring]
  gcongr
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- `D ≤ 2 (n + 1)^N 2^{n e}` bounds `log₂ D` and `ln (12 R D)`. -/
private theorem logb_le_of_le_two_mul {n N : ℕ} (hn : 0 < n) {e R D : ℝ} (hR : 1 ≤ R)
    (hD0 : 0 < D) (hD : D ≤ 2 * (((n : ℝ) + 1) ^ N * (2 : ℝ) ^ ((n : ℝ) * e))) :
    Real.logb 2 D ≤ N * Real.logb 2 ((n : ℝ) + 1) + n * e + 1 ∧
      Real.log (12 * (R * D)) ≤ (Real.log (24 * R) + N + e * Real.log 2) * n := by
  have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two hD0 hD
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_rpow two_pos (by norm_num)] at h1
  refine ⟨by linarith, ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log ((n : ℝ) + 1) ≤ n := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 1)]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : ∀ y, Real.logb 2 y * Real.log 2 = Real.log y := fun y => div_mul_cancel₀ _ hl2.ne'
  have h24 : Real.log (24 * R) = Real.log 12 + Real.log 2 + Real.log R := by
    rw [Real.log_mul (by norm_num) (by linarith), show (24 : ℝ) = 12 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) hD0.ne']
  have hmul := mul_le_mul_of_nonneg_right h1 hl2.le
  rw [add_mul, add_mul, mul_assoc, hb, hb] at hmul
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    le_mul_of_one_le_right (Real.log_nonneg (by linarith) : 0 ≤ Real.log (24 * R)) hn1]

/-- **One length of the laser method**, with all estimates in place: if the marginals of the
`n`-type `c` are `θ`-close to those of `P`, its entropies are `δ`-close, and the losses are at
most `δ`, then `h - 4 δ + ∑_s (c(s) / n) v(s) ≤ log₂ V_ρ(S)`. -/
private theorem leLogValue_step (S : Tensor K X Y Z) (lx : X → I) (ly : Y → J) (lz : Z → L)
    {a : I → ℤ} {b : J → ℤ} {c' : L → ℤ}
    (htight : ∀ x y z, S x y z ≠ 0 → a (lx x) + b (ly y) + c' (lz z) = 0)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc' : Function.Injective c')
    {R : ℕ} (hR : ∑ i, (a i).natAbs + ∑ j, (b j).natAbs < R) {κ : ℕ}
    (hκ : Fintype.card I + Fintype.card J + Fintype.card L ≤ κ)
    {P : PMF (I × J × L)} {θ δ : ℝ} (hδ : 0 < δ)
    (hΓθ : ∀ Q : PMF (I × J × L), (∀ s, Q s ≠ 0 → s ∈ {s | levelBlock lx ly lz s S ≠ 0}) →
      (∀ a, |((Q.map Prod.fst) a).toReal - ((P.map Prod.fst) a).toReal| < θ) →
      (∀ a, |((Q.map (Prod.fst ∘ Prod.snd)) a).toReal -
        ((P.map (Prod.fst ∘ Prod.snd)) a).toReal| < θ) →
      (∀ a, |((Q.map (Prod.snd ∘ Prod.snd)) a).toReal -
        ((P.map (Prod.snd ∘ Prod.snd)) a).toReal| < θ) → entropy Q ≤ entropy P + δ)
    {ρ h : ℝ} {v : I × J × L → ℝ} (hhP : h ≤ entropy P) {n : ℕ} (hn : 0 < n)
    {c : I × J × L → ℕ} (hsum : ∑ s, c s = n)
    (hv : ∀ s, c s ≠ 0 → LeLogValue ρ (levelBlock lx ly lz s S) (v s))
    (hc₁ : ∀ a, |(((empiricalPMF n hn c hsum).map Prod.fst) a).toReal -
      ((P.map Prod.fst) a).toReal| < θ)
    (hc₂ : ∀ a, |(((empiricalPMF n hn c hsum).map (Prod.fst ∘ Prod.snd)) a).toReal -
      ((P.map (Prod.fst ∘ Prod.snd)) a).toReal| < θ)
    (hc₃ : ∀ a, |(((empiricalPMF n hn c hsum).map (Prod.snd ∘ Prod.snd)) a).toReal -
      ((P.map (Prod.snd ∘ Prod.snd)) a).toReal| < θ)
    (hH : entropy P - δ ≤ entropy (empiricalPMF n hn c hsum))
    (hH₁ : h - δ ≤ entropy ((empiricalPMF n hn c hsum).map Prod.fst))
    (hH₂ : h - δ ≤ entropy ((empiricalPMF n hn c hsum).map (Prod.fst ∘ Prod.snd)))
    (hH₃ : h - δ ≤ entropy ((empiricalPMF n hn c hsum).map (Prod.snd ∘ Prod.snd)))
    (hloss : loss (2 * Fintype.card (I × J × L) + κ) (1 + Real.logb 2 (72 * R))
      (Real.log (24 * R) + (Fintype.card (I × J × L) + κ : ℕ) +
        (entropy P - h + 2 * δ) * Real.log 2) n ≤ δ) :
    LeLogValue ρ S (h - 4 * δ + ∑ s, (c s : ℝ) / n * v s) := by
  have hC := entropy_occurrenceCount_le S lx ly lz hΓθ hn hsum hc₁ hc₂ hc₃
  set N := Fintype.card (I × J × L) + κ
  set Dmax : ℝ := ((n : ℝ) + 1) ^ N * (2 : ℝ) ^ ((n : ℝ) * (entropy P - h + 2 * δ))
  have hDmax : 1 ≤ Dmax := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    (Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) (by linarith)))
  have hD0 : 0 < ⌈Dmax⌉₊ := Nat.ceil_pos.mpr (by linarith)
  refine (leLogValue_of_card_compat_le S lx ly lz htight ha hb hc' hR hn hsum hv (D := ⌈Dmax⌉₊)
    (fun τ hτ => card_filter_compatSeqs_le S lx ly lz hn hsum hC _ (by omega) hH₁ hτ)
    (fun τ hτ => card_filter_compatSeqs_le S lx ly lz hn hsum hC _ (by omega) hH₂ hτ)
    (fun τ hτ => card_filter_compatSeqs_le S lx ly lz hn hsum hC _ (by omega) hH₃ hτ)).mono ?_
  obtain ⟨hlogD, hlnD⟩ := logb_le_of_le_two_mul hn (R := R)
    (by exact_mod_cast (show 1 ≤ R by omega)) (by exact_mod_cast hD0)
    ((Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : 4 * Real.sqrt (Real.log (12 * (R * ⌈Dmax⌉₊))) / Real.log 2 ≤
      4 * Real.sqrt ((Real.log (24 * R) + N + (entropy P - h + 2 * δ) * Real.log 2) * n) /
        Real.log 2 := by
    gcongr
  rw [loss, div_le_iff₀ hn0] at hloss
  rw [add_div, sum_div]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun s _ => by ring))
  rw [le_div_iff₀ hn0]
  push_cast [N] at hloss hlogD hsq ⊢
  nlinarith [logb_card_typeClass_ge hn hsum, mul_le_mul_of_nonneg_left hH hn0.le]

/-- A rounded count vanishes off the support of `P`, given `P(ω₀) ≠ 0`. -/
private theorem ne_zero_of_roundCount_ne_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : PMF Ω} {ω₀ : Ω} (hω₀ : P ω₀ ≠ 0) {N : ℕ} {ω : Ω} (h : roundCount P ω₀ N ω ≠ 0) :
    P ω ≠ 0 := by
  intro hP
  refine h ?_
  have hne : ω ≠ ω₀ := fun hω => hω₀ (hω ▸ hP)
  rw [roundCount_of_ne P hne, hP]
  simp

section Limits

variable {Ω Ω₁ : Type*} [Finite Ω] [Finite Ω₁] {Q : ℕ → PMF Ω} {P : PMF Ω}

/-- Eventually the marginal along `f` is `θ`-close at every point. -/
private theorem eventually_abs_map_sub_lt
    (hQ : ∀ ω, Tendsto (fun k => (Q k ω).toReal) atTop (nhds (P ω).toReal)) (f : Ω → Ω₁)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k in atTop, ∀ a, |(((Q k).map f) a).toReal - ((P.map f) a).toReal| < θ :=
  eventually_all.mpr fun a => (Metric.tendsto_nhds.mp (tendsto_map_apply_toReal hQ f a) θ hθ).mono
    fun _ hk => by rwa [Real.dist_eq] at hk

/-- Eventually the entropy of the marginal along `f` is at least that of `P` minus `δ`. -/
private theorem eventually_entropy_map_ge
    (hQ : ∀ ω, Tendsto (fun k => (Q k ω).toReal) atTop (nhds (P ω).toReal)) (f : Ω → Ω₁)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, entropy (P.map f) - δ ≤ entropy ((Q k).map f) :=
  ((tendsto_entropy_map hQ f).eventually (Ioi_mem_nhds (by linarith))).mono fun _ hk => le_of_lt hk

end Limits

/-- **The laser method for a tight tensor**: a step of the proof of [Le Gall][LeGall2014],
arXiv:1401.7714v1, Theorem 4.1 with `Γ_S(P) = 0`, after Appendix A.3 there and
[Coppersmith and Winograd][CoppersmithWinograd1990], §§6–7; this unsymmetrized form is this
library's own. Let `S` be tight along `lx`, `ly`, `lz`, and let `P` be a distribution on the label
triples such that every distribution on nonzero blocks with the three marginals of `P` has
entropy at most `H(P)`. If `v(s) ≤ log₂ V_ρ(S_s)` whenever `P(s) > 0` and `h` is at most the
entropy of each marginal of `P`, then `h + ∑_s P(s) v(s) ≤ log₂ V_ρ(S)`. Over a nontrivial ring
the value bounds make the blocks on the support of `P` nonzero. -/
theorem leLogValue_of_isTight (S : Tensor K X Y Z) (lx : X → I) (ly : Y → J) (lz : Z → L)
    (hT : IsTight lx ly lz S) (P : PMF (I × J × L))
    (hΓ : ∀ Q : PMF (I × J × L), (∀ s, Q s ≠ 0 → levelBlock lx ly lz s S ≠ 0) →
      Q.map Prod.fst = P.map Prod.fst →
      Q.map (Prod.fst ∘ Prod.snd) = P.map (Prod.fst ∘ Prod.snd) →
      Q.map (Prod.snd ∘ Prod.snd) = P.map (Prod.snd ∘ Prod.snd) → entropy Q ≤ entropy P)
    {ρ : ℝ} {v : I × J × L → ℝ} (hv : ∀ s, P s ≠ 0 → LeLogValue ρ (levelBlock lx ly lz s S) (v s))
    {h : ℝ} (h₁ : h ≤ entropy (P.map Prod.fst)) (h₂ : h ≤ entropy (P.map (Prod.fst ∘ Prod.snd)))
    (h₃ : h ≤ entropy (P.map (Prod.snd ∘ Prod.snd))) :
    LeLogValue ρ S (h + ∑ s, (P s).toReal * v s) := by
  obtain ⟨a, b, c', ha, hb, hc', htight⟩ := hT
  obtain ⟨ω₀, hω₀⟩ := P.support_nonempty
  have hω₀' : P ω₀ ≠ 0 := (PMF.mem_support_iff P ω₀).mp hω₀
  refine LeLogValue.of_forall_sub fun η hη => ?_
  have hδ : 0 < η / 5 := by positivity
  obtain ⟨θ, hθ, hΓθ⟩ := exists_entropy_le_of_marginals_close Prod.fst (Prod.fst ∘ Prod.snd)
    (Prod.snd ∘ Prod.snd) {s | levelBlock lx ly lz s S ≠ 0} P (fun Q hQ => hΓ Q hQ) hδ
  have hQ := tendsto_empiricalPMF_roundCount P ω₀
  have hent := eventually_entropy_map_ge hQ id hδ
  simp only [PMF.map_id] at hent
  have hsumv : ∀ᶠ k in atTop, ∑ s, (P s).toReal * v s - η / 5 ≤
      ∑ s, (empiricalPMF (k + 1) k.succ_pos (roundCount P ω₀ (k + 1))
        (roundCount_sum P ω₀ (k + 1)) s).toReal * v s :=
    ((tendsto_finsetSum _ fun s _ => (hQ s).mul_const (v s)).eventually
      (Ioi_mem_nhds (by linarith))).mono fun _ hk => le_of_lt hk
  have hhP : h ≤ entropy P := h₁.trans (entropy_map_le P _)
  set R := ∑ i, (a i).natAbs + ∑ j, (b j).natAbs + 1
  set κ := Fintype.card I + Fintype.card J + Fintype.card L
  have hloss := ((tendsto_loss (2 * Fintype.card (I × J × L) + κ) (1 + Real.logb 2 (72 * R))
    (Real.log (24 * R) + (Fintype.card (I × J × L) + κ : ℕ) +
      (entropy P - h + 2 * (η / 5)) * Real.log 2)).comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds hδ)
  obtain ⟨k, hk₁, hk₂, hk₃, hkH, hkH₁, hkH₂, hkH₃, hkv, hkloss⟩ :=
    ((eventually_abs_map_sub_lt hQ Prod.fst hθ).and
    ((eventually_abs_map_sub_lt hQ (Prod.fst ∘ Prod.snd) hθ).and
    ((eventually_abs_map_sub_lt hQ (Prod.snd ∘ Prod.snd) hθ).and (hent.and
    ((eventually_entropy_map_ge hQ Prod.fst hδ).and
    ((eventually_entropy_map_ge hQ (Prod.fst ∘ Prod.snd) hδ).and
    ((eventually_entropy_map_ge hQ (Prod.snd ∘ Prod.snd) hδ).and
    (hsumv.and hloss)))))))).exists
  refine (leLogValue_step S lx ly lz htight ha hb hc' (Nat.lt_succ_self _) le_rfl hδ hΓθ hhP
    k.succ_pos (roundCount_sum P ω₀ (k + 1))
    (fun s hs => hv s (ne_zero_of_roundCount_ne_zero hω₀' hs)) hk₁ hk₂ hk₃ hkH
    (by linarith) (by linarith) (by linarith) hkloss.le).mono ?_
  simp only [empiricalPMF_toReal] at hkv
  linarith

end Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser
