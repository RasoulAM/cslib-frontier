/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.Multirate
import CslibFrontier.Foundations.Analysis.Fourier.FiniteFilter
import CslibFrontier.Foundations.Analysis.Fourier.Polyphase

/-!
# Alias cancellation in uniform filter banks

Each channel filters, decimates by `M`, expands by `M` and filters again. The sum contains
`M` translates of the input spectrum. Short finite tones isolate them individually, so
perfect reconstruction forces all the unwanted coefficients to vanish.

See [Oppenheim and Schafer, third edition][OppenheimSchafer2026], §4.7.6, Figure 4.44
and (4.111a,b)–(4.112), pp. 202–203. `dtft_twoChannel` uses the book's negative half-period
shift in cycles per sample. The generalization to any finite channel set and positive
common rate, the converse using finite probes and the sharp channel count are derived here.
The spectral results assume absolutely summable filters and inputs. Ideal band projections
need a different convergence argument.
-/

public section

open scoped FourierTransform DiscreteConvolution
open Finset

namespace Cslib.DiscreteTime

variable {M : ℕ} {x : ℤ → ℂ} {ι : Type*} [Fintype ι] {a b : ι → ℤ → ℂ}

/-- A uniform analysis and synthesis bank with analysis taps `a` and synthesis taps `b`. -/
@[expose] noncomputable def filterBank (M : ℕ) (a b : ι → ℤ → ℂ) (x : ℤ → ℂ) :=
  ∑ i, b i ⋆ᵣ₊ expand M (decimate M (a i ⋆ᵣ₊ x))

/-- A bank of stable filters preserves absolute summability at positive rates. -/
theorem summable_filterBank (hM : M ≠ 0) (ha : ∀ i, Summable (a i)) (hb : ∀ i, Summable (b i))
    (hx : Summable x) : Summable (filterBank M a b x) := by
  rw [show filterBank M a b x = fun n => ∑ i, (b i ⋆ᵣ₊ expand M (decimate M (a i ⋆ᵣ₊ x))) n
    from funext fun n => Finset.sum_apply n univ _]
  exact summable_sum fun i _ => summable_convolution (hb i) ((summable_expand hM).mpr
    (summable_decimate hM (summable_convolution (ha i) hx)))

/-- The coefficient of each spectral translate is a sum of products across channels. -/
theorem dtft_filterBank (hM : M ≠ 0) (ha : ∀ i, Summable (a i)) (hb : ∀ i, Summable (b i))
    (hx : Summable x) (f : ℝ) :
    dtft (filterBank M a b x) f =
      (∑ j ∈ range M, (∑ i, dtft (b i) f * dtft (a i) (f + j / M)) * dtft x (f + j / M)) / M := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hs (i : ι) := (summable_expand hM).mpr
    (summable_decimate hM (summable_convolution (ha i) hx))
  rw [filterBank, dtft_sum (fun i => summable_convolution (hb i) (hs i))]
  simp_rw [sum_mul]
  rw [sum_comm (s := range M), div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [dtft_convolution (hb i) (hs i), dtft_expand hM,
    dtft_decimate hM (summable_convolution (ha i) hx), ← mul_div_assoc, div_eq_mul_inv, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show ((M : ℝ) * f + j) / M = f + j / M by field_simp, dtft_convolution (ha i) hx, mul_assoc]

/-- Direct and aliased terms for Figure 4.44, equations (4.111a) and (4.111b). -/
theorem dtft_twoChannel {u v g h : ℤ → ℂ} (hu : Summable u) (hv : Summable v)
    (hg : Summable g) (hh : Summable h) (hx : Summable x) (f : ℝ) :
    dtft (filterBank 2 ![u, v] ![g, h] x) f =
      (dtft g f * dtft u f + dtft h f * dtft v f) * dtft x f / 2 +
      (dtft g f * dtft u (f - 1 / 2) + dtft h f * dtft v (f - 1 / 2)) * dtft x (f - 1 / 2) / 2 := by
  rw [dtft_filterBank (by decide) (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption) hx, sum_range_succ, sum_range_one]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [zero_div, add_zero, show f + 1 / 2 = f - 1 / 2 + ((1 : ℤ) : ℝ) by push_cast; ring,
    dtft_add_intCast, dtft_add_intCast, dtft_add_intCast, add_div]

/-- The bank has response `H` exactly when its direct coefficient is `M * H f` before
normalization and all other aliases cancel. -/
theorem filterBank_response_iff (hM : M ≠ 0) (ha : ∀ i, Summable (a i)) (hb : ∀ i, Summable (b i))
    (H : ℝ → ℂ) :
    (∀ x : ℤ → ℂ, Summable x → ∀ f, dtft (filterBank M a b x) f = H f * dtft x f) ↔
    ∀ f : ℝ, ∀ j ∈ range M, ∑ i, dtft (b i) f * dtft (a i) (f + j / M) =
      if j = 0 then M * H f else 0 := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  constructor
  · intro h f j hj
    obtain ⟨x, hx, he⟩ := alias_probe f (mem_range.mp hj)
    have e := h x hx f
    rw [dtft_filterBank hM ha hb hx, sum_eq_single_of_mem j hj, he j (mem_range.mp hj),
      ite_eq_left rfl, mul_div_cancel_right₀ _ hm] at e
    · have h0 := he 0 (by omega)
      rw [Nat.cast_zero, zero_div, add_zero] at h0
      rw [e, h0]
      by_cases hj0 : j = 0 <;> simp [hj0, Ne.symm, mul_comm]
    · intro k hk hne
      rw [he k (mem_range.mp hk), ite_eq_right hne, mul_zero]
  · intro h x hx f
    rw [dtft_filterBank hM ha hb hx, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [h f 0 (mem_range.mpr (by omega)), ite_eq_left rfl, Nat.cast_zero, zero_div,
        add_zero, mul_assoc, mul_div_cancel_left₀ _ hm]
    · intro j hj hne
      rw [h f j hj, ite_eq_right hne, zero_mul]

/-- Perfect reconstruction up to a fixed delay is equivalent to alias cancellation
and the corresponding linear phase on the direct term. -/
theorem filterBank_delay_iff (hM : M ≠ 0) (ha : ∀ i, Summable (a i)) (hb : ∀ i, Summable (b i))
    (p : ℤ) :
    (∀ x : ℤ → ℂ, Summable x → filterBank M a b x = fun n => x (n - p)) ↔
    ∀ f : ℝ, ∀ j ∈ range M, ∑ i, dtft (b i) f * dtft (a i) (f + j / M) =
      if j = 0 then M * (𝐞 (-(p * f)) : ℂ) else 0 := by
  rw [← filterBank_response_iff hM ha hb (fun f => 𝐞 (-(p * f)))]
  constructor
  · intro h x hx f
    rw [h x hx, dtft_delay]
  intro h x hx
  have ht : Summable (fun n => x (n - p)) := (Equiv.subRight p).summable_iff.mpr hx
  have e : dtft (filterBank M a b x) = dtft (fun n => x (n - p)) := by
    funext f
    rw [h x hx, dtft_delay]
  rw [← impulseResponse_dtft (summable_filterBank hM ha hb hx), e, impulseResponse_dtft ht]

/-- The synthesis vectors at the alias frequencies must be independent, so the number of
channels is at least the decimation rate. -/
theorem le_card_of_filterBank_delay (ha : ∀ i, Summable (a i))
    (hb : ∀ i, Summable (b i)) (p : ℤ)
    (h : ∀ x : ℤ → ℂ, Summable x → filterBank M a b x = fun n => x (n - p)) :
    M ≤ Fintype.card ι := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact Nat.zero_le _
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hs := (filterBank_delay_iff hM ha hb p).mp h
  let synth (j : Fin M) (i : ι) := dtft (b i) (j.val / (M : ℝ))
  let analysis (j : Fin M) (i : ι) := dtft (a i) (j.val / (M : ℝ))
  have off (j k : Fin M) (hjk : j ≠ k) : ∑ i, synth j i * analysis k i = 0 := by
    rcases lt_or_gt_of_ne hjk with hj|hj
    · have e := hs (j.val / (M : ℝ)) (k.val - j.val) (mem_range.mpr (by omega))
      rw [ite_eq_right (by omega), Nat.cast_sub (by omega),
        show j.val / (M : ℝ) + ((k.val : ℝ) - j.val) / M = k.val / (M : ℝ) by ring] at e
      exact e
    · have e := hs (j.val / (M : ℝ)) (M + k.val - j.val) (mem_range.mpr (by omega))
      rw [ite_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_add,
        show j.val / (M : ℝ) + ((M : ℝ) + k.val - j.val) / M = k.val / (M : ℝ) + ((1 : ℤ) : ℝ) by
          push_cast; field_simp; ring] at e
      simp_rw [dtft_add_intCast] at e
      exact e
  have hd (k : Fin M) : ∑ i, synth k i * analysis k i ≠ 0 := by
    have e := hs (k.val / (M : ℝ)) 0 (mem_range.mpr (by omega))
    simp only [Nat.cast_zero, zero_div, add_zero, ite_true] at e
    exact e ▸ mul_ne_zero (by exact_mod_cast hM) (Circle.coe_ne_zero _)
  -- Pair a putative dependence with the matching analysis vector to isolate each term.
  have li : LinearIndependent ℂ synth := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have eq := congrArg (fun y : ι → ℂ => ∑ i, y i * analysis k i) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, Pi.zero_apply,
      zero_mul, sum_const_zero] at eq
    rw [sum_comm] at eq
    simp_rw [mul_assoc (g _) (synth _ _) (analysis _ _), ← mul_sum] at eq
    rw [sum_eq_single k] at eq
    · exact (mul_eq_zero.mp eq).resolve_right (hd k)
    · intro j _ hj
      rw [off j k hj, mul_zero]
    · simp
  simpa using li.fintype_card_le_finrank

/-- A causal delay line attains the lower bound with `M` channels and delay `M - 1`.
Every input works since the filters are single taps. -/
theorem filterBank_delayLine (hM : M ≠ 0) (x : ℤ → ℂ) :
    filterBank M (fun r : Fin M => Pi.single ((M : ℤ) - 1 - r.val) 1)
      (fun r => Pi.single (r.val : ℤ) 1) x = fun n => x (n - ((M : ℤ) - 1)) := by
  funext n
  rw [filterBank, Finset.sum_apply]
  have : NeZero M := ⟨hM⟩
  refine Eq.trans ?_ (interleave_sum M (fun t => x (t - ((M : ℤ) - 1))) n)
  refine sum_congr rfl fun r _ => ?_
  rw [DiscreteConvolution.addRingConvolution_comm, convolution_single]
  congr 2
  funext j
  rw [polyphase, decimate, DiscreteConvolution.addRingConvolution_comm, convolution_single]
  congr 1
  ring

end Cslib.DiscreteTime
