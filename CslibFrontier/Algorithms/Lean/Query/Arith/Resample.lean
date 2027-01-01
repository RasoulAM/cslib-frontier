/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
public import CslibFrontier.Algorithms.Lean.Query.Arith.Polyphase
import CslibFrontier.Foundations.Analysis.Fourier.Multistage

/-!
# Rational FIR sample-rate conversion

In Figure 4.29 of Oppenheim and Schafer, *Discrete-Time Signal Processing*, third edition,
p. 191, expansion by L precedes filtering and decimation by M. We use a supplied FIR in
this arrangement. No claim of ideal band limitation is needed.

For g = gcd(M,L), only taps at multiples of g matter. After reduction the output indices
visit every phase exactly once per block. This gives an arithmetic program based on the
polyphase filters of §§4.7.4–5, pp. 199–201. The reduction, modular scheduling and
arbitrary-length operation bounds are derived here. Sampling, index arithmetic, the
extended Euclidean algorithm and storage are outside the arithmetic query cost.
-/

public section

open scoped DiscreteConvolution

namespace Cslib.Query.Polyphase

open DiscreteTime

variable {L M : ℕ} [NeZero L]

private def phaseIndex (M : ℕ) (j : Fin L) : Fin L := ⟨M * j.val % L, Nat.mod_lt _ (NeZero.pos L)⟩

private theorem phase_inverse {t : ℕ} (ht : M * t ≡ 1 [MOD L]) (j : Fin L) :
    phaseIndex t (phaseIndex M j) = j := by
  apply Fin.ext
  change t * (M * j.val % L) % L = j.val
  rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm t]
  exact Eq.trans (ht.mul_right j.val) (by rw [one_mul, Nat.mod_eq_of_lt j.isLt])

/-- A phase r contributes to the unique output j with Mj = r modulo L. The quotient
of Mj by L advances the input clock. Here t is the inverse of M modulo L. -/
private def runPhases (L M t : ℕ) [NeZero L] (N : ℕ) (h x : ℤ → ℂ) (q : ℤ) := do
  let v ← block L N h (fun r u =>
    x (u + ((M * (phaseIndex t r).val / L : ℕ) : ℤ))) (M * q)
  return List.Vector.ofFn fun j : Fin L => v.get (phaseIndex M j)

private theorem cost_runPhases (t : ℕ) (N : ℕ) (h x : ℤ → ℂ) (q : ℤ)
    (o : {ι : Type} → ArithQuery ℂ ι → ι) (a b : ℕ) :
    (runPhases L M t N h x q).cost o (ArithQuery.weight a b) = N * b + (N - L) * a := by
  simp [runPhases, cost_block]

private theorem eval_runPhases {t : ℕ} (ht : M * t ≡ 1 [MOD L]) (N : ℕ) (h x : ℤ → ℂ) (q : ℤ)
    (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (runPhases L M t N h x q).eval ArithQuery.honest =
      List.Vector.ofFn fun j : Fin L => decimate M (h ⋆ᵣ₊ expand L x) (q * L + j.val) := by
  rw [runPhases, FreeM.eval_bind, eval_block _ _ _ _ _ hf, FreeM.eval_pure]
  congr 1
  funext j
  simp only [List.Vector.get_ofFn, phase_inverse ht j]
  let k : ℤ := (M * j.val / L : ℕ)
  have e : (M : ℤ) * (q * L + j.val) = (M * q + k) * L + (phaseIndex M j).val := by
    have hd : ((M * j.val / L : ℕ) : ℤ) * L + (↑(M * j.val % L : ℕ) : ℤ) = (M : ℤ) * j.val := by
      exact_mod_cast Nat.div_add_mod' (M * j.val) L
    change _ = _ + ((M * j.val % L : ℕ) : ℤ)
    unfold k
    linear_combination -hd
  rw [decimate, e]
  change _ = polyphase L (h ⋆ᵣ₊ expand L x) (phaseIndex M j) (M * q + k)
  rw [polyphase_interpolate, convolution_apply, convolution_apply]
  refine tsum_congr fun i => ?_
  dsimp [k]
  rw [sub_add_eq_add_sub]

/-- Only taps with indices divisible by the common factor g survive. -/
private theorem eval_common {g L M t : ℕ} [NeZero L] (hg : g ≠ 0) (ht : M * t ≡ 1 [MOD L])
    (N : ℕ) (h x : ℤ → ℂ) (q : ℤ) (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (runPhases L M t (N ⌈/⌉ g) (decimate g h) x q).eval ArithQuery.honest =
      List.Vector.ofFn fun j : Fin L =>
        decimate (g * M) (h ⋆ᵣ₊ expand (g * L) x) (q * L + j.val) := by
  have hs (n : ℤ) (hn : n < 0 ∨ ((N ⌈/⌉ g : ℕ) : ℤ) ≤ n) : decimate g h n = 0 := by
    apply hf
    rcases hn with hn | hn
    · exact Or.inl (mul_neg_of_pos_of_neg (by positivity) hn)
    right
    have he := (ceilDiv_le_iff_le_mul (show 0 < g by omega)).mp
      (show N ⌈/⌉ g ≤ n.toNat by omega)
    have he' : (N : ℤ) ≤ g * (n.toNat : ℤ) := by exact_mod_cast he
    rwa [Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hn)] at he'
  rw [eval_runPhases ht _ _ _ _ hs, DiscreteConvolution.addRingConvolution_comm (decimate g h),
    ← decimate_expand_convolution hg, expand_mul_rate,
    DiscreteConvolution.addRingConvolution_comm h]
  simp only [decimate, Nat.cast_mul, mul_assoc]

private def stride (M L : ℕ) := (M.gcdA L % L).toNat

private theorem stride_spec {M L : ℕ} [NeZero L] (h : M.Coprime L) :
    M * stride M L ≡ 1 [MOD L] := by
  rw [← Int.natCast_modEq_iff, Nat.cast_mul, stride,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne L : (L : ℤ) ≠ 0))]
  have e := Int.gcd_a_modEq M L
  rw [h.gcd_eq_one] at e
  exact ((Int.mod_modEq _ _).mul_left _).trans e

private theorem reduced_ne (M L : ℕ) [NeZero L] : NeZero (L / M.gcd L) :=
  ⟨(Nat.div_pos (Nat.gcd_le_right M (NeZero.pos L))
    (Nat.gcd_pos_of_pos_right M (NeZero.pos L))).ne'⟩

/-- Compute one block of L / g consecutive outputs after expansion by L, filtering and
decimation by M. The first output has index q(L / g), where g = gcd(M, L). -/
def resample (L M N : ℕ) [NeZero L] (h x : ℤ → ℂ) (q : ℤ) :=
  letI := reduced_ne M L
  let g := M.gcd L
  runPhases (L / g) (M / g) (stride (M / g) (L / g)) (N ⌈/⌉ g) (decimate g h) x q

/-- Each output is the corresponding sample of the original high-rate converter. -/
theorem eval_resample {L : ℕ} [NeZero L] (M N : ℕ) (h x : ℤ → ℂ) (q : ℤ)
    (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (resample L M N h x q).eval ArithQuery.honest =
      List.Vector.ofFn fun j : Fin (L / M.gcd L) =>
        decimate M (h ⋆ᵣ₊ expand L x) (q * ↑(L / M.gcd L) + j.val) := by
  let := reduced_ne M L
  have hg := Nat.gcd_pos_of_pos_right M (NeZero.pos L)
  have he := eval_common hg.ne' (stride_spec (Nat.coprime_div_gcd_div_gcd hg)) N h x q hf
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left M L),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right M L)] at he
  exact he

/-- One multiplication per surviving tap and one fewer addition per nonempty phase.
Natural subtraction handles short filters, including zero taps. -/
theorem cost_resample {L : ℕ} [NeZero L] (M N : ℕ) (h x : ℤ → ℂ) (q : ℤ)
    (o : {ι : Type} → ArithQuery ℂ ι → ι) (a b : ℕ) :
    (resample L M N h x q).cost o (ArithQuery.weight a b) =
      let g := M.gcd L
      let T := N ⌈/⌉ g
      T * b + (T - L / g) * a := by
  let := reduced_ne M L
  exact cost_runPhases _ _ _ _ _ _ _ _

/-- A dense implementation computes M times as many outputs. Selecting every Mth
entry gives exactly the same block. The polyphase cost is no larger for all weights. -/
theorem compare_resample {L M : ℕ} [NeZero L] [NeZero M] (N : ℕ) (h x : ℤ → ℂ) (q : ℤ)
    (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0)
    (o : {ι : Type} → ArithQuery ℂ ι → ι) (a b : ℕ) :
    let R := L / M.gcd L
    let full := dense (M * R) N h (expand L x) q
    let fast := resample L M N h x q
    (∀ j : Fin R, (full.eval ArithQuery.honest).get
      ⟨M * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos M)⟩ =
      (fast.eval ArithQuery.honest).get j) ∧
    fast.cost o (ArithQuery.weight a b) ≤ full.cost o (ArithQuery.weight a b) := by
  dsimp only
  rw [eval_dense _ _ _ _ _ hf, eval_resample _ _ _ _ _ hf, cost_resample, cost_dense]
  constructor
  · intro j
    rw [List.Vector.get_ofFn, List.Vector.get_ofFn, decimate]
    push_cast
    ring_nf
  let := reduced_ne M L
  have hg := Nat.gcd_pos_of_pos_right M (NeZero.pos L)
  have hr := NeZero.pos (L / M.gcd L)
  have ht : N ⌈/⌉ M.gcd L ≤ N := by
    exact (ceilDiv_le_iff_le_mul hg).mpr (Nat.le_mul_of_pos_left N hg)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos M) hr))
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ (by omega))

end Cslib.Query.Polyphase
