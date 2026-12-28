/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT

/-!
# Pseudouniform Functions and Equivalence with Pseudorandom Generators

A length-preserving polynomial-time computable function `g` is *pseudouniform* if its output on a
uniform `n`-bit seed is computationally indistinguishable from the uniform distribution on `n`-bit
strings.

This module establishes the equivalence between pseudouniform one-way functions and pseudorandom
generators in the uniform Turing-machine model:
* Combining a pseudouniform one-way function with the Goldreich–Levin hard-core predicate yields a
  pseudorandom generator stretching `n` bits to `n + 1` bits (`prg_of_pseudouniform_oneWay`).
* Truncating any pseudorandom generator to its first `n` output bits yields a function that is both
  pseudouniform and one-way (`truncation_pseudouniform_and_oneWay`).

## Main definitions

* `Cslib.Crypto.Pseudouniform`: length-preserving polynomial-time function
  whose output ensemble is computationally indistinguishable from uniform.
* `Cslib.Crypto.padDistinguisher`: Goldreich–Levin padding distinguisher for `hardCoreIdeal`.
* `Cslib.Crypto.truncPRG`: truncation of a bitstring function to the length
  of its input seed.
* `Cslib.Crypto.truncPrefixDistinguisher`: prefix-slicing distinguisher lifting `truncPRG` tests.

## Main results

* `Cslib.Crypto.isPPT_padDistinguisher`,
  `Cslib.Crypto.advantage_hardCoreIdeal_padded_eq`: PPT preservation and exact concrete
  advantage identity between `hardCoreIdeal (paddedFunction g)` and uniform strings.
* `Cslib.Crypto.prg_of_pseudouniform_oneWay`: every pseudouniform one-way
  function yields a pseudorandom generator via the Goldreich–Levin construction.
* `Cslib.Crypto.isPPT_truncPrefixDistinguisher`,
  `Cslib.Crypto.advantage_prg_truncPRG_eq`: PPT preservation and exact advantage preservation
  for `truncPRG`.
* `Cslib.Crypto.truncation_pseudouniform_and_oneWay`: truncating a
  pseudorandom generator to its input length produces a pseudouniform one-way function.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- A length-preserving polynomial-time computable function `g : List Bool → List Bool` is
pseudouniform if its output on a uniform `n`-bit seed is computationally indistinguishable from
the uniform distribution on `n`-bit strings.

This definition is novel to this library as a standalone named assumption: it isolates the
zero-stretch case (`|g(v)| = |v|`) of a standard pseudorandom generator. It is strictly weaker
than `PseudorandomGenerator` and does not imply `OneWay` (indeed, `id` and every
`OneWayPermutation` are unconditionally `Pseudouniform`, as is truncating any PRG via
`truncation_pseudouniform_and_oneWay`). Conjoined with `OneWay`, it yields a one-bit-stretch PRG
via the Goldreich–Levin hard-core bit (`prg_of_pseudouniform_oneWay`), so the notion is plausible
whenever one-way permutations or pseudorandom generators exist. -/
structure Pseudouniform (g : List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time computability. -/
  polyTime : ComputableInPolyTime g encBits encBits
  /-- Length preservation `|g(v)| = |v|`. -/
  length_eq : ∀ v : List Bool, (g v).length = v.length
  /-- Computational indistinguishability from uniform. -/
  secure : ComputationallyIndistinguishable (generatorEnsemble g) BitString.uniformList

/-- Auxiliary distinguisher for the Goldreich–Levin reduction: given `u` of length `k`, samples `z`
of length `k + spare` and a fair bit `b`, and runs `adversary` on `u ++ z ++ [b]`. -/
noncomputable def padDistinguisher (adversary : Distinguisher) (spare : ℕ) :
    Distinguisher :=
  fun k u => do
    let z ← BitString.sampleList (k + spare)
    let b ← BitString.sampleList 1
    adversary (2 * k + spare) (u ++ z ++ b)

/-- `padDistinguisher` preserves uniform strict PPT admissibility. -/
@[program_certificate]
theorem isPPT_padDistinguisher {adversary : Distinguisher}
    (ha : IsPPT encBool adversary) (spare : ℕ) :
    IsPPT encBool (padDistinguisher adversary spare) := by
  unfold padDistinguisher
  ppt

private theorem eval_distinguishing_padDistinguisher (g : List Bool → List Bool)
    (adversary : Distinguisher) (k spare : ℕ) (hspare : spare ≤ 1) :
    distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) (2 * k + spare))
        (adversary (2 * k + spare)) =
      distinguishingGame (generatorEnsemble g k) (padDistinguisher adversary spare k) ∧
    distinguishingGame (BitString.uniformList (2 * k + spare + 1))
        (adversary (2 * k + spare)) =
      distinguishingGame (BitString.uniformList k) (padDistinguisher adversary spare k) := by
  have hdiv : (2 * k + spare) / 2 = k := by omega
  have hsub : 2 * k + spare - k = k + spare := by omega
  have hbit : (BitString.uniformList 1) = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
    simp only [BitString.uniformList_succ, BitString.uniformList_zero, PMF.map, rhl_inline]
  constructor
  · simp only [distinguishingGame_eq_bind, hardCoreIdeal, generatorEnsemble, padDistinguisher,
      BitString.eval_sampleList, hbit, show 2 * k + spare = k + (k + spare) by omega,
      BitString.uniformList_add k (k + spare), rhl_inline]
    refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    refine PMF.bind_congr_on_support _ _ _ fun z hz => ?_
    have hvl := BitString.length_of_mem_support_uniformList hv
    have hzl := BitString.length_of_mem_support_uniformList hz
    have hpad : GoldreichLevin.paddedFunction g (v ++ z) = g v ++ z := by
      simp only [GoldreichLevin.paddedFunction, List.length_append, hvl, hzl]
      rw [show (k + (k + spare)) / 2 = k by omega, List.take_left' hvl, List.drop_left' hvl]
    simp only [hpad]
  · simp only [distinguishingGame_eq_bind, padDistinguisher, BitString.eval_sampleList, hbit,
      BitString.uniformList_snoc, show 2 * k + spare = k + (k + spare) by omega,
      BitString.uniformList_add k (k + spare), rhl_inline]

/-- Exact concrete advantage identity between the Goldreich–Levin `hardCoreIdeal` hybrid and
`BitString.uniformList (n + 1)` at length `n`, equating the distinguishing advantage of
`adversary n` to that of `padDistinguisher adversary (n % 2)` at `(n / 2)`. -/
theorem advantage_hardCoreIdeal_padded_eq (g : List Bool → List Bool)
    (adversary : Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) n) (adversary n))
        (distinguishingGame (BitString.uniformList (n + 1)) (adversary n)) =
      Game.advantage
        (distinguishingGame (generatorEnsemble g (n / 2))
          (padDistinguisher adversary (n % 2) (n / 2)))
        (distinguishingGame (BitString.uniformList (n / 2))
          (padDistinguisher adversary (n % 2) (n / 2))) := by
  obtain ⟨heqR, heqI⟩ :=
    eval_distinguishing_padDistinguisher g adversary (n / 2) (n % 2) (by omega)
  have hn : 2 * (n / 2) + n % 2 = n := by omega
  rw [hn] at heqR heqI
  rw [heqR, heqI]

/-- Intermediate step for Goldreich–Levin PRG construction: if `g` is both pseudouniform and a
one-way function, then `h(v, z) = (g(v), z, ⊕_i v_i z_i)` (`GoldreichLevin.generator g`) is a
pseudorandom generator with one-bit stretch. -/
theorem prg_of_pseudouniform_oneWay {g : List Bool → List Bool}
    (hPU : Pseudouniform g) (hOW : OneWay g) :
    PseudorandomGenerator (GoldreichLevin.generator g) (fun n => n + 1) := by
  have hHC : HardCore (GoldreichLevin.paddedFunction g) GoldreichLevin.paddedPredicate :=
    GoldreichLevin.padded_hardCore hOW
  have h1 : ComputationallyIndistinguishable
      (generatorEnsemble (GoldreichLevin.generator g))
      (hardCoreIdeal (GoldreichLevin.paddedFunction g)) := hHC.indistinguishable
  have h2 : ComputationallyIndistinguishable
      (hardCoreIdeal (GoldreichLevin.paddedFunction g))
      (fun n => BitString.uniformList (n + 1)) := by
    intro adversary ha
    let f (s k : ℕ) := Game.advantage
      (distinguishingGame (generatorEnsemble g k) (padDistinguisher adversary s k))
      (distinguishingGame (BitString.uniformList k) (padDistinguisher adversary s k))
    have hneg0 : Negligible (f 0) := hPU.secure _ (isPPT_padDistinguisher ha 0)
    have hneg1 : Negligible (f 1) := hPU.secure _ (isPPT_padDistinguisher ha 1)
    negligible using fun n => (advantage_hardCoreIdeal_padded_eq g adversary n).trans_le <|
      (Nat.mod_two_eq_zero_or_one n).elim
        (fun h => (congrArg (f · _) h).trans_le (le_add_of_nonneg_right zero_le))
        (fun h => (congrArg (f · _) h).trans_le (le_add_of_nonneg_left zero_le))
  have hpoly : ComputableInPolyTime (GoldreichLevin.generator g) encBits encBits := by
    unfold GoldreichLevin.generator
    have h1 := GoldreichLevin.polyTime_paddedFunction hPU.polyTime
    have h2 := GoldreichLevin.polyTime_paddedPredicate
    have h3 : ComputableInPolyTime (fun seed => [GoldreichLevin.paddedPredicate seed])
        encBits encBits :=
      ComputableInPolyTime.bitsCons h2 (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.bitsAppend h1 h3
  have hlen : ∀ seed, (GoldreichLevin.generator g seed).length = seed.length + 1 := by
    intro seed
    simp [GoldreichLevin.generator, GoldreichLevin.paddedFunction_length hPU.length_eq]
  exact PseudorandomGenerator.of_indistinguishable hpoly hlen Nat.lt_succ_self (h1.trans h2)

/-- Truncation of a bitstring function `g` to the first `|v|` bits of its output. -/
@[expose] def truncPRG (g : List Bool → List Bool) (v : List Bool) : List Bool :=
  (g v).take v.length

/-- Length preservation of `truncPRG` for an expanding generator. -/
theorem truncPRG_length {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ v, (g v).length = length v.length) (hstretch : ∀ n, n < length n)
    (v : List Bool) :
    (truncPRG g v).length = v.length := by
  simp only [truncPRG, List.length_take, hlen]
  exact Nat.min_eq_left (Nat.le_of_lt (hstretch v.length))

/-- Truncation is polynomial-time computable whenever `g` is. -/
theorem polyTime_truncPRG {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (truncPRG g) encBits encBits := by
  unfold truncPRG
  exact hg.bitsTakeWithInput ComputableInPolyTime.length_bits

/-- Distinguisher lifting a `truncPRG` test to the full generator by reading only the first `n`
bits of the challenge word. -/
def truncPrefixDistinguisher (adversary : Distinguisher) : Distinguisher :=
  fun n word => adversary n (word.take n)

/-- Slicing the `n`-bit prefix preserves uniform strict PPT admissibility. -/
@[program_certificate]
theorem isPPT_truncPrefixDistinguisher {adversary : Distinguisher}
    (ha : IsPPT encBool adversary) :
    IsPPT encBool (truncPrefixDistinguisher adversary) := by
  unfold truncPrefixDistinguisher
  ppt

/-- A distinguisher that reads only the first `k ≤ length n` bits of its word plays the ideal game
on a uniform `k`-bit word. -/
private theorem eval_prgIdealGame_of_take {length : ℕ → ℕ} {adversary : Distinguisher}
    {n k : ℕ} (hk : k ≤ length n) (hread : ∀ w, adversary n (w.take k) = adversary n w) :
    ProbComp.eval (prgIdealGame length adversary n) =
      (BitString.uniformList k).bind fun w => ProbComp.eval (adversary n w) := by
  simp only [eval_prgIdealGame, distinguishingGame_eq_bind, ← BitString.uniformList_take hk,
    rhl_inline, hread]

/-- Running `adversary` in the real game of `truncPRG g` has the exact same law as running
`truncPrefixDistinguisher adversary` in the real game of `g`. -/
private theorem eval_prgRealGame_truncPRG (g : List Bool → List Bool) (adversary : Distinguisher)
    (n : ℕ) :
    ProbComp.eval (prgRealGame (truncPRG g) adversary n) =
      ProbComp.eval (prgRealGame g (truncPrefixDistinguisher adversary) n) := by
  simp only [prgRealGame, truncPrefixDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  rw [truncPRG, BitString.length_of_mem_support_uniformList hv]

/-- Whenever `n ≤ length n`, running `adversary` on uniform `n`-bit words has the same law as
running `truncPrefixDistinguisher adversary` on uniform `length n`-bit words. -/
private theorem eval_prgIdealGame_id_truncPrefix (length : ℕ → ℕ) (adversary : Distinguisher)
    {n : ℕ} (hle : n ≤ length n) :
    ProbComp.eval (prgIdealGame id adversary n) =
      ProbComp.eval (prgIdealGame length (truncPrefixDistinguisher adversary) n) := by
  rw [eval_prgIdealGame_of_take hle fun w => by simp [truncPrefixDistinguisher, List.take_take],
    eval_prgIdealGame, distinguishingGame_eq_bind, id_eq, PMF.monad_bind_eq_bind]
  refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
  rw [truncPrefixDistinguisher,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hw).le]

/-- Concrete distinguishing advantage is preserved identically (factor `1`, error `0`) when moving
between `(truncPRG g, id)` and `(g, length)` via `truncPrefixDistinguisher`. -/
theorem advantage_prg_truncPRG_eq (g : List Bool → List Bool) (length : ℕ → ℕ)
    (adversary : Distinguisher) {n : ℕ} (hle : n ≤ length n) :
    Game.advantage (ProbComp.eval (prgRealGame (truncPRG g) adversary n))
        (ProbComp.eval (prgIdealGame id adversary n)) =
      Game.advantage (ProbComp.eval (prgRealGame g (truncPrefixDistinguisher adversary) n))
        (ProbComp.eval (prgIdealGame length (truncPrefixDistinguisher adversary) n)) := by
  rw [eval_prgRealGame_truncPRG, eval_prgIdealGame_id_truncPrefix length adversary hle]

/-- First distinguisher for the truncation one-wayness proof: runs inverter `A` on the first `n`
bits and checks whether `truncPRG g` maps the candidate back to those `n` bits. -/
private noncomputable def truncDistinguisher1 (g : List Bool → List Bool)
    (A : Inverter) : Distinguisher :=
  fun n w => do
    let cand ← A n (w.take n)
    return truncPRG g cand == w.take n

/-- Second distinguisher for the truncation one-wayness proof: runs inverter `A` on the first `n`
bits and checks whether the candidate has length `n` and matches the first `n + 1` bits of `w`.
-/
private noncomputable def truncDistinguisher2 (g : List Bool → List Bool)
    (A : Inverter) : Distinguisher :=
  fun n w => do
    let cand ← A n (w.take n)
    return decide (cand.length = n) && ((g cand).take (n + 1) == w.take (n + 1))

@[program_certificate]
private theorem isPPT_truncDistinguisher1 {g : List Bool → List Bool} {A : Inverter}
    (hg : ComputableInPolyTime g encBits encBits) (hA : IsPPT encBits A) :
    IsPPT encBool (truncDistinguisher1 g A) := by
  have htr : ComputableInPolyTime (truncPRG g) encBits encBits := polyTime_truncPRG hg
  unfold truncDistinguisher1
  ppt

@[program_certificate]
private theorem isPPT_truncDistinguisher2 {g : List Bool → List Bool} {A : Inverter}
    (hg : ComputableInPolyTime g encBits encBits) (hA : IsPPT encBits A) :
    IsPPT encBool (truncDistinguisher2 g A) := by
  unfold truncDistinguisher2
  ppt

/-- Exact probability bound linking `inversionGame (truncPRG g) A n` with the two distinguishers
`truncDistinguisher1` and `truncDistinguisher2`: `invProb ≤ adv(D₁) + 2 · adv(D₂)`. -/
private theorem invProb_le_adv_truncDistinguishers {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ v, (g v).length = length v.length)
    (hstretch : ∀ n, n < length n) (A : Inverter) (n : ℕ) :
    (Game.succProbability (ProbComp.eval (inversionGame (truncPRG g) A n)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (prgRealGame g (truncDistinguisher1 g A) n))
        (ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n)) : ℝ) +
      2 * (Game.advantage (ProbComp.eval (prgRealGame g (truncDistinguisher2 g A) n))
        (ProbComp.eval (prgIdealGame length (truncDistinguisher2 g A) n)) : ℝ) := by
  -- On a real word `D₁` is exactly the inversion game.
  have hr1 : ProbComp.eval (prgRealGame g (truncDistinguisher1 g A) n) =
      ProbComp.eval (inversionGame (truncPRG g) A n) := by
    simp only [prgRealGame, inversionGame, inversionExperiment, truncDistinguisher1,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    simp [truncPRG, BitString.length_of_mem_support_uniformList hv]
  -- On a uniform word `D₁` asks `A` to invert a uniform `n`-bit word.
  have hi1 : ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n) =
      (BitString.uniformList n).bind fun y =>
        (ProbComp.eval (A n y)).map fun cand => truncPRG g cand == y := by
    rw [eval_prgIdealGame_of_take (hstretch n).le fun w => by
      simp [truncDistinguisher1, List.take_take]]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    simp [truncDistinguisher1, PMF.map,
      List.take_of_length_le (BitString.length_of_mem_support_uniformList hy).le]
  -- On a uniform word `D₂` additionally guesses the next output bit by a fair coin.
  have hi2 : ProbComp.eval (prgIdealGame length (truncDistinguisher2 g A) n) =
      (ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n)).bind fun c =>
        (PMF.uniformOfFintype Bool).map (c && ·) := by
    rw [eval_prgIdealGame_of_take (hstretch n) fun w => by
      simp [truncDistinguisher2, List.take_take], hi1, BitString.uniformList_snoc,
      PMF.bind_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hy := BitString.length_of_mem_support_uniformList hy
    simp only [truncDistinguisher2, List.take_left' hy, rhl_inline,
      List.take_of_length_le (show (y ++ [_]).length ≤ n + 1 by simp [hy])]
    rhl_swap left cand to_front
    refine congrArg _ (funext fun cand => ?_)
    -- `D₂` accepts iff `A` inverted `y` and the coin matches the next output bit of `cand`.
    have hbit (b : Bool) : (decide (cand.length = n) && (List.take (n + 1) (g cand) == y ++ [b])) =
        (truncPRG g cand == y && ((g cand).getD n false == b)) := by
      by_cases hc : cand.length = n
      · have hlt : n < (g cand).length := by rw [hlen, hc]; exact hstretch n
        simp only [hc, decide_true, Bool.true_and, truncPRG, List.take_add_one,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.toList_some,
          Option.getD_some, List.concat_beq_concat]
      · have hne : truncPRG g cand ≠ y := fun h =>
          hc (by rw [← truncPRG_length hlen hstretch cand, h, hy])
        simp [hc, hne]
    simp only [hbit, ← PMF.bind_pure_comp]
    exact PMF.uniformOfFintype_bind_bijective
      (Function.Involutive.bijective fun b => by cases (g cand).getD n false <;> cases b <;> rfl)
      fun b => rfl
  -- `D₂` accepts a real word whenever `A` returns its seed, which happens at least as often as
  -- `A` inverts a uniform word.
  have hi1_le : ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n) true ≤
      ProbComp.eval (prgRealGame g (truncDistinguisher2 g A) n) true := by
    simp only [hi1, prgRealGame, truncDistinguisher2, BitString.eval_sampleList, rhl_inline]
    calc ((BitString.uniformList n).bind fun y =>
          (ProbComp.eval (A n y)).map fun cand => truncPRG g cand == y) true
        = ∑' v, BitString.uniformList n v * ProbComp.eval (A n (truncPRG g v)) v := by
          simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun v => ?_
          rw [tsum_eq_single (truncPRG g v) fun y hy => by simp [Ne.symm hy]]
          simp [BitString.uniformList_apply, truncPRG_length hlen hstretch]
      _ ≤ _ := by
          rw [PMF.bind_apply]
          refine tsum_le_tsum fun v => ?_
          by_cases hv : v.length = n
          · gcongr
            rw [PMF.bind_apply]
            refine le_trans ?_ (le_tsum _ v)
            simp [truncPRG, hv]
          · simp [BitString.uniformList_apply, hv]
  have hhalf : ProbComp.eval (prgIdealGame length (truncDistinguisher2 g A) n) true =
      ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n) true / 2 := by
    rw [hi2]
    simp [PMF.bind_apply, PMF.uniformOfFintype_apply, div_eq_mul_inv]
  rw [Game.coe_advantage, Game.coe_advantage]
  simp only [Game.coe_succProbability, hr1, hhalf, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine le_trans ?_
    (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two))
  linarith [ENNReal.toReal_mono (PMF.apply_ne_top _ _) hi1_le]

/-- If `g` is a pseudorandom generator with seed length `n` and output length `length n > n`, then
its truncation `truncPRG g` to the first `n` output bits is both pseudouniform and one-way. -/
theorem truncation_pseudouniform_and_oneWay {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hPRG : PseudorandomGenerator g length) :
    Pseudouniform (truncPRG g) ∧ OneWay (truncPRG g) := by
  have hpoly : ComputableInPolyTime (truncPRG g) encBits encBits :=
    polyTime_truncPRG hPRG.polyTime
  have hlen : ∀ v, (truncPRG g v).length = v.length :=
    truncPRG_length hPRG.length_eq hPRG.stretch
  have hPU : Pseudouniform (truncPRG g) := by
    refine ⟨hpoly, hlen, fun D hD => ?_⟩
    have h := hPRG.indistinguishable (truncPrefixDistinguisher D)
      (isPPT_truncPrefixDistinguisher hD)
    refine negligible_of_le h fun n => ?_
    have heq := advantage_prg_truncPRG_eq g length D (Nat.le_of_lt (hPRG.stretch n))
    simp only [eval_prgRealGame, eval_prgIdealGame, id_eq] at heq ⊢
    exact heq.le
  have hOW : OneWay (truncPRG g) := by
    refine OneWay.of_inversion_negligible hpoly fun A hA => ?_
    have hneg (D : Distinguisher) (hD : IsPPT encBool D) : Negligible fun n =>
        Game.advantage (ProbComp.eval (prgRealGame g D n))
          (ProbComp.eval (prgIdealGame length D n)) := by
      simpa only [eval_prgRealGame, eval_prgIdealGame] using hPRG.indistinguishable D hD
    have hneg2 := hneg _ (isPPT_truncDistinguisher2 hPRG.polyTime hA)
    have _ := hneg _ (isPPT_truncDistinguisher1 hPRG.polyTime hA)
    negligible using fun n => invProb_le_adv_truncDistinguishers hPRG.length_eq hPRG.stretch A n
  exact ⟨hPU, hOW⟩

end Cslib.Crypto

end
