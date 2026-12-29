/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomain
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.ProgrammablePRF.BallLeaves
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Programming correctness of the small-domain programmable PRF (Theorem 5.1)

The correctness part of Theorem 5.1 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] for
Figure 2 on GGM (`Cslib.Crypto.GGM.smallDomainPRF`): when the number of balls
`m = 2 ^ ballBits λ` is polynomially bounded and `ω(n · log λ)` for `n = 2 ^ binBits λ` bins (so
that `n ≤ m` for all large `λ`, and `n` is polynomially bounded too), programming succeeds except
with negligible probability, and a programmed key evaluates to the programmed value at the
programmed point and agrees with the master key elsewhere.

## Main results

* `Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_programmingCorrect`: programming
  correctness, one component of Theorem 5.1.

## Proof

When the rejection sampler returns a ball of the target bin, the programmed key is correct at
every point. Programming therefore fails only if the bin of `x` or the special bin is empty, or
if the sampler fails, which has probability at most `2 ^ -λ`. Whether a fixed bin is empty is an
efficient statistic of the GGM leaves of the balls, averaged over the uniform offset. By the PRF
hop (`indistinguishable_ballLeaves`) its probability is within a negligible advantage of the
probability for uniform leaves, `((n - 1) / n) ^ m ≤ 2 ^ -⌊m / n⌋`, which is negligible when
`m = ω(n · log λ)`. The finitely many `λ` with `binBits λ > λ` or `ballBits λ > λ` are absorbed
into the negligible bound.

## Deviations from Appendix B.1

* **Two bins instead of all.** The paper bounds the probability that some bin is empty with a
  Chernoff bound. Programming at `x` needs only bin `x` and the special bin, so the proof bounds
  these two by the exact miss probability `((n - 1) / n) ^ m` of each.
* **Sampler failure.** Programming also fails when the `λ`-trial rejection sampler of
  `punctureInBin` fails (a deviation of `smallDomainPRF`), which adds at most `2 ^ -λ`.
* **The growth condition.** `m = ω(n · log λ)` is stated with the binary logarithm rounded down
  (`Nat.log 2`), which is equivalent.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1,
  Theorem 5.1; Appendix B.1, proof of Theorem 5.1 (correctness).
-/

public section

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString
open scoped NNReal ENNReal

variable (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)

/-! ### Deterministic correctness after a successful puncture -/

private theorem nodup_allWords (k : ℕ) : (allWords k).Nodup :=
  List.Nodup.map_on (fun a _ b _ h => by simpa using congrArg binaryValue h) List.nodup_range

/-- Dropping one element `r` of a duplicate-free list from a filter lowers its length by one
exactly when `r` passes the filter. -/
private theorem length_filter_ne_add {α : Type*} [DecidableEq α] (p : α → Bool) (r : α) :
    ∀ {l : List α}, l.Nodup → r ∈ l →
      (l.filter fun b => !decide (b = r) && p b).length + (if p r then 1 else 0) =
        (l.filter p).length
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, hnd, hr => by
    rw [List.nodup_cons] at hnd
    by_cases har : a = r
    · subst har
      have hl : (l.filter fun b => !decide (b = a) && p b) = l.filter p :=
        List.filter_congr fun b hb => by
          simp only [ne_of_mem_of_not_mem hb hnd.1, decide_false, Bool.not_false, Bool.true_and]
      cases hpa : p a <;> simp [hpa, hl]
    · have ih := length_filter_ne_add p r hnd.2 ((List.mem_cons.1 hr).resolve_left (Ne.symm har))
      have hfa : (!decide (a = r) && p a) = p a := by simp [har]
      simp only [List.filter_cons, hfa]
      split
      · simp only [List.length_cons]
        omega
      · omega

/-- Puncturing the GGM key at a ball `r` flips the parity of the load of `r`'s bin and keeps every
other bin's parity. -/
private theorem puncturedParity_ggmPunctureWord (n : ℕ) (key offset : List Bool) {r : List Bool}
    (hr : r ∈ allWords (ballBits n)) (target : ℕ) :
    puncturedParity generator binBits ballBits n (ggmPunctureWord generator key (padTo n r))
        offset target =
      (binParity generator binBits ballBits n key offset target ^^
        decide (shiftBin (binBits n) (leafBin (binBits n) (eval generator key (padTo n r)))
          offset = target)) := by
  set p : List Bool → Bool := fun ball => decide
    (shiftBin (binBits n) (leafBin (binBits n) (eval generator key (padTo n ball))) offset =
      target) with hp
  have hcount := length_filter_ne_add p r (nodup_allWords (ballBits n)) hr
  have hparity : ∀ F : List Bool → Bool,
      (∀ ball ∈ allWords (ballBits n), F ball = (!decide (ball = r) && p ball)) →
        (((allWords (ballBits n)).filter F).length % 2 == 1) =
          ((((allWords (ballBits n)).filter p).length % 2 == 1) ^^ p r) := by
    intro F hF
    rw [List.filter_congr hF, ← hcount]
    generalize ((allWords (ballBits n)).filter fun b => !decide (b = r) && p b).length = A
    cases p r <;> rcases Nat.mod_two_eq_zero_or_one A with h | h <;> simp [h, Nat.add_mod]
  unfold puncturedParity binParity ballsInBin
  apply hparity
  intro ball hball
  by_cases hbr : ball = r
  · subst hbr
    have hnone : ggmEvalPuncWord generator (ggmPunctureWord generator key (padTo n ball))
        (padTo n ball) = none := by
      simpa using ggmEvalPuncWord_puncturedPoint generator
        (ggmPunctureWord generator key (padTo n ball))
    simp only [hnone]
    simp
  · have hlen : (padTo n ball).length = (padTo n r).length := by
      simp only [padTo, List.length_append, List.length_replicate, length_of_mem_allWords hball,
        length_of_mem_allWords hr]
    have hne : padTo n ball ≠ padTo n r := fun h => hbr (padTo_injective_of_length_eq
      ((length_of_mem_allWords hball).trans (length_of_mem_allWords hr).symm) h)
    simp only [ggmEvalPuncWord_of_ne generator key hlen hne]
    simp [hbr, hp]

/-- A valid point has `binBits n` bits and is not all ones, so its bin is not the special bin. -/
private theorem length_and_ne_special_of_valid {n : ℕ} {x : List Bool}
    (hx : (smallDomainPRF generator binBits ballBits).valid n x = true) :
    x.length = binBits n ∧ binaryValue x ≠ specialBin (binBits n) := by
  simp only [smallDomainPRF, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hx
  refine ⟨hx.1, fun h => hx.2 (binaryValue_injective_of_length_eq (by simp [hx.1]) ?_)⟩
  have := binaryValue_replicate_true (binBits n)
  simp only [specialBin] at h
  omega

/-- When programming punctures the key at a ball `r` of the target bin, the programmed key
evaluates to `v` at `x` and agrees with the master key at every other valid point. -/
private theorem correct_of_mem_ballsInBin (n : ℕ) (msk : SmallDomainKey) {x v : List Bool}
    (hx : (smallDomainPRF generator binBits ballBits).valid n x = true) (hv : v.length = 1)
    {r : List Bool} (hr : r ∈ ballsInBin generator binBits ballBits n msk.puncturable msk.offset
      (if v = smallDomainEval generator binBits ballBits n msk x then specialBin (binBits n)
        else binaryValue x)) :
    smallDomainPEval generator binBits ballBits n
        ⟨ggmPunctureWord generator msk.puncturable (padTo n r), msk.padding, msk.offset⟩ x = v ∧
      ∀ x', (smallDomainPRF generator binBits ballBits).valid n x' = true → x' ≠ x →
        smallDomainPEval generator binBits ballBits n
          ⟨ggmPunctureWord generator msk.puncturable (padTo n r), msk.padding, msk.offset⟩ x' =
            smallDomainEval generator binBits ballBits n msk x' := by
  obtain ⟨hrw, hrbin⟩ := List.mem_filter.1 hr
  have hpeval (x' : List Bool) : smallDomainPEval generator binBits ballBits n
      ⟨ggmPunctureWord generator msk.puncturable (padTo n r), msk.padding, msk.offset⟩ x' =
        [(binParity generator binBits ballBits n msk.puncturable msk.offset (binaryValue x') ^^
          decide ((if v = smallDomainEval generator binBits ballBits n msk x then
            specialBin (binBits n) else binaryValue x) = binaryValue x')) ^^
          paddingBit generator n msk.padding x'] := by
    simp only [smallDomainPEval, puncturedParity_ggmPunctureWord generator binBits ballBits n
      _ _ hrw, of_decide_eq_true hrbin]
  obtain ⟨hxlen, hxspecial⟩ := length_and_ne_special_of_valid generator binBits ballBits hx
  have hother (x' : List Bool) (hx' : (smallDomainPRF generator binBits ballBits).valid n x' = true)
      (hne : x' ≠ x) : binaryValue x ≠ binaryValue x' := fun h => hne
    (binaryValue_injective_of_length_eq
      (by rw [hxlen, (length_and_ne_special_of_valid generator binBits ballBits hx').1]) h.symm)
  by_cases hveq : v = smallDomainEval generator binBits ballBits n msk x
  · refine ⟨?_, fun x' hx' _ => ?_⟩
    · rw [hpeval, ite_eq_left hveq, hveq]
      simp [smallDomainEval, Ne.symm hxspecial]
    · rw [hpeval, ite_eq_left hveq]
      simp [smallDomainEval,
        Ne.symm (length_and_ne_special_of_valid generator binBits ballBits hx').2]
  · refine ⟨?_, fun x' hx' hne => ?_⟩
    · rw [hpeval, ite_eq_right hveq]
      obtain ⟨b, rfl⟩ : ∃ b, v = [b] := by
        match v, hv with
        | [b], _ => exact ⟨b, rfl⟩
      simp only [smallDomainEval, List.cons.injEq, and_true] at hveq ⊢
      generalize binParity generator binBits ballBits n msk.puncturable msk.offset
        (binaryValue x) = parity at hveq ⊢
      generalize paddingBit generator n msk.padding x = pad at hveq ⊢
      cases b <;> cases parity <;> cases pad <;> simp_all
    · rw [hpeval, ite_eq_right hveq]
      simp [smallDomainEval, hother x' hx' hne]

/-! ### Programming fails only on an empty target bin or a failed sampler -/

/-- An image of an optional sample takes a value that no `some` outcome produces with at most the
probability of `none`. -/
private theorem map_apply_le_apply_none {α β : Type} (p : PMF (Option α)) (f : Option α → β)
    {b : β} (hf : ∀ a, f (some a) ≠ b) : p.map f b ≤ p none := by
  classical
  rw [PMF.map_apply]
  calc _ ≤ ∑' o : Option α, (if o = none then p o else 0) :=
        tsum_le_tsum fun o => by
          cases o with
          | none => split_ifs <;> simp_all
          | some a => simp [Ne.symm (hf a)]
    _ = p none := by simp

/-- A bind outputs `false` with probability at most the probabilities of two events of the first
sample plus `c`, when each continuation outputs `false` with probability at most the indicators of
the two events plus `c`. -/
private theorem bind_apply_le_add {α : Type} (p : PMF α) (f : α → PMF Bool) (A B : α → Bool)
    (c : ℝ≥0∞) (h : ∀ a, f a false ≤ (if A a then 1 else 0) + (if B a then 1 else 0) + c) :
    (p.bind f) false ≤ (p.map A) true + (p.map B) true + c := by
  have hmap (E : α → Bool) : (p.map E) true = p.bind (fun a => PMF.pure (!E a)) false := by
    rw [PMF.map_apply, PMF.bind_apply]
    exact tsum_congr fun a => by cases E a <;> simp
  rw [hmap A, hmap B]
  refine (PMF.bind_apply_le_add_const_on_support p false
    (g := fun a => PMF.pure (!A a && !B a)) fun a _ => ?_).trans
    (add_le_add (PMF.bind_apply_le_add_on_support p false fun a _ => ?_) le_rfl)
  · have h₁ := h a
    have h₂ : f a false ≤ 1 + c := (PMF.coe_le_one (f a) false).trans le_self_add
    revert h₁
    cases A a <;> cases B a <;> simp [h₂]
  · cases A a <;> cases B a <;> simp

/-- The probability that bin `target` is empty under a fresh master key. -/
private noncomputable def emptyProb (n target : ℕ) : ℝ≥0∞ :=
  ((ProbComp.eval ((smallDomainPRF generator binBits ballBits).gen n)).map fun msk =>
    decide (ballsInBin generator binBits ballBits n msk.puncturable msk.offset target = [])) true

/-- Programming correctness fails with probability at most the probabilities that the bin of `x`
or the special bin is empty, plus the failure probability `2⁻ⁿ` of the rejection sampler. -/
private theorem eval_correctnessGame_false_le (n : ℕ) {x v : List Bool}
    (hx : (smallDomainPRF generator binBits ballBits).valid n x = true) (hv : v.length = 1) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).correctnessGame n x v) false ≤
      emptyProb generator binBits ballBits n (binaryValue x) +
        emptyProb generator binBits ballBits n (specialBin (binBits n)) + (1 / 2) ^ n := by
  unfold ProgrammablePRF.correctnessGame emptyProb
  simp only [bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map]
  refine bind_apply_le_add _ _ _ _ _ fun msk => ?_
  by_cases hb : ballsInBin generator binBits ballBits n msk.puncturable msk.offset
      (if v = smallDomainEval generator binBits ballBits n msk x then specialBin (binBits n)
        else binaryValue x) = []
  · refine (PMF.coe_le_one _ _).trans ?_
    by_cases hveq : v = smallDomainEval generator binBits ballBits n msk x
    · rw [ite_eq_left hveq] at hb
      simp only [hb, decide_true, ↓reduceIte]
      exact le_add_right le_add_self
    · rw [ite_eq_right hveq] at hb
      simp only [hb, decide_true, ↓reduceIte]
      exact le_add_right (le_add_right le_rfl)
  · have hpos : NeZero (ballsInBin generator binBits ballBits n msk.puncturable msk.offset
        (if v = smallDomainEval generator binBits ballBits n msk x then specialBin (binBits n)
          else binaryValue x)).length := ⟨fun h => hb (List.length_eq_zero_iff.1 h)⟩
    simp only [smallDomainPRF, smallDomainProg, punctureInBin, hb, ↓reduceIte, bind_pure_comp,
      ProbComp.eval_map, PMF.map_comp]
    refine (map_apply_le_apply_none _ _ fun index => ?_).trans
      ((ProbComp.eval_sampleUniformFinTrials_none_le _ n).trans le_add_self)
    have h := correct_of_mem_ballsInBin generator binBits ballBits n msk hx hv
      (List.getElem_mem index.isLt)
    simp only [Function.comp_apply, Option.map_some, ne_eq, Bool.not_eq_false]
    classical
    exact decide_eq_true_iff.2 h

/-! ### The PRF hop: an empty bin is an efficient statistic of the GGM leaves -/

/-- The distinguisher of the PRF hop: sample a bin, as a word `bin` of `binBits n` bits, and
accept when none of the first `2 ^ statBallBits ballBits n` rows of `n` bits of the input begins
with `bin`. -/
private noncomputable def emptyBinTest : Distinguisher := fun n word => do
  let bin ← BitString.sampleList (binBits n)
  pure ((listRows (2 ^ statBallBits ballBits n) n word).all fun row =>
    !decide (row.take (binBits n) = bin))

/-- Shifting `ℓ` by `j` modulo `2 ^ b` gives `t` exactly when `ℓ` is `t - j` in `Fin (2 ^ b)`. -/
private theorem add_mod_eq_iff {b ℓ t : ℕ} (hℓ : ℓ < 2 ^ b) (ht : t < 2 ^ b) (j : Fin (2 ^ b)) :
    (ℓ + j) % 2 ^ b = t ↔ ℓ = ((⟨t, ht⟩ : Fin (2 ^ b)) - j : Fin (2 ^ b)) := by
  constructor
  · intro h
    have h' : (⟨ℓ, hℓ⟩ : Fin (2 ^ b)) + j = ⟨t, ht⟩ := Fin.ext (by rw [Fin.val_add]; exact h)
    rw [← eq_sub_iff_add_eq] at h'
    exact congrArg Fin.val h'
  · intro h
    have h' : (⟨ℓ, hℓ⟩ : Fin (2 ^ b)) = ⟨t, ht⟩ - j := Fin.ext h
    rw [eq_sub_iff_add_eq] at h'
    have := congrArg Fin.val h'
    rwa [Fin.val_add] at this

/-- A Boolean statistic of the value of a uniform word of `b` bits is a statistic of a uniform
number below `2 ^ b`. -/
private theorem uniformList_bind_binaryValue (b : ℕ) (P : ℕ → Bool) :
    ((uniformList b).bind fun s => PMF.pure (P (binaryValue s))) =
      (PMF.uniformOfFintype (Fin (2 ^ b))).bind fun j => PMF.pure (P j) := by
  simpa only [rhl_inline] using
    congrArg (PMF.bind · fun c => PMF.pure (P c)) (uniformList_binaryValue b)

/-- Whether no row of `n`-bit words starts with a uniform `b`-bit word is whether no row's bin
(`leafBin b`) is a uniform number below `2 ^ b`. -/
private theorem uniformList_bind_all_take {b n : ℕ} (hb : b ≤ n) (rows : List (List Bool))
    (hrows : ∀ row ∈ rows, row.length = n) :
    ((uniformList b).bind fun bin => PMF.pure (rows.all fun row => !decide (row.take b = bin))) =
      (PMF.uniformOfFintype (Fin (2 ^ b))).bind fun j => PMF.pure
        ((rows.map (leafBin b)).all fun y => !decide (y = j)) := by
  refine Eq.trans ?_ (uniformList_bind_binaryValue b fun c =>
    (rows.map (leafBin b)).all fun y => !decide (y = c))
  refine PMF.bind_congr_on_support _ _ _ fun bin hbin => ?_
  have hbinlen := length_of_mem_support_uniformList hbin
  rw [List.all_map, List.all_eq, List.all_eq]
  congr 1
  refine decide_eq_decide.2 (forall₂_congr fun row hrow => ?_)
  have hiff : row.take b = bin ↔ binaryValue (row.take b) = binaryValue bin :=
    ⟨fun h => congrArg binaryValue h, fun h => binaryValue_injective_of_length_eq
      (by simp [hrows row hrow, hb, hbinlen]) h⟩
  simp only [Function.comp_apply, leafBin, hiff, Bool.not_eq_true', decide_eq_false_iff_not]
  exact (@decide_eq_false_iff_not _ _).symm

/-- **Real side of the PRF hop.** For a generator with two full labels and from the point where
`binBits n ≤ n` and `ballBits n ≤ n`, bin `t` is empty under a fresh master key exactly with the
probability that `emptyBinTest` accepts the GGM leaves of the balls. -/
private theorem emptyProb_eq_real
    (hlength : ∀ seed, 2 * seed.length ≤ (generator seed).length) {n t : ℕ}
    (hbin : binBits n ≤ n) (hball : ballBits n ≤ n) (ht : t < 2 ^ binBits n) :
    emptyProb generator binBits ballBits n t =
      distinguishingGame (generatorEnsemble (ballLeaves generator ballBits) n)
        (emptyBinTest binBits ballBits n) true := by
  simp only [emptyProb, smallDomainPRF, distinguishingGame_eq_bind, generatorEnsemble,
    emptyBinTest, BitString.eval_sampleList, rhl_inline]
  congr 1
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hlen := length_of_mem_support_uniformList hkey
  subst hlen
  -- The padding key is unused; `change` also normalizes the decidability instance that mentions it.
  change ((uniformList key.length).bind fun _ => (uniformList (binBits key.length)).bind fun s =>
    PMF.pure (decide (ballsInBin generator binBits ballBits key.length key s t = []))) = _
  rw [PMF.bind_const, show statBallBits ballBits key.length =
    ballBits key.length from min_eq_left hball,
    listRows_ballLeaves_of_length generator ballBits hlength key hball]
  -- The bin of ball `w` before the offset, and the uniform offset as a number `j`.
  set ℓ : List Bool → ℕ := fun w =>
    leafBin (binBits key.length) (eval generator key (padTo key.length w)) with hℓ
  calc _ = (uniformList (binBits key.length)).bind fun s => PMF.pure (decide
        (∀ w ∈ allWords (ballBits key.length),
          ¬(ℓ w + binaryValue s) % 2 ^ binBits key.length = t)) := by
        congr 1
        funext s
        congr 1
        simp only [ballsInBin, shiftBin, List.filter_eq_nil_iff, hℓ]
        exact decide_eq_decide.2 (forall₂_congr fun _ _ => not_congr decide_eq_true_iff)
    _ = (PMF.uniformOfFintype (Fin (2 ^ binBits key.length))).bind fun j => PMF.pure (decide
        (∀ w ∈ allWords (ballBits key.length),
          ¬(ℓ w + j) % 2 ^ binBits key.length = t)) :=
        uniformList_bind_binaryValue _ fun c => decide (∀ w ∈ allWords (ballBits key.length),
          ¬(ℓ w + c) % 2 ^ binBits key.length = t)
    _ = (PMF.uniformOfFintype (Fin (2 ^ binBits key.length))).bind fun j => PMF.pure (decide
        (∀ w ∈ allWords (ballBits key.length),
          ℓ w ≠ (Equiv.subLeft (⟨t, ht⟩ : Fin (2 ^ binBits key.length)) j : ℕ))) := by
        congr 1
        funext j
        congr 1
        exact decide_eq_decide.2 (forall₂_congr fun w _ =>
          not_congr (add_mod_eq_iff (leafBin_lt _ _) ht j))
    _ = (PMF.uniformOfFintype (Fin (2 ^ binBits key.length))).bind fun j => PMF.pure (decide
        (∀ w ∈ allWords (ballBits key.length), ℓ w ≠ j)) := by
        exact Probability.PMF.uniformOfFintype_bind_equiv
          (Equiv.subLeft (⟨t, ht⟩ : Fin (2 ^ binBits key.length)))
          fun j => PMF.pure (decide (∀ w ∈ allWords (ballBits key.length), ℓ w ≠ j))
    _ = _ := by
        rw [uniformList_bind_all_take hbin _ (by simp [length_eval hlength])]
        simp [List.all_eq, hℓ]

/-- The probability `((N - 1) / N) ^ M` that a uniform function from `M = 2 ^ ballBits n` balls to
`N = 2 ^ binBits n` bins misses a given bin. -/
private noncomputable def missProb (n : ℕ) : ℝ≥0 :=
  (((2 ^ binBits n - 1) ^ 2 ^ ballBits n : ℕ) : ℝ≥0) / ((2 ^ binBits n) ^ 2 ^ ballBits n : ℕ)

/-- **Ideal side of the PRF hop.** From the point where `binBits n ≤ n` and `ballBits n ≤ n`,
`emptyBinTest` accepts a uniform word with probability `missProb`. -/
private theorem ideal_eq {n : ℕ} (hbin : binBits n ≤ n) (hball : ballBits n ≤ n) :
    distinguishingGame (uniformList (2 ^ statBallBits ballBits n * n))
      (emptyBinTest binBits ballBits n) true = missProb binBits ballBits n := by
  simp only [distinguishingGame_eq_bind, emptyBinTest, BitString.eval_sampleList,
    show statBallBits ballBits n = ballBits n from min_eq_left hball, rhl_inline]
  -- Read each row's bin, and the sampled bin as a number.
  simp only [fun w => uniformList_bind_all_take hbin (listRows (2 ^ ballBits n) n w)
    fun _ => length_of_mem_listRows]
  -- The bins of a uniform word are a uniform function from balls to bins.
  have hbins := congrArg (PMF.bind · fun L => (PMF.uniformOfFintype (Fin (2 ^ binBits n))).bind
    fun j => PMF.pure (L.all fun y => !decide (y = j)))
    (uniformList_map_listRows_leafBin (a := ballBits n) hbin)
  simp only [rhl_inline] at hbins
  rw [hbins]
  rhl_swap left j to_front
  refine Probability.PMF.bind_apply_of_forall _ fun j => ?_
  change ((PMF.uniformOfFintype (Fin (2 ^ ballBits n) → Fin (2 ^ binBits n))).map fun F =>
    (List.ofFn fun i => (F i : ℕ)).all fun y => !decide (y = j)) true = _
  have hiff (F : Fin (2 ^ ballBits n) → Fin (2 ^ binBits n)) :
      ((List.ofFn fun i => (F i : ℕ)).all fun y => !decide (y = j)) = true ↔ ∀ i, F i ≠ j := by
    simp [List.all_eq_true, List.mem_ofFn, Fin.val_inj]
  have hcard : Nat.card {F : Fin (2 ^ ballBits n) → Fin (2 ^ binBits n) //
      ((List.ofFn fun i => (F i : ℕ)).all fun y => !decide (y = j)) = true} =
        (2 ^ binBits n - 1) ^ 2 ^ ballBits n := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_congr
      (Equiv.subtypePiEquivPi (β := fun _ : Fin (2 ^ ballBits n) => Fin (2 ^ binBits n))
        (p := fun _ y => y ≠ j)),
      Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin]
  have hall : Fintype.card (Fin (2 ^ ballBits n) → Fin (2 ^ binBits n)) =
      (2 ^ binBits n) ^ 2 ^ ballBits n := by
    simp
  rw [Probability.PMF.uniformOfFintype_map_apply, hcard, hall, missProb,
    ENNReal.coe_div (by positivity), ENNReal.coe_natCast, ENNReal.coe_natCast]

/-! ### The ideal miss probability is negligible -/

/-- `(1 - 1 / N) ^ N ≤ 1 / 2` for every positive `N`, since `(1 - 1 / N) ^ N ≤ e⁻¹ ≤ 1 / 2`. -/
private theorem sub_one_div_pow_self_le_half {N : ℕ} (hN : 0 < N) :
    (((N - 1 : ℕ) : ℝ≥0) / N) ^ N ≤ 1 / 2 := by
  have h1 : 1 ≤ N := hN
  have hreal : (((N : ℝ) - 1) / N) ^ N ≤ 1 / 2 := by
    rw [sub_div, div_self (Nat.cast_ne_zero.2 hN.ne')]
    exact (Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast h1)).trans
      Real.exp_neg_one_lt_half.le
  rw [← NNReal.coe_le_coe]
  convert hreal using 1
  · rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub h1,
      Nat.cast_one]
  · norm_num

/-- Missing one of `N` bins with `M` independent uniform balls has probability
`((N - 1) / N) ^ M ≤ 2 ^ -⌊M / N⌋`. -/
private theorem cast_sub_one_pow_div_le {N M : ℕ} (hN : 0 < N) :
    (((N - 1) ^ M : ℕ) : ℝ≥0) / (N ^ M : ℕ) ≤ (1 / 2) ^ (M / N) := by
  have hbase : ((N - 1 : ℕ) : ℝ≥0) / N ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N 1) zero_le
  rw [Nat.cast_pow, Nat.cast_pow, ← div_pow]
  calc (((N - 1 : ℕ) : ℝ≥0) / N) ^ M ≤ (((N - 1 : ℕ) : ℝ≥0) / N) ^ (N * (M / N)) :=
        pow_le_pow_of_le_one zero_le hbase (Nat.mul_div_le M N)
    _ = ((((N - 1 : ℕ) : ℝ≥0) / N) ^ N) ^ (M / N) := pow_mul _ _ _
    _ ≤ (1 / 2) ^ (M / N) := by
        gcongr
        exact sub_one_div_pow_self_le_half hN

/-- With `m = ω(n · log λ)` balls for `n` bins, a fixed bin is missed with negligible probability:
for every `k`, eventually `m ≥ 2 k · n · log₂ λ`, so the miss probability is at most
`2 ^ (-2 k log₂ λ) ≤ λ ^ -k`. -/
private theorem negligible_missProb
    (hmany : ∀ c : ℕ, ∀ᶠ n in Filter.atTop, c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ ballBits n) :
    Negligible (missProb binBits ballBits) := by
  rw [negligible_iff_eventually_le_inv_pow]
  intro k
  filter_upwards [hmany (2 * k), Filter.eventually_ge_atTop 2] with n hn hn2
  have hN : 0 < 2 ^ binBits n := by positivity
  have hq : 2 * k * Nat.log 2 n ≤ 2 ^ ballBits n / 2 ^ binBits n := by
    rw [Nat.le_div_iff_mul_le hN, mul_right_comm]
    exact hn
  have hn' : n ≤ 2 ^ (2 * Nat.log 2 n) := by
    have hlog : 1 ≤ Nat.log 2 n := Nat.log_pos one_lt_two hn2
    calc n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self one_lt_two n).le
      _ ≤ 2 ^ (2 * Nat.log 2 n) := Nat.pow_le_pow_right two_pos (by omega)
  have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast (by omega : 0 < n)
  calc missProb binBits ballBits n ≤ (1 / 2) ^ (2 ^ ballBits n / 2 ^ binBits n) :=
        cast_sub_one_pow_div_le hN
    _ ≤ (1 / 2) ^ (2 * k * Nat.log 2 n) := pow_le_pow_of_le_one zero_le (by norm_num) hq
    _ = 1 / ((2 : ℝ≥0) ^ (2 * Nat.log 2 n)) ^ k := by
        rw [one_div_pow, ← pow_mul, mul_right_comm]
    _ ≤ 1 / (n : ℝ≥0) ^ k := by
        refine one_div_le_one_div_of_le (pow_pos hn0 k) (pow_le_pow_left₀ zero_le ?_ k)
        exact_mod_cast hn'

/-! ### Both sides of the PRF hop -/

/-- From the point where `binBits n ≤ n` and `ballBits n ≤ n`, a bin is empty with at most the
ideal miss probability plus the advantage of `emptyBinTest` against the GGM leaves. -/
private theorem emptyProb_le (hlength : ∀ seed, 2 * seed.length ≤ (generator seed).length)
    {n t : ℕ} (hbin : binBits n ≤ n) (hball : ballBits n ≤ n) (ht : t < 2 ^ binBits n) :
    emptyProb generator binBits ballBits n t ≤ (missProb binBits ballBits n : ℝ≥0∞) +
      (Game.advantage
        (distinguishingGame (generatorEnsemble (ballLeaves generator ballBits) n)
          (emptyBinTest binBits ballBits n))
        (distinguishingGame (uniformList (2 ^ statBallBits ballBits n * n))
          (emptyBinTest binBits ballBits n)) : ℝ≥0∞) := by
  rw [emptyProb_eq_real generator binBits ballBits hlength hbin hball ht,
    ← ideal_eq binBits ballBits hbin hball]
  exact (Game.apply_true_le_of_advantage_le le_rfl).1

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM
open scoped NNReal ENNReal

/-- The empty-bin test is uniform strict PPT: it samples `binBits n` bits, cuts the input into
`2 ^ statBallBits ballBits n` rows of `n` bits, and compares each row's prefix with the sample. -/
private theorem isPPT_emptyBinTest {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    IsPPT encBool (emptyBinTest binBits ballBits) := by
  have hcount := computableInPolyTime_two_pow_statBallBits hballBits hballs
  unfold IsPPT emptyBinTest
  realize_ppt

/-- **Programming correctness of Figure 2 on GGM**, one component of Theorem 5.1 of
[GhoshalZhouShiPeng2025], which `PseudorandomGenerator.smallDomainPRF_secure` (in
`CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainSecurity`) states in full, with the
privacy of `CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPrivacy`, and the results
inventory registers as `small-domain-pprf`. Figure 2 on the GGM tree of a secure
length-doubling generator satisfies programming correctness when the number of balls
`m = 2 ^ ballBits λ` is polynomially bounded and `ω(n · log λ)` for `n = 2 ^ binBits λ` bins, with
logarithms computable in polynomial time (which the construction needs to be uniform strict PPT).
The paper also assumes `n` polynomially bounded; here this follows from the other two, since
`m = ω(n · log λ)` gives `n ≤ m` for all large `λ`.

Length schedule: points of `binBits λ = O(log λ)` bits other than the all-ones word, one output
bit. Error: negligible, with no `δ` term. From the point where `binBits λ ≤ λ` and
`ballBits λ ≤ λ`, programming fails with probability at most
`2 · ((n - 1) / n) ^ m + 2 ^ -λ ≤ 2 · 2 ^ -⌊m / n⌋ + 2 ^ -λ` plus twice the advantage of one
strict-PPT test against the GGM leaves of the balls.

The hypothesis `hmany` is the paper's `m = ω(n · log λ)` with the binary logarithm rounded down
(`Nat.log 2`), which is equivalent. -/
theorem PseudorandomGenerator.smallDomainPRF_programmingCorrect
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    (hmany : ∀ c : ℕ, ∀ᶠ n in Filter.atTop, c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ ballBits n) :
    (smallDomainPRF generator binBits ballBits).ProgrammingCorrect := by
  have hlength : ∀ seed, 2 * seed.length ≤ (generator seed).length := fun seed => by
    rw [hgenerator.length_eq]
    exact hdouble _
  -- The advantage of the empty-bin test is negligible (the PRF hop).
  obtain ⟨adv, hadv, hle⟩ : ∃ adv : ℕ → ℝ≥0, Negligible adv ∧ ∀ n t, binBits n ≤ n →
      ballBits n ≤ n → t < 2 ^ binBits n →
        emptyProb generator binBits ballBits n t ≤ (missProb binBits ballBits n : ℝ≥0∞) + adv n :=
    ⟨_, hgenerator.indistinguishable_ballLeaves hdouble hballBits hballs _
      (isPPT_emptyBinTest hbinBits hballBits hballs),
      fun _ _ hbin hball ht => emptyProb_le generator binBits ballBits hlength hbin hball ht⟩
  -- Eventually `binBits n ≤ ballBits n ≤ n`: by `hmany 1` and as `2 ^ ballBits n` is
  -- polynomially bounded. Below `N₀` the bound is `1`.
  have hsizes : ∀ᶠ n in Filter.atTop, binBits n ≤ n ∧ ballBits n ≤ n := by
    filter_upwards [PolynomiallyBounded.eventually_lt_two_pow hballs, hmany 1,
      Filter.eventually_ge_atTop 2] with n hball hbin hn
    have hball' := ((Nat.pow_lt_pow_iff_right one_lt_two).1 hball).le
    have hbin' : 2 ^ binBits n ≤ 2 ^ ballBits n :=
      (Nat.le_mul_of_pos_right _ (Nat.log_pos one_lt_two hn)).trans (by simpa using hbin)
    exact ⟨((Nat.pow_le_pow_iff_right one_lt_two).1 hbin').trans hball', hball'⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hsizes
  have hsmall : Negligible fun n : ℕ => if n < N₀ then (1 : ℝ≥0) else 0 := by
    negligible eventually (by
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      simp [Nat.not_lt.2 hn] : ∀ᶠ n in Filter.atTop, (if n < N₀ then (1 : ℝ≥0) else 0) ≤ 0)
  have hmiss := negligible_missProb binBits ballBits hmany
  refine ⟨fun n => (if n < N₀ then 1 else 0) +
      (2 * (missProb binBits ballBits n + adv n) + ((2 : ℝ≥0) ^ n)⁻¹), by negligible,
    fun n x v hx hv => ?_⟩
  by_cases hn : n < N₀
  · calc Game.failProbability _ ≤ 1 := (Game.failProbability_eq _).trans_le tsub_le_self
      _ ≤ _ := by
          simp only [hn, ↓reduceIte]
          exact le_self_add
  obtain ⟨hbin, hball⟩ := hN₀ n (Nat.not_lt.1 hn)
  have hxlt : BitString.binaryValue x < 2 ^ binBits n := by
    have := BitString.binaryValue_lt_two_pow x
    rwa [(length_and_ne_special_of_valid generator binBits ballBits hx).1] at this
  have hslt : specialBin (binBits n) < 2 ^ binBits n := Nat.sub_lt (by positivity) one_pos
  have hhalf : (1 / 2 : ℝ≥0∞) ^ n = ((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, one_div, ENNReal.inv_pow]
    rfl
  have hbound : ProbComp.eval ((smallDomainPRF generator binBits ballBits).correctnessGame n x v)
      false ≤ ((2 * (missProb binBits ballBits n + adv n) + ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    refine (eval_correctnessGame_false_le generator binBits ballBits n hx hv).trans ?_
    rw [hhalf]
    calc _ ≤ ((missProb binBits ballBits n : ℝ≥0∞) + adv n) +
          ((missProb binBits ballBits n : ℝ≥0∞) + adv n) + (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) := by
          gcongr
          · exact hle n _ hbin hball hxlt
          · exact hle n _ hbin hball hslt
      _ = _ := by
          push_cast
          ring
  calc Game.failProbability _ ≤ 2 * (missProb binBits ballBits n + adv n) + ((2 : ℝ≥0) ^ n)⁻¹ := by
        ennreal_to_nnreal [Game.failProbability] using hbound
    _ ≤ _ := le_add_self

end Cslib.Crypto
