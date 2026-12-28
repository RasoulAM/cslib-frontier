/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.BallLeaves
public import CslibFrontier.Crypto.Computational.PuncturablePRF.Security
public import CslibFrontier.Probability.BallsIntoBins
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.UniformRelabel

/-!
# Puncturing at a uniform ball of a chosen bin (Lemma B.1)

The games and the three steps of Lemma B.1 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025] (Appendix B.1) for the GGM puncturable PRF of Figure 2
(`Cslib.Crypto.GGM.smallDomainPRF`). With `n = 2 ^ binBits λ` bins and `m = 2 ^ ballBits λ`
balls, puncturing the key at a uniform ball of a bin chosen by the adversary, and handing out the
punctured key with the offset, is `√(n/m)/2`-computationally indistinguishable from puncturing at
a uniform ball. The paper imports the lemma from Boyle, Gilboa, Ishai and Kolobov without proof;
here it is proved, for GGM.

## Deviations from Lemma B.1

* **GGM only, on padded balls.** `pPRF` is the GGM tree of a length-doubling generator, evaluated
  at balls padded to `λ` bits, and a ball's bin is read from the first `binBits λ` bits of its
  `λ`-bit leaf (`leafBin`), where the paper's `pPRF` has range `{0, …, n − 1}`.
* **The adversary chooses the bin.** The paper fixes the bin `x`; here a two-stage adversary
  chooses it before the key is sampled, which covers every bin sequence computable from `1^λ` in
  polynomial time. A bin word of the wrong length makes both experiments output `false`.
* **A smaller error, without `m = ω(n log λ)`.** The bound is `√(n/m)/2`, half the paper's
  `√(n/m)`, and the lemma does not assume `m = ω(n log λ)`. The error is below one exactly when
  `m > n/4` (`Cslib.Crypto.GGM.binBallError_lt_one_iff`).
* **No bound on the number of bins.** The paper assumes `n` polynomially bounded (Section 5.1);
  Lemma B.1 needs only `m` to be. Where `n ≥ 4m` the error is at least one and the lemma says
  nothing, and elsewhere `n < 4m`.
* **Sampler failure.** The real ensemble outputs `⊥` when the bin is empty, as in the paper, and
  also when the `λ`-trial rejection sampler of `punctureInBin` fails; the bound absorbs the
  failure probability `2^-λ` into its negligible term.

## Main definitions

* `Cslib.Crypto.GGM.binPunctureRealGame`, `Cslib.Crypto.GGM.binPunctureIdealGame`: the two
  ensembles of Lemma B.1, as experiments with a two-stage adversary that chooses the bin.
* `Cslib.Crypto.GGM.binBallError`: the error `√(n/m)/2`.

## Main results

* `Cslib.Crypto.GGM.closeTo_binPunctureRealGame_altGame`: for each GGM key, the real experiment and
  the intermediate experiment Alt are statistically close up to the key's expected load deficit.
* `Cslib.Crypto.GGM.tsum_loadDeficit_eq_distinguishingGame`,
  `Cslib.Crypto.GGM.distinguishingGame_uniformList_deficitDistinguisher_le`: the expected load
  deficit is the success probability of a distinguisher on the ball leaves, at most `√(n/m)/2` on
  uniform leaves.
* `Cslib.Crypto.GGM.eval_pprfSelectiveRealGame_binPunctureSelective`,
  `Cslib.Crypto.GGM.eval_pprfSelectiveIdealGame_binPunctureSelective`: Alt and the ideal experiment
  are the two experiments of selective punctured security against a reduction.

Lemma B.1 itself, `Cslib.Crypto.PseudorandomGenerator.ggmBinPuncture`, is in
`CslibFrontier/Crypto/Computational/ProgrammablePRF/SmallDomainPrivacy.lean`, after the efficiency
certificates of the two reductions
(`CslibFrontier/Crypto/Computational/ProgrammablePRF/BinPunctureCertificates.lean`).

## Proof

An intermediate experiment Alt draws a uniform ball `r` first and sets the offset to
`target - bin(r)`. For a fixed GGM key, Real and Alt are statistically `loadDeficit + 2^-λ` apart
(`Cslib.Probability.BallsIntoBins.closeTo_binFirst_ballFirst`, plus the failure of the rejection
sampler), where `loadDeficit` is a statistic of the key's `m` ball evaluations. PRF security of
GGM moves the expectation of this statistic to a uniform function, where it is at most `√(n/m)/2`
(`Cslib.Probability.BallsIntoBins.sum_loadDeficit_le`). Alt and Ideal differ only in the
evaluation at the punctured ball, which is the library's selective punctured security at a point
chosen before the key.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Appendix B.1,
  Lemma B.1.
-/

@[expose] public section

namespace Cslib.Crypto.GGM

open Probability Probability.BallsIntoBins Turing.MultiTapeTM BitString
open scoped NNReal ENNReal

variable (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)

/-- The challenge of Lemma B.1: a punctured GGM key and an offset. -/
structure PuncturedOffset where
  /-- The punctured GGM key. -/
  punctured : PuncturedKeyWord
  /-- The offset word. -/
  offset : List Bool
  deriving DecidableEq

/-- Encoding of `PuncturedOffset`: `punctured` (`encPuncturedKeyWord`, framed) followed by
`offset` (`encBits`). -/
enc_structure encPuncturedOffset : PuncturedOffset where
  punctured : encPuncturedKeyWord,
  offset : encBits

/-- The real ensemble of Lemma B.1 ([GhoshalZhouShiPeng2025], Appendix B.1): the adversary chooses
a bin `target` (a word of `binBits n` bits); sample a GGM key and an offset and puncture the key
at a uniform ball of bin `target` (`punctureInBin`); the adversary receives the punctured key and
the offset, or `none`. A target of another length makes the experiment output `false`. -/
noncomputable def binPunctureRealGame {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (target, state) ← (adversary n).choose ()
  if target.length = binBits n then
    let key ← BitString.sampleList n
    let offset ← BitString.sampleList (binBits n)
    let punctured? ← punctureInBin generator binBits ballBits n key offset (binaryValue target)
    (adversary n).guess state (punctured?.map fun punctured => ⟨punctured, offset⟩)
  else
    pure false

/-- The ideal ensemble of Lemma B.1: as `binPunctureRealGame`, but the key is punctured at a
uniform ball, independently of the bins. -/
noncomputable def binPunctureIdealGame {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (target, state) ← (adversary n).choose ()
  if target.length = binBits n then
    let key ← BitString.sampleList n
    let offset ← BitString.sampleList (binBits n)
    let ball ← BitString.sampleList (ballBits n)
    (adversary n).guess state (some ⟨ggmPunctureWord generator key (padTo n ball), offset⟩)
  else
    pure false

/-- The error term `√(2 ^ binBits n / 2 ^ ballBits n) / 2` of Lemma B.1 and Theorem 5.1: half the
paper's `√(n / m)`. -/
noncomputable def binBallError (n : ℕ) : ℝ≥0 :=
  NNReal.sqrt ((2 : ℝ≥0) ^ binBits n / (2 : ℝ≥0) ^ ballBits n) / 2

/-- The error `√(n/m)/2` of Lemma B.1 is below one exactly when `m > n/4`. -/
theorem binBallError_lt_one_iff (n : ℕ) :
    binBallError binBits ballBits n < 1 ↔ binBits n < ballBits n + 2 := by
  rw [binBallError, div_lt_iff₀ two_pos, one_mul, ← not_le, NNReal.le_sqrt_iff_sq_le, not_le,
    div_lt_iff₀ (by positivity), ← pow_add, add_comm]
  exact pow_lt_pow_iff_right₀ one_lt_two

/-- The offset that puts a leaf in bin `target`: the `binBits`-bit word of
`(target - leafBin binBits leaf) mod 2 ^ binBits`. -/
def offsetFor (binBits target : ℕ) (leaf : List Bool) : List Bool :=
  binaryWord binBits ((target + 2 ^ binBits - leafBin binBits leaf) % 2 ^ binBits)

/-- The intermediate experiment Alt of the proof of Lemma B.1: puncture at a uniform ball and set
the offset so that this ball lands in the chosen bin. -/
noncomputable def binPunctureAltGame {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (target, state) ← (adversary n).choose ()
  if target.length = binBits n then
    let key ← BitString.sampleList n
    let ball ← BitString.sampleList (ballBits n)
    (adversary n).guess state (some ⟨ggmPunctureWord generator key (padTo n ball),
      offsetFor (binBits n) (binaryValue target) (eval generator key (padTo n ball))⟩)
  else
    pure false

/-! ### Real versus Alt for a fixed key -/

/-- A uniform word of `k` bits is the binary word of a uniform number below `2 ^ k`. -/
theorem uniformList_eq_map_binaryWord (k : ℕ) :
    uniformList k =
      (PMF.uniformOfFintype (Fin (2 ^ k))).map fun i : Fin (2 ^ k) => binaryWord k i := by
  have hid : (uniformList k).map (fun w => binaryWord k (binaryValue w)) = uniformList k := by
    rw [uniformList, PMF.map_comp]
    congr 1
    funext u
    simp only [Function.comp_apply]
    have hlt : binaryValue (List.ofFn u) < 2 ^ k := by
      simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
    apply binaryValue_injective_of_length_eq
    · rw [length_binaryWord hlt, List.length_ofFn]
    · rw [binaryValue_binaryWord]
  rw [← hid, show (fun w => binaryWord k (binaryValue w)) = binaryWord k ∘ binaryValue from rfl,
    ← PMF.map_comp, uniformList_binaryValue, PMF.map_comp]
  rfl

/-- A uniform word of `k` bits is the binary word of `t - c` for a uniform `c`. -/
private theorem uniformList_eq_map_sub (k : ℕ) (t : Fin (2 ^ k)) :
    uniformList k =
      (PMF.uniformOfFintype (Fin (2 ^ k))).map fun c => binaryWord k (t - c : Fin (2 ^ k)) := by
  rw [uniformList_eq_map_binaryWord]
  relabel_uniform (Equiv.subLeft t)

/-- `offsetFor` is the binary word of the difference in `Fin (2 ^ binBits)`. -/
private theorem offsetFor_eq (binBits : ℕ) (t : Fin (2 ^ binBits)) (leaf : List Bool) :
    offsetFor binBits t leaf =
      binaryWord binBits (t - ⟨leafBin binBits leaf, leafBin_lt _ _⟩ : Fin (2 ^ binBits)) := by
  have hx := leafBin_lt binBits leaf
  have ht := t.isLt
  rw [offsetFor, Fin.sub_def]
  congr 1
  simp only
  rw [Nat.add_sub_assoc hx.le, Nat.add_comm (t : ℕ)]

/-- The bin of ball `i` (before the offset) under the GGM key `key`. -/
def keyBin (n : ℕ) (key : List Bool) (i : Fin (2 ^ ballBits n)) : Fin (2 ^ binBits n) :=
  ⟨leafBin (binBits n) (eval generator key (padTo n (binaryWord (ballBits n) i))),
    leafBin_lt _ _⟩

/-- With offset `t - c`, the balls in bin `t` are the balls whose bin before the offset is `c`. -/
private theorem ballsInBin_sub (n : ℕ) (key : List Bool) (t c : Fin (2 ^ binBits n)) :
    ballsInBin generator binBits ballBits n key (binaryWord (binBits n) (t - c : Fin _)) t =
      ((List.finRange (2 ^ ballBits n)).filter
        fun i => keyBin generator binBits ballBits n key i = c).map
          fun i : Fin (2 ^ ballBits n) => binaryWord (ballBits n) i := by
  rw [ballsInBin, allWords, ← List.map_coe_finRange_eq_range, List.map_map, List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun i _ => ?_)
  simp only [Function.comp_apply, shiftBin, binaryValue_binaryWord, decide_eq_decide]
  rw [show leafBin (binBits n) (eval generator key (padTo n (binaryWord (ballBits n) i))) =
    (keyBin generator binBits ballBits n key i : ℕ) from rfl, ← Fin.val_add, ← Fin.ext_iff,
    ← eq_sub_iff_add_eq, sub_sub_cancel]

/-- A uniform index into a list without duplicates gives a uniform element. -/
private theorem uniformOfFintype_map_getElem {γ : Type*} [DecidableEq γ] (l : List γ) (hl : l.Nodup)
    [NeZero l.length] (hne : l.toFinset.Nonempty) :
    (PMF.uniformOfFintype (Fin l.length)).map (fun j => l[j]) =
      PMF.uniformOfFinset l.toFinset hne := by
  ext x
  rw [PMF.uniformOfFinset_apply, List.toFinset_card_of_nodup hl]
  by_cases hx : x ∈ l.toFinset
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hx)
    rw [ite_eq_left hx, PMF.map_apply_eq_of_unique _ (f := fun i : Fin l.length => l[i])
      (b := l[j]) (a₀ := ⟨j, hj⟩) rfl fun j' _ h => Fin.ext ((hl.getElem_inj_iff).1 h)]
    simp [PMF.uniformOfFintype_apply]
  · rw [ite_eq_right hx, PMF.map_apply_eq_zero_of_forall_ne _ fun j _ h =>
      hx (by rw [← h]; exact List.mem_toFinset.2 (List.getElem_mem _))]

/-- A uniform index into a list equal to the image of a list without duplicates gives the image of
a uniform element. -/
private theorem uniformOfFintype_map_getElem_of_eq {γ α β : Type*} [DecidableEq γ] {balls : List α}
    {l : List γ} (hl : l.Nodup) {f : γ → α} (hballs : balls = l.map f) [NeZero balls.length]
    {S : Finset γ} (hS : l.toFinset = S) (hne : S.Nonempty) (G : α → β) :
    (PMF.uniformOfFintype (Fin balls.length)).map (fun j => G balls[j]) =
      (PMF.uniformOfFinset S hne).map (G ∘ f) := by
  subst hballs hS
  have h : l.length = (l.map f).length := (List.length_map f).symm
  have : NeZero l.length := ⟨by rw [h]; exact NeZero.ne _⟩
  rw [← uniformOfFintype_map_getElem l hl hne, PMF.map_comp]
  relabel_uniform (finCongr h)
  simp [Fin.getElem_fin]

/-- The `trials`-trial rejection sampler of a uniform index is `2⁻ᵗʳⁱᵃˡˢ`-close to a uniform
index. -/
private theorem closeTo_sampleUniformFinTrials (L : ℕ) [NeZero L] (trials : ℕ) :
    CloseTo (ProbComp.eval (ProbComp.sampleUniformFinTrials L trials))
      ((PMF.uniformOfFintype (Fin L)).map some) ((1 / 2 : ℝ≥0∞) ^ trials) := by
  have hreject : (dyadicFinRejectionSpec L).rejectProb ^ trials ≤ (1 / 2 : ℝ≥0∞) ^ trials := by
    have h := ProbComp.eval_sampleUniformFinTrials_none_le L trials
    rwa [ProbComp.eval_sampleUniformFinTrials, BlockRejectionSpec.runTrials_none] at h
  refine CloseTo.of_one_sub_mul_le fun o => ?_
  cases o with
  | none => simp [PMF.map_apply]
  | some i =>
    rw [ProbComp.eval_sampleUniformFinTrials_some,
      PMF.map_apply_eq_of_unique _ rfl fun _ _ h => Option.some.inj h]
    gcongr

/-- The challenge of Alt for a ball and its bin before the offset, with the offset that puts the
ball in bin `t`. -/
private def altOutput (n : ℕ) (key : List Bool) (t : Fin (2 ^ binBits n)) :
    Option (Fin (2 ^ ballBits n) × Fin (2 ^ binBits n)) → Option PuncturedOffset :=
  Option.map fun ic => ⟨ggmPunctureWord generator key (padTo n (binaryWord (ballBits n) ic.1)),
    binaryWord (binBits n) (t - ic.2 : Fin _)⟩

/-- When bin `target` is not empty, `punctureInBin` is `2⁻ⁿ`-close to puncturing at a uniform
ball of the bin. -/
private theorem closeTo_punctureInBin_uniform (n : ℕ) (key offset : List Bool) (target : ℕ)
    [NeZero (ballsInBin generator binBits ballBits n key offset target).length] :
    CloseTo
      ((ProbComp.eval (punctureInBin generator binBits ballBits n key offset target)).map
        (Option.map fun punctured => (⟨punctured, offset⟩ : PuncturedOffset)))
      ((PMF.uniformOfFintype
          (Fin (ballsInBin generator binBits ballBits n key offset target).length)).map fun j =>
        some (⟨ggmPunctureWord generator key
          (padTo n (ballsInBin generator binBits ballBits n key offset target)[j]), offset⟩ :
            PuncturedOffset))
      ((1 / 2 : ℝ≥0∞) ^ n) := by
  have hne : ballsInBin generator binBits ballBits n key offset target ≠ [] := fun h =>
    NeZero.ne (ballsInBin generator binBits ballBits n key offset target).length (by rw [h]; rfl)
  simp only [punctureInBin]
  rw [ite_eq_right hne]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ← Function.comp_def PMF.pure,
    PMF.bind_pure_comp, PMF.map_comp]
  have hclose := (closeTo_sampleUniformFinTrials
    (ballsInBin generator binBits ballBits n key offset target).length n).map
      (Option.map fun j => (⟨ggmPunctureWord generator key
        (padTo n (ballsInBin generator binBits ballBits n key offset target)[j]), offset⟩ :
          PuncturedOffset))
  convert hclose using 1
  · congr 1
    funext o
    cases o <;> rfl
  · rw [PMF.map_comp]
    rfl

/-- For offset `t - c`, puncturing at a uniform ball of bin `t` is `2⁻ⁿ`-close to choosing a
uniform ball whose bin before the offset is `c` (`none` if there is none). -/
private theorem closeTo_punctureInBin (n : ℕ) (key : List Bool) (t c : Fin (2 ^ binBits n)) :
    CloseTo
      ((ProbComp.eval (punctureInBin generator binBits ballBits n key
          (binaryWord (binBits n) (t - c : Fin _)) t)).map
        (Option.map fun punctured =>
          (⟨punctured, binaryWord (binBits n) (t - c : Fin _)⟩ : PuncturedOffset)))
      ((if h : (Finset.univ.filter
            fun i => keyBin generator binBits ballBits n key i = c).Nonempty
          then (PMF.uniformOfFinset _ h).map fun i => some (i, c) else PMF.pure none).map
        (altOutput generator binBits ballBits n key t))
      ((1 / 2 : ℝ≥0∞) ^ n) := by
  have hballs := ballsInBin_sub generator binBits ballBits n key t c
  have hnodup : ((List.finRange (2 ^ ballBits n)).filter
      fun i => keyBin generator binBits ballBits n key i = c).Nodup :=
    (List.nodup_finRange _).filter _
  have htoFinset : ((List.finRange (2 ^ ballBits n)).filter
      fun i => keyBin generator binBits ballBits n key i = c).toFinset =
      Finset.univ.filter fun i => keyBin generator binBits ballBits n key i = c := by
    ext i
    simp
  by_cases hS : (Finset.univ.filter
      fun i => keyBin generator binBits ballBits n key i = c).Nonempty
  · have hne : ballsInBin generator binBits ballBits n key
        (binaryWord (binBits n) (t - c : Fin _)) t ≠ [] := by
      obtain ⟨i, hi⟩ := hS
      rw [hballs]
      exact List.ne_nil_of_mem (List.mem_map_of_mem (by simpa using hi))
    have : NeZero (ballsInBin generator binBits ballBits n key
        (binaryWord (binBits n) (t - c : Fin _)) t).length := ⟨by simpa using hne⟩
    convert closeTo_punctureInBin_uniform generator binBits ballBits n key
      (binaryWord (binBits n) (t - c : Fin _)) t using 1
    rw [dite_eq_left hS, PMF.map_comp,
      uniformOfFintype_map_getElem_of_eq hnodup hballs htoFinset hS (fun w =>
        some (⟨ggmPunctureWord generator key (padTo n w),
          binaryWord (binBits n) (t - c : Fin _)⟩ : PuncturedOffset))]
    rfl
  · have hnil : ballsInBin generator binBits ballBits n key
        (binaryWord (binBits n) (t - c : Fin _)) t = [] := by
      rw [hballs, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
      intro i hi
      exact hS ⟨i, by simpa using hi⟩
    simp only [dite_eq_right hS, punctureInBin, ite_eq_left hnil, rhl_inline]
    exact (CloseTo.refl _).mono (by simp)

/-- **Real versus Alt for a fixed key.** For a fixed GGM key and bin `t`, the challenge of the
real experiment is `(2⁻ⁿ + loadDeficit)`-close to the challenge of Alt, where `loadDeficit` is
the load deficit of the key's bins (`BallsIntoBins.closeTo_binFirst_ballFirst`). -/
private theorem closeTo_realChallenge (n : ℕ) (key : List Bool) (t : Fin (2 ^ binBits n)) :
    CloseTo
      ((uniformList (binBits n)).bind fun offset =>
        (ProbComp.eval (punctureInBin generator binBits ballBits n key offset t)).map
          (Option.map fun punctured => (⟨punctured, offset⟩ : PuncturedOffset)))
      ((uniformList (ballBits n)).map fun ball =>
        some ⟨ggmPunctureWord generator key (padTo n ball),
          offsetFor (binBits n) t (eval generator key (padTo n ball))⟩)
      ((1 / 2 : ℝ≥0∞) ^ n + loadDeficit (keyBin generator binBits ballBits n key)) := by
  have halt : ((uniformList (ballBits n)).map fun ball =>
      some (⟨ggmPunctureWord generator key (padTo n ball),
        offsetFor (binBits n) t (eval generator key (padTo n ball))⟩ : PuncturedOffset)) =
      (ballFirst (keyBin generator binBits ballBits n key)).map
        (altOutput generator binBits ballBits n key t) := by
    rw [uniformList_eq_map_binaryWord, PMF.map_comp, ballFirst, PMF.map_comp]
    congr 1
    funext i
    simp only [Function.comp_apply, altOutput, Option.map_some, offsetFor_eq]
    rfl
  rw [halt]
  refine CloseTo.trans ?_ ((closeTo_binFirst_ballFirst _).map _)
  rw [uniformList_eq_map_sub (binBits n) t, PMF.bind_map, binFirst, PMF.map_bind]
  exact CloseTo.bind_right _ fun c _ => closeTo_punctureInBin generator binBits ballBits n key t c

/-- **Real versus Alt.** At security parameter `n`, the real experiment of Lemma B.1 is
`(2⁻ⁿ + E)`-close to Alt, where `E` is the expected load deficit of a uniform GGM key. -/
theorem closeTo_binPunctureRealGame_altGame {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ) (n : ℕ) :
    CloseTo (ProbComp.eval (binPunctureRealGame generator binBits ballBits adversary n))
      (ProbComp.eval (binPunctureAltGame generator binBits ballBits adversary n))
      ((1 / 2 : ℝ≥0∞) ^ n +
        ∑' key, uniformList n key * loadDeficit (keyBin generator binBits ballBits n key)) := by
  simp only [binPunctureRealGame, binPunctureAltGame, ProbComp.eval_bind]
  refine CloseTo.bind_right _ fun ⟨target, state⟩ _ => ?_
  dsimp only
  split_ifs with hlen
  · let t : Fin (2 ^ binBits n) := ⟨binaryValue target, hlen ▸ binaryValue_lt_two_pow target⟩
    have hsum := CloseTo.bind_right_tsum (uniformList n) fun key _ =>
      (closeTo_realChallenge generator binBits ballBits n key t).bind_left
        fun o => ProbComp.eval ((adversary n).guess state o)
    simp only [rhl_inline] at hsum
    simp only [ProbComp.eval_bind, BitString.eval_sampleList]
    refine hsum.mono (le_of_eq ?_)
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · exact (CloseTo.refl _).mono (by simp)

/-! ### Alt versus Ideal: selective punctured security -/

/-- The reduction from Alt versus Ideal to selective punctured security
(`pprfSelectiveRealGame`, `pprfSelectiveIdealGame` with `n`-bit points): run the adversary's first
stage, choose a uniform ball, ask for the key punctured at the padded ball, and set the offset that
puts the ball in the chosen bin according to the challenge value. -/
noncomputable def binPunctureSelective {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ) (n : ℕ) :
    TwoStage Unit (List Bool) PuncturedChallenge Bool (σ × List Bool) where
  choose _ := do
    let (target, state) ← (adversary n).choose ()
    let ball ← BitString.sampleList (ballBits n)
    pure (padTo n ball, (state, target))
  guess stateTarget challenge :=
    if stateTarget.2.length = binBits n then
      (adversary n).guess stateTarget.1
        (some ⟨challenge.key, offsetFor (binBits n) (binaryValue stateTarget.2) challenge.value⟩)
    else
      pure false

/-- The offset computed from a uniform leaf of `n ≥ binBits` bits is uniform. -/
private theorem uniformList_map_offsetFor {binBits n target : ℕ} (hb : binBits ≤ n)
    (ht : target < 2 ^ binBits) :
    (uniformList n).map (offsetFor binBits target) = uniformList binBits := by
  let t : Fin (2 ^ binBits) := ⟨target, ht⟩
  have hleaf : (uniformList n).map (leafBin binBits) =
      (PMF.uniformOfFintype (Fin (2 ^ binBits))).map Fin.val := by
    rw [show leafBin binBits = binaryValue ∘ List.take binBits from rfl, ← PMF.map_comp,
      uniformList_take hb, uniformList_binaryValue]
  have hoffset : offsetFor binBits target =
      (fun x => binaryWord binBits ((target + 2 ^ binBits - x) % 2 ^ binBits)) ∘
        leafBin binBits := rfl
  rw [hoffset, ← PMF.map_comp, hleaf, PMF.map_comp, uniformList_eq_map_sub binBits t]
  congr 1
  funext c
  simp only [Function.comp_apply]
  congr 1
  rw [Fin.sub_def]
  simp only [t]
  rw [Nat.add_sub_assoc c.isLt.le, Nat.add_comm target]

/-- Selective punctured security's real experiment against `binPunctureSelective` is Alt. -/
theorem eval_pprfSelectiveRealGame_binPunctureSelective {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ) (n : ℕ)
    (ha : ballBits n ≤ n) :
    ProbComp.eval (pprfSelectiveRealGame generator (fun n => n)
        (binPunctureSelective binBits ballBits adversary) n) =
      ProbComp.eval (binPunctureAltGame generator binBits ballBits adversary n) := by
  simp only [pprfSelectiveRealGame, binPunctureAltGame, binPunctureSelective, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  congr 1
  funext ⟨target, state⟩
  dsimp only
  have hpad : ∀ ball ∈ (uniformList (ballBits n)).support, (padTo n ball).length = n :=
    fun ball hball => length_padTo ((length_of_mem_support_uniformList hball).trans_le ha)
  by_cases hlen : target.length = binBits n
  · conv_rhs => simp only [hlen, ↓reduceIte, BitString.eval_sampleList, rhl_inline]
    rhl_swap right ball to_front
    exact PMF.bind_congr_on_support _ _ _ fun ball hball => by
      simp only [hpad ball hball, hlen, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList]
  · rw [PMF.bind_congr_on_support (uniformList (ballBits n)) _ (fun _ => PMF.pure false)
      fun ball hball => by
        simp only [hpad ball hball, hlen, ↓reduceIte, ProbComp.eval_bind,
          BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_const]]
    simp only [hlen, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- Selective punctured security's ideal experiment against `binPunctureSelective` is the ideal
experiment of Lemma B.1. -/
theorem eval_pprfSelectiveIdealGame_binPunctureSelective {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ) (n : ℕ)
    (hb : binBits n ≤ n) (ha : ballBits n ≤ n) :
    ProbComp.eval (pprfSelectiveIdealGame generator (fun n => n)
        (binPunctureSelective binBits ballBits adversary) n) =
      ProbComp.eval (binPunctureIdealGame generator binBits ballBits adversary n) := by
  simp only [pprfSelectiveIdealGame, binPunctureIdealGame, binPunctureSelective,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind,
    PMF.pure_bind]
  congr 1
  funext ⟨target, state⟩
  dsimp only
  have hpad : ∀ ball ∈ (uniformList (ballBits n)).support, (padTo n ball).length = n :=
    fun ball hball => length_padTo ((length_of_mem_support_uniformList hball).trans_le ha)
  by_cases hlen : target.length = binBits n
  · have ht : binaryValue target < 2 ^ binBits n := hlen ▸ binaryValue_lt_two_pow target
    conv_rhs => simp only [hlen, ↓reduceIte, BitString.eval_sampleList, rhl_inline]
    rhl_swap right ball to_front
    refine PMF.bind_congr_on_support _ _ _ fun ball hball => ?_
    simp only [hpad ball hball, hlen, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList]
    congr 1 with key : 1
    rw [← uniformList_map_offsetFor hb ht, PMF.bind_map]
    rfl
  · rw [PMF.bind_congr_on_support (uniformList (ballBits n)) _ (fun _ => PMF.pure false)
      fun ball hball => by
        simp only [hpad ball hball, hlen, ↓reduceIte, ProbComp.eval_bind,
          BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_const]]
    simp only [hlen, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-! ### The PRF hop: the expected load deficit -/

/-- `2 ^ binBits * 2 ^ ballBits` times the load deficit of a list of bins:
`∑_{c < 2 ^ binBits} (2 ^ ballBits - 2 ^ binBits · load_c)⁺`. -/
def deficitCount (binBits ballBits : ℕ) (bins : List ℕ) : ℕ :=
  ∑ c ∈ Finset.range (2 ^ binBits), (2 ^ ballBits - 2 ^ binBits * bins.count c)

/-- The distinguisher of the PRF hop of Lemma B.1: read the bins of the `2 ^ statBallBits` rows of
its input and output `true` with probability equal to their load deficit. -/
noncomputable def deficitDistinguisher : Distinguisher := fun n word => do
  let u ← BitString.sampleList (binBits n + statBallBits ballBits n)
  pure (decide (binaryValue u < deficitCount (binBits n) (statBallBits ballBits n)
    ((listRows (2 ^ statBallBits ballBits n) n word).map (leafBin (binBits n)))))

/-- The output law of `deficitDistinguisher` as a function of the bins it reads. -/
private noncomputable def deficitTest (b a : ℕ) (bins : List ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2 ^ (b + a)))).map fun i => decide (i.val < deficitCount b a bins)

/-- `deficitCount` counts at most all `2 ^ b * 2 ^ a` outcomes. -/
private theorem deficitCount_le (b a : ℕ) (bins : List ℕ) :
    deficitCount b a bins ≤ 2 ^ b * 2 ^ a := by
  calc deficitCount b a bins ≤ ∑ _c ∈ Finset.range (2 ^ b), 2 ^ a :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = 2 ^ b * 2 ^ a := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem eval_deficitDistinguisher (n : ℕ) (word : List Bool) :
    ProbComp.eval (deficitDistinguisher binBits ballBits n word) =
      deficitTest (binBits n) (statBallBits ballBits n)
        ((listRows (2 ^ statBallBits ballBits n) n word).map (leafBin (binBits n))) := by
  set K := deficitCount (binBits n) (statBallBits ballBits n)
    ((listRows (2 ^ statBallBits ballBits n) n word).map (leafBin (binBits n))) with hK
  simp only [deficitDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, ← Function.comp_def PMF.pure, PMF.bind_pure_comp]
  rw [show (fun u => decide (binaryValue u < K)) = (fun v => decide (v < K)) ∘ binaryValue
    from rfl, ← PMF.map_comp, uniformList_binaryValue, PMF.map_comp]
  rfl

/-- `deficitTest` accepts with probability `deficitCount / (2 ^ b * 2 ^ a)`. -/
private theorem deficitTest_true (b a : ℕ) (bins : List ℕ) :
    deficitTest b a bins true =
      (deficitCount b a bins : ℝ≥0∞) / ((2 ^ b * 2 ^ a : ℕ) : ℝ≥0∞) := by
  rw [deficitTest, uniformFin_decide_lt,
    min_eq_right (by rw [pow_add]; exact deficitCount_le _ _ _), pow_add]

/-- The number of balls of a function to bins in a bin, counted in the list of its values. -/
private theorem count_ofFn_val {M N : ℕ} (F : Fin M → Fin N) (c : Fin N) :
    (List.ofFn fun i => (F i : ℕ)).count (c : ℕ) = load F c := by
  simp [List.count_ofFn, load, Fin.val_inj]

/-- `deficitCount` of the values of a function to bins is `2 ^ binBits * 2 ^ ballBits` times its
load deficit. -/
private theorem deficitCount_ofFn_div {a b : ℕ} (F : Fin (2 ^ a) → Fin (2 ^ b)) :
    (deficitCount b a (List.ofFn fun i => (F i : ℕ)) : ℝ≥0∞) / ((2 ^ b * 2 ^ a : ℕ) : ℝ≥0∞) =
      loadDeficit F := by
  have hN : (2 : ℝ≥0) ^ b ≠ 0 := pow_ne_zero _ two_ne_zero
  have hM : (2 : ℝ≥0) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnn : ((deficitCount b a (List.ofFn fun i => (F i : ℕ)) : ℝ≥0)) / (2 ^ b * 2 ^ a) =
      loadDeficit F := by
    rw [deficitCount, Finset.sum_range (fun c => 2 ^ a - 2 ^ b *
      (List.ofFn fun i => (F i : ℕ)).count c), loadDeficit, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [count_ofFn_val, Nat.cast_tsub, NNReal.sub_div, Fintype.card_fin, Fintype.card_fin]
    push_cast
    congr 1
    · field_simp
    · field_simp
  rw [← hnn, ENNReal.coe_div (mul_ne_zero hN hM)]
  push_cast
  rfl

/-- All words of `k` bits, as a list indexed by `Fin (2 ^ k)`. -/
private theorem allWords_eq_ofFn (k : ℕ) :
    allWords k = List.ofFn fun i : Fin (2 ^ k) => binaryWord k i := by
  apply List.ext_getElem (by simp [allWords])
  intro i h₁ h₂
  simp [allWords]

/-- **The expected load deficit of a uniform GGM key is the success probability of
`deficitDistinguisher` on the GGM leaves of the balls.** -/
theorem tsum_loadDeficit_eq_distinguishingGame
    (hlength : ∀ seed, 2 * seed.length ≤ (generator seed).length) (n : ℕ)
    (ha : ballBits n ≤ n) :
    ∑' key, uniformList n key * (loadDeficit (keyBin generator binBits ballBits n key) : ℝ≥0∞) =
      distinguishingGame (generatorEnsemble (ballLeaves generator ballBits) n)
        (deficitDistinguisher binBits ballBits n) true := by
  rw [distinguishingGame_eq_bind, generatorEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map,
    PMF.bind_apply]
  refine tsum_congr fun key => ?_
  by_cases hkey : key ∈ (uniformList n).support
  · congr 1
    have hlen := length_of_mem_support_uniformList hkey
    subst hlen
    rw [Function.comp_apply, eval_deficitDistinguisher, deficitTest_true,
      show statBallBits ballBits key.length = ballBits key.length from min_eq_left ha,
      listRows_ballLeaves_of_length generator ballBits hlength key ha, List.map_map,
      allWords_eq_ofFn, List.map_ofFn]
    exact (deficitCount_ofFn_div _).symm
  · rw [(PMF.apply_eq_zero_iff _ _).2 hkey, zero_mul, zero_mul]

/-- On a uniform word, `deficitDistinguisher` succeeds with probability at most
`binBallError` (`Cslib.Probability.BallsIntoBins.sum_loadDeficit_le`). -/
theorem distinguishingGame_uniformList_deficitDistinguisher_le (n : ℕ) (hb : binBits n ≤ n)
    (ha : ballBits n ≤ n) :
    distinguishingGame (uniformList (2 ^ statBallBits ballBits n * n))
        (deficitDistinguisher binBits ballBits n) true ≤ binBallError binBits ballBits n := by
  have hs : statBallBits ballBits n = ballBits n := min_eq_left ha
  have hgame : distinguishingGame (uniformList (2 ^ statBallBits ballBits n * n))
      (deficitDistinguisher binBits ballBits n) =
      (PMF.uniformOfFintype (Fin (2 ^ ballBits n) → Fin (2 ^ binBits n))).bind fun F =>
        deficitTest (binBits n) (ballBits n) (List.ofFn fun i => (F i : ℕ)) := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    simp only [eval_deficitDistinguisher, hs]
    rw [show (fun word => deficitTest (binBits n) (ballBits n)
        ((listRows (2 ^ ballBits n) n word).map (leafBin (binBits n)))) =
        deficitTest (binBits n) (ballBits n) ∘
          fun word => (listRows (2 ^ ballBits n) n word).map (leafBin (binBits n)) from rfl,
      ← PMF.bind_map, uniformList_map_listRows_leafBin hb, PMF.bind_map]
    rfl
  have hreal := sum_loadDeficit_le (R := Fin (2 ^ ballBits n)) (C := Fin (2 ^ binBits n))
  simp only [Fintype.card_fin] at hreal
  have hnn : ∑ F : Fin (2 ^ ballBits n) → Fin (2 ^ binBits n), loadDeficit F ≤
      ((2 ^ binBits n : ℕ) : ℝ≥0) ^ (2 ^ ballBits n) * binBallError binBits ballBits n := by
    rw [← NNReal.coe_le_coe]
    push_cast [binBallError, Real.coe_sqrt] at hreal ⊢
    exact hreal
  rw [hgame, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, deficitTest_true, deficitCount_ofFn_div,
    ← Finset.mul_sum]
  have hcard : (Fintype.card (Fin (2 ^ ballBits n) → Fin (2 ^ binBits n)) : ℝ≥0∞) =
      (((2 ^ binBits n : ℕ) : ℝ≥0) ^ (2 ^ ballBits n) : ℝ≥0) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard, ← ENNReal.ofNNReal_finsetSum]
  calc ((((2 ^ binBits n : ℕ) : ℝ≥0) ^ (2 ^ ballBits n) : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ((∑ F : Fin (2 ^ ballBits n) → Fin (2 ^ binBits n), loadDeficit F : ℝ≥0) : ℝ≥0∞) ≤
      ((((2 ^ binBits n : ℕ) : ℝ≥0) ^ (2 ^ ballBits n) : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ((((2 ^ binBits n : ℕ) : ℝ≥0) ^ (2 ^ ballBits n) * binBallError binBits ballBits n :
          ℝ≥0) : ℝ≥0∞) := by
        gcongr
    _ = binBallError binBits ballBits n := by
        rw [ENNReal.coe_mul, ENNReal.inv_mul_cancel_left (by simp) (by simp)]

end Cslib.Crypto.GGM
