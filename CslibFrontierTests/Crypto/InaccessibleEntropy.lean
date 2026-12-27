/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
import CslibFrontier.Crypto.Computational.InaccessibleEntropy.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Inaccessible Entropy and Hash-Pair Observation Encoding Tests

Consolidated tests for `encObservation` layout preservation, word sanitization, and
adversary-dependent vs fixed accessible-set separations.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.HashPair

open Cslib Cslib.Crypto.Pseudoentropy.HashPair Turing.MultiTapeTM
open Cslib.BitString Cslib.Probability

-- The record has precisely the previous right-nested word layout, including the unary index.
example {n count : ℕ} {Image : Type*} (encodeImage : Image ↪ List Bool)
    (observation : Observation n count Image) :
    encObservation encodeImage observation =
      encProd encBits (encProd encUnary (encProd encBits (encProd encBits encBits)))
        (encodeImage observation.image, observation.index.val, List.ofFn observation.matrix,
          List.ofFn observation.digest, List.ofFn observation.query) := rfl

-- Both the finite injective encoding and the sampler's arbitrary image map have the same body.
example {n count : ℕ} {Image : Type*} (encodeImage : Image ↪ List Bool)
    (observation : Observation n count Image) :
    encObservation encodeImage observation = encodeObservation encodeImage observation := rfl

-- A nonempty matrix and digest exercise all five fields, with two hash bits selected.
private def twoBitObservation : Observation 1 2 Bool where
  image := true
  index := 1
  matrix := ![true, false]
  digest := ![false, true]
  query := ![true]

example : encObservation encBool twoBitObservation =
    wordObservation [true] 1 [true, false] [false, true] [true] := rfl

-- At zero input width the query and matrix are empty, but the selected digest still has a bit.
private def emptyInputObservation : Observation 0 1 Bool where
  image := false
  index := 0
  matrix := Fin.elim0
  digest := ![false]
  query := Fin.elim0

example : encObservation encBool emptyInputObservation =
    wordObservation [false] 0 [] [false] [] := rfl

end CslibFrontierTests.Crypto.HashPair

end

section

namespace CslibFrontierTests.Crypto.InaccessibleEntropy

open Cslib Cslib.BitString.LinearHash Cslib.Crypto Cslib.Probability Finset Turing.MultiTapeTM

/- ### 1. Three-wise independence and prefix-collision conditioning -/

example (k n : ℕ) : IsKWiseIndependentHash 3 (BitString.LinearHash.affineHash (k := k) (n := n)) :=
  isThreeWiseIndependentHash_affineHash k n

example (k n r : ℕ) :
    IsKWiseIndependentHash 3
      (fun s x => prefixProj k r (BitString.LinearHash.affineHash (k := k) (n := n) s x)) :=
  isThreeWiseIndependentHash_prefixProj_affineHash k n r

/-- Concrete check of `toReal_map_adjustAffineSeed_eq` on `y = 11`, `y₀ = 00`, `s₀ = 0` at
`k = 2, n = 2, r = 1`: projecting onto the prefix-colliding seed subgroup doubles the uniform mass
of `s₀ = 0`. -/
theorem toReal_map_adjustAffineSeed_allOnes_zero :
    (((PMF.uniformOfFintype ((Fin 2 → BitString 2) × BitString 2)).map
      (adjustAffineSeed 1 ((fun _ : Fin 2 => true) + 0))) 0).toReal =
      2 * ((PMF.uniformOfFintype ((Fin 2 → BitString 2) × BitString 2)) 0).toReal := by
  have hy : (fun _ : Fin 2 => true) ≠ (0 : BitString 2) := by
    intro h
    cases congrFun h 0
  have hs₀ :
      prefixProj 2 1
        (BitString.LinearHash.affineHash (0 : (Fin 2 → BitString 2) × BitString 2)
          (fun _ => true)) =
      prefixProj 2 1
        (BitString.LinearHash.affineHash (0 : (Fin 2 → BitString 2) × BitString 2) 0) := by
    decide
  simpa only [Nat.min_eq_left (by decide : 1 ≤ 2), pow_one] using
    toReal_map_adjustAffineSeed_eq (k := 2) (n := 2) 1 hy hs₀

/- ### 2. Real vs. accessible entropy on a concrete 2-to-1 map -/

/-- Two-to-one projection dropping the second bit of `BitString 2`. -/
def firstBitProj (x : BitString 2) : BitString 1 := fun _ => x 0

example (A : BitString 2 → PMF (BitString 2)) :
    IsCollisionFinder firstBitProj (sanitizeCollisionFinder firstBitProj A) :=
  isCollisionFinder_sanitizeCollisionFinder firstBitProj A

/-- On `firstBitProj : BitString 2 → BitString 1` with singleton accessible sets `L x = {x}`,
every fiber has size `2`, so `le_conditionalEntropy_sub_accessibleSetExpectation` witnesses an
unconditional `1 / 2`-bit gap. -/
theorem firstBitProj_singleton_gap_ge_half :
    (1 / 2 : ℝ) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString 2)).map fun x =>
        (firstBitProj x, x)) -
        accessibleSetExpectation (fun x : BitString 2 => ({x} : Finset (BitString 2))) := by
  have hbound := le_conditionalEntropy_sub_accessibleSetExpectation firstBitProj
    (fun x => ({x} : Finset (BitString 2)))
    (fun x => mem_singleton_self x)
    (fun x z hz => by
      rw [mem_singleton.mp hz]
      exact self_mem_fiberSet firstBitProj x)
  have hfib (x : BitString 2) : #(fiberSet firstBitProj (firstBitProj x)) = 2 := by
    let flip1 : BitString 2 := Function.update x 1 (!x 1)
    have hne : x ≠ flip1 := by
      intro h
      have h1 := congrFun h 1
      simp only [flip1, Function.update_self] at h1
      cases x 1 <;> simp_all
    have hset : fiberSet firstBitProj (firstBitProj x) = {x, flip1} := by
      ext z
      simp only [fiberSet, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hz0
        have hz0' : z 0 = x 0 := congrFun hz0 0
        by_cases hz1 : z 1 = x 1
        · left
          funext i
          fin_cases i
          · exact hz0'
          · exact hz1
        · right
          funext i
          fin_cases i
          · change z 0 = flip1 0
            simpa only [flip1, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hz0'
          · change z 1 = flip1 1
            simp only [flip1, Function.update_self]
            cases hx1 : x 1 <;> cases hzv : z 1 <;> simp_all
      · rintro (rfl | rfl)
        · rfl
        · funext i
          simp only [firstBitProj, flip1, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [hset, card_pair hne]
  have hsdiff (x : BitString 2) :
      #(fiberSet firstBitProj (firstBitProj x) \ ({x} : Finset (BitString 2))) = 1 := by
    have hsub : ({x} : Finset (BitString 2)) ⊆ fiberSet firstBitProj (firstBitProj x) := by
      intro z hz
      rw [mem_singleton.mp hz]
      exact self_mem_fiberSet firstBitProj x
    rw [card_sdiff_of_subset hsub, hfib x, card_singleton]
  have hlhs : (∑ x : BitString 2, ((PMF.uniformOfFintype (BitString 2)) x).toReal *
      ((#(fiberSet firstBitProj (firstBitProj x) \ ({x} : Finset (BitString 2))) : ℝ) /
        #(fiberSet firstBitProj (firstBitProj x)))) = 1 / 2 := by
    simp only [hsdiff, hfib, Nat.cast_one, Nat.cast_ofNat, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ENNReal.toReal_inv, sum_const,
      card_univ, nsmul_eq_mul]
    norm_num
  linarith

/-- Declaring the entire fiber accessible (`L x = fiberSet F (F x)`) makes accessible expectation
equal to real conditional entropy, confirming that
`InaccessibleEntropyFamily.eventually_entropy_gap` (`1 / denom n > 0`) rejects the trivial
full-fiber choice. -/
theorem fullFiber_accessibleSetExpectation_eq_conditionalEntropy {α β : Type*}
    [Fintype α] [Nonempty α] [Finite β] [DecidableEq β] (F : α → β) :
    accessibleSetExpectation (fun x => fiberSet F (F x)) =
      PMF.conditionalEntropy ((PMF.uniformOfFintype α).map fun x => (F x, x)) :=
  expected_realSampleEntropy_eq_conditionalEntropy F

/- ### 3. Unconditional checks on the Rompel–HHRVW base construction for `g = id` -/

example :
    IsPPT encBits
      (rompelBaseInverter id id (fun n _ => pure (List.replicate n false))) :=
  isPPT_rompelBaseInverter .id' .id' (by ppt)

/-- The explicit composition behind `isPPT_rompelBaseInverter`, on a smaller inverter: sample,
call a parameterized adversary on prepared inputs, then post-process its answer. -/
example {A : ℕ → List Bool → ProbComp (List Bool)} (hA : IsPPT encBits A) :
    IsPPT encBits (fun n y => do
      let pad ← Cslib.BitString.sampleList n
      let raw ← A n (y ++ pad)
      return raw.take n) := by
  apply IsPPTOn.isPPT
  refine (ComputableInPolyTime.sampleList (by fun_prop)).bind_with ?_
  exact (hA.preprocess (by fun_prop) (by fun_prop)).bind_with
    (ComputableInPolyTime.isPPTOn (by fun_prop))

example (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (ProbComp.eval
      (accessibleEscapeGame (rompelBaseEvalWord id id)
        (fun k => rompelBaseInLen k k) (rompelAccessibleSet 0 id id) A n)) : ℝ) ≤
      4 * (Game.succProbability (ProbComp.eval
        (inversionGame id (rompelBaseInverter id id A) n)) : ℝ) := by
  simpa only [pow_zero, mul_one, id_eq] using
    rompelBase_escape_le_mul_inversion 0 id id A n (fun _ hw => hw)

example (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (ProbComp.eval
      (accessibleEscapeGame (rompelBaseEvalWord id id)
        (fun k => rompelBaseInLen k k) (rompelAccessibleSet 2 id id) A n)) : ℝ) ≤
      (4 * (n + 1 : ℝ) ^ 2) * (Game.succProbability (ProbComp.eval
        (inversionGame id (rompelBaseInverter id id A) n)) : ℝ) :=
  rompelBase_escape_le_mul_inversion 2 id id A n (fun _ hw => hw)

/-- Unconditional concrete check of `rompelBase_accessible_le_conditionalEntropy_sub` at `c = 0` on
`g = id` at `n = 2`: since `collisionProbability (uniformList 2) = 1 / 4 ≤ 1 / 2`, the Rompel base
hash has an unconditional real-vs-accessible entropy gap of at least `1 / 192` bits. -/
theorem rompelBase_id_two_entropy_gap :
    accessibleSetExpectation (rompelAccessibleSet 0 id id 2) ≤
      PMF.conditionalEntropy
        ((PMF.uniformOfFintype (BitString (rompelBaseInLen 2 2))).map fun b =>
          (wordToFinMap (rompelBaseInLen 2 2) (rompelBaseOutLen 2 2)
            (rompelBaseEvalWord id id 2) b, b)) -
        1 / 192 := by
  have hcoll : (4 * (2 : ℝ) ^ (0 * Nat.log 2 2) - 3) *
      PMF.collisionProbability ((Cslib.BitString.uniformList 2).map id) ≤ 1 / 2 := by
    rw [PMF.map_id, Cslib.BitString.uniformList,
      PMF.collisionProbability_map_of_injective _ _ List.ofFn_injective,
      PMF.collisionProbability_uniform]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hgap := rompelBase_accessible_le_conditionalEntropy_sub 0 id id 2 (by decide)
    (fun _ hw => hw) hcoll
  norm_num at hgap ⊢
  exact hgap

/-- Unconditional concrete check of `rompelBase_accessible_le_conditionalEntropy_sub` with
polynomial light-image threshold `c = 1` on `g = id` at `n = 8`: since `Nat.log 2 8 = 3 ≤ 8` and
`(4 * 2 ^ 3 - 3) * (1 / 256) = 29 / 256 ≤ 1 / 2`, all `4` separating truncation lengths contribute,
giving an unconditional `(3 + 1) / (64 * 9) = 1 / 144`-bit entropy gap (`4` times the `c = 0`
constant-threshold bound `1 / 576`). -/
theorem rompelBase_id_eight_polyThreshold_entropy_gap :
    accessibleSetExpectation (rompelAccessibleSet 1 id id 8) ≤
      PMF.conditionalEntropy
        ((PMF.uniformOfFintype (BitString (rompelBaseInLen 8 8))).map fun b =>
          (wordToFinMap (rompelBaseInLen 8 8) (rompelBaseOutLen 8 8)
            (rompelBaseEvalWord id id 8) b, b)) -
        1 / 144 := by
  have hlog : Nat.log 2 8 = 3 := by decide
  have hcoll : (4 * (2 : ℝ) ^ (1 * Nat.log 2 8) - 3) *
      PMF.collisionProbability ((Cslib.BitString.uniformList 8).map id) ≤ 1 / 2 := by
    rw [hlog, PMF.map_id, Cslib.BitString.uniformList,
      PMF.collisionProbability_map_of_injective _ _ List.ofFn_injective,
      PMF.collisionProbability_uniform]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hgap := rompelBase_accessible_le_conditionalEntropy_sub 1 id id 8
    (by rw [hlog]; decide) (fun _ hw => hw) hcoll
  rw [hlog] at hgap
  norm_num at hgap ⊢
  exact hgap

/- ### 4. Parallel repetition, entropy reduction, and candidate-grid endpoints -/

/-- At `t = 2` repetitions of `firstBitProj`, `realSampleEntropy` of `0` doubles from `1` bit to
`2` bits while singleton accessible log-cardinality remains `0`. -/
theorem repHashFin_two_firstBitProj_gap :
    realSampleEntropy (repHashFin 2 firstBitProj) (fun _ => (0 : BitString 2)) = 2 ∧
      Real.logb 2 #(repAccessibleSet 2 (fun x : BitString 2 => ({x} : Finset (BitString 2)))
        (fun _ => 0)) = 0 := by
  have hfib0 : #(fiberSet firstBitProj (firstBitProj 0)) = 2 := by decide
  constructor
  · rw [realSampleEntropy_repHashFin, Fin.sum_univ_two]
    simp only [realSampleEntropy, hfib0, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  · rw [logb_card_repAccessibleSet (fun x => singleton_nonempty x), Fin.sum_univ_two]
    simp only [card_singleton, Nat.cast_one, Real.logb_one, add_zero]

example :
    IsPPT encBits
      (repEscapeInverter id id (fun n _ => pure (List.replicate (n * n) false))) :=
  isPPT_repEscapeInverter .id' .id' (by ppt)

example (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (ProbComp.eval
      (accessibleEscapeGame
        (fun k => repEvalWord k k id)
        (fun k => k * k)
        (fun k => repBitAccessibleSet k k (fun z => {z})) A n)) : ℝ) ≤
      (dyadicSize n : ℝ) *
        (Game.succProbability (ProbComp.eval
          (accessibleEscapeGame (fun _ => id) id (fun _ z => {z})
            (repEscapeInverter id id A) n)) : ℝ) :=
  repEscape_le_dyadicSize_mul_escape id id (fun _ => id) (fun _ z => {z}) A n (fun _ hw => hw)

/-- Concrete `1`-bit and `3`-bit shrinkage checks on `shrunkHashOutLen 4 2 s`: `4 + 16 = 20` inner
input bits and `19` or `17` outer hash rows of width `2 + 16 + 4 = 22` give `437 → 438` bits at
`s = 1` and `391 → 394` bits at `s = 3`. -/
example : shrunkHashOutLen 4 2 1 + 1 = shrunkHashInLen 4 2 1 ∧ shrunkHashOutLen 4 2 1 = 437 :=
  ⟨shrunkHashOutLen_add_shrink (by decide : 1 ≤ inputHashInLen 4) 2, rfl⟩

example : shrunkHashOutLen 4 2 3 + 3 = shrunkHashInLen 4 2 3 ∧ shrunkHashOutLen 4 2 3 = 391 :=
  ⟨shrunkHashOutLen_add_shrink (by decide : 3 ≤ inputHashInLen 4) 2, rfl⟩

example :
    IsPPT encBits
      (shrunkHashEscapeInverter (fun n => n + 1) id (fun _ => 1) (fun _ _ => pure [])) :=
  isPPT_shrunkHashEscapeInverter (by fun_prop) .id' (.const 1) (by ppt)

example (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    let f₁ := wordToFinMap (n + 1) (n + 1) id
    (Game.succProbability (ProbComp.eval
      (randomCollisionGame
        (fun k => shrunkHashEvalWord (k + 1) (k + 1) id 1 1)
        (fun k => shrunkHashInLen (k + 1) (k + 1) 1) A n)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval
        (accessibleEscapeGame (fun _ => id) (fun k => k + 1) (fun _ z => {z})
          (shrunkHashEscapeInverter (fun k => k + 1) (fun k => k + 1) (fun _ => 1) A) n)) : ℝ) +
      ((PMF.uniformOfFintype (BitString (n + 1))).toOuterMeasure
        {z | (0 : ℝ) ≤ Real.logb 2 #({z} : Finset (BitString (n + 1)))}).toReal +
      (2 : ℝ) ^ ((0 : ℝ) - min ((1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (1 : ℕ) * (((PMF.uniformOfFintype (BitString (n + 1))).toOuterMeasure
          {z | realSampleEntropy f₁ z ≤ 0}).toReal +
        (2 : ℝ) ^ (min ((1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) - 0)) :=
  shrunkHash_randomCollision_le (fun k => k + 1) (fun _ => 1) (fun _ => 1)
    (fun _ => id) (fun _ z => {z}) A n (by dsimp only [inputHashInLen]; omega)
    (fun _ hw => hw) 0 0

example (G : ShrinkingCollisionGrid) (n q : ℕ) (raw : List Bool) :
    G.outLen n + G.shrinkLen n = G.inLen n ∧ 1 ≤ G.shrinkLen n ∧ n + 1 ≤ G.outLen n ∧
      1 ≤ G.gridCount n ∧ (G.evalGrid n q raw).length = G.outLen n :=
  ⟨G.outLen_add_shrink n, G.shrinkLen_pos n, G.le_outLen n, G.gridCount_pos n,
    G.length_evalGrid n q raw⟩

example {f : List Bool → List Bool} (hf : OneWay f) :
    Nonempty InaccessibleEntropyFamily ∧ Nonempty ShrinkingCollisionGrid :=
  ⟨hf.exists_inaccessibleEntropyFamily, hf.exists_shrinkingCollisionGrid⟩

/-- Client check of `OneWay.exists_rompelBase_logGap`: one fixed family `(inLen, outLen, evalWord)`
simultaneously achieves eventual entropy gap `1 * log₂ n / n` and `(7 / 2) * log₂ n / n` via two
accessible-set families against all uniform strict-PPT adversaries. -/
example {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ (inLen outLen : ℕ → ℕ) (evalWord : ℕ → List Bool → List Bool),
      ComputableInPolyTime inLen encUnary encUnary ∧
      ComputableInPolyTime outLen encUnary encUnary ∧
      (∃ accSet₁ : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)),
        ∃ N₁ : ℕ, ∀ n, N₁ ≤ n →
          accessibleSetExpectation (accSet₁ n) ≤
            PMF.conditionalEntropy
              ((PMF.uniformOfFintype (BitString (inLen n))).map fun z =>
                (wordToFinMap (inLen n) (outLen n) (evalWord n) z, z)) -
              Real.logb 2 n / n) ∧
      (∃ accSet₂ : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)),
        ∃ N₂ : ℕ, ∀ n, N₂ ≤ n →
          accessibleSetExpectation (accSet₂ n) ≤
            PMF.conditionalEntropy
              ((PMF.uniformOfFintype (BitString (inLen n))).map fun z =>
                (wordToFinMap (inLen n) (outLen n) (evalWord n) z, z)) -
              (7 / 2 : ℝ) * Real.logb 2 n / n) := by
  obtain ⟨inLen, outLen, evalWord, hIn, hOut, _, _, hall⟩ := hf.exists_rompelBase_logGap
  obtain ⟨accSet₁, _, _, ⟨N₁, hN₁⟩, _⟩ := hall 1 one_pos
  obtain ⟨accSet₂, _, _, ⟨N₂, hN₂⟩, _⟩ := hall (7 / 2) (by norm_num)
  exact ⟨inLen, outLen, evalWord, hIn, hOut,
    ⟨accSet₁, N₁, fun n hn => by simpa only [one_mul] using hN₁ n hn⟩,
    ⟨accSet₂, N₂, hN₂⟩⟩

/-- The input width of `F₀`: the `n`-bit preimage, the `n * m + n`-bit affine seed and the
`(Nat.log 2 n + 1)`-bit prefix field. -/
example (n m : ℕ) : rompelBaseInLen n m = n + (n * m + n) + (Nat.log 2 n + 1) := rfl

/- ### 5. Definition 3.9: word sanitization and adversary-dependent accessible sets -/

/-- `badEmptyAdv` outputs `[]` regardless of the `(n + 1)`-bit input, so it is not an
`IsWordCollisionFinder`, yet `sanitizeWordCollisionFinder` turns it into one while preserving
strict-PPT admissibility and `accessibleEscapeGame`. -/
def badEmptyAdv : ℕ → List Bool → ProbComp (List Bool) := fun _ _ => pure []

theorem not_isWordCollisionFinder_badEmptyAdv :
    ¬ IsWordCollisionFinder (fun n => n + 1) (fun _ w => w) badEmptyAdv := by
  intro h
  have h0 := h 0 [false] rfl [] (by simp [badEmptyAdv])
  exact absurd h0.1 (by decide)

example (n : ℕ) :
    IsWordCollisionFinder (fun k => k + 1) (fun _ w => w.take 1)
      (sanitizeWordCollisionFinder (fun k => k + 1) (fun _ w => w.take 1) badEmptyAdv) ∧
    IsCollisionFinder (wordToFinMap (n + 1) 1 (fun w => w.take 1))
      (fun z => (ProbComp.eval
        (sanitizeWordCollisionFinder (fun k => k + 1) (fun _ w => w.take 1) badEmptyAdv n
          (List.ofFn z))).map (BitString.ofList (n + 1))) ∧
    IsPPT encBits
      (sanitizeWordCollisionFinder (fun k => k + 1) (fun _ w => w.take 1) badEmptyAdv) ∧
    accessibleEscapeGame (fun _ w => w.take 1) (fun k => k + 1) (fun _ z => {z})
      (sanitizeWordCollisionFinder (fun k => k + 1) (fun _ w => w.take 1) badEmptyAdv) n =
      accessibleEscapeGame (fun _ w => w.take 1) (fun k => k + 1) (fun _ z => {z}) badEmptyAdv n :=
  ⟨isWordCollisionFinder_sanitizeWordCollisionFinder _ _ _,
    (isWordCollisionFinder_sanitizeWordCollisionFinder _ _ _).isCollisionFinder
      (outLen := fun _ => 1) n,
    isPPT_sanitizeWordCollisionFinder (by fun_prop)
      ((ComputableInPolyTime.snd encUnary encBits).bitsTakeWithInput (.const 1))
      (ComputableInPolyTime.const []).isPPT,
    accessibleEscapeGame_sanitizeWordCollisionFinder _ _ _ n fun _ => mem_singleton_self _⟩

/-- Two-bit conjunction `z 0 && z 1` has a `3`-element `false`-fiber, separating adversary-dependent
accessible sets ($\forall f, \exists L_f$ of size $\le 2$ with zero escape) from fixed accessible
sets ($\neg \exists L$ of size $\le 2$ with zero escape against all deterministic collision
finders). -/
def andTwoBits (z : BitString 2) : Bool := z 0 && z 1

theorem adversary_dependent_vs_fixed_accSet_andTwoBits :
    (∀ f : BitString 2 → BitString 2,
      ∃ L : BitString 2 → Finset (BitString 2),
        (∀ z, z ∈ L z) ∧ (∀ z, L z ⊆ fiberSet andTwoBits (andTwoBits z)) ∧
        (∀ z, #(L z) ≤ 2) ∧ (∀ z, andTwoBits (f z) = andTwoBits z → f z ∈ L z)) ∧
    ¬ ∃ L : BitString 2 → Finset (BitString 2),
        (∀ z, #(L z) ≤ 2) ∧
        ∀ f : BitString 2 → BitString 2,
          (∀ z, andTwoBits (f z) = andTwoBits z) → ∀ z, f z ∈ L z := by
  constructor
  · intro f
    refine ⟨fun z => insert z ((fiberSet andTwoBits (andTwoBits z)).filter (· = f z)),
      fun z => mem_insert_self _ _, fun z x hx => ?_, fun z => ?_, fun z hcol => ?_⟩
    · rcases mem_insert.mp hx with rfl | hmem
      · exact self_mem_fiberSet andTwoBits x
      · exact (mem_filter.mp hmem).1
    · refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      have hsub : (fiberSet andTwoBits (andTwoBits z)).filter (· = f z) ⊆ {f z} :=
        fun u hu => mem_singleton.mpr (mem_filter.mp hu).2
      exact (card_le_card hsub).trans (by simp)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_fiberSet _ _ _ |>.mpr hcol, rfl⟩)
  · rintro ⟨L, hcard, hall⟩
    have hfib : #(fiberSet andTwoBits (andTwoBits 0)) = 3 := by decide
    have hlt : #(L 0) < #(fiberSet andTwoBits (andTwoBits 0)) := by
      have := hcard 0
      omega
    obtain ⟨w, hw_fib, hw_notMem⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hw_eq : andTwoBits w = andTwoBits 0 := (mem_fiberSet _ _ _).mp hw_fib
    let f : BitString 2 → BitString 2 := fun z => if z = 0 then w else z
    have hf_col : ∀ z, andTwoBits (f z) = andTwoBits z := fun z => by
      dsimp only [f]
      split_ifs with hz
      · subst hz; exact hw_eq
      · rfl
    have hmem := hall f hf_col 0
    simp only [f, ↓reduceIte] at hmem
    exact hw_notMem hmem

/- ### 6. Concrete bounds, finite-control transfers, `< 1` regimes, and sharpness -/

section ConcreteBoundsTests

open Cslib.Probability.ControlTime
open scoped BigOperators ENNReal NNReal

private theorem drop_one_flipHeadBit (w : List Bool) :
    (flipHeadBit w).drop 1 = w.drop 1 := by
  cases w with
  | nil => rfl
  | cons _ _ => rfl

-- Concrete sharpness and `Game.SuccWithin.not_of_lt` refutations (`= 1` / `≥ 1/2` breaks).
example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (accessibleEscapeGame (fun _ w => w.drop 1) (fun k => k + 1)
        (fun _ z => ({z} : Finset (BitString _))) flipHeadBitFinder n)) = 1 ∧
      Game.succProbability (ProbComp.eval
        (accessibleEscapeGame (fun _ w => w.drop 1) (fun k => k + 1)
          (fun k z =>
            fiberSet (wordToFinMap (k + 1) k (fun w => w.drop 1))
              (wordToFinMap (k + 1) k (fun w => w.drop 1) z))
          flipHeadBitFinder n)) = 0 ∧
      Game.succProbability (ProbComp.eval
        (randomCollisionGame (fun _ w => w.drop 1) (fun k => k + 1)
          flipHeadBitFinder n)) = 1 :=
  ⟨succProbability_accessibleEscapeGame_singleton_flipHead_eq_one _ _ (by omega)
      (fun w _ => drop_one_flipHeadBit w),
    succProbability_accessibleEscapeGame_fullFiber_eq_zero _ _ _ flipHeadBitFinder n,
    succProbability_randomCollisionGame_flipHead_eq_one _ _ (by omega)
      (fun w _ => drop_one_flipHeadBit w)⟩

example :
    ¬ Game.SuccWithin
        (fun A n => ProbComp.eval
          (accessibleEscapeGame (fun _ w => w.drop 1) (fun k => k + 1)
            (fun _ z => ({z} : Finset (BitString _))) A n))
        WithinSecondPreimageControl (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun A n => ProbComp.eval
          (randomCollisionGame (fun _ w => w.drop 1) (fun k => k + 1) A n))
        WithinSecondPreimageControl (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, _, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_flipHeadBitFinder
  refine ⟨Game.SuccWithin.not_of_lt 0 B flipHeadBitFinder (hw 0) ?_,
    Game.SuccWithin.not_of_lt 0 B flipHeadBitFinder (hw 0) ?_⟩
  · rw [succProbability_accessibleEscapeGame_singleton_flipHead_eq_one (fun _ w => w.drop 1)
      (fun k => k + 1) (n := 0) (by omega) (fun w _ => drop_one_flipHeadBit w)]
    norm_num
  · rw [succProbability_randomCollisionGame_flipHead_eq_one (fun _ w => w.drop 1)
      (fun k => k + 1) (n := 0) (by omega) (fun w _ => drop_one_flipHeadBit w)]
    norm_num

example :
    ¬ Game.SuccWithin
        (fun A n => ProbComp.eval (randomCollisionGame (fun _ w => w.drop 1) (fun _ => 2) A n))
        WithinSecondPreimageControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨B, _, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_pairCollisionInverter [false, false] [true, false])
  have hge := le_succProbability_randomCollisionGame_pair (fun _ w => w.drop 1) (fun _ => 2) 0
    (z₀ := [false, false]) (z₁ := [true, false]) (by decide) rfl rfl rfl
  exact Game.SuccWithin.not_of_lt 0 B
    (pairCollisionInverter [false, false] [true, false]) (hw 0)
    (lt_of_lt_of_le (by norm_num) hge)

example (G : ShrinkingCollisionGrid) :
    Game.succProbability (ProbComp.eval
      (targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true)
        treeOverflowFinder 0)) = 1 ∧
      ¬ Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true) A n))
        WithinTargetCollisionControl (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one
    (rompelCompression G).eval (rompelCompression G).keyLen (rompelCompression G).blockLen 0,
    ?_⟩
  let adv : TargetCollisionFinder :=
    { choose := fun _ => pure ([false, false], [])
      find := fun _ _ _ => pure [false, true] }
  obtain ⟨B₁, _, hw₁⟩ :=
    exists_withinControlProfile_of_isPPTOn (ComputableInPolyTime.const ([false, false], [])).isPPTOn
  obtain ⟨B₂, _, hw₂⟩ :=
    exists_withinControlProfile_of_isPPTOn
      (ComputableInPolyTime.const (encIn := encProd encUnary (encProd encBits encBits))
        [false, true]).isPPTOn
  exact Game.SuccWithin.not_of_lt 0 (B₁, B₂) adv
    (by unfold WithinTargetCollisionControl; exact ⟨hw₁ 0, hw₂ 0⟩) <| by
    have hgame : targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true)
        adv 0 =
      targetCollisionGame (fun m => (m + 1) * (rompelCompression G).keyLen m)
        (uowhfTreeHash (rompelCompression G).eval (rompelCompression G).keyLen
          (rompelCompression G).blockLen) (fun _ _ => true) treeOverflowFinder 0 := by
      simp only [targetCollisionGame, adv, treeOverflowFinder_choose, treeOverflowFinder_find]
      rfl
    rw [hgame, succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one
      (rompelCompression G).eval (rompelCompression G).keyLen (rompelCompression G).blockLen 0]
    norm_num

private def dropOneGapData : FixedWidthGapFamilyData where
  inLen := fun k => k + 1
  outLen := id
  denom := fun _ => 1
  evalWord := fun _ w => w.drop 1
  polyTime_inLen := by fun_prop
  polyTime_outLen := .id'
  polyTime_denom := .const 1
  denom_pos := fun _ => le_rfl
  polyTime_evalWord := (ComputableInPolyTime.snd _ _).bitsDropWithInput (.const 1)
  length_evalWord := fun n z hz => by simp [hz]

private theorem dropOneGapData_conditionalEntropy (n : ℕ) :
    PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (n + 1))).map fun z =>
      (wordToFinMap (n + 1) n (fun w => w.drop 1) z, z)) = 1 := by
  rw [← expected_realSampleEntropy_eq_conditionalEntropy]
  have hfib (z : BitString (n + 1)) :
      #(fiberSet (wordToFinMap (n + 1) n (fun w => w.drop 1))
        (wordToFinMap (n + 1) n (fun w => w.drop 1) z)) = 2 := by
    let z' : BitString (n + 1) := Function.update z 0 (!z 0)
    have hne : z ≠ z' := fun h => by
      have h0 := congrFun h 0
      simp only [z', Function.update_self] at h0
      cases z 0 <;> simp_all
    have hset : fiberSet (wordToFinMap (n + 1) n (fun w => w.drop 1))
        (wordToFinMap (n + 1) n (fun w => w.drop 1) z) = {z, z'} := by
      ext x
      simp only [mem_fiberSet, mem_insert, mem_singleton, wordToFinMap]
      have hget (w : BitString (n + 1)) (i : Fin n) :
          BitString.ofList n ((List.ofFn w).drop 1) i = w i.succ := by
        simp [BitString.ofList, List.getD_eq_getElem?_getD]
      constructor
      · intro hx
        have hsucc : ∀ i : Fin n, x i.succ = z i.succ := fun i => by
          simpa only [hget] using congrFun hx i
        by_cases h0 : x 0 = z 0
        · exact Or.inl (funext (Fin.cases h0 hsucc))
        · refine Or.inr (funext (Fin.cases ?_ fun i => ?_))
          · simp only [z', Function.update_self]
            cases hx0 : x 0 <;> cases hz0 : z 0 <;> simp_all
          · simp only [z', Function.update_of_ne (Fin.succ_ne_zero i), hsucc i]
      · rintro (rfl | rfl)
        · rfl
        · funext i
          simp only [hget, z', Function.update_of_ne (Fin.succ_ne_zero i)]
    rw [hset, card_pair hne]
  have hsum1 :
      (∑ z : BitString (n + 1),
        ((PMF.uniformOfFintype (BitString (n + 1))) z).toReal) = 1 := by
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  simp only [realSampleEntropy, hfib, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact hsum1

-- Concrete non-vacuity instantiation of `ampConcreteGoodIdx_lt_ampGridCount` and
-- `succProbability_randomCollisionGame_amp_le` on `evalWord _ w := w.drop 1` without
-- assuming asymptotic inaccessible-entropy hardness.
example (n : ℕ) (B : ℕ → List Bool → ProbComp (List Bool)) :
    ampConcreteGoodIdx dropOneGapData (fun _ z => {z}) n < ampGridCount dropOneGapData n ∧
    Game.succProbability (ProbComp.eval
      (randomCollisionGame
        (fun k => shrunkHashEvalWord (ampRepInLen dropOneGapData k)
          (ampRepOutLen dropOneGapData k) (ampRepEvalWord dropOneGapData k)
          (ampConcreteGoodIdx dropOneGapData (fun _ z => {z}) k * ampSlack dropOneGapData k)
          (ampShrinkLen k))
        (fun k => shrunkHashInLen (ampRepInLen dropOneGapData k)
          (ampRepOutLen dropOneGapData k) (ampShrinkLen k)) B n)) ≤
      (dyadicSize (ampReps dropOneGapData n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (accessibleEscapeGame dropOneGapData.evalWord dropOneGapData.inLen
            (fun _ z => {z})
            (repEscapeInverter (ampReps dropOneGapData) dropOneGapData.inLen
              (shrunkHashEscapeInverter
                (fun k => ampReps dropOneGapData k * dropOneGapData.inLen k)
                (fun k => ampReps dropOneGapData k * dropOneGapData.outLen k)
                ampShrinkLen B)) n)) +
      ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  have hgap : accessibleSetExpectation (fun z : BitString (n + 1) => ({z} : Finset _)) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (n + 1))).map fun z =>
        (wordToFinMap (n + 1) n (fun w => w.drop 1) z, z)) -
        1 / (dropOneGapData.denom n : ℝ) := by
    rw [dropOneGapData_conditionalEntropy n]
    simp [accessibleSetExpectation, dropOneGapData]
  exact ⟨ampConcreteGoodIdx_lt_ampGridCount dropOneGapData (fun _ z => {z}) n,
    succProbability_randomCollisionGame_amp_le dropOneGapData (fun _ z => {z})
      (fun z => mem_singleton_self z) hgap B⟩

-- Concrete instantiation of `succWithin_randomCollisionGame_ampShrunkHash_controlWithin` on
-- `dropOneGapData` without asymptotic hardness.
example :
    ∃ _ _ c₁ d₁ _ _ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (ampRepInLen dropOneGapData k)
              (ampRepOutLen dropOneGapData k) (ampRepEvalWord dropOneGapData k)
              (ampConcreteGoodIdx dropOneGapData (fun _ z => {z}) k * ampSlack dropOneGapData k)
              (ampShrinkLen k))
            (fun k => shrunkHashInLen (ampRepInLen dropOneGapData k)
              (ampRepOutLen dropOneGapData k) (ampShrinkLen k)) B n))
        WithinSecondPreimageControl
        fun n _ =>
          if n < 0 then 1
          else (dyadicSize (ampReps dropOneGapData n) : ℝ≥0) * 1 +
            ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  have hgap : ∀ n, 0 ≤ n →
      accessibleSetExpectation (fun z : BitString (n + 1) => ({z} : Finset _)) ≤
        PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (n + 1))).map fun z =>
          (wordToFinMap (n + 1) n (fun w => w.drop 1) z, z)) -
          1 / (dropOneGapData.denom n : ℝ) := fun n _ => by
    rw [dropOneGapData_conditionalEntropy n]
    simp [accessibleSetExpectation, dropOneGapData]
  exact succWithin_randomCollisionGame_ampShrunkHash_controlWithin dropOneGapData (N₀ := 0)
    (fun _ _ z => mem_singleton_self z) hgap
    (ε := fun _ _ => 1) (fun _ _ _ _ => Game.succProbability_le_one _)

/-- Negative test: `dropOneGapData` (`evalWord _ w := w.drop 1`, `denom _ := 1`) cannot inhabit
`AdversaryInaccessibleEntropyFamily`, confirming that `succProbability_randomCollisionGame_amp_le`
and `succWithin_randomCollisionGame_ampShrunkHash_controlWithin` hold without asymptotic
inaccessible-entropy hardness. -/
theorem not_exists_adversaryInaccessibleEntropyFamily_dropOneGapData :
    ¬ ∃ F : AdversaryInaccessibleEntropyFamily,
      F.toFixedWidthGapFamilyData = dropOneGapData := by
  rintro ⟨⟨_, hcf⟩, rfl⟩
  have hwf : IsWordCollisionFinder dropOneGapData.inLen dropOneGapData.evalWord
      flipHeadBitFinder := fun n zWord hz raw hraw => by
    simp only [flipHeadBitFinder, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hraw
    subst hraw
    have hne : zWord ≠ [] := List.ne_nil_of_length_pos (by simp [dropOneGapData] at hz; omega)
    exact ⟨(length_flipHeadBit_of_ne_nil hne).trans hz, drop_one_flipHeadBit zWord⟩
  obtain ⟨accSet, hself, _, ⟨N₀, hN₀⟩, hesc⟩ :=
    hcf flipHeadBitFinder isPPT_flipHeadBitFinder hwf
  refine not_negligible_const (c := 1) one_ne_zero
    (negligible_of_eventually_le hesc (Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩))
  have hsum0 : accessibleSetExpectation (accSet n) = 0 :=
    le_antisymm (by
      have h : accessibleSetExpectation (accSet n) ≤
          PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (n + 1))).map fun z =>
            (wordToFinMap (n + 1) n (fun w => w.drop 1) z, z)) - 1 / ((1 : ℕ) : ℝ) := hN₀ n hn
      rw [dropOneGapData_conditionalEntropy n, Nat.cast_one] at h
      linarith)
      (accessibleSetExpectation_nonneg _)
  have hterm0 : ∀ z : BitString (n + 1), Real.logb 2 #(accSet n z) = 0 := fun z => by
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast card_pos.mpr ⟨x, hself n x⟩))).mp
      hsum0 z (mem_univ z)
    have hpos : (0 : ℝ) < ((PMF.uniformOfFintype (BitString (n + 1))) z).toReal := by
      simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    exact (mul_eq_zero.mp hmem).resolve_left hpos.ne'
  have hnotMem (z : BitString (n + 1)) :
      BitString.ofList (n + 1) (flipHeadBit (List.ofFn z)) ∉ accSet n z := fun hm => by
    have hne : z ≠ BitString.ofList (n + 1) (flipHeadBit (List.ofFn z)) := fun heq => by
      have hlist := congrArg List.ofFn heq
      have hnn : (List.ofFn z : List Bool) ≠ [] := List.ne_nil_of_length_pos (by simp)
      rw [BitString.ofFn_ofList
        ((length_flipHeadBit_of_ne_nil hnn).trans List.length_ofFn)] at hlist
      exact flipHeadBit_ne_self (List.ofFn z) hlist.symm
    have hsub : ({z, BitString.ofList (n + 1) (flipHeadBit (List.ofFn z))} : Finset _) ⊆
        accSet n z := fun w hw => by
      rcases mem_insert.mp hw with h | hw'
      · exact h ▸ hself n z
      · exact mem_singleton.mp hw' ▸ hm
    have hge1 : (1 : ℝ) ≤ Real.logb 2 #(accSet n z) :=
      (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_le
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast (card_pair hne).symm.trans_le (card_le_card hsub)))
    linarith [hterm0 z]
  exact (succProbability_accessibleEscapeGame_flipHead_eq_one dropOneGapData.evalWord accSet
    (by simp only [dropOneGapData]; omega) (fun z => drop_one_flipHeadBit (List.ofFn z))
    hnotMem).ge

private def dropOneGridData : ShrinkingGridData where
  inLen := fun n => n + 2
  outLen := fun n => n + 1
  shrinkLen := fun _ => 1
  gridCount := fun _ => 1
  evalGrid := fun n _ raw => BitString.listRow (n + 1) 0 (raw.drop 1)
  polyTime_inLen := by fun_prop
  polyTime_outLen := by fun_prop
  polyTime_shrinkLen := .const 1
  polyTime_gridCount := .const 1
  polyTime_evalGrid :=
    ComputableInPolyTime.bitsRowWithInput
      ((ComputableInPolyTime.fst encUnary (encProd encUnary encBits)).unary_add' (.const 1))
      (.const 0)
      (((ComputableInPolyTime.snd encUnary (encProd encUnary encBits)).snd').bitsDropWithInput
        (.const 1))
  gridCount_pos := fun _ => le_rfl
  shrinkLen_pos := fun _ => le_rfl
  le_outLen := fun _ => le_rfl
  outLen_add_shrink := fun _ => rfl
  length_evalGrid := fun n _ _ => BitString.length_listRow (n + 1) 0 _

-- Concrete non-vacuity instantiation of `succProbability_targetCollisionGame_rompelCompression_le`
-- and `succProbability_targetCollisionGame_rompelHash_le` on `dropOneGridData` without assuming
-- asymptotic `ShrinkingCollisionGrid` hardness.
example :
    let adv : TargetCollisionFinder :=
      { choose := fun _ => pure ([false], [])
        find := fun _ _ _ => pure [true] }
    Game.succProbability (ProbComp.eval
      (targetCollisionGame (rompelCompression dropOneGridData).keyLen
        (rompelCompression dropOneGridData).eval
        (rompelCompression dropOneGridData).validInput adv 1)) ≤
      (dyadicSize (dropOneGridData.gridCount 1) *
        dyadicSize (rompelCascadeSteps dropOneGridData 1) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (randomCollisionGame (fun k => dropOneGridData.evalGrid k 0) dropOneGridData.inLen
            (rompelCompressionInverter dropOneGridData adv) 1)) ∧
    Game.succProbability (ProbComp.eval
      (targetCollisionGame (rompelHash dropOneGridData).keyLen
        (rompelHash dropOneGridData).eval (fun _ _ => true) adv 1)) ≤
      (dyadicSize ((1 + 1) * 1) * dyadicSize (dropOneGridData.gridCount 1) *
        dyadicSize (rompelCascadeSteps dropOneGridData 1) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (randomCollisionGame (fun k => dropOneGridData.evalGrid k 0) dropOneGridData.inLen
            (rompelHashInverter dropOneGridData (fun _ => 1) adv) 1)) := by
  intro adv
  have hmsg : adv.WithinMsgLen (rompelHash dropOneGridData).keyLen 1 (1, 2 ^ 1 - 1) := by
    refine ⟨fun choice hc => ?_, fun choice hc K _ m₁ hm₁ => ?_⟩
    · simp only [adv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      subst hc; decide
    · simp only [adv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm₁
      subst hm₁; decide
  exact ⟨succProbability_targetCollisionGame_rompelCompression_le dropOneGridData adv (by decide),
    succProbability_targetCollisionGame_rompelHash_le dropOneGridData (maxBlocks := fun _ => 1)
      adv (by decide) (by decide) (by decide) hmsg⟩

/-- Negative test: `dropOneGridData` cannot inhabit `ShrinkingCollisionGrid` because
`flipHeadBitFinder` wins `randomCollisionGame` with probability `1` on every candidate,
confirming that `succProbability_targetCollisionGame_rompelCompression_le` and
`succProbability_targetCollisionGame_rompelHash_le` hold without asymptotic hardness. -/
theorem not_exists_shrinkingCollisionGrid_dropOneGridData :
    ¬ ∃ G : ShrinkingCollisionGrid, G.toShrinkingGridData = dropOneGridData := by
  rintro ⟨⟨_, hgood⟩, rfl⟩
  obtain ⟨goodIdx, _, hneg⟩ := hgood flipHeadBitFinder isPPT_flipHeadBitFinder
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (hneg.congr fun n => ?_)
  exact succProbability_randomCollisionGame_flipHead_eq_one
    (fun k => dropOneGridData.evalGrid k (goodIdx k)) dropOneGridData.inLen
    (by simp only [dropOneGridData]; omega)
    fun w _ => congrArg (BitString.listRow (n + 1) 0) (drop_one_flipHeadBit w)

-- Direct composition of `succWithin_accessibleEscapeGame_rompelBase_controlWithin` with
-- `succWithin_randomCollisionGame_ampShrunkHash_controlWithin` on `g = id` (which is not `OneWay`),
-- exercising the unbundled `FixedWidthGapFamilyData` carrier end-to-end.
example :
    let F : FixedWidthGapFamilyData :=
      { inLen := fun k => rompelBaseInLen k k
        outLen := fun k => rompelBaseOutLen k k
        denom := fun k => 64 * (k + 1)
        evalWord := rompelBaseEvalWord id id
        polyTime_inLen := by unfold rompelBaseInLen rompelSeedWidth; fun_prop
        polyTime_outLen := by unfold rompelBaseOutLen rompelSeedWidth; fun_prop
        polyTime_denom := by fun_prop
        denom_pos := fun _ => by omega
        polyTime_evalWord := computableInPolyTime_rompelBaseEvalWord .id' .id'
        length_evalWord := fun n z _ => length_rompelBaseEvalWord id id n z }
    ∃ _ _ c₁ d₁ _ _ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (ampRepInLen F k) (ampRepOutLen F k)
              (ampRepEvalWord F k)
              (ampConcreteGoodIdx F (rompelAccessibleSet 0 id id) k * ampSlack F k)
              (ampShrinkLen k))
            (fun k => shrunkHashInLen (ampRepInLen F k) (ampRepOutLen F k) (ampShrinkLen k))
            B n))
        WithinSecondPreimageControl
        fun n _ =>
          if n < 1 then 1
          else (dyadicSize (ampReps F n) : ℝ≥0) * (((4 * (n + 1) ^ 0 : ℕ) : ℝ≥0) * 1) +
            ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  intro F
  obtain ⟨_, _, _, _, _, _, hEsc⟩ :=
    succWithin_accessibleEscapeGame_rompelBase_controlWithin (c₀ := 0) (g := id) (outLen := id)
      .id' (fun _ _ hw => hw) (ε := fun _ _ => 1) (fun _ _ _ _ => Game.succProbability_le_one _)
  have hgap : ∀ n, 1 ≤ n →
      accessibleSetExpectation (rompelAccessibleSet 0 id id n) ≤
        PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
          (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) -
          1 / (F.denom n : ℝ) := fun n hn => by
    have hcoll : (4 * (2 : ℝ) ^ (0 * Nat.log 2 n) - 3) *
        PMF.collisionProbability ((Cslib.BitString.uniformList n).map id) ≤ 1 / 2 := by
      rw [PMF.map_id, Cslib.BitString.uniformList,
        PMF.collisionProbability_map_of_injective _ _ List.ofFn_injective,
        PMF.collisionProbability_uniform]
      simp only [zero_mul, pow_zero, mul_one, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hn : 2 ^ 1 ≤ 2 ^ n)
      rw [show (4 : ℝ) - 3 = 1 by norm_num, one_mul, one_div]
      exact inv_le_inv₀ (by positivity) (by norm_num) |>.mpr h2
    have h := rompelBase_accessible_le_conditionalEntropy_sub 0 id id n (by omega)
      (fun _ hw => hw) hcoll
    simpa only [F, id_eq, Nat.cast_zero, zero_mul, zero_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one] using h
  exact succWithin_randomCollisionGame_ampShrunkHash_controlWithin F (N₀ := 1)
    (fun n _ z => self_mem_rompelAccessibleSet 0 id id n z) hgap hEsc

end ConcreteBoundsTests

end CslibFrontierTests.Crypto.InaccessibleEntropy

end
