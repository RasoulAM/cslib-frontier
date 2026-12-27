/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SchnorrGuessing
import CslibFrontier.Crypto.Protocols.BBS04GroupSig
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.View
import CslibFrontier.Crypto.Protocols.SigmaProtocol.DualKeyEqualPlaintexts
import CslibFrontier.Crypto.Protocols.SigmaProtocol.EqualPlaintexts
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Guessing
import CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.NormNum.Prime

/-!
# Sigma-protocol construction, BBS04 group-signature, and soundness tests
-/

set_option linter.privateModule false

/-!
## Tests for Sigma protocols

Concrete runs over the group `ZMod 11` and over the subgroup of order `11` in `(ZMod 23)ˣ`,
written additively. Each block checks honest conversations, runs the witness extractor on two
conversations with a common commitment, and applies the simulator theorems to the instance.
The protocol definitions are noncomputable only through their distributions; verification and
extraction evaluate by `decide`.
-/

section

namespace CslibFrontierTests.Crypto.SigmaProtocol

open Cslib Cslib.Probability Cslib.Crypto.Protocols SigmaProtocol

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Challenges are all of `ZMod 11`. -/
abbrev ι : ZMod 11 ↪ ZMod 11 := Function.Embedding.refl _

/-! ### Schnorr in `ZMod 11`

The generator is `2`, the witness `7`, and the statement `7 • 2 = 3`. With commitment
randomness `5`, the commitment is `10`; the challenges `3` and `6` get the responses `4` and
`3`. -/

example : (7 : ZMod 11) • (2 : ZMod 11) = 3 := by decide

example : (schnorr ι (2 : ZMod 11)).Accepts 3 10 3 4 := by decide
example : (schnorr ι (2 : ZMod 11)).Accepts 3 10 6 3 := by decide
example : ¬(schnorr ι (2 : ZMod 11)).Accepts 3 10 6 4 := by decide

/-- The extractor recovers the witness `7`. -/
example : linearExtract ι (3 : ZMod 11) (10 : ZMod 11) 3 (4 : ZMod 11) 6 3 = 7 := by
  decide +kernel

/-- Special soundness certifies the extracted value without computing it. -/
example : linearExtract ι (3 : ZMod 11) (10 : ZMod 11) 3 (4 : ZMod 11) 6 3 • (2 : ZMod 11) = 3 :=
  schnorr_specialSoundness _ _ _ _ _ _ (by decide) (by decide) (by decide)

/-- The simulator, at challenge `3` for the statement `3`, can output the response `4` with the
commitment `4 • 2 - 3 • 3 = 10`, and that conversation is accepting. -/
example : ((10 : ZMod 11), (4 : ZMod 11)) ∈
    (linearSimulate (fun _ : ZMod 11 => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι
      3 3).support :=
  (PMF.mem_support_map_iff _ _ _).mpr ⟨4, PMF.mem_support_uniformOfFintype 4, by decide⟩

/-- At every challenge and under a uniform challenge, the simulation has the honest law for the
witness `7`. -/
example (c : ZMod 11) :
    linearSimulate (fun _ : ZMod 11 => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι 3 c =
      (schnorr ι (2 : ZMod 11)).transcript 7 3 c ∧
    (schnorr ι (2 : ZMod 11)).conversation 7 3 = do
      let c ← PMF.uniformOfFintype (ZMod 11)
      let tz ← linearSimulate (fun _ : ZMod 11 => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2)
        id ι 3 c
      return (tz.1, c, tz.2) :=
  ⟨schnorr_specialHVZK.transcript_eq 7 3 (by decide) c,
   schnorr_specialHVZK.conversation_eq (by decide)⟩

/-! ### Schnorr in the subgroup of order `11` of `(ZMod 23)ˣ`

The `11`th roots of unity form a multiplicative group of prime order `11`; `Additive` turns it
into a `ZMod 11`-module, in which `α • g` is `g ^ α`. The generator is `2`, and the statement is
`2 ^ 7 = 13`. With commitment randomness `5` the commitment is `2 ^ 5 = 9`, and the responses to
the challenges `3` and `6` are `4` and `3`, as before. -/

/-- The subgroup of `11`th roots of unity in `(ZMod 23)ˣ`. -/
abbrev Roots : Subgroup (ZMod 23)ˣ := (powMonoidHom 11 : (ZMod 23)ˣ →* (ZMod 23)ˣ).ker

/-- The roots of unity, written additively. -/
abbrev G := Additive Roots

local instance : Module (ZMod 11) G := AddCommGroup.zmodModule (by decide)

/-- The root of unity `a`, as an element of `G`. -/
def root (a : ℕ) (ha : Nat.Coprime a 23 := by decide)
    (h : ZMod.unitOfCoprime a ha ∈ Roots := by decide) : G :=
  Additive.ofMul ⟨ZMod.unitOfCoprime a ha, h⟩

example : (7 : ZMod 11) • root 2 = root 13 := by decide

example : (schnorr ι (root 2)).Accepts (root 13) (root 9) 3 4 := by decide
example : (schnorr ι (root 2)).Accepts (root 13) (root 9) 6 3 := by decide

/-- The extractor recovers the discrete logarithm `7` of `13` to the base `2`. -/
example : linearExtract ι (root 13) (root 9) 3 (4 : ZMod 11) 6 3 = 7 := by decide +kernel

example (c : ZMod 11) :
    linearExtract ι (root 13) (root 9) 3 (4 : ZMod 11) 6 3 • root 2 = root 13 ∧
    linearSimulate (fun _ : G => LinearMap.toSpanSingleton (ZMod 11) G (root 2)) id ι (root 13)
      c = (schnorr ι (root 2)).transcript 7 (root 13) c :=
  ⟨schnorr_specialSoundness _ _ _ _ _ _ (by decide) (by decide) (by decide),
   schnorr_specialHVZK.transcript_eq 7 _ (by decide) c⟩

/-! ### Okamoto and Chaum–Pedersen in `ZMod 11`

Okamoto: `3 • 2 + 4 • 5 = 4`; randomness `(1, 2)` gives the commitment `1`, and the challenges
`3` and `5` get `(10, 3)` and `(5, 0)`. Chaum–Pedersen: `(3, 8, 1)` is a Diffie–Hellman triple
for the base `2` with witness `4`; randomness `6` gives the commitment `(1, 7)`, and the
challenges `2` and `7` get `3` and `1`. -/

example : (okamoto ι (2 : ZMod 11) 5).Accepts 4 1 3 (10, 3) := by decide
example : (okamoto ι (2 : ZMod 11) 5).Accepts 4 1 5 (5, 0) := by decide
example : linearExtract ι (4 : ZMod 11) (1 : ZMod 11) 3 ((10, 3) : ZMod 11 × ZMod 11) 5 (5, 0) =
    (3, 4) := by
  decide +kernel

example : (chaumPedersen ι (2 : ZMod 11)).Accepts (3, 8, 1) (1, 7) 2 3 := by decide
example : (chaumPedersen ι (2 : ZMod 11)).Accepts (3, 8, 1) (1, 7) 7 1 := by decide
example : linearExtract ι ((3, 8, 1) : ZMod 11 × ZMod 11 × ZMod 11) ((1, 7) : ZMod 11 × ZMod 11)
    2 (3 : ZMod 11) 7 1 = 4 := by
  decide +kernel

/-- Fixed-challenge and adaptive interactive witness indistinguishability for Okamoto in
`ZMod 11` (`(4, 1)` and `(1, 2)` both represent `7` under generators `1, 3`). -/
example (c : ZMod 11) :
    (okamoto ι (1 : ZMod 11) 3).transcript (4, 1) 7 c =
      (okamoto ι (1 : ZMod 11) 3).transcript (1, 2) 7 c :=
  okamoto_specialHVZK.transcript_eq_of_rel (by decide) (by decide) c

example (kernel : ZMod 11 → PMF (ZMod 11 × Bool)) :
    (((okamoto ι (1 : ZMod 11) 3).commit (4, 1) 7).bind fun ts => (kernel ts.1).map fun cr =>
      (ts.1, cr.1, (okamoto ι (1 : ZMod 11) 3).respond (4, 1) 7 ts.2 cr.1, cr.2)) =
    ((okamoto ι (1 : ZMod 11) 3).commit (1, 2) 7).bind fun ts => (kernel ts.1).map fun cr =>
      (ts.1, cr.1, (okamoto ι (1 : ZMod 11) 3).respond (1, 2) 7 ts.2 cr.1, cr.2) :=
  okamoto_specialHVZK.bind_respond_challenge_eq (by decide) (by decide) kernel

example (challenge : ZMod 11 → ZMod 11) :
    (((okamoto ι (1 : ZMod 11) 3).commit (4, 1) 7).map fun ts =>
      (ts.1, (okamoto ι (1 : ZMod 11) 3).respond (4, 1) 7 ts.2 (challenge ts.1))) =
    ((okamoto ι (1 : ZMod 11) 3).commit (1, 2) 7).map fun ts =>
      (ts.1, (okamoto ι (1 : ZMod 11) 3).respond (1, 2) 7 ts.2 (challenge ts.1)) :=
  okamoto_specialHVZK.map_respond_challenge_eq (by decide) (by decide) challenge

/-- `(3, 8, 2)` is not a Diffie–Hellman triple, so no two of its accepting conversations share a
commitment and have distinct challenges. -/
example (t : ZMod 11 × ZMod 11) (c c' z z' : ZMod 11) (hc : c ≠ c')
    (hz : (chaumPedersen ι (2 : ZMod 11)).Accepts (3, 8, 2) t c z) :
    ¬(chaumPedersen ι (2 : ZMod 11)).Accepts (3, 8, 2) t c' z' := fun hz' => by
  obtain ⟨β, hβ⟩ := chaumPedersen_specialSoundness.exists_witness hc hz hz'
  revert β
  decide

/-! ### A system of two equations in two unknowns

The rows `(2, 5)` and `(1, 0)` with targets `(4, 3)` have the solution `(3, 4)`. Randomness
`(1, 2)` gives the commitment `(1, 1)`, and the challenge `3` gets the response `(10, 3)`. -/

example : (linearSystem ι 2 2).Accepts (![![(2 : ZMod 11), 5], ![1, 0]], ![4, 3]) ![1, 1] 3
    ![10, 3] := by
  decide

/-! ### AND and OR

AND pairs the Schnorr and Chaum–Pedersen commitments above; at the common challenge `3` the
responses are `4` and `7`. For OR, the prover knows the witness `7` of the first statement `3`
but not one for the second statement `5`. It simulates the second side at the challenge `4` with
response `6` and commitment `6 • 2 - 4 • 5 = 3`, and commits honestly with randomness `5` on the
first side. The challenges `9` and `2` split as `5 + 4` and `9 + 4`, with first-side responses
`7` and `2`. -/

example : (andProof (schnorr ι (2 : ZMod 11)) (chaumPedersen ι (2 : ZMod 11))).Accepts
    (3, (3, 8, 1)) (10, (1, 7)) 3 (4, 7) := by
  decide

example : (orProof (schnorr ι (2 : ZMod 11)) (schnorr ι (2 : ZMod 11))
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)).Accepts
    (3, 5) (10, 3) 9 (5, 7, 6) := by
  decide

example : (orProof (schnorr ι (2 : ZMod 11)) (schnorr ι (2 : ZMod 11))
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)).Accepts
    (3, 5) (10, 3) 2 (9, 2, 6) := by
  decide

/-- The first side's challenges differ, so the OR extractor answers with the first witness. -/
example : orExtract (linearExtract (Y := ZMod 11) ι) (linearExtract (Y := ZMod 11) ι)
    ((3, 5) : ZMod 11 × ZMod 11) ((10, 3) : ZMod 11 × ZMod 11) 9
    ((5, 7, 6) : ZMod 11 × ZMod 11 × ZMod 11) 2 (9, 2, 6) = .inl 7 := by
  decide +kernel

/-- Heterogeneous AND extraction pairing Schnorr (`W₀ = ZMod 11`) and Okamoto
(`W₁ = ZMod 11 × ZMod 11`). -/
example : andExtract (linearExtract (Y := ZMod 11) ι)
    (linearExtract (M := ZMod 11 × ZMod 11) (Y := ZMod 11) ι)
    ((3, 4) : ZMod 11 × ZMod 11) ((10, 1) : ZMod 11 × ZMod 11)
    3 ((4, (10, 3)) : ZMod 11 × (ZMod 11 × ZMod 11))
    5 (7, (5, 0)) = ((7 : ZMod 11), ((3 : ZMod 11), (4 : ZMod 11))) := by
  decide +kernel

/-- The composite simulators and completeness properties hold for the composite relations. -/
example : (orProof (schnorr ι (2 : ZMod 11)) (schnorr ι (2 : ZMod 11))
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)).SpecialHVZK
      (orRelation (fun α u => α • (2 : ZMod 11) = u) fun α u => α • (2 : ZMod 11) = u)
      (orSimulate
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)) ∧
    (andProof (schnorr ι (2 : ZMod 11)) (chaumPedersen ι (2 : ZMod 11))).Complete
      fun x y => x.1 • (2 : ZMod 11) = y.1 ∧
        (x.2 • (2 : ZMod 11) = y.2.2.1 ∧ x.2 • y.2.1 = y.2.2.2) :=
  ⟨orProof_specialHVZK schnorr_specialHVZK schnorr_specialHVZK,
   andProof_complete schnorr_complete chaumPedersen_complete⟩

/-! ### Parallel repetition

Two-fold parallel repetition of Schnorr in `ZMod 11` for the statement `3 = 7 • 2`:
both coordinates commit to `10` with randomness `5`; the challenge pairs `![3, 3]` and `![3, 6]`
differ at coordinate `1` and yield the extracted witness `7`. -/

example : ((schnorr ι (2 : ZMod 11)).parallelRepetition 2).Accepts
    3 ![10, 10] ![3, 3] ![4, 4] := by
  decide

example : ((schnorr ι (2 : ZMod 11)).parallelRepetition 2).Accepts
    3 ![10, 10] ![3, 6] ![4, 3] := by
  decide

example : parallelExtract (linearExtract (M := ZMod 11) (Y := ZMod 11) ι) 2
    (3 : ZMod 11) ![10, 10] ![3, 3] ![4, 4] ![3, 6] ![4, 3] = (7 : ZMod 11) := by
  decide +kernel

example (k : ℕ) :
    ((schnorr ι (2 : ZMod 11)).parallelRepetition k).Complete (fun α u => α • (2 : ZMod 11) = u) ∧
    ((schnorr ι (2 : ZMod 11)).parallelRepetition k).SpecialSoundness
      (fun α u => α • (2 : ZMod 11) = u) (parallelExtract (linearExtract ι) k) ∧
    ((schnorr ι (2 : ZMod 11)).parallelRepetition k).SpecialHVZK
      (fun α u => α • (2 : ZMod 11) = u)
      (parallelSimulate
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι) k) :=
  ⟨parallelRepetition_complete schnorr_complete,
   parallelRepetition_specialSoundness schnorr_specialSoundness,
   parallelRepetition_specialHVZK schnorr_specialHVZK⟩

end CslibFrontierTests.Crypto.SigmaProtocol

end

/-!
## Tests for unique responses and strong special soundness

Hypothesis probes and concrete `ZMod 5` checks for
`CslibFrontier.Crypto.Protocols.SigmaProtocol.UniqueResponses`.
-/

namespace CslibFrontierTests.Crypto.SigmaUniqueResponses

open Cslib.Crypto.Protocols.SigmaProtocol

/-- Checks that Okamoto over `ZMod 5` with `g = h = 1` does not have unique responses at `0`:
`(1, 4)` and `(0, 0)` both answer commitment `0` on challenge `0`. -/
example : ¬ (okamoto (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5) 1).UniqueResponsesAt 0 := by
  intro h
  have := h 0 0 (1, 4) (0, 0) (by rw [okamoto_accepts_iff]; decide)
    (by rw [okamoto_accepts_iff]; decide)
  exact absurd this (by decide)

/-- Checks the `hg` injectivity hypothesis for Schnorr: over `ZMod 5` with `g = 0`, every
response is accepted so unique responses fail. -/
example : ¬ (schnorr (Function.Embedding.refl (ZMod 5)) (0 : ZMod 5)).UniqueResponses := by
  intro h
  have := h 0 0 0 0 1 (by rw [schnorr_accepts_iff]; decide) (by rw [schnorr_accepts_iff]; decide)
  exact absurd this (by decide)

/-- Checks that `UniqueResponses` is needed in `SpecialSoundness.strong`: for Okamoto over
`ZMod 5` with `g = h = 1`, statement `1`, the responses `(1, 0)` and `(0, 1)` to challenge `0` on
commitment `1` give `linearExtract = 0`, which is not a witness. -/
example : ¬ (okamoto (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5) 1).StrongSpecialSoundness
    (fun x u => x.1 • (1 : ZMod 5) + x.2 • (1 : ZMod 5) = u)
    (linearExtract (Function.Embedding.refl (ZMod 5))) := by
  intro h
  have := h 1 1 0 (1, 0) 0 (0, 1) (by decide) (by rw [okamoto_accepts_iff]; decide)
    (by rw [okamoto_accepts_iff]; decide)
  suffices h0 : (0 : ZMod 5) = 1 from absurd h0 (by decide)
  simpa [linearExtract] using this

/-- Checks the positive Schnorr instance over `ZMod 5` with `g = 1` for both `UniqueResponses`
and `schnorr_strongSpecialSoundness`, together with the Chaum–Pedersen specialization of
`SpecialSoundness.strong`. -/
example : (schnorr (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)).UniqueResponses :=
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  schnorr_uniqueResponses (smul_left_injective (ZMod 5) one_ne_zero)

example : (schnorr (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)).StrongSpecialSoundness
    (fun α u => α • (1 : ZMod 5) = u) (linearExtract (Function.Embedding.refl (ZMod 5))) :=
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  schnorr_strongSpecialSoundness one_ne_zero

example {q : ℕ} [NeZero q] [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0) :
    (chaumPedersen ι g).StrongSpecialSoundness (fun β (u, v, w) => β • g = v ∧ β • u = w)
      (linearExtract ι) :=
  chaumPedersen_specialSoundness.strong
    (chaumPedersen_uniqueResponses (smul_left_injective (ZMod q) hg))

/-- Checks that `[Nonempty C]` is needed in `linear_uniqueResponsesAt_iff`: with an empty
challenge type `Empty`, responses are vacuously unique even for the zero linear map on `ZMod 5`. -/
example : (linear (fun _ : Unit => (0 : ZMod 5 →ₗ[ZMod 5] ZMod 5)) (fun _ => 0)
    (Function.Embedding.ofIsEmpty : Empty ↪ ZMod 5)).UniqueResponsesAt () ∧
    ¬ Function.Injective (0 : ZMod 5 →ₗ[ZMod 5] ZMod 5) :=
  ⟨fun _ c => c.elim, fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)⟩

/-- Checks `schnorr_uniqueResponsesAt_iff` negatively: `g = 0` over `ZMod 5` fails unique
responses at statement `3`. -/
example : ¬ (schnorr (Function.Embedding.refl (ZMod 5)) (0 : ZMod 5)).UniqueResponsesAt 3 :=
  fun h => absurd (schnorr_uniqueResponsesAt_iff.mp h (a₁ := 0) (a₂ := 1) (by simp)) (by decide)

/-- `3 α₀ = 2` over `ZMod 5`: the homogenized system has only `α₀ = 0`. -/
example : (linearSystem (Function.Embedding.refl (ZMod 5)) 1 1).UniqueResponsesAt
    ((fun _ _ => (3 : ZMod 5)), fun _ => 2) := by
  rw [linearSystem_uniqueResponsesAt_iff]
  intro α hα
  funext j
  have h0 := hα 0
  rw [Fin.sum_univ_one] at h0
  have hzero : ∀ x : ZMod 5, x • (3 : ZMod 5) = 0 → x = 0 := by decide
  rw [Subsingleton.elim j 0]
  exact hzero (α 0) h0

/-- `α₀ + α₁ = 2` over `ZMod 5`: the homogenized system has the solution `(1, 4)`. -/
example : ¬ (linearSystem (Function.Embedding.refl (ZMod 5)) 1 2).UniqueResponsesAt
    ((fun _ _ => (1 : ZMod 5)), fun _ => 2) := by
  rw [linearSystem_uniqueResponsesAt_iff]
  intro h
  exact absurd (congrFun (h ![1, 4] (by
    intro i
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    decide)) 0) (by decide)

/-- Checks `StrongSpecialSoundness.specialSoundness` on Schnorr over `ZMod 5`. -/
example : (schnorr (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)).SpecialSoundness
    (fun α u => α • (1 : ZMod 5) = u) (linearExtract (Function.Embedding.refl (ZMod 5))) :=
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  (schnorr_strongSpecialSoundness one_ne_zero).specialSoundness

/-- Checks `okamoto_not_uniqueResponses_of_smul` over composite `ZMod 6` with nonzero dependent
second generator `2 • 2 = 4 ≠ 0` (`Fact.Prime` not needed) and
`okamoto_not_uniqueResponses_of_card_lt` over `ZMod 5` (`5 < 5 * 5`). -/
example : ¬ (okamoto (Function.Embedding.refl (ZMod 6)) (2 : ZMod 6)
    ((2 : ZMod 6) • (2 : ZMod 6))).UniqueResponses :=
  haveI : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  okamoto_not_uniqueResponses_of_smul 2

example : ¬ (okamoto (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5) 2).UniqueResponses :=
  okamoto_not_uniqueResponses_of_card_lt (by rw [ZMod.card]; decide)

/-- Checks `okamoto_uniqueResponsesAt_iff` negatively on `ZMod 5` and positively on degenerate
`ZMod 1` (boundary for `[Nontrivial (ZMod q)]`). -/
example : ¬ (okamoto (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5) 2).UniqueResponsesAt 0 :=
  fun hu => absurd (okamoto_uniqueResponsesAt_iff.mp hu (a₁ := (2, 1)) (a₂ := (4, 0))
    (by decide)) (by decide)

example : (okamoto (Function.Embedding.refl (ZMod 1)) (0 : ZMod 1) 0).UniqueResponses :=
  fun _ => okamoto_uniqueResponsesAt_iff.mpr fun _ _ _ => Subsingleton.elim _ _

/-- Checks `linearSystem_not_uniqueResponsesAt_of_card_lt` at a concrete nonzero `1 × 2` system
over composite `ZMod 6` (`6 ^ 1 < 6 ^ 2`) and positive unique responses on `ZMod 5 × ZMod 5`. -/
example : ¬ (linearSystem (Function.Embedding.refl (ZMod 6)) 1 2).UniqueResponsesAt
    ((fun _ => ![(1 : ZMod 6), 2]), fun _ => (0 : ZMod 6)) :=
  linearSystem_not_uniqueResponsesAt_of_card_lt (by rw [ZMod.card]; decide)

example : (linearSystem (Function.Embedding.refl (ZMod 5)) 1 2).UniqueResponsesAt
    ((fun _ => ![(1, 0), (0, 1)]), fun _ => (0 : ZMod 5 × ZMod 5)) := by
  rw [linearSystem_uniqueResponsesAt_iff]
  intro α hα
  ext j
  have h0 := hα 0
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
    Prod.mk_eq_zero] at h0
  fin_cases j <;> simp [h0]

end CslibFrontierTests.Crypto.SigmaUniqueResponses

/-!
## Tests for rewinding and identification from Sigma protocols

The rewinding lemma's bound is attained by a second stage that succeeds exactly at one fixed
challenge. For Schnorr's protocol in `ZMod 11`, where discrete logarithms are easy, an
impersonator that computes the witness succeeds with probability one, so the extraction theorem
gives the rewinding extractor success probability at least `10 / 11`.
-/

namespace CslibFrontierTests.Crypto.SigmaIdentification

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol

/-! ### Sharpness of the rewinding lemma

A second stage that passes only at the challenge `0 : Fin 4` succeeds once with probability
`1 / 4` and never twice at distinct challenges, so `ε ^ 2 - ε / N = 0` is attained. -/

example : (Rewinding.once (PMF.pure ()) (fun _ => PMF.uniformOfFintype (Fin 4))
    (fun _ _ => PMF.pure ()) fun _ (t : Fin 4) _ =>
    decide (t = 0)) true = 1 / 4 := by
  simp [Rewinding.once, PMF.bind_apply, tsum_fintype]

example : (Rewinding.twice (PMF.pure ()) (fun _ => PMF.uniformOfFintype (Fin 4))
    (fun _ _ => PMF.pure ()) fun _ (t : Fin 4) _ =>
    decide (t = 0)) true = 0 := by
  simp [Rewinding.twice, PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]

/-! ### Schnorr identification in `ZMod 11` -/

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Challenges are all of `ZMod 11`. -/
abbrev ι : ZMod 11 ↪ ZMod 11 := Function.Embedding.refl _

/-- An impersonator that knows discrete logarithms to the base `2` in `ZMod 11`: the witness of
`u` is `6 • u`, and it runs the honest prover with it. -/
noncomputable def knower : Impersonator (ZMod 11) (ZMod 11) (ZMod 11) (ZMod 11) where
  State := ZMod 11 × ZMod 11
  commit u := (PMF.uniformOfFintype (ZMod 11)).map fun r => (r • (2 : ZMod 11), (r, u))
  respond s c := PMF.pure (s.1 + c • (6 • s.2))

/-- The impersonator that knows the witness always succeeds. -/
theorem succProbability_knower :
    Game.succProbability ((schnorr ι (2 : ZMod 11)).directAttack (schnorrKeyGen 2) knower) = 1 := by
  rw [Game.succProbability, ENNReal.toNNReal_eq_one_iff]
  refine le_antisymm (PMF.coe_le_one _ _) ?_
  simp only [directAttack, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.le_bind_apply_on_support _ fun key _ => ?_
  refine PMF.le_bind_apply_on_support _ fun ts hts => ?_
  obtain ⟨r, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hts
  refine PMF.le_bind_apply_on_support _ fun c _ => ?_
  refine PMF.le_bind_apply_on_support _ fun z hz => ?_
  simp only [knower, _root_.PMF.mem_support_pure_iff] at hz
  subst hz
  have h11 : (11 : ZMod 11) = 0 := by decide
  have haccept : (schnorr ι (2 : ZMod 11)).Accepts key.2 (r • 2) c (r + c • (6 • key.2)) := by
    rw [schnorr_accepts_iff]
    simp only [smul_eq_mul, Function.Embedding.refl_apply]
    linear_combination (c * key.2) * h11
  have hverify : (schnorr ι (2 : ZMod 11)).verify key.2 (r • 2) c (r + c • (6 • key.2)) = true :=
    haccept
  simp only [hverify, _root_.PMF.pure_apply, ite_true, le_refl]

/-- Rewinding the impersonator that always succeeds computes a discrete logarithm with
probability at least `1 - 1 / 11`. -/
example : (10 / 11 : ℝ) ≤ Game.succProbability (oneWayGame (schnorrKeyGen (2 : ZMod 11))
    (fun α u => α • (2 : ZMod 11) = u) (knower.rewind (linearExtract ι))) := by
  have h := sq_sub_le_oneWayGame_rewind
    ((schnorr_specialSoundness (ι := ι) (g := (2 : ZMod 11))).specialSoundOn (schnorrKeyGen 2))
    knower
  rw [succProbability_knower, ZMod.card] at h
  norm_num at h ⊢
  exact h

/-- An eavesdropper on Schnorr identification in `ZMod 11` that ignores the eavesdropped views
and runs `knower` has the same attack distribution as the direct simulated-view impersonator. -/
example :
    let A : Impersonator (ZMod 11 × (Fin 2 → ZMod 11 × ZMod 11 × ZMod 11)) (ZMod 11) (ZMod 11)
      (ZMod 11) :=
      { State := ZMod 11 × ZMod 11
        commit := fun u => knower.commit u.1
        respond := knower.respond }
    (schnorr ι (2 : ZMod 11)).eavesdropAttack (schnorrKeyGen 2) 2 A =
      (schnorr ι (2 : ZMod 11)).directAttack (schnorrKeyGen 2) (A.withSimulatedViews
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 11) (ZMod 11) 2) id ι)) :=
  eavesdropAttack_eq_directAttack schnorr_specialHVZK (fun _ => mem_support_schnorrKeyGen) _

end CslibFrontierTests.Crypto.SigmaIdentification

/-!
## Guillou–Quisquater and Feige–Fiat–Shamir: checked instances

Concrete runs in RSA-style unit groups `(ZMod N)ˣ`, by `decide`:

1. **Extraction in `(ZMod 35)ˣ`** for the prime exponent `e = 5` (challenges `Fin 5`) and the
   composite exponent `e = 9` (challenges `Fin 3`, `3 = minFac 9`): two accepting conversations
   with a common commitment, and the extracted root. For `e = 5`, coprime to `|(ZMod 35)ˣ| = 24`,
   the extracted root is the prover's witness, and special soundness is strong.
2. **The coprimality hypothesis is needed**: for `e = 4` in `(ZMod 5)ˣ` and `y = 4`, the
   conversations `(1, 0, 1)` and `(1, 2, 2)` both accept (`gcd(4, 0 - 2) = 2`), but `4` has no
   fourth root, so no extractor exists.
3. **Unique responses fail for Fiat–Shamir in `(ZMod 15)ˣ`**: `14 ^ 2 = 1 ^ 2`.
4. **Feige–Fiat–Shamir in `(ZMod 21)ˣ`** with `k = 2` and distinct squares `y = (4, 16)`: the
   challenge vectors `(1, 0)` and `(0, 0)` differ only at position `0` and yield a square root
   of `y 0` alone, while `(1, 0)` and `(0, 1)` differ at both positions and yield a square root
   of `y 0 * y 1`.
5. **Concrete game bounds (`GuillouQuisquater.Concrete`)**: non-vacuous soundness, HVZK, and
   sharpness checks for `succWithin_ffsSoundGame` (at `k = 2` in `(ZMod 15)ˣ`, the `k = 3` vacuity
   boundary in `(ZMod 15)ˣ`, and `k = 3` in `Multiplicative (Fin 3 → ZMod 2)`),
   `succWithin_gqSoundGame`, `indistinguishableWithin_gqHVZK`,
   `inv_card_le_succProbability_gqGuessProver`, and
   `succProbability_gqZeroExpCheatingProver_eq_one`.
-/

section

namespace CslibFrontierTests.Crypto.SigmaGuillouQuisquater

open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol

/-- The unit `a` of `ZMod n`, for `a` coprime to `n`. -/
def u (n a : ℕ) (h : a.Coprime n := by decide) : (ZMod n)ˣ := ZMod.unitOfCoprime a h

/-- Challenges `Fin m` as exponents. -/
def finVal (m : ℕ) (c : Fin m) : ℕ := c

/-! ### Extraction in `(ZMod 35)ˣ` -/

-- `e = 5`, witness `x = 2`, statement `y = 2 ^ 5 = 32`, commitment `t = 3 ^ 5 = 33`; the
-- challenges `1` and `3` give the responses `3 * 2 = 6` and `3 * 2 ^ 3 = 24`, and Shamir's trick
-- returns the witness `2`.
example :
    (guillouQuisquater (ZMod 35)ˣ 5 (finVal 5)).Accepts (u 35 32) (u 35 33) 1 (u 35 6) ∧
      (guillouQuisquater (ZMod 35)ˣ 5 (finVal 5)).Accepts (u 35 32) (u 35 33) 3 (u 35 24) ∧
      gqExtract 5 (finVal 5) (u 35 32) (u 35 33) 1 (u 35 6) 3 (u 35 24) = u 35 2 := by
  decide +kernel

/-- For `e = 5`, coprime to `|(ZMod 35)ˣ| = 24`, special soundness of the Guillou–Quisquater
protocol with challenges `Fin 5` is strong. -/
theorem gq_zmod35_strongSpecialSoundness :
    (guillouQuisquater (ZMod 35)ˣ 5 (finVal 5)).StrongSpecialSoundness
      (fun (x : (ZMod 35)ˣ) y => x ^ 5 = y) (gqExtract 5 (finVal 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine (gq_specialSoundness_fin_prime (G := (ZMod 35)ˣ) 5).strong
    (gq_uniqueResponses_of_coprime 5 _ ?_)
  rw [ZMod.card_units_eq_totient]
  decide

-- The composite exponent `e = 9` with challenges `Fin 3`: witness `2`, statement `2 ^ 9 = 22`,
-- commitment `3 ^ 9 = 13`, responses `3` (challenge `0`) and `12` (challenge `2`); the extracted
-- value is a ninth root of `22`.
example :
    (guillouQuisquater (ZMod 35)ˣ 9 (finVal 3)).Accepts (u 35 22) (u 35 13) 0 (u 35 3) ∧
      (guillouQuisquater (ZMod 35)ˣ 9 (finVal 3)).Accepts (u 35 22) (u 35 13) 2 (u 35 12) ∧
      gqExtract 9 (finVal 3) (u 35 22) (u 35 13) 0 (u 35 3) 2 (u 35 12) ^ 9 = u 35 22 := by
  decide +kernel

/-! ### Boundary: special soundness needs coprimality -/

/-- For `e = 4` in `(ZMod 5)ˣ` with challenges `Fin 3`, the conversations `(1, 0, 1)` and
`(1, 2, 2)` for `y = 4` both accept, while `4` has no fourth root; so no extractor makes the
protocol special sound (`gcd(4, 0 - 2) = 2`). -/
theorem gq_zmod5_four_not_specialSound :
    (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 0 1 ∧
      (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 2 (u 5 2) ∧
      ∀ extract, ¬ (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).SpecialSoundness
        (fun (x : (ZMod 5)ˣ) y => x ^ 4 = y) extract := by
  have h₀ : (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 0 1 := by decide
  have h₂ : (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 2 (u 5 2) := by decide
  have hroot : ∀ x : (ZMod 5)ˣ, x ^ 4 ≠ u 5 4 := by decide
  refine ⟨h₀, h₂, fun extract hss => ?_⟩
  obtain ⟨x, hx⟩ := hss.exists_witness (by decide) h₀ h₂
  exact hroot x hx

/-! ### Fiat–Shamir without unique responses -/

/-- In `(ZMod 15)ˣ`, `14 ^ 2 = 1 ^ 2`, so squaring is not injective and Fiat–Shamir responses
are not unique, although special soundness holds. -/
theorem fiatShamirId_zmod15_not_uniqueResponses :
    ¬ (fiatShamirId (ZMod 15)ˣ).UniqueResponses := by
  rw [gq_uniqueResponses_iff]
  intro h
  exact absurd (h (show u 15 14 ^ 2 = 1 ^ 2 by decide)) (by decide)

/-! ### Feige–Fiat–Shamir in `(ZMod 21)ˣ` -/

-- Witnesses `x = (2, 4)`, statements `y = (4, 16)`, commitment `4 ^ 2 = 16`. The challenge
-- vectors `(1, 0)` and `(0, 0)` give the responses `4 * 2 = 8` and `4`; they differ only at
-- position `0`, and the extractor returns `{0}` and the square root `2` of `y 0 = 4`.
example :
    (feigeFiatShamir (ZMod 21)ˣ 2).Accepts ![u 21 4, u 21 16] (u 21 16) ![true, false] (u 21 8) ∧
      (feigeFiatShamir (ZMod 21)ˣ 2).Accepts ![u 21 4, u 21 16] (u 21 16) ![false, false]
        (u 21 4) ∧
      ffsExtract ![u 21 4, u 21 16] (u 21 16) ![true, false] (u 21 8) ![false, false] (u 21 4) =
        ({0}, u 21 2) ∧
      u 21 2 ^ 2 = u 21 4 := by
  decide +kernel

-- With the challenge vector `(0, 1)` in place of `(0, 0)` the response is `4 * 4 = 16`, both
-- positions differ, and the extractor returns the square root `8` of `y 0 * y 1 = 1`.
example :
    (feigeFiatShamir (ZMod 21)ˣ 2).Accepts ![u 21 4, u 21 16] (u 21 16) ![false, true]
        (u 21 16) ∧
      ffsExtract ![u 21 4, u 21 16] (u 21 16) ![true, false] (u 21 8) ![false, true] (u 21 16) =
        (Finset.univ, u 21 8) ∧
      u 21 8 ^ 2 = u 21 4 * u 21 16 := by
  decide +kernel

/-! ### Concrete soundness, HVZK, and sharpness bounds -/

section ConcreteGames

open Cslib Cslib.Crypto
open scoped NNReal

/-- Non-vacuous `succWithin_ffsSoundGame` witness at `k = 2` in the 2-prime RSA unit group
`(ZMod 15)ˣ` with `y = ![2, 7]`: every nonempty subset product (`2`, `7`, and `2 * 7 = 14`) is a
non-square, so `succWithin_ffsSoundGame` gives error at most `1 / 4 < 1`. -/
example :
    Game.SuccWithin ((feigeFiatShamir (ZMod 15)ˣ 2).soundGame ![u 15 2, u 15 7])
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 2) ∧
      ((2 : ℝ≥0)⁻¹ ^ 2 : ℝ≥0) < 1 := by
  have hy : (![u 15 2, u 15 7] : Fin 2 → (ZMod 15)ˣ) ∉
      Interactive.language (fun (y : Fin 2 → (ZMod 15)ˣ) (w : Finset (Fin 2) × (ZMod 15)ˣ) =>
        w.fst.Nonempty ∧ w.snd ^ 2 = ∏ i ∈ w.fst, y i) := by
    have h0 : ∀ g : (ZMod 15)ˣ, g ^ 2 ≠ u 15 2 := by decide
    have h1 : ∀ g : (ZMod 15)ˣ, g ^ 2 ≠ u 15 7 := by decide
    have h01 : ∀ g : (ZMod 15)ˣ, g ^ 2 ≠ u 15 2 * u 15 7 := by decide
    rintro ⟨⟨S, g⟩, hS, hg⟩
    by_cases h0m : (0 : Fin 2) ∈ S <;> by_cases h1m : (1 : Fin 2) ∈ S
    · have hEq : S = {0, 1} := by
        ext i
        fin_cases i <;> simp [h0m, h1m]
      rw [hEq, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hg
      exact h01 g hg
    · have hEq : S = {0} := by
        ext i
        fin_cases i <;> simp [h0m, h1m]
      rw [hEq, Finset.prod_singleton] at hg
      exact h0 g hg
    · have hEq : S = {1} := by
        ext i
        fin_cases i <;> simp [h0m, h1m]
      rw [hEq, Finset.prod_singleton] at hg
      exact h1 g hg
    · obtain ⟨i, hi⟩ := hS
      fin_cases i <;> contradiction
  exact ⟨succWithin_ffsSoundGame (Within := fun _ (_ : Unit) _ => True) hy, by norm_num⟩

/-- Boundary witness for the `k ≤ dim_{𝔽₂}(G / G²)` ceiling in `(ZMod 15)ˣ`: since
`dim_{𝔽₂}((ZMod 15)ˣ / ((ZMod 15)ˣ)²) = 2`, at `k = 3` every statement `y : Fin 3 → (ZMod 15)ˣ`
has a nonempty subset product that is a square, making `succWithin_ffsSoundGame` vacuous. -/
example (y : Fin 3 → (ZMod 15)ˣ) :
    y ∈ Interactive.language (fun (y : Fin 3 → (ZMod 15)ˣ) (w : Finset (Fin 3) × (ZMod 15)ˣ) =>
      w.fst.Nonempty ∧ w.snd ^ 2 = ∏ i ∈ w.fst, y i) := by
  let coset : (ZMod 15)ˣ → Bool × Bool := fun g =>
    (decide (g.val.val % 3 = 1), decide (g.val.val % 5 = 1 ∨ g.val.val % 5 = 4))
  have hsq : ∀ a : (ZMod 15)ˣ, coset a = (true, true) → ∃ g : (ZMod 15)ˣ, g ^ 2 = a := by decide
  have hmul : ∀ a b : (ZMod 15)ˣ,
      coset (a * b) = ((coset a).1 == (coset b).1, (coset a).2 == (coset b).2) := by decide
  have htrich : ∀ p q r : Bool × Bool,
      p = (true, true) ∨ q = (true, true) ∨ r = (true, true) ∨
        (p.1 == q.1, p.2 == q.2) = (true, true) ∨
        (p.1 == r.1, p.2 == r.2) = (true, true) ∨
        (q.1 == r.1, q.2 == r.2) = (true, true) ∨
        ((p.1 == q.1) == r.1, (p.2 == q.2) == r.2) = (true, true) := by decide
  rcases htrich (coset (y 0)) (coset (y 1)) (coset (y 2)) with
    h | h | h | h | h | h | h
  · obtain ⟨g, hg⟩ := hsq _ h
    exact ⟨({0}, g), Finset.singleton_nonempty 0, hg.trans (Finset.prod_singleton y 0).symm⟩
  · obtain ⟨g, hg⟩ := hsq _ h
    exact ⟨({1}, g), Finset.singleton_nonempty 1, hg.trans (Finset.prod_singleton y 1).symm⟩
  · obtain ⟨g, hg⟩ := hsq _ h
    exact ⟨({2}, g), Finset.singleton_nonempty 2, hg.trans (Finset.prod_singleton y 2).symm⟩
  · obtain ⟨g, hg⟩ := hsq (y 0 * y 1) ((hmul _ _).trans h)
    exact ⟨({0, 1}, g), Finset.insert_nonempty 0 {1},
      hg.trans (Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)).symm⟩
  · obtain ⟨g, hg⟩ := hsq (y 0 * y 2) ((hmul _ _).trans h)
    exact ⟨({0, 2}, g), Finset.insert_nonempty 0 {2},
      hg.trans (Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)).symm⟩
  · obtain ⟨g, hg⟩ := hsq (y 1 * y 2) ((hmul _ _).trans h)
    exact ⟨({1, 2}, g), Finset.insert_nonempty 1 {2},
      hg.trans (Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)).symm⟩
  · have h012 : coset (y 0 * y 1 * y 2) = (true, true) := by
      rw [hmul, hmul]
      exact h
    obtain ⟨g, hg⟩ := hsq _ h012
    exact ⟨(Finset.univ, g), ⟨0, Finset.mem_univ 0⟩, hg.trans (Fin.prod_univ_three y).symm⟩

/-- Non-vacuous `succWithin_ffsSoundGame` witness at `k = 3` in `Multiplicative (Fin 3 → ZMod 2)`
(where `dim_{𝔽₂}(G / G²) = 3`) using the three standard basis vectors: every nonempty subset
product is nonzero while every square is `1`, giving error at most `1 / 8 < 1`. -/
example :
    let y : Fin 3 → Multiplicative (Fin 3 → ZMod 2) :=
      fun i => Multiplicative.ofAdd (fun j => if j = i then (1 : ZMod 2) else 0)
    Game.SuccWithin ((feigeFiatShamir (Multiplicative (Fin 3 → ZMod 2)) 3).soundGame y)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 3) ∧
      ((2 : ℝ≥0)⁻¹ ^ 3 : ℝ≥0) < 1 := by
  intro y
  have hy : y ∉ Interactive.language
      (fun (y : Fin 3 → Multiplicative (Fin 3 → ZMod 2))
        (w : Finset (Fin 3) × Multiplicative (Fin 3 → ZMod 2)) =>
        w.fst.Nonempty ∧ w.snd ^ 2 = ∏ i ∈ w.fst, y i) := by
    rintro ⟨⟨S, g⟩, ⟨i, hi⟩, hg⟩
    have hcoord := congrFun (congrArg Multiplicative.toAdd hg) i
    simp only [y, sq, toAdd_mul, toAdd_prod, toAdd_ofAdd, Pi.add_apply, Finset.sum_apply] at hcoord
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => ite_eq_right (Ne.symm hji)),
      ite_eq_left rfl] at hcoord
    have hzero : Multiplicative.toAdd g i + Multiplicative.toAdd g i = 0 := by
      generalize Multiplicative.toAdd g i = a
      fin_cases a <;> rfl
    rw [hzero] at hcoord
    exact (by decide : (0 : ZMod 2) ≠ 1) hcoord
  exact ⟨succWithin_ffsSoundGame (Within := fun _ (_ : Unit) _ => True) hy, by norm_num⟩

/-- Non-vacuous `succWithin_gqSoundGame` and `inv_card_le_succProbability_gqGuessProver` witnesses
for `e = 3` and challenges `Fin 3` in `(ZMod 7)ˣ` at the non-cube `y = 2`: every prover succeeds
with probability at most `1 / 3 < 1`, and `gqGuessProver` attains `1 / 3` (ruling out any bound
strictly below `1 / 3`). -/
example :
    Game.SuccWithin ((guillouQuisquater (ZMod 7)ˣ 3 (finVal 3)).soundGame (u 7 2))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (Fintype.card (Fin 3) : ℝ≥0)⁻¹) ∧
      (Fintype.card (Fin 3) : ℝ≥0)⁻¹ ≤
        Game.succProbability ((guillouQuisquater (ZMod 7)ˣ 3 (finVal 3)).soundGame (u 7 2)
          (gqGuessProver (ZMod 7)ˣ 3 (finVal 3) (u 7 2) 0) 0) ∧
      ¬ Game.SuccWithin ((guillouQuisquater (ZMod 7)ˣ 3 (finVal 3)).soundGame (u 7 2))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0)⁻¹) ∧
      ((Fintype.card (Fin 3) : ℝ≥0)⁻¹ : ℝ≥0) < 1 := by
  have hcop : ∀ c c' : Fin 3, c ≠ c' → Int.gcd 3 ((finVal 3 c : ℤ) - finVal 3 c') = 1 := by
    decide
  have hy : u 7 2 ∉ Interactive.language (fun (y : (ZMod 7)ˣ) (x : (ZMod 7)ˣ) => x ^ 3 = y) := by
    rintro ⟨x, hx⟩
    exact (show ∀ x : (ZMod 7)ˣ, x ^ 3 ≠ u 7 2 by decide) x hx
  have hguess := inv_card_le_succProbability_gqGuessProver (ZMod 7)ˣ 3 (finVal 3) (u 7 2) 0 0
  refine ⟨succWithin_gqSoundGame (Within := fun _ (_ : Unit) _ => True) hcop hy, hguess,
    Game.SuccWithin.not_of_lt 0 () (gqGuessProver (ZMod 7)ˣ 3 (finVal 3) (u 7 2) 0) trivial ?_,
    by simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num⟩
  exact lt_of_lt_of_le (by simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num) hguess

/-- Non-vacuous `indistinguishableWithin_gqHVZK` witness for `e = 3` in `(ZMod 7)ˣ` on the valid
pair `(x, y) = (3, 6)` with `3 ^ 3 = 6`. -/
example :
    Game.IndistinguishableWithin
      (fun D n => gqHVZKGame (ZMod 7)ˣ 3 (finVal 3) (u 7 3) (u 7 6) D false n)
      (fun D n => gqHVZKGame (ZMod 7)ˣ 3 (finVal 3) (u 7 3) (u 7 6) D true n)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_gqHVZK (ZMod 7)ˣ 3 (finVal 3) (by decide)

/-- Non-vacuous `succProbability_gqZeroExpCheatingProver_eq_one` witness on the non-cube `y = 2`
in `(ZMod 7)ˣ` with collapsed challenge map `ι _ = 0`: the constant cheating prover is accepted
with probability `1`, ruling out any soundness bound strictly below `1`. -/
example :
    Game.succProbability
        ((guillouQuisquater (ZMod 7)ˣ 3 (fun _ : Fin 3 => 0)).soundGame (u 7 2)
          (gqZeroExpCheatingProver (ZMod 7)ˣ 3 (fun _ : Fin 3 => 0)) 0) = 1 ∧
      ¬ Game.SuccWithin
          ((guillouQuisquater (ZMod 7)ˣ 3 (fun _ : Fin 3 => 0)).soundGame (u 7 2))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0)⁻¹) := by
  have hone := succProbability_gqZeroExpCheatingProver_eq_one
    (ZMod 7)ˣ 3 (fun _ : Fin 3 => 0) (fun _ => rfl) (u 7 2) 0
  refine ⟨hone, Game.SuccWithin.not_of_lt 0 ()
    (gqZeroExpCheatingProver (ZMod 7)ˣ 3 (fun _ : Fin 3 => 0)) trivial ?_⟩
  rw [hone]
  norm_num

end ConcreteGames

end CslibFrontierTests.Crypto.SigmaGuillouQuisquater

end

/-!
## Tests for the equal-plaintexts Sigma protocol

Checks `Cslib.Crypto.Protocols.SigmaProtocol.EqualPlaintexts`:

* Concrete accepting and rejecting conversations, relation checks, and special-soundness witness
  extraction over `ZMod 11` (`decide`).
* Re-encryption via `equalPlaintextsRelation_reencrypt` and honest acceptance via
  `equalPlaintexts_complete`.
* Necessity of the generator hypothesis in `exists_equalPlaintextsRelation_iff` on
  `ZMod 2 × ZMod 2` with `g = (1, 0)`.
* Soundness bound `1 / 11` via `equalPlaintexts_sound` for ciphertexts of distinct messages in
  `ZMod 11`.
* Completeness for a prover holding `(β₀, β₁, m)` via `equalPlaintextsRelation_sub` and
  `Complete.comap`.
-/

namespace CslibFrontierTests.Crypto.SigmaEqualPlaintexts

open Cslib Cslib.Interactive Cslib.Crypto.Protocols SigmaProtocol
open scoped ENNReal

/-- Concrete check over `ZMod 11`: with `g = 2`, public key `u = 3 • 2 = 6`, message `m = 5`,
and randomness `β₀ = 4`, `β₁ = 7`, the ciphertexts `(8, 7)` and `(3, 3)` satisfy
`equalPlaintextsRelation` with witness `β = 4 - 7 = 8`. -/
example : equalPlaintextsRelation (q := 11) (2 : ZMod 11) 8 (6, (8, 7), (3, 3)) := by
  simp only [equalPlaintextsRelation]
  decide

/-- Accepting conversation over `ZMod 11`: with commitment randomness `r = 5` giving commitment
`(10, 8)` and challenge `3`, response `z = 5 + 3 * 8 = 7` is accepted, while `z = 8` is
rejected. -/
example :
    (equalPlaintexts (Function.Embedding.refl (ZMod 11)) (2 : ZMod 11)).Accepts
      ((6 : ZMod 11), (8, 7), (3, 3)) (10, 8) 3 7 := by
  decide

example :
    ¬ (equalPlaintexts (Function.Embedding.refl (ZMod 11)) (2 : ZMod 11)).Accepts
      ((6 : ZMod 11), (8, 7), (3, 3)) (10, 8) 3 8 := by
  decide

/-- Witness extraction over `ZMod 11`: from accepting challenges `3` (response `7`) and `6`
(response `9`) at commitment `(10, 8)`, `equalPlaintexts_specialSoundness` certifies that
`linearExtract` returns a witness of `equalPlaintextsRelation`, which evaluates to `8`. -/
example :
    equalPlaintextsRelation (q := 11) (2 : ZMod 11)
      (linearExtract (Function.Embedding.refl (ZMod 11))
        (equalPlaintextsTriple (G := ZMod 11) (6, (8, 7), (3, 3)))
        ((10, 8) : ZMod 11 × ZMod 11) 3 (7 : ZMod 11) 6 9)
      ((6 : ZMod 11), (8, 7), (3, 3)) ∧
      linearExtract (Function.Embedding.refl (ZMod 11))
        (equalPlaintextsTriple (G := ZMod 11) (6, (8, 7), (3, 3)))
        ((10, 8) : ZMod 11 × ZMod 11) 3 (7 : ZMod 11) 6 9 = 8 := by
  have hne : (3 : ZMod 11) ≠ 6 := by decide
  have hacc₁ : (equalPlaintexts (Function.Embedding.refl (ZMod 11)) (2 : ZMod 11)).Accepts
      ((6 : ZMod 11), (8, 7), (3, 3)) (10, 8) 3 7 := by decide
  have hacc₂ : (equalPlaintexts (Function.Embedding.refl (ZMod 11)) (2 : ZMod 11)).Accepts
      ((6 : ZMod 11), (8, 7), (3, 3)) (10, 8) 6 9 := by decide
  have hex : linearExtract (Function.Embedding.refl (ZMod 11))
      (equalPlaintextsTriple (G := ZMod 11) (6, (8, 7), (3, 3)))
      ((10, 8) : ZMod 11 × ZMod 11) 3 (7 : ZMod 11) 6 9 = 8 := by decide +kernel
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨equalPlaintexts_specialSoundness ((6 : ZMod 11), (8, 7), (3, 3))
      ((10, 8) : ZMod 11 × ZMod 11) 3 7 6 9 hne hacc₁ hacc₂, hex⟩

/-- Re-encryption client: starting from `(8, 7)` under `u = 6` and re-encrypting with exponent
`β = 9` gives `(4, 6)` with witness `-9`, so every honest transcript of `equalPlaintexts` on
witness `-9` is accepting. -/
example (c : ZMod 11) :
    ∀ tz ∈ ((equalPlaintexts (Function.Embedding.refl (ZMod 11)) (2 : ZMod 11)).transcript (-9)
        (6, (8, 7), ((8 + (9 : ZMod 11) • 2), (7 + (9 : ZMod 11) • 6))) c).support,
      (equalPlaintexts (Function.Embedding.refl (ZMod 11)) (2 : ZMod 11)).Accepts
        (6, (8, 7), ((8 + (9 : ZMod 11) • 2), (7 + (9 : ZMod 11) • 6))) tz.1 c tz.2 :=
  equalPlaintexts_complete (-9) _ (equalPlaintextsRelation_reencrypt 2 6 (8, 7) 9) c

/-- Client of `equalPlaintexts_sound`: under `u = 3 • 2 = 6`, the ciphertexts `(8, 7)` (encrypting
`5`) and `(3, 4)` (encrypting `6`) do not encrypt the same message, so every unbounded prover makes
the interactive verifier accept with probability at most `1 / 11`. -/
example (α : Type)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (equalPlaintexts (Function.Embedding.refl (ZMod 11)) (2 : ZMod 11)).interactiveSpec α)) :
    (World.plain.eval
      ((equalPlaintexts (Function.Embedding.refl (ZMod 11))
        (2 : ZMod 11)).toInteractiveVerifier.execute (6, (8, 7), (3, 4)) P)).toOuterMeasure
      {r | ∃ x' ∈ Set.univ, r.output = some x'} ≤ 1 / (11 : ℝ≥0∞) := by
  have h62 : (6 * 2 : ZMod 11) = 1 := by decide
  have h26 : (2 * 6 : ZMod 11) = 1 := by decide
  have h86 : (8 * 6 : ZMod 11) = 4 := by decide
  have h36 : (3 * 6 : ZMod 11) = 7 := by decide
  have hneq : (7 : ZMod 11) - 4 * 6 ≠ 4 - 7 * 6 := by decide
  have hsurj : Function.Surjective fun β : ZMod 11 => β • (2 : ZMod 11) := fun y =>
    ⟨6 * y, by simp only [smul_eq_mul]; rw [mul_right_comm, h62, one_mul]⟩
  have hnot :
      (6, ((8, 7) : ZMod 11 × ZMod 11), ((3, 4) : ZMod 11 × ZMod 11)) ∉
        {y : ZMod 11 × (ZMod 11 × ZMod 11) × ZMod 11 × ZMod 11 |
          let (u, ct₀, ct₁) := y
          ∃ (m β₀ β₁ : ZMod 11),
            ct₀ = (β₀ • (2 : ZMod 11), β₀ • u + m) ∧
              ct₁ = (β₁ • (2 : ZMod 11), β₁ • u + m)} := by
    rintro ⟨m, β₀, β₁, h₀, h₁⟩
    have hβ₀ : β₀ = 4 := by
      have hv₀ : β₀ * 2 = 8 := by simpa only [smul_eq_mul] using (congrArg Prod.fst h₀).symm
      calc β₀ = (β₀ * 2) * 6 := by rw [mul_assoc, h26, mul_one]
        _ = 4 := by rw [hv₀, h86]
    have hβ₁ : β₁ = 7 := by
      have hv₁ : β₁ * 2 = 3 := by simpa only [smul_eq_mul] using (congrArg Prod.fst h₁).symm
      calc β₁ = (β₁ * 2) * 6 := by rw [mul_assoc, h26, mul_one]
        _ = 7 := by rw [hv₁, h36]
    have he₀ : (7 : ZMod 11) = 4 * 6 + m := by
      simpa only [hβ₀, smul_eq_mul] using congrArg Prod.snd h₀
    have he₁ : (4 : ZMod 11) = 7 * 6 + m := by
      simpa only [hβ₁, smul_eq_mul] using congrArg Prod.snd h₁
    have hm₀ : m = 7 - 4 * 6 := eq_sub_of_add_eq' he₀.symm
    have hm₁ : m = 4 - 7 * 6 := eq_sub_of_add_eq' he₁.symm
    exact hneq (hm₀.symm.trans hm₁)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := equalPlaintexts_sound (ι := Function.Embedding.refl (ZMod 11)) hsurj Set.univ
    (6, (8, 7), (3, 4)) hnot α P
  rw [ZMod.card] at h
  exact h

/-- Necessity of the generator hypothesis in `exists_equalPlaintextsRelation_iff`: in
`ZMod 2 × ZMod 2` with `g = (1, 0)`, the statement `(0, ((0, 1), 0), ((0, 1), 0))` has witness
`β = 0` of (20.2), yet neither ciphertext is an encryption because `(0, 1)` is no multiple of
`g`. -/
example :
    (∃ β : ZMod 2, equalPlaintextsRelation (G := ZMod 2 × ZMod 2) (1, 0) β
        (0, ((0, 1), 0), ((0, 1), 0))) ∧
      ¬ ∃ (m : ZMod 2 × ZMod 2) (β₀ β₁ : ZMod 2),
        (((0, 1), 0) : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) =
            (β₀ • ((1, 0) : ZMod 2 × ZMod 2), β₀ • (0 : ZMod 2 × ZMod 2) + m) ∧
          (((0, 1), 0) : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) =
            (β₁ • ((1, 0) : ZMod 2 × ZMod 2), β₁ • (0 : ZMod 2 × ZMod 2) + m) := by
  refine ⟨⟨0, by simp [equalPlaintextsRelation]⟩, ?_⟩
  rintro ⟨m, β₀, β₁, h₀, -⟩
  have h := congrArg (fun p => p.1.2) h₀
  simp at h

/-- Necessity of `[Fact q.Prime]` in `equalPlaintexts_specialSoundness` and
`equalPlaintexts_sound`: in `ZMod 4` with generator `g = 1` and `u = 1`, the statement
`(1, (0, 2), (0, 0))` has no witness in `equalPlaintextsRelation`, yet commitment `(0, 0)` with
response `0` is accepted at distinct challenges `0` and `2`, so `SpecialSoundness` fails. -/
example :
    Function.Surjective (fun β : ZMod 4 => β • (1 : ZMod 4)) ∧
      (¬ ∃ β : ZMod 4, equalPlaintextsRelation (1 : ZMod 4) β (1, (0, 2), (0, 0))) ∧
      (0 : ZMod 4) ≠ 2 ∧
      (equalPlaintexts (Function.Embedding.refl (ZMod 4)) (1 : ZMod 4)).Accepts
        (1, (0, 2), (0, 0)) (0, 0) 0 0 ∧
      (equalPlaintexts (Function.Embedding.refl (ZMod 4)) (1 : ZMod 4)).Accepts
        (1, (0, 2), (0, 0)) (0, 0) 2 0 := by
  refine ⟨fun y => ⟨y, by simp⟩, ?_⟩
  simp only [equalPlaintextsRelation]
  decide

/-- Completeness for a prover holding `(β₀, β₁, m)`: pulling back `equalPlaintexts` along
`(β₀, β₁, m) ↦ β₀ - β₁` yields a complete protocol for ciphertext pairs `(β₀ • g, β₀ • u + m)`
and `(β₁ • g, β₁ • u + m)` via `Complete.comap` and `equalPlaintextsRelation_sub`. -/
example {q : ℕ} [NeZero q] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g : G) :
    ((equalPlaintexts ι g).comap
        (fun ((β₀, β₁, _) : ZMod q × ZMod q × G) (_ : G × (G × G) × G × G) => β₀ - β₁)
        id).Complete
      (fun ((β₀, β₁, m) : ZMod q × ZMod q × G) ((u, ct₀, ct₁) : G × (G × G) × G × G) =>
        ct₀ = (β₀ • g, β₀ • u + m) ∧ ct₁ = (β₁ • g, β₁ • u + m)) :=
  equalPlaintexts_complete.comap fun (β₀, β₁, m) (u, ct₀, ct₁) ⟨h₀, h₁⟩ => by
    rw [h₀, h₁]
    exact equalPlaintextsRelation_sub g u m β₀ β₁

end CslibFrontierTests.Crypto.SigmaEqualPlaintexts

namespace Merged_SigmaDualKeyEqualPlaintexts

/-!
## Checked witnesses for the two-key equal-plaintexts Sigma protocol

Over `G = ZMod 5` (`g = 1`): a positive instance (keys `2, 3`, message `4`, exponents `1, 2`)
whose honest transcripts are accepted, a negative instance with no witness, and the Fiat–Shamir
zero-knowledge and soundness bounds evaluated at concrete parameters, where both are below `1`.
-/
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Positive instance: honest encryptions of `4` under keys `2` and `3` satisfy the relation and
every honest transcript is accepted. -/
example :
    let y : DualKeyEqualPlaintextsStatement (ZMod 5) :=
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 4 2⟩
    dualKeyEqualPlaintextsRel (1 : ZMod 5) ((1, 2) : ZMod 5 × ZMod 5) y ∧
      ∀ c : ZMod 5, ∀ tz ∈
        ((dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)).transcript
          (1, 2) y c).support,
        (dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)).Accepts
          y tz.1 c tz.2 := by
  intro y
  have hrel := dualKeyEqualPlaintextsRel_encrypt (1 : ZMod 5) 2 3 4 (1 : ZMod 5) 2
  exact ⟨hrel, fun c tz htz => dualKeyEqualPlaintexts_complete _ _ hrel c tz htz⟩

/-- Negative instance: encryptions of different messages (`4` under key `2`, `0` under key `3`)
have no witness. -/
example :
    ¬ ∃ w : ZMod 5 × ZMod 5, dualKeyEqualPlaintextsRel (1 : ZMod 5) w
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2⟩ := by
  rintro ⟨⟨r₀, r₁⟩, h0, h1, hdiff⟩
  simp only [ElGamal.encrypt, smul_eq_mul, mul_one] at h0 h1 hdiff
  subst h0 h1
  revert hdiff
  decide

/-- The zero-knowledge bound is nontrivial at `q = 5`, `Qp = Qro = 1`: advantage `≤ 2 / 25 < 1`. -/
example {D : OracleComp (NIZKDistinguisherSpec (ZMod 5 × ZMod 5)
      (DualKeyEqualPlaintextsStatement (ZMod 5)) (ZMod 5 × ZMod 5 × ZMod 5) (ZMod 5)
      (ZMod 5 × ZMod 5)) Bool}
    (hD : NIZKCallBounded D 1 1) :
    (Game.advantage
      (fiatShamirNIZKRealGame (dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) 1)
        (fun w y => decide (dualKeyEqualPlaintextsRel (1 : ZMod 5) w y)) D)
      (fiatShamirNIZKSimGame
        (linearSimulate (dualKeyEqualPlaintextsPsi (1 : ZMod 5)) dualKeyEqualPlaintextsTarget
          (Function.Embedding.refl (ZMod 5)))
        (fun w y => decide (dualKeyEqualPlaintextsRel (1 : ZMod 5) w y)) D) : ℝ) < 1 := by
  refine (dualKeyEqualPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le
    (fun a b h => by simpa using h) hD).trans_lt ?_
  norm_num

/-- The soundness bound is nontrivial at `|C| = 5`, `Qro = 1`: on the negative instance above,
every prover with at most one random-oracle query is accepted with probability `≤ 2 / 5 < 1`. -/
example (A : NIZKProver (DualKeyEqualPlaintextsStatement (ZMod 5)) (ZMod 5 × ZMod 5 × ZMod 5)
      (ZMod 5) (ZMod 5 × ZMod 5))
    (hQro : ∀ s, OracleComp.IsQueryBounded (A.prove
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2⟩ s)
      1) :
    (Game.succProbability (fiatShamirNIZKPokGame
      (dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)) A
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2⟩) :
      ℝ) < 1 := by
  have hy : ¬ ∃ (m : ZMod 5) (r₀ r₁ : ZMod 5),
      ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5) =
          ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 m r₀ ∧
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2 =
          ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 m r₁ := by
    rintro ⟨m, r₀, r₁, h0, h1⟩
    simp only [ElGamal.encrypt, smul_eq_mul, mul_one, Prod.mk.injEq] at h0 h1
    obtain ⟨rfl, h0⟩ := h0
    obtain ⟨rfl, h1⟩ := h1
    revert h0 h1
    decide +revert
  refine (dualKeyEqualPlaintexts_fiatShamirNIZK_soundness_le hy A hQro).trans_lt ?_
  simp only [ZMod.card]
  norm_num

end Merged_SigmaDualKeyEqualPlaintexts

/-!
## Tests for Sigma-protocol and Schnorr guessing attacks

Exercises the typed Sigma-protocol guessing bound (`SigmaProtocol.Guessing`) on concrete
instances (including a statement without a witness) and the word-level Schnorr guessing
impersonator (`SchnorrGuessing`) on constant-length `k n = 1` challenges.
-/

namespace CslibFrontierTests.Crypto.SigmaGuessing

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

section Typed

variable {q : ℕ} [NeZero q] {C G : Type} [Fintype C] [Nonempty C]
  [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

-- Checks the typed special-HVZK guessing bound on Schnorr for arbitrary base `g` and
-- challenge set `C`.
example (ι : C ↪ ZMod q) (g : G) :
    (Fintype.card C : ℝ≥0)⁻¹ ≤ Game.succProbability ((schnorr ι g).directAttack (schnorrKeyGen g)
      (guessingImpersonator
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id ι))) :=
  schnorr_specialHVZK.inv_card_le_succProbability_directAttack _

-- Probe: checks that no witness is needed in `keyGen` (`PMF.pure (0, 1)` over `ZMod 5` with
-- base `0`).
example :
    (Fintype.card (ZMod 5) : ℝ≥0)⁻¹ ≤ Game.succProbability
      ((schnorr (Function.Embedding.refl (ZMod 5)) (0 : ZMod 5)).directAttack (PMF.pure (0, 1))
        (guessingImpersonator (linearSimulate
          (fun _ => LinearMap.toSpanSingleton (ZMod 5) (ZMod 5) 0) id
          (Function.Embedding.refl (ZMod 5))))) :=
  schnorr_specialHVZK.inv_card_le_succProbability_directAttack _

end Typed

section WordLevel

open Cslib.Probability

variable {F : PrimeOrderGroupFamily}

-- Checks the word-level guessing probability bound at one-bit challenges (`k n = 1`).
example (setup : ℕ → PMF F.Desc) (n : ℕ) :
    (1 : ℝ≥0) / 2 ≤ Game.succProbability
      (F.schnorrDirectGame setup (fun _ => 1) (F.schnorrGuessingImpersonator fun _ => 1) n) := by
  simpa [pow_one] using PrimeOrderGroupFamily.inv_two_pow_le_succProbability_schnorrDirectGame
    (F := F) setup (fun _ => 1) (fun _ => 1) n le_rfl

-- Checks the zero-bit prepared challenge bound (`m n = 0 ≤ k n`) used in the converse theorem.
example (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ) (n : ℕ) :
    (1 : ℝ≥0) / 2 ^ k n ≤ Game.succProbability
      (F.schnorrDirectGame setup k (F.schnorrGuessingImpersonator fun _ => 0) n) :=
  PrimeOrderGroupFamily.inv_two_pow_le_succProbability_schnorrDirectGame
    (F := F) setup k (fun _ => 0) n (Nat.zero_le _)

-- Probe: checks that `schnorrGuessingImpersonator` is uniform strict PPT for constant `k n = 1`.
example : (F.schnorrGuessingImpersonator fun _ => 1).IsPPT :=
  PrimeOrderGroupFamily.isPPT_schnorrGuessingImpersonator (by fun_prop)

-- Probe: checks that negligible `1 / 2 ^ k n` is necessary for direct-attack security in the
-- ideal-key game at `k n = 1` inside the uniform strict-PPT class.
example (setup : ℕ → PMF F.Desc) :
    ¬ ∀ A : F.SchnorrImpersonator, A.IsPPT →
      Negligible fun n => Game.succProbability (F.schnorrDirectGame setup (fun _ => 1) A n) :=
  fun h => not_negligible_const (by norm_num)
    (PrimeOrderGroupFamily.negligible_inv_two_pow_of_negligible_schnorrDirectGame setup h)

end WordLevel

end CslibFrontierTests.Crypto.SigmaGuessing

/-!
## Tests for BBS04 group signatures (`BBS04GroupSig`)

Concrete positive and negative regression checks over `ZMod 7` (plus small-prime non-vacuity at
`q = 2, 3`) covering faithful `ValidManagerKey` (`h ≠ 0`, `u ≠ 0`, `v ≠ 0`, `ξ₁ • u = h`,
`ξ₂ • v = h` without spurious `4 < q` exclusions), `Option`-returning `keyGenVal` (rejecting
`γ = 0`, `xs i = 0`, `h = 0`, `ξ₁ = 0`, `ξ₂ = 0`, `pair = 0`, duplicate `xs`, and `γ + xs i = 0`),
full uniform `(α, β) ∈ ZMod q × ZMod q` in `signDist` with exact watch-only `T₃` marginal
uniformity (`0` watch-only `T₃` advantage) and `protocol1FullSimDist` alignment with `verify`,
validated `Option`-returning `revokeGroupPublicKey` / `revokeMemberKey`, and negative witnesses
verifying rejection of `w = 0`, kernel `w`, and forged revocation tokens (`x₁⁻¹ • g₂`, bogus `ψ`).
-/

section BBS04GroupSigTests

namespace CslibFrontierTests.Crypto.BBS04GroupSig

open Cslib.Crypto.Protocols.BBS04GroupSig Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev pair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 :=
  LinearMap.mul (ZMod 7) (ZMod 7)

private def hash7 : ℕ → LinearCiphertext (ZMod 7) → SDHCommit (ZMod 7) (ZMod 7) → ZMod 7 :=
  fun m ct R => (m : ZMod 7) + ct.T₁ + ct.T₂ + ct.T₃ + R.1 0 + R.2

private def r7 : Fin 5 → ZMod 7 := ![1, 3, 2, 4, 5]

private def gpk7 : GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7 :=
  mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4

private def gsk7 : Fin 2 → MemberSecretKey (ZMod 7) 7 :=
  fun i => mkMemberKey (1 : ZMod 7) 4 (![1, 2] i)

/-- Positive end-to-end `ZMod 7` execution and negative `ValidManagerKey` / `keyGenVal` /
`verifyBool` / `revokeMemberKey` rejection checks covering `γ = 0`, `xs i = 0`, `h = 0`,
`ξ₁ = 0`, `ξ₂ = 0`, `pair = 0`, duplicate member exponents, `γ + xs i = 0`, keyless `⟨0, 0⟩`
forgery under degenerate pairings, and uniform zero-blinding acceptance (`α = 0` or `β = 0`). -/
theorem bbs04_zmod7_positive_and_negative_invariants :
    -- Valid bundle succeeds with distinct nonzero encryption bases (u = 5, v = 1, h = 3, u != -v)
    (keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![1, 2]).isSome = true ∧
      ValidManagerKey gpk7 ⟨2, 3⟩ ∧
      gpk7.w ≠ 0 ∧
      gpk7.u ≠ -gpk7.v ∧
      verifyBool gpk7 hash7 42 (signWithCoins gpk7 hash7 (gsk7 0) 42 2 3 r7) = true ∧
      verifyBool gpk7 hash7 42 (signWithCoins gpk7 hash7 (gsk7 1) 42 5 1 r7) = true ∧
      -- Full uniform (α, β) ∈ ZMod 7 × ZMod 7 (including 0) verifies and opens cleanly
      verifyBool gpk7 hash7 42 (signWithCoins gpk7 hash7 (gsk7 0) 42 0 3 r7) = true ∧
      verifyBool gpk7 hash7 42 (signWithCoins gpk7 hash7 (gsk7 0) 42 2 0 r7) = true ∧
      verifyBool gpk7 hash7 42 (signWithCoins gpk7 hash7 (gsk7 0) 42 0 0 r7) = true ∧
      openMemberIdx gpk7 ⟨2, 3⟩ hash7 (fun j => (gsk7 j).A) 42
        (signWithCoins gpk7 hash7 (gsk7 0) 42 0 0 r7) = some 0 ∧
      openMemberIdx gpk7 ⟨2, 3⟩ hash7 (fun j => (gsk7 j).A) 42
        (signWithCoins gpk7 hash7 (gsk7 1) 42 5 1 r7) = some 1 ∧
      -- ValidManagerKey and keyGenVal reject h = 0, ξ₁ = 0, and ξ₂ = 0
      ¬ ValidManagerKey (mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 0 ⟨2, 3⟩ 4) ⟨2, 3⟩ ∧
      ¬ ValidManagerKey (mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨0, 3⟩ 4) ⟨0, 3⟩ ∧
      ¬ ValidManagerKey (mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 0⟩ 4) ⟨2, 0⟩ ∧
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 0 ⟨2, 3⟩ 4 ![1, 2] = none ∧
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨0, 3⟩ 4 ![1, 2] = none ∧
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 0⟩ 4 ![1, 2] = none ∧
      -- keyGenVal rejects γ = 0, xs i = 0, pair = 0, duplicate xs, and γ + xs i = 0
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 0 ![1, 2] = none ∧
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![0, 2] = none ∧
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![1, 0] = none ∧
      keyGenVal (q := 7) (1 : ZMod 7) (1 : ZMod 7)
        (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7) 3 ⟨2, 3⟩ 4 ![1, 2] = none ∧
      keyGenVal (0 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![1, 2] = none ∧
      keyGenVal (1 : ZMod 7) (0 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![1, 2] = none ∧
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![1, 1] = none ∧
      keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![3, 1] = none ∧
      -- verifyBool rejects degenerate-pairing ⟨0, 0⟩ forgeries and w = 0 keyless forgeries;
      -- revokeGroupPublicKey / revokeMemberKey reject bogus ψ = 0
      verifyBool
        (mkGroupPublicKey (q := 7) (1 : ZMod 7) (1 : ZMod 7)
          (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7) 3 ⟨2, 3⟩ 4) hash7 42
        (signWithCoins
          (mkGroupPublicKey (q := 7) (1 : ZMod 7) (1 : ZMod 7)
            (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7) 3 ⟨2, 3⟩ 4) hash7
          ⟨0, 0⟩ 42 2 3 r7) = false ∧
      verifyBool (mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 0) hash7 42
        (signWithCoins (mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 0) hash7
          ⟨(5 : ZMod 7)⁻¹, 5⟩ 42 0 0 0) = false ∧
      (revokeGroupPublicKey gpk7 (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7) 6 2).isNone = true ∧
      revokeMemberKey gpk7 (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7) 6 2 (gsk7 0) = none := by
  decide +kernel

/-- Faithful `ValidManagerKey` matches BBS04 (`h ≠ 0 ∧ ξ₁ ≠ 0 ∧ ξ₂ ≠ 0`) across all primes `q`
without spurious `4 < q` or `u ≠ v` restrictions, admitting valid manager keys at `q = 2` and
`q = 3` (and non-empty `keyGenVal` bundles at `q = 3`). -/
theorem bbs04_validManagerKey_small_primes_no_spurious_bound :
    ValidManagerKey
      (mkGroupPublicKey (q := 2) (1 : ZMod 2) (1 : ZMod 2)
        (LinearMap.mul (ZMod 2) (ZMod 2)) 1 ⟨1, 1⟩ 1) ⟨1, 1⟩ ∧
    ValidManagerKey
      (mkGroupPublicKey (q := 3) (1 : ZMod 3) (1 : ZMod 3)
        (LinearMap.mul (ZMod 3) (ZMod 3)) 2 ⟨1, 2⟩ 1) ⟨1, 2⟩ ∧
    (keyGenVal (q := 3) (1 : ZMod 3) (1 : ZMod 3)
      (LinearMap.mul (ZMod 3) (ZMod 3)) 2 ⟨1, 2⟩ 1 ![1]).isSome = true ∧
    ∀ (gpk : GroupPublicKey (ZMod 3) (ZMod 3) (ZMod 3) 3) (gmsk : ManagerSecretKey 3),
      ValidManagerKey gpk gmsk → gmsk.ξ₁ ≠ 0 ∧ gmsk.ξ₂ ≠ 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ _ hv => scalars_ne_zero_of_validManagerKey hv⟩

private theorem keyGenVal_kb7 :
    keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![1, 2] =
      some ⟨gpk7, ⟨2, 3⟩, gsk7⟩ :=
  (keyGenVal_eq_some_iff (1 : ZMod 7) (1 : ZMod 7) pair7 3 ⟨2, 3⟩ 4 ![1, 2]
    ⟨gpk7, ⟨2, 3⟩, gsk7⟩).mpr
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, rfl⟩

/-- Uniform `signDist` watch-only `T₃` marginal invariance (exact `0` watch-only `T₃`
distinguishing advantage across every predicate `D : ZMod 7 → Bool`), `protocol1FullSimDist`
alignment with `verify` across 100% of simulated transcripts (including `T₁ = 0 ∧ T₂ = 0`), and
interface `iff` characterizations on `ZMod 7`. -/
theorem bbs04_uniform_blinding_zero_T3_advantage_and_sim_sync :
    (∀ h : ZMod 7, ∀ gmsk : ManagerSecretKey 7,
      ValidManagerKey (mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 h gmsk 4) gmsk ↔
        h ≠ 0 ∧ gmsk.ξ₁ ≠ 0 ∧ gmsk.ξ₂ ≠ 0) ∧
    (∀ α β : ZMod 7,
      verifyBool gpk7 hash7 42 (signWithCoins gpk7 hash7 (gsk7 0) 42 α β r7) = true) ∧
    (∀ m : ℕ,
      (signDist gpk7 hash7 (gsk7 0) m).map (fun σ => σ.ct.T₃) =
        (signDist gpk7 hash7 (gsk7 1) m).map (fun σ => σ.ct.T₃)) ∧
    (∀ (m : ℕ) (D : ZMod 7 → Bool),
      ((signDist gpk7 hash7 (gsk7 0) m).map (fun σ => D σ.ct.T₃)) true =
        ((signDist gpk7 hash7 (gsk7 1) m).map (fun σ => D σ.ct.T₃)) true) ∧
    (∀ tr ∈ (protocol1FullSimDist gpk7 (Function.Embedding.refl (ZMod 7))).support,
      ∀ (H : ℕ → LinearCiphertext (ZMod 7) → SDHCommit (ZMod 7) (ZMod 7) → ZMod 7) (m : ℕ),
        H m tr.ct tr.commit = tr.challenge →
          verify gpk7 H m ⟨tr.ct, tr.challenge, tr.response⟩) ∧
    (∀ i : Fin 2, ∀ m : ℕ,
      ∀ σ ∈ (signDist gpk7 hash7 (gsk7 i) m).support,
        verify gpk7 hash7 m σ ∧
          openSig gpk7 ⟨2, 3⟩ hash7 m σ = some (gsk7 i).A ∧
          openMemberIdx gpk7 ⟨2, 3⟩ hash7 (fun j => (gsk7 j).A) m σ = some i) := by
  have hkb := keyGenVal_kb7
  obtain ⟨hvalid, hpair, _, _, hmem⟩ := keyGenVal_sound hkb
  have hpw := pair_w_ne_zero_of_keyGenVal hkb
  have hdiff : (gsk7 0).A - (gsk7 1).A = (6 : ZMod 7) • gpk7.h := by decide +kernel
  refine ⟨fun h gmsk => validManagerKey_mkGroupPublicKey_iff 1 1 pair7 h gmsk 4,
    fun α β => ?_,
    fun m => map_T₃_signDist_eq gpk7 hash7 m (gsk7 0) (gsk7 1) hdiff,
    fun m D => ?_,
    fun _ htr H m hH => verify_of_mem_support_protocol1FullSimDist gpk7 hpair hpw htr H m hH,
    fun i m _ hσ => ⟨verify_of_mem_support_signDist gpk7 hpair hpw hash7 (gsk7 i) (hmem i).2.2 m hσ,
      openSig_of_mem_support_signDist gpk7 ⟨2, 3⟩ hvalid hpair hpw hash7
        (gsk7 i) (hmem i).2.2 m hσ,
      openMemberIdx_of_mem_support_signDist hkb i hash7 m hσ⟩⟩
  · rw [verifyBool_eq_true_iff]
    exact (verify_signWithCoins_iff gpk7 hash7 (gsk7 0) (hmem 0).2.2 42 α β r7).mpr ⟨hpair, hpw⟩
  · have hT3 := congrArg (fun p => p.map D)
      (map_T₃_signDist_eq gpk7 hash7 m (gsk7 0) (gsk7 1) hdiff)
    simp only [PMF.map_comp, Function.comp_def] at hT3
    exact congrFun (congrArg DFunLike.coe hT3) true

/-- Post-revocation end-to-end soundness on `ZMod 7`: revoking member `1` (`x₁ = 2`) with the
honest token `A₁* = (4 + 2)⁻¹` returns `some gpk'` preserving `ValidManagerKey`, `e(ĝ₁, ĝ₂) ≠ 0`,
`e(ĝ₁, ŵ) ≠ 0`, and `ŵ ≠ 0`, returns `none` on member `1`'s key, and updates member `0`
(`x₀ = 1`) to `some sk₀'` whose `signDist` signatures verify and open to `some sk₀'.A`. -/
theorem bbs04_revocation_post_update_signing_and_opening :
    let A₁Star : ZMod 7 := (4 + 2 : ZMod 7)⁻¹
    ∃ gpk' : GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7,
      revokeGroupPublicKey gpk7 LinearMap.id A₁Star 2 = some gpk' ∧
      revokeMemberKey gpk7 LinearMap.id A₁Star 2 (gsk7 1) = none ∧
      ValidManagerKey gpk' ⟨2, 3⟩ ∧
      gpk'.pair gpk'.g₁ gpk'.g₂ ≠ 0 ∧
      gpk'.pair gpk'.g₁ gpk'.w ≠ 0 ∧
      gpk'.w ≠ 0 ∧
      ∃ sk₀' : MemberSecretKey (ZMod 7) 7,
        revokeMemberKey gpk7 LinearMap.id A₁Star 2 (gsk7 0) = some sk₀' ∧
          IsSDHPair gpk' sk₀' ∧
          ∀ σ ∈ (signDist gpk' hash7 sk₀' 99).support,
            verify gpk' hash7 99 σ ∧ openSig gpk' ⟨2, 3⟩ hash7 99 σ = some sk₀'.A := by
  intro A₁Star
  have hkb := keyGenVal_kb7
  obtain ⟨hvalid, hpair, _, _, _⟩ := keyGenVal_sound hkb
  have hrev : ((4 : ZMod 7) + 2) • A₁Star = gpk7.g₂ := by decide +kernel
  have hmem0 : ((4 : ZMod 7) + (gsk7 0).x) • (gsk7 0).A = gpk7.g₁ := by decide +kernel
  have hnone : revokeMemberKey gpk7 LinearMap.id A₁Star 2 (gsk7 1) = none :=
    (revokeMemberKey_eq_none_iff gpk7 LinearMap.id A₁Star 2 (gsk7 1)).mpr (Or.inr rfl)
  obtain ⟨gpk', hgpk', -, -, -, -, sk₀', hsk₀', -, -, hsdh'⟩ :=
    revoke_isSDHPair gpk7 LinearMap.id rfl 4 2 rfl (by decide) hpair A₁Star hrev
      (gsk7 0) hmem0 (by decide)
  obtain ⟨hvalidIff, hpair', hpw', hw'⟩ := revokeGroupPublicKey_sound hgpk'
  have hvalid' : ValidManagerKey gpk' ⟨2, 3⟩ := (hvalidIff ⟨2, 3⟩).mpr hvalid
  exact ⟨gpk', hgpk', hnone, hvalid', hpair', hpw', hw', sk₀', hsk₀', hsdh', fun σ hσ =>
    ⟨verify_of_mem_support_signDist gpk' hpair' hpw' hash7 sk₀' hsdh' 99 hσ,
     openSig_of_mem_support_signDist gpk' ⟨2, 3⟩ hvalid' hpair' hpw' hash7 sk₀' hsdh' 99 hσ⟩⟩

/-- General negative regression witness: from any `keyGenVal`-accepted bundle `kb` and nonzero
`x₁ ≠ 0`, the publicly computable fake revocation token `A₁* = x₁⁻¹ • kb.gpk.g₂` fails
`ValidRevocationToken` and is rejected (`none`) by both `revokeGroupPublicKey` and
`revokeMemberKey` (for every member), and any manually constructed `w = 0` public key fails
`verify` and `verifyBool` on every signature. -/
theorem bbs04_fake_revocation_zero_w_neutralized
    {G₁ G₂ GT : Type} {q n : ℕ} [Fact q.Prime]
    [AddCommGroup G₁] [Module (ZMod q) G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    {g₁ : G₁} {g₂ : G₂} {pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT}
    {h : G₁} {gmsk : ManagerSecretKey q} {γ : ZMod q} {xs : Fin n → ZMod q}
    {kb : KeyBundle G₁ G₂ GT q n}
    (hkb : keyGenVal g₁ g₂ pair h gmsk γ xs = some kb)
    (ψ : G₂ →ₗ[ZMod q] G₁) (x₁ : ZMod q) (hx₁ : x₁ ≠ 0) :
    let A₁Star : G₂ := x₁⁻¹ • kb.gpk.g₂
    let gpkZeroW : GroupPublicKey G₁ G₂ GT q :=
      { g₁ := ψ A₁Star, g₂ := A₁Star, h := kb.gpk.h, u := kb.gpk.u, v := kb.gpk.v,
        w := 0, pair := kb.gpk.pair }
    ValidManagerKey kb.gpk kb.gmsk ∧
      kb.gpk.w ≠ 0 ∧
      ¬ ValidRevocationToken kb.gpk ψ A₁Star x₁ ∧
      revokeGroupPublicKey kb.gpk ψ A₁Star x₁ = none ∧
      (∀ i : Fin n, revokeMemberKey kb.gpk ψ A₁Star x₁ (kb.gsk i) = none) ∧
      (∀ {Msg : Type} (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
        (m : Msg) (σ : GroupSignature G₁ q),
        ¬ verify gpkZeroW H m σ ∧ verifyBool gpkZeroW H m σ = false) := by
  intro A₁Star gpkZeroW
  obtain ⟨hvalid, -, hw, -, -⟩ := keyGenVal_sound hkb
  have hzero : x₁ • A₁Star = kb.gpk.g₂ := by
    dsimp only [A₁Star]
    rw [← mul_smul, mul_inv_cancel₀ hx₁, one_smul]
  obtain ⟨hnot, hpub, hmem⟩ := revoke_rejects_zero_w_token kb.gpk ψ A₁Star x₁ hzero
  refine ⟨hvalid, hw, hnot, hpub, fun i => hmem (kb.gsk i), fun H m σ => ?_⟩
  have hnv : ¬ verify gpkZeroW H m σ := fun hv => w_ne_zero_of_verify hv rfl
  exact ⟨hnv, Bool.eq_false_iff.mpr fun ht => hnv ((verifyBool_eq_true_iff _ _ _ _).mp ht)⟩

/-- Concrete `ZMod 7` regression witnesses verifying neutralization of fake revocation tokens
(`A₁* = 2⁻¹`, `A₁* = 0`, wrong nonzero `A₁* = 1`, bogus `ψ = 0`), uniqueness of the honest
revocation token `(4 + 2)⁻¹ = 6` via `eq_smul_of_validRevocationToken`, and rejection of both
`w = 0` and degenerate right-kernel `w ≠ 0` (`e(g₁, w) = 0`) keyless forgeries in `verifyBool` and
`openSig`. -/
theorem bbs04_zmod7_invalid_revocation_and_zero_w_rejected :
    let gmsk7 : ManagerSecretKey 7 := ⟨2, 5⟩
    let gpk0 := mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk7 4
    let gsk0 : Fin 2 → MemberSecretKey (ZMod 7) 7 := fun i => mkMemberKey (1 : ZMod 7) 4 (![1, 2] i)
    let A₁StarFake : ZMod 7 := (2 : ZMod 7)⁻¹
    let gpkZeroW : GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7 :=
      { g₁ := A₁StarFake, g₂ := A₁StarFake, h := gpk0.h, u := gpk0.u, v := gpk0.v,
        w := 0, pair := pair7 }
    let skForge : MemberSecretKey (ZMod 7) 7 := ⟨(5 : ZMod 7)⁻¹ • gpkZeroW.g₁, 5⟩
    let σForge := signWithCoins gpkZeroW hash7 skForge 42 0 0 0
    let pairDeg : ZMod 7 →ₗ[ZMod 7] (ZMod 7 × ZMod 7) →ₗ[ZMod 7] ZMod 7 :=
      (LinearMap.mul (ZMod 7) (ZMod 7)).compl₂ (LinearMap.fst (ZMod 7) (ZMod 7) (ZMod 7))
    let gpkKerW : GroupPublicKey (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) 7 :=
      { g₁ := 1, g₂ := (1, 0), h := 3, u := 5, v := 1, w := (0, 1), pair := pairDeg }
    (revokeGroupPublicKey gpk0 LinearMap.id A₁StarFake 2).isNone = true ∧
      revokeMemberKey gpk0 LinearMap.id A₁StarFake 2 (gsk0 0) = none ∧
      revokeMemberKey gpk0 LinearMap.id A₁StarFake 2 (gsk0 1) = none ∧
      (revokeGroupPublicKey gpk0 LinearMap.id 0 2).isNone = true ∧
      (revokeGroupPublicKey gpk0 LinearMap.id 1 2).isNone = true ∧
      revokeMemberKey gpk0 LinearMap.id 1 2 (gsk0 0) = none ∧
      verifyBool gpkZeroW hash7 42 σForge = false ∧
      openSig gpkZeroW gmsk7 hash7 42 σForge = none ∧
      gpkKerW.pair gpkKerW.g₁ gpkKerW.g₂ ≠ 0 ∧
      gpkKerW.w ≠ 0 ∧
      verifyBool gpkKerW hash7 42 (signWithCoins gpkKerW hash7 ⟨(5 : ZMod 7)⁻¹, 5⟩ 42 0 0 0) =
        false ∧
      (∀ A₁Star : ZMod 7, ValidRevocationToken gpk0 LinearMap.id A₁Star 2 →
        A₁Star = (4 + 2 : ZMod 7)⁻¹) := by
  intro gmsk7 gpk0 gsk0 A₁StarFake gpkZeroW skForge σForge pairDeg gpkKerW
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun A₁Star htok => ?_⟩
  have hndL : ∀ a : ZMod 7, gpk0.pair a gpk0.g₂ = 0 → a = 0 := fun a ha => by
    simpa [gpk0, mkGroupPublicKey, pair7] using ha
  have hndR : ∀ b : ZMod 7, gpk0.pair gpk0.g₁ b = 0 → b = 0 := fun b hb => by
    simpa [gpk0, mkGroupPublicKey, pair7] using hb
  have huniq :=
    (eq_smul_of_validRevocationToken gpk0 LinearMap.id 4 2 rfl hndL hndR A₁Star htok).2.2.1
  simpa [gpk0, mkGroupPublicKey] using huniq

end CslibFrontierTests.Crypto.BBS04GroupSig

end BBS04GroupSigTests
