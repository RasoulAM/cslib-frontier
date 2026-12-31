/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIPStar.AnswerFraming
public import CslibFrontier.Computability.Complexity.Classes.MIPStar.Defs
public import CslibFrontier.Computability.PCP.TwoProverGame.CL.Sampler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.PCP.TwoProverGame.CL.SamplerClosure
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Normal-form `MIP*` verifiers and bridge to `Cslib.Complexity.GameVerifier`

A *normal-form `ℓ`-level verifier* (`Cslib.Complexity.MIPStar.NormalFormVerifier`,
[Ji, Natarajan, Vidick, Wright and Yuen, §5.4, Definitions 5.31-5.32][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)) pairs a native `MultiTapeTM`-backed
conditionally linear sampler `Cslib.PCP.CL.CLSampler ℓ` with a native `MultiTapeTM` decider
`Turing.MultiTapeTM.Universal.Desc` that halts on all raw indexed inputs and accepts only question
pairs of length `sampler.dim n`. The compression pipeline freezes `ℓ = clLevels = 9`.

Both explicit polynomial bounds (`PolyBounded`: `sampler.dim n ≤ C * (n + 2) ^ d`,
`sampler.TimeBoundAt n (C * (n + 2) ^ d) deg`, `DeciderTimeBoundAt n (C * (n + 2) ^ d) deg`) and
the single-parameter JNVWY20 bound (`IsLambdaBounded lam`: description sizes `≤ lam` and for
`n ≥ 2` both dimension and degree-tracked runtimes `≤ n ^ lam`) explicitly carry the dimension
bound alongside the runtime clock, matching the binary `encNat (dim n)` boundary documented on
`Cslib.PCP.CL.CLSampler.TimeBoundAt`.

The bridge `Cslib.Complexity.MIPStar.familyToGameVerifier` (specialized to a fixed verifier by
`Cslib.Complexity.MIPStar.NormalFormVerifier.toGameVerifier`) compiles any uniform family of
normal-form verifiers into landed `Cslib.Complexity.GameVerifier` using sentinel-bit fixed-length
answer framing (`AnswerFraming.lean`), preserving exact `TwoProverGame.quantumValue` and
certifying `GameVerifier.IsPolyTime` from explicit polynomial clocks.

## Main definitions

* `Cslib.Complexity.MIPStar.encDeciderPayload`, `Cslib.Complexity.MIPStar.decDeciderPayload`,
  `Cslib.Complexity.MIPStar.encDeciderInput`: canonical framed decider payload and binary-indexed
  input encodings.
* `Cslib.Complexity.MIPStar.DeciderAccepts`: acceptance of a `Universal.Desc` decider.
* `Cslib.Complexity.MIPStar.NormalFormVerifier`: native `MultiTapeTM` `ℓ`-level normal-form
  verifier.
* `Cslib.Complexity.MIPStar.NormalFormVerifier.game`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.valStar`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.HasPerfectPCC`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.RejectsLong`: game semantics and completeness/length
  predicates.
* `Cslib.Complexity.MIPStar.NormalFormVerifier.PolyBounded`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.IsLambdaBounded`: explicit polynomial clock and
  dimension bounds.
* `Cslib.Complexity.MIPStar.familyToGameVerifier`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.toGameVerifier`: bridge to
  `Cslib.Complexity.GameVerifier`.

## Main results

* `Cslib.Complexity.MIPStar.NormalFormVerifier.valStar_eq_of_rejectsLong`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.hasPerfectPCC_of_le`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.hasPerfectPCC_implies_valStar_eq_one`: answer-bound
  widening and completeness-to-value bridge.
* `Cslib.Complexity.MIPStar.NormalFormVerifier.PolyBounded.isLambdaBounded`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.IsLambdaBounded.mono`: conversion from explicit
  polynomial bounds to `IsLambdaBounded`.
* `Cslib.Complexity.MIPStar.familyToGameVerifier_quantumValue`,
  `Cslib.Complexity.MIPStar.familyToGameVerifier_isPolyTime`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.toGameVerifier_quantumValue`,
  `Cslib.Complexity.MIPStar.NormalFormVerifier.toGameVerifier_isPolyTime`: exact `quantumValue`
  preservation and polynomial-time verification of the `GameVerifier` bridge.
* `Cslib.Complexity.MIPStar.NormalFormVerifier.exists_anchored_witness`: non-vacuity certificate
  building a 9-level `NormalFormVerifier clLevels` atop
  `CLSampler.exists_anchored_bitLenIdentitySampler_clLevels` with `IsLambdaBounded`,
  `HasPerfectPCC`, `RejectsLong`, and a `GameVerifier ℕ` bridge witness.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §5.3 (Definition 5.29) and §5.4 (Definitions 5.30-5.33).
* Architectural design of `NormalFormVerifier`, `IsLambdaBounded`, and `RejectsLong` informed by
  Thomas Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural reference only, no code
  copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner (`MIPStar/Defs`),
  Karn Seth (`Complexity/PolyTime/Nat/Binary`, `Probability/PMF/Uniform`), and Josha Dekker,
  Devon Tuma, Kexing Ying, and Renfei Zhou (`Probability/PMF/Uniform`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Complexity.MIPStar

open Cslib.PCP Cslib.PCP.CL Cslib.BitString Cslib.Probability Turing.MultiTapeTM

/-! ## Decider input encodings and acceptance semantics -/

/-- Canonical framed encoding of a decider payload `((x, y), (a, b))` (question pair framed before
answer pair). Matches `GameVerifier.decide`'s payload layout and embeds directly into
`encIndexedBits`. -/
abbrev encDeciderPayload :
    (List Bool × List Bool) × (List Bool × List Bool) ↪ List Bool :=
  encProd (encProd encBits encBits) (encProd encBits encBits)

/-- Total polynomial-time decoder for `encDeciderPayload`. -/
@[expose] def decDeciderPayload : Decoder encDeciderPayload :=
  Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) (Decoder.pair Decoder.bits Decoder.bits)

/-- Canonical binary-indexed decider input `(n, ((x, y), (a, b)))`: binary game index `encNat n`
framed before `encDeciderPayload ((x, y), (a, b))`, definitionally equal to
`encIndexedBits (n, encDeciderPayload payload)`. -/
abbrev encDeciderInput :
    ℕ × (List Bool × List Bool) × (List Bool × List Bool) ↪ List Bool :=
  encProd encNat encDeciderPayload

/-- Total decoding of `encDeciderPayload` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decDeciderPayload {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => decDeciderPayload.decode (f a)) enc encDeciderPayload :=
  decDeciderPayload.computableInPolyTime.comp hf

/-- Encoding a computed decider payload as raw bits is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encDeciderPayload {α : Type} {enc : α ↪ List Bool}
    {f : α → (List Bool × List Bool) × (List Bool × List Bool)}
    (hf : ComputableInPolyTime f enc encDeciderPayload) :
    ComputableInPolyTime (fun a => encDeciderPayload (f a)) enc encBits :=
  ComputableInPolyTime.encoding_comp hf

/-- A decider `Universal.Desc` accepts `(n, x, y, a, b)` when `Universal.runWord` halts on
`encDeciderInput (n, (x, y), (a, b))` with the single-bit word `[true]`. -/
@[expose] def DeciderAccepts (d : Universal.Desc) (n : ℕ) (x y a b : List Bool) : Prop :=
  ∃ t, Universal.runWord d (encDeciderInput (n, (x, y), (a, b))) t = some [true]

/-- If `d` halts with word `o` on `encDeciderInput (n, (x, y), (a, b))`, then `DeciderAccepts`
holds iff `o = [true]`. -/
theorem deciderAccepts_iff_of_runWord {d : Universal.Desc} {n t : ℕ} {x y a b o : List Bool}
    (h : Universal.runWord d (encDeciderInput (n, (x, y), (a, b))) t = some o) :
    DeciderAccepts d n x y a b ↔ o = [true] := by
  constructor
  · rintro ⟨t', ht'⟩
    exact Option.some.inj ((Universal.runWord_mono (Nat.le_max_left t t') h).symm.trans
      (Universal.runWord_mono (Nat.le_max_right t t') ht'))
  · rintro rfl
    exact ⟨t, h⟩

/-- Under a degree-tracked step bound `DescTimeBoundAt d n T deg`, `DeciderAccepts` is decided by
a single clocked `Universal.runWord` execution. -/
theorem deciderAccepts_iff_runWord_of_timeBoundAt {d : Universal.Desc} {n T deg : ℕ}
    (hbd : DescTimeBoundAt d n T deg) (x y a b : List Bool) :
    DeciderAccepts d n x y a b ↔
      Universal.runWord d (encDeciderInput (n, (x, y), (a, b)))
        (T * ((encDeciderPayload ((x, y), (a, b))).length + 1) ^ deg) = some [true] := by
  constructor
  · exact hbd.runWord_eq_of_exists
  · intro h
    exact ⟨_, h⟩

/-! ## Normal-form verifiers (`NormalFormVerifier`) and boundedness predicates -/

/-- A **normal-form `ℓ`-level verifier** ([JNVWY2020, §5.4, Definition 5.31][JNVWY2020]) in
`cslib-frontier`'s native `MultiTapeTM` model: an `ℓ`-level `CLSampler` together with a total
`Universal.Desc` decider that accepts only question strings of length `sampler.dim n`. -/
structure NormalFormVerifier (ℓ : ℕ) where
  /-- The `ℓ`-level conditionally linear question sampler. -/
  sampler : CLSampler ℓ
  /-- Native `MultiTapeTM` universal description deciding acceptance on `encDeciderInput`. -/
  decider : Universal.Desc
  /-- The decider halts on every raw indexed input `encIndexedBits (n, z)`. -/
  decider_halts : ∀ n (z : List Bool),
    ∃ t, (Universal.runWord decider (encIndexedBits (n, z)) t).isSome = true
  /-- The decider accepts only question strings of length `sampler.dim n`. -/
  accepts_length : ∀ n x y a b,
    DeciderAccepts decider n x y a b → x.length = sampler.dim n ∧ y.length = sampler.dim n

namespace NormalFormVerifier

variable {ℓ : ℕ} (V : NormalFormVerifier ℓ)

/-- Acceptance predicate of `V` at index `n` on questions `(x, y)` and answers `(a, b)`. -/
@[expose] def Accepts (n : ℕ) (x y a b : List Bool) : Prop :=
  DeciderAccepts V.decider n x y a b

/-- Degree-tracked step bound for `V.decider` at game index `n`. -/
@[expose] def DeciderTimeBoundAt (n T deg : ℕ) : Prop :=
  DescTimeBoundAt V.decider n T deg

/-- The `n`-th game `𝒱_n` played with variable-length answers of length at most `T`. -/
@[expose] noncomputable def game (n T : ℕ) :
    TwoProverGame (List Bool) (List Bool) (BoundedAns T) (BoundedAns T) where
  questions := V.sampler.questionBitDist n
  accepts x y a b := V.Accepts n x y a.val b.val

/-- Question distribution of `V.game n T`. -/
@[simp, scoped grind =]
theorem game_questions (n T : ℕ) : (V.game n T).questions = V.sampler.questionBitDist n := by
  unfold game
  rfl

/-- Acceptance predicate of `V.game n T`. -/
@[simp, scoped grind =]
theorem game_accepts (n T : ℕ) (x y : List Bool) (a b : BoundedAns T) :
    (V.game n T).accepts x y a b = V.Accepts n x y a.val b.val := by
  unfold game
  rfl

/-- The entangled value `val*(𝒱_n)` with answer length bound `T`. -/
@[expose] noncomputable def valStar (n T : ℕ) : ℝ :=
  (V.game n T).quantumValue

/-- `V` admits a perfect projective commuting synchronous strategy on `(V.game n T).doubled`. -/
@[expose] def HasPerfectPCC (n T : ℕ) : Prop :=
  (V.game n T).HasPerfectPCC

/-- `V` rejects every answer string strictly longer than `T` at index `n`. -/
@[expose] def RejectsLong (n T : ℕ) : Prop :=
  ∀ x y a b, T < a.length ∨ T < b.length → ¬ V.Accepts n x y a b

/-- `V.HasPerfectPCC n T` implies `V.valStar n T = 1`. -/
theorem hasPerfectPCC_implies_valStar_eq_one {n T : ℕ} (h : V.HasPerfectPCC n T) :
    V.valStar n T = 1 :=
  TwoProverGame.HasPerfectPCC.quantumValue_eq_one h

/-- `V.valStar n T` is nonnegative. -/
theorem valStar_nonneg (n T : ℕ) : 0 ≤ V.valStar n T :=
  (V.game n T).quantumValue_nonneg

/-- If `V` rejects every answer pair at index `n` within bound `T`, then `V.valStar n T = 0`. -/
theorem valStar_eq_zero_of_all_reject {n T : ℕ}
    (hrej : ∀ x y (a b : BoundedAns T), ¬ V.Accepts n x y a.val b.val) :
    V.valStar n T = 0 := by
  refine le_antisymm ((V.game n T).quantumValue_le le_rfl fun S => ?_) (V.valStar_nonneg n T)
  have hset : {z | (V.game n T).AcceptsRound z} = ∅ := by
    ext ⟨⟨x, y⟩, a, b⟩
    simp [TwoProverGame.acceptsRound_eq, hrej x y a b]
  rw [TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb_eq, hset]
  simp

/-- Widening the answer length bound preserves `HasPerfectPCC`. -/
theorem hasPerfectPCC_of_le {n T₁ T₂ : ℕ} (hle : T₁ ≤ T₂) (h : V.HasPerfectPCC n T₁) :
    V.HasPerfectPCC n T₂ :=
  TwoProverGame.HasPerfectPCC.mapAnswers h (fun u => ⟨u.val, u.property.trans hle⟩)
    rfl fun _ _ _ _ _ hab => hab

/-- If `V` rejects all answers longer than `T₁` at index `n`, widening `T₁ ≤ T₂` preserves
`valStar` identically. -/
theorem valStar_eq_of_rejectsLong {n T₁ T₂ : ℕ} (hrej : V.RejectsLong n T₁) (hle : T₁ ≤ T₂) :
    V.valStar n T₂ = V.valStar n T₁ :=
  quantumValue_widenBoundedAns_eq hle (V.game n T₁) (V.game n T₂) rfl
    (fun _ _ _ _ => Iff.rfl) (fun x y a b h => hrej x y a.val b.val h)

/-- Two verifiers with identical question distribution and acceptance predicate at index `n` have
identical `valStar`. -/
theorem valStar_congr {V₁ V₂ : NormalFormVerifier ℓ} {n T : ℕ}
    (hq : V₁.sampler.questionBitDist n = V₂.sampler.questionBitDist n)
    (hacc : ∀ x y a b, V₁.Accepts n x y a b ↔ V₂.Accepts n x y a b) :
    V₁.valStar n T = V₂.valStar n T := by
  have hg : V₁.game n T = V₂.game n T := by
    unfold game
    congr 1
    funext x y a b
    exact propext (hacc x y a.val b.val)
  unfold valStar
  rw [hg]

/-- Congruence of `HasPerfectPCC` for normal-form verifiers sharing question distribution and
acceptance predicate at index `n`. -/
theorem hasPerfectPCC_congr {V₁ V₂ : NormalFormVerifier ℓ} {n T : ℕ}
    (hq : V₁.sampler.questionBitDist n = V₂.sampler.questionBitDist n)
    (hacc : ∀ x y a b, V₁.Accepts n x y a b ↔ V₂.Accepts n x y a b) :
    V₁.HasPerfectPCC n T ↔ V₂.HasPerfectPCC n T :=
  TwoProverGame.HasPerfectPCC.congr hq fun x y _ a b => hacc x y a.val b.val

/-- Explicit polynomial bound carrying BOTH the runtime clock `T(n) = C * (n + 2) ^ d` and the
explicit dimension bound `V.sampler.dim n ≤ T(n)` at every index `n`. -/
@[expose] def PolyBounded (C d deg : ℕ) : Prop :=
  ∀ n,
    V.sampler.dim n ≤ C * (n + 2) ^ d ∧
      V.sampler.TimeBoundAt n (C * (n + 2) ^ d) deg ∧
      V.DeciderTimeBoundAt n (C * (n + 2) ^ d) deg

/-- `λ`-boundedness of a normal-form verifier ([JNVWY2020, §5.4, Definition 5.32][JNVWY2020]): both
description lengths are at most `lam`, and for every `n ≥ 2` both `sampler.dim n` and the
degree-`lam` runtime clocks of the sampler and decider are at most `n ^ lam`. -/
@[expose] def IsLambdaBounded (lam : ℕ) : Prop :=
  Universal.descLen V.sampler.desc ≤ lam ∧
    Universal.descLen V.decider ≤ lam ∧
    ∀ n, 2 ≤ n →
      V.sampler.dim n ≤ n ^ lam ∧
        V.sampler.TimeBoundAt n (n ^ lam) lam ∧
        V.DeciderTimeBoundAt n (n ^ lam) lam

/-- `IsLambdaBounded` is monotone in `lam`. -/
theorem IsLambdaBounded.mono {V : NormalFormVerifier ℓ} {lam lam' : ℕ} (hle : lam ≤ lam')
    (h : V.IsLambdaBounded lam) : V.IsLambdaBounded lam' := by
  refine ⟨h.1.trans hle, h.2.1.trans hle, fun n hn => ?_⟩
  obtain ⟨hd, hs, hdec⟩ := h.2.2 n hn
  have hpow : n ^ lam ≤ n ^ lam' := Nat.pow_le_pow_right (by omega) hle
  exact ⟨hd.trans hpow, hs.mono hpow hle, hdec.mono hpow hle⟩

private theorem poly_le_pow_of_two_le {C d n : ℕ} (hn : 2 ≤ n) :
    C * (n + 2) ^ d ≤ n ^ (C * 2 ^ d + d) := by
  have h1 : (n + 2) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : C * 2 ^ d ≤ 2 ^ (C * 2 ^ d) := Nat.lt_two_pow_self.le
  have h3 : 2 ^ (C * 2 ^ d) ≤ n ^ (C * 2 ^ d) := Nat.pow_le_pow_left hn _
  calc C * (n + 2) ^ d
      ≤ C * (2 * n) ^ d := Nat.mul_le_mul_left C h1
    _ = (C * 2 ^ d) * n ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ n ^ (C * 2 ^ d) * n ^ d := Nat.mul_le_mul_right _ (h2.trans h3)
    _ = n ^ (C * 2 ^ d + d) := (Nat.pow_add n _ _).symm

/-- Any explicitly `PolyBounded V C d deg` verifier satisfies `IsLambdaBounded V lam` for an
explicit parameter `lam`. -/
theorem PolyBounded.isLambdaBounded {V : NormalFormVerifier ℓ} {C d deg : ℕ}
    (h : V.PolyBounded C d deg) :
    V.IsLambdaBounded
      (max (max (Universal.descLen V.sampler.desc) (Universal.descLen V.decider))
        (max deg (C * 2 ^ d + d))) := by
  set lam := max (max (Universal.descLen V.sampler.desc) (Universal.descLen V.decider))
    (max deg (C * 2 ^ d + d))
  have hS : Universal.descLen V.sampler.desc ≤ lam :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hD : Universal.descLen V.decider ≤ lam :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hdeg : deg ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hexp : C * 2 ^ d + d ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hS, hD, fun n hn => ?_⟩
  obtain ⟨hdim, hst, hdt⟩ := h n
  have hclk : C * (n + 2) ^ d ≤ n ^ lam :=
    (poly_le_pow_of_two_le hn).trans (Nat.pow_le_pow_right (by omega) hexp)
  exact ⟨hdim.trans hclk, hst.mono hclk hdeg, hdt.mono hclk hdeg⟩

end NormalFormVerifier

/-! ## Bridge to `Cslib.Complexity.GameVerifier` -/

private theorem uniformBool_map_take {s B : ℕ} (hs : s ≤ B) :
    (PMF.uniformOfFintype (Fin B → Bool)).map (fun r => (List.ofFn r).take s) =
      (PMF.uniformOfFintype (Fin s → Bool)).map List.ofFn := by
  have hfun : (fun r : Fin B → Bool => (List.ofFn r).take s) =
      List.ofFn ∘ fun r i => r (Fin.castLEEmb hs i) := funext fun r =>
    List.ext_getElem (by simp [hs]) fun i _ _ => by simp
  rw [hfun, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb hs)]

/-- Compile a uniform family of `ℓ`-level normal-form verifiers `V : α → NormalFormVerifier ℓ`
evaluated at index `idx : α → ℕ` into a native `Cslib.Complexity.GameVerifier α` using sentinel-bit
fixed-length answer framing. -/
def familyToGameVerifier {α : Type} {ℓ : ℕ} (V : α → NormalFormVerifier ℓ) (idx : α → ℕ)
    (length : Polynomial ℕ) (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ)
    (T_ans : α → ℕ) : GameVerifier α where
  length := length
  sample
    | (a, r) =>
      let n := idx a
      let dS := (V a).sampler.desc
      let rdim := Universal.runWord dS (encIndexedCLQuery (n, .dimension))
        (T_S a * ((encCLQuery .dimension).length + 1) ^ degS)
      let s := min (ofBits (rdim.getD [])) r.length
      let seed := r.take s
      let qA := encCLQuery (.marginal .alice ℓ seed)
      let qB := encCLQuery (.marginal .bob ℓ seed)
      let x := (Universal.runWord dS (encIndexedBits (n, qA))
        (T_S a * (qA.length + 1) ^ degS)).getD []
      let y := (Universal.runWord dS (encIndexedBits (n, qB))
        (T_S a * (qB.length + 1) ^ degS)).getD []
      (x, y)
  decide
    | (a, xy, (u, v)) =>
      match sentinelUnframe u, sentinelUnframe v with
      | some ua, some ub =>
        if ua.length ≤ T_ans a ∧ ub.length ≤ T_ans a then
          let payload := encDeciderPayload (xy, (ua, ub))
          Universal.runWord (V a).decider (encIndexedBits (idx a, payload))
            (T_D a * (payload.length + 1) ^ degD) == some [true]
        else false
      | _, _ => false

private theorem familyToGameVerifier_sample_isPolyTime {α : Type} {ℓ : ℕ} {enc : α ↪ List Bool}
    (V : α → NormalFormVerifier ℓ) (idx : α → ℕ) (length : Polynomial ℕ)
    (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ) (T_ans : α → ℕ)
    (hS : ComputableInPolyTime (fun a => (V a).sampler.desc) enc Universal.eDesc)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hTS : ComputableInPolyTime T_S enc encUnary) :
    ComputableInPolyTime (familyToGameVerifier V idx length T_S degS T_D degD T_ans).sample
      (encProd enc encBits) (encProd encBits encBits) := by
  have hdim : ComputableInPolyTime
      (fun p : α × List Bool =>
        min (ofBits ((Universal.runWord (V p.1).sampler.desc
          (encIndexedCLQuery (idx p.1, .dimension))
          (T_S p.1 * ((encCLQuery .dimension).length + 1) ^ degS)).getD [])) p.2.length)
      (encProd enc encBits) encUnary := by
    have hbin : ComputableInPolyTime
        (fun p : α × List Bool =>
          ofBits ((Universal.runWord (V p.1).sampler.desc
            (encIndexedCLQuery (idx p.1, .dimension))
            (T_S p.1 * ((encCLQuery .dimension).length + 1) ^ degS)).getD []))
        (encProd enc encBits) encNat := by
      polytime
    exact (ComputableInPolyTime.binary_min_unary' (by polytime) hbin).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_comm _ _)
  have hseed : ComputableInPolyTime
      (fun p : α × List Bool => p.2.take
        (min (ofBits ((Universal.runWord (V p.1).sampler.desc
          (encIndexedCLQuery (idx p.1, .dimension))
          (T_S p.1 * ((encCLQuery .dimension).length + 1) ^ degS)).getD [])) p.2.length))
      (encProd enc encBits) encBits := by
    polytime
  have hmarg (w : Player) : ComputableInPolyTime
      (fun p : α × List Bool =>
        let seed := p.2.take (min (ofBits ((Universal.runWord (V p.1).sampler.desc
          (encIndexedCLQuery (idx p.1, .dimension))
          (T_S p.1 * ((encCLQuery .dimension).length + 1) ^ degS)).getD [])) p.2.length)
        let q := encCLQuery (.marginal w ℓ seed)
        (Universal.runWord (V p.1).sampler.desc (encIndexedBits (idx p.1, q))
          (T_S p.1 * (q.length + 1) ^ degS)).getD [])
      (encProd enc encBits) encBits := by
    have hq : ComputableInPolyTime
        (fun p : α × List Bool =>
          encCLQuery (.marginal w ℓ (p.2.take
            (min (ofBits ((Universal.runWord (V p.1).sampler.desc
              (encIndexedCLQuery (idx p.1, .dimension))
              (T_S p.1 * ((encCLQuery .dimension).length + 1) ^ degS)).getD [])) p.2.length))))
        (encProd enc encBits) encBits :=
      ComputableInPolyTime.encoding_comp (by polytime)
    have hin : ComputableInPolyTime
        (fun p : α × List Bool =>
          encIndexedBits (idx p.1, encCLQuery (.marginal w ℓ (p.2.take
            (min (ofBits ((Universal.runWord (V p.1).sampler.desc
              (encIndexedCLQuery (idx p.1, .dimension))
              (T_S p.1 * ((encCLQuery .dimension).length + 1) ^ degS)).getD [])) p.2.length)))))
        (encProd enc encBits) encBits :=
      ComputableInPolyTime.encoding_comp ((hidx.comp (by polytime)).prod hq)
    polytime
  exact (hmarg .alice).prod (hmarg .bob)

private theorem familyToGameVerifier_decide_isPolyTime {α : Type} {ℓ : ℕ} {enc : α ↪ List Bool}
    (V : α → NormalFormVerifier ℓ) (idx : α → ℕ) (length : Polynomial ℕ)
    (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ) (T_ans : α → ℕ)
    (hD : ComputableInPolyTime (fun a => (V a).decider) enc Universal.eDesc)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hTD : ComputableInPolyTime T_D enc encUnary)
    (hTans : ComputableInPolyTime T_ans enc encUnary) :
    ComputableInPolyTime (familyToGameVerifier V idx length T_S degS T_D degD T_ans).decide
      (encProd enc (encProd (encProd encBits encBits) (encProd encBits encBits))) encBool := by
  let encIn := encProd enc (encProd (encProd encBits encBits) (encProd encBits encBits))
  have hdec_eq : (familyToGameVerifier V idx length T_S degS T_D degD T_ans).decide =
      fun p =>
        let oA := sentinelUnframe p.2.2.1
        let oB := sentinelUnframe p.2.2.2
        let ua := oA.getD []
        let ub := oB.getD []
        let payload := encDeciderPayload (p.2.1, (ua, ub))
        oA.isSome && oB.isSome &&
          decide (ua.length ≤ T_ans p.1) && decide (ub.length ≤ T_ans p.1) &&
          (Universal.runWord (V p.1).decider (encIndexedBits (idx p.1, payload))
            (T_D p.1 * (payload.length + 1) ^ degD) == some [true]) := by
    funext ⟨a, xy, u, v⟩
    dsimp only [familyToGameVerifier]
    cases sentinelUnframe u <;> cases sentinelUnframe v <;> simp
  rw [hdec_eq]
  have hpay : ComputableInPolyTime
      (fun p : α × (List Bool × List Bool) × (List Bool × List Bool) =>
        encDeciderPayload (p.2.1, ((sentinelUnframe p.2.2.1).getD [],
          (sentinelUnframe p.2.2.2).getD []))) encIn encBits := by
    polytime
  have hin : ComputableInPolyTime
      (fun p : α × (List Bool × List Bool) × (List Bool × List Bool) =>
        encIndexedBits (idx p.1, encDeciderPayload (p.2.1,
          ((sentinelUnframe p.2.2.1).getD [], (sentinelUnframe p.2.2.2).getD []))))
      encIn encBits :=
    ComputableInPolyTime.encoding_comp ((hidx.comp (by polytime)).prod hpay)
  polytime

/-- Polynomial-time certificate for `familyToGameVerifier`: if the sampler/decider descriptions,
binary index `idx`, and unary clocks `T_S`, `T_D`, `T_ans` are computable in polynomial time, then
the compiled `GameVerifier` satisfies `GameVerifier.IsPolyTime`. -/
theorem familyToGameVerifier_isPolyTime {α : Type} {ℓ : ℕ} {enc : α ↪ List Bool}
    (V : α → NormalFormVerifier ℓ) (idx : α → ℕ) (length : Polynomial ℕ)
    (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ) (T_ans : α → ℕ)
    (hS : ComputableInPolyTime (fun a => (V a).sampler.desc) enc Universal.eDesc)
    (hD : ComputableInPolyTime (fun a => (V a).decider) enc Universal.eDesc)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hTS : ComputableInPolyTime T_S enc encUnary)
    (hTD : ComputableInPolyTime T_D enc encUnary)
    (hTans : ComputableInPolyTime T_ans enc encUnary) :
    (familyToGameVerifier V idx length T_S degS T_D degD T_ans).IsPolyTime enc :=
  ⟨familyToGameVerifier_sample_isPolyTime V idx length T_S degS T_D degD T_ans hS hidx hTS,
    familyToGameVerifier_decide_isPolyTime V idx length T_S degS T_D degD T_ans hD hidx hTD hTans⟩

private theorem familyToGameVerifier_questions {α : Type} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (enc : α ↪ List Bool) (V : α → NormalFormVerifier ℓ) (idx : α → ℕ)
    (length : Polynomial ℕ) (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ)
    (T_ans : α → ℕ) (a : α)
    (hdim : (V a).sampler.dim (idx a) ≤ length.eval (enc a).length)
    (hTS : (V a).sampler.TimeBoundAt (idx a) (T_S a) degS) :
    ((familyToGameVerifier V idx length T_S degS T_D degD T_ans).game enc a).questions =
      (V a).sampler.questionBitDist (idx a) := by
  let Vg := familyToGameVerifier V idx length T_S degS T_D degD T_ans
  let B := Vg.bound enc a
  let S := (V a).sampler
  let n := idx a
  have hsample (r : List Bool) (hr : r.length = B) :
      Vg.sample (a, r) =
        (vecToBits ((S.funOf n .alice).eval (bitsToVec (S.dim n) (r.take (S.dim n)))),
          vecToBits ((S.funOf n .bob).eval (bitsToVec (S.dim n) (r.take (S.dim n))))) := by
    have hrdim := S.runWord_dimension_of_timeBoundAt hTS
    have hmin : min (S.dim n) r.length = S.dim n := Nat.min_eq_left (hr.symm ▸ hdim)
    have hlen : (r.take (S.dim n)).length = S.dim n := List.length_take_of_le (hr.symm ▸ hdim)
    have hmA := S.runWord_marginal_of_timeBoundAt hTS .alice hℓ le_rfl hlen
    have hmB := S.runWord_marginal_of_timeBoundAt hTS .bob hℓ le_rfl hlen
    have hqA : encIndexedBits (n, encCLQuery (.marginal .alice ℓ (r.take (S.dim n)))) =
        encIndexedCLQuery (n, .marginal .alice ℓ (r.take (S.dim n))) := rfl
    have hqB : encIndexedBits (n, encCLQuery (.marginal .bob ℓ (r.take (S.dim n)))) =
        encIndexedCLQuery (n, .marginal .bob ℓ (r.take (S.dim n))) := rfl
    simp only [Vg, familyToGameVerifier, S, n, hrdim, Option.getD_some, ofBits_encNat, hmin]
    rw [hqA, hqB, hmA, hmB]
    simp only [Option.getD_some, CLFun.truncate_self]
    rfl
  have hstep : (fun r : Fin B → Bool => Vg.sample (a, List.ofFn r)) =
      (fun w : List Bool =>
        (vecToBits ((S.funOf n .alice).eval (bitsToVec (S.dim n) w)),
          vecToBits ((S.funOf n .bob).eval (bitsToVec (S.dim n) w)))) ∘
      (fun r : Fin B → Bool => (List.ofFn r).take (S.dim n)) :=
    funext fun r => hsample (List.ofFn r) List.length_ofFn
  change PMF.map (fun r : Fin B → Bool => Vg.sample (a, List.ofFn r))
    (PMF.uniformOfFintype (Fin B → Bool)) = S.questionBitDist n
  have hdimB : S.dim n ≤ B := hdim
  rw [hstep, ← PMF.map_comp, uniformBool_map_take hdimB, PMF.map_comp,
    S.questionBitDist_eq_map_uniformBool n]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin (S.dim n) → Bool))) (funext fun r => ?_)
  simp only [Function.comp_apply, bitsToVec_ofFn]

/-- **Exact entangled-value preservation of `familyToGameVerifier`**: on every instance `a` where
the explicit dimension, answer-length, sampler-time, and decider-time bounds hold, the compiled
`GameVerifier` plays a game with the exact entangled value `(V a).valStar (idx a) (T_ans a)`. -/
theorem familyToGameVerifier_quantumValue {α : Type} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (enc : α ↪ List Bool) (V : α → NormalFormVerifier ℓ) (idx : α → ℕ)
    (length : Polynomial ℕ) (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ)
    (T_ans : α → ℕ) (a : α)
    (hdim : (V a).sampler.dim (idx a) ≤ length.eval (enc a).length)
    (hans : T_ans a + 1 ≤ length.eval (enc a).length)
    (hTS : (V a).sampler.TimeBoundAt (idx a) (T_S a) degS)
    (hTD : (V a).DeciderTimeBoundAt (idx a) (T_D a) degD) :
    ((familyToGameVerifier V idx length T_S degS T_D degD T_ans).game enc a).quantumValue =
      (V a).valStar (idx a) (T_ans a) := by
  let Vg := familyToGameVerifier V idx length T_S degS T_D degD T_ans
  let B := Vg.bound enc a
  let n := idx a
  have hq := familyToGameVerifier_questions hℓ enc V idx length T_S degS T_D degD T_ans a hdim hTS
  have hgame : Vg.game enc a = sentinelFramedGame (T_ans a) B ((V a).game n (T_ans a)) := by
    have ha' : (Vg.game enc a).accepts =
        (sentinelFramedGame (T_ans a) B ((V a).game n (T_ans a))).accepts := by
      funext x y u v
      apply propext
      change Vg.decide (a, (x, y), (List.ofFn u, List.ofFn v)) = true ↔
        (sentinelFramedGame (T_ans a) B ((V a).game n (T_ans a))).accepts x y u v
      have hdec (w₁ w₂ : List Bool) :
          Vg.decide (a, (x, y), (w₁, w₂)) =
            match sentinelUnframe w₁, sentinelUnframe w₂ with
            | some ua, some ub =>
              if ua.length ≤ T_ans a ∧ ub.length ≤ T_ans a then
                let payload := encDeciderPayload ((x, y), (ua, ub))
                Universal.runWord (V a).decider (encIndexedBits (n, payload))
                  (T_D a * (payload.length + 1) ^ degD) == some [true]
              else false
            | _, _ => false := rfl
      rw [hdec]
      dsimp only [sentinelFramedGame, TwoProverGame.embedAnswers, sentinelUnframeBounded,
        NormalFormVerifier.game_accepts, NormalFormVerifier.Accepts]
      cases sentinelUnframe (List.ofFn u) with
      | none => simp
      | some ua =>
        cases sentinelUnframe (List.ofFn v) with
        | none => simp
        | some ub =>
          by_cases h1 : ua.length ≤ T_ans a <;> by_cases h2 : ub.length ≤ T_ans a
          · simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte, beq_iff_eq]
            exact (deciderAccepts_iff_runWord_of_timeBoundAt hTD x y ua ub).symm
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
    cases h1 : Vg.game enc a
    cases h2 : sentinelFramedGame (T_ans a) B ((V a).game n (T_ans a))
    have hq2 : (sentinelFramedGame (T_ans a) B ((V a).game n (T_ans a))).questions =
        (V a).sampler.questionBitDist n := rfl
    rw [h1] at hq ha'
    rw [h2] at hq2 ha'
    dsimp only at hq hq2 ha'
    exact congrArg₂ TwoProverGame.mk (hq.trans hq2.symm) ha'
  rw [hgame]
  exact quantumValue_sentinelFramed_eq hans ((V a).game n (T_ans a))

/-- Compile a single fixed `ℓ`-level normal-form verifier `V` evaluated at `idx : α → ℕ` into a
`Cslib.Complexity.GameVerifier α`. -/
def NormalFormVerifier.toGameVerifier {α : Type} {ℓ : ℕ} (V : NormalFormVerifier ℓ)
    (idx : α → ℕ) (length : Polynomial ℕ) (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ)
    (T_ans : α → ℕ) : GameVerifier α :=
  familyToGameVerifier (fun _ => V) idx length T_S degS T_D degD T_ans

/-- Polynomial-time certificate for `NormalFormVerifier.toGameVerifier`. -/
theorem NormalFormVerifier.toGameVerifier_isPolyTime {α : Type} {ℓ : ℕ} {enc : α ↪ List Bool}
    (V : NormalFormVerifier ℓ) (idx : α → ℕ) (length : Polynomial ℕ)
    (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ) (T_ans : α → ℕ)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hTS : ComputableInPolyTime T_S enc encUnary)
    (hTD : ComputableInPolyTime T_D enc encUnary)
    (hTans : ComputableInPolyTime T_ans enc encUnary) :
    (V.toGameVerifier idx length T_S degS T_D degD T_ans).IsPolyTime enc :=
  familyToGameVerifier_isPolyTime (fun _ => V) idx length T_S degS T_D degD T_ans
    (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) hidx hTS hTD hTans

/-- Exact `quantumValue` preservation for `NormalFormVerifier.toGameVerifier`. -/
theorem NormalFormVerifier.toGameVerifier_quantumValue {α : Type} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (enc : α ↪ List Bool) (V : NormalFormVerifier ℓ) (idx : α → ℕ)
    (length : Polynomial ℕ) (T_S : α → ℕ) (degS : ℕ) (T_D : α → ℕ) (degD : ℕ)
    (T_ans : α → ℕ) (a : α)
    (hdim : V.sampler.dim (idx a) ≤ length.eval (enc a).length)
    (hans : T_ans a + 1 ≤ length.eval (enc a).length)
    (hTS : V.sampler.TimeBoundAt (idx a) (T_S a) degS)
    (hTD : V.DeciderTimeBoundAt (idx a) (T_D a) degD) :
    ((V.toGameVerifier idx length T_S degS T_D degD T_ans).game enc a).quantumValue =
      V.valStar (idx a) (T_ans a) :=
  familyToGameVerifier_quantumValue hℓ enc (fun _ => V) idx length T_S degS T_D degD T_ans a
    hdim hans hTS hTD

/-! ## Non-vacuity witness built from `CLSampler.exists_anchored_bitLenIdentitySampler_clLevels` -/

private def anchoredEchoDeciderFn (p : ℕ × List Bool) : List Bool :=
  let s := 2 + (encNat p.1).length
  let ((x, y), (a, b)) := decDeciderPayload.decode p.2
  [decide (x.length = s ∧ y.length = s ∧ a = [x.getD 0 false] ∧ b = [y.getD 1 false])]

private theorem computableInPolyTime_anchoredEchoDeciderFn :
    ComputableInPolyTime anchoredEchoDeciderFn encIndexedBits encBits := by
  have hbool : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let s := 2 + (encNat p.1).length
        let payload := decDeciderPayload.decode p.2
        decide (payload.1.1.length = s) && decide (payload.1.2.length = s) &&
          (payload.2.1 == [payload.1.1.getD 0 false]) &&
          (payload.2.2 == [payload.1.2.getD 1 false]))
      encIndexedBits encBool := by polytime
  exact (ComputableInPolyTime.bitsCons hbool (ComputableInPolyTime.const [])).of_enc_eq fun p =>
    congrArg encBits (congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc])))

private theorem anchoredEcho_polyBounded (V : NormalFormVerifier clLevels) (C K degS cD degD : ℕ)
    (hSdim : ∀ n, V.sampler.dim n = 2 + (encNat n).length)
    (hbdS : ∀ n, V.sampler.TimeBoundAt n (C * ((encNat n).length + 1) ^ K) degS)
    (hbdD : ∀ n, V.DeciderTimeBoundAt n (cD * (2 * (encNat n).length + 2) ^ degD) degD) :
    V.PolyBounded (max (max C (cD * 2 ^ degD)) 1) (max (max K degD) 1) (max degS degD) := by
  intro n
  have hlenLe : (encNat n).length ≤ n := by
    have hsz : (encNat n).length = n.size := by simp [Nat.size_eq_bits_len]
    rw [hsz]
    exact Nat.size_le_self n
  have hL : (encNat n).length + 1 ≤ n + 2 := by omega
  let Ctot := max (max C (cD * 2 ^ degD)) 1
  let dtot := max (max K degD) 1
  have h1 : V.sampler.dim n ≤ Ctot * (n + 2) ^ dtot := by
    rw [hSdim n]
    calc 2 + (encNat n).length ≤ n + 2 := by omega
      _ = 1 * (n + 2) ^ 1 := by ring
      _ ≤ Ctot * (n + 2) ^ dtot :=
        Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have h2 : C * ((encNat n).length + 1) ^ K ≤ Ctot * (n + 2) ^ dtot :=
    Nat.mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      ((Nat.pow_le_pow_left hL K).trans
        (Nat.pow_le_pow_right (by omega) ((le_max_left _ _).trans (le_max_left _ _))))
  have h3 : cD * (2 * (encNat n).length + 2) ^ degD ≤ Ctot * (n + 2) ^ dtot := by
    have heq : 2 * (encNat n).length + 2 = 2 * ((encNat n).length + 1) := by omega
    rw [heq, Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      ((Nat.pow_le_pow_left hL degD).trans
        (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans (le_max_left _ _))))
  exact ⟨h1, (hbdS n).mono h2 (le_max_left _ _), (hbdD n).mono h3 (le_max_right _ _)⟩

/-- **Non-vacuity certificate:** there exists a genuine 9-level `NormalFormVerifier clLevels`
built directly atop `CLSampler.exists_anchored_bitLenIdentitySampler_clLevels` that is
`IsLambdaBounded`, rejects answers longer than `1`, admits `HasPerfectPCC n 1` (hence
`valStar n 1 = 1`), rejects all length-`0` answers (`valStar n 0 = 0`), and bridges to a
polynomial-time `GameVerifier ℕ` with `quantumValue = 1` on every `n : ℕ`. -/
theorem NormalFormVerifier.exists_anchored_witness :
    ∃ (V : NormalFormVerifier clLevels) (lam : ℕ) (Vg : GameVerifier ℕ),
      V.IsLambdaBounded lam ∧
      (∀ n, V.HasPerfectPCC n 1 ∧ V.RejectsLong n 1 ∧ V.valStar n 0 = 0) ∧
      Vg.IsPolyTime encNat ∧
      ∀ n, (Vg.game encNat n).quantumValue = 1 := by
  obtain ⟨S, C, K, degS, ⟨hdim, -⟩, hbdS⟩ :=
    CLSampler.exists_anchored_bitLenIdentitySampler_clLevels
  obtain ⟨d, cD, degD, hrunD, hbdD⟩ :=
    exists_desc_of_computableInPolyTime computableInPolyTime_anchoredEchoDeciderFn
  have hSdim (n : ℕ) : S.dim n = 2 + (encNat n).length := congrFun hdim n
  have hdecAcc (n : ℕ) (x y a b : List Bool) :
      DeciderAccepts d n x y a b ↔
        x.length = S.dim n ∧ y.length = S.dim n ∧
          a = [x.getD 0 false] ∧ b = [y.getD 1 false] := by
    rw [deciderAccepts_iff_of_runWord (hrunD n (encDeciderPayload ((x, y), (a, b))))]
    have hdec := decDeciderPayload.decode_enc ((x, y), (a, b))
    unfold anchoredEchoDeciderFn
    rw [hdec]
    simp [hSdim n]
  let V : NormalFormVerifier clLevels :=
    { sampler := S
      decider := d
      decider_halts := fun n z => ⟨_, Option.isSome_iff_exists.mpr ⟨_, hrunD n z⟩⟩
      accepts_length := fun n x y a b h =>
        let ⟨hx, hy, _, _⟩ := (hdecAcc n x y a b).mp h
        ⟨hx, hy⟩ }
  have hpoly := anchoredEcho_polyBounded V C K degS cD degD hSdim hbdS hbdD
  let lenPoly : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  let T_S (n : ℕ) : ℕ := C * ((encNat n).length + 1) ^ K
  let T_D (n : ℕ) : ℕ := cD * (2 * (encNat n).length + 2) ^ degD
  let Vg := V.toGameVerifier id lenPoly T_S degS T_D degD (fun _ => 1)
  have hTS_pt : ComputableInPolyTime T_S encNat encUnary := by
    have _ : ComputableInPolyTime (fun n : ℕ => ((encNat n).length + 1) ^ K) encNat encUnary :=
      (ComputableInPolyTime.unary_pow K).comp (by polytime)
    polytime [T_S]
  have hTD_pt : ComputableInPolyTime T_D encNat encUnary := by
    have _ : ComputableInPolyTime (fun n : ℕ => (2 * (encNat n).length + 2) ^ degD)
        encNat encUnary := (ComputableInPolyTime.unary_pow degD).comp (by polytime)
    polytime [T_D]
  have hVg_pt : Vg.IsPolyTime encNat :=
    V.toGameVerifier_isPolyTime id lenPoly T_S degS T_D degD (fun _ => 1)
      ComputableInPolyTime.id' hTS_pt hTD_pt (ComputableInPolyTime.const 1)
  have hprop : ∀ n, V.HasPerfectPCC n 1 ∧ V.RejectsLong n 1 ∧ V.valStar n 0 = 0 := fun n =>
    ⟨TwoProverGame.HasPerfectPCC.of_deterministic
        (fun x => ⟨[x.getD 0 false], le_rfl⟩) (fun y => ⟨[y.getD 1 false], le_rfl⟩)
        fun x y hxy => let ⟨hx, hy⟩ := S.mem_support_questionBitDist_length hxy
          (hdecAcc n x y [x.getD 0 false] [y.getD 1 false]).mpr ⟨hx, hy, rfl, rfl⟩,
      fun x y a b hlen hacc => by
        obtain ⟨_, _, rfl, rfl⟩ := (hdecAcc n x y a b).mp hacc
        simp at hlen,
      V.valStar_eq_zero_of_all_reject fun x y a b hacc => by
        obtain ⟨_, _, ha, _⟩ := (hdecAcc n x y a.val b.val).mp hacc
        have := a.property
        simp [ha] at this⟩
  refine ⟨V, _, Vg, hpoly.isLambdaBounded, hprop, hVg_pt, fun n => ?_⟩
  rw [V.toGameVerifier_quantumValue (by decide : 1 ≤ clLevels) encNat id lenPoly T_S degS T_D degD
    (fun _ => 1) n (by
      simp only [V, lenPoly, id_eq, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, hSdim n]
      omega) (by simp [lenPoly]) (hbdS n) (hbdD n)]
  exact V.hasPerfectPCC_implies_valStar_eq_one (hprop n).1

end Cslib.Complexity.MIPStar
