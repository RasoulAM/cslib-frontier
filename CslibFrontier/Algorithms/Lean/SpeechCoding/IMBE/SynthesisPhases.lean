/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.VoicedSynthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The phases of the voiced speech in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. The sender does not transmit the
phases of the harmonics. The decoder makes them itself. Every harmonic has a steady phase, which
advances at the mean of the fundamental frequencies of the previous and the current frame. To the
upper three quarters of the harmonics the decoder adds a random offset, in proportion to the part of
the harmonics of the frame that is unvoiced.

This file defines these phases and proves two facts about them that the standard does not state. The
random offsets change the frequency of a harmonic by little if few harmonics are unvoiced, and not
at all if none is. If the parameters do not change from frame to frame, and all harmonics are
voiced, the frames join to one sum of cosines. Their frequencies are the multiples of the
fundamental, and their phases are the multiples of one phase. So the voiced speech consists of
samples of one periodic function, without a trace of the frames.

Frame zero stands for the values at the start, before the first received frame. The steady phases
are zero there, by Annex A of the standard. The other parameters of frame zero are arbitrary. Annex
A also sets the phases themselves to zero there, while `withPhases` adds the offset in frame zero
too. This makes no difference for the decoder, because all harmonics of its frame zero are unvoiced.
The noise samples are arbitrary natural numbers, below 53125 where a result needs it. The standard
takes them from the sequence `Cslib.IMBE.noise`, moved by 160 samples in every frame. The parameters
and the samples are real numbers.

## Main definitions

* `Cslib.IMBE.steadyPhase`: the steady phases, equation (139) of the standard.
* `Cslib.IMBE.phaseNoise`: a random phase from a noise sample, equation (141).
* `Cslib.IMBE.SynthesisFrame.unvoicedCount`: the number of unvoiced harmonics of a frame.
* `Cslib.IMBE.phaseOffset`: the offset from the steady phase, in equation (140).
* `Cslib.IMBE.withPhases`: the frames with the phases (140).

## Main results

* `Cslib.IMBE.steadyPhase_eq_mul`: the steady phases are multiples of that of the first harmonic.
* `Cslib.IMBE.steadyPhase_add`: they advance evenly while the fundamental does not change.
* `Cslib.IMBE.abs_freqShift_withPhases_le`: the correction of the frequency is small if few
  harmonics are unvoiced.
* `Cslib.IMBE.voicedHarmonic_of_steady`: for a steady harmonic, both ways to make it agree.
* `Cslib.IMBE.voicedSpeech_withPhases`: for a steady voice, the frames are samples of one
  periodic function.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §11.2, p. 58 (the noise
  sequence), §11.3, pp. 60–62, and Annex A, p. 64
-/

public section

namespace Cslib.IMBE

open Finset Real

/-! ### The phases -/

/-- The steady phase `ψ` of harmonic `l` at the end of a frame, equation (139), from the fundamental
frequencies `ω` of the frames. It is zero at the start. -/
@[expose] noncomputable def steadyPhase (ω : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | t + 1, l => steadyPhase ω t l + (ω t + ω (t + 1)) * (l * frameLength) / 2

/-- The random phase from the noise sample `u`, equation (141). -/
@[expose] noncomputable def phaseNoise (u : ℕ) : ℝ := 2 * π / 53125 * u - π

/-- The number of unvoiced harmonics of a frame. -/
@[expose] def SynthesisFrame.unvoicedCount (f : SynthesisFrame) : ℕ :=
  #{l ∈ Icc 1 f.count | f.voiced l = false}

/-- The offset of the phase of harmonic `l` from the steady phase, in equation (140), for the noise
`u`. The lowest quarter of the harmonics has none. The standard does not say which frame's number of
harmonics limits this quarter; here it is that of the frame itself, as in the rest of the equation.
-/
@[expose] noncomputable def phaseOffset (f : SynthesisFrame) (u : ℕ → ℕ) (l : ℕ) : ℝ :=
  if l ≤ f.count / 4 then 0 else f.unvoicedCount * phaseNoise (u l) / f.count

/-- Frame `t` of the frames `f`, with the phases (140) for the noise `u t` in place of its own. -/
@[expose] noncomputable def withPhases (f : ℕ → SynthesisFrame) (u : ℕ → ℕ → ℕ) (t : ℕ) :
    SynthesisFrame :=
  { f t with
    phase := fun l => steadyPhase (fun i => (f i).fundamental) t l + phaseOffset (f t) (u t) l }

/-- **The harmonics stay in step**: the steady phase of harmonic `l` is `l` times that of the first
harmonic, for any fundamental frequencies. -/
theorem steadyPhase_eq_mul (ω : ℕ → ℝ) (t l : ℕ) : steadyPhase ω t l = l * steadyPhase ω t 1 := by
  induction t with
  | zero => simp [steadyPhase]
  | succ t ih => rw [steadyPhase, steadyPhase, ih]; push_cast; ring

/-- While the fundamental frequency `w` does not change, the steady phase of harmonic `l` advances
by `w * l` in every sample. -/
theorem steadyPhase_add {ω : ℕ → ℝ} {s : ℕ} {w : ℝ} (h : ∀ t, s ≤ t → ω t = w) (k l : ℕ) :
    steadyPhase ω (s + k) l = steadyPhase ω s l + w * l * (frameLength * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, steadyPhase, ih, h _ (by omega), h _ (by omega)]
    push_cast
    ring

/-! ### The correction of the frequency -/

/-- The random phase is at most half a turn. -/
private theorem abs_phaseNoise_le {u : ℕ} (hu : u < 53125) : |phaseNoise u| ≤ π := by
  have h : (u : ℝ) ≤ 53125 := by exact_mod_cast hu.le
  have e : phaseNoise u = π * (2 * u / 53125 - 1) := by rw [phaseNoise]; ring
  rw [e, abs_mul, abs_of_pos pi_pos]
  refine mul_le_of_le_one_right pi_pos.le (abs_le.2 ⟨?_, ?_⟩)
  · linarith [show (0 : ℝ) ≤ 2 * u / 53125 by positivity]
  · linarith [show 2 * (u : ℝ) / 53125 ≤ 2 by linarith]

/-- The offset is at most half a turn times the part of the harmonics that is unvoiced. -/
private theorem abs_phaseOffset_le (f : SynthesisFrame) {u : ℕ → ℕ} {l : ℕ} (hu : u l < 53125) :
    |phaseOffset f u l| ≤ π * (f.unvoicedCount / f.count) := by
  unfold phaseOffset
  split_ifs
  · rw [abs_zero]; positivity
  · rw [mul_div_right_comm, abs_mul, abs_of_nonneg (by positivity), mul_comm π]
    exact mul_le_mul_of_nonneg_left (abs_phaseNoise_le hu) (by positivity)

/-- **The noise changes the frequencies by little if few harmonics are unvoiced.** The correction
(138) moves the phase over a frame by at most half a turn times the sum of the unvoiced parts of the
two frames. In particular it is zero if all harmonics of the two frames are voiced. -/
theorem abs_freqShift_withPhases_le (f : ℕ → SynthesisFrame) {u : ℕ → ℕ → ℕ} {t l : ℕ}
    (hu : u t l < 53125) (hu' : u (t + 1) l < 53125) :
    |freqShift ((withPhases f u t).harmonic l) ((withPhases f u (t + 1)).harmonic l)| *
        frameLength ≤
      π * ((f t).unvoicedCount / (f t).count + (f (t + 1)).unvoicedCount / (f (t + 1)).count) := by
  have hN : (0 : ℝ) < frameLength := by norm_num [frameLength]
  set a := phaseOffset (f t) (u t) l with ha
  set b := phaseOffset (f (t + 1)) (u (t + 1)) l with hb
  have h := abs_freqShift_le_of_phaseTrack_eq (δ := (b - a) / frameLength) (k := 0)
    (p := (withPhases f u t).harmonic l) (c := (withPhases f u (t + 1)).harmonic l) (by
      rw [phaseTrack_frameLength, div_mul_cancel₀ _ hN.ne']
      simp only [phaseGap, SynthesisFrame.harmonic, withPhases, steadyPhase, ← ha, ← hb]
      push_cast
      ring)
  rw [abs_div, abs_of_pos hN, le_div_iff₀ hN] at h
  refine h.trans ((abs_sub b a).trans ?_)
  rw [mul_add, add_comm]
  exact add_le_add (abs_phaseOffset_le _ hu) (abs_phaseOffset_le _ hu')

/-! ### A steady voice -/

/-- If the amplitude and the frequency of a voiced harmonic do not change, and its phase advances at
this frequency, then both ways to make the harmonic give the same cosine. -/
theorem voicedHarmonic_of_steady (smooth : Prop) [Decidable smooth] {p c : HarmonicParams}
    (hp : p.voiced) (hc : c.voiced) (hM : c.amplitude = p.amplitude) (hω : c.freq = p.freq)
    (hφ : c.phase = p.phase + p.freq * frameLength) {n : ℤ} (h₀ : 0 ≤ n) (hn : n ≤ frameLength) :
    voicedHarmonic smooth p c n = p.amplitude * cos (p.freq * n + p.phase) := by
  unfold voicedHarmonic
  split_ifs
  · have hg : phaseGap p c = 0 := by rw [phaseGap, hω, hφ]; ring
    have hs : freqShift p c = 0 := by simp [freqShift, turns_eq_round, hg]
    rw [phaseTrack, hs, hM, hω]
    congr 2 <;> ring
  · have e : c.freq * (n - frameLength : ℤ) + c.phase = p.freq * n + p.phase := by
      rw [hω, hφ]; push_cast; ring
    rw [windowedCosine, windowedCosine, ite_eq_left hp, ite_eq_left hc, e, hM]
    linear_combination p.amplitude * cos (p.freq * n + p.phase) * synthesisWindow_add h₀ hn

/-- **For a steady voice, the frames are samples of one periodic function.** From frame `s` on, let
the fundamental frequency `ω`, the number `L` of harmonics and the amplitudes `M` stay the same, and
let all harmonics be voiced. Then the samples of all later frames are those of one sum of cosines
with the frequencies `l ω` and the phases `l θ`, where `θ` is the steady phase of the first harmonic
in frame `s`. The noise has no effect, and the frames before frame `s` only have one through `θ`. -/
theorem voicedSpeech_withPhases {f : ℕ → SynthesisFrame} (u : ℕ → ℕ → ℕ) {s L : ℕ} {ω : ℝ}
    {M : ℕ → ℝ} (hω : ∀ t, s ≤ t → (f t).fundamental = ω) (hL : ∀ t, s ≤ t → (f t).count = L)
    (hM : ∀ t, s ≤ t → ∀ l ∈ Icc 1 L, (f t).amplitude l = M l)
    (hv : ∀ t, s ≤ t → ∀ l ∈ Icc 1 L, (f t).voiced l = true) (k : ℕ) {n : ℤ} (h₀ : 0 ≤ n)
    (hn : n ≤ frameLength) :
    voicedSpeech (withPhases f u (s + k)) (withPhases f u (s + k + 1)) n =
      ∑ l ∈ Icc 1 L, 2 * (M l * cos (l * (ω * (frameLength * k + n) +
        steadyPhase (fun t => (f t).fundamental) s 1))) := by
  have h1 : s ≤ s + k := by omega
  have h2 : s ≤ s + k + 1 := by omega
  have ho (t : ℕ) (ht : s ≤ t) (l : ℕ) : phaseOffset (f t) (u t) l = 0 := by
    have : (f t).unvoicedCount = 0 := by
      rw [SynthesisFrame.unvoicedCount, card_eq_zero, filter_eq_empty_iff, hL t ht]
      intro l hl
      simp [hv t ht l hl]
    simp [phaseOffset, this]
  have hψ (t l : ℕ) (ht : s ≤ t) : (withPhases f u t).phase l =
      steadyPhase (fun t => (f t).fundamental) t l := by simp [withPhases, ho t ht]
  have hc (t : ℕ) (ht : s ≤ t) : (withPhases f u t).count = L := hL t ht
  rw [voicedSpeech, hc _ h1, hc _ h2, max_self]
  refine sum_congr rfl fun l hl => ?_
  have hl' := (mem_Icc.1 hl).2
  rw [voicedHarmonic_of_steady _ (by simp [SynthesisFrame.harmonic, withPhases, hv _ h1 l hl,
      hL _ h1, hl']) (by simp [SynthesisFrame.harmonic, withPhases, hv _ h2 l hl, hL _ h2, hl'])
    (by simp [SynthesisFrame.harmonic, withPhases, hM _ h1 l hl, hM _ h2 l hl])
    (by simp [SynthesisFrame.harmonic, withPhases, hω _ h1, hω _ h2]) ?_ h₀ hn]
  · simp only [SynthesisFrame.harmonic, hψ _ _ h1, steadyPhase_add hω, steadyPhase_eq_mul _ s l]
    simp only [withPhases, hM _ h1 l hl, hω _ h1]
    congr 3
    ring
  · simp only [SynthesisFrame.harmonic, hψ _ _ h1, hψ _ _ h2]
    simp only [steadyPhase, withPhases, hω _ h1, hω _ h2]
    ring

end Cslib.IMBE
