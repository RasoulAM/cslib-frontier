/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.FrameRepeat
public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Pitch
public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Quantizer

/-!
# The decoder of the Project 25 half-rate vocoder, from received bits to amplitudes

The decoder predicts the logarithms of the spectral amplitudes of a voice frame from those of the
last valid voice frame. This file joins the error correction, the test for an invalid frame, the
codebooks and the prediction to one decoder of received bits, and proves how it acts after errors.
The standard gives the rules. It does not state the results.

## Main definitions

* `Cslib.HalfRate.receivedCode`: the codes of the spectral amplitudes in a received frame.
* `Cslib.HalfRate.VoiceState`: what the decoder keeps of the last valid voice frame, with the state
  `init` at the start and the step `next` for a valid frame. The decoder for received frames is
  `DecoderState.run VoiceState.next`.

## Main results

* `Cslib.HalfRate.exists_sublist_params_run`: the state after any frames is the state after some of
  them, which are all valid voice frames.
* `Cslib.HalfRate.abs_logs_run_le`: from the start, the logarithms are bounded for all received
  bits.
* `Cslib.HalfRate.abs_logs_run_sub_le`: two decoders with any received frames before them converge
  if they then receive the same valid voice frames with few errors.
* `Cslib.HalfRate.abs_logs_run_sub_le_of_burst`: this holds if each of these frames is a sent voice
  frame with a burst of errors in two consecutive symbols, or without errors.

## Implementation notes

* By Sections 4.4.1 and 4.4.3 the prediction uses the last voice frame, without tone, silence,
  erasure and invalid frames. So those frames do not change `VoiceState`. Section 5.7 recommends
  that the decoder repeat the parameters when it mutes, so a frame for which the estimate of the
  error rate is above the threshold does not change it either. The bounds and the convergence would
  hold with the other choice too.
* `VoiceState` is not the output of the decoder for a silence frame. That frame has amplitudes with
  14 harmonics, which the prediction does not use.
* The bounds are not sharp.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Section 4.1, pp. 4-5; Section 4.4,
  pp. 9-12; Sections 5.5 to 5.7, pp. 17-18
-/

@[expose] public section

open Finset

namespace Cslib.HalfRate

/-- The codes of the spectral amplitudes in a received frame: the decoded values `b 2` to `b 8`. -/
def receivedCode (r : List Bool) : Code where
  gain := ⟨decodeFrame r 2, BitVec.isLt _⟩
  low := ⟨decodeFrame r 3, BitVec.isLt _⟩
  high := ⟨decodeFrame r 4, BitVec.isLt _⟩
  higher i := ⟨decodeFrame r (i + 5), by
    have h : ∀ i : Fin 4, 2 ^ valueBits (i + 5) = higherSize i := by decide
    have h' : decodeFrame r (i + 5) < 2 ^ valueBits (i + 5) := BitVec.isLt _
    exact h i ▸ h'⟩

/-- What the decoder keeps of the last valid voice frame for the prediction. -/
structure VoiceState where
  /-- The number of harmonics. -/
  harmonics : ℕ
  /-- The gain. -/
  gain : ℝ
  /-- The binary logarithms of the spectral amplitudes. -/
  logs : ℕ → ℝ

namespace VoiceState

/-- The state at the start, Sections 4.4.1 and 4.4.3. -/
noncomputable def init : VoiceState := ⟨15, 0, fun _ => 1⟩

/-- The state after the valid frame `r`, Section 4.4. A frame that is not a voice frame does not
change it. -/
noncomputable def next (s : VoiceState) (r : List Bool) : VoiceState :=
  if decodeFrame r 0 < 120 then
    let L := harmonicCount (decodeFrame r 0)
    let γ := gainLevel (receivedCode r).gain + 0.5 * s.gain
    ⟨L, γ, decodeLog s.harmonics L ((receivedCode r).residual L) γ s.logs⟩
  else s

/-- The numbers of harmonics of the state `s` and the frames `f 0, f 1, …`. -/
private noncomputable def counts (s : VoiceState) (f : ℕ → List Bool) : ℕ → ℕ
  | 0 => s.harmonics
  | t + 1 => harmonicCount (decodeFrame (f t) 0)

private theorem foldl_next (s : VoiceState) (f : ℕ → List Bool)
    (hf : ∀ t, decodeFrame (f t) 0 < 120) (n : ℕ) :
    ((List.range n).map f).foldl next s =
      ⟨s.counts f n, HalfRate.gain s.gain (fun t => gainLevel (receivedCode (f (t - 1))).gain) n,
        logAmplitudes (s.counts f)
          (fun t => (receivedCode (f (t - 1))).residual (s.counts f t))
          (fun t => gainLevel (receivedCode (f (t - 1))).gain) s.logs s.gain n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, next, hf n,
      ite_true]
    rfl

private theorem exists_seq {l : List (List Bool)} (hl : l ≠ [])
    (hv : ∀ r ∈ l, decodeFrame r 0 < 120) :
    ∃ f : ℕ → List Bool, (∀ t, decodeFrame (f t) 0 < 120) ∧ (List.range l.length).map f = l := by
  refine ⟨fun t => l.getD t (l.head hl), fun t => ?_, List.ext_getElem (by simp) fun t h _ => ?_⟩
  · dsimp only
    rw [List.getD_eq_getElem?_getD]
    rcases h : l[t]? with _ | r
    · exact hv _ (List.head_mem hl)
    · exact hv _ (List.mem_of_getElem? h)
  · have h : t < l.length := by simpa using h
    simp [h]

/-- After any valid voice frames from the start, the number of harmonics is that of a voice frame or
the first one, and the gain and the logarithms are bounded. -/
private theorem bounded_foldl {l : List (List Bool)} (hv : ∀ r ∈ l, decodeFrame r 0 < 120) :
    let p := l.foldl next init
    p.harmonics ∈ Set.Icc 9 56 ∧ |p.gain| ≤ 13.75 ∧
      ∀ k ∈ Icc 1 p.harmonics, |p.logs k + 0.5 * Real.logb 2 p.harmonics| ≤ 77 := by
  rcases eq_or_ne l [] with rfl | hl
  · refine ⟨by simp [init], by norm_num [init], fun k _ => ?_⟩
    have h0 : 0 ≤ Real.logb 2 15 := Real.logb_nonneg (by norm_num) (by norm_num)
    have h1 : Real.logb 2 15 ≤ 4 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    simp only [List.foldl_nil, init, Nat.cast_ofNat]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨f, hf, e⟩ := exists_seq hl hv
    have hn : l.length ≠ 0 := by simpa using hl
    have hc (t : ℕ) : init.counts f t ∈ Set.Icc 9 56 := by
      cases t with
      | zero => simp [counts, init]
      | succ t => exact harmonicCount_mem_Icc (hf t)
    rw [← e, foldl_next _ _ hf]
    refine ⟨hc _, ?_, fun k hk => ?_⟩
    · refine (abs_gain_le _ (fun t => abs_gainLevel_le _) _).trans ?_
      norm_num [init]
    · refine (abs_logAmplitudes_code_le (fun t => (by have := (hc t).1; omega))
        (fun t => receivedCode (f (t - 1))) (a := 1) (b := 1) (by simp [init]) hn hk).trans ?_
      norm_num [init]

end VoiceState

open DecoderState VoiceState

/-- **Only the valid voice frames count.** The state after any received frames is the state after
some of them, which are all valid voice frames, in the same order. -/
theorem exists_sublist_params_run (s : DecoderState VoiceState) (rs : List (List Bool)) :
    ∃ l : List (List Bool), l.Sublist rs ∧
      (∀ r ∈ l, ¬ IsInvalid (deinterleave r) ∧ decodeFrame r 0 < 120) ∧
      (s.run VoiceState.next rs).params = l.foldl VoiceState.next s.params := by
  induction rs generalizing s with
  | nil => exact ⟨[], .slnil, by simp, rfl⟩
  | cons r rs ih =>
    obtain ⟨l, hl, hv, h⟩ := ih (s.next VoiceState.next r)
    by_cases hr : (IsInvalid (deinterleave r) ∨
        0.096 < nextErrorRate s.errorRate (deinterleave r)) ∨ ¬ decodeFrame r 0 < 120
    · refine ⟨l, hl.cons r, hv, h.trans ?_⟩
      congr 1
      rcases hr with hr | hr
      · exact ite_eq_left hr
      · simp [DecoderState.next, VoiceState.next, hr]
    · push Not at hr
      refine ⟨r :: l, hl.cons_cons r, ?_, h.trans ?_⟩
      · simpa using ⟨⟨hr.1.1, hr.2⟩, hv⟩
      · rw [List.foldl_cons]
        congr 1
        exact ite_eq_right (not_or.2 ⟨hr.1.1, not_lt.2 hr.1.2⟩)

/-- **The decoder is bounded for all received bits.** From the start and after any frames, also
wrong ones, the state has 9 to 56 harmonics, the gain is at most 13.75, and the binary logarithms of
the amplitudes, plus half the binary logarithm of the number of harmonics, are at most 77 in
absolute value. The estimate of the error rate at the start is arbitrary. -/
theorem abs_logs_run_le {s : DecoderState VoiceState} (hs : s.params = init)
    (rs : List (List Bool)) :
    let p := (s.run VoiceState.next rs).params
    p.harmonics ∈ Set.Icc 9 56 ∧ |p.gain| ≤ 13.75 ∧
      ∀ k ∈ Icc 1 p.harmonics, |p.logs k + 0.5 * Real.logb 2 p.harmonics| ≤ 77 := by
  obtain ⟨l, -, hv, h⟩ := exists_sublist_params_run s rs
  rw [h, hs]
  exact bounded_foldl fun r hr => (hv r hr).2

/-- **Two decoders converge, whatever they received before.** Two decoders receive any frames `qs`
and `qs'` from the start, and after them neither has an estimate of the error rate above 0.096. Then
both receive the same valid voice frames, with at most four errors found in each. After the first of
them the numbers of harmonics are equal, and after `n` more frames the binary logarithms of the
amplitudes differ by at most `336 * 0.65 ^ n`. -/
theorem abs_logs_run_sub_le {s s' : DecoderState VoiceState} (hs : s.params = init)
    (hs' : s'.params = init) (qs qs' : List (List Bool))
    (hq : (s.run VoiceState.next qs).errorRate ≤ 0.096)
    (hq' : (s'.run VoiceState.next qs').errorRate ≤ 0.096) (r : List Bool) (rs : List (List Bool))
    (h : ∀ r' ∈ r :: rs, decodeFrame r' 0 < 120 ∧ ¬ IsInvalid (deinterleave r') ∧
      errors₀ (deinterleave r') + errors₁ (deinterleave r') ≤ 4) :
    let p := (s.run VoiceState.next (qs ++ r :: rs)).params
    let p' := (s'.run VoiceState.next (qs' ++ r :: rs)).params
    p.harmonics = p'.harmonics ∧
      ∀ k ∈ Icc 1 p.harmonics, |p.logs k - p'.logs k| ≤ 336 * 0.65 ^ rs.length := by
  obtain ⟨l, -, hv, e⟩ := exists_sublist_params_run s qs
  obtain ⟨l', -, hv', e'⟩ := exists_sublist_params_run s' qs'
  have hr := (h r (by simp)).1
  have b := bounded_foldl (l := l ++ [r]) (by simpa [or_imp, forall_and, hr] using
    fun r hr => (hv r hr).2)
  have b' := bounded_foldl (l := l' ++ [r]) (by simpa [or_imp, forall_and, hr] using
    fun r hr => (hv' r hr).2)
  have run_append (s : DecoderState VoiceState) (l l' : List (List Bool)) :
      s.run VoiceState.next (l ++ l') = (s.run VoiceState.next l).run VoiceState.next l' :=
    List.foldl_append
  simp only [run_append, params_run_of_le_four _ _ hq fun r hr => (h r hr).2,
    params_run_of_le_four _ _ hq' fun r hr => (h r hr).2, e, e', hs, hs', List.foldl_cons]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at b b'
  set u := VoiceState.next (l.foldl VoiceState.next init) r with hu
  set u' := VoiceState.next (l'.foldl VoiceState.next init) r with hu'
  have hL : u'.harmonics = u.harmonics := by simp [hu, hu', VoiceState.next, hr]
  have h0 : ∀ k ∈ Icc 1 u.harmonics, u.logs k - u'.logs k ∈ Set.Icc (-154 : ℝ) 154 := by
    intro k hk
    have h1 := abs_le.1 (b.2.2 k hk)
    have h2 := abs_le.1 (b'.2.2 k (hL ▸ hk))
    rw [hL] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases eq_or_ne rs [] with rfl | hrs
  · exact ⟨hL.symm, fun k hk => (abs_le.2 (h0 k hk)).trans (by norm_num)⟩
  obtain ⟨f, hf, ef⟩ := exists_seq hrs fun r' h' => (h r' (by simp [h'])).1
  have hc : u'.counts f = u.counts f := by
    funext t
    cases t with
    | zero => exact hL
    | succ t => rfl
  have hn : rs.length ≠ 0 := by simpa using hrs
  rw [← ef, foldl_next _ _ hf, foldl_next _ _ hf, hc, List.length_map, List.length_range]
  refine ⟨rfl, fun k _ => ?_⟩
  refine (abs_logAmplitudes_sub_le (fun t => ?_) _ _ h0 hn k).trans ?_
  · cases t with
    | zero => exact le_trans (by norm_num) b.1.1
    | succ t => exact le_trans (by norm_num) (harmonicCount_mem_Icc (hf t)).1
  · have hg : |u.gain - u'.gain| ≤ 27.5 := by
      have h1 := abs_le.1 b.2.1
      have h2 := abs_le.1 b'.2.1
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hp : (0.5 : ℝ) ^ rs.length ≤ 0.65 ^ rs.length := by gcongr; norm_num
    have hp0 : (0 : ℝ) < 0.5 ^ rs.length := by positivity
    nlinarith

/-- **The decoders converge although each new frame has a burst of errors.** After any frames, two
decoders whose estimates of the error rate are at most 0.096 receive the same frames. Each is a sent
voice frame whose wrong bits, if there are any, are in two consecutive symbols. The bound is that of
`abs_logs_run_sub_le`. -/
theorem abs_logs_run_sub_le_of_burst {s s' : DecoderState VoiceState} (hs : s.params = init)
    (hs' : s'.params = init) (qs qs' : List (List Bool))
    (hq : (s.run VoiceState.next qs).errorRate ≤ 0.096)
    (hq' : (s'.run VoiceState.next qs').errorRate ≤ 0.096) (r : List Bool) (rs : List (List Bool))
    (h : ∀ r' ∈ r :: rs, ∃ (b : ℕ → ℕ) (t : ℕ), b 0 < 120 ∧
      ∀ p < 72, r'.getD p false ≠ (encodeFrame b).getD p false → t ≤ p / 2 ∧ p / 2 < t + 2) :
    let p := (s.run VoiceState.next (qs ++ r :: rs)).params
    let p' := (s'.run VoiceState.next (qs' ++ r :: rs)).params
    p.harmonics = p'.harmonics ∧
      ∀ k ∈ Icc 1 p.harmonics, |p.logs k - p'.logs k| ≤ 336 * 0.65 ^ rs.length := by
  refine abs_logs_run_sub_le hs hs' qs qs' hq hq' r rs fun r' h' => ?_
  obtain ⟨b, t, hb, hr⟩ := h r' h'
  have he := errors_le_two_of_burst (pack b) r' t hr
  exact ⟨decodeFrame_zero_lt_of_burst hb hr, not_isInvalid_of_burst hb hr, by omega⟩

end Cslib.HalfRate
