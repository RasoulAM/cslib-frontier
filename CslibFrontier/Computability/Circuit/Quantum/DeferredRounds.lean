/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.CoherentUncompute

import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.List.GetD

/-!
# Deferred-Measurement Circuit Composition Helpers

Generic readout, prefix-preservation, sequential round-range, and response-extraction lemmas for
`Cslib.Quantum.DeferredRound` and shifted `GateCode` circuits built over
`Cslib.Quantum.CoherentUncompute`.

## Main definitions

* `Cslib.Quantum.deferredRoundOffset`: starting qubit offset of round `k` in a sequential range of
  deferred rounds of widths `rW`.
* `Cslib.Quantum.deferredRoundsRange`: sequential `K`-round list of `DeferredRound` records.

## Main results

* `Cslib.Quantum.measureOut_prep_shift_drop_eq`: running a classical reversible XOR preparation
  circuit into fresh wires `L .. L + w - 1` followed by a shifted quantum circuit agrees with
  running the unshifted circuit on the prepared word.
* `Cslib.Quantum.evalDeferredRoundsPMF_append_singleton`,
  `Cslib.Quantum.evalDeferredRoundsPMF_preserves_prefix`,
  `Cslib.Quantum.uncomputeFailProb_deferredRounds_eq`: round splitting, prefix preservation, and
  uncomputation failure probability for deferred-measurement circuits.
* `Cslib.Quantum.evalDeferredRoundsPMF_map_extractResps_eq_foldlM`,
  `Cslib.Quantum.deferredRoundsValid_of_range`,
  `Cslib.Quantum.measure_run_append_classical`,
  `Cslib.Quantum.measure_run_deferredRoundsRange_post_eq`,
  `Cslib.Quantum.exists_deferredRoundsPostCircuit`,
  `Cslib.Quantum.exists_deferredRoundsPostCircuit_eval`: multi-round response-extraction
  projection, reusable validity constructor for `deferredRoundsRange`, classical post-circuit
  measurement pushforward, deferred-round range readout semantics, and uniform polynomial-time
  deferred-measurement circuit compilers with classical post-processing and readout semantics.

## References

Original formalization infrastructure extending `CoherentUncompute`.
-/

public section

namespace Cslib.Quantum

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Quantum.GateCode
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Running a classical reversible XOR preparation circuit `prep` on wires `0 .. L - 1` into fresh
wires `L .. L + w - 1` followed by a shifted quantum circuit `gs.map (GateCode.shift L)` yields the
same readout distribution on wires `L .. L + w - 1` as running `gs` directly on `f word`. -/
theorem measureOut_prep_shift_drop_eq {ρ : Type} {L w W : ℕ} (hLW : L + w ≤ W)
    {prep gs : List GateCode} (hcls : IsClassical W prep) (hgs : ∀ g ∈ gs, g.WellFormed w)
    {f : List Bool → List Bool}
    (hket : ∀ (x : BitString L) (y : BitString w),
      (Circuit.ofCodes W prep).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++ List.ofFn (y + BitString.ofList w (f (List.ofFn x))))))
    (word : List Bool) (hlen : word.length = L) (dec : List Bool → ρ)
    (hdec : ∀ (z : Fin w → Bool) (X : Fin W → Bool),
      dec ((List.ofFn (glue (blockEmb L hLW) z X)).drop L) = dec (List.ofFn z)) :
    measureOut ((Circuit.ofCodes W (prep ++ gs.map (GateCode.shift L))).run (inputState W word))
        (Circuit.norm_run _ _) (fun y => dec ((List.ofFn y).drop L)) =
      (Circuit.measure (Circuit.ofCodes w gs) (inputState w (f word))).map
        (fun z => dec (List.ofFn z)) := by
  have hzero : ZeroFrom L (inputState W word) :=
    zeroFrom_iff_readBit.mpr fun j hj => readBit_inputState_of_le (hlen ▸ hj)
  let r0 : DeferredRound := ⟨w, prep, gs⟩
  let qFn : (i : Fin 1) → (Fin W → Bool) → Fin ([r0][i]).width → Bool := fun i X =>
    BitString.ofList w (f (List.ofFn fun j : Fin L => readBit X j)) ∘
      Fin.cast (by cases i using Fin.cases with | zero => rfl | succ j => exact j.elim0)
  have hv : DeferredRoundsValid W L [r0] qFn :=
    ⟨hLW, hcls, fun h X hX => classicalRun_eq_glue_of_xor (f := f) h hcls hket X hX, hgs, hLW⟩
  have hread : (List.ofFn fun j : Fin L => readBit (inputState W word) j) = word :=
    List.ext_getElem (by simp [hlen]) fun j hj _ => by
      have hjL : j < L := by simpa using hj
      rw [List.getElem_ofFn, readBit_inputState (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlen ▸ hjL), Option.getD_some]
  have hq0 : qFn ⟨0, by decide⟩ (inputState W word) = inputState w (f word) := funext fun j => by
    simp only [qFn, Function.comp_apply, Fin.cast_refl, id_eq, hread, BitString.ofList, inputState]
  have hcodes : prep ++ gs.map (GateCode.shift L) = deferredRoundsCodes L [r0] := by
    simp [deferredRoundsCodes, r0]
  rw [hcodes, measureOut, ← Circuit.measure, measure_run_deferredRoundsCodes hv hzero]
  simp only [evalDeferredRoundsPMF, PMF.pure_bind, PMF.map_comp, Function.comp_def, r0, hq0, hdec]

/-- Starting qubit offset of round `k` in a sequential range of deferred rounds of widths `rW`. -/
@[expose] def deferredRoundOffset (initLen : ℕ) (rW : ℕ → ℕ) (k : ℕ) : ℕ :=
  initLen + ((List.range k).map rW).sum

/-- Sequential `K`-round list of `DeferredRound` records built from indexed widths and circuits. -/
@[expose] def deferredRoundsRange (K : ℕ) (rW : ℕ → ℕ)
    (rPrep rOrc : ℕ → List GateCode) : List DeferredRound :=
  (List.range K).map fun i => ⟨rW i, rPrep i, rOrc i⟩

@[simp] theorem deferredRoundOffset_zero (initLen : ℕ) (rW : ℕ → ℕ) :
    deferredRoundOffset initLen rW 0 = initLen := by
  simp [deferredRoundOffset]

theorem deferredRoundOffset_succ (initLen : ℕ) (rW : ℕ → ℕ) (k : ℕ) :
    deferredRoundOffset initLen rW (k + 1) = deferredRoundOffset initLen rW k + rW k := by
  simp [deferredRoundOffset, List.range_succ]
  omega

theorem deferredRoundOffset_mono (initLen : ℕ) (rW : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    deferredRoundOffset initLen rW a ≤ deferredRoundOffset initLen rW b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [deferredRoundOffset_succ]; omega

theorem deferredRoundOffset_add_le_of_lt (initLen : ℕ) (rW : ℕ → ℕ) {a b : ℕ} (hab : a < b) :
    deferredRoundOffset initLen rW a + rW a ≤ deferredRoundOffset initLen rW b := by
  rw [← deferredRoundOffset_succ]
  exact deferredRoundOffset_mono initLen rW hab

/-- Polynomial-time certificate for `deferredRoundOffset` in unary. -/
@[fun_prop]
theorem computableInPolyTime_deferredRoundOffset {α : Type} {enc : α ↪ List Bool}
    {initLen : α → ℕ} {rW : α → ℕ → ℕ} {k : α → ℕ}
    (hinit : ComputableInPolyTime initLen enc encUnary)
    (hrW : ComputableInPolyTime (fun p : α × ℕ => rW p.1 p.2) (encProd enc encUnary) encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => deferredRoundOffset (initLen a) (rW a) (k a)) enc encUnary :=
  unary_add' hinit (unary_sum.comp (mapWithInput (unary_range' hk) hrW))

/-- Splitting `evalDeferredRoundsPMF` on `rs ++ [rLast]` exposes the final round as a single
`PMF.bind` step at offset `deferredRoundsWidth off rs`. -/
theorem evalDeferredRoundsPMF_append_singleton {V off : ℕ} (rs : List DeferredRound)
    (rLast : DeferredRound)
    (qAll : (i : Fin (rs ++ [rLast]).length) → (Fin V → Bool) →
      Fin ((rs ++ [rLast])[i]).width → Bool)
    (hvAll : DeferredRoundsValid V off (rs ++ [rLast]) qAll) (μ : PMF (Fin V → Bool)) :
    let qPre : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool :=
      fun i X =>
        have hi : i.val < (rs ++ [rLast]).length := by simp
        qAll ⟨i.val, hi⟩ X ∘ Fin.cast (by simp [List.getElem_append_left i.isLt])
    let qLast : (Fin V → Bool) → Fin rLast.width → Bool :=
      fun X => qAll ⟨rs.length, by simp⟩ X ∘ Fin.cast (by simp)
    ∃ (hvPre : DeferredRoundsValid V off rs qPre)
      (hlast : deferredRoundsWidth off rs + rLast.width ≤ V),
      evalDeferredRoundsPMF V off (rs ++ [rLast]) qAll hvAll μ =
        (evalDeferredRoundsPMF V off rs qPre hvPre μ).bind fun X =>
          (Circuit.measure (Circuit.ofCodes rLast.width rLast.oracleCodes) (qLast X)).map
            fun bits => glue (blockEmb (deferredRoundsWidth off rs) hlast) bits X := by
  induction rs generalizing off μ with
  | nil => exact ⟨hvAll.1.trans' (Nat.le_add_right _ _), hvAll.1, rfl⟩
  | cons a l ih =>
    obtain ⟨hvPre, hlast, heq⟩ :=
      ih (off := off + a.width) (qAll := fun i => qAll i.succ) hvAll.2.2.2.2 _
    exact ⟨⟨hvAll.1, hvAll.2.1, hvAll.2.2.1, hvAll.2.2.2.1, hvPre⟩, hlast, heq⟩

/-- Every support state of `evalDeferredRoundsPMF` preserves prefix wires `0 .. pref - 1`
(`pref ≤ off`) identically from the initial distribution `μ`. -/
theorem evalDeferredRoundsPMF_preserves_prefix {V pref off : ℕ} (rs : List DeferredRound)
    (qR : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool)
    (hvR : DeferredRoundsValid V off rs qR) (μ : PMF (Fin V → Bool)) (hpo : pref ≤ off)
    {w : List Bool} (hμ : ∀ Z ∈ μ.support, (List.ofFn fun j : Fin pref => readBit Z j) = w) :
    ∀ Z ∈ (evalDeferredRoundsPMF V off rs qR hvR μ).support,
      (List.ofFn fun j : Fin pref => readBit Z j) = w := by
  induction rs generalizing off μ with
  | nil => exact hμ
  | cons a l ih =>
    refine ih (off := off + a.width) (fun i => qR i.succ) hvR.2.2.2.2 _ (by omega) fun Z hZ => ?_
    obtain ⟨W₀, hW₀, hZ'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hZ
    obtain ⟨bits, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hZ'
    rw [← hμ W₀ hW₀]
    exact congrArg List.ofFn (funext fun j => by
      rw [readBit_glue_blockEmb, dite_eq_right (by omega)])

/-- Specialization of `evalDeferredRoundsPMF_preserves_prefix` for a deterministic initial
`inputState V w` of length `pref` (`pref ≤ off ≤ V`). -/
theorem evalDeferredRoundsPMF_preserves_inputState_prefix {V pref off : ℕ}
    (rs : List DeferredRound)
    (qR : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool)
    (hvR : DeferredRoundsValid V off rs qR) (hpo : pref ≤ off)
    {w : List Bool} (hw : w.length = pref) :
    ∀ Z ∈ (evalDeferredRoundsPMF V off rs qR hvR (PMF.pure (inputState V w))).support,
      (List.ofFn fun j : Fin pref => readBit Z j) = w :=
  evalDeferredRoundsPMF_preserves_prefix rs qR hvR _ hpo fun Z hZ => by
    have hoV : off ≤ V := match rs, qR, hvR with
      | [], _, h => h
      | _ :: _, _, h => Nat.le_of_add_right_le h.1
    rw [(PMF.mem_support_pure_iff _ _).mp hZ]
    exact List.ext_getElem (by simp [hw]) fun j hj _ => by
      have hj' : j < pref := by simpa using hj
      rw [List.getElem_ofFn, readBit_inputState (by omega),
        List.getD_eq_getElem _ _ (hw.symm ▸ hj')]

/-- Exact `uncomputeFailProb` identity for a deferred-measurement circuit
`deferredRoundsCodes m rs ++ postCodes` whose classical postprocessing `postCodes` writes
`postOut Y` onto output wires `outOff .. outOff + ℓ - 1`. -/
theorem uncomputeFailProb_deferredRounds_eq {ℓ m outOff wU : ℕ} (hout : outOff + ℓ ≤ wU)
    {rs : List DeferredRound} {postCodes : List GateCode}
    {q : (i : Fin rs.length) → (Fin wU → Bool) → Fin (rs[i]).width → Bool}
    (hv : DeferredRoundsValid wU m rs q) (hpost : IsClassical wU postCodes)
    (postOut : (Fin wU → Bool) → BitString ℓ)
    (hpost_out : ∀ Y, ZeroFrom (deferredRoundsWidth m rs) Y →
      classicalRun postCodes Y ∘ blockEmb outOff hout = postOut Y)
    {yWord : List Bool} (hyLen : yWord.length ≤ m) (target : BitString ℓ) :
    uncomputeFailProb wU ℓ outOff hout (deferredRoundsCodes m rs ++ postCodes) yWord target =
      ((evalDeferredRoundsPMF wU m rs q hv
          (PMF.pure (inputState wU yWord))).toOuterMeasure {Y | postOut Y ≠ target}).toReal := by
  have hzero : ZeroFrom m (inputState wU yWord) :=
    zeroFrom_iff_readBit.mpr fun j hj => readBit_inputState_of_le (hyLen.trans hj)
  set ψ := Circuit.run (Circuit.ofCodes wU (deferredRoundsCodes m rs)) (inputState wU yWord)
  have hprob : uncomputeFailProb wU ℓ outOff hout (deferredRoundsCodes m rs ++ postCodes) yWord
      target = measureProb ψ (Finset.univ.filter fun Y => postOut Y ≠ target) := by
    rw [uncomputeFailProb, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.measureProb_eval_ofCodes hpost, measureProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if classicalRun postCodes Y ∘ blockEmb outOff hout ≠ target then
        ‖ψ.ofLp Y‖ ^ 2 else 0) = _
    by_cases h0 : ψ.ofLp Y = 0
    · simp [h0]
    · have hYz := zeroFrom_of_eval_deferredRoundsCodes hv (fun X hX => by
        have hEq : X = inputState wU yWord := by
          by_contra hne
          exact hX (by simp [ket_apply, hne])
        exact hEq ▸ hzero) Y h0
      simp [hpost_out Y hYz]
  rw [hprob, ← measure_run_deferredRoundsCodes hv hzero]
  have hmeas := measure_toOuterMeasure_apply ψ (Circuit.norm_run _ _)
    (Finset.univ.filter fun Y => postOut Y ≠ target)
  have hcoe : (↑(Finset.univ.filter fun Y : Fin wU → Bool => postOut Y ≠ target) :
      Set (Fin wU → Bool)) = {Y | postOut Y ≠ target} := by ext Y; simp
  rw [hcoe] at hmeas
  change _ = ((measure ψ (Circuit.norm_run _ _)).toOuterMeasure _).toReal
  rw [hmeas, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]

/-- Reading the first `deferredRoundOffset initLen rW k` qubits of `X` yields the same `k` decoded
responses as reading all `W` qubits of `X`. -/
theorem extractResps_prefix_eq {ρ : Type} {W initLen k secLen : ℕ}
    {rW rOut : ℕ → ℕ} (decode : List Bool → ρ)
    (hdec_take : ∀ bs, decode (bs.take secLen) = decode bs)
    (hout_le : ∀ j < k, rOut j + secLen ≤ rW j)
    (hkW : deferredRoundOffset initLen rW k ≤ W) (X : Fin W → Bool) :
    ((List.range k).map fun j =>
        decode ((List.ofFn fun l : Fin (deferredRoundOffset initLen rW k) => readBit X l).drop
          (deferredRoundOffset initLen rW j + rOut j))) =
      ((List.range k).map fun j =>
        decode ((List.ofFn X).drop (deferredRoundOffset initLen rW j + rOut j))) := by
  refine List.map_congr_left fun j hj => ?_
  have hjk : j < k := List.mem_range.mp hj
  have hpos : deferredRoundOffset initLen rW j + rOut j + secLen ≤
      deferredRoundOffset initLen rW k := by
    have := deferredRoundOffset_add_le_of_lt initLen rW hjk
    have := hout_le j hjk
    omega
  rw [← hdec_take, ← hdec_take ((List.ofFn X).drop _)]
  congr 1
  refine List.ext_getElem (by simp; omega) fun l hl _ => ?_
  have hl' : l < secLen := by simp at hl; omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  exact readBit_of_lt X (by omega)

/-- Width reached after `K` sequential deferred rounds `deferredRoundsRange K rW rPrep rOrc`. -/
theorem deferredRoundsWidth_range (initLen K : ℕ) (rW : ℕ → ℕ)
    (rPrep rOrc : ℕ → List GateCode) :
    deferredRoundsWidth initLen (deferredRoundsRange K rW rPrep rOrc) =
      deferredRoundOffset initLen rW K := by
  have happ (o : ℕ) (rs : List DeferredRound) (r' : DeferredRound) :
      deferredRoundsWidth o (rs ++ [r']) = deferredRoundsWidth o rs + r'.width := by
    induction rs generalizing o with | nil => rfl | cons _ _ ih => simp [ih]
  induction K with
  | zero => simp [deferredRoundsRange, deferredRoundOffset]
  | succ k ih =>
    rw [show deferredRoundsRange (k + 1) rW rPrep rOrc =
        deferredRoundsRange k rW rPrep rOrc ++ [⟨rW k, rPrep k, rOrc k⟩] by
      simp [deferredRoundsRange, List.range_succ], happ, ih, deferredRoundOffset_succ]

/-- Width of round `i` in `deferredRoundsRange K rW rPrep rOrc`. -/
theorem deferredRoundsRange_width_eq (K : ℕ) (rW : ℕ → ℕ)
    (rPrep rOrc : ℕ → List GateCode) (i : Fin (deferredRoundsRange K rW rPrep rOrc).length) :
    ((deferredRoundsRange K rW rPrep rOrc)[i]).width = rW i.val := by
  change ((deferredRoundsRange K rW rPrep rOrc)[i.val]'i.isLt).width = rW i.val
  simp [deferredRoundsRange]

private theorem extractResps_glue_blockEmb {ρ : Type} {W initLen k secLen : ℕ}
    {rW rOut : ℕ → ℕ} (decode : List Bool → ρ)
    (hdec_take : ∀ bs, decode (bs.take secLen) = decode bs)
    (hout_le : ∀ i ≤ k, rOut i + secLen ≤ rW i)
    (hlast : deferredRoundOffset initLen rW k + rW k ≤ W)
    (bits : Fin (rW k) → Bool) (X : Fin W → Bool) :
    ((List.range (k + 1)).map fun j =>
        decode ((List.ofFn (glue (blockEmb (deferredRoundOffset initLen rW k) hlast) bits X)).drop
          (deferredRoundOffset initLen rW j + rOut j))) =
      ((List.range k).map fun j =>
        decode ((List.ofFn X).drop (deferredRoundOffset initLen rW j + rOut j))) ++
        [decode ((List.ofFn bits).drop (rOut k))] := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun j hj => ?_) (congrArg (fun x => [x]) ?_)
  · have hjk : j < k := List.mem_range.mp hj
    have hpos' : deferredRoundOffset initLen rW j + rOut j + secLen ≤
        deferredRoundOffset initLen rW k := by
      have := deferredRoundOffset_add_le_of_lt initLen rW hjk
      have := hout_le j hjk.le
      omega
    rw [← hdec_take, ← hdec_take ((List.ofFn X).drop _)]
    refine congrArg decode (List.ext_getElem (by simp) fun l hl _ => ?_)
    have hl' : l < secLen := by simp at hl; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, glue_blockEmb_apply,
      show ¬(deferredRoundOffset initLen rW k ≤ deferredRoundOffset initLen rW j + rOut j + l ∧
        deferredRoundOffset initLen rW j + rOut j + l <
          deferredRoundOffset initLen rW k + rW k) by omega, ↓reduceDIte]
  · rw [← hdec_take, ← hdec_take ((List.ofFn bits).drop _)]
    have hsec := hout_le k le_rfl
    refine congrArg decode (List.ext_getElem (by simp; omega) fun l hl _ => ?_)
    have hl' : l < secLen := by simp at hl; omega
    have hcond : deferredRoundOffset initLen rW k ≤ deferredRoundOffset initLen rW k + rOut k + l ∧
        deferredRoundOffset initLen rW k + rOut k + l <
          deferredRoundOffset initLen rW k + rW k := by omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, glue_blockEmb_apply,
      dite_eq_left hcond]
    exact congrArg bits (Fin.ext (by dsimp; omega))

private theorem evalDeferredRoundsPMF_congr_rounds {W initLen : ℕ}
    {rs₁ rs₂ : List DeferredRound} (h : rs₁ = rs₂)
    (q₁ : (i : Fin rs₁.length) → (Fin W → Bool) → Fin (rs₁[i]).width → Bool)
    (hv₁ : DeferredRoundsValid W initLen rs₁ q₁) (μ : PMF (Fin W → Bool)) :
    ∃ (q₂ : (i : Fin rs₂.length) → (Fin W → Bool) → Fin (rs₂[i]).width → Bool)
      (hv₂ : DeferredRoundsValid W initLen rs₂ q₂),
      (∀ (i : Fin rs₂.length) (X : Fin W → Bool) (j : Fin (rs₂[i]).width),
        q₂ i X j = q₁ (i.cast (congrArg List.length h.symm)) X
          (j.cast (by subst h; rfl))) ∧
      evalDeferredRoundsPMF W initLen rs₁ q₁ hv₁ μ =
        evalDeferredRoundsPMF W initLen rs₂ q₂ hv₂ μ := by
  subst h; exact ⟨q₁, hv₁, fun _ _ _ => rfl, rfl⟩

/-- General multi-round deferred-measurement response-extraction projection: running `K`
sequential `DeferredRound`s of widths `rW 0, ..., rW (K - 1)` from initial prefix `yWord` (length
`initLen`), where round `i`'s query reads `yWord` and the prior decoded responses, produces the
exact `Fin.foldlM K` distribution on extracted responses. -/
theorem evalDeferredRoundsPMF_map_extractResps_eq_foldlM {ρ : Type} {W initLen K secLen : ℕ}
    {rW rOut : ℕ → ℕ} {rPrep rOrc : ℕ → List GateCode}
    (decode : List Bool → ρ) (hdec_take : ∀ bs, decode (bs.take secLen) = decode bs)
    (hout_le : ∀ i < K, rOut i + secLen ≤ rW i)
    (yWord : List Bool) (hyLen : yWord.length = initLen)
    (queryWord : ℕ → List ρ → List Bool)
    (qR : (i : Fin (deferredRoundsRange K rW rPrep rOrc).length) → (Fin W → Bool) →
      Fin ((deferredRoundsRange K rW rPrep rOrc)[i]).width → Bool)
    (hv : DeferredRoundsValid W initLen (deferredRoundsRange K rW rPrep rOrc) qR)
    (hq_eq : ∀ (i : Fin (deferredRoundsRange K rW rPrep rOrc).length) (X : Fin W → Bool),
      (List.ofFn fun j : Fin initLen => readBit X j) = yWord →
      qR i X ∘ Fin.cast (deferredRoundsRange_width_eq K rW rPrep rOrc i).symm =
        inputState (rW i.val) (queryWord i.val
          ((List.range i.val).map fun j =>
            decode ((List.ofFn X).drop (deferredRoundOffset initLen rW j + rOut j))))) :
    (evalDeferredRoundsPMF W initLen (deferredRoundsRange K rW rPrep rOrc) qR hv
        (PMF.pure (inputState W yWord))).map
        (fun Y => (List.range K).map fun j =>
          decode ((List.ofFn Y).drop (deferredRoundOffset initLen rW j + rOut j))) =
      Fin.foldlM K (fun resps i =>
        (Circuit.measure (Circuit.ofCodes (rW i.val) (rOrc i.val))
          (inputState (rW i.val) (queryWord i.val resps))).map
          fun bits => resps ++ [decode ((List.ofFn bits).drop (rOut i.val))]) [] := by
  induction K with
  | zero =>
    simp only [List.range_zero, List.map_nil, Fin.foldlM_zero]
    exact PMF.map_const _ []
  | succ k ih =>
    let rLast : DeferredRound := ⟨rW k, rPrep k, rOrc k⟩
    have ht : deferredRoundsRange (k + 1) rW rPrep rOrc =
        deferredRoundsRange k rW rPrep rOrc ++ [rLast] := by
      simp [deferredRoundsRange, List.range_succ, rLast]
    obtain ⟨qAll, hvAll, hqAll, heval_eq⟩ :=
      evalDeferredRoundsPMF_congr_rounds ht qR hv (PMF.pure (inputState W yWord))
    obtain ⟨hvPre, hlast, hsplit⟩ := evalDeferredRoundsPMF_append_singleton
      (deferredRoundsRange k rW rPrep rOrc) rLast qAll hvAll (PMF.pure (inputState W yWord))
    rw [heval_eq, hsplit, Fin.foldlM_succ_last]
    dsimp only
    simp_rw [Fin.val_castSucc]
    rw [PMF.monad_bind_eq_bind, PMF.map_bind, ← ih (fun i hi => hout_le i (Nat.lt_succ_of_lt hi)) _
      hvPre (fun i X hX => funext fun j => (hqAll _ X _).trans (congrFun (hq_eq ⟨i.val, by
        have hi := i.isLt
        simp [deferredRoundsRange] at hi ⊢
        omega⟩ X hX) j)), PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun X hX => ?_
    have hXpref := evalDeferredRoundsPMF_preserves_inputState_prefix _ _ hvPre le_rfl hyLen X hX
    have hqLast : qAll ⟨(deferredRoundsRange k rW rPrep rOrc).length, by simp⟩ X ∘
        Fin.cast (by simp [rLast]) = inputState (rW k) (queryWord k ((List.range k).map fun j =>
          decode ((List.ofFn X).drop (deferredRoundOffset initLen rW j + rOut j)))) :=
        funext fun j => by
      refine (hqAll _ X (j.cast (by simp [rLast]))).trans ?_
      have hidx : (⟨(deferredRoundsRange k rW rPrep rOrc).length, by simp⟩ :
          Fin (deferredRoundsRange k rW rPrep rOrc ++ [rLast]).length).cast
          (congrArg List.length ht.symm) = ⟨k, by simp [deferredRoundsRange]⟩ :=
        Fin.ext (by simp [Fin.cast, deferredRoundsRange])
      have hdep : ∀ {i₁ i₂ : Fin (deferredRoundsRange (k + 1) rW rPrep rOrc).length} (_ : i₁ = i₂)
          {j₁ : Fin ((deferredRoundsRange (k + 1) rW rPrep rOrc)[i₁]).width}
          {j₂ : Fin ((deferredRoundsRange (k + 1) rW rPrep rOrc)[i₂]).width},
          j₁.val = j₂.val → qR i₁ X j₁ = qR i₂ X j₂ := fun {_ _} hi {_ _} hj => by
        cases hi
        exact congrArg _ (Fin.ext hj)
      exact (hdep hidx (by simp)).trans
        (congrFun (hq_eq ⟨k, by simp [deferredRoundsRange]⟩ X hXpref) j)
    have hdwk := deferredRoundsWidth_range initLen k rW rPrep rOrc
    have hbe : blockEmb (deferredRoundsWidth initLen (deferredRoundsRange k rW rPrep rOrc)) hlast =
        blockEmb (deferredRoundOffset initLen rW k) (hdwk ▸ hlast) := by
      generalize deferredRoundsWidth initLen (deferredRoundsRange k rW rPrep rOrc) = o
        at hlast hdwk ⊢
      cases hdwk
      rfl
    simp only [PMF.map_comp, Function.comp_def, Fin.val_last, hbe,
      extractResps_glue_blockEmb decode hdec_take (fun i hi => hout_le i (by omega))
        (hdwk ▸ hlast) _ X]
    exact congrArg (PMF.map _) (congrArg _ hqLast)

private theorem deferredRoundsValid_of_eq {W o₁ o₂ : ℕ} {rs₁ rs₂ : List DeferredRound}
    (ho : o₁ = o₂) (hr : rs₁ = rs₂)
    (q₂ : (i : Fin rs₂.length) → (Fin W → Bool) → Fin (rs₂[i]).width → Bool)
    (hv₁ : DeferredRoundsValid W o₁ rs₁ fun i X =>
      q₂ (i.cast (congrArg List.length hr)) X ∘ Fin.cast (by subst hr; rfl)) :
    DeferredRoundsValid W o₂ rs₂ q₂ := by
  subst ho; subst hr; exact hv₁

private theorem deferredRoundsRange_drop_width_eq (K k : ℕ) (rW : ℕ → ℕ)
    (rPrep rOrc : ℕ → List GateCode)
    (i : Fin ((((List.range K).drop k).map fun j =>
      (⟨rW j, rPrep j, rOrc j⟩ : DeferredRound)).length)) :
    ((((List.range K).drop k).map fun j =>
      (⟨rW j, rPrep j, rOrc j⟩ : DeferredRound))[i]).width = rW (i.val + k) := by
  change (((((List.range K).drop k).map fun j =>
    (⟨rW j, rPrep j, rOrc j⟩ : DeferredRound))[i.val]'i.isLt)).width = rW (i.val + k)
  simp [List.getElem_drop, Nat.add_comm]

/-- Reusable `DeferredRoundsValid` constructor for `K` sequential `DeferredRound`s built from
classical reversible XOR preparation circuits and well-formed oracle circuits. -/
theorem deferredRoundsValid_of_range {W initLen K : ℕ}
    {rW wP : ℕ → ℕ} {rPrep rOrc : ℕ → List GateCode} {prepFn : ℕ → List Bool → List Bool}
    (hW_le : deferredRoundOffset initLen rW K ≤ W)
    (hwP_le : ∀ i < K, wP i ≤ W)
    (hleP : ∀ i < K, deferredRoundOffset initLen rW i + rW i ≤ wP i)
    (hcls : ∀ i < K, IsClassical (wP i) (rPrep i))
    (hket : ∀ i < K, ∀ (x : BitString (deferredRoundOffset initLen rW i)) (y : BitString (rW i)),
      (Circuit.ofCodes W (rPrep i)).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList (rW i) (prepFn i (List.ofFn x))))))
    (horc : ∀ i < K, ∀ g ∈ rOrc i, g.WellFormed (rW i)) :
    DeferredRoundsValid W initLen (deferredRoundsRange K rW rPrep rOrc) fun i X =>
      BitString.ofList (rW i.val)
        (prepFn i.val (List.ofFn fun j : Fin (deferredRoundOffset initLen rW i.val) =>
          readBit X j)) ∘ Fin.cast (deferredRoundsRange_width_eq K rW rPrep rOrc i) := by
  have hof (X : Fin W → Bool) (a b : ℕ) (hab : a = b) (j₁ : Fin (rW a)) (j₂ : Fin (rW b))
      (hj : j₁.val = j₂.val) :
      BitString.ofList (rW a)
        (prepFn a (List.ofFn fun l : Fin (deferredRoundOffset initLen rW a) => readBit X l)) j₁ =
      BitString.ofList (rW b)
        (prepFn b (List.ofFn fun l : Fin (deferredRoundOffset initLen rW b) =>
          readBit X l)) j₂ := by
    subst hab; exact congrArg _ (Fin.ext hj)
  have haux : ∀ k (hk : k ≤ K),
      DeferredRoundsValid W (deferredRoundOffset initLen rW k)
        (((List.range K).drop k).map fun i => ⟨rW i, rPrep i, rOrc i⟩) fun i X =>
        BitString.ofList (rW (i.val + k))
          (prepFn (i.val + k) (List.ofFn fun j : Fin (deferredRoundOffset initLen rW (i.val + k)) =>
            readBit X j)) ∘ Fin.cast (deferredRoundsRange_drop_width_eq K k rW rPrep rOrc i) := by
    intro k hk
    induction hrem : K - k generalizing k with
    | zero =>
      have hkK : k = K := by omega
      subst hkK
      exact deferredRoundsValid_of_eq rfl
        (by simp [List.drop_eq_nil_of_le (show (List.range k).length ≤ k by simp)] :
          ([] : List DeferredRound) = _) _ hW_le
    | succ rem ih =>
      have hklt : k < K := by omega
      have hdrop : ((⟨rW k, rPrep k, rOrc k⟩ : DeferredRound) ::
            ((List.range K).drop (k + 1)).map fun i => ⟨rW i, rPrep i, rOrc i⟩) =
          ((List.range K).drop k).map fun i => ⟨rW i, rPrep i, rOrc i⟩ := by
        conv_rhs => rw [List.drop_eq_getElem_cons (by simp [hklt])]
        simp
      have hblk : deferredRoundOffset initLen rW k + rW k ≤ W := (hleP k hklt).trans (hwP_le k hklt)
      refine deferredRoundsValid_of_eq rfl hdrop _ ⟨hblk, (hcls k hklt).mono (hwP_le k hklt),
        fun h X hX => (classicalRun_eq_glue_of_xor (f := prepFn k) h
          ((hcls k hklt).mono (hwP_le k hklt)) (hket k hklt) X hX).trans
          (congrArg (fun v => glue (blockEmb _ h) v X)
            (funext fun j => hof X k (0 + k) (Nat.zero_add k).symm j _ rfl)),
        horc k hklt, deferredRoundsValid_of_eq (deferredRoundOffset_succ initLen rW k) rfl _ ?_⟩
      convert ih (k + 1) (by omega) (by omega) using 1
      funext i X j
      exact hof X (i.val + 1 + k) (i.val + (k + 1)) (by omega) _ _ rfl
  refine deferredRoundsValid_of_eq (deferredRoundOffset_zero initLen rW)
    (show (((List.range K).drop 0).map fun i => (⟨rW i, rPrep i, rOrc i⟩ : DeferredRound)) =
      deferredRoundsRange K rW rPrep rOrc by simp [deferredRoundsRange]) _ ?_
  convert haux 0 (Nat.zero_le _) using 1
  funext i X j
  rfl

/-- Compile `K` sequential deferred-measurement rounds with polynomial-time classical reversible
XOR round preparation (`prepFn`), well-formed round oracle circuits (`rOrc`), and a polynomial-time
classical reversible XOR post-processing stage (`postFn`) into a uniform `GateCode` circuit family.
-/
theorem exists_deferredRoundsPostCircuit {σ : Type} {enc : σ ↪ List Bool}
    {initLen K postLen : σ → ℕ} {rW : σ → ℕ → ℕ} {rOrc : σ → ℕ → List GateCode}
    {prepFn : σ → ℕ → List Bool → List Bool} {postFn : σ → List Bool → List Bool}
    (hinit : ComputableInPolyTime initLen enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary)
    (hrW : ComputableInPolyTime (fun p : σ × ℕ => rW p.1 p.2) (encProd enc encUnary) encUnary)
    (hrOrc : ComputableInPolyTime (fun p : σ × ℕ => rOrc p.1 p.2)
      (encProd enc encUnary) (encList encGateCode))
    (hpostLen : ComputableInPolyTime postLen enc encUnary)
    (hprepFn : ComputableInPolyTime (fun p : (σ × ℕ) × List Bool => prepFn p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encBits) encBits)
    (hpostFn : ComputableInPolyTime (fun p : σ × List Bool => postFn p.1 p.2)
      (encProd enc encBits) encBits)
    (horcWF : ∀ s i, i < K s → ∀ g ∈ rOrc s i, g.WellFormed (rW s i)) :
    ∃ (wU : σ → ℕ) (wPrep : σ × ℕ → ℕ) (prepCodes : σ × ℕ → List GateCode)
      (wPost : σ → ℕ) (postCodes : σ → List GateCode),
      let outOff (s : σ) := deferredRoundOffset (initLen s) (rW s) (K s)
      let gU (s : σ) := deferredRoundsCodes (initLen s)
        (deferredRoundsRange (K s) (rW s) (fun i => prepCodes (s, i)) (rOrc s)) ++ postCodes s
      ComputableInPolyTime wU enc encUnary ∧
      ComputableInPolyTime outOff enc encUnary ∧
      ComputableInPolyTime gU enc (encList encGateCode) ∧
      (∀ s, initLen s ≤ wU s) ∧
      (∀ s, outOff s + postLen s ≤ wU s) ∧
      (∀ s, wPost s ≤ wU s) ∧
      (∀ s i, i < K s → wPrep (s, i) ≤ wU s) ∧
      (∀ s i, deferredRoundOffset (initLen s) (rW s) i + rW s i ≤ wPrep (s, i)) ∧
      (∀ s i, IsClassical (wPrep (s, i)) (prepCodes (s, i))) ∧
      (∀ s i, i < K s → ∀ (x : BitString (deferredRoundOffset (initLen s) (rW s) i))
        (y : BitString (rW s i)),
        (Circuit.ofCodes (wU s) (prepCodes (s, i))).eval
          (ket (inputState (wU s) (List.ofFn x ++ List.ofFn y))) =
        ket (inputState (wU s) (List.ofFn x ++
          List.ofFn (y + BitString.ofList (rW s i) (prepFn s i (List.ofFn x)))))) ∧
      (∀ s, IsClassical (wPost s) (postCodes s)) ∧
      (∀ s (x : BitString (outOff s)) (y : BitString (postLen s)),
        (Circuit.ofCodes (wU s) (postCodes s)).eval
          (ket (inputState (wU s) (List.ofFn x ++ List.ofFn y))) =
        ket (inputState (wU s) (List.ofFn x ++
          List.ofFn (y + BitString.ofList (postLen s) (postFn s (List.ofFn x)))))) ∧
      (∀ s, ∀ g ∈ gU s, g.WellFormed (wU s)) := by
  have hoff : ComputableInPolyTime (fun p : σ × ℕ => deferredRoundOffset (initLen p.1) (rW p.1) p.2)
      (encProd enc encUnary) encUnary :=
    computableInPolyTime_deferredRoundOffset (hinit.comp (fst enc encUnary))
      (hrW.comp ((fst enc encUnary).comp (fst (encProd enc encUnary) encUnary) |>.prod
        (snd (encProd enc encUnary) encUnary))) (snd enc encUnary)
  have houtOff : ComputableInPolyTime (fun s => deferredRoundOffset (initLen s) (rW s) (K s))
      enc encUnary :=
    hoff.comp (id'.prod hK)
  obtain ⟨wPrep, prepCodes, -, hwPrep, hprepCodes, hlePrep, -, hclsPrep, hPrepKet⟩ :=
    exists_reversibleXorFamily_param hoff hrW hprepFn
  obtain ⟨wPost, postCodes, -, hwPost, hpostCodes, -, -, hclsPost, hPostKet⟩ :=
    exists_reversibleXorFamily_param houtOff hpostLen hpostFn
  let outOff (s : σ) := deferredRoundOffset (initLen s) (rW s) (K s)
  let wU (s : σ) :=
    outOff s + postLen s + wPost s + ((List.range (K s)).map fun i => wPrep (s, i)).sum
  have hwP_le (s : σ) {i : ℕ} (hi : i < K s) : wPrep (s, i) ≤ wU s :=
    (List.le_sum_of_mem (xs := (List.range (K s)).map fun j => wPrep (s, j))
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).trans (by dsimp [wU]; omega)
  have hKr := unary_range' hK
  refine ⟨wU, wPrep, prepCodes, wPost, postCodes,
    unary_add' (unary_add' (unary_add' houtOff hpostLen) hwPost)
      (unary_sum.comp (mapWithInput hKr hwPrep)), houtOff,
    (listAppend encGateCode).comp ((computableInPolyTime_deferredRoundsCodes_comp hinit
      (mapWithInput hKr (encDeferredRound_mk_polyTime hrW hprepCodes hrOrc))).prod hpostCodes),
    fun s => by dsimp [wU, outOff, deferredRoundOffset]; omega,
    fun s => by dsimp [wU, outOff]; omega,
    fun s => by dsimp [wU]; omega,
    fun s _ hi => hwP_le s hi,
    fun s i => hlePrep (s, i),
    fun s i => hclsPrep (s, i),
    fun s i hi => hPrepKet (s, i) (wU s) (hwP_le s hi),
    fun s => hclsPost s,
    fun s => hPostKet s (wU s) (by dsimp [wU]; omega),
    fun s => List.forall_mem_append.mpr ⟨wellFormed_deferredRoundsCodes
      (deferredRoundsValid_of_range (prepFn := prepFn s) (by dsimp [wU, outOff]; omega)
        (fun _ hi => hwP_le s hi) (fun i _ => hlePrep (s, i)) (fun i _ => hclsPrep (s, i))
        (fun i hi => hPrepKet (s, i) (wU s) (hwP_le s hi)) (fun i hi => horcWF s i hi)),
      fun g hg => ((hclsPost s).mono (by dsimp [wU]; omega) g hg).2⟩⟩

/-- Appending a classical reversible gate list pushes forward `Circuit.measure` by
`classicalRun`. -/
theorem measure_run_append_classical {W : ℕ} (gs post : List GateCode)
    (hpost : IsClassical W post) (x : Fin W → Bool) :
    Circuit.measure (Circuit.ofCodes W (gs ++ post)) x =
      (Circuit.measure (Circuit.ofCodes W gs) x).map (classicalRun post) := by
  ext y
  rw [Circuit.measure_apply, PMF.map_apply, tsum_fintype, Circuit.run, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_ofCodes_apply hpost,
    Finset.sum_eq_single (classicalUnrun post y)]
  · simp [classicalRun_classicalUnrun hpost, Circuit.measure_apply, Circuit.run]
  · intro z _ hne
    exact ite_eq_right fun h => hne (by rw [h, classicalUnrun_classicalRun hpost])
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem measure_run_deferredRounds_append_decode {ρ : Type} {W initLen outLen : ℕ}
    {rs : List DeferredRound} {postCodes : List GateCode}
    {qR : (i : Fin rs.length) → (Fin W → Bool) → Fin (rs[i]).width → Bool}
    (decode : List Bool → ρ)
    (hdec_ofList : ∀ bs, decode (List.ofFn (BitString.ofList outLen bs)) = decode bs)
    (hv : DeferredRoundsValid W initLen rs qR)
    (hout : deferredRoundsWidth initLen rs + outLen ≤ W)
    (hpost : IsClassical W postCodes) (postFn : List Bool → List Bool)
    (hPostKet : ∀ (x : BitString (deferredRoundsWidth initLen rs)) (y : BitString outLen),
      (Circuit.ofCodes W postCodes).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++ List.ofFn
          (y + BitString.ofList outLen (postFn (List.ofFn x))))))
    {word : List Bool} (hwLen : word.length ≤ initLen) :
    (Circuit.measure (Circuit.ofCodes W (deferredRoundsCodes initLen rs ++ postCodes))
        (inputState W word)).map
        (fun bits => decode ((List.ofFn bits).drop (deferredRoundsWidth initLen rs))) =
      (evalDeferredRoundsPMF W initLen rs qR hv (PMF.pure (inputState W word))).map
        (fun Y => decode
          (postFn (List.ofFn fun j : Fin (deferredRoundsWidth initLen rs) =>
            readBit Y j.val))) := by
  have hzero : ZeroFrom initLen (inputState W word) :=
    zeroFrom_iff_readBit.mpr fun j hj => readBit_inputState_of_le (hwLen.trans hj)
  have hmeas := measure_run_deferredRoundsCodes hv hzero
  rw [measure_run_append_classical _ _ hpost, hmeas, PMF.map_comp]
  refine map_congr_on_support _ _ _ fun Y hY => ?_
  have hψ : ((Circuit.ofCodes W (deferredRoundsCodes initLen rs)).run
      (inputState W word)).ofLp Y ≠ 0 := by
    intro h0
    have hY' := (PMF.mem_support_iff _ _).mp (hmeas.symm ▸ hY)
    simp [Circuit.measure_apply, h0] at hY'
  have hYz : ZeroFrom (deferredRoundsWidth initLen rs) Y :=
    zeroFrom_of_eval_deferredRoundsCodes hv (fun X hX => by
      have hEq : X = inputState W word := by
        by_contra hne
        exact hX (by simp [ket_apply, hne])
      exact hEq ▸ hzero) Y hψ
  dsimp only [Function.comp_apply]
  rw [classicalRun_eq_glue_of_xor hout hpost hPostKet Y hYz]
  set v := postFn (List.ofFn fun j : Fin (deferredRoundsWidth initLen rs) => readBit Y j.val)
  rw [← hdec_ofList ((List.ofFn _).drop _), ← hdec_ofList v]
  congr 2
  funext b
  change ((List.ofFn (glue (blockEmb (deferredRoundsWidth initLen rs) hout)
      (BitString.ofList outLen v) Y)).drop (deferredRoundsWidth initLen rs)).getD b.val false =
    BitString.ofList outLen v b
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_drop, List.getElem_ofFn, glue_blockEmb_apply,
    show deferredRoundsWidth initLen rs ≤ deferredRoundsWidth initLen rs + b.val ∧
      deferredRoundsWidth initLen rs + b.val < deferredRoundsWidth initLen rs + outLen by omega,
    and_self, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Measuring `deferredRoundsCodes` on `deferredRoundsRange` followed by a classical reversible
XOR post-processing circuit equals the sequential `Fin.foldlM` round-measurement law mapped through
`postMap`. -/
theorem measure_run_deferredRoundsRange_post_eq {ρ τ : Type}
    {W pref K secLen outLen : ℕ} {rW rOut : ℕ → ℕ} {rPrep rOrc : ℕ → List GateCode}
    {postCodes : List GateCode} {prepFn : ℕ → List Bool → List Bool}
    {postFn : List Bool → List Bool}
    (decodeResp : List Bool → τ) (decodeOut : List Bool → ρ)
    (hdecR_take : ∀ bs, decodeResp (bs.take secLen) = decodeResp bs)
    (hdecO_ofList : ∀ bs, decodeOut (List.ofFn (BitString.ofList outLen bs)) = decodeOut bs)
    (hout_le : deferredRoundOffset pref rW K + outLen ≤ W)
    (hrOut_le : ∀ i < K, rOut i + secLen ≤ rW i)
    (hv : DeferredRoundsValid W pref (deferredRoundsRange K rW rPrep rOrc) fun i X =>
      BitString.ofList (rW i.val)
        (prepFn i.val (List.ofFn fun j : Fin (deferredRoundOffset pref rW i.val) =>
          readBit X j)) ∘ Fin.cast (deferredRoundsRange_width_eq K rW rPrep rOrc i))
    (hclsPost : IsClassical W postCodes)
    (hPostKet : ∀ (x : BitString (deferredRoundOffset pref rW K)) (y : BitString outLen),
      (Circuit.ofCodes W postCodes).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList outLen (postFn (List.ofFn x))))))
    (word : List Bool) (hwordLen : word.length = pref)
    (roundIn : ℕ → List Bool)
    (hprep_eq : ∀ i < K, ∀ bs : List Bool, bs.take pref = word →
      BitString.ofList (rW i) (prepFn i bs) = inputState (rW i) (roundIn i))
    (postMap : List τ → ρ)
    (hpost_eq : ∀ bs : List Bool, bs.take pref = word →
      decodeOut (postFn bs) = postMap ((List.range K).map fun j =>
        decodeResp (bs.drop (deferredRoundOffset pref rW j + rOut j)))) :
    (Circuit.measure (Circuit.ofCodes W (deferredRoundsCodes pref
        (deferredRoundsRange K rW rPrep rOrc) ++ postCodes)) (inputState W word)).map
        (fun bits => decodeOut ((List.ofFn bits).drop (deferredRoundOffset pref rW K))) =
      (Fin.foldlM K (fun acc i =>
        ((Circuit.measure (Circuit.ofCodes (rW i.val) (rOrc i.val))
          (inputState (rW i.val) (roundIn i.val))).map fun bits =>
            decodeResp ((List.ofFn bits).drop (rOut i.val))).map fun x => acc ++ [x]) []).map
        postMap := by
  have houtW : deferredRoundOffset pref rW K ≤ W := Nat.le_of_add_right_le hout_le
  have hdw := deferredRoundsWidth_range pref K rW rPrep rOrc
  have hmeas := measure_run_deferredRounds_append_decode decodeOut hdecO_ofList hv
    (hdw.symm ▸ hout_le) hclsPost postFn (hdw ▸ hPostKet) hwordLen.le
  rw [hdw] at hmeas
  rw [hmeas]
  have hpostM : (evalDeferredRoundsPMF W pref (deferredRoundsRange K rW rPrep rOrc) _ hv
      (PMF.pure (inputState W word))).map (fun Y => decodeOut (postFn (List.ofFn
        fun j : Fin (deferredRoundOffset pref rW K) => readBit Y j.val))) =
      ((evalDeferredRoundsPMF W pref (deferredRoundsRange K rW rPrep rOrc) _ hv
        (PMF.pure (inputState W word))).map (fun Y => (List.range K).map fun j =>
          decodeResp ((List.ofFn Y).drop (deferredRoundOffset pref rW j + rOut j)))).map
        postMap := by
    rw [PMF.map_comp]
    refine map_congr_on_support _ _ _ fun Y hY => ?_
    have hpref := evalDeferredRoundsPMF_preserves_inputState_prefix _ _ hv le_rfl hwordLen Y hY
    have htake : (List.ofFn fun j : Fin (deferredRoundOffset pref rW K) =>
        readBit Y j.val).take pref = word := by
      rw [← hpref]
      exact List.ext_getElem (by simp [deferredRoundOffset]) fun _ _ _ => by simp
    dsimp only [Function.comp_apply]
    rw [hpost_eq _ htake, extractResps_prefix_eq decodeResp hdecR_take hrOut_le houtW Y]
  rw [hpostM, evalDeferredRoundsPMF_map_extractResps_eq_foldlM decodeResp hdecR_take hrOut_le
    word hwordLen (fun i _ => roundIn i) _ hv fun i X hX => by
      have htakeX : (List.ofFn fun k : Fin (deferredRoundOffset pref rW i.val) =>
          readBit X k.val).take pref = word := by
        rw [← hX]
        exact List.ext_getElem (by simp [deferredRoundOffset]) fun _ _ _ => by simp
      exact hprep_eq i.val (by simpa [deferredRoundsRange] using i.isLt) _ htakeX]
  simp only [PMF.map_comp, Function.comp_def]

/-- Uniform black-box deferred-measurement circuit compiler with classical post-processing and
readout semantics: compiles `K` sequential deferred rounds (`rW`, `rOrc`, `prepFn`) followed by
classical XOR post-processing (`postFn`, output length `outLen`) into `(wU, outOff, gU)` whose
readout matches the `K`-round `Fin.foldlM` pushed forward by `postMap`. -/
theorem exists_deferredRoundsPostCircuit_eval {σ : Type} {enc : σ ↪ List Bool}
    {initLen K outLen : σ → ℕ} {rW : σ → ℕ → ℕ} {rOrc : σ → ℕ → List GateCode}
    {prepFn : σ → ℕ → List Bool → List Bool} {postFn : σ → List Bool → List Bool}
    (hinit : ComputableInPolyTime initLen enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary)
    (hrW : ComputableInPolyTime (fun p : σ × ℕ => rW p.1 p.2) (encProd enc encUnary) encUnary)
    (hrOrc : ComputableInPolyTime (fun p : σ × ℕ => rOrc p.1 p.2)
      (encProd enc encUnary) (encList encGateCode))
    (houtLen : ComputableInPolyTime outLen enc encUnary)
    (hprepFn : ComputableInPolyTime (fun p : (σ × ℕ) × List Bool => prepFn p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encBits) encBits)
    (hpostFn : ComputableInPolyTime (fun p : σ × List Bool => postFn p.1 p.2)
      (encProd enc encBits) encBits)
    (horcWF : ∀ s i, i < K s → ∀ g ∈ rOrc s i, g.WellFormed (rW s i)) :
    ∃ (wU outOff : σ → ℕ) (gU : σ → List GateCode),
      ComputableInPolyTime wU enc encUnary ∧
      ComputableInPolyTime outOff enc encUnary ∧
      ComputableInPolyTime gU enc (encList encGateCode) ∧
      (∀ s, initLen s ≤ wU s) ∧
      (∀ s, outOff s + outLen s ≤ wU s) ∧
      (∀ s, ∀ g ∈ gU s, g.WellFormed (wU s)) ∧
      ∀ {ρ τ : Type} (s : σ) (secLen : ℕ) (rOut : ℕ → ℕ)
        (decodeResp : List Bool → τ) (decodeOut : List Bool → ρ),
        (∀ bs, decodeResp (bs.take secLen) = decodeResp bs) →
        (∀ bs, decodeOut (List.ofFn (BitString.ofList (outLen s) bs)) = decodeOut bs) →
        (∀ i < K s, rOut i + secLen ≤ rW s i) →
        ∀ (rawWord : List Bool), rawWord.length = initLen s →
        ∀ (roundIn : ℕ → List Bool),
          (∀ i < K s, ∀ bs : List Bool, bs.take (initLen s) = rawWord →
            BitString.ofList (rW s i) (prepFn s i bs) = inputState (rW s i) (roundIn i)) →
          ∀ (postMap : List τ → ρ),
            (∀ bs : List Bool, bs.take (initLen s) = rawWord →
              decodeOut (postFn s bs) = postMap ((List.range (K s)).map fun j =>
                decodeResp (bs.drop (deferredRoundOffset (initLen s) (rW s) j + rOut j)))) →
            (Circuit.measure (Circuit.ofCodes (wU s) (gU s)) (inputState (wU s) rawWord)).map
                (fun bits => decodeOut ((List.ofFn bits).drop (outOff s))) =
              (Fin.foldlM (K s) (fun acc i =>
                ((Circuit.measure (Circuit.ofCodes (rW s i.val) (rOrc s i.val))
                  (inputState (rW s i.val) (roundIn i.val))).map fun bits =>
                    decodeResp ((List.ofFn bits).drop (rOut i.val))).map fun x => acc ++ [x])
                []).map postMap := by
  obtain ⟨wU, wPrep, prepCodes, wPost, postCodes, hwU, houtOff, hgU, hinit_le, hout_le, hwPost_le,
      hwPrep_le, hlePrep, hclsPrep, hPrepKet, hclsPost, hPostKet, hwf⟩ :=
    exists_deferredRoundsPostCircuit hinit hK hrW hrOrc houtLen hprepFn hpostFn horcWF
  refine ⟨wU, fun s => deferredRoundOffset (initLen s) (rW s) (K s),
    fun s => deferredRoundsCodes (initLen s)
      (deferredRoundsRange (K s) (rW s) (fun i => prepCodes (s, i)) (rOrc s)) ++ postCodes s,
    hwU, houtOff, hgU, hinit_le, hout_le, hwf,
    fun s _ rOut decR decO hdR hdOList hrOut rawWord hrawLen roundIn hprep postMap hpost =>
      measure_run_deferredRoundsRange_post_eq decR decO hdR hdOList (hout_le s) hrOut
        (deferredRoundsValid_of_range (Nat.le_of_add_right_le (hout_le s)) (hwPrep_le s)
          (fun i _ => hlePrep s i) (fun i _ => hclsPrep s i) (hPrepKet s) (horcWF s))
        ((hclsPost s).mono (hwPost_le s)) (hPostKet s) rawWord hrawLen roundIn hprep
        postMap hpost⟩

end Cslib.Quantum

end
