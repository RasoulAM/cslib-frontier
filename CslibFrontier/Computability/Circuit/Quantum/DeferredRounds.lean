/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.CoherentUncompute

/-!
# Deferred-Measurement Circuit Composition Helpers

Generic readout and composition lemmas for `Cslib.Quantum.DeferredRound` and shifted `GateCode`
circuits built over `Cslib.Quantum.CoherentUncompute`.

## Main results

* `Cslib.Quantum.measureOut_prep_shift_drop_eq`: running a classical reversible XOR preparation
  circuit into fresh wires `L .. L + w - 1` followed by a shifted quantum circuit agrees with
  running the unshifted circuit on the prepared word.

## References

Original formalization infrastructure extending `CoherentUncompute`.
-/

public section

namespace Cslib.Quantum

open Cslib.Quantum.GateCode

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

end Cslib.Quantum

end
