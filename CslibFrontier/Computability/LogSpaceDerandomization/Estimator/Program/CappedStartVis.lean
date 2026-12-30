/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRepCall
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedStartFrame

/-!
# The start test of the capped descent in the layout of the assembly

The start test runs inside the frame of its root (`capAdmits_holdsAt`), from the contract of the
procedures of that frame (`RootFrameCall`) and a call of the start test procedure on the
registers with the frame (`frameStart_call`). This file gives the call in the layout of the
assembly (`visFit`). The frame registers are scratch registers of the layout, so they hold `0` and
writing the frame of the root keeps the registers small, and with the frame written the registers
store the call of the root (`call_writes_frame`).

## Main results

* `CapGeometry.frameStart`: the start test procedure in the frame of the root answers the start
  test in `visFit`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams NormalizedMoments

variable {P : ℕ} {Lg cur node ctx v vis vb Bv n₀ b V s G W B R : ℕ}
  {A : RowArgIdx} {Y : RowCallIdx} {root : DescentRow P} {g : List ℕ} {x : ℕ}

/-- The frame registers, as scratch registers of `visFit`, hold `0`. -/
private theorem frame_zero
    (hFR : ∀ j ∈ frameRegs A Y, j < Lg ∧ capZ cur node ctx (visKept vis vb) j)
    (h : visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x) :
    ∀ j ∈ frameRegs A Y, j < g.length ∧ g.getD j 0 = 0 := by
  obtain ⟨⟨_, _, _, hC⟩, _⟩ := h
  exact fun j hj => ⟨hC.1.1 ▸ (hFR j hj).1, hC.1.2.2 j (hFR j hj).2⟩

/-- The registers of `visFit` at a small cursor, with the frame of the root written, are small. -/
private theorem frame_small (hG : CapGeometry Lg cur node ctx v vis vb Bv n₀ b V s G W B)
    (hFR : ∀ j ∈ frameRegs A Y, j < Lg ∧ capZ cur node ctx (visKept vis vb) j)
    (hfs : ∀ u ∈ frameList root, u < 2 ^ s)
    (h : visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x) (hx : x < 2 ^ s) :
    Small Lg s (writes g ((frameRegs A Y).zip (frameList root))) := by
  have hs := hG.visFit_small h hx
  have hz := frame_zero hFR h
  exact ⟨by rw [length_writes fun q hq => (hz q.1 (List.of_mem_zip hq).1).1]; exact hs.1,
    forall_mem_writes (Nat.two_pow_pos s) hs.2 fun q hq => hfs q.2 (List.of_mem_zip hq).2⟩

open Classical in
/-- **The start test in the frame of the root in the layout of the assembly**: let the procedure
`d` have the body `startTestBody` and, under `sel`, the specification of the start test of
`expDescent root` in `visFit` with the frame of `root` written (`framedLayout`). Let the source
test answer on those registers (`hsrc`) and the registers that the start test reads satisfy `Ok`
(`hOk`), with the frame registers scratch registers of the layout, distinct and apart from the
port register, the place and port registers in the layout, the cursor of the row call in the
cursor register, `root` with `SymOk`, the numbers of its frame small, and the legal cursors below
`2 ^ n₀` and `P`. Then at a state of `visFit`, the call of `d` on a port `i < K` keeps the
registers with the frame and answers the start test of `root`. -/
theorem CapGeometry.frameStart [Fact P.Prime] {read : DescriptorRead concreteParams.m}
    {p : EstimatorParams} {N ζBits ηBits c margin precision K : ℕ} {base : Move ℕ}
    {low : RowCallData concreteParams.m → Move ℕ} {M₀ tokens : ℕ} {Lb : ℕ → Prop}
    {Q : WithCalls} {w : List Bool} {m d src de dr pl : ℕ} {Ok : List ℕ → Prop}
    {J D α c₀ nX : ℕ} {sel : ℕ → Spec}
    (hG : CapGeometry Lg cur node ctx v vis vb Bv n₀ b V s G W B)
    (hS : sel d = (expDescent (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
      (ηBits := ηBits) (c := c) (margin := margin) (precision := precision) (K := K) (base := base)
      (low := low) (M₀ := M₀) (tokens := tokens) root).admitsSpec Lb
        (framedLayout (fun _ => visFit Lg cur node ctx v vis vb Bv n₀ b V R s)
          ((frameRegs A Y).zip (frameList root))) G m)
    (hbody : Q.body d = startTestBody src de dr pl A.port
      (min N (compatibleCapacity concreteParams.K 1 0)) precision (c + 4 + margin + 3))
    (he : EntryOperandProc P Q w W G pl de Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hr : FinalRankProc P Q w W G pl dr Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hD : 2 ≤ D) (hKJ : precision + 1 ≤ J) (hpp : pl ≠ A.port) (hs : precision + 5 ≤ s)
    (hK : K ≤ 2 ^ s)
    (hsrc : ∀ {g x}, visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x → Lb x →
      width (writes g ((frameRegs A Y).zip (frameList root))) ≤ G →
      Q.Triple w W G nX (· = (writes g ((frameRegs A Y).zip (frameList root)), []))
        (Q.body src) fun z => z.1 = writes g ((frameRegs A Y).zip (frameList root)) ∧
          z.2.getD 0 0 = (decide (root.task.frame.X (copyBase P concreteParams) root.env
            (x : ZMod P))).toNat)
    (hOk : ∀ {g x i}, visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x → Lb x → i < K →
      Ok (write (writes g ((frameRegs A Y).zip (frameList root))) A.port i))
    (hFR : ∀ j ∈ frameRegs A Y, j < Lg ∧ capZ cur node ctx (visKept vis vb) j)
    (hnd : (frameRegs A Y).Nodup) (hpF : A.port ∉ frameRegs A Y) (hpl : pl < Lg)
    (hpL : A.port < Lg) (hYc : Y.cur = cur) (hpc : A.port ≠ cur) (hsym : SymOk root.task)
    (hfs : ∀ u ∈ frameList root, u < 2 ^ s) (hLb : ∀ {y}, Lb y → y < 2 ^ n₀)
    (hLP : ∀ {y}, Lb y → y < P) (hnX : 7 * (2 * s + 1) + 1 + nX ≤ m)
    (hnS : D * (precision + 1) + (α * root.budget + c₀) + 5 * (2 * s + 1) + 13 ≤ m) :
    ∀ g x i, visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x → Lb x → i < K → width g ≤ G →
      (Spec.pick sel).Call Q w W G d (writes g ((frameRegs A Y).zip (frameList root))) [i] m
        fun g' u => g' = writes g ((frameRegs A Y).zip (frameList root)) ∧
          u = (capAdmits read p N ζBits ηBits c margin precision root x i).toNat ∧ u < 2 ^ s := by
  have hxs : ∀ {y}, Lb y → y < 2 ^ s := fun hy =>
    (hLb hy).trans_le (Nat.pow_le_pow_right two_pos hG.n₀_le)
  have hnF : ∀ {j}, j ∉ frameRegs A Y → j ∉ ((frameRegs A Y).zip (frameList root)).map Prod.fst :=
    fun hj h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      exact hj (List.of_mem_zip hq).1
  intro g x i h hx hi _
  refine frameStart_call hS hbody he hr hD hKJ hpp hs hG.W_le hK hsrc
    (fun {g' x' i'} h' hx' hi' _ => ?_) (fun h' => frame_zero hFR h') visFit_unique hnX hnS h hx
    hi ((frame_small hG hFR hfs h (hxs hx)).width_le.trans hG.width_le)
  have hs₁ := frame_small hG hFR hfs h' (hxs hx')
  obtain ⟨⟨_, _, _, hC⟩, _⟩ := id h'
  have hlen : (writes g' ((frameRegs A Y).zip (frameList root))).length = Lg :=
    hC.1.1 ▸ length_writes fun q hq => (frame_zero hFR h' q.1 (List.of_mem_zip hq).1).1
  have hcF : cur ∉ frameRegs A Y := fun hc => (hFR cur hc).2.1 rfl
  refine ⟨hlen ▸ hpl, hlen ▸ hpL, hs₁.getD_lt pl, hs₁.getD_lt A.port, hOk h' hx' hi', ?_, ?_,
    (hs₁.write (hlen ▸ hpL) (hi'.trans_le hK)).width_le.trans hG.width_le⟩
  · rw [← writes_write_comm (hnF hpF), call_writes_frame hsym hnd hpF, getD_write_self]
  · rw [RowCallIdx.curAt, hYc, getD_write_ne (Ne.symm hpc), getD_writes_of_not_mem (hnF hcF),
      hC.1.2.1, ZMod.val_cast_of_lt (hLP hx')]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
