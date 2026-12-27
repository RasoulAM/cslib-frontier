/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedFrameBody
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedStartTest

/-!
# The start test of the capped descent inside the frame of its root

The start test procedure (`startTestBody`) reads the call of the root row from the registers of a
row call. The layout of the tour keeps those registers at `0`, so the start test runs inside the
frame of the root row, like the other row procedures (`withFrameBody`): a procedure writes the
frame of the root to the frame registers, the start test runs there, and the clearing procedure
writes `0` back.

## Main definitions

* `framedLayout`: the registers of a state of a layout with a frame written to them.
* `RootFrameCall`: the contract of the procedures that write and clear the frame of the root at
  the states of the layout.

## Main results

* `frameStart_call`: a call of the start test procedure in the frame of the root, from the facts
  of `expAdmits_holdsAt` on the framed registers.
* `capAdmits_holdsAt`: the start test inside the frame of the root meets the specification of
  the start test (`admitsSpec`) in the layout.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams NormalizedMoments

/-! ### The frame of the root at the states of the layout -/

variable {σ : Type}

/-- **The registers of a state of the layout `Rb` with the writes `F`**: the registers `g₁` are
the writes `F` to registers `g` of the state `x` in `Rb`, with the values of `g` themselves. -/
def framedLayout (Rb : (ℕ → ℕ) → List ℕ → σ → Prop) (F : List (ℕ × ℕ)) (_ : ℕ → ℕ)
    (g₁ : List ℕ) (x : σ) : Prop :=
  ∃ g, Rb (g.getD · 0) g x ∧ g₁ = writes g F

variable (Q : WithCalls) (w : List Bool) (W G s : ℕ) (S : Spec) (Lb : σ → Prop)
  (Rb : (ℕ → ℕ) → List ℕ → σ → Prop) (F : List (ℕ × ℕ)) in
/-- **The contract of the procedures of the frame of the root**: at a state `x` of the layout
`Rb` with the values of the global registers themselves, the procedure `fr` leads to the
registers with the writes `F`, and the clearing procedure `cl` leads back, within the budgets
`m₁`, `m₃`. -/
def RootFrameCall (fr cl m₁ m₃ : ℕ) : Prop :=
  ∀ g x, Rb (g.getD · 0) g x → Lb x → width g ≤ G →
    S.Call Q w W G fr g [] m₁ (fun g' v => g' = writes g F ∧ v < 2 ^ s) ∧
    S.Call Q w W G cl (writes g F) [] m₃ (fun g' v => g' = g ∧ v < 2 ^ s)

/-! ### The start test in the frame of the root -/

variable {P : ℕ} [Fact P.Prime]

open Classical in
/-- **A call of the start test procedure in the frame of the root**: let the procedure `d` have
the body `startTestBody` and, under the selection `sel`, the specification of the start test of
`expDescent root` in the layout `Rb` with the writes `F` (`framedLayout`). Let the facts of
`expAdmits_holdsAt` hold on the registers with the writes `F` (`hsrc`, `hlay`), and let the
registers of `F` be `0` at the states of `Rb` (`hz`), which determine the state (`huniq`). Then at
a state `x` of `Rb`, the call of `d` on a port `i < K` keeps the registers with the writes `F` and
answers the start test of `root` at `x` and `i`. -/
theorem frameStart_call {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
    {N ζBits ηBits c margin precision K : ℕ} {base : Move ℕ}
    {low : RowCallData concreteParams.m → Move ℕ} {M₀ tokens : ℕ} {root : DescentRow P}
    {Lb : ℕ → Prop} {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {Q : WithCalls} {w : List Bool}
    {W G m d src de dr pl : ℕ} {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx}
    {J D α c₀ s nX : ℕ} {FR vals : List ℕ} {sel : ℕ → Spec}
    (hS : sel d = (expDescent (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
      (ηBits := ηBits) (c := c) (margin := margin) (precision := precision) (K := K) (base := base)
      (low := low) (M₀ := M₀) (tokens := tokens) root).admitsSpec Lb
        (framedLayout Rb (FR.zip vals)) G m)
    (hbody : Q.body d = startTestBody src de dr pl A.port
      (min N (compatibleCapacity concreteParams.K 1 0)) precision (c + 4 + margin + 3))
    (he : EntryOperandProc P Q w W G pl de Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hr : FinalRankProc P Q w W G pl dr Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hD : 2 ≤ D) (hKJ : precision + 1 ≤ J) (hpp : pl ≠ A.port) (hs : precision + 5 ≤ s)
    (hW : 9 * (2 * s + 1) ≤ W) (hK : K ≤ 2 ^ s)
    (hsrc : ∀ {g x}, Rb (g.getD · 0) g x → Lb x → width (writes g (FR.zip vals)) ≤ G →
      Q.Triple w W G nX (· = (writes g (FR.zip vals), [])) (Q.body src) fun z =>
        z.1 = writes g (FR.zip vals) ∧
          z.2.getD 0 0 = (decide (root.task.frame.X (copyBase P concreteParams) root.env
            (x : ZMod P))).toNat)
    (hlay : ∀ {g x i}, Rb (g.getD · 0) g x → Lb x → i < K →
      width (writes g (FR.zip vals)) ≤ G →
      let g₁ := writes g (FR.zip vals)
      pl < g₁.length ∧ A.port < g₁.length ∧ g₁.getD pl 0 < 2 ^ s ∧ g₁.getD A.port 0 < 2 ^ s ∧
        Ok (write g₁ A.port i) ∧ A.call concreteParams.m Y (write g₁ A.port i) = root.call i ∧
        Y.curAt (write g₁ A.port i) = (x : ZMod P).val ∧ width (write g₁ A.port i) ≤ G)
    (hz : ∀ {g x}, Rb (g.getD · 0) g x → ∀ j ∈ FR, j < g.length ∧ g.getD j 0 = 0)
    (huniq : ∀ {g x x'}, Rb (g.getD · 0) g x → Rb (g.getD · 0) g x' → x = x')
    (hnX : 7 * (2 * s + 1) + 1 + nX ≤ m)
    (hnS : D * (precision + 1) + (α * root.budget + c₀) + 5 * (2 * s + 1) + 13 ≤ m)
    {g : List ℕ} {x i : ℕ} (hRb : Rb (g.getD · 0) g x) (hLb : Lb x) (hi : i < K)
    (hg₁ : width (writes g (FR.zip vals)) ≤ G) :
    (Spec.pick sel).Call Q w W G d (writes g (FR.zip vals)) [i] m fun g' v =>
      g' = writes g (FR.zip vals) ∧ v = (capAdmits read p N ζBits ηBits c margin precision root x
        i).toNat ∧ v < 2 ^ s := by
  have hF : ∀ {f g₁ x}, framedLayout Rb (FR.zip vals) f g₁ x → ∃ g, Rb (g.getD · 0) g x ∧
      g₁ = writes g (FR.zip vals) := id
  have hpre : (sel d).pre d (writes g (FR.zip vals)) [i] := by
    rw [hS]
    exact ⟨x, i, rfl, ⟨g, hRb, rfl⟩, hLb, hi, hg₁⟩
  have hu : ∀ {g₁ x x'}, framedLayout Rb (FR.zip vals) (g₁.getD · 0) g₁ x →
      framedLayout Rb (FR.zip vals) (g₁.getD · 0) g₁ x' → x = x' := fun h h' => by
    obtain ⟨g₀, hR₀, rfl⟩ := hF h
    obtain ⟨g₀', hR₀', e⟩ := hF h'
    obtain rfl : g₀ = g₀' := by
      rw [← writes_frame_clear (vals := vals) (hz hR₀), e, writes_frame_clear (hz hR₀')]
    exact huniq hR₀ hR₀'
  rw [Spec.pick_call]
  refine ⟨hS ▸ expAdmits_holdsAt root hbody he hr hD hKJ hpp hs hW hK
    (fun h hLb' hg' => by obtain ⟨g, hRb', rfl⟩ := hF h; exact hsrc hRb' hLb' hg')
    (fun h hLb' hi' hg' => by obtain ⟨g, hRb', rfl⟩ := hF h; exact hlay hRb' hLb' hi' hg')
    hu hnX hnS _ _, hpre, by rw [hS]; exact le_rfl, fun g' v hp => ?_⟩
  rw [hS] at hp
  obtain ⟨rfl, rfl⟩ := hp x ⟨g, hRb, rfl⟩
  exact ⟨rfl, rfl, (Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow (by omega))⟩

/-- **The start test inside the frame of the root meets its specification**: let the procedure
`q` run the procedure `d` on its port inside the frame (`withFrameBody` with the procedures `fr`
and `cl` of `RootFrameCall`), and let `d` answer the start test `D.admits` at every state of the
layout from the registers with the frame. Then `q` meets `admitsSpec` in the layout `Rb`, if the
layout determines the state and the ports fit the word size. -/
theorem capAdmits_holdsAt {ρ : Type} {D : PositionDescent ρ σ} {Q : WithCalls} {w : List Bool}
    {W G s n : ℕ} {S : Spec} {Lb : σ → Prop} {Rb : (ℕ → ℕ) → List ℕ → σ → Prop}
    {F : List (ℕ × ℕ)} {fr d cl m₁ m₂ m₃ q : ℕ}
    (hF : RootFrameCall Q w W G s S Lb Rb F fr cl m₁ m₃)
    (hd : ∀ g x i, Rb (g.getD · 0) g x → Lb x → i < D.ports → width g ≤ G →
      S.Call Q w W G d (writes g F) [i] m₂ fun g' v =>
        g' = writes g F ∧ v = (D.admits x i).toNat ∧ v < 2 ^ s)
    (huniq : ∀ {g x x'}, Rb (g.getD · 0) g x → Rb (g.getD · 0) g x' → x = x')
    (hK : D.ports ≤ 2 ^ s) (hW : 3 * (2 * s + 1) ≤ W)
    (hn : 3 * (2 * s + 1) + 1 + max m₁ (max m₂ m₃) ≤ n)
    (hq : Q.body q = withFrameBody fr d cl 1 [.reg 0]) (g args : List ℕ) :
    (D.admitsSpec Lb Rb G n).HoldsAt Q w W G q g args := by
  rintro ⟨x, i, rfl, hRb, hLb, hi, hg⟩
  obtain ⟨hfr, hcl⟩ := hF g x hRb hLb hg
  simp only [admitsSpec, hq]
  refine (withFrameBody_triple (post := fun g' v => g' = g ∧ v = (D.admits x i).toNat) hW
      (by omega) ⟨by simp, by simpa using hi.trans_le hK⟩ hn (fun v => ?_) hfr
      (hd g x i hRb hLb hi hg) fun g₂ v ⟨h₂, hv, hv'⟩ => ?_).conseq (fun _ h => h)
    fun y ⟨h₁, h₂⟩ x' hRb' => ⟨h₁, ?_⟩
  · simp only [List.map_cons, List.map_nil]
    rw [Expr.eval, getD_write_ne (by omega)]
    rfl
  · subst h₂
    exact ⟨hv', hcl.imp fun g₃ v' h => ⟨h.2, h.1, hv⟩⟩
  · rw [h₂, List.getD_cons_zero, huniq hRb' hRb]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
