/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedFrameStep
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentRowSpec

/-!
# The child test and the pop bounds of the capped descent

The child test and the pop bounds of the capped descent are row procedures: each runs inside the
frame of the row of the held node (`withFrameBody`) and computes its value from the stored data
of that frame. This file gives these values from stored data (`childCodeData`, `popOkData`), shows
that they agree with the capped descent, and proves that the two procedures meet their
specifications (`childSpec`, `popOkSpec`). The frame and clearing procedures enter through one
contract (`FrameCall`), and the procedure that computes the value from the frame enters as a
procedure with a contract.

## Main definitions

* `childCodeData`: the child code of a line from the stored data of a row.
* `popOkData`: the pop bounds of a row from its stored budget.
* `FrameCall`: the contract of the frame and clearing procedures at a legal state.
* `FrameOrigin`: the registers of a frame come from a legal state of the layout.

## Main results

* `childCodeData_ofTask`: the child code from stored data is the child code of the line.
* `popOk_eq_popOkData`: the pop bounds of the capped descent from stored data.
* `frameValue_triple`: a value of the frame of the row of the held node, inside its frame.
* `capChild_holdsAt`: the child test meets its specification.
* `capPopOk_holdsAt`: the pop bounds meet their specification.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open NormalizedMoments

variable {P : ℕ} [Fact P.Prime] (p : EstimatorParams) (N M₀ : ℕ)

/-! ### The child test from stored data -/

/-- **The child code of a line from stored data**: the value of `childCode` of the line of the
term `e` of the group with code `ℓ` of a row with the task `τ` and the budget `M`, from the
stored test of the descriptor (`Desc.admissibleData`), its kind, and the bound of the first group
of the child row at the budget of the descriptor. -/
noncomputable def childCodeData (τ : RowTaskData concreteParams.m) (M ℓ e : ℕ) : ℕ :=
  let d := dyadicSlack (groups M) (groups M - 1 - ℓ)
  let D := Desc.ofNat concreteParams.m N d e
  let tb := D.budget τ.frame.a M d
  let port (q : ℕ) : ℕ :=
    if q < compatibleCapacity concreteParams.K (groups tb) (groups tb - 1 - 0) then q + 2 else 0
  if ℓ < groups M ∧ M ≤ M₀ ∧ D.admissibleData p τ M d = true then
    match D.kind with
    | .exact => if D.right % N = 0 ∧ tb ≠ 0 then 1 else 0
    | .product => if (τ.kind.leftFactor concreteParams.k).isSome then port (D.right % N) else 0
    | .copy _ _ => if D.right % N = 0 then port (D.left % N) else 0
    | .prep => if τ.kind.masked τ.prep then
        (if D.right % N = 0 then (if τ.kind.isCorrection then 1 else port (D.left % N)) else 0)
      else 0
    | .direct => if D.right % N = 0 then port (D.left % N) else 0
    | .neg => if D.right % N = 0 then 1 else 0
  else 0

variable {read : DescriptorRead concreteParams.m} {ζBits ηBits c margin : ℕ} {base : Move ℕ}
  {low : RowCallData concreteParams.m → Move ℕ} {tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

/-- **The child code from stored data** is the child code of the line of the capped descent. -/
theorem childCodeData_ofTask (r : DescentRow P) (ℓ e : ℕ) :
    childCodeData p N M₀ (.ofTask r.task) r.budget ℓ e =
      (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).childCode
        (descentLine p N base low M₀ r ℓ e) := by
  unfold childCodeData descentLine DescentRow.slack DescentRow.group
  dsimp only
  simp only [Desc.admissibleData_ofTask]
  by_cases h : ℓ < groups r.budget ∧ r.budget ≤ M₀ ∧
    (Desc.ofNat concreteParams.m N (dyadicSlack (groups r.budget) (groups r.budget - 1 - ℓ))
      e).Admissible p r.task r.budget (dyadicSlack (groups r.budget) (groups r.budget - 1 - ℓ))
  swap
  · rw [ite_eq_right h, ite_eq_right h]
    rfl
  rw [ite_eq_left h, ite_eq_left h]
  cases hk : (Desc.ofNat concreteParams.m N (dyadicSlack (groups r.budget)
    (groups r.budget - 1 - ℓ)) e).kind <;>
    dsimp only
  case product =>
    simp only [RowTask.leftKind, RowTaskData.ofTask]
    split_ifs with hl
    · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp hl
      simp only [hκ, Option.map_some]
      split_ifs <;> simp_all [childCode, capDescent, cappedDescent, DescentRow.cap,
        DescentRow.group, RowFrameData.ofFrame]
    · simp only [Option.not_isSome_iff_eq_none.mp hl, Option.map_none]
      rfl
  all_goals split_ifs <;> simp_all [childCode, capDescent, cappedDescent, DescentRow.cap,
    DescentRow.group, enterLine, lowLine, copyLine, RowTaskData.ofTask, RowFrameData.ofFrame,
    RowTask.preparation, RowTask.masked, RowTask.direct, RowTask.negative, RowKind.isCorrection]

/-! ### The pop bounds from stored data -/

variable (tokens) in
/-- **The pop bounds from stored data**: the value of `popOk` at a row of budget `M`, for the group
code `ℓ` and the digits `n`. -/
noncomputable def popOkData (M ℓ n : ℕ) : Bool :=
  decide (ℓ < groups M ∧ n ≤ Nat.pair (descCount concreteParams.m p.walk N
    (dyadicSlack (groups M) (groups M - 1 - ℓ))) tokens + 1)

/-- **The pop bounds from stored data** are the pop bounds of the capped descent at a row of the
records. -/
theorem popOk_eq_popOkData {root r : DescentRow P} {rs : List Record}
    (h : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).row root rs =
      some r) (ℓ n : ℕ) :
    (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).popOk root rs ℓ n =
      popOkData p N tokens r.budget ℓ n := by
  simp only [popOk, h, Option.map_some, Option.getD_some]
  rfl

/-! ### A value of the frame of the row of the held node -/

section Frame

variable (Q : WithCalls) (w : List Bool) (W G s : ℕ) (S : Spec)
  (D : PositionDescent (DescentRow P) ℕ) (root : DescentRow P) (Lb : ℕ → Prop)
  (Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop) (node B : ℕ) (A : RowArgIdx) (Y : RowCallIdx) in
/-- **The contract of the frame procedures**: at a legal state `(x, k)` in the layout `Rb` with the
values of the global registers themselves, the row of the records of `k` exists, the frame
procedure `fr` leads to registers `g₁` that hold its frame (`FrameAt`) with the cursor `x`, and the
clearing procedure `cl` leads from `g₁` back to the registers of the call, within the budgets
`m₁`, `m₃`. -/
def FrameCall (fr cl m₁ m₃ : ℕ) : Prop :=
  ∀ g x k, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) →
    ∃ c g₁, D.row root k.records = some c ∧ FrameAt A Y c g₁ ∧ Y.curAt g₁ = x ∧
      S.Call Q w W G fr g [] m₁ (fun g' v => g' = g₁ ∧ v < 2 ^ s) ∧
      S.Call Q w W G cl g₁ [] m₃ (fun g' v => g' = g ∧ v < 2 ^ s)

variable (Q : WithCalls) (w : List Bool) (W G s : ℕ) (S : Spec)
  (D : PositionDescent (DescentRow P) ℕ) (root : DescentRow P) (Lb : ℕ → Prop)
  (Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop) (node B : ℕ) (A : RowArgIdx) (Y : RowCallIdx) in
/-- **The origin of the registers `g₁` of a frame**: they hold the frame of the row of the records
of a legal state `(x, k)` in the layout `Rb`, with the cursor `x`, as the frame procedure `fr`
writes it from the registers `g` of that state, and the clearing procedure `cl` leads back to `g`
(as `FrameCall` gives them). A procedure inside the frame can so leave the frame and run in the
layout. -/
def FrameOrigin (fr cl m₁ m₃ : ℕ) (g₁ : List ℕ) : Prop :=
  ∃ g x k c, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) ∧ D.Legal root Lb (x, k) ∧
    D.row root k.records = some c ∧ FrameAt A Y c g₁ ∧ Y.curAt g₁ = x ∧
    S.Call Q w W G fr g [] m₁ (fun g' v => g' = g₁ ∧ v < 2 ^ s) ∧
    S.Call Q w W G cl g₁ [] m₃ (fun g' v => g' = g ∧ v < 2 ^ s)

variable {Q : WithCalls} {w : List Bool} {W G s n : ℕ} {S : Spec}
  {D : PositionDescent (DescentRow P) ℕ} {root : DescentRow P} {Lb : ℕ → Prop}
  {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {node B : ℕ} {A : RowArgIdx} {Y : RowCallIdx}

omit [Fact P.Prime] in
/-- **The registers of a legal state fit** the global width, by the run of the frame procedure of
`FrameCall` from them. -/
theorem FrameCall.width_le {fr cl m₁ m₃ : ℕ}
    (hF : FrameCall Q w W G s S D root Lb Rb node B A Y fr cl m₁ m₃) {g : List ℕ} {x : ℕ}
    {k : Node} (hR : EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k))
    (hz : D.Legal root Lb (x, k)) : width g ≤ G := by
  obtain ⟨_, _, -, -, -, hfr, -⟩ := hF g x k hR hz
  exact hfr.width_le.1

omit [Fact P.Prime] in
/-- **A value of the frame of the row of the held node**: inside its frame (`withFrameBody`), a
procedure `d` on two arguments that keeps the registers and answers a value `V x c a b` of the
cursor `x` and the row `c` whose frame they hold, from registers of that origin
(`FrameOrigin`), leaves the registers of the call and answers `V x c a b` for the cursor and the
row of the records of the held node. -/
theorem frameValue_triple {fr d cl m₁ m₂ m₃ : ℕ} {V : ℕ → DescentRow P → ℕ → ℕ → ℕ}
    (hF : FrameCall Q w W G s S D root Lb Rb node B A Y fr cl m₁ m₃)
    (hd : ∀ c g₁ a b, FrameAt A Y c g₁ →
      FrameOrigin Q w W G s S D root Lb Rb node B A Y fr cl m₁ m₃ g₁ → width g₁ ≤ G →
      a < 2 ^ s → b < 2 ^ s →
      S.Call Q w W G d g₁ [a, b] m₂ fun g' v => g' = g₁ ∧ v = V (Y.curAt g₁) c a b ∧ v < 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W) (hn : 4 * (2 * s + 1) + 1 + max m₁ (max m₂ m₃) ≤ n)
    {g : List ℕ} {x : ℕ} {k : Node} (hR : EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k))
    (hz : D.Legal root Lb (x, k)) {a b : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ s) :
    Q.Triple w W G n (· = (g, [a, b])) (withFrameBody fr d cl 2 [.reg 0, .reg 1]) fun y =>
      ∃ c, D.row root k.records = some c ∧ y.1 = g ∧ y.2.getD 0 0 = V x c a b := by
  obtain ⟨c, g₁, hrow, hfa, hx, hfr, hcl⟩ := hF g x k hR hz
  refine withFrameBody_triple (post := fun g' v => ∃ c, D.row root k.records = some c ∧ g' = g ∧
      v = V x c a b) hW (by omega) ⟨by simp, by simp [ha, hb]⟩ hn (fun v => ?_) hfr
    (hd c g₁ a b hfa ⟨g, x, k, c, hR, hz, hrow, hfa, hx, hfr, hcl⟩ hfr.width_le.2 ha hb)
    fun g₂ v ⟨h₂, hv, hv'⟩ => ?_
  · simp only [List.map_cons, List.map_nil]
    rw [Expr.eval, Expr.eval, getD_write_ne (by omega), getD_write_ne (by omega)]
    rfl
  subst h₂
  exact ⟨hv', hcl.imp fun g₃ v' h => ⟨h.2, c, hrow, h.1, hx ▸ hv⟩⟩

end Frame

/-! ### The child test and the pop bounds -/

section Tests

variable {Q : WithCalls} {w : List Bool} {W G s : ℕ} {S : Spec} {root : DescentRow P}
  {Lb : ℕ → Prop} {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {node B : ℕ} {A : RowArgIdx}
  {Y : RowCallIdx} {fr d cl m₁ m₂ m₃ q : ℕ} {nRow : List Record → ℕ → ℕ}

/-- **The child test of the capped descent meets its specification**, run inside the frame of the
row of the held node (`withFrameBody`) by a procedure `d` that computes the child code from the
stored data of the frame (`childCodeData`), on the code and the term of a legal chosen node. -/
theorem capChild_holdsAt (hB : 7 ≤ B)
    (hF : FrameCall Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B A Y fr cl m₁ m₃)
    (hd : ∀ (r : DescentRow P) g₁ a b, FrameAt A Y r g₁ → width g₁ ≤ G →
      a < 2 ^ s → b < 2 ^ s → S.Call Q w W G d g₁ [a, b] m₂ fun g' v =>
        g' = g₁ ∧ v = childCodeData p N M₀ (.ofTask r.task) r.budget a b ∧ v < 2 ^ s)
    (hsm : ∀ x rs ℓ e, (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K).Legal root Lb (x, .chosen rs ℓ e) → ℓ < 2 ^ s ∧ e < 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W) (hn : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + max m₁ (max m₂ m₃) ≤ nRow rs ℓ)
    (hq : Q.body q = withFrameBody fr d cl 2 [.reg 0, .reg 1]) (g args : List ℕ) :
    ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).childSpec root Lb Rb
      node B nRow).HoldsAt Q w W G q g args := by
  rintro ⟨x, k, hR, hz, rs, ℓ, e, rfl, rfl⟩
  obtain ⟨hℓ, he⟩ := hsm x rs ℓ e hz
  simp only [childSpec, rowSpec, heldNode_eq hB hR.2, hq]
  refine (frameValue_triple (V := fun _ r a b => childCodeData p N M₀ (.ofTask r.task)
      r.budget a b) hF (fun r g₁ a b h _ => hd r g₁ a b h) hW (hn rs ℓ) hR hz hℓ
      he).conseq (fun _ h => h)
    fun y ⟨r, hrow, hy, hv⟩ => ?_
  rintro x' k' hR' - - rs' ℓ' e' rfl
  obtain ⟨rfl, rfl, rfl⟩ : rs' = rs ∧ ℓ' = ℓ ∧ e' = e := by
    simpa using pk_injective hB (hR'.2.symm.trans hR.2)
  simp only [Node.records] at hrow
  simp only [lineAt, hrow, Option.bind_some]
  exact ⟨hy, hv.trans (childCodeData_ofTask p N M₀ r _ _)⟩

/-- **The pop bounds of the capped descent meet their specification**, run inside the frame of
the row of the held node (`withFrameBody`) by a procedure `d` that computes the bounds from the
stored budget of the frame (`popOkData`), on a group code and a count that fit the registers. -/
theorem capPopOk_holdsAt (hB : 7 ≤ B)
    (hF : FrameCall Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B A Y fr cl m₁ m₃)
    (hd : ∀ (r : DescentRow P) g₁ a b, FrameAt A Y r g₁ → width g₁ ≤ G →
      a < 2 ^ s → b < 2 ^ s → S.Call Q w W G d g₁ [a, b] m₂ fun g' v =>
        g' = g₁ ∧ v = (popOkData p N tokens r.budget a b).toNat ∧ v < 2 ^ s)
    (hsm : ∀ g ℓ m, ((capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K).popOkSpec root Lb Rb node B nRow).pre q g [ℓ, m] → ℓ < 2 ^ s ∧ m < 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W) (hn : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + max m₁ (max m₂ m₃) ≤ nRow rs ℓ)
    (hq : Q.body q = withFrameBody fr d cl 2 [.reg 0, .reg 1]) (g args : List ℕ) :
    ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).popOkSpec root Lb Rb
      node B nRow).HoldsAt Q w W G q g args := by
  intro hpre
  obtain ⟨x, k, hR, hz, rs, ℓ, m, -, rfl⟩ := id hpre
  obtain ⟨hℓ, hm⟩ := hsm g ℓ m hpre
  simp only [popOkSpec, rowSpec, heldNode_eq hB hR.2, hq, List.getD_cons_zero]
  refine (frameValue_triple (V := fun _ r a b => (popOkData p N tokens r.budget a b).toNat) hF
      (fun r g₁ a b h _ => hd r g₁ a b h) hW (hn _ ℓ) hR hz hℓ
      hm).conseq (fun _ h => h)
    fun y ⟨r, hrow, hy, hv⟩ => ?_
  rintro x' k' hR' - - ℓ' m' h
  obtain ⟨rfl, rfl⟩ : ℓ = ℓ' ∧ m = m' := by simpa using h
  obtain rfl := pk_injective hB (hR'.2.symm.trans hR.2)
  exact ⟨hy, hv.trans (by rw [popOk_eq_popOkData p N M₀ hrow])⟩

end Tests

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
