/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRowTests
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean

/-!
# The route and the inverse route of the capped descent

The procedures of the route and of the inverse route of the capped descent (`capDescent`) run
inside the frame of the row of the held node. The route is answered by a route-value procedure,
whose contract is `RouteCall`. The inverse route counts the kept candidates below the candidate
named by its step code (over the keep contract `KeepCall`) and then checks the count with the
route-value procedure.

## Main definitions

* `keepCount`: the number of kept candidates below a bound in one group of a row.
* `routeBackValue`: the count followed by the route check, the value of the inverse route.
* `KeepCall`, `RouteCall`: the contracts of the keep test and of the route value in a frame.
* `routeBackBody`: the counter-program body of the inverse route.

## Main results

* `routeBackValue_eq`: `routeBackValue` is the encoded `routeBackAt` of the capped descent.
* `routeBackBody_triple`: `routeBackBody` computes `routeBackValue`.
* `capRoute_holdsAt`, `capRouteBack_holdsAt`: the route and the inverse route of the capped
  descent meet `routeSpec` and `routeBackSpec`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open NormalizedMoments Finset

variable {P : ℕ} [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (base : Move ℕ) (low : RowCallData concreteParams.m → Move ℕ)
  (M₀ tokens : ℕ) (admits : ℕ → ℕ → Bool) (K : ℕ)

/-! ### The inverse route from the retention bits -/

/-- The candidate of the group with code `ℓ` at the budget `M` that the code `code` of an old entry
(odd) or a term (even) names: `CandidateRow.unroute` of the decoded code. -/
noncomputable def routeCand (M ℓ code : ℕ) : ℕ :=
  if code % 2 = 1 then (code - 1) / 2
  else CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ) +
    (code - 2) / 2

omit [Fact P.Prime] in
/-- The candidate named by the code of a route step is the candidate of that step. -/
theorem routeCand_routeCode (r : DescentRow P) (ℓ : ℕ) (s : ℕ ⊕ ℕ) :
    routeCand r.budget ℓ (routeCode (some s)) = CandidateRow.unroute r.cap (r.group ℓ) s := by
  cases s with
  | inl o =>
    rw [routeCand, show routeCode (some (.inl o)) = 2 * o + 1 from rfl]
    simp only [show (2 * o + 1) % 2 = 1 by omega, ↓reduceIte, CandidateRow.unroute]
    omega
  | inr e =>
    rw [routeCand, show routeCode (some (.inr e)) = 2 * e + 2 from rfl]
    simp only [show ¬(2 * e + 2) % 2 = 1 by omega, ↓reduceIte, CandidateRow.unroute,
      DescentRow.cap, DescentRow.group]
    omega

/-- The code of a route step determines the step. -/
private theorem routeCode_injective : Function.Injective routeCode := by
  rintro (_ | _ | _) (_ | _ | _) h <;>
    simp only [routeCode, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;>
    omega

/-- **The number of kept candidates** below `u` of the group with code `ℓ` of the row `r` at the
cursor `x`. -/
noncomputable def keepCount (x : ℕ) (r : DescentRow P) (ℓ u : ℕ) : ℕ :=
  #{c' ∈ range u | (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).keep
    (r.group ℓ) c' = true}

/-- **The value of the inverse route** on the code `code` of a step of the group with code `ℓ` of
the row `r` at the cursor `x`: the number `o` of kept candidates before the named one, plus one, if
the route takes `o` to that step and `o` is an ordinal of the group; `0` otherwise. -/
noncomputable def routeBackValue (x : ℕ) (r : DescentRow P) (ℓ code : ℕ) : ℕ :=
  let o := keepCount read p N ζBits ηBits c margin x r ℓ (routeCand r.budget ℓ code)
  if routeCode ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route r x
    ℓ o) = code ∧ o < r.cap (r.group ℓ) then o + 1 else 0

/-- **The value of the inverse route** is the inverse route of the capped descent at the row of the
records, on the code of the step. -/
theorem routeBackValue_eq {root r : DescentRow P} {rs : List Record}
    (h : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).row root rs =
      some r) (x ℓ : ℕ) (s : ℕ ⊕ ℕ) :
    routeBackValue read p N ζBits ηBits c margin base low M₀ tokens admits K x r ℓ
        (routeCode (some s)) =
      ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).routeBackAt root rs
        ℓ s x).elim 0 (· + 1) := by
  have hrb : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).routeBack r x
      ℓ s = if x < P ∧ ℓ < groups r.budget then some (keepCount read p N ζBits ηBits c margin x r ℓ
        (CandidateRow.unroute r.cap (r.group ℓ) s)) else none := rfl
  have hord : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).ordinals r ℓ =
      r.cap (r.group ℓ) := rfl
  simp only [routeBackValue, routeBackAt, h, Option.bind_some, routeCand_routeCode, hrb, hord]
  by_cases hg : x < P ∧ ℓ < groups r.budget
  · simp only [hg, and_self, ite_true, Option.filter_some, routeCode_injective.eq_iff]
    by_cases hc : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route r x ℓ
        (keepCount read p N ζBits ηBits c margin x r ℓ (CandidateRow.unroute r.cap (r.group ℓ) s)) =
          some s ∧ keepCount read p N ζBits ηBits c margin x r ℓ
            (CandidateRow.unroute r.cap (r.group ℓ) s) < r.cap (r.group ℓ) <;>
      simp [hc]
  · have hr : ∀ o, (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route
        r x ℓ o = none := fun o => by simp [capDescent, cappedDescent, hg]
    simp only [hg, ite_false, hr]
    cases s <;> simp [routeCode]

/-! ### The contracts of the retention test and of the route value -/

variable (Q : WithCalls) (w : List Bool) (W G s : ℕ) (S : Spec) (A : RowArgIdx) (Y : RowCallIdx)

/-- **The contract of the retention test** `kp`: on registers that hold the frame of a row and
have the origin `Org`, with a group code `a` and a candidate `b` that fit the registers, it keeps
the registers and answers the retention bit of the candidate for every row whose frame they hold,
within the budget `m`. -/
def KeepCall (Org : List ℕ → Prop) (kp m : ℕ) : Prop :=
  ∀ g₁ a b, (∃ r : DescentRow P, FrameAt A Y r g₁) → Org g₁ → width g₁ ≤ G → a < 2 ^ s →
    b < 2 ^ s →
    S.Call Q w W G kp g₁ [a, b] m fun g' v => g' = g₁ ∧ ∀ r : DescentRow P,
      FrameAt A Y r g₁ → v = ((descentCandidates read p N ζBits ηBits c margin r
        (Y.curAt g₁ : ZMod P)).keep (r.group a) b).toNat

/-- **The contract of the route value** `rv`: on registers that hold the frame of a row and have
the origin `Org` (in the route, `FrameOrigin`), with a group code `a` and an ordinal `b` that fit
the registers, it keeps the registers and answers the code of the route of the capped descent for
every row whose frame they hold, within the budget `m`. -/
def RouteCall (Org : List ℕ → Prop) (rv m : ℕ) : Prop :=
  ∀ g₁ a b, (∃ r : DescentRow P, FrameAt A Y r g₁) → Org g₁ → width g₁ ≤ G → a < 2 ^ s →
    b < 2 ^ s →
    S.Call Q w W G rv g₁ [a, b] m fun g' v => g' = g₁ ∧ v < 2 ^ s ∧ ∀ r : DescentRow P,
      FrameAt A Y r g₁ → v = routeCode ((capDescent read p N ζBits ηBits c margin base low M₀
        tokens admits K).route r (Y.curAt g₁) a b)

/-! ### The count of the kept candidates -/

/-- One step of the count: count the local register `2` down and add the retention bit of the
candidate there, for the group code in the local register `0`, to the local register `4`. -/
def countStep (kp : ℕ) : Stmt :=
  .seq (.assign 2 (.sub (.reg 2) (.const 1)))
    (.seq (.call 6 kp [.reg 0, .reg 2]) (.assign 4 (.add (.reg 4) (.reg 6))))

/-- **The count of the kept candidates** below the local register `2`, for the group code in the
local register `0`, into the local register `4`, with the retention test `kp`. -/
def countBody (kp : ℕ) : Stmt :=
  .loop (.const 0) (.reg 2) (countStep kp)

private theorem card_filter_Ico_succ (q : ℕ → Bool) {j u : ℕ} (h : j < u) :
    #{c' ∈ Ico j u | q c' = true} = (q j).toNat + #{c' ∈ Ico (j + 1) u | q c' = true} := by
  rw [← insert_Ico_add_one_left_eq_Ico h, filter_insert]
  cases hq : q j
  · simp
  · rw [ite_eq_left rfl, card_insert_of_notMem (by simp)]
    simp only [Bool.toNat_true]
    omega

variable {Q w W G s S A Y} {n : ℕ}
variable {read p N ζBits ηBits c margin base low M₀ tokens admits K}

/-- One step of the count adds the retention bit of the candidate `j` to the count over the
candidates from `j + 1` below `u`. -/
private theorem countStep_triple {Org : List ℕ → Prop} {kp m : ℕ}
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org kp m)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + m ≤ n) {g₁ : List ℕ}
    (hfa : ∃ r : DescentRow P, FrameAt A Y r g₁) (hog : Org g₁) (hg : width g₁ ≤ G) {rr : List ℕ}
    (hr : Small 8 s rr) {ℓ u j : ℕ} (h0 : rr.getD 0 0 = ℓ) (h2 : rr.getD 2 0 = j + 1)
    (hju : j + 1 ≤ u) (hu : u < 2 ^ s) (hacc : rr.getD 4 0 ≤ u - (j + 1))
    (hc : ∀ r : DescentRow P, FrameAt A Y r g₁ → rr.getD 4 0 = #{c' ∈ Ico (j + 1) u |
      (descentCandidates read p N ζBits ηBits c margin r (Y.curAt g₁ : ZMod P)).keep (r.group ℓ)
        c' = true}) :
    Q.Triple w W G n (· = (g₁, rr)) (countStep kp) fun y => y.1 = g₁ ∧ Small 8 s y.2 ∧
      (∀ i, i ≠ 2 → i ≠ 4 → i ≠ 6 → y.2.getD i 0 = rr.getD i 0) ∧ y.2.getD 2 0 = j ∧
      y.2.getD 4 0 ≤ u - j ∧ ∀ r : DescentRow P, FrameAt A Y r g₁ → y.2.getD 4 0 =
        #{c' ∈ Ico j u | (descentCandidates read p N ζBits ηBits c margin r
          (Y.curAt g₁ : ZMod P)).keep (r.group ℓ) c' = true} := by
  have hj : j < 2 ^ s := by omega
  have hℓ : ℓ < 2 ^ s := h0 ▸ hr.getD_lt 0
  have e1 : (Expr.sub (.reg 2) (.const 1)).eval rr = j := by
    simp only [Expr.eval_sub, Expr.eval_reg, Expr.eval_const, h2]
    omega
  refine Triple.assign_seq_of_small (i := 2) hW hg hr (by omega) (e1 ▸ hj) fun hr₁ => ?_
  rw [e1] at hr₁ ⊢
  have hargs : [Expr.reg 0, .reg 2].map (·.eval (write rr 2 j)) = [ℓ, j] := by
    simp only [List.map_cons, List.map_nil, Expr.eval_reg]
    rw [getD_write_ne (by omega), getD_write_self, h0]
  refine Triple.seq (mid := fun y => ∃ v, y = (g₁, write (write rr 2 j) 6 v) ∧ v < 2 ∧
      Small 8 s y.2 ∧ ∀ r : DescentRow P, FrameAt A Y r g₁ → v = ((descentCandidates read p N
        ζBits ηBits c margin r (Y.curAt g₁ : ZMod P)).keep (r.group ℓ) j).toNat)
    (Triple.call_of_small_of_call (i := 6) hW hn hargs (hk g₁ ℓ j hfa hog hg hℓ hj) hg hr₁
      (by omega) fun g' v ⟨hg', hkv⟩ =>
        have hv : v < 2 := hfa.elim fun r hr => (hkv r hr).trans_lt (Bool.toNat_lt _)
        ⟨hg' ▸ hg, by omega, fun hs => ⟨v, by rw [hg'], hv, hs, hkv⟩⟩)
    fun y ⟨v, hy, hv, hs, hkv⟩ => ?_
  subst hy
  have h4 : (write (write rr 2 j) 6 v).getD 4 0 = rr.getD 4 0 := by
    rw [getD_write_ne (by omega), getD_write_ne (by omega)]
  have e4 : (Expr.add (.reg 4) (.reg 6)).eval (write (write rr 2 j) 6 v) = rr.getD 4 0 + v := by
    rw [Expr.eval_add, Expr.eval_reg, Expr.eval_reg, h4, getD_write_self]
  refine Triple.assign_of_small (i := 4) hW hg hs (by omega)
    (e4 ▸ (show rr.getD 4 0 + v < 2 ^ s by omega)) (fun hs' => ?_) _ rfl
  rw [e4] at hs' ⊢
  dsimp only at hs' ⊢
  refine ⟨rfl, hs', fun i h₂ h₄ h₆ => ?_, ?_, ?_, fun r hr' => ?_⟩
  · rw [getD_write_ne h₄, getD_write_ne h₆, getD_write_ne h₂]
  · rw [getD_write_ne (by omega), getD_write_ne (by omega), getD_write_self]
  · rw [getD_write_self]
    omega
  · rw [getD_write_self, hc r hr', hkv r hr', card_filter_Ico_succ _ (show j < u by omega)]
    omega

/-- **The count of the kept candidates** below `u`: on registers that hold the frame of a row and
have the origin `Org`, the count loop keeps them and the local registers other than `2`, `4` and
`6`, and leaves the number of kept candidates below `u` in the local register `4`, for every row
whose frame they hold. -/
theorem countBody_triple {Org : List ℕ → Prop} {kp m : ℕ}
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org kp m)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + m ≤ n) {g₁ : List ℕ}
    (hfa : ∃ r : DescentRow P, FrameAt A Y r g₁) (hog : Org g₁)
    (hg : width g₁ ≤ G) {r₀ : List ℕ} (hr : Small 8 s r₀) {ℓ u : ℕ} (h0 : r₀.getD 0 0 = ℓ)
    (h2 : r₀.getD 2 0 = u) (h4 : r₀.getD 4 0 = 0) :
    Q.Triple w W G n (· = (g₁, r₀)) (countBody kp) fun y => y.1 = g₁ ∧ Small 8 s y.2 ∧
      (∀ i, i ≠ 2 → i ≠ 4 → i ≠ 6 → y.2.getD i 0 = r₀.getD i 0) ∧ ∀ r : DescentRow P,
        FrameAt A Y r g₁ → y.2.getD 4 0 = keepCount read p N ζBits ηBits c margin (Y.curAt g₁) r ℓ u
      := by
  have hu : u < 2 ^ s := h2 ▸ hr.getD_lt 2
  let I : List ℕ × List ℕ → Prop := fun x => x.1 = g₁ ∧ Small 8 s x.2 ∧
    (∀ i, i ≠ 2 → i ≠ 4 → i ≠ 6 → x.2.getD i 0 = r₀.getD i 0) ∧ x.2.getD 2 0 ≤ u ∧
    x.2.getD 4 0 ≤ u - x.2.getD 2 0 ∧ ∀ r : DescentRow P, FrameAt A Y r g₁ → x.2.getD 4 0 =
      #{c' ∈ Ico (x.2.getD 2 0) u | (descentCandidates read p N ζBits ηBits c margin r
        (Y.curAt g₁ : ZMod P)).keep (r.group ℓ) c' = true}
  refine (Triple.loop (I := I) (fun x => x.2.getD 2 0)
    (fun x ⟨h1, hx, _⟩ _ => fits_of_small hW (h1 ▸ hg) hx) fun k x hx => ?_).conseq
    (fun x hx => ?_) fun x ⟨⟨h1, hx, hi, _, _, hc⟩, hge⟩ => ⟨h1, hx, hi, fun r hfr => ?_⟩
  · obtain ⟨g, rr⟩ := x
    obtain ⟨⟨h1, hx, hi, hj, hacc, hc⟩, hlt, rfl⟩ := hx
    simp only [Expr.eval_const, Expr.eval_reg] at hlt
    dsimp only at h1 hx hi hj hacc hc hlt ⊢
    subst h1
    obtain ⟨j, hj'⟩ : ∃ j, rr.getD 2 0 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlt).symm⟩
    rw [hj'] at hj hacc hc ⊢
    have h0' := (hi 0 (by omega) (by omega) (by omega)).trans h0
    exact (countStep_triple hk hW hn hfa hog hg hx h0' hj' hj hu hacc hc).conseq (fun _ h => h)
      (fun y ⟨h1, hy, hi', h2', h4', hc'⟩ => ⟨⟨h1, hy, fun i a b d => (hi' i a b d).trans
        (hi i a b d), by omega, by omega, h2' ▸ hc'⟩, by omega⟩) _ rfl
  · subst hx
    exact ⟨rfl, hr, fun _ _ _ _ => rfl, h2.le, (show r₀.getD 4 0 ≤ _ by omega),
      fun r _ => by rw [h2, h4, Ico_self, filter_empty, card_empty]⟩
  · simp only [Expr.eval_const, Expr.eval_reg] at hge
    rw [hc r hfr, show x.2.getD 2 0 = 0 by omega, ← range_eq_Ico]
    rfl

/-! ### The inverse route value -/

/-- The candidate named by the code in the local register `1`, with the old length of the group in
the local register `3` (`routeCand`). -/
def routeCandExpr : Expr :=
  .iteB (.eqB (.mod (.reg 1) (.const 2)) (.const 1)) (.div (.sub (.reg 1) (.const 1)) (.const 2))
    (.add (.reg 3) (.div (.sub (.reg 1) (.const 2)) (.const 2)))

/-- The value of the inverse route from the count in the local register `4`, the route value in
`6`, the code in `1` and the bound of the ordinals in `5`. -/
def routeBackResultExpr : Expr :=
  .iteB (.andB (.eqB (.reg 6) (.reg 1)) (.ltB (.reg 4) (.reg 5))) (.add (.reg 4) (.const 1))
    (.const 0)

/-- **The inverse route value** on `[ℓ, code]`: load the budget from `bu`, ask the old length `ol`
and the bound `cp` of the ordinals of the group, count the kept candidates before the named one
(`countBody`), ask the route value `rv` of the count, and answer the count plus one if the route
takes it to the code and it is an ordinal. -/
def routeBackBody (bu ol cp kp rv : ℕ) : Stmt :=
  .seq (.load 2 bu) (.seq (.prim 3 ol [.reg 2, .reg 0]) (.seq (.prim 5 cp [.reg 2, .reg 0])
    (.seq (.assign 2 routeCandExpr) (.seq (countBody kp)
      (.seq (.call 6 rv [.reg 0, .reg 4]) (.assign 0 routeBackResultExpr))))))

/-- The values of the inverse route value fit the registers: the budget, the old length and the
bound of the ordinals of the group, and the named candidate. -/
def RouteBackFits (s M ℓ code : ℕ) : Prop :=
  M < 2 ^ s ∧
    CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ) <
      2 ^ s ∧ compatibleCapacity concreteParams.K (groups M) (groups M - 1 - ℓ) < 2 ^ s ∧
    routeCand M ℓ code < 2 ^ s

private theorem eval_routeCandExpr {rr : List ℕ} {M ℓ code : ℕ} (h1 : rr.getD 1 0 = code)
    (h3 : rr.getD 3 0 =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ)) :
    routeCandExpr.eval rr = routeCand M ℓ code := by
  rw [routeCandExpr, Expr.eval_iteB Expr.eval_eqB, routeCand]
  simp only [Expr.eval_mod, Expr.eval_div, Expr.eval_sub, Expr.eval_add, Expr.eval_reg,
    Expr.eval_const, h1, h3, decide_eq_true_eq]

/-- The tail of the inverse route value: ask the route value of the count `o` and answer the
count plus one if the route takes it to the code `code` and it is below the bound `b`. -/
private theorem routeBackTail_triple {Org : List ℕ → Prop} {rv m : ℕ}
    (hrv : RouteCall (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G s S
      A Y Org rv m) (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + m ≤ n) {g₁ : List ℕ}
    (hfa : ∃ r : DescentRow P, FrameAt A Y r g₁) (hog : Org g₁) (hg : width g₁ ≤ G)
    {rr : List ℕ}
    (hr : Small 8 s rr) {ℓ code o b : ℕ} (h0 : rr.getD 0 0 = ℓ) (h1 : rr.getD 1 0 = code)
    (h4 : rr.getD 4 0 = o) (h5 : rr.getD 5 0 = b) :
    Q.Triple w W G n (· = (g₁, rr)) (.seq (.call 6 rv [.reg 0, .reg 4])
      (.assign 0 routeBackResultExpr)) fun y => y.1 = g₁ ∧ ∀ r : DescentRow P, FrameAt A Y r g₁ →
        y.2.getD 0 0 = if routeCode ((capDescent read p N ζBits ηBits c margin base low M₀ tokens
          admits K).route r (Y.curAt g₁) ℓ o) = code ∧ o < b then o + 1 else 0 := by
  have hargs : [Expr.reg 0, .reg 4].map (·.eval rr) = [ℓ, o] := by
    simp only [List.map_cons, List.map_nil, Expr.eval_reg, h0, h4]
  refine Triple.seq (mid := fun y => ∃ v, y = (g₁, write rr 6 v) ∧ Small 8 s y.2 ∧
      ∀ r : DescentRow P, FrameAt A Y r g₁ → v = routeCode ((capDescent read p N ζBits ηBits c
        margin base low M₀ tokens admits K).route r (Y.curAt g₁) ℓ o))
    (Triple.call_of_small_of_call (i := 6) hW hn hargs (hrv g₁ ℓ o hfa hog hg (h0 ▸ hr.getD_lt 0)
      (h4 ▸ hr.getD_lt 4)) hg hr (by omega) fun g' v ⟨hg', hv, hrv'⟩ =>
        ⟨hg' ▸ hg, hv, fun hs => ⟨v, by rw [hg'], hs, hrv'⟩⟩) fun y ⟨v, hy, hs, hv⟩ => ?_
  subst hy
  have e : routeBackResultExpr.eval (write rr 6 v) = if v = code ∧ o < b then o + 1 else 0 := by
    rw [routeBackResultExpr, Expr.eval_iteB (Expr.eval_andB Expr.eval_eqB Expr.eval_ltB)]
    simp only [Expr.eval_add, Expr.eval_reg, Expr.eval_const, getD_write_self,
      getD_write_ne (show (1 : ℕ) ≠ 6 by omega), getD_write_ne (show (4 : ℕ) ≠ 6 by omega),
      getD_write_ne (show (5 : ℕ) ≠ 6 by omega), h1, h4, h5, Bool.and_eq_true, decide_eq_true_eq]
  have hb : (if v = code ∧ o < b then o + 1 else 0) < 2 ^ s := by
    have := h5 ▸ hr.getD_lt 5
    split_ifs <;> omega
  refine Triple.assign_of_small (i := 0) hW hg hs (by omega) (e ▸ hb) (fun _ => ?_) _ rfl
  refine ⟨rfl, fun r hfr => ?_⟩
  dsimp only
  rw [e, getD_write_self, hv r hfr]

/-- **The inverse route value** on `[ℓ, code]`: on registers that hold the frame of a row whose
values fit the registers (`RouteBackFits`), with the old length `ol` and the bound `cp` of the
ordinals of a group as primitives, it keeps the registers and answers `routeBackValue` for every
row whose frame they hold. -/
theorem routeBackBody_triple {Org : List ℕ → Prop} {ol cp kp rv mk mr : ℕ}
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hcp : PrimComputes Q cp fun M ℓ =>
      compatibleCapacity concreteParams.K (groups M) (groups M - 1 - ℓ))
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org kp mk)
    (hrv : RouteCall (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G s S
      A Y Org rv mr) (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + max mk mr ≤ n)
    {g₁ : List ℕ} {r₀ : DescentRow P} (hfa : FrameAt A Y r₀ g₁) (hog : Org g₁)
    (hg : width g₁ ≤ G) {ℓ code : ℕ}
    (hℓ : ℓ < 2 ^ s) (hc : code < 2 ^ s) (hfit : RouteBackFits s r₀.budget ℓ code) :
    Q.Triple w W G n (· = (g₁, [ℓ, code])) (routeBackBody A.budget ol cp kp rv) fun y =>
      y.1 = g₁ ∧ ∀ r : DescentRow P, FrameAt A Y r g₁ → y.2.getD 0 0 =
        routeBackValue read p N ζBits ηBits c margin base low M₀ tokens admits K (Y.curAt g₁) r ℓ
          code := by
  obtain ⟨hMs, hOs, hCs, hUs⟩ := hfit
  have hM : g₁.getD A.budget 0 = r₀.budget := hfa.2.1
  have hr : Small 8 s [ℓ, code] := ⟨by simp, by simp [hℓ, hc]⟩
  refine Triple.load_seq_of_small (i := 2) hW hg hr (by omega) (hM ▸ hMs) fun hr₁ => ?_
  rw [hM] at hr₁ ⊢
  have e₂ : (Q.prim ol).f ([Expr.reg 2, .reg 0].map (·.eval (write [ℓ, code] 2 r₀.budget)), w) =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups r₀.budget))
        (groups r₀.budget - 1 - ℓ) := by
    rw [hol]
    simp only [List.map_cons, List.map_nil, Expr.eval_reg, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [getD_write_self, getD_write_ne (by omega)]
    rfl
  refine Triple.prim_seq_of_small (i := 3) hW hg hr₁ (by omega) (e₂ ▸ hOs) fun hr₂ => ?_
  rw [e₂] at hr₂ ⊢
  set r₂ := write (write [ℓ, code] 2 r₀.budget) 3 (CandidateRow.oldLen
    (compatibleCapacity concreteParams.K (groups r₀.budget)) (groups r₀.budget - 1 - ℓ))
  have e₃ : (Q.prim cp).f ([Expr.reg 2, .reg 0].map (·.eval r₂), w) =
      compatibleCapacity concreteParams.K (groups r₀.budget) (groups r₀.budget - 1 - ℓ) := by
    rw [hcp]
    simp only [List.map_cons, List.map_nil, Expr.eval_reg, List.getD_cons_zero,
      List.getD_cons_succ, r₂]
    rw [getD_write_ne (by omega), getD_write_self, getD_write_ne (by omega),
      getD_write_ne (by omega)]
    rfl
  refine Triple.prim_seq_of_small (i := 5) hW hg hr₂ (by omega) (e₃ ▸ hCs) fun hr₃ => ?_
  rw [e₃] at hr₃ ⊢
  set r₃ := write r₂ 5 (compatibleCapacity concreteParams.K (groups r₀.budget)
    (groups r₀.budget - 1 - ℓ))
  have g₀ : r₃.getD 0 0 = ℓ := by
    rw [getD_write_ne (by omega), getD_write_ne (by omega), getD_write_ne (by omega)]
    rfl
  have g₁' : r₃.getD 1 0 = code := by
    rw [getD_write_ne (by omega), getD_write_ne (by omega), getD_write_ne (by omega)]
    rfl
  have g₄ : r₃.getD 4 0 = 0 := by
    rw [getD_write_ne (by omega), getD_write_ne (by omega), getD_write_ne (by omega)]
    rfl
  have eU : routeCandExpr.eval r₃ = routeCand r₀.budget ℓ code :=
    eval_routeCandExpr g₁' (by rw [getD_write_ne (by omega), getD_write_self])
  refine Triple.assign_seq_of_small (i := 2) hW hg hr₃ (by omega) (eU ▸ hUs) fun hr₄ => ?_
  rw [eU] at hr₄ ⊢
  have hnk : 8 * (2 * s + 1) + 1 + mk ≤ n := (Nat.add_le_add_left (le_max_left _ _) _).trans hn
  have hnr : 8 * (2 * s + 1) + 1 + mr ≤ n := (Nat.add_le_add_left (le_max_right _ _) _).trans hn
  refine Triple.seq (countBody_triple hk hW hnk ⟨r₀, hfa⟩ hog hg hr₄
    ((getD_write_ne (by omega)).trans g₀) (getD_write_self _ _ _)
    ((getD_write_ne (by omega)).trans g₄)) fun y ⟨h1y, hy, hiy, hcy⟩ => ?_
  obtain ⟨g, rr⟩ := y
  dsimp only at h1y hy hiy hcy
  subst h1y
  refine (routeBackTail_triple (ℓ := ℓ) (code := code) (b := compatibleCapacity concreteParams.K
    (groups r₀.budget) (groups r₀.budget - 1 - ℓ)) hrv hW hnr ⟨r₀, hfa⟩ hog hg hy ?_ ?_ rfl
      ?_).conseq (fun _ h => h)
    (fun y ⟨hy₁, hy₂⟩ => ⟨hy₁, fun r hfr => ?_⟩) _ rfl
  · rw [hiy 0 (by omega) (by omega) (by omega), getD_write_ne (by omega), g₀]
  · rw [hiy 1 (by omega) (by omega) (by omega), getD_write_ne (by omega), g₁']
  · rw [hiy 5 (by omega) (by omega) (by omega), getD_write_ne (by omega), getD_write_self]
  have hbud : r.budget = r₀.budget := hfr.2.1.symm.trans hM
  rw [hy₂ r hfr, hcy r hfr, routeBackValue, DescentRow.cap, DescentRow.group, hbud]

/-! ### The route and the inverse route -/

variable {root : DescentRow P} {Lb : ℕ → Prop} {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {node B : ℕ}
  {fr d cl m₁ m₂ m₃ q : ℕ} {nRoute : List Record → ℕ → ℕ}

omit [Fact P.Prime] in
/-- **The frame procedure determines the cursor**: two legal states with the same node in the
layout `Rb` of the same registers have the same cursor, since the frame procedure of `FrameCall`
runs to the same registers from both, and they hold the cursor. -/
private theorem FrameCall.cur_eq {D : PositionDescent (DescentRow P) ℕ}
    (hF : FrameCall Q w W G s S D root Lb Rb node B A Y fr cl m₁ m₃) {g : List ℕ} {x x' : ℕ}
    {k : Node} (hR : EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k))
    (hz : D.Legal root Lb (x, k)) (hR' : EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x', k))
    (hz' : D.Legal root Lb (x', k)) : x' = x := by
  obtain ⟨c, g₁, -, -, hx, ⟨hS, hpre, -, hQ⟩, -⟩ := hF g x k hR hz
  obtain ⟨c', g₁', -, -, hx', ⟨hS', hpre', -, hQ'⟩, -⟩ := hF g x' k hR' hz'
  obtain ⟨y, hy, hp⟩ := hS hpre _ rfl
  obtain ⟨y', hy', hp'⟩ := hS' hpre' _ rfl
  obtain rfl := hy.det hy'
  obtain rfl : g₁ = g₁' := (hQ _ _ hp).1.symm.trans (hQ' _ _ hp').1
  exact hx'.symm.trans hx

/-- **The route of the capped descent meets its specification**, run inside the frame of the row
of the held node (`withFrameBody`) by the route value `rv` (`RouteCall`), on the code and the
ordinal of a legal walk node. -/
theorem capRoute_holdsAt (hB : 7 ≤ B)
    (hF : FrameCall Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B A Y fr cl m₁ m₃)
    (hrv : RouteCall (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G s S
      A Y (FrameOrigin Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
        admits K) root Lb Rb node B A Y fr cl m₁ m₃) d m₂)
    (hsm : ∀ x rs ℓ o, (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K).Legal root Lb (x, .walk rs ℓ o) → ℓ < 2 ^ s ∧ o < 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W)
    (hn : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + max m₁ (max m₂ m₃) ≤ nRoute rs ℓ)
    (hq : Q.body q = withFrameBody fr d cl 2 [.reg 0, .reg 1]) (g args : List ℕ) :
    ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).routeSpec root Lb Rb
      node B nRoute).HoldsAt Q w W G q g args := by
  rintro ⟨x, k, hR, hz, rs, ℓ, o, rfl, rfl⟩
  obtain ⟨hℓ, ho⟩ := hsm x rs ℓ o hz
  simp only [routeSpec, rowSpec, heldNode_eq hB hR.2, hq]
  refine (frameValue_triple (V := fun x r a b => routeCode ((capDescent read p N ζBits ηBits c
      margin base low M₀ tokens admits K).route r x a b)) hF (fun r g₁ a b hfa hog hg ha hb =>
        (hrv g₁ a b ⟨r, hfa⟩ hog hg ha hb).imp fun _ _ h => ⟨h.1, h.2.2 r hfa, h.2.1⟩) hW (hn rs ℓ)
    hR hz hℓ ho).conseq (fun _ h => h) fun y ⟨r, hrow, hy, hv⟩ => ?_
  rintro x' k' hR' hz' - rs' ℓ' o' hk
  obtain rfl := pk_injective hB (hR'.2.symm.trans hR.2)
  obtain ⟨rfl, rfl, rfl⟩ : rs' = rs ∧ ℓ' = ℓ ∧ o' = o := by simpa using hk.symm
  simp only [Node.records] at hrow
  simp only [hrow, Option.bind_some, FrameCall.cur_eq hF hR hz hR' hz']
  exact ⟨hy, hv⟩

/-- **The inverse route of the capped descent meets its specification**, run inside the frame of
the row of the held node (`withFrameBody`) by a procedure `d` that answers `routeBackValue` (as
`routeBackBody` does), on a group code and a step code that fit the registers. -/
theorem capRouteBack_holdsAt (hB : 7 ≤ B)
    (hF : FrameCall Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B A Y fr cl m₁ m₃)
    (hd : ∀ (r : DescentRow P) g₁ a b, FrameAt A Y r g₁ → FrameOrigin Q w W G s S
      (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K) root Lb Rb node B A Y
        fr cl m₁ m₃ g₁ → width g₁ ≤ G → a < 2 ^ s → b < 2 ^ s →
      S.Call Q w W G d g₁ [a, b] m₂ fun g' v => g' = g₁ ∧ v = routeBackValue read p N ζBits ηBits
        c margin base low M₀ tokens admits K (Y.curAt g₁) r a b ∧ v < 2 ^ s)
    (hsm : ∀ g ℓ m, ((capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K).routeBackSpec root Lb Rb node B nRoute).pre q g [ℓ, m] → ℓ < 2 ^ s ∧ m < 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W)
    (hn : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + max m₁ (max m₂ m₃) ≤ nRoute rs ℓ)
    (hq : Q.body q = withFrameBody fr d cl 2 [.reg 0, .reg 1]) (g args : List ℕ) :
    ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).routeBackSpec root Lb
      Rb node B nRoute).HoldsAt Q w W G q g args := by
  intro hpre
  obtain ⟨x, k, hR, hz, rs, ℓ, r, hk, rfl⟩ := id hpre
  obtain ⟨hℓ, hm⟩ := hsm g _ _ hpre
  have hneed : ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).routeBackSpec
      root Lb Rb node B nRoute).need q g [ℓ, routeCode (some r)] = nRoute rs ℓ := by
    simp only [routeBackSpec, rowSpec, heldNode_eq hB hR.2]
    rcases hk with ⟨o, rfl, -⟩ | ⟨e, rfl, -⟩ <;> rfl
  rw [hneed]
  simp only [routeBackSpec, rowSpec, hq]
  refine (frameValue_triple hF hd hW (hn rs ℓ) hR hz hℓ hm).conseq (fun _ h => h)
    fun y ⟨c', hrow, hy, hv⟩ => ?_
  rintro x' k' hR' hz' - rs' ℓ' r' hk'
  obtain rfl := pk_injective hB (hR'.2.symm.trans hR.2)
  rw [FrameCall.cur_eq hF hR hz hR' hz']
  obtain ⟨rfl, rfl, rfl⟩ : rs = rs' ∧ ℓ = ℓ' ∧ r = r' := by
    rcases hk with ⟨o, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
      rcases hk' with ⟨o', h, rfl⟩ | ⟨e', h, rfl⟩ <;> simp_all
  have hrs : k'.records = rs := by
    rcases hk with ⟨o, rfl, -⟩ | ⟨e, rfl, -⟩ <;> rfl
  rw [hrs] at hrow
  exact ⟨hy, hv.trans (routeBackValue_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hrow x ℓ r)⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
