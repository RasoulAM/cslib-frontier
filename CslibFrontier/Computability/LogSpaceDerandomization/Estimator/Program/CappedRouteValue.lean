/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRoutes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.SmallFrame

/-!
# The route value of the capped descent

The route of the capped descent takes the number `o` after a group to the kept candidate number
`o` of the group (`CandidateRow.route`, through `nthCand`), split into an old entry or a term, if
that candidate is a representative of the positions of the candidates. The route value
(`routeValueBody`) runs inside the frame of a row: it searches the first candidate that is kept
and has `o` kept candidates below it, counting them again with the count loop of the inverse route
(`countBody`), asks a representative test about it, and answers the code of the step. The
representative test is a contract (`RepCall`), as the retention test is (`KeepCall`).

## Main definitions

* `candCount`: the number of candidates of a group.
* `RepCall`: the contract of the representative test in a frame.
* `selTestBody`, `repCodeBody`, `routeValueBody`: the test of the search, the code of the step, and
  the counter-program body of the route value.
* `routeValueSpec`: its specification.

## Main results

* `route_eq_find`: the route through the first candidate that passes the test of the search.
* `routeCode_split`: the code of the step of a candidate.
* `routeValueBody_triple`: `routeValueBody` answers the code of the route of the capped descent.
* `routeValue_routeCall`: a procedure with that body meets the contract `RouteCall`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open NormalizedMoments Finset

variable {P : ℕ} [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (base : Move ℕ) (low : RowCallData concreteParams.m → Move ℕ)
  (M₀ tokens : ℕ) (admits : ℕ → ℕ → Bool) (K : ℕ)

/-! ### The number of candidates and the code of a step -/

/-- **The number of candidates** of the group with code `ℓ` at the budget `M`: the entries of the
old list and the terms of the group, and `0` for a code past the groups. -/
noncomputable def candCount (M ℓ : ℕ) : ℕ :=
  if ℓ < groups M then
    CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ) +
      descCount concreteParams.m p.walk N (dyadicSlack (groups M) (groups M - 1 - ℓ))
  else 0

/-- The number of candidates of a group of a row is `candCount`. -/
theorem count_eq_candCount {r : DescentRow P} {x : ZMod P} {ℓ : ℕ} (hℓ : ℓ < groups r.budget) :
    (descentCandidates read p N ζBits ηBits c margin r x).count r.cap (r.group ℓ) =
      candCount p N r.budget ℓ := by
  simp only [CandidateRow.count_eq, candCount, hℓ, ↓reduceIte, descentCandidates_terms]
  rfl

/-- The code of the step of the candidate in the local register `5`, with the old length in `4`,
times the representative bit in `6`. -/
def routeValueExpr : Expr :=
  .mul (.reg 6) (.iteB (.ltB (.reg 5) (.reg 4)) (.add (.mul (.const 2) (.reg 5)) (.const 1))
    (.add (.mul (.const 2) (.sub (.reg 5) (.reg 4))) (.const 2)))

/-- The test of the search at the candidate in the local register `7`: count the kept candidates
below it into `4` (`countBody`), ask its retention bit into `6`, and leave in `6` that bit times
whether the count is the number in `1`. -/
def selTestBody (kp : ℕ) : Stmt :=
  .seq (.assign 2 (.reg 7)) (.seq (.assign 4 (.const 0)) (.seq (countBody kp)
    (.seq (.call 6 kp [.reg 0, .reg 7]) (.assign 6 (.mul (.reg 6) (.eqB (.reg 4) (.reg 1)))))))

/-- The code of the step of the candidate in the local register `5` of the group with code in `0`:
ask the representative test `rt` about it into `6`, the budget from `bu` and the old length `ol`
into `4`, and answer the representative bit times the code of the step. -/
def repCodeBody (bu ol rt : ℕ) : Stmt :=
  .seq (.call 6 rt [.reg 0, .reg 5]) (.seq (.load 2 bu)
    (.seq (.prim 4 ol [.reg 2, .reg 0]) (.assign 0 routeValueExpr)))

/-- **The route value** on `[ℓ, o]`: load the budget from `bu`, ask the number of candidates
`cn`, search the first candidate that is kept with `o` kept candidates below it, and if there is
one, answer the code of its step (`repCodeBody`); answer `0` otherwise. -/
def routeValueBody (bu cn ol kp rt : ℕ) : Stmt :=
  .seq (.load 2 bu) (.seq (.prim 3 cn [.reg 2, .reg 0])
    (.seq (.search 5 7 6 (.reg 3) (selTestBody kp))
      (.ite (.reg 5) (.reg 3) (repCodeBody bu ol rt) (.assign 0 (.const 0)))))

open Classical in
/-- **The route through the search**: with `T` the test of the search on the candidates below
`candCount`, the code of the route of the number `o` is `0` if no candidate passes, and else the
representative bit of the first one that passes times the code of its step. -/
theorem route_eq_find {r : DescentRow P} {x ℓ o : ℕ} (hx : x < P) {T : ℕ → Bool}
    (hT : ∀ k < candCount p N r.budget ℓ, T k =
      ((descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).keep (r.group ℓ) k &&
        decide (keepCount read p N ζBits ηBits c margin x r ℓ k = o))) :
    routeCode ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route r x
      ℓ o) = if ((List.range (candCount p N r.budget ℓ)).find? T).getD
        (candCount p N r.budget ℓ) < candCount p N r.budget ℓ then
      (decide (IsRep ((descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).cand r.cap
        (r.group ℓ)) (((List.range (candCount p N r.budget ℓ)).find? T).getD
          (candCount p N r.budget ℓ)))).toNat * routeCode (some (CandidateRow.split r.cap
            (r.group ℓ) (((List.range (candCount p N r.budget ℓ)).find? T).getD
              (candCount p N r.budget ℓ)))) else 0 := by
  classical
  set X := descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)
  have hr : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route r x ℓ o =
      if x < P ∧ ℓ < groups r.budget then (X.route r.cap (r.group ℓ) o).filter fun s =>
        decide (IsRep (X.cand r.cap (r.group ℓ)) (CandidateRow.unroute r.cap (r.group ℓ) s))
      else none := rfl
  by_cases hℓ : ℓ < groups r.budget
  swap
  · simp [hr, hℓ, candCount, routeCode]
  have hc := count_eq_candCount read p N ζBits ηBits c margin (x := (x : ZMod P)) hℓ
  simp only [hr, hx, hℓ, and_self, ↓reduceIte]
  rcases hf : (List.range (candCount p N r.budget ℓ)).find? T with _ | k
  · have hn : X.route r.cap (r.group ℓ) o = none := by
      rcases hn : X.route r.cap (r.group ℓ) o with _ | t
      · rfl
      obtain ⟨hk, hkp, -, hko⟩ := CandidateRow.route_eq_some_iff.mp hn
      rw [hc] at hk
      have := List.find?_eq_none.mp hf _ (List.mem_range.mpr hk)
      rw [hT _ hk, hkp, Bool.true_and, decide_eq_true_iff] at this
      exact (this hko).elim
    simp [hn, routeCode]
  · have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hTk := List.find?_some hf
    rw [hT k hk, Bool.and_eq_true, decide_eq_true_iff] at hTk
    obtain ⟨hTk₁, hTk₂⟩ := hTk
    have hu : CandidateRow.unroute r.cap (r.group ℓ) (CandidateRow.split r.cap (r.group ℓ) k) =
        k := CandidateRow.unroute_split _ _
    have hn : X.route r.cap (r.group ℓ) o = some (CandidateRow.split r.cap (r.group ℓ) k) :=
      CandidateRow.route_eq_some_iff.mpr ⟨by rwa [hu, hc], by rwa [hu],
        (CandidateRow.split_eq_iff.mp rfl).2, by rwa [hu]⟩
    simp only [hn, Option.filter_some, CandidateRow.unroute_split, Option.getD_some, hk,
      ↓reduceIte]
    by_cases hR : IsRep (X.cand r.cap (r.group ℓ)) k <;> simp [hR, routeCode]

/-! ### The contract of the representative test -/

variable (Q : WithCalls) (w : List Bool) (W G s : ℕ) (S : Spec) (A : RowArgIdx) (Y : RowCallIdx)

open Classical in
/-- **The contract of the representative test** `rt`: on registers that hold the frame of a row
and have the origin `Org` (in the route, `FrameOrigin`), with a group code `a` and a candidate `k`
of the group (below `candCount` at the budget of the frame) that fit the registers, it keeps the
registers and answers whether `k` is a representative of the positions of the candidates of the
group, for every row whose frame they hold, within the budget `m`. -/
def RepCall (Org : List ℕ → Prop) (rt m : ℕ) : Prop :=
  ∀ g₁ a k, (∃ r : DescentRow P, FrameAt A Y r g₁) → Org g₁ → width g₁ ≤ G → a < 2 ^ s →
    k < 2 ^ s → k < candCount p N (g₁.getD A.budget 0) a →
    S.Call Q w W G rt g₁ [a, k] m fun g' v => g' = g₁ ∧ ∀ r : DescentRow P,
      FrameAt A Y r g₁ → v = (decide (IsRep ((descentCandidates read p N ζBits ηBits c margin r
        (Y.curAt g₁ : ZMod P)).cand r.cap (r.group a)) k)).toNat

/-- **The specification of the route value** on `[ℓ, o]` in registers that hold the frame of a
row and have the origin `Org`: the registers stay, and the value fits the registers and is the
code of the route of the capped descent for every row whose frame they hold, within the budget
`nb`. -/
def routeValueSpec (Org : List ℕ → Prop) (nb : ℕ) : Spec where
  pre _ g args := ∃ ℓ o, args = [ℓ, o] ∧ (∃ r : DescentRow P, FrameAt A Y r g) ∧ Org g ∧
    width g ≤ G ∧ ℓ < 2 ^ s ∧ o < 2 ^ s
  post _ g args g' v := g' = g ∧ v < 2 ^ s ∧ ∀ r : DescentRow P, FrameAt A Y r g →
    v = routeCode ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route
      r (Y.curAt g) (args.getD 0 0) (args.getD 1 0))
  need _ _ _ := nb

variable {Q w W G s S A Y} {n : ℕ}
variable {read p N ζBits ηBits c margin base low M₀ tokens admits K}

/-! ### The search -/

/-- The retention tests of two rows whose frame the registers hold agree. -/
private theorem keep_agree {Org : List ℕ → Prop} {kp m : ℕ}
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org kp m)
    {g₁ : List ℕ} {r r' : DescentRow P} (hr : FrameAt A Y r g₁) (hr' : FrameAt A Y r' g₁)
    (hog : Org g₁) (hg : width g₁ ≤ G)
    {a b : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ s) :
    (descentCandidates read p N ζBits ηBits c margin r (Y.curAt g₁ : ZMod P)).keep (r.group a) b =
      (descentCandidates read p N ζBits ηBits c margin r' (Y.curAt g₁ : ZMod P)).keep
        (r'.group a) b := by
  obtain ⟨hH, hpre, -, hQ⟩ := hk g₁ a b ⟨r, hr⟩ hog hg ha hb
  obtain ⟨y, -, hy⟩ := hH hpre _ rfl
  obtain ⟨-, hv⟩ := hQ _ _ hy
  have h := (hv r hr).symm.trans (hv r' hr')
  revert h
  cases (descentCandidates read p N ζBits ηBits c margin r (Y.curAt g₁ : ZMod P)).keep
    (r.group a) b <;>
    cases (descentCandidates read p N ζBits ηBits c margin r' (Y.curAt g₁ : ZMod P)).keep
      (r'.group a) b <;> simp

/-- **The test of the search** at the candidate `k` in the local register `7`: it changes only the
local registers `2`, `4` and `6`, and leaves in `6` a positive value exactly if `k` is kept and
has `o` kept candidates below it, for the row `r₀` whose frame the registers hold. -/
private theorem selTestBody_triple {Org : List ℕ → Prop} {kp m : ℕ}
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org kp m)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + m ≤ n) {g₁ : List ℕ}
    {r₀ : DescentRow P} (hfa : FrameAt A Y r₀ g₁) (hog : Org g₁) (hg : width g₁ ≤ G) {rr : List ℕ}
    (hr : Small 8 s rr) {ℓ o k : ℕ} (h0 : rr.getD 0 0 = ℓ) (h1 : rr.getD 1 0 = o)
    (h7 : rr.getD 7 0 = k) (hs2 : 2 ≤ 2 ^ s) :
    Q.Triple w W G n (· = (g₁, rr)) (selTestBody kp) fun y => y.1 = g₁ ∧ Small 8 s y.2 ∧
      (∀ j, j ≠ 2 → j ≠ 4 → j ≠ 6 → y.2.getD j 0 = rr.getD j 0) ∧ (0 < y.2.getD 6 0 ↔
        ((descentCandidates read p N ζBits ηBits c margin r₀ (Y.curAt g₁ : ZMod P)).keep
          (r₀.group ℓ) k && decide (keepCount read p N ζBits ηBits c margin (Y.curAt g₁) r₀ ℓ k =
            o)) = true) := by
  have hks : k < 2 ^ s := h7 ▸ hr.getD_lt 7
  have hℓ : ℓ < 2 ^ s := h0 ▸ hr.getD_lt 0
  have e₇ : (Expr.reg 7).eval rr = k := by rw [Expr.eval_reg, h7]
  refine Triple.assign_seq_of_small (i := 2) hW hg hr (by omega) (e₇ ▸ hks) fun hr₁ => ?_
  rw [e₇] at hr₁ ⊢
  refine Triple.assign_seq_of_small (i := 4) hW hg hr₁ (by omega) (by simp) fun hr₂ => ?_
  rw [Expr.eval_const] at hr₂ ⊢
  refine Triple.seq (countBody_triple (ℓ := ℓ) (u := k) hk hW hn ⟨r₀, hfa⟩ hog hg hr₂
    (by rw [getD_write_ne (by omega), getD_write_ne (by omega), h0])
    (by rw [getD_write_ne (by omega), getD_write_self]) (getD_write_self _ _ _))
    fun ⟨g, rr'⟩ ⟨h1y, hy, hiy, hcy⟩ => ?_
  obtain rfl : g₁ = g := h1y.symm
  have hj : ∀ j, j ≠ 2 → j ≠ 4 → j ≠ 6 → rr'.getD j 0 = rr.getD j 0 := fun j a b d => by
    rw [hiy j a b d, getD_write_ne b, getD_write_ne a]
  have hargs : [Expr.reg 0, .reg 7].map (·.eval rr') = [ℓ, k] := by
    simp (disch := omega) only [List.map_cons, List.map_nil, Expr.eval_reg, hj, h0, h7]
  refine (Triple.seq (mid := fun y => ∃ v, y = (g₁, write rr' 6 v) ∧ v < 2 ∧ Small 8 s y.2 ∧
      ∀ r : DescentRow P, FrameAt A Y r g₁ → v = ((descentCandidates read p N ζBits ηBits c
        margin r (Y.curAt g₁ : ZMod P)).keep (r.group ℓ) k).toNat)
    (Triple.call_of_call (i := 6) hW hn hargs (hk g₁ ℓ k ⟨r₀, hfa⟩ hog hg hℓ hks) hy (by omega)
      fun g' v ⟨hg', hkv⟩ _ =>
        have hv : v < 2 := (hkv r₀ hfa).trans_lt (Bool.toNat_lt _)
        ⟨by omega, fun hs => ⟨v, by rw [hg'], hv, hs, hkv⟩⟩)
    fun y ⟨v, hy', hv, hs, hkv⟩ => ?_) _ rfl
  subst hy'
  have e : (Expr.mul (.reg 6) (.eqB (.reg 4) (.reg 1))).eval (write rr' 6 v) =
      v * (decide (rr'.getD 4 0 = o)).toNat := by
    simp (disch := omega) only [Expr.eval_mul, Expr.eval_eqB, Expr.eval_reg, getD_write_self,
      getD_write_ne, hj, h1]
  refine Triple.assign_of_small (i := 6) hW hg hs (by omega) (e ▸ (mul_le_of_le_one_right
    (Nat.zero_le v) (Bool.toNat_le _)).trans_lt (by omega)) (fun hs' => ?_) _ rfl
  rw [e] at hs' ⊢
  refine ⟨rfl, hs', fun j h₂ h₄ h₆ => by rw [getD_write_ne h₆, getD_write_ne h₆, hj j h₂ h₄ h₆],
    ?_⟩
  rw [getD_write_self, hkv r₀ hfa, hcy r₀ hfa]
  cases (descentCandidates read p N ζBits ηBits c margin r₀ (Y.curAt g₁ : ZMod P)).keep
    (r₀.group ℓ) k <;> simp [Nat.pos_iff_ne_zero]

/-! ### The route value -/

omit [Fact P.Prime] in
/-- **Loading the budget and a primitive of it**: load the budget of the frame into the local
register `2` and the value of the primitive `q` at the budget and the group code in `0` into the
local register `i`, followed by `st`. -/
private theorem budgetPrim_seq {q i : ℕ} {f : ℕ → ℕ → ℕ} {st : Stmt}
    {Post : List ℕ × List ℕ → Prop} (hq : PrimComputes Q q f) (hW : 8 * (2 * s + 1) ≤ W)
    {g₁ : List ℕ} {r₀ : DescentRow P} (hfa : FrameAt A Y r₀ g₁) (hg : width g₁ ≤ G)
    (hM : r₀.budget < 2 ^ s) {rr : List ℕ} (hr : Small 8 s rr) {ℓ : ℕ} (h0 : rr.getD 0 0 = ℓ)
    (hi : i < 8) (hv : f r₀.budget ℓ < 2 ^ s)
    (k : Small 8 s (write (write rr 2 r₀.budget) i (f r₀.budget ℓ)) →
      Q.Triple w W G n (· = (g₁, write (write rr 2 r₀.budget) i (f r₀.budget ℓ))) st Post) :
    Q.Triple w W G n (· = (g₁, rr))
      (.seq (.load 2 A.budget) (.seq (.prim i q [.reg 2, .reg 0]) st)) Post := by
  have hMg : g₁.getD A.budget 0 = r₀.budget := hfa.2.1
  refine Triple.load_seq_of_small (i := 2) hW hg hr (by omega) (hMg ▸ hM) fun hr₁ => ?_
  rw [hMg] at hr₁ ⊢
  have e : (Q.prim q).f ([Expr.reg 2, .reg 0].map (·.eval (write rr 2 r₀.budget)), w) =
      f r₀.budget ℓ := by
    simp only [hq, List.map_cons, List.map_nil, Expr.eval_reg, List.getD_cons_zero,
      List.getD_cons_succ, getD_write_self, getD_write_ne (show (0 : ℕ) ≠ 2 by omega), h0]
  refine Triple.prim_seq_of_small (i := i) hW hg hr₁ hi (e ▸ hv) fun hs => ?_
  rw [e] at hs ⊢
  exact k hs

omit [Fact P.Prime] in
/-- **The code of the step** of the candidate `k` of the group with code `ℓ` of a row: `2 * k + 1`
for an entry of the old list and `2 * e + 2` for the term `e`. -/
theorem routeCode_split (r : DescentRow P) (ℓ k : ℕ) :
    routeCode (some (CandidateRow.split r.cap (r.group ℓ) k)) =
      if k < CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups r.budget))
        (groups r.budget - 1 - ℓ) then 2 * k + 1
      else 2 * (k - CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups r.budget))
        (groups r.budget - 1 - ℓ)) + 2 := by
  simp only [DescentRow.cap, DescentRow.group]
  split_ifs with hk
  · rw [(CandidateRow.split_eq_iff (c := k) (r := .inl k)).mpr ⟨rfl, fun _ h => Sum.inl.inj h ▸ hk⟩]
    rfl
  · rw [(CandidateRow.split_eq_iff (r := .inr _)).mpr
      ⟨(Nat.add_sub_cancel' (Nat.le_of_not_lt hk)).symm, fun _ h => nomatch h⟩]
    rfl


open Classical in
/-- **The code of the step** of the candidate `k` in the local register `5`, below the number of
candidates `candCount` of the group in `0`: on registers that hold the frame of a row `r₀`, it
keeps them and answers, for every row whose frame they hold, the representative bit of `k` times
the code of its step. -/
private theorem repCodeBody_triple {Org : List ℕ → Prop} {ol rt mr : ℕ}
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hrt : RepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org rt mr)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + mr ≤ n) {g₁ : List ℕ}
    {r₀ : DescentRow P} (hfa : FrameAt A Y r₀ g₁) (hog : Org g₁) (hg : width g₁ ≤ G)
    (hM : r₀.budget < 2 ^ s)
    {rr : List ℕ} (hr : Small 8 s rr) {ℓ k : ℕ} (h0 : rr.getD 0 0 = ℓ) (h5 : rr.getD 5 0 = k)
    (hkm : k < candCount p N r₀.budget ℓ) (hms : 2 * candCount p N r₀.budget ℓ < 2 ^ s) :
    Q.Triple w W G n (· = (g₁, rr)) (repCodeBody A.budget ol rt) fun y => y.1 = g₁ ∧
        y.2.getD 0 0 < 2 ^ s ∧ ∀ r : DescentRow P, FrameAt A Y r g₁ → y.2.getD 0 0 =
          (decide (IsRep ((descentCandidates read p N ζBits ηBits c margin r
            (Y.curAt g₁ : ZMod P)).cand r.cap (r.group ℓ)) k)).toNat *
              routeCode (some (CandidateRow.split r.cap (r.group ℓ) k)) := by
  have hℓg : ℓ < groups r₀.budget := by_contra fun h => by simp [candCount, h] at hkm
  set oL := CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups r₀.budget))
    (groups r₀.budget - 1 - ℓ) with hoL
  have hoLm : oL ≤ candCount p N r₀.budget ℓ := by
    simp only [candCount, hℓg, ↓reduceIte, hoL, Nat.le_add_right]
  have hMg : g₁.getD A.budget 0 = r₀.budget := hfa.2.1
  have hargs : [Expr.reg 0, .reg 5].map (·.eval rr) = [ℓ, k] := by
    simp only [List.map_cons, List.map_nil, Expr.eval_reg, h0, h5]
  refine (Triple.seq (mid := fun y => ∃ v, y = (g₁, write rr 6 v) ∧ v < 2 ∧ Small 8 s y.2 ∧
      ∀ r : DescentRow P, FrameAt A Y r g₁ → v = (decide (IsRep ((descentCandidates read p N
        ζBits ηBits c margin r (Y.curAt g₁ : ZMod P)).cand r.cap (r.group ℓ)) k)).toNat)
    (Triple.call_of_call (i := 6) hW hn hargs (hrt g₁ ℓ k ⟨r₀, hfa⟩ hog hg
      (h0 ▸ hr.getD_lt 0) (h5 ▸ hr.getD_lt 5) (hMg ▸ hkm)) hr (by omega)
      fun g' v ⟨hg', hb⟩ _ =>
        have hv : v < 2 := (hb r₀ hfa).trans_lt (Bool.toNat_lt _)
        ⟨by omega, fun hs => ⟨v, by rw [hg'], hv, hs, hb⟩⟩)
    fun y ⟨v, hy, hv, hs, hb⟩ => ?_)
  subst hy
  refine (budgetPrim_seq hol hW hfa hg hM hs (by rw [getD_write_ne (by omega), h0]) (by omega)
    (show oL < 2 ^ s by omega) fun hs₂ => ?_) _ rfl
  have e : routeValueExpr.eval (write (write (write rr 6 v) 2 r₀.budget) 4 oL) =
      v * (if k < oL then 2 * k + 1 else 2 * (k - oL) + 2) := by
    rw [routeValueExpr, Expr.eval_mul, Expr.eval_iteB Expr.eval_ltB]
    simp (disch := omega) only [Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_reg,
      Expr.eval_const, getD_write_self, getD_write_ne, h5, decide_eq_true_eq]
  have hb' : v * (if k < oL then 2 * k + 1 else 2 * (k - oL) + 2) < 2 ^ s :=
    (mul_le_of_le_one_left (Nat.zero_le _) (by omega)).trans_lt (by split_ifs <;> omega)
  refine Triple.assign_of_small (i := 0) hW hg hs₂ (by omega) (e ▸ hb') fun _ => ?_
  refine ⟨rfl, by rwa [getD_write_self, e], fun r hfr => ?_⟩
  rw [e, getD_write_self, hb r hfr, routeCode_split, hfr.2.1.symm.trans hMg]


open Classical in
/-- **The route through the search of the row `r₀`**: for every row whose frame the registers
hold, the code of the route is that of the first candidate that passes the test of the search of
`r₀`, by `route_eq_find`, since the retention tests of the two rows agree. -/
private theorem route_eq_search {Org : List ℕ → Prop} {kp mk : ℕ}
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org kp mk)
    {g₁ : List ℕ} {r₀ r : DescentRow P} (hfa : FrameAt A Y r₀ g₁) (hfr : FrameAt A Y r g₁)
    (hog : Org g₁) (hg : width g₁ ≤ G)
    (hx : Y.curAt g₁ < P) {ℓ o : ℕ} (hℓ : ℓ < 2 ^ s) (hms : candCount p N r₀.budget ℓ < 2 ^ s) :
    routeCode ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route r
      (Y.curAt g₁) ℓ o) = if ((List.range (candCount p N r₀.budget ℓ)).find? fun k =>
        (descentCandidates read p N ζBits ηBits c margin r₀ (Y.curAt g₁ : ZMod P)).keep
          (r₀.group ℓ) k && decide (keepCount read p N ζBits ηBits c margin (Y.curAt g₁) r₀ ℓ k =
            o)).getD (candCount p N r₀.budget ℓ) < candCount p N r₀.budget ℓ then
      (decide (IsRep ((descentCandidates read p N ζBits ηBits c margin r
        (Y.curAt g₁ : ZMod P)).cand r.cap (r.group ℓ)) (((List.range (candCount p N r₀.budget
          ℓ)).find? fun k => (descentCandidates read p N ζBits ηBits c margin r₀
            (Y.curAt g₁ : ZMod P)).keep (r₀.group ℓ) k && decide (keepCount read p N ζBits ηBits
              c margin (Y.curAt g₁) r₀ ℓ k = o)).getD (candCount p N r₀.budget ℓ)))).toNat *
        routeCode (some (CandidateRow.split r.cap (r.group ℓ) (((List.range (candCount p N
          r₀.budget ℓ)).find? fun k => (descentCandidates read p N ζBits ηBits c margin r₀
            (Y.curAt g₁ : ZMod P)).keep (r₀.group ℓ) k && decide (keepCount read p N ζBits ηBits
              c margin (Y.curAt g₁) r₀ ℓ k = o)).getD (candCount p N r₀.budget ℓ))))
    else 0 := by
  have hbud : r.budget = r₀.budget := hfr.2.1.symm.trans hfa.2.1
  rw [← hbud]
  refine route_eq_find read p N ζBits ηBits c margin base low M₀ tokens admits K hx
    fun k hk' => ?_
  rw [hbud] at hk'
  have hagree : ∀ k' < 2 ^ s,
      (descentCandidates read p N ζBits ηBits c margin r₀ (Y.curAt g₁ : ZMod P)).keep
        (r₀.group ℓ) k' =
      (descentCandidates read p N ζBits ηBits c margin r (Y.curAt g₁ : ZMod P)).keep
        (r.group ℓ) k' := fun k' hk'' => keep_agree hk hfa hfr hog hg hℓ hk''
  have hkc : keepCount read p N ζBits ηBits c margin (Y.curAt g₁) r₀ ℓ k =
      keepCount read p N ζBits ηBits c margin (Y.curAt g₁) r ℓ k := by
    unfold keepCount
    exact congrArg card (filter_congr fun c' hc' => by
      rw [hagree c' ((mem_range.mp hc').trans (by omega))])
  rw [hagree k (by omega), hkc]

/-- **The route value** on `[ℓ, o]`: on registers that hold the frame of a row `r₀` whose values
fit the registers, with the number of candidates `cn` and the old length `ol` of a group as
primitives, it keeps the registers and answers the code of the route of the capped descent for
every row whose frame they hold. -/
theorem routeValueBody_triple {Org : List ℕ → Prop} {cn ol kp rt mk mr : ℕ}
    (hcn : PrimComputes Q cn (candCount p N))
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org kp mk)
    (hrt : RepCall (P := P) read p N ζBits ηBits c margin Q w W G s S A Y Org rt mr)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + max mk mr ≤ n) {g₁ : List ℕ}
    {r₀ : DescentRow P} (hfa : FrameAt A Y r₀ g₁) (hog : Org g₁) (hg : width g₁ ≤ G)
    (hx : Y.curAt g₁ < P)
    (hM : r₀.budget < 2 ^ s) {ℓ o : ℕ} (hℓ : ℓ < 2 ^ s) (ho : o < 2 ^ s)
    (hms : 2 * candCount p N r₀.budget ℓ < 2 ^ s) :
    Q.Triple w W G n (· = (g₁, [ℓ, o])) (routeValueBody A.budget cn ol kp rt) fun y =>
      y.1 = g₁ ∧ y.2.getD 0 0 < 2 ^ s ∧ ∀ r : DescentRow P, FrameAt A Y r g₁ → y.2.getD 0 0 =
        routeCode ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).route r
          (Y.curAt g₁) ℓ o) := by
  have hcs : candCount p N r₀.budget ℓ < 2 ^ s := by omega
  refine budgetPrim_seq hcn hW hfa hg hM ⟨by simp, by simp [hℓ, ho]⟩ (ℓ := ℓ) rfl (by omega) hcs
    fun hr₂ => ?_
  refine Triple.seq (Triple.search_small (C := 8) (a := 5) (z := 7) (t := 6)
    (m := candCount p N r₀.budget ℓ) (X := fun j => j = 2 ∨ j = 4 ∨ j = 6)
    (fun _ h => fits_of_small hW hg h) hr₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
    (fun _ _ h => by rw [Expr.eval_reg, h 3 (by omega) (by omega) (by omega), getD_write_self])
    fun k _ rr hrs hag hz => (selTestBody_triple (ℓ := ℓ) (o := o) hk hW (by omega) hfa hog hg hrs
      (hag 0 (by omega) (by omega) (by omega)) (hag 1 (by omega) (by omega) (by omega)) hz
      (by omega)).conseq (fun _ h => h)
      fun y ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, fun j hj => h₃ j (by omega) (by omega) (by omega), h₄⟩)
    fun ⟨g, rr⟩ ⟨hy1, hys, hyi, hy5⟩ => ?_
  obtain rfl : g₁ = g := hy1.symm
  have h₀ : rr.getD 0 0 = ℓ := hyi 0 (by omega) (by omega) (by omega)
  have h₃ : rr.getD 3 0 = candCount p N r₀.budget ℓ :=
    (hyi 3 (by omega) (by omega) (by omega)).trans (getD_write_self _ _ _)
  by_cases hkm : rr.getD 5 0 < candCount p N r₀.budget ℓ
  · refine (Triple.ite_of_lt (by rwa [Expr.eval_reg, Expr.eval_reg, h₃])
      ((repCodeBody_triple hol hrt hW (by omega) hfa hog hg hM hys h₀ rfl hkm hms).conseq
        (fun _ h => h)
        fun y ⟨h₁, h₂, h₄⟩ => ⟨h₁, h₂, fun r hfr => ?_⟩)) _ rfl
    rw [h₄ r hfr, route_eq_search hk hfa hfr hog hg hx hℓ hcs, ← hy5]
    simp only [hkm, ↓reduceIte]
  · have e : (write rr 0 ((Expr.const 0).eval rr)).getD 0 0 = 0 := by
      rw [getD_write_self, Expr.eval_const]
    refine (Triple.ite_of_ge (Nat.le_of_not_lt (by rwa [Expr.eval_reg, Expr.eval_reg, h₃]))
      (Triple.assign_of_small (i := 0) hW hg hys (by omega) (by simp) fun _ =>
        ⟨rfl, e ▸ Nat.two_pow_pos s, fun r hfr => ?_⟩)) _ rfl
    rw [route_eq_search hk hfa hfr hog hg hx hℓ hcs, ← hy5, e]
    simp only [hkm, ↓reduceIte]

/-- **The route value meets `RouteCall`**: a procedure `rv` with the body `routeValueBody` and the
specification `routeValueSpec` under the selection `sel` answers the code of the route of the
capped descent at registers that hold the frame of a row whose values fit. -/
theorem routeValue_routeCall {sel : ℕ → Spec} {Org : List ℕ → Prop} {rv cn ol kp rt mk mr nb : ℕ}
    (hS : sel rv = routeValueSpec (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits
      K G s A Y Org nb) (hbody : Q.body rv = routeValueBody A.budget cn ol kp rt)
    (hcn : PrimComputes Q cn (candCount p N))
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s (Spec.pick sel) A Y Org kp
      mk)
    (hrt : RepCall (P := P) read p N ζBits ηBits c margin Q w W G s (Spec.pick sel) A Y Org rt
      mr)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + max mk mr ≤ nb)
    (hfit : ∀ g₁ (r : DescentRow P), FrameAt A Y r g₁ → Org g₁ → width g₁ ≤ G → Y.curAt g₁ < P ∧
      r.budget < 2 ^ s ∧ ∀ ℓ, 2 * candCount p N r.budget ℓ < 2 ^ s) :
    RouteCall (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G s
      (Spec.pick sel) A Y Org rv nb := by
  intro g₁ a b ⟨r₀, hfa⟩ hog hg ha hb
  obtain ⟨hx, hM, hms⟩ := hfit g₁ r₀ hfa hog hg
  rw [Spec.pick_call, hS]
  refine ⟨fun _ => ?_, ⟨a, b, rfl, ⟨r₀, hfa⟩, hog, hg, ha, hb⟩, le_rfl, fun g' v hp => hp⟩
  rw [hbody]
  exact routeValueBody_triple hcn hol hk hrt hW hn hfa hog hg hx hM ha hb (hms a)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
