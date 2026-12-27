/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentRowSpec

/-!
# The move of a line of the capped descent and its undo

The move of a line (`upSpec`) and its undo (`backSpec`) depend on the kind of the line: a move
along a lower row (`lowLine`, or the left factor of a product), a guarded base move (exact), the
entry of a child row through the identity (`enterLine`), or through the parent vertex of a copy
(`copyLine`). A move along a lower row runs the tour of that row (`lowUpBody`, `lowBackBody`),
which needs the layout without the frame of the row, so the kind is decided first and the move
is a procedure of its own. This file gives the kind of a line from stored data
(`lineKindData`), the procedure that decides the kind and calls the move of that kind
(`kindDispatch`), and the proofs that the move and its undo meet their specifications from a
contract of the kind procedure and one contract of the move procedure of each kind.

## Main definitions

* `lineKindData`: the kind of a line from the stored data of a row.
* `kindDispatch`: call the kind procedure, then the move procedure of the kind.
* `KindCall`, `UpCall`, `BackCall`: the contracts of the kind procedure and of the move
  procedures of one kind.

## Main results

* `descentLine_eq_none_of_lineKindData`: kind `0` means that there is no line.
* `kindDispatch_triple`: the dispatch ends as the move procedure of the kind.
* `capUp_holdsAt`, `capBack_holdsAt`: the move of a line and its undo meet their specifications.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open NormalizedMoments

variable {P : ℕ} [Fact P.Prime] (p : EstimatorParams) (N M₀ : ℕ)

/-! ### The kind of a line from stored data -/

/-- **The kind of a line from stored data**: for the line of the term `e` of the group with code
`ℓ` of a row with the task `τ` and the budget `M`, `1` for a move along a lower row (`lowLine` or
a product), `2` for a guarded base move (exact), `3` for `enterLine`, `4` for `copyLine`, and `0`
if there is no line. -/
noncomputable def lineKindData (τ : RowTaskData concreteParams.m) (M ℓ e : ℕ) : ℕ :=
  let d := dyadicSlack (groups M) (groups M - 1 - ℓ)
  let D := Desc.ofNat concreteParams.m N d e
  let tb := D.budget τ.frame.a M d
  if ℓ < groups M ∧ M ≤ M₀ ∧ D.admissibleData p τ M d = true then
    match D.kind with
    | .exact => if D.right % N = 0 ∧ tb ≠ 0 then 2 else 0
    | .product => if (τ.kind.leftFactor concreteParams.k).isSome then 1 else 0
    | .copy _ _ => if D.right % N = 0 then 4 else 0
    | .prep => if τ.kind.masked τ.prep then
        (if D.right % N = 0 then (if τ.kind.isCorrection then 1 else 3) else 0)
      else 0
    | .direct => if D.right % N = 0 then 3 else 0
    | .neg => if D.right % N = 0 then 1 else 0
  else 0

omit [Fact P.Prime] in
/-- The kind of a line is at most `4`. -/
theorem lineKindData_le (τ : RowTaskData concreteParams.m) (M ℓ e : ℕ) :
    lineKindData p N M₀ τ M ℓ e ≤ 4 := by
  unfold lineKindData
  dsimp only
  repeat' split
  all_goals omega

variable {low : RowCallData concreteParams.m → Move ℕ} {base : Move ℕ}

/-- **Kind `0` means no line**: the capped descent has no line where the kind from stored data is
`0`. -/
theorem descentLine_eq_none_of_lineKindData {r : DescentRow P} {ℓ e : ℕ}
    (h0 : lineKindData p N M₀ (.ofTask r.task) r.budget ℓ e = 0) :
    descentLine p N base low M₀ r ℓ e = none := by
  unfold lineKindData at h0
  unfold descentLine DescentRow.slack DescentRow.group
  dsimp only at h0 ⊢
  simp only [Desc.admissibleData_ofTask] at h0
  by_cases h : ℓ < groups r.budget ∧ r.budget ≤ M₀ ∧
    (Desc.ofNat concreteParams.m N (dyadicSlack (groups r.budget) (groups r.budget - 1 - ℓ))
      e).Admissible p r.task r.budget (dyadicSlack (groups r.budget) (groups r.budget - 1 - ℓ))
  swap
  · exact ite_eq_right h
  rw [ite_eq_left h] at h0 ⊢
  cases hk : (Desc.ofNat concreteParams.m N (dyadicSlack (groups r.budget)
    (groups r.budget - 1 - ℓ)) e).kind <;> rw [hk] at h0
  case product =>
    simp only [RowTask.leftKind, RowTaskData.ofTask] at h0 ⊢
    cases hl : RowKind.leftFactor concreteParams.k r.task.kind <;> simp_all
  all_goals (repeat' split_ifs at h0) <;>
    simp_all [RowTaskData.ofTask, RowFrameData.ofFrame, RowTask.masked, RowKind.isCorrection]

/-! ### The dispatch on the kind -/

/-- **The dispatch on the kind**, with `m` arguments `as`: call the kind procedure `kd` on the
first two arguments into the register `m`, then answer `0` for kind `0`, and call the move
procedure `lu`, `xu`, `eu` or `cu` of kind `1` to `4` on the arguments otherwise. -/
def kindDispatch (m kd lu xu eu cu : ℕ) (as : List Expr) : Stmt :=
  .seq (.call m kd [.reg 0, .reg 1])
    (.ite (.reg m) (.const 1) (.assign 0 (.const 0))
      (.ite (.reg m) (.const 2) (.call 0 lu as)
        (.ite (.reg m) (.const 3) (.call 0 xu as)
          (.ite (.reg m) (.const 4) (.call 0 eu as) (.call 0 cu as)))))

variable {Q : WithCalls} {w : List Bool} {W G s n : ℕ} {S : Spec}

/-- **The dispatch on the kind ends as the move procedure of the kind**: from the arguments `r`
with the kind `κ` of the kind procedure, the dispatch gives `Φ` if kind `0` gives it with the
value `0` at the same registers, and the move procedure of each kind `1` to `4` gives it, with
values below `2 ^ s`. -/
theorem kindDispatch_triple {m kd lu xu eu cu mk mu κ : ℕ} {as : List Expr} {g r : List ℕ}
    {Φ : List ℕ → ℕ → Prop} (hW : (m + 1) * (2 * s + 1) ≤ W)
    (hn : (m + 1) * (2 * s + 1) + 1 + max mk mu ≤ n) (hr : Small m s r)
    (hargs : ∀ v, as.map (·.eval (write r m v)) = r)
    (hk : S.Call Q w W G kd g [r.getD 0 0, r.getD 1 0] mk fun g' v => g' = g ∧ v = κ)
    (hκ : κ ≤ 4) (hs : 4 < 2 ^ s) (hv : ∀ g' v, Φ g' v → v < 2 ^ s) (h0 : κ = 0 → Φ g 0)
    (h1 : κ = 1 → S.Call Q w W G lu g r mu Φ) (h2 : κ = 2 → S.Call Q w W G xu g r mu Φ)
    (h3 : κ = 3 → S.Call Q w W G eu g r mu Φ) (h4 : κ = 4 → S.Call Q w W G cu g r mu Φ) :
    Q.Triple w W G n (· = (g, r)) (kindDispatch m kd lu xu eu cu as)
      fun y => Φ y.1 (y.2.getD 0 0) := by
  have hg := (hk.width_le).1
  have hr' : Small (m + 1) s r := ⟨hr.1.trans (Nat.le_succ m), hr.2⟩
  have hnk : (m + 1) * (2 * s + 1) + 1 + mk ≤ n :=
    (Nat.add_le_add_left (le_max_left _ _) _).trans hn
  have hnu : (m + 1) * (2 * s + 1) + 1 + mu ≤ n :=
    (Nat.add_le_add_left (le_max_right _ _) _).trans hn
  have hkargs : [Expr.reg 0, .reg 1].map (·.eval r) = [r.getD 0 0, r.getD 1 0] := rfl
  unfold kindDispatch
  have hr₁ : Small (m + 1) s (write r m κ) := hr'.write (by omega) (by omega)
  refine Triple.seq (mid := (· = (g, write r m κ)))
    (Triple.call_of_small_of_call (i := m) hW hnk hkargs hk hg hr' (by omega)
      fun g' v ⟨hg', hv⟩ => ⟨hg' ▸ hg, by omega, fun _ => by rw [hg', hv]⟩) ?_
  have hm' : (Expr.reg m).eval (write r m κ) = κ := getD_write_self _ _ _
  have hlast := fun u (hC : S.Call Q w W G u g r mu Φ) =>
    Triple.call_of_call (i := 0) (Q := fun y => Φ y.1 (y.2.getD 0 0)) hW hnu (hargs κ) hC hr₁
      (Nat.succ_pos m) fun g' v hΦ _ =>
      ⟨hv g' v hΦ, fun _ => by simpa only [getD_write_self] using hΦ⟩
  rcases (by omega : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 ∨ κ = 4) with rfl | rfl | rfl | rfl | rfl
  · refine Triple.ite_of_lt (by simp [hm']) (Triple.assign_of_small (i := 0) hW hg hr₁
      (by omega) (Nat.two_pow_pos s) fun _ => ?_)
    simpa only [getD_write_self, Expr.eval_const] using h0 rfl
  · exact Triple.ite_of_ge (by simp [hm']) (Triple.ite_of_lt (by simp [hm']) (hlast _ (h1 rfl)))
  · exact Triple.ite_of_ge (by simp [hm']) (Triple.ite_of_ge (by simp [hm'])
      (Triple.ite_of_lt (by simp [hm']) (hlast _ (h2 rfl))))
  · exact Triple.ite_of_ge (by simp [hm']) (Triple.ite_of_ge (by simp [hm'])
      (Triple.ite_of_ge (by simp [hm']) (Triple.ite_of_lt (by simp [hm']) (hlast _ (h3 rfl)))))
  · exact Triple.ite_of_ge (by simp [hm']) (Triple.ite_of_ge (by simp [hm'])
      (Triple.ite_of_ge (by simp [hm']) (Triple.ite_of_ge (by simp [hm']) (hlast _ (h4 rfl)))))

/-! ### The kind of the line of a node -/

/-- The kind of the line of the term `e` of the group with code `ℓ` of the row of the records
`rs`, from stored data (`lineKindData`), and `0` if there is no such row. -/
noncomputable def kindAt (D : PositionDescent (DescentRow P) ℕ) (root : DescentRow P)
    (rs : List Record) (ℓ e : ℕ) : ℕ :=
  ((D.row root rs).map fun r => lineKindData p N M₀ (.ofTask r.task) r.budget ℓ e).getD 0

omit [Fact P.Prime] in
/-- The kind of the line of a node is at most `4`. -/
theorem kindAt_le (D : PositionDescent (DescentRow P) ℕ) (root : DescentRow P)
    (rs : List Record) (ℓ e : ℕ) : kindAt p N M₀ D root rs ℓ e ≤ 4 := by
  unfold kindAt
  cases D.row root rs
  · exact Nat.zero_le 4
  · exact lineKindData_le p N M₀ _ _ _ _

variable {read : DescriptorRead concreteParams.m} {ζBits ηBits c margin : ℕ} {tokens : ℕ}
  {admits : ℕ → ℕ → Bool} {K : ℕ}

/-- **Kind `0` means no line** at a node of the capped descent. -/
theorem lineAt_eq_none_of_kindAt {root : DescentRow P} {rs : List Record} {ℓ e : ℕ}
    (h : kindAt p N M₀ (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K)
      root rs ℓ e = 0) :
    (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).lineAt root rs ℓ e =
      none := by
  unfold kindAt at h
  unfold lineAt
  cases hr : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).row root rs
  · rfl
  · rw [hr, Option.map_some, Option.getD_some] at h
    exact descentLine_eq_none_of_lineKindData p N M₀ h

/-! ### The contracts of the kind and of the moves -/

/-- The nodes of the undone move of a line with the record `rc` in the row of the records `rs`:
the arrived node, or the first walk node of the child row (`backSpec`). -/
def BackNode (k : Node) (rs : List Record) (rc : Record) (ch d : ℕ) : Prop :=
  (k = .arrived rs rc ∧ ch = 1 ∧ d = 0) ∨ (∃ o, k = .walk (rc :: rs) 0 o ∧ ch = o + 2 ∧ d = 1)

section Contracts

variable (Q w W G s S) (D : PositionDescent (DescentRow P) ℕ) (root : DescentRow P)
  (Lb : ℕ → Prop) (Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop) (node B : ℕ)

/-- **The contract of the kind procedure** `kd` at the nodes `R`: at a legal state `(x, k)` in
the layout `Rb` with `R k rs ℓ e`, `kd` on `[ℓ, e]` keeps the global registers and answers the
kind of the line (`kindAt`), within the budget `m`. -/
def KindCall (R : Node → List Record → ℕ → ℕ → Prop) (kd m : ℕ) : Prop :=
  ∀ g x k rs ℓ e, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) →
    R k rs ℓ e → S.Call Q w W G kd g [ℓ, e] m fun g' v => g' = g ∧ v = kindAt p N M₀ D root rs ℓ e

/-- **The contract of the move procedure** `u` of the lines of kind `κ`: at a legal chosen node
whose line has kind `κ`, `u` on `[ℓ, e]` ends as `upSpec` says, within the budget `m`. -/
def UpCall (κ u m : ℕ) : Prop :=
  ∀ g x rs ℓ e, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, .chosen rs ℓ e) →
    D.Legal root Lb (x, .chosen rs ℓ e) → kindAt p N M₀ D root rs ℓ e = κ →
      S.Call Q w W G u g [ℓ, e] m fun g' v => v < 2 ^ s ∧
        Moved (Rb (g.getD · 0)) node g g' v
          ((D.lineAt root rs ℓ e).bind fun l => l.move.up l.port x)

/-- **The contract of the undo procedure** `u` of the lines of kind `κ`: at a legal node of the
undone move (`BackNode`) whose line has kind `κ`, `u` on `[ℓ, e, u, ch, d]` ends as `backSpec`
says, within the budget `m`. -/
def BackCall (κ u m : ℕ) : Prop :=
  ∀ g x k rs rc ch d, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) →
    D.Legal root Lb (x, k) → BackNode k rs rc ch d → kindAt p N M₀ D root rs rc.code rc.term = κ →
      S.Call Q w W G u g [rc.code, rc.term, rc.token, ch, d] m fun g' v =>
        Moved (Rb (g.getD · 0)) node g g' v
          ((D.backAt root rs rc.code rc.term rc.token ch x).map ((0, ·)))

end Contracts

/-! ### The move of a line and its undo -/

variable {root : DescentRow P} {Lb : ℕ → Prop} {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {node B : ℕ}
  {kd lu xu eu cu mk mu q : ℕ} {nRow : List Record → ℕ → ℕ}

/-- **The move of a line of the capped descent meets its specification**, by the dispatch on the
kind of the line (`kindDispatch`) at a legal chosen node, from the contracts of the kind procedure
and of the move procedure of each kind, on arguments that fit the registers, in a layout `Rb` that
determines the cursor. -/
theorem capUp_holdsAt (hB : 7 ≤ B)
    (hkd : KindCall p N M₀ Q w W G S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B (fun k rs ℓ e => k = .chosen rs ℓ e) kd mk)
    (h1 : UpCall p N M₀ Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B 1 lu mu)
    (h2 : UpCall p N M₀ Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B 2 xu mu)
    (h3 : UpCall p N M₀ Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B 3 eu mu)
    (h4 : UpCall p N M₀ Q w W G s S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B 4 cu mu)
    (hx : ∀ f g x x', Rb f g x → Rb f g x' → x = x')
    (hsm : ∀ x rs ℓ e, (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K).Legal root Lb (x, .chosen rs ℓ e) → ℓ < 2 ^ s ∧ e < 2 ^ s) (hs : 4 < 2 ^ s)
    (hW : 3 * (2 * s + 1) ≤ W) (hn : ∀ rs ℓ, 3 * (2 * s + 1) + 1 + max mk mu ≤ nRow rs ℓ)
    (hq : Q.body q = kindDispatch 2 kd lu xu eu cu [.reg 0, .reg 1]) (g args : List ℕ) :
    ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).upSpec root Lb Rb
      node B nRow).HoldsAt Q w W G q g args := by
  rintro ⟨x, k, hR, hz, rs, ℓ, e, rfl, rfl⟩
  obtain ⟨hℓ, he⟩ := hsm x rs ℓ e hz
  have hk := hkd g x _ rs ℓ e hR hz rfl
  simp only [upSpec, rowSpec, heldNode_eq hB hR.2, hq]
  refine (kindDispatch_triple (m := 2) (κ := kindAt p N M₀ (capDescent read p N ζBits ηBits c
      margin base low M₀ tokens admits K) root rs ℓ e) hW (hn rs ℓ)
    ⟨by simp, by simp [hℓ, he]⟩ (fun _ => rfl) hk (kindAt_le _ _ _ _ _ _ _ _) hs (fun _ _ h => h.1)
    (fun h => by simp [lineAt_eq_none_of_kindAt p N M₀ h, Moved])
    (h1 g x rs ℓ e hR hz) (h2 g x rs ℓ e hR hz) (h3 g x rs ℓ e hR hz)
    (h4 g x rs ℓ e hR hz)).conseq (fun _ h => h) fun y hy => ?_
  rintro x' k' hR' - - rs' ℓ' e' hk'
  obtain rfl := pk_injective hB (hR'.2.symm.trans hR.2)
  obtain ⟨rfl, rfl, rfl⟩ : rs = rs' ∧ ℓ = ℓ' ∧ e = e' := by simpa using hk'
  rw [show x' = x from hx _ _ _ _ hR'.1 hR.1]
  exact hy.2

/-- The value of a move whose option has the port `0` is at most `1`. -/
private theorem Moved.le_one_of_map {σ : Type} {Rb' : List ℕ → σ → Prop} {node : ℕ}
    {g g' : List ℕ} {v : ℕ} {o : Option σ} (h : Moved Rb' node g g' v (o.map ((0, ·)))) :
    v ≤ 1 := by
  cases o <;> simp only [Option.map, Moved] at h <;> omega

/-- A node of the undone move determines the row, the record and the two numbers. -/
theorem BackNode.unique {k : Node} {rs rs' : List Record} {rc rc' : Record} {ch ch' d d' : ℕ}
    (h : BackNode k rs rc ch d) (h' : BackNode k rs' rc' ch' d') :
    rs' = rs ∧ rc' = rc ∧ ch' = ch ∧ d' = d := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ <;>
    rcases h' with ⟨h, rfl, rfl⟩ | ⟨o', h, rfl, rfl⟩ <;> simp_all

/-- **The undone move of a line of the capped descent meets its specification**, by the dispatch
on the kind of the line (`kindDispatch`) at a legal node of the undone move, from the contracts
of the kind procedure and of the undo procedure of each kind, on arguments that fit the
registers, in a layout `Rb` that determines the cursor. -/
theorem capBack_holdsAt (hB : 7 ≤ B)
    (hkd : KindCall p N M₀ Q w W G S (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K) root Lb Rb node B (fun k rs ℓ e => ∃ rc ch d, BackNode k rs rc ch d ∧
        ℓ = rc.code ∧ e = rc.term) kd mk)
    (h1 : BackCall p N M₀ Q w W G S (capDescent read p N ζBits ηBits c margin base low M₀
      tokens admits K) root Lb Rb node B 1 lu mu)
    (h2 : BackCall p N M₀ Q w W G S (capDescent read p N ζBits ηBits c margin base low M₀
      tokens admits K) root Lb Rb node B 2 xu mu)
    (h3 : BackCall p N M₀ Q w W G S (capDescent read p N ζBits ηBits c margin base low M₀
      tokens admits K) root Lb Rb node B 3 eu mu)
    (h4 : BackCall p N M₀ Q w W G S (capDescent read p N ζBits ηBits c margin base low M₀
      tokens admits K) root Lb Rb node B 4 cu mu)
    (hx : ∀ f g x x', Rb f g x → Rb f g x' → x = x')
    (hsm : ∀ x k rs rc ch d, (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      admits K).Legal root Lb (x, k) → BackNode k rs rc ch d →
        ∀ v ∈ [rc.code, rc.term, rc.token, ch, d], v < 2 ^ s) (hs : 4 < 2 ^ s)
    (hW : 6 * (2 * s + 1) ≤ W) (hn : ∀ rs ℓ, 6 * (2 * s + 1) + 1 + max mk mu ≤ nRow rs ℓ)
    (hq : Q.body q = kindDispatch 5 kd lu xu eu cu [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4])
    (g args : List ℕ) :
    ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).backSpec root Lb Rb
      node B nRow).HoldsAt Q w W G q g args := by
  rintro ⟨x, k, hR, hz, rs, rc, ch, d, hk, rfl⟩
  have hkc := hkd g x k rs rc.code rc.term hR hz ⟨rc, ch, d, hk, rfl, rfl⟩
  simp only [backSpec, rowSpec, heldNode_eq hB hR.2, hq]
  refine Triple.mono ((kindDispatch_triple (m := 5)
    (as := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4]) hW (hn rs rc.code)
    ⟨by simp, hsm x k rs rc ch d hz hk⟩ (fun _ => rfl) hkc (kindAt_le _ _ _ _ _ _ _ _) hs
    (fun _ _ h => (Moved.le_one_of_map h).trans_lt (by omega))
    (fun h => by simp [backAt, lineAt_eq_none_of_kindAt p N M₀ h, Moved])
    (h1 g x k rs rc ch d hR hz hk) (h2 g x k rs rc ch d hR hz hk) (h3 g x k rs rc ch d hR hz hk)
    (h4 g x k rs rc ch d hR hz hk)).conseq (fun _ h => h) fun y hy => ?_) ?_
  · rintro x' k' hR' - - rs' rc' ch' d' hk'
    obtain rfl := pk_injective hB (hR'.2.symm.trans hR.2)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := BackNode.unique (k := k') hk hk'
    rwa [show x' = x from hx _ _ _ _ hR'.1 hR.1]
  · rcases hk with ⟨rfl, -⟩ | ⟨o, rfl, -⟩ <;> exact le_rfl

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
