/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRouteValue
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentRep
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedCandPos

/-!
# The representative test of the capped descent in a frame

The route value (`routeValueBody`) asks the representative test `rt` (`RepCall`) inside the frame
of a row. W7's test of the positions of the candidates (`PositionDescent.repSpec`) runs in the
layout of the descent tour at the walk node of the group, and that layout has zeros in the frame
registers. So the test leaves the frame for the layout it came from (`FrameOrigin`): it clears the
frame, writes the walk node of the group to the node register, asks the test of the positions
(the contract `RepAtCall`), writes the node back, and writes the frame again. The answer is the
representative bit of the candidate rows, by `capDescent_isRep_iff`.

## Main definitions

* `walkCode`: the packed walk node of a group at the records of a packed node.
* `RepAtCall`: the contract of the test of the positions at a walk node of the layout.
* `capRepTestBody`: the test in a frame.
* `repTestSpec`: the specification of the test in the frame.

## Main results

* `repTest_repCall`: a procedure with the body `capRepTestBody` meets `RepCall`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open NormalizedMoments

variable {P : ℕ} [Fact P.Prime]

/-! ### Walk nodes -/

variable {ρ : Type}

open scoped Classical in
/-- **The packed walk node of the group `a`** at the records of the node that `code` packs, with
the number `0`. -/
noncomputable def walkCode (D : PositionDescent ρ ℕ) (root : ρ) (B code a : ℕ) : ℕ :=
  D.pk root B (.walk (D.heldNode root B 0 [code]).records a 0)

theorem walkCode_pk {D : PositionDescent ρ ℕ} {root : ρ} {B : ℕ} (hB : 7 ≤ B) (k : Node)
    (a : ℕ) : walkCode D root B (D.pk root B k) a = D.pk root B (.walk k.records a 0) := by
  rw [walkCode, heldNode_eq hB (k := k) rfl]

/-! ### The test of the positions in the layout -/

section Layout

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (base : Move ℕ) (low : RowCallData concreteParams.m → Move ℕ)
  (M₀ tokens : ℕ) (admits : ℕ → ℕ → Bool) (K : ℕ) (Q : WithCalls) (w : List Bool) (W G : ℕ)
  (S : Spec) (root : DescentRow P) (Lb : ℕ → Prop) (Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop)
  (node B : ℕ)

local notation "𝒟" => capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K

open Classical in
/-- **The contract of the test of the positions** `rep` at a walk node of the layout: at a legal
state `(x, walk rs ℓ o)` in the layout `Rb`, on a candidate `k` of the group and the old length of
the group, it keeps the registers and answers whether `k` is a representative of the positions
of the candidates (`PositionDescent.candPos`), within the budget `m`. W7's test
(`PositionDescent.repSpec`) meets it in the layout of the visits (layer 14h-4). -/
def RepAtCall (rep m : ℕ) : Prop :=
  ∀ g x rs ℓ o (r : DescentRow P) k, EdgeR (Rb (g.getD · 0)) node ((𝒟).pk root B) g
    (x, .walk rs ℓ o) → (𝒟).Legal root Lb (x, .walk rs ℓ o) → (𝒟).row root rs = some r →
    k < (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap (r.group ℓ) →
    width g ≤ G → S.Call Q w W G rep g [k, CandidateRow.oldLen r.cap (r.group ℓ)] m fun g' v =>
      g' = g ∧ v = (decide (IsRep ((𝒟).candPos root x rs ℓ (CandidateRow.oldLen r.cap (r.group ℓ)))
        k)).toNat

end Layout

/-- **The representative test in a frame** on `[a, k]`: load the budget from `bu`, ask the old
length of the group `ol` into `3`, clear the frame (`cl`), run the test in the layout, write the
frame again (`fr`), and answer the bit. The test in the layout saves the node register into `4`,
writes the walk node of the group there (the primitive `wk`), asks the test of the positions
`rep` on the candidate and the old length into `5`, and writes the node back. -/
def capRepTestBody (bu ol node wk rep cl fr : ℕ) : Stmt :=
  .seq (.load 2 bu) (.seq (.prim 3 ol [.reg 2, .reg 0]) (.seq (.call 4 cl [])
    (.seq (.seq (.load 4 node) (.seq (.prim 5 wk [.reg 4, .reg 0]) (.seq (.store node (.reg 5))
      (.seq (.call 5 rep [.reg 1, .reg 3]) (.store node (.reg 4))))))
      (.seq (.call 6 fr []) (.assign 0 (.reg 5))))))

/-! ### The test in the layout and in the frame -/

section Test

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (base : Move ℕ) (low : RowCallData concreteParams.m → Move ℕ)
  (M₀ tokens : ℕ) (admits : ℕ → ℕ → Bool) (K : ℕ) (G s : ℕ) (A : RowArgIdx)

open Classical in
/-- **The specification of the representative test** on `[a, k]` in registers that hold the frame
of a row and have the origin `Org`, for a candidate `k` of the group `a`: the registers stay, and
the value is the representative bit of `k` among the candidates of the group, for every row whose
frame they hold, within the budget `nb`. -/
def repTestSpec (Y : RowCallIdx) (Org : List ℕ → Prop) (nb : ℕ) : Spec where
  pre _ g args := ∃ a k, args = [a, k] ∧ (∃ r : DescentRow P, FrameAt A Y r g) ∧ Org g ∧
    width g ≤ G ∧ a < 2 ^ s ∧ k < 2 ^ s ∧ k < candCount p N (g.getD A.budget 0) a
  post _ g args g' v := g' = g ∧ ∀ r : DescentRow P, FrameAt A Y r g →
    v = (decide (IsRep ((descentCandidates read p N ζBits ηBits c margin r
      (Y.curAt g : ZMod P)).cand r.cap (r.group (args.getD 0 0))) (args.getD 1 0))).toNat
  need _ _ _ := nb

variable {read p N ζBits ηBits c margin base low M₀ tokens admits K G s A}
variable {Q : WithCalls} {w : List Bool} {W n : ℕ} {S : Spec} {root : DescentRow P}
  {Lb : ℕ → Prop} {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {node B : ℕ} {Y : RowCallIdx}

local notation "𝒟" => capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K

open Classical in
/-- **The test in the layout answers the representative bit of the positions**: at a legal state
`(x, k₀)` of the layout `Rb` whose records replay to the row `r`, with the group code `ℓ`, a
candidate of the group and the old length in the local registers `0`, `1`, `3`, the test keeps
the global registers and leaves the bit in `5`. Writing the packing of a legal node into the node
register at a legal state keeps the layout and fits the width (`hRbn`), and the packed legal nodes
fit the registers. -/
private theorem repLayoutBody_triple {wk rep m : ℕ}
    (hwk : PrimComputes Q wk (walkCode 𝒟 root B))
    (hrep : RepAtCall read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G S root Lb
      Rb node B rep m)
    (hRbn : ∀ g x k k', EdgeR (Rb (g.getD · 0)) node ((𝒟).pk root B) g (x, k) →
      (𝒟).Legal root Lb (x, k) → (𝒟).NodeLegal root k' →
      Rb ((write g node ((𝒟).pk root B k')).getD · 0) (write g node ((𝒟).pk root B k')) x ∧
        width (write g node ((𝒟).pk root B k')) ≤ G)
    (hnL : ∀ f g x, Rb f g x → node < g.length)
    (hpk : ∀ k, (𝒟).NodeLegal root k → (𝒟).pk root B k < 2 ^ s) (hB : 7 ≤ B)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + m ≤ n) {g : List ℕ} {x : ℕ}
    {k₀ : Node} {r : DescentRow P} (hR : EdgeR (Rb (g.getD · 0)) node ((𝒟).pk root B) g (x, k₀))
    (hz : (𝒟).Legal root Lb (x, k₀)) (hrow : (𝒟).row root k₀.records = some r) (hg : width g ≤ G)
    {rr : List ℕ} (hr : Small 8 s rr) {ℓ k : ℕ} (h0 : rr.getD 0 0 = ℓ) (h1 : rr.getD 1 0 = k)
    (h3 : rr.getD 3 0 = CandidateRow.oldLen r.cap (r.group ℓ)) (hℓ : ℓ < groups r.budget)
    (hk : k < (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
      (r.group ℓ)) :
    Q.Triple w W G n (· = (g, rr)) (.seq (.load 4 node) (.seq (.prim 5 wk [.reg 4, .reg 0])
      (.seq (.store node (.reg 5)) (.seq (.call 5 rep [.reg 1, .reg 3]) (.store node (.reg 4))))))
      fun y => y.1 = g ∧
      Small 8 s y.2 ∧ y.2.getD 5 0 = (decide (IsRep ((𝒟).candPos root x k₀.records ℓ
        (CandidateRow.oldLen r.cap (r.group ℓ))) k)).toNat := by
  have hc : g.getD node 0 = (𝒟).pk root B k₀ := hR.2
  set kw : Node := .walk k₀.records ℓ 0
  have hzw : (𝒟).Legal root Lb (x, kw) := ⟨hz.1, stack_records hz.2, r, hrow, hℓ,
    by simp [capDescent, cappedDescent, DescentRow.cap, compatibleCapacity]⟩
  have hs2 : 2 ≤ 2 ^ s := by
    have := pk_eq (D := 𝒟) (root := root) (B := B) (k := kw) (c := 2) (fun _ => nofun) rfl rfl rfl
    have := hpk kw hzw.2
    omega
  have e₅ : walkCode 𝒟 root B (g.getD node 0) ℓ = (𝒟).pk root B kw := by
    rw [hc, walkCode_pk hB]
  refine Triple.loadPrim_seq_of_small hwk hW hg hr (by omega) (by omega) (by omega) rfl h0
    (hc ▸ hpk k₀ hz.2) (e₅ ▸ hpk kw hzw.2) fun hr₂ => ?_
  rw [e₅] at hr₂ ⊢
  set r₂ := write (write rr 4 (g.getD node 0)) 5 ((𝒟).pk root B kw)
  have ev : (Expr.reg 5).eval r₂ = (𝒟).pk root B kw := by rw [Expr.eval_reg, getD_write_self]
  obtain ⟨hRw, hgw⟩ := hRbn g x k₀ kw hR hz hzw.2
  refine Triple.store_seq_of_small hW hg (ev ▸ hgw) hr₂ ?_
  rw [ev]
  have hRw' : EdgeR (Rb ((write g node ((𝒟).pk root B kw)).getD · 0)) node ((𝒟).pk root B)
      (write g node ((𝒟).pk root B kw)) (x, kw) := ⟨hRw, getD_write_self _ _ _⟩
  have hargs : [Expr.reg 1, .reg 3].map (·.eval r₂) =
      [k, CandidateRow.oldLen r.cap (r.group ℓ)] := by
    simp only [List.map_cons, List.map_nil, Expr.eval_reg, r₂]
    rw [getD_write_ne (by omega), getD_write_ne (by omega), getD_write_ne (by omega),
      getD_write_ne (by omega), h1, h3]
  set v := (decide (IsRep ((𝒟).candPos root x k₀.records ℓ
    (CandidateRow.oldLen r.cap (r.group ℓ))) k)).toNat
  have hv2 : v < 2 ^ s := (Bool.toNat_le _).trans_lt hs2
  refine Triple.seq (mid := fun y => y = (write g node ((𝒟).pk root B kw), write r₂ 5 v) ∧
      Small 8 s y.2) (Triple.call_of_call (i := 5) hW hn hargs
    (hrep _ x _ ℓ 0 r k hRw' hzw hrow hk hgw) hr₂ (by omega) fun g' v' ⟨hg', hv⟩ _ =>
      ⟨hv ▸ hv2, fun hs => ⟨by rw [hg', hv], hv ▸ hs⟩⟩) fun y ⟨hy, hys⟩ => ?_
  subst hy
  have e4 : (Expr.reg 4).eval (write r₂ 5 v) = (𝒟).pk root B k₀ := by
    rw [Expr.eval_reg, getD_write_ne (by omega), getD_write_ne (by omega), getD_write_self, hc]
  refine Triple.store (fun g₃ r₃ h => ?_) _ rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hgg : write (write g node ((𝒟).pk root B kw)) node ((Expr.reg 4).eval (write r₂ 5 v)) =
      g := by
    rw [write_write, e4, ← hc, write_getD_self (hnL _ _ _ hR.1)]
  rw [hgg]
  exact ⟨fits_of_small hW hgw hys, fits_of_small hW hg hys, rfl, hys, getD_write_self _ _ _⟩

open Classical in
/-- **The test in a frame answers the representative bit of the positions**: in registers `g₁`
that hold the frame of the row `r` of the records of a legal state `(x, k₀)` of the layout, as the
frame procedure `fr` writes them from the registers `g` of that state and the clearing procedure
`cl` leads back to `g`, the test on a group code `a` and a candidate `k` of the group keeps `g₁`
and answers the representative bit of `k` among the positions of the candidates. -/
theorem capRepTestBody_triple {ol wk rep cl fr m m₁ m₃ : ℕ}
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hwk : PrimComputes Q wk (walkCode 𝒟 root B))
    (hrep : RepAtCall read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G S root Lb
      Rb node B rep m)
    (hRbn : ∀ g x k k', EdgeR (Rb (g.getD · 0)) node ((𝒟).pk root B) g (x, k) →
      (𝒟).Legal root Lb (x, k) → (𝒟).NodeLegal root k' →
      Rb ((write g node ((𝒟).pk root B k')).getD · 0) (write g node ((𝒟).pk root B k')) x ∧
        width (write g node ((𝒟).pk root B k')) ≤ G)
    (hnL : ∀ f g x, Rb f g x → node < g.length)
    (hpk : ∀ k, (𝒟).NodeLegal root k → (𝒟).pk root B k < 2 ^ s) (hB : 7 ≤ B)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + max m (max m₁ m₃) ≤ n)
    {g g₁ : List ℕ} {x : ℕ} {k₀ : Node} {r : DescentRow P}
    (hR : EdgeR (Rb (g.getD · 0)) node ((𝒟).pk root B) g (x, k₀))
    (hz : (𝒟).Legal root Lb (x, k₀)) (hrow : (𝒟).row root k₀.records = some r)
    (hfa : FrameAt A Y r g₁)
    (hfr : S.Call Q w W G fr g [] m₁ fun g' v => g' = g₁ ∧ v < 2 ^ s)
    (hcl : S.Call Q w W G cl g₁ [] m₃ fun g' v => g' = g ∧ v < 2 ^ s) (hM : r.budget < 2 ^ s)
    {a k : ℕ} (ha : a < 2 ^ s) (hk2 : k < 2 ^ s)
    (hoL : CandidateRow.oldLen r.cap (r.group a) < 2 ^ s) (hℓ : a < groups r.budget)
    (hk : k < (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
      (r.group a)) :
    Q.Triple w W G n (· = (g₁, [a, k])) (capRepTestBody A.budget ol node wk rep cl fr) fun y =>
      y.1 = g₁ ∧ y.2.getD 0 0 = (decide (IsRep ((𝒟).candPos root x k₀.records a
        (CandidateRow.oldLen r.cap (r.group a))) k)).toNat := by
  obtain ⟨hg, hg₁⟩ := hfr.width_le
  have hr : Small 8 s [a, k] := ⟨by simp, by simp [ha, hk2]⟩
  set oL := CandidateRow.oldLen r.cap (r.group a)
  refine Triple.loadPrim_seq_of_small hol hW hg₁ hr (by omega) (by omega) (by omega) hfa.2.1
    (y := a) rfl hM hoL fun hr₂ => ?_
  change Small 8 s (write (write [a, k] 2 r.budget) 3 oL) at hr₂
  change Q.Triple w W G n (· = (g₁, write (write [a, k] 2 r.budget) 3 oL)) _ _
  set r₂ := write (write [a, k] 2 r.budget) 3 oL
  have hm : 8 * (2 * s + 1) + 1 + m ≤ n := by omega
  have hm₁ : 8 * (2 * s + 1) + 1 + m₁ ≤ n := by omega
  have hm₃ : 8 * (2 * s + 1) + 1 + m₃ ≤ n := by omega
  refine Triple.seq (mid := fun y => ∃ v, y = (g, write r₂ 4 v) ∧ Small 8 s y.2)
    (Triple.call_of_call (i := 4) (vals := []) hW hm₃ rfl hcl hr₂ (by omega)
      fun g' v ⟨hg', hv⟩ _ => ⟨hv, fun hs => ⟨v, by rw [hg'], hs⟩⟩)
    fun y ⟨v, hy, hys⟩ => ?_
  subst hy
  have h0 : (write r₂ 4 v).getD 0 0 = a := by
    rw [getD_write_ne (by omega), getD_write_ne (by omega), getD_write_ne (by omega)]
    rfl
  have h1 : (write r₂ 4 v).getD 1 0 = k := by
    rw [getD_write_ne (by omega), getD_write_ne (by omega), getD_write_ne (by omega)]
    rfl
  have h3 : (write r₂ 4 v).getD 3 0 = oL := by rw [getD_write_ne (by omega), getD_write_self]
  refine (Triple.seq (mid := fun y => y.1 = g ∧ Small 8 s y.2 ∧ y.2.getD 5 0 =
      (decide (IsRep ((𝒟).candPos root x k₀.records a oL) k)).toNat)
    (repLayoutBody_triple hwk hrep hRbn hnL hpk hB hW hm hR hz hrow hg hys h0 h1 h3 hℓ hk)
    fun y ⟨hy1, hys', hy5⟩ => ?_) _ rfl
  obtain ⟨g', r'⟩ := y
  subst hy1
  refine (Triple.seq (mid := fun y => y.1 = g₁ ∧ Small 8 s y.2 ∧ y.2.getD 5 0 =
      (decide (IsRep ((𝒟).candPos root x k₀.records a oL) k)).toNat)
    (Triple.call_of_call (i := 6) (vals := []) hW hm₁ rfl hfr hys' (by omega)
      fun g' v ⟨hg', hv⟩ _ => ⟨hv, fun hs => ⟨hg', hs, by
        rw [getD_write_ne (by omega)]
        exact hy5⟩⟩)
    fun y ⟨hy1, hys'', hy5'⟩ => ?_) _ rfl
  obtain ⟨g'', r''⟩ := y
  subst hy1
  have e₀ : (Expr.reg 5).eval r'' = (decide (IsRep ((𝒟).candPos root x k₀.records a oL)
      k)).toNat := by rw [Expr.eval_reg, hy5']
  refine (Triple.assign_of_small (i := 0) (e := .reg 5) hW hg₁ hys'' (by omega)
    (hys''.getD_lt 5) fun _ => ⟨rfl, by rw [getD_write_self, e₀]⟩) _ rfl

open Classical in
/-- **The representative test meets its contract** (`RepCall`) in registers whose origin is a
legal state of the layout (`FrameOrigin`): a procedure `rt` with the specification `repTestSpec`
and the body `capRepTestBody` answers the representative bit of the candidate rows, since the
positions of the candidates are the candidates (`capDescent_isRep_iff`) and the registers hold the
frame of the row of the origin only (`frameAt_unique`). -/
theorem repTest_repCall {sel : ℕ → Spec} {precision : ℕ} {rt ol wk rep cl fr m m₁ m₃ nb : ℕ}
    (hS : sel rt = repTestSpec (P := P) read p N ζBits ηBits c margin G s A Y
      (FrameOrigin Q w W G s (Spec.pick sel) 𝒟 root Lb Rb node B A Y fr cl m₁ m₃) nb)
    (hbody : Q.body rt = capRepTestBody A.budget ol node wk rep cl fr)
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hwk : PrimComputes Q wk (walkCode 𝒟 root B))
    (hrep : RepAtCall read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G
      (Spec.pick sel) root Lb Rb node B rep m)
    (hRbn : ∀ g x k k', EdgeR (Rb (g.getD · 0)) node ((𝒟).pk root B) g (x, k) →
      (𝒟).Legal root Lb (x, k) → (𝒟).NodeLegal root k' →
      Rb ((write g node ((𝒟).pk root B k')).getD · 0) (write g node ((𝒟).pk root B k')) x ∧
        width (write g node ((𝒟).pk root B k')) ≤ G)
    (hnL : ∀ f g x, Rb f g x → node < g.length)
    (hpk : ∀ k, (𝒟).NodeLegal root k → (𝒟).pk root B k < 2 ^ s) (hB : 7 ≤ B)
    (hfix : ∀ q, read.position q =
      cappedPositionRead P read p N ζBits ηBits c margin precision concreteParams.K q)
    (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
    (hlow : ∀ r : RowCallData concreteParams.m, r.clock < M₀ → r.task.kind.isCorrection = true →
      ∀ x < P, read.position r x = ((low r).up r.port x).map Prod.snd)
    (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens) (hroot : root.budget ≤ M₀)
    (hW : 8 * (2 * s + 1) ≤ W) (hn : 8 * (2 * s + 1) + 1 + max m (max m₁ m₃) ≤ nb)
    (hfit : ∀ g₁ (r : DescentRow P), FrameAt A Y r g₁ →
      FrameOrigin Q w W G s (Spec.pick sel) 𝒟 root Lb Rb node B A Y fr cl m₁ m₃ g₁ →
      width g₁ ≤ G → Y.curAt g₁ < P ∧ r.budget < 2 ^ s ∧
        ∀ ℓ < groups r.budget, CandidateRow.oldLen r.cap (r.group ℓ) < 2 ^ s) :
    RepCall (P := P) read p N ζBits ηBits c margin Q w W G s (Spec.pick sel) A Y
      (FrameOrigin Q w W G s (Spec.pick sel) 𝒟 root Lb Rb node B A Y fr cl m₁ m₃) rt nb := by
  intro g₁ a k hex hog hg₁ ha hk2 hkc
  obtain ⟨g, x, k₀, r, hR, hz, hrow, hfa, hx, hfr, hcl⟩ := id hog
  obtain ⟨hxP, hM, hms⟩ := hfit g₁ r hfa hog hg₁
  have hMg : g₁.getD A.budget 0 = r.budget := hfa.2.1
  rw [hMg] at hkc
  have hℓ : a < groups r.budget := by
    by_contra h
    simp [candCount, h] at hkc
  have hk : k < (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
      (r.group a) := by rwa [count_eq_candCount read p N ζBits ηBits c margin hℓ]
  rw [Spec.pick_call, hS]
  refine ⟨fun _ => ?_, ⟨a, k, rfl, hex, hog, hg₁, ha, hk2, hMg ▸ hkc⟩, le_rfl,
    fun g' v hp => hp⟩
  rw [hbody]
  refine (capRepTestBody_triple hol hwk hrep hRbn hnL hpk hB hW hn hR hz hrow hfa hfr hcl hM ha hk2
    (hms a hℓ) hℓ hk).conseq (fun _ h => h) fun y ⟨h1, h0⟩ => ⟨h1, fun r' hfa' => ?_⟩
  rw [← frameAt_unique hfa hfa', h0, hx,
    capDescent_isRep_iff hfix hbase hlow hbaseV hN hroot hrow (hx ▸ hxP) hℓ hk]
  rfl

end Test

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
