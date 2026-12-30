/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentCand
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentIsRep

/-!
# The representative test of the capped descent

The route of a group keeps a candidate if it is a representative (`Cslib.RowCompression.IsRep`)
of the positions of the candidates: the cursor at the first stop of the run from the node of a
candidate, if the run stops (`PositionDescent.candPos`). The test (`PositionDescent.isRepBody`)
asks two procedures about the positions. Whether a candidate has a position is the visit of a
candidate (`PositionDescent.candEqBody`) whose visit procedure acts by the constant `1` and keeps
the catalytic state (`oneBody`, `PositionDescent.reachSpec`). Whether two candidates have the same
position is the comparison of two candidates (`PositionDescent.testSpec`).

## Main definitions

* `oneBody`, `oneSpec`: the action of the visits that only tell whether the run stops.
* `PositionDescent.candPos`: the position of a candidate.
* `PositionDescent.reachSpec`: the specification of whether a candidate has a position.
* `PositionDescent.repSpec`: the specification of the representative test.

## Main results

* `PositionDescent.candNode_candCode`: the node of a candidate from its code.
* `PositionDescent.one_act_call`: the action `oneBody` meets the hypothesis of the visits on their
  action, with the constant action `fun _ _ T => (T, 1)`.
* `PositionDescent.reach_step`, `PositionDescent.rep_step`: the steps of the induction for the
  two procedures.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
  Cslib.Catalytic Cslib.RowCompression

attribute [-simp] List.getD_eq_getElem?_getD

/-- **The constant action** of the visits: it returns `1`. -/
def oneBody : Stmt := .assign 0 (.const 1)

/-- **The specification of the constant action** on `[0, 0]`: the registers stay and the value
is `1`. -/
def oneSpec (G : ℕ) : Spec where
  pre _ g args := args = [0, 0] ∧ width g ≤ G
  post _ g _ g' r := g' = g ∧ r = 1
  need _ _ _ := 0

/-- The constant action meets its specification. -/
theorem oneSpec_holdsAt {P : WithCalls} {w : List Bool} {W G A : ℕ} (hW : 6 ≤ W)
    (hA : P.body A = oneBody) (g args : List ℕ) : (oneSpec G).HoldsAt P w W G A g args := by
  rintro ⟨rfl, hg⟩
  rw [hA]
  exact Triple.assign_of_small (c := 2) (s := 1) hW hg ⟨by simp, by simp⟩ (i := 0) (by omega)
    (by simp [Expr.eval]) fun _ => ⟨rfl, getD_write_self ..⟩

namespace PositionDescent

variable {ρ : Type}

/-- **The node of a candidate from its code**: an old entry `j < N` is the number `j` of the list
after the group, and a term `j - N` the term of the group. -/
theorem candNode_candCode (rs : List Record) (ℓ N j : ℕ) :
    candNode rs ℓ (candCode N j) = if j < N then .walk rs (ℓ + 1) j else .chosen rs ℓ (j - N) := by
  by_cases hj : j < N
  · simp [candNode, candCode_eq, hj, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 1) / 2 = j by omega]
  · simp [candNode, candCode_eq, hj]

open scoped Classical in
variable (D : PositionDescent ρ ℕ) (root : ρ) in
/-- **The position of the candidate `j`** of the group `ℓ` of the row of `rs` with an old list of
length `N`, at the cursor `x`: the cursor at the first stop of the run from its node, if the run
stops. -/
noncomputable def candPos (x : ℕ) (rs : List Record) (ℓ N j : ℕ) : Option ℕ :=
  if h : ∃ k y, (D.tour root).stepN k (x, candNode rs ℓ (candCode N j)) = some y ∧
      stopAt rs.length y.2 = true then
    ((D.tour root).stepN (Nat.find h) (x, candNode rs ℓ (candCode N j))).map Prod.fst
  else none

variable {D : PositionDescent ρ ℕ} {root : ρ}

/-- A candidate has a position exactly if the run from its node stops. -/
theorem candPos_ne_none {x : ℕ} {rs : List Record} {ℓ N j : ℕ} :
    D.candPos root x rs ℓ N j ≠ none ↔ ∃ k y, (D.tour root).stepN k
      (x, candNode rs ℓ (candCode N j)) = some y ∧ stopAt rs.length y.2 = true := by
  unfold candPos
  split_ifs with h
  · obtain ⟨y, hy, -⟩ := Nat.find_spec h
    exact iff_of_true (by simp [hy]) h
  · exact iff_of_false (by simp) h

/-- The position of a candidate is the cursor at the first stop of the run from its node. -/
theorem candPos_eq {x : ℕ} {rs : List Record} {ℓ N j k : ℕ} {y : ℕ × Node}
    (hk : (D.tour root).stepN k (x, candNode rs ℓ (candCode N j)) = some y)
    (hs : stopAt rs.length y.2 = true)
    (hno : ∀ i < k, ∀ y', (D.tour root).stepN i (x, candNode rs ℓ (candCode N j)) = some y' →
      stopAt rs.length y'.2 = false) :
    D.candPos root x rs ℓ N j = some y.1 := by
  have h : ∃ k y, (D.tour root).stepN k (x, candNode rs ℓ (candCode N j)) = some y ∧
      stopAt rs.length y.2 = true := ⟨k, y, hk, hs⟩
  obtain ⟨y', hy', hs'⟩ := Nat.find_spec h
  have hmin : ∀ i < Nat.find h, ∀ y'', (D.tour root).stepN i
      (x, candNode rs ℓ (candCode N j)) = some y'' → stopAt rs.length y''.2 = false :=
    fun i hi y'' h'' => Bool.eq_false_iff.mpr fun h''' => Nat.find_min h hi ⟨y'', h'', h'''⟩
  obtain rfl :=
    Tour.first_stop_unique (stop := fun y => stopAt rs.length y.2) hy' hs' hmin hk hs hno
  simp only [candPos, h, dite_true, hy', Option.map_some]

open scoped Classical in
variable (D : PositionDescent ρ ℕ) (root : ρ) (Lb : ℕ → Prop) in
/-- **The specification of whether a candidate has a position** on `[u, 0, 0]`, at the legal walk
node `walk rs ℓ o` in the layout of the visits with the stack `s`, if the run from the node of the
candidate of side `0` stops or ends after `M` steps with `(s + 1) * b ^ (M + 1) ≤ V`: the
registers stay, and the value is whether that run stops (`candReach_triple`). Its budget is that
of the visit of a candidate. -/
noncomputable def reachSpec (B Lg cur node ctx v vis base Bv n₀ b V sK sF sL : ℕ)
    (nr : List Record → ℕ → ℕ) : Spec where
  pre _ g args := ∃ (u : ℕ) (T : VertexCatState Bv n₀) (x : ℕ) (rs : List Record) (ℓ o s M : ℕ)
    (ye : ℕ × Node), args = [u, 0, 0] ∧
    visR D root B Lg cur node ctx v vis base Bv n₀ s T g (x, .walk rs ℓ o) ∧
    D.Legal root Lb (x, .walk rs ℓ o) ∧ D.Legal root Lb (x, candNode rs ℓ (sideCode u 0)) ∧
    u < 2 ^ sK ∧ sideCode u 0 < 2 ^ sF ∧ ℓ < 2 ^ sF ∧ o < 2 ^ sF ∧ rs.length < 2 ^ sF ∧
    (D.tour root).stepN M (x, candNode rs ℓ (sideCode u 0)) = some ye ∧
    (stopAt rs.length ye.2 = true ∨ (D.tour root).step ye = none) ∧ (s + 1) * b ^ (M + 1) ≤ V
  post _ g args g' r := g' = g ∧ ∀ rs ℓ o, D.heldNode root B node g = .walk rs ℓ o →
    r = (decide (∃ k y, (D.tour root).stepN k
      (g.getD cur 0, candNode rs ℓ (sideCode (args.getD 0 0) 0)) = some y ∧
        stopAt rs.length y.2 = true)).toNat
  need _ g _ :=
    (D.candEqSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF sL nr).need 0 g []

variable (D : PositionDescent ρ ℕ) (root : ρ) in
/-- **The run from the node of a candidate** `j` of the group `ℓ` of the row of `rs` with an old
list of length `N`, at the cursor `x`: it stops first, or ends without a stop, after `M` steps at a
cursor below `2 ^ n₀`, with `(s + 1) * b ^ (M + 1) ≤ V`. -/
def CandRun (x : ℕ) (rs : List Record) (ℓ N b V n₀ s j : ℕ) : Prop :=
  ∃ M ye, (D.tour root).stepN M (x, candNode rs ℓ (candCode N j)) = some ye ∧
    (∀ i < M, ∀ y, (D.tour root).stepN i (x, candNode rs ℓ (candCode N j)) = some y →
      stopAt rs.length y.2 = false) ∧
    (stopAt rs.length ye.2 = true ∨ (D.tour root).step ye = none ∧
      ∀ i y, (D.tour root).stepN i (x, candNode rs ℓ (candCode N j)) = some y →
        stopAt rs.length y.2 = false) ∧
    ye.1 < 2 ^ n₀ ∧ (s + 1) * b ^ (M + 1) ≤ V

open scoped Classical in
variable (D : PositionDescent ρ ℕ) (root : ρ) (Lb : ℕ → Prop) in
/-- **The specification of the representative test** on `[c, N]`, at the state of a visit of a
candidate (`PositionDescent.CandAt`, without its candidates) at the legal walk node
`walk rs ℓ o`. For each candidate `j ≤ c` the node is legal, the code is below `2 ^ sF`, the
pair of the code with itself is below `2 ^ sK`, and the run from its node ends in time
(`PositionDescent.CandRun`). The registers
stay, and the value is whether `c` is a representative of the positions `candPos`. Its budget is
its frame and that of the comparison of two candidates. -/
noncomputable def repSpec (B Lg cur node ctx v vis base Bv n₀ b V sK sF sL : ℕ)
    (nr : List Record → ℕ → ℕ) : Spec where
  pre _ g args := ∃ (c N : ℕ) (T : VertexCatState Bv n₀) (pre post : List ℕ) (x : ℕ)
    (rs : List Record) (ℓ o s : ℕ), args = [c, N] ∧ g = pre ++ (visBlock Bv n₀ T ++ post) ∧
    pre.length = base ∧ (∀ T', visR D root B Lg cur node ctx v vis base Bv n₀ s T'
      (pre ++ (visBlock Bv n₀ T' ++ post)) (x, .walk rs ℓ o)) ∧
    D.Legal root Lb (x, .walk rs ℓ o) ∧ N < 2 ^ sK ∧ ℓ < 2 ^ sF ∧ o < 2 ^ sF ∧
    rs.length < 2 ^ sF ∧ ∀ j ≤ c, D.Legal root Lb (x, candNode rs ℓ (candCode N j)) ∧
      candCode N j < 2 ^ sF ∧ Nat.pair (candCode N j) (candCode N j) < 2 ^ sK ∧
      D.CandRun root x rs ℓ N b V n₀ s j
  post _ g args g' r := g' = g ∧ ∀ rs ℓ o, D.heldNode root B node g = .walk rs ℓ o →
    r = (decide (IsRep (D.candPos root (g.getD cur 0) rs ℓ (args.getD 1 0)) (args.getD 0 0))).toNat
  need _ g _ := 16 * (2 * sK + 1) + 1 + (4 * (2 * sK + 1) + 1 +
    (D.candEqSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF sL nr).need 0 g [])

variable {Lb : ℕ → Prop} {B Lg cur node ctx v vis base Bv n₀ b V sK sF sL : ℕ}
  {nr : List Record → ℕ → ℕ} {P : WithCalls} {w : List Bool} {W G : ℕ} {a : DescentIdx}
  {sel : ℕ → Spec} {kind : ℕ → ProcKind} {budget : ρ → ℕ}

/-- **The constant action in a visit**: under `Spec.pick sel` whose action procedure `A` meets
`oneSpec`, a call on `[t, 0]` with `t < 1` keeps the layout of the visit and returns `1`, as
`capDescent_visit_step` asks of the action `fun _ _ T => (T, 1)`. -/
theorem one_act_call {A t s n : ℕ} (hselA : sel A = oneSpec G)
    (hA : ∀ g args, (sel A).HoldsAt P w W G A g args) (ht : t < 1) {θ : VertexCatState Bv n₀}
    {g : List ℕ} {z : ℕ × Node}
    (hR : visR D root B Lg cur node ctx v vis base Bv n₀ s θ g z) (hg : width g ≤ G) :
    (Spec.pick sel).Call P w W G A g [t, 0] n fun g' r =>
      visR D root B Lg cur node ctx v vis base Bv n₀ s θ g' z ∧ r = 1 := by
  obtain rfl := Nat.lt_one_iff.mp ht
  rw [Spec.pick_call, hselA]
  rw [hselA] at hA
  exact ⟨hA g _, ⟨rfl, hg⟩, Nat.zero_le _, fun g' r ⟨h1, h2⟩ => ⟨h1 ▸ hR, h2⟩⟩

/-- **The step of the induction for whether a candidate has a position** `cr`, with the body
`candEqBody a B unpair vR` whose visit procedure `vR` acts by the constant `1`: it meets
`reachSpec` if `vR`, which meets `visitSpec` with that action under `Spec.pick sel`, meets it at
the smaller values of the measure (`candReach_triple`). -/
theorem reach_step {unpair vR cr : ℕ} (hB : 7 ≤ B) (hW : 16 * (2 * sK + 1) ≤ W)
    (hsF : sF ≤ sK) (hsF₀ : 0 < sF) (hsFL : sF ≤ sL) (hb : 1 ≤ b)
    (hnth : PrimComputes P a.nth Nums.nth) (hdrop : PrimComputes P a.drop Nums.drop)
    (hcons : PrimComputes P a.cons Nums.cons)
    (hunpair : PrimComputes P unpair sideCode)
    (hnK : ¬ visKept vis base a.node) (hnL : a.node < Lg) (hnc : a.node ≠ cur)
    (hnr : a.node ≠ ctx) (hK : vertexCatBits Bv n₀ < sK) (hPK : ∀ {x}, Lb x → x < 2 ^ sK)
    (hvK : v < 2 ^ sK) (hVK : V ≤ 2 ^ sK)
    (hpkb : ∀ {k}, D.NodeLegal root k → D.pk root B k < 2 ^ sK) (hGK : Lg * (2 * sK + 1) ≤ G)
    (hselV : sel vR = D.visitSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sL 1
      (fun _ _ T => (T, 1)) nr)
    (hkV : kind vR = .visit) (hkC : kind cr = .cand)
    (hcr : P.body cr = candEqBody a B unpair vR) (g args : List ℕ)
    (hBel : (Spec.pick sel).Below P w W G (· < ·) (D.procMeasure root budget B a.node kind)
      (D.procMeasure root budget B a.node kind cr g args)) :
    (D.reachSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr).HoldsAt P w W G cr
      g args := by
  rintro ⟨u, T, x, rs, ℓ, o, s, M, ye, rfl, hR, hz, hz', hu, hF, hℓ, ho, hm, hM, he, hV⟩
  have hsV : s < V := by nlinarith [Nat.one_le_pow (M + 1) b hb]
  have hheld : D.heldNode root B a.node g = .walk rs ℓ o := heldNode_eq hB hR.2
  have hcur : g.getD cur 0 = x := hR.1.1.2.1
  have hfit : ∀ T' g' z, visR D root B Lg cur a.node ctx v vis base Bv n₀ s T' g' z →
      D.Legal root Lb z → width g' ≤ G := fun _ _ _ hR' hz'' =>
    (capLayout_small hR' (hPK hz''.1) (hpkb hz''.2) hvK fun j _ =>
      visVals_lt hK (hsV.trans_le hVK) j).width_le.trans hGK
  have hn : (D.reachSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr).need cr g
      [u, 0, 0] = 16 * (2 * sF + 1) + 1 + (8 * (2 * sL + 1) + 1 + nr rs ℓ) := by
    simp only [reachSpec, candEqSpec, hheld]
  rw [hn, hcr]
  refine (candReach_triple (S := Spec.pick sel) hB hW hsF hsF₀ hnth hdrop hcons hunpair hnK
    hnL hnc hnr (hfit _) hpkb hR hz hz' hu hF hℓ ho hm (fun g' hR' => ?_) le_rfl).conseq
    (fun _ h => h) fun z ⟨h1, h2⟩ => ⟨h1, fun rs' ℓ' o' h => ?_⟩
  · have hH : (sel vR).HoldsAt P w W G vR g' [rs.length, 0, 0] := by
      refine Spec.pick_holdsAt.mp (hBel _ g' _ ?_)
      simp only [procMeasure, hkV, hkC, heldNode_eq hB hR'.2, hheld, routeRank,
        candGroup_candNode]
      exact Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk_of_le_of_lt le_rfl (by norm_num)
    rw [Spec.pick_call, hselV]
    rw [hselV] at hH
    refine ⟨hH, ⟨0, s, T, (x, candNode rs ℓ (sideCode u 0)), ye, M, ?_⟩, ?_,
      fun g'' r h => h s T _ hR'⟩
    · simp only [candGroup_candNode]
      exact ⟨trivial, hm.trans_le (Nat.pow_le_pow_right (by norm_num) hsFL), Nat.one_pos, hR',
        hz', below_candNode rs ℓ _, hM, he, hV⟩
    · rw [visitSpec_need hB hR'.2, candGroup_candNode]
  · rw [hheld] at h
    cases h
    rw [hcur]
    exact h2

/-- The run from the node of a candidate with a position stops first, at its position. -/
private theorem candPos_of_run {x : ℕ} {rs : List Record} {ℓ N j s : ℕ}
    (h : D.CandRun root x rs ℓ N b V n₀ s j) (hp : D.candPos root x rs ℓ N j ≠ none) :
    ∃ M e kₛ, (D.tour root).stepN M (x, candNode rs ℓ (candCode N j)) = some (e, kₛ) ∧
      stopAt rs.length kₛ = true ∧ (∀ i < M, ∀ y, (D.tour root).stepN i
        (x, candNode rs ℓ (candCode N j)) = some y → stopAt rs.length y.2 = false) ∧
      (s + 1) * b ^ (M + 1) ≤ V ∧ e < 2 ^ n₀ ∧ D.candPos root x rs ℓ N j = some e := by
  obtain ⟨M, ⟨e, kₛ⟩, hM, hno, hst, he, hV⟩ := h
  have hs : stopAt rs.length kₛ = true := hst.elim id fun ⟨_, hd⟩ => by
    obtain ⟨k, y, hk, hy⟩ := candPos_ne_none.mp hp
    simp [hd k y hk] at hy
  exact ⟨M, e, kₛ, hM, hs, hno, hV, he, candPos_eq hM hs hno⟩

/-- **A comparison in the representative test**: the comparison of two candidates `j` and `c`
with positions, which meets `testSpec`, keeps the registers and returns whether the positions
are equal. -/
private theorem rep_same_call {ct j c N : ℕ} {T : VertexCatState Bv n₀} {pre post : List ℕ}
    {x : ℕ} {rs : List Record} {ℓ o s : ℕ} (hsK : 0 < sK)
    (hselT : sel ct = D.testSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF sL nr)
    (hH : ∀ args, (sel ct).HoldsAt P w W G ct (pre ++ (visBlock Bv n₀ T ++ post)) args)
    (hpre : pre.length = base) (hR : ∀ T', visR D root B Lg cur node ctx v vis base Bv n₀ s T'
      (pre ++ (visBlock Bv n₀ T' ++ post)) (x, .walk rs ℓ o))
    (hz : D.Legal root Lb (x, .walk rs ℓ o)) (hℓ : ℓ < 2 ^ sF) (ho : o < 2 ^ sF)
    (hm : rs.length < 2 ^ sF) (hzj : D.Legal root Lb (x, candNode rs ℓ (candCode N j)))
    (hzc : D.Legal root Lb (x, candNode rs ℓ (candCode N c))) (hcj : candCode N j < 2 ^ sF)
    (hcc : candCode N c < 2 ^ sF) (hu : Nat.pair (candCode N j) (candCode N c) < 2 ^ sK)
    (hrj : D.CandRun root x rs ℓ N b V n₀ s j) (hrc : D.CandRun root x rs ℓ N b V n₀ s c)
    (hpj : D.candPos root x rs ℓ N j ≠ none) (hpc : D.candPos root x rs ℓ N c ≠ none) :
    (Spec.pick sel).Call P w W G ct (pre ++ (visBlock Bv n₀ T ++ post))
      [Nat.pair (candCode N j) (candCode N c)] (4 * (2 * sK + 1) + 1 +
        (D.candEqSpec root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF sL nr).need 0
          (pre ++ (visBlock Bv n₀ T ++ post)) [])
      fun g' r => g' = pre ++ (visBlock Bv n₀ T ++ post) ∧
        r = (decide (D.candPos root x rs ℓ N j = D.candPos root x rs ℓ N c)).toNat := by
  obtain ⟨Mj, ej, kj, hMj, hsj, hnoj, hVj, hej, hposj⟩ := candPos_of_run hrj hpj
  obtain ⟨Mc, ec, kc, hMc, hsc, hnoc, hVc, hec, hposc⟩ := candPos_of_run hrc hpc
  set u := Nat.pair (candCode N j) (candCode N c)
  have hside : ∀ side, sideCode u side = candCode N (if side = 0 then j else c) := by
    intro side
    by_cases h0 : side = 0 <;> simp [sideCode, u, h0]
  let e : ℕ × ℕ := (ej, ec)
  have hCA : D.CandAt root Lb B Lg cur node ctx v vis base Bv n₀ b V sK sF u
      (pre ++ (visBlock Bv n₀ T ++ post)) T pre post x rs ℓ o e s := by
    refine ⟨rfl, hpre, hR, hz, fun side _ => ?_, hu, fun side _ => ?_, hℓ, ho, hm,
      fun side _ => ?_⟩ <;> rw [hside] <;> by_cases h0 : side = 0 <;>
      simp only [h0, ite_true, ite_false, e, sideEnd]
    exacts [hzj, hzc, hcj, hcc, ⟨Mj, kj, hMj, hsj, hnoj, hVj⟩, ⟨Mc, kc, hMc, hsc, hnoc, hVc⟩]
  have he : e.1 < 2 ^ n₀ ∧ e.2 < 2 ^ n₀ := ⟨hej, hec⟩
  have hH' := hH [u]
  rw [Spec.pick_call, hselT]
  rw [hselT] at hH'
  refine ⟨hH', ⟨u, T, pre, post, x, rs, ℓ, o, e, s, rfl, hCA, he⟩, ?_, fun g' r h => ?_⟩
  · have hw : width [u, 0, 1, 0] ≤ 4 * (2 * sK + 1) := Small.width_le ⟨by simp, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl)
      exacts [hu, Nat.two_pow_pos _, Nat.one_lt_two_pow hsK.ne', Nat.two_pow_pos _]⟩
    simp only [testSpec, List.getD_cons_zero]
    omega
  · obtain ⟨h1, h2⟩ := h u T pre post x rs ℓ o e s rfl hCA he
    refine ⟨h1, ?_⟩
    rw [h2, hposj, hposc]
    simp only [e, Option.some.injEq]
    split_ifs <;> simp_all

/-- **The step of the induction for the representative test** `cr`, with the body
`isRepBody a reach ct`: it meets `repSpec` if `reach` and `ct`, which meet `reachSpec` and
`testSpec` under `Spec.pick sel`, meet them at the smaller values of the measure
(`isRep_triple`). -/
theorem rep_step {reach ct cr : ℕ} (hB : 7 ≤ B) (hW : 16 * (2 * sK + 1) ≤ W) (hb : 1 ≤ b)
    (hpair : PrimComputes P a.pair Nat.pair) (hK : vertexCatBits Bv n₀ < sK)
    (hPK : ∀ {x}, Lb x → x < 2 ^ sK) (hvK : v < 2 ^ sK) (hVK : V ≤ 2 ^ sK)
    (hpkb : ∀ {k}, D.NodeLegal root k → D.pk root B k < 2 ^ sK) (hGK : Lg * (2 * sK + 1) ≤ G)
    (hselR : sel reach = D.reachSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr)
    (hselT : sel ct = D.testSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr)
    (hkR : kind reach = .cand) (hkT : kind ct = .test) (hkP : kind cr = .rep)
    (hcr : P.body cr = isRepBody a reach ct) (g args : List ℕ)
    (hBel : (Spec.pick sel).Below P w W G (· < ·) (D.procMeasure root budget B a.node kind)
      (D.procMeasure root budget B a.node kind cr g args)) :
    (D.repSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr).HoldsAt P w W G cr
      g args := by
  rintro ⟨c, N, T, pre, post, x, rs, ℓ, o, s, rfl, rfl, hpre, hR, hz, hN, hℓ, ho, hm, hj⟩
  set g := pre ++ (visBlock Bv n₀ T ++ post)
  have hsK : 0 < sK := by omega
  have hsV : s < V := by
    obtain ⟨-, -, -, M, -, -, -, -, -, hV⟩ := hj 0 (Nat.zero_le c)
    nlinarith [Nat.one_le_pow (M + 1) b hb]
  have hheld : D.heldNode root B a.node g = .walk rs ℓ o := heldNode_eq hB (hR T).2
  have hcur : g.getD cur 0 = x := (hR T).1.1.2.1
  have hg : width g ≤ G := (capLayout_small (hR T) (hPK hz.1) (hpkb hz.2) hvK fun j _ =>
    visVals_lt hK (hsV.trans_le hVK) j).width_le.trans hGK
  have hlt : ∀ {q}, kind q = .cand ∨ kind q = .test → ∀ args',
      (sel q).HoldsAt P w W G q g args' := by
    rintro q hq args'
    refine Spec.pick_holdsAt.mp (hBel _ g args' ?_)
    rcases hq with hq | hq <;>
    · simp only [procMeasure, hq, hkP]
      exact Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk_of_le_of_lt le_rfl (by norm_num)
  have hC : RepCalls (Spec.pick sel) P w W G reach ct
      ((D.candEqSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr).need 0 g [])
      (4 * (2 * sK + 1) + 1 +
        (D.candEqSpec root Lb B Lg cur a.node ctx v vis base Bv n₀ b V sK sF sL nr).need 0 g [])
      (D.candPos root x rs ℓ N) g c N := by
    refine ⟨fun j hjc => ?_, fun hpc j hjc hpj => ?_⟩
    · obtain ⟨hzj, hcj, hpj, M, ye, hM, -, hst, -, hV⟩ := hj j hjc
      have hsc : sideCode (Nat.pair (candCode N j) (candCode N j)) 0 = candCode N j := by
        simp [sideCode]
      have hH := hlt (.inl hkR) [Nat.pair (candCode N j) (candCode N j), 0, 0]
      rw [Spec.pick_call, hselR]
      rw [hselR] at hH
      refine ⟨hH, ⟨_, T, x, rs, ℓ, o, s, M, ye, rfl, hR T, hz, by rw [hsc]; exact hzj, hpj,
        by rw [hsc]; exact hcj, hℓ, ho, hm, by rw [hsc]; exact hM, hst.imp_right And.left, hV⟩,
        le_rfl,
        fun g' r ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
      rw [h2 rs ℓ o hheld, hcur]
      congr 1
      refine decide_eq_decide.mpr ?_
      rw [candPos_ne_none, List.getD_cons_zero, hsc]
    · obtain ⟨hzj, hcj, -, hrj⟩ := hj j hjc.le
      obtain ⟨hzc, hcc, -, hrc⟩ := hj c le_rfl
      exact rep_same_call hsK hselT (hlt (.inr hkT)) hpre hR hz hℓ ho hm hzj hzc hcj hcc
        (Cslib.ForMathlib.Nat.pair_lt_of_diag (hj j hjc.le).2.2.1 (hj c le_rfl).2.2.1) hrj hrc
        hpj hpc
  rw [hcr]
  refine (isRep_triple hW hsK hpair hg hN (fun j hjc => (hj j hjc).2.2.1) hC
    (Nat.add_le_add_left (max_le (by omega) le_rfl) _)).conseq (fun _ h => h)
    fun z ⟨h1, h2⟩ => ⟨h1, fun rs' ℓ' o' h => ?_⟩
  rw [hheld] at h
  cases h
  rw [hcur]
  exact h2

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
