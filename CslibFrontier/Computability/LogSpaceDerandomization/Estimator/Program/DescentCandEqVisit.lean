/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentCandEq
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentVisit
public import CslibFrontier.Computability.Catalytic.VertexEqualityWithCalls
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.LowerMove

/-!
# The visit of a candidate and the vertex test over two candidates

The visit of a candidate (`PositionDescent.candEqBody`) opens the node of the candidate
(`PositionDescent.candOpen_triple`), runs a restoring visit to the close of the record it opens,
and stores the walk node of the route again (`PositionDescent.candEq_triple`). With the phases of
the catalytic vertex test as the action of the visit, the visit is an endpoint of the vertex test
(`PositionDescent.candEq_visit`) in the form that `Cslib.Catalytic.vertexEqLeafBody_triple` asks,
so the vertex test compares the positions of two candidates. A visit with the constant action
tells whether a candidate has a position (`PositionDescent.candReach_triple`).

## Main definitions

* `PositionDescent.candEqBody`: the visit of a candidate.
* `PositionDescent.visR`: the layout of the visits, with the stack and the registers of the vertex
  test kept.

## Main results

* `PositionDescent.candEq_triple`: the visit of a candidate.
* `PositionDescent.candEq_visit`: the visit as an endpoint of the vertex test.
* `PositionDescent.candReach_triple`: whether a candidate has a position.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

attribute [-simp] List.getD_eq_getElem?_getD

namespace PositionDescent

section Body

variable (a : DescentIdx) (B unpair visit : ℕ)

/-- **The visit of a candidate**, on `[u, side, p]` at the walk node of the route of a group:
store the node of the candidate of the side (`PositionDescent.candOpen`), visit it with the
number of records, the phase `p` and `0` (procedure `visit`), store the walk node again, and
return the value of the visit less one. -/
def candEqBody : Stmt :=
  .seq (candOpen a B unpair) <| .seq (.call 10 visit [.reg 8, .reg 2, .const 0]) <|
  .seq (.load 4 a.node) <| .seq (.assign 4 (.div (.reg 4) (.const (2 * B * B * B)))) <|
  .seq (.prim 7 a.drop [.const 3, .reg 4]) <| .seq (.assign 4 (.const 0)) <|
  .seq (build a B [.const 1, .reg 5, .reg 6] (.reg 7) (.const 2) (.const 0) (.const 0))
    (.assign 0 (.sub (.reg 10) (.const 1)))


end Body

section Open

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}
  {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : DescentIdx} {B : ℕ}

/-- The records after the numbers of the node of a candidate are those of the walk node. -/
private theorem drop_candNode (rs : List Record) (ℓ t : ℕ) :
    Nums.drop 3 (Nums.enc (candNode rs ℓ t).nums) = recEnc rs := by
  unfold candNode
  split <;> simp [Node.nums, Nums.enc, recEnc]

/-- Store the walk node `walk rs ℓ o` from the registers `5`, `6` and `7` and return register
`10` less one. -/
private theorem candRebuild_triple (hB : 7 ≤ B) (hW : 16 * (2 * s + 1) ≤ W) (hs : 0 < s)
    (hcons : PrimComputes P a.cons Nums.cons) {g r : List ℕ} {rs : List Record} {ℓ o v : ℕ}
    (hg : width g ≤ G) (hr : Small 16 s r) (h5 : r.getD 5 0 = ℓ) (h6 : r.getD 6 0 = o)
    (h7 : r.getD 7 0 = recEnc rs) (h10 : r.getD 10 0 = v)
    (hpk : D.pk root B (.walk rs ℓ o) < 2 ^ s)
    (hg' : width (write g a.node (D.pk root B (.walk rs ℓ o))) ≤ G) :
    P.Triple w W G n (· = (g, r))
      (.seq (build a B [.const 1, .reg 5, .reg 6] (.reg 7) (.const 2) (.const 0) (.const 0))
        (.assign 0 (.sub (.reg 10) (.const 1))))
      fun x => x.1 = write g a.node (D.pk root B (.walk rs ℓ o)) ∧ x.2.getD 0 0 = v - 1 := by
  have hfull : consAll ([Expr.const 1, .reg 5, .reg 6].map (·.eval r)) ((Expr.reg 7).eval r) =
      Nums.enc (Node.walk rs ℓ o).nums := by
    simp [h5, h6, h7, consAll, Node.nums, Nums.enc, recEnc, Expr.eval]
  have hE := (enc_le_pk (D := D) (root := root) hB (k := .walk rs ℓ o) (by simp)).trans_lt hpk
  have h9 : ∀ u, (write r 9 u).getD 5 0 = r.getD 5 0 ∧ (write r 9 u).getD 6 0 = r.getD 6 0 :=
    fun u => ⟨getD_write_ne (by omega), getD_write_ne (by omega)⟩
  refine Triple.seq (mid := fun x => x.1 = write g a.node (D.pk root B (.walk rs ℓ o)) ∧
    x.2 = write (write r 9 (Nums.enc (Node.walk rs ℓ o).nums)) 0 1) ?_ ?_
  · refine (buildNode_triple hB hW hcons hg hr (by simp [No9, Expr.eval, h9]) rfl rfl hfull hpk
      hg').conseq (fun _ h => h) fun x hx => ?_
    rw [hx]
    exact ⟨rfl, rfl⟩
  · rintro ⟨g₁, r₁⟩ ⟨rfl, rfl⟩
    have hr₁ : Small 16 s (write (write r 9 (Nums.enc (Node.walk rs ℓ o).nums)) 0 1) :=
      (hr.write (by omega) hE).write (by omega) (Nat.one_lt_two_pow_iff.mpr hs.ne')
    refine Triple.assign_of_small hW hg' hr₁ (i := 0) (by omega) ?_ (fun _ => ⟨rfl, ?_⟩) _ rfl
    · simp only [Expr.eval, getD_write_ne (show 10 ≠ 0 by omega),
        getD_write_ne (show 10 ≠ 9 by omega)]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (hr.getD_lt 10)
    · simp [Expr.eval, getD_write_ne, getD_write_self, h10]

/-- **Closing the visit of a candidate**: with the node of the candidate in the node register and
the value of the visit in register `10`, store the walk node `walk rs ℓ o` again and return the
value less one. -/
private theorem candClose_triple (hB : 7 ≤ B) (hW : 16 * (2 * s + 1) ≤ W) (hs : 0 < s)
    (hdrop : PrimComputes P a.drop Nums.drop) (hcons : PrimComputes P a.cons Nums.cons)
    {g : List ℕ} {rs : List Record} {ℓ o t side p m v : ℕ} (hg : width g ≤ G)
    (hnode : g.getD a.node 0 = D.pk root B (candNode rs ℓ t))
    (hpk : D.pk root B (candNode rs ℓ t) < 2 ^ s) (hpk' : D.pk root B (.walk rs ℓ o) < 2 ^ s)
    (hr : Small 16 s (write [1, side, p, t, 0, ℓ, o, 0, m, 0] 10 v))
    (hg' : width (write g a.node (D.pk root B (.walk rs ℓ o))) ≤ G) :
    P.Triple w W G n (· = (g, write [1, side, p, t, 0, ℓ, o, 0, m, 0] 10 v))
      (.seq (.load 4 a.node) <| .seq (.assign 4 (.div (.reg 4) (.const (2 * B * B * B)))) <|
        .seq (.prim 7 a.drop [.const 3, .reg 4]) <| .seq (.assign 4 (.const 0)) <|
        .seq (build a B [.const 1, .reg 5, .reg 6] (.reg 7) (.const 2) (.const 0) (.const 0))
          (.assign 0 (.sub (.reg 10) (.const 1))))
      fun x => x.1 = write g a.node (D.pk root B (.walk rs ℓ o)) ∧ x.2.getD 0 0 = v - 1 := by
  have hk : ∀ j, candNode rs ℓ t ≠ .start j := by unfold candNode; split <;> simp
  have hE := (pk_mod_div (D := D) (root := root) hB (hk)).2
  have hEle := enc_le_pk (D := D) (root := root) hB hk
  have hR : recEnc rs ≤ Nums.enc (candNode rs ℓ t).nums := by
    rw [← drop_candNode rs ℓ t]
    exact Nums.drop_le _ _
  have hW' := enc_le_pk (D := D) (root := root) hB (k := .walk rs ℓ o) (by simp)
  refine Triple.load_seq_of_small hW hg hr (i := 4) (j := a.node) (by omega) (hnode ▸ hpk)
    fun hr₂ => ?_
  rw [hnode] at hr₂ ⊢
  refine Triple.assign_seq_of_small hW hg hr₂ (i := 4) (by omega) ?_ fun hr₃ => ?_
  · simp only [Expr.eval, getD_write_self, hE]
    omega
  refine tDrop hW hdrop hg hr₃ (i := 7) (j := 3) (m := 4) (by omega) fun hr₄ => ?_
  refine Triple.assign_seq_of_small hW hg hr₄ (i := 4) (e := .const 0) (by omega)
    (Nat.two_pow_pos s) fun hr₅ => ?_
  exact candRebuild_triple hB hW hs hcons hg hr₅ (by simp [getD_write_ne, List.getD_cons_succ,
    List.getD_cons_zero]) (by simp [getD_write_ne, List.getD_cons_succ, List.getD_cons_zero])
    (by simp [getD_write_ne, getD_write_self, hE, drop_candNode]) (by simp [getD_write_ne,
      getD_write_self]) hpk' hg'

/-- **The visit of a candidate.** At the walk node `walk rs ℓ o` of the route of a group, called
with `u`, a side and a phase `p`, the procedure stores the node of the candidate of the side
(`PositionDescent.candNode` of `sideCode u side`), calls the visit on the number of records, `p`
and `0`, stores the walk node again and returns the value `res` of the visit less one. The frame
of the call of the visit holds only numbers below `2 ^ sF`: the side, the phase, the code of the
candidate, `ℓ`, `o` and the number of records. -/
theorem candEq_triple {S : Spec} {sF unpair visit nV res : ℕ} (hB : 7 ≤ B)
    (hW : 16 * (2 * s + 1) ≤ W) (hsF : sF ≤ s) (hsF₀ : 0 < sF)
    (hnth : PrimComputes P a.nth Nums.nth) (hdrop : PrimComputes P a.drop Nums.drop)
    (hcons : PrimComputes P a.cons Nums.cons)
    (hunpair : PrimComputes P unpair sideCode)
    {g gEnd : List ℕ} {rs : List Record} {ℓ o u side p : ℕ} (hg : width g ≤ G)
    (hnode : g.getD a.node 0 = D.pk root B (.walk rs ℓ o))
    (hpk : D.pk root B (.walk rs ℓ o) < 2 ^ s)
    (hpk' : D.pk root B (candNode rs ℓ (sideCode u side)) < 2 ^ s) (hu : u < 2 ^ s)
    (hg' : width (write g a.node (D.pk root B (candNode rs ℓ (sideCode u side)))) ≤ G)
    (hF : ∀ v ∈ [side, p, sideCode u side, ℓ, o, rs.length], v < 2 ^ sF)
    (hvis : S.Call P w W G visit (write g a.node (D.pk root B (candNode rs ℓ (sideCode u side))))
      [rs.length, p, 0] nV fun g' v => g'.getD a.node 0 = D.pk root B (candNode rs ℓ
        (sideCode u side)) ∧ width g' ≤ G ∧ write g' a.node (D.pk root B (.walk rs ℓ o)) = gEnd ∧
        v = res)
    (hres : res < 2 ^ s) (hgEnd : width gEnd ≤ G) (hn : 16 * (2 * sF + 1) + 1 + nV ≤ n) :
    P.Triple w W G n (· = (g, [u, side, p])) (candEqBody a B unpair visit) fun x =>
      x.1 = gEnd ∧ x.2.getD 0 0 = res - 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hF
  obtain ⟨hFs, hFp, hFt, hFl, hFo, hFm⟩ := hF
  have hs : 0 < s := hsF₀.trans_le hsF
  have hup : ∀ {x}, x < 2 ^ sF → x < 2 ^ s := fun h =>
    h.trans_le (Nat.pow_le_pow_right (by norm_num) hsF)
  have hrF : Small 16 sF [1, side, p, sideCode u side, 0, ℓ, o, 0, rs.length, 0] := ⟨by simp, by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact Nat.one_lt_two_pow_iff.mpr hsF₀.ne' | exact Nat.two_pow_pos sF | assumption⟩
  refine Triple.seq (candOpen_triple hB hW hnth hdrop hcons hunpair hg hnode hpk hpk' hu
    (hup hFs) (hup hFp) hg') ?_
  have hargs : [Expr.reg 8, .reg 2, .const 0].map
      (·.eval [1, side, p, sideCode u side, 0, ℓ, o, 0, rs.length, 0]) = [rs.length, p, 0] := by
    simp [Expr.eval, List.getD_cons_succ, List.getD_cons_zero]
  refine tCallC (s := sF) hW hsF hargs hvis hg' hrF hn (i := 10) (by omega)
    fun g' v ⟨hnd, hgw, hend, hv⟩ => ⟨hgw, hv ▸ hres, fun hr₁ => ?_⟩
  refine (candClose_triple hB hW hs hdrop hcons hgw hnd hpk' hpk hr₁ (hend ▸ hgEnd)).conseq
    (fun _ h => h) fun x ⟨h1, h2⟩ => ⟨h1.trans hend, by rw [h2, hv]⟩

end Open

/-! ### The visit of a candidate as an endpoint of the vertex test -/

section Leaf

open Cslib.Catalytic Turing.CounterProgram.WithCalls.Tour

/-- The registers of the vertex test for a catalytic state `T`, with no visited value. -/
abbrev visBlock (Bv n₀ : ℕ) (T : VertexCatState Bv n₀) : List ℕ :=
  vertexBlock (vertexWidths Bv n₀) (.ofState T) 0

theorem visBlock_length {Bv n₀ : ℕ} (T : VertexCatState Bv n₀) : (visBlock Bv n₀ T).length = 12 :=
  by simp [visBlock, vertexBlock]

variable {ρ : Type} {D : PositionDescent ρ ℕ} {root : ρ}

variable (D root) in
/-- The layout of the visits: the state `z` of the descent tour with the stack `s` of the visits
and the registers of the vertex test for the catalytic state `T` kept. -/
def visR (B Lg cur node ctx v vis base Bv n₀ s : ℕ) (T : VertexCatState Bv n₀) (g : List ℕ)
    (z : ℕ × Node) : Prop :=
  EdgeR (CtxRb Lg cur node ctx v (visKept vis base) (visVals vis base s (visBlock Bv n₀ T))) node
    (D.pk root B) g z

variable {B Lg cur node ctx v vis base Bv n₀ sk : ℕ}

/-- **Closing a visit**: if a visit from the node `k'` ended with the catalytic state `T'`, writing
the node `k` back gives the registers before the visit with the block of `T'`. -/
theorem visR_close {T T' : VertexCatState Bv n₀} {pre post g' : List ℕ} {x : ℕ} {k k' : Node}
    (hR : visR D root B Lg cur node ctx v vis base Bv n₀ sk T (pre ++ (visBlock Bv n₀ T ++ post))
      (x, k))
    (hR' : visR D root B Lg cur node ctx v vis base Bv n₀ sk T' g' (x, k'))
    (hpre : pre.length = base) (hvis : vis < base ∨ base + 12 ≤ vis)
    (hcK : ¬ visKept vis base cur) (hrK : ¬ visKept vis base ctx) (hnK : ¬ visKept vis base node)
    (hnL : node < Lg) (hnc : node ≠ cur) (hnr : node ≠ ctx) :
    write g' node (D.pk root B k) = pre ++ (visBlock Bv n₀ T' ++ post) := by
  have h1 := hR.1.block_set hpre (visBlock_length T) (visBlock_length T') hvis
    (by simp only [visKept] at hcK; omega) (by simp only [visKept] at hrK; omega)
  refine CtxRb.eq (hR'.1.write_node hnL hnc hnr hnK) h1 ?_
  rw [getD_write_self, getD_block_out hpre (visBlock_length T) (visBlock_length T')
    fun h => hnK (.inr h), hR.2]

/-- **The visit of a candidate is an endpoint of the vertex test.** At the walk node
`walk rs ℓ o` with the registers of the vertex test for the catalytic state `T`, let the run from
the node of the candidate of the side `p % 2` reach its first stop, at the endpoint of the side
(`e₀` for side `0`, `e₁` for side `1`), and let the visit procedure `vp` act there by phase `p` (as
`Turing.CounterProgram.WithCalls.Tour.visit_triple` gives it). Then the visit of a candidate on
`[u, p % 2, p]` returns the bit of phase `p` at that endpoint and leaves the registers with the
block of the state after the phase, as `Cslib.Catalytic.vertexEqLeafBody_triple` asks of its
visits. -/
theorem candEq_visit {S : Spec} {P : WithCalls} {w : List Bool} {W G n s sF unpair vp nV : ℕ}
    {a : DescentIdx} {Lb : ℕ → Prop} (hB : 7 ≤ B) (hW : 16 * (2 * s + 1) ≤ W)
    (hsF : sF ≤ s) (hsF₀ : 6 ≤ sF) (hnth : PrimComputes P a.nth Nums.nth)
    (hdrop : PrimComputes P a.drop Nums.drop) (hcons : PrimComputes P a.cons Nums.cons)
    (hunpair : PrimComputes P unpair sideCode)
    {pre post : List ℕ} (hpre : pre.length = base) (hvis : vis < base ∨ base + 12 ≤ vis)
    (hcK : ¬ visKept vis base cur) (hrK : ¬ visKept vis base ctx)
    (hnK : ¬ visKept vis base a.node) (hnL : a.node < Lg) (hnc : a.node ≠ cur)
    (hnr : a.node ≠ ctx)
    (hfit : ∀ T g z, visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g z →
      D.Legal root Lb z → width g ≤ G)
    (hpkb : ∀ {k}, D.NodeLegal root k → D.pk root B k < 2 ^ s)
    {rs : List Record} {ℓ o x u : ℕ} (e₀ e₁ : ℕ) (p : Fin 64) (T : VertexCatState Bv n₀)
    (hR : visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T
      (pre ++ (visBlock Bv n₀ T ++ post)) (x, .walk rs ℓ o))
    (hz : D.Legal root Lb (x, .walk rs ℓ o))
    (hz' : D.Legal root Lb (x, candNode rs ℓ (sideCode u (p.val % 2)))) (hu : u < 2 ^ s)
    (hF : sideCode u (p.val % 2) < 2 ^ sF) (hℓ : ℓ < 2 ^ sF) (ho : o < 2 ^ sF)
    (hm : rs.length < 2 ^ sF)
    (hreach : ∃ k kₛ, (D.tour root).stepN k (x, candNode rs ℓ (sideCode u (p.val % 2))) =
      some (if p.val % 2 = 0 then e₀ else e₁, kₛ) ∧ stopAt rs.length kₛ = true ∧
      ∀ j < k, ∀ y, (D.tour root).stepN j (x, candNode rs ℓ (sideCode u (p.val % 2))) = some y →
        stopAt rs.length y.2 = false)
    (hV : ∀ g, visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g
      (x, candNode rs ℓ (sideCode u (p.val % 2))) →
      S.Call P w W G vp g [rs.length, p.val, 0] nV fun g' r =>
        (∃ k y, (D.tour root).stepN k (x, candNode rs ℓ (sideCode u (p.val % 2))) = some y ∧
          stopAt rs.length y.2 = true ∧
          (∀ j < k, ∀ y', (D.tour root).stepN j (x, candNode rs ℓ (sideCode u (p.val % 2))) =
            some y' → stopAt rs.length y'.2 = false) ∧
          visR D root B Lg cur a.node ctx v vis base Bv n₀ sk
            ((vertexEqProc Bv n₀).step p y.1 (T, 0)).1 g'
            (x, candNode rs ℓ (sideCode u (p.val % 2))) ∧
          r = ((vertexEqProc Bv n₀).step p y.1 (T, 0)).2.val + 1) ∨
        ((∀ j y', (D.tour root).stepN j (x, candNode rs ℓ (sideCode u (p.val % 2))) =
            some y' → stopAt rs.length y'.2 = false) ∧
          visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g'
            (x, candNode rs ℓ (sideCode u (p.val % 2))) ∧ r = 0))
    (hn : 16 * (2 * sF + 1) + 1 + nV ≤ n) :
    P.Triple w W G n (· = (pre ++ (visBlock Bv n₀ T ++ post), [u, p.val % 2, p.val]))
      (candEqBody a B unpair vp) fun z =>
        z.1 = pre ++ (visBlock Bv n₀ ((vertexEqProc Bv n₀).step p
          (if p.val % 2 = 0 then e₀ else e₁) (T, 0)).1 ++ post) ∧
        z.2.getD 0 0 =
          ((vertexEqProc Bv n₀).step p (if p.val % 2 = 0 then e₀ else e₁) (T, 0)).2.val := by
  have hRw : visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T
      (write (pre ++ (visBlock Bv n₀ T ++ post)) a.node
        (D.pk root B (candNode rs ℓ (sideCode u (p.val % 2)))))
      (x, candNode rs ℓ (sideCode u (p.val % 2))) :=
    ⟨hR.1.write_node hnL hnc hnr hnK, getD_write_self _ _ _⟩
  obtain ⟨kₑ, kₛ, hke, hkₛ, hno⟩ := hreach
  set sp := (vertexEqProc Bv n₀).step p (if p.val % 2 = 0 then e₀ else e₁) (T, 0)
  have hR₁ : visR D root B Lg cur a.node ctx v vis base Bv n₀ sk sp.1
      (pre ++ (visBlock Bv n₀ sp.1 ++ post)) (x, .walk rs ℓ o) :=
    ⟨hR.1.block_set hpre (visBlock_length T) (visBlock_length _) hvis
      (by simp only [visKept] at hcK; omega) (by simp only [visKept] at hrK; omega), by
      rw [getD_block_out hpre (visBlock_length T) (visBlock_length _) fun h => hnK (.inr h),
        hR.2]⟩
  have h64 : (64 : ℕ) ≤ 2 ^ sF := (Nat.pow_le_pow_right (by norm_num) hsF₀).trans' (by norm_num)
  have hbit : sp.2.val + 1 < 2 ^ s := by
    have := ZMod.val_lt sp.2
    have : 4 ≤ 2 ^ s := (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ s)).trans'
      (by norm_num)
    omega
  have hc := hV _ hRw
  refine (candEq_triple (res := sp.2.val + 1) hB hW hsF (by omega) hnth hdrop hcons
    hunpair (hfit _ _ _ hR hz) hR.2 (hpkb hz.2) (hpkb hz'.2) hu (hfit _ _ _ hRw hz') ?_
    ⟨hc.1, hc.2.1, hc.2.2.1, fun g' r hq => ?_⟩ hbit (hfit _ _ _ hR₁ hz) hn).conseq
    (fun _ h => h) fun x ⟨h1, h2⟩ => ⟨h1, by rw [h2, Nat.add_sub_cancel]⟩
  · have := Nat.mod_lt p.val (show 0 < 2 by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  rcases hc.2.2.2 g' r hq with ⟨k, y, hk, hst, hno', hR', hr⟩ | ⟨hdead, -, -⟩
  · have hy : y = (if p.val % 2 = 0 then e₀ else e₁, kₛ) :=
      Tour.first_stop_unique (stop := fun z => stopAt rs.length z.2) hk hst hno' hke hkₛ hno
    subst hy
    exact ⟨hR'.2, hfit _ _ _ hR' hz', visR_close hR hR' hpre hvis hcK hrK hnK hnL hnc hnr,
      hr⟩
  · exact absurd (hdead kₑ _ hke) (by simp [hkₛ])

/-- **Restoring after a visit** that kept the catalytic state: writing the node `k` back gives the
registers before the visit. -/
theorem visR_restore {T : VertexCatState Bv n₀} {g g' : List ℕ} {x : ℕ} {k k' : Node}
    (hR : visR D root B Lg cur node ctx v vis base Bv n₀ sk T g (x, k))
    (hR' : visR D root B Lg cur node ctx v vis base Bv n₀ sk T g' (x, k'))
    (hnK : ¬ visKept vis base node) (hnL : node < Lg) (hnc : node ≠ cur) (hnr : node ≠ ctx) :
    write g' node (D.pk root B k) = g :=
  CtxRb.eq (hR'.1.write_node hnL hnc hnr hnK) hR.1 (by rw [getD_write_self, hR.2])

open Classical in
/-- **Whether a candidate has a position.** If the visit procedure `vp` acts by a constant `1`
and keeps the catalytic state, the visit of a candidate on `[u, 0, 0]` at the walk node returns
`1` if the run from the node of the candidate of side `0` reaches a stop, and `0`
otherwise, and restores the global registers. -/
theorem candReach_triple {S : Spec} {P : WithCalls} {w : List Bool} {W G n s sF unpair vp nV : ℕ}
    {a : DescentIdx} {Lb : ℕ → Prop} (hB : 7 ≤ B) (hW : 16 * (2 * s + 1) ≤ W)
    (hsF : sF ≤ s) (hsF₀ : 0 < sF) (hnth : PrimComputes P a.nth Nums.nth)
    (hdrop : PrimComputes P a.drop Nums.drop) (hcons : PrimComputes P a.cons Nums.cons)
    (hunpair : PrimComputes P unpair sideCode)
    (hnK : ¬ visKept vis base a.node) (hnL : a.node < Lg) (hnc : a.node ≠ cur)
    (hnr : a.node ≠ ctx) {T : VertexCatState Bv n₀}
    (hfit : ∀ g z, visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g z →
      D.Legal root Lb z → width g ≤ G)
    (hpkb : ∀ {k}, D.NodeLegal root k → D.pk root B k < 2 ^ s)
    {rs : List Record} {ℓ o x u : ℕ} {g : List ℕ}
    (hR : visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g (x, .walk rs ℓ o))
    (hz : D.Legal root Lb (x, .walk rs ℓ o))
    (hz' : D.Legal root Lb (x, candNode rs ℓ (sideCode u 0))) (hu : u < 2 ^ s)
    (hF : sideCode u 0 < 2 ^ sF) (hℓ : ℓ < 2 ^ sF) (ho : o < 2 ^ sF) (hm : rs.length < 2 ^ sF)
    (hV : ∀ g, visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g
      (x, candNode rs ℓ (sideCode u 0)) →
      S.Call P w W G vp g [rs.length, 0, 0] nV fun g' r =>
        (∃ k y, (D.tour root).stepN k (x, candNode rs ℓ (sideCode u 0)) = some y ∧
          stopAt rs.length y.2 = true ∧
          (∀ j < k, ∀ y', (D.tour root).stepN j (x, candNode rs ℓ (sideCode u 0)) = some y' →
            stopAt rs.length y'.2 = false) ∧
          visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g'
            (x, candNode rs ℓ (sideCode u 0)) ∧ r = 1 + 1) ∨
        ((∀ j y', (D.tour root).stepN j (x, candNode rs ℓ (sideCode u 0)) = some y' →
            stopAt rs.length y'.2 = false) ∧
          visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T g'
            (x, candNode rs ℓ (sideCode u 0)) ∧ r = 0))
    (hn : 16 * (2 * sF + 1) + 1 + nV ≤ n) :
    P.Triple w W G n (· = (g, [u, 0, 0])) (candEqBody a B unpair vp) fun z =>
      z.1 = g ∧ z.2.getD 0 0 = (decide (∃ k y, (D.tour root).stepN k
        (x, candNode rs ℓ (sideCode u 0)) = some y ∧ stopAt rs.length y.2 = true)).toNat := by
  have hRw : visR D root B Lg cur a.node ctx v vis base Bv n₀ sk T
      (write g a.node (D.pk root B (candNode rs ℓ (sideCode u 0))))
      (x, candNode rs ℓ (sideCode u 0)) :=
    ⟨hR.1.write_node hnL hnc hnr hnK, getD_write_self _ _ _⟩
  have hc := hV _ hRw
  have h1 : 1 < D.pk root B (.walk rs ℓ o) := by
    simpa [nc] using nc_lt_pk (D := D) (root := root) (B := B) (k := .walk rs ℓ o) (by simp)
  have h4 : 2 < 2 ^ s := by
    have : D.pk root B (.walk rs ℓ o) < 2 ^ s := hpkb hz.2
    omega
  by_cases hreach : ∃ k y, (D.tour root).stepN k (x, candNode rs ℓ (sideCode u 0)) = some y ∧
      stopAt rs.length y.2 = true
  · obtain ⟨k₀, y₀, hk₀, hs₀⟩ := hreach
    refine (candEq_triple (res := 2) (gEnd := g) hB hW hsF hsF₀ hnth hdrop hcons hunpair
      (hfit _ _ hR hz) hR.2 (hpkb hz.2) (hpkb hz'.2) hu (hfit _ _ hRw hz') ?_
      ⟨hc.1, hc.2.1, hc.2.2.1, fun g' r hq => ?_⟩ h4 (hfit _ _ hR hz) hn).conseq
      (fun _ h => h) fun z ⟨h1, h2⟩ => ⟨h1, by rw [h2, decide_eq_true ⟨k₀, y₀, hk₀, hs₀⟩]; rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact Nat.two_pow_pos _ | assumption
    rcases hc.2.2.2 g' r hq with ⟨k, y, -, -, -, hR', hr⟩ | ⟨hdead, -, -⟩
    · exact ⟨hR'.2, hfit _ _ hR' hz', visR_restore hR hR' hnK hnL hnc hnr, hr⟩
    · simp [hdead k₀ y₀ hk₀] at hs₀
  · refine (candEq_triple (res := 0) (gEnd := g) hB hW hsF hsF₀ hnth hdrop hcons hunpair
      (hfit _ _ hR hz) hR.2 (hpkb hz.2) (hpkb hz'.2) hu (hfit _ _ hRw hz') ?_
      ⟨hc.1, hc.2.1, hc.2.2.1, fun g' r hq => ?_⟩ (Nat.two_pow_pos s) (hfit _ _ hR hz)
      hn).conseq (fun _ h => h) fun z ⟨h1, h2⟩ => ⟨h1, by rw [h2, decide_eq_false hreach]; rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact Nat.two_pow_pos _ | assumption
    rcases hc.2.2.2 g' r hq with ⟨k, y, hk, hst, -, -, -⟩ | ⟨-, hR', hr⟩
    · exact absurd ⟨k, y, hk, hst⟩ hreach
    · exact ⟨hR'.2, hfit _ _ hR' hz', visR_restore hR hR' hnK hnL hnc hnr, hr⟩

end Leaf

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
