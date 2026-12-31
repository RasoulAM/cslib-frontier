/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRepRun

/-!
# The representative test of the capped descent in the layout of the assembly

The row procedures of the capped descent run in one layout of the global registers. It is the
layout of the visits (`visLayout`) with a node register below `2 ^ s` (`visFit`): the width of
the registers is a sum over them, so a write keeps a width bound only if every register is
small, and the node register is the one that `visLayout` leaves free. The register geometry and
the widths are bundled in `CapGeometry`, whose fields are the primitive facts. The facts derived
from them are lemmas on the structure: writing a small node or a small cursor keeps `visFit`
within the width.

A procedure with the body `capRepTestBody` meets the contract of the representative test `RepCall`
when the test of the positions meets `RepAtCall` in a layout that a write of a legal node keeps
(`repTest_repCall`), and W7's test of the positions meets `RepAtCall` in the layout of the visits
(`repAtCall_of_repSpec`), hence in `visFit`. So the two compose in `visFit`.

## Main definitions

* `CapGeometry`: the register geometry and the widths of the layout of the visits.
* `visFit`: the layout of the visits with a small node register.

## Main results

* `CapGeometry.n₀_le`: the cursors fit the word size.
* `visFit_unique`: `visFit` determines the cursor.
* `CapGeometry.visFit_small`: at a small cursor, the registers of `visFit` are small.
* `CapGeometry.visFit_write_node`, `CapGeometry.visFit_write_cur`: writing a small node at a
  small cursor, or a small cursor, keeps `visFit` within the width.
* `repTest_of_repSpec`: a procedure with the body `capRepTestBody` that asks W7's test of the
  positions meets `RepCall` in `visFit`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open Cslib.Catalytic NormalizedMoments

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ}
  {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

local notation "𝒟" => capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K

/-! ### The geometry of the layout of the visits -/

/-- **The register geometry and the widths of the layout of the visits**: `Lg` registers with the
cursor `cur`, the node `node`, the context `ctx` holding `v`, the stack `vis` and the twelve
registers of the vertex test from `vb` on; the block apart from the other four, and the cursor
and the node register in the layout and apart from the context, the stack and each other; a
growth `b` of the budget `V` of the visits; the packing radix `B` of the nodes; and `s`-bit values
for the context, the vertex test (hence for the cursors of `n₀` bits) and the budget of the
visits, within the widths `G` of the global registers and `W` of the local registers. -/
structure CapGeometry (Lg cur node ctx v vis vb Bv n₀ b V s G W B : ℕ) : Prop where
  /-- The growth of the budget per step is at least one. -/
  one_le_b : 1 ≤ b
  /-- The packing radix of the nodes (`PositionDescent.pk`) is at least seven. -/
  seven_le_B : 7 ≤ B
  /-- The block of the vertex test lies in the layout. -/
  block_le : vb + 12 ≤ Lg
  /-- The stack is apart from the block. -/
  vis_apart : vis < vb ∨ vb + 12 ≤ vis
  /-- The cursor is apart from the block. -/
  cur_apart : cur < vb ∨ vb + 12 ≤ cur
  /-- The context is apart from the block. -/
  ctx_apart : ctx < vb ∨ vb + 12 ≤ ctx
  /-- The node register is apart from the block. -/
  node_apart : node < vb ∨ vb + 12 ≤ node
  /-- The cursor lies in the layout. -/
  cur_lt : cur < Lg
  /-- The cursor is not the context. -/
  cur_ne_ctx : cur ≠ ctx
  /-- The cursor is not the stack. -/
  cur_ne_vis : cur ≠ vis
  /-- The node register lies in the layout. -/
  node_lt : node < Lg
  /-- The node register is not the cursor. -/
  node_ne_cur : node ≠ cur
  /-- The node register is not the context. -/
  node_ne_ctx : node ≠ ctx
  /-- The node register is not the stack. -/
  node_ne_vis : node ≠ vis
  /-- The context value fits the word size. -/
  v_lt : v < 2 ^ s
  /-- The state of the vertex test fits the word size. -/
  cat_lt : vertexCatBits Bv n₀ < s
  /-- The budget of the visits fits the word size. -/
  V_le : V ≤ 2 ^ s
  /-- The registers of the layout fit the width. -/
  width_le : Lg * (2 * s + 1) ≤ G
  /-- The local registers have room for nine values below `2 ^ s`. -/
  W_le : 9 * (2 * s + 1) ≤ W

/-- The fields of `CapGeometry` can hold together: twelve block registers, then the stack, the
cursor, the context and the node, with the single cursor `0` (`n₀ = 0`) and a budget of one
visit. -/
example (Bv : ℕ) : CapGeometry 16 13 15 14 0 12 0 Bv 0 1 1 (vertexCatBits Bv 0 + 1)
    (16 * (2 * (vertexCatBits Bv 0 + 1) + 1)) (9 * (2 * (vertexCatBits Bv 0 + 1) + 1)) 7 :=
  ⟨le_rfl, le_rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, Nat.two_pow_pos _, by omega, Nat.one_le_two_pow,
    le_rfl, le_rfl⟩

/-- **The layout of the assembly**: the layout of the visits (`visLayout`) with the node register
below `2 ^ s`. -/
def visFit (Lg cur node ctx v vis vb Bv n₀ b V R s : ℕ) (g : List ℕ) (x : ℕ) : Prop :=
  visLayout Lg cur node ctx v vis vb Bv n₀ b V R g x ∧ g.getD node 0 < 2 ^ s

/-- `visFit` determines the cursor. -/
theorem visFit_unique {Lg cur node ctx v vis vb Bv n₀ b V R s x x' : ℕ} {g : List ℕ}
    (h : visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x)
    (h' : visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x') : x = x' := by
  obtain ⟨⟨_, _, _, hC⟩, -⟩ := h
  obtain ⟨⟨_, _, _, hC'⟩, -⟩ := h'
  exact hC.1.2.1.symm.trans hC'.1.2.1

variable {Lg cur node ctx v vis vb Bv n₀ b V s G W B R : ℕ} {g : List ℕ}

/-- **The cursors fit the word size**: the state of the vertex test has at least `n₀` bits. -/
theorem CapGeometry.n₀_le (hG : CapGeometry Lg cur node ctx v vis vb Bv n₀ b V s G W B) :
    n₀ ≤ s :=
  (self_le_vertexCatBits Bv n₀).trans hG.cat_lt.le

/-- **The registers of the layout of the assembly are small**: at a cursor below `2 ^ s`, every
register of `visFit` is below `2 ^ s`. -/
theorem CapGeometry.visFit_small (hG : CapGeometry Lg cur node ctx v vis vb Bv n₀ b V s G W B)
    {x : ℕ} (h : visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x) (hx : x < 2 ^ s) :
    Small Lg s g := by
  obtain ⟨⟨t, T, htV, hC⟩, hn⟩ := h
  have ht : t < 2 ^ s := (Nat.lt_of_succ_le ((Nat.le_mul_of_pos_right _
    (Nat.pow_pos hG.one_le_b)).trans htV)).trans_le hG.V_le
  exact capLayout_small (pk := id) (z := (x, g.getD node 0)) ⟨hC, rfl⟩ hx hn hG.v_lt
    fun j _ => visVals_lt hG.cat_lt ht j

/-- **Writing the node register keeps the layout of the assembly**: a value below `2 ^ s` written
to the node register at a cursor below `2 ^ s` keeps `visFit`, within the width. -/
theorem CapGeometry.visFit_write_node {x u : ℕ}
    (hG : CapGeometry Lg cur node ctx v vis vb Bv n₀ b V s G W B)
    (h : visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x) (hx : x < 2 ^ s) (hu : u < 2 ^ s) :
    visFit Lg cur node ctx v vis vb Bv n₀ b V R s (write g node u) x ∧
      width (write g node u) ≤ G := by
  obtain ⟨⟨t, T, htV, hC⟩, -⟩ := h
  have hn := hG.node_apart
  have hv := hG.node_ne_vis
  have hC' := hC.write_node (u := u) hG.node_lt hG.node_ne_cur hG.node_ne_ctx
    (by unfold visKept; omega)
  have hnu : (write g node u).getD node 0 < 2 ^ s := by rwa [getD_write_self]
  have hF : visFit Lg cur node ctx v vis vb Bv n₀ b V R s (write g node u) x :=
    ⟨⟨t, T, htV, hC'⟩, hnu⟩
  exact ⟨hF, (hG.visFit_small hF hx).width_le.trans hG.width_le⟩

/-- **Writing the cursor register moves the layout of the assembly**: a value `y` below `2 ^ s`
written to the cursor register gives `visFit` at the cursor `y`, within the width. -/
theorem CapGeometry.visFit_write_cur {x y : ℕ}
    (hG : CapGeometry Lg cur node ctx v vis vb Bv n₀ b V s G W B)
    (h : visFit Lg cur node ctx v vis vb Bv n₀ b V R s g x) (hy : y < 2 ^ s) :
    visFit Lg cur node ctx v vis vb Bv n₀ b V R s (write g cur y) y ∧
      width (write g cur y) ≤ G := by
  obtain ⟨⟨t, T, htV, hC⟩, hn⟩ := h
  have hc := hG.cur_apart
  have hv := hG.cur_ne_vis
  have hC' := hC.write_cur (y := y) hG.cur_lt hG.cur_ne_ctx (by unfold visKept; omega)
  have hnu : (write g cur y).getD node 0 < 2 ^ s := by rwa [getD_write_ne hG.node_ne_cur]
  have hF : visFit Lg cur node ctx v vis vb Bv n₀ b V R s (write g cur y) y :=
    ⟨⟨t, T, htV, hC'⟩, hnu⟩
  exact ⟨hF, (hG.visFit_small hF hy).width_le.trans hG.width_le⟩

/-! ### The representative test -/

open Classical in
/-- **The representative test meets its contract in the layout of the visits**: a procedure `rt`
with the body `capRepTestBody` that asks a procedure `rep` meeting W7's `PositionDescent.repSpec`
meets `RepCall`, with the frame origin in the layout `visFit` of the geometry `CapGeometry`.
The other hypotheses are those of `repTest_repCall` and `repAtCall_of_repSpec` that are not facts
of the geometry. -/
theorem repTest_of_repSpec {Q : WithCalls} {w : List Bool} {W G s : ℕ} {A : RowArgIdx}
    {Y : RowCallIdx} {sel : ℕ → Spec} {precision : ℕ} {root : DescentRow P} {Lb : ℕ → Prop}
    {rt ol wk rep cl fr m m₁ m₃ nb : ℕ}
    {B Lg cur node ctx v vis vb Bv n₀ b V R sK sF sL : ℕ} {nr : List Record → ℕ → ℕ}
    (hS : sel rt = repTestSpec (P := P) read p N ζBits ηBits c margin G s A Y
      (FrameOrigin Q w W G s (Spec.pick sel) 𝒟 root Lb
        (fun _ => visFit Lg cur node ctx v vis vb Bv n₀ b V R s) node B A Y fr cl m₁ m₃) nb)
    (hbody : Q.body rt = capRepTestBody A.budget ol node wk rep cl fr)
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hwk : PrimComputes Q wk (walkCode 𝒟 root B))
    (hsel : sel rep = (𝒟).repSpec root Lb B Lg cur node ctx v vis vb Bv n₀ b V sK sF sL nr)
    (hrep : ∀ g args, (sel rep).HoldsAt Q w W G rep g args) (hv : (𝒟).Valid root Lb)
    (hR : (descentDigits p.walk N tokens + 5) * (root.budget + 1) + 1 ≤ R)
    (hG : CapGeometry Lg cur node ctx v vis vb Bv n₀ b V s G W B)
    (hLb : ∀ {y}, Lb y → y < 2 ^ n₀)
    (hsz : ∀ x rs ℓ o (r : DescentRow P), (𝒟).Legal root Lb (x, .walk rs ℓ o) →
      (𝒟).row root rs = some r → rs.length < 2 ^ sF ∧ ℓ < 2 ^ sF ∧ o < 2 ^ sF ∧
      2 * (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
        (r.group ℓ) < 2 ^ sF ∧
      Nat.pair (2 * (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
        (r.group ℓ)) (2 * (descentCandidates read p N ζBits ηBits c margin r
          (x : ZMod P)).count r.cap (r.group ℓ)) < 2 ^ sK)
    (hm : ∀ x rs ℓ o, (𝒟).Legal root Lb (x, .walk rs ℓ o) →
      16 * (2 * sK + 1) + 1 + (4 * (2 * sK + 1) + 1 + (16 * (2 * sF + 1) + 1 +
        (8 * (2 * sL + 1) + 1 + nr rs ℓ))) ≤ m)
    (hpk : ∀ k, (𝒟).NodeLegal root k → (𝒟).pk root B k < 2 ^ s)
    (hfix : ∀ q, read.position q =
      cappedPositionRead P read p N ζBits ηBits c margin precision concreteParams.K q)
    (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
    (hlow : ∀ r : RowCallData concreteParams.m, r.clock < M₀ → r.task.kind.isCorrection = true →
      ∀ x < P, read.position r x = ((low r).up r.port x).map Prod.snd)
    (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens) (hroot : root.budget ≤ M₀)
    (hnb : 8 * (2 * s + 1) + 1 + max m (max m₁ m₃) ≤ nb)
    (hfit : ∀ g₁ (r : DescentRow P), FrameAt A Y r g₁ → FrameOrigin Q w W G s (Spec.pick sel) 𝒟
      root Lb (fun _ => visFit Lg cur node ctx v vis vb Bv n₀ b V R s) node B A Y fr cl m₁ m₃ g₁ →
      width g₁ ≤ G → Y.curAt g₁ < P ∧ r.budget < 2 ^ s ∧
        ∀ ℓ < groups r.budget, CandidateRow.oldLen r.cap (r.group ℓ) < 2 ^ s) :
    RepCall (P := P) read p N ζBits ηBits c margin Q w W G s (Spec.pick sel) A Y
      (FrameOrigin Q w W G s (Spec.pick sel) 𝒟 root Lb
        (fun _ => visFit Lg cur node ctx v vis vb Bv n₀ b V R s) node B A Y fr cl m₁ m₃)
      rt nb := by
  refine repTest_repCall hS hbody hol hwk (fun g x rs ℓ o r k hE => repAtCall_of_repSpec hsel
    hrep hv hR hLb hG.seven_le_B hG.block_le hG.vis_apart hG.cur_apart hG.ctx_apart
    hG.node_apart hsz hm g x rs ℓ o r k ⟨hE.1.1, hE.2⟩)
    (fun g x k k' hE hz hk' => hG.visFit_write_node hE.1
      ((hLb hz.1).trans_le (Nat.pow_le_pow_right two_pos hG.n₀_le)) (hpk k' hk'))
    (fun _ g x ⟨⟨_, _, _, hC⟩, _⟩ => hC.1.1 ▸ hG.node_lt) hpk hG.seven_le_B hfix hbase hlow
    hbaseV hN hroot (by have := hG.W_le; omega) hnb hfit

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
