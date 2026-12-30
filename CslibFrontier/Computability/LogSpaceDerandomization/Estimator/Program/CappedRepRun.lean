/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRepTest
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentRunBounds

/-!
# W7's test of the positions meets the contract of the representative test

The representative test in a frame (`capRepTestBody`) asks a test of the positions of the candidates
at a walk node of the layout (the contract `RepAtCall`). W7's test of the positions
(`PositionDescent.repSpec`) meets that contract in the layout of the visits (`visLayout`): the
registers split around the block of the vertex test (`visR_block`), the nodes of the candidates
are legal (`capDescent_candNode_legal`), and the run from each of them ends in time
(`PositionDescent.candRun_of_end`), since the run of the descent ends within a number of steps
linear in the budget (`PositionDescent.run_ends`).

## Main definitions

* `visLayout`: the layout of the visits with a stack that leaves room for the runs.

## Main results

* `PositionDescent.candRun_of_end`: a run that ends in time ends in time for `CandRun`.
* `capDescent_candNode_legal`: the nodes of the candidates of a legal walk node are legal.
* `repAtCall_of_repSpec`: a procedure that meets `PositionDescent.repSpec` meets `RepAtCall` in
  the layout of the visits.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open Cslib.Catalytic

/-! ### The runs from the candidates -/

namespace PositionDescent

variable {ρ : Type} {D : PositionDescent ρ ℕ} {root : ρ} {Lb : ℕ → Prop}

open scoped Classical in
/-- **The run from the node of a candidate ends in time** (`PositionDescent.CandRun`) if it ends
within `R` steps from a legal state, the legal cursors are below `2 ^ n₀`, and
`(s + 1) * b ^ (R + 1) ≤ V`: it stops first at the first stop, or ends without a stop. -/
theorem candRun_of_end (hv : D.Valid root Lb) {x : ℕ} {rs : List Record} {ℓ N b V n₀ s j R : ℕ}
    (hz : D.Legal root Lb (x, candNode rs ℓ (candCode N j)))
    (hend : ∃ M ye, M ≤ R ∧ (D.tour root).stepN M (x, candNode rs ℓ (candCode N j)) = some ye ∧
      (D.tour root).step ye = none)
    (hLb : ∀ {y}, Lb y → y < 2 ^ n₀) (hV : (s + 1) * b ^ (R + 1) ≤ V) :
    D.CandRun root x rs ℓ N b V n₀ s j := by
  obtain ⟨M, ye, hMR, hM, he⟩ := hend
  have hVi : ∀ i ≤ R, (s + 1) * b ^ (i + 1) ≤ V := fun i hi => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))) hV
  by_cases hs : ∃ i y, (D.tour root).stepN i (x, candNode rs ℓ (candCode N j)) = some y ∧
      stopAt rs.length y.2 = true
  · obtain ⟨y, hy, hys⟩ := Nat.find_spec hs
    refine ⟨Nat.find hs, y, hy, fun i hi y' hy' => ?_, .inl hys,
      hLb ((sound hv).legal_stepN hz hy).1, hVi _ ((le_of_stepN hy hM he).trans hMR)⟩
    exact Bool.eq_false_iff.mpr fun h => Nat.find_min hs hi ⟨y', hy', h⟩
  · push Not at hs
    refine ⟨M, ye, hM, fun i _ y hy => ?_, .inr ⟨he, fun i y hy => ?_⟩,
      hLb ((sound hv).legal_stepN hz hM).1, hVi M hMR⟩ <;> simpa using hs i y hy

end PositionDescent

/-! ### The nodes of the candidates -/

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ}
  {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

local notation "𝒟" => capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K

/-- **The nodes of the candidates are legal**: at a legal walk node `walk rs ℓ o` whose records
replay to the row `r`, the node of a candidate `j` of the group `ℓ` is legal, a walk node of the
next group for an old candidate and a chosen node of the group for a term. -/
theorem capDescent_candNode_legal {root : DescentRow P} {Lb : ℕ → Prop} {x : ℕ}
    {rs : List Record} {ℓ o j : ℕ} {r : DescentRow P} (y : ZMod P)
    (hz : (𝒟).Legal root Lb (x, .walk rs ℓ o)) (hrow : (𝒟).row root rs = some r)
    (hj : j < (descentCandidates read p N ζBits ηBits c margin r y).count r.cap (r.group ℓ)) :
    (𝒟).Legal root Lb
      (x, candNode rs ℓ (candCode (CandidateRow.oldLen r.cap (r.group ℓ)) j)) := by
  obtain ⟨hx, hs, r', hr', hℓ, -⟩ := hz
  obtain rfl : r = r' := Option.some_injective _ (hrow.symm.trans hr')
  refine ⟨hx, ?_⟩
  rw [CandidateRow.count_eq, descentCandidates_terms] at hj
  rw [candNode_candCode]
  by_cases ho : j < CandidateRow.oldLen r.cap (r.group ℓ)
  · simp only [ho, ↓reduceIte]
    cases hg : r.group ℓ with
    | zero => simp [hg, CandidateRow.oldLen] at ho
    | succ i =>
      rw [hg, CandidateRow.oldLen] at ho
      have hi : r.group (ℓ + 1) = i := by
        unfold DescentRow.group at hg ⊢
        omega
      refine ⟨hs, r, hrow, ?_, ?_⟩
      · change ℓ + 1 < groups r.budget
        unfold DescentRow.group at hg
        omega
      · change j < r.cap (r.group (ℓ + 1))
        rwa [hi]
  · simp only [ho, ↓reduceIte]
    refine ⟨hs, r, hrow, hℓ, ?_⟩
    change _ < descCount concreteParams.m p.walk N (dyadicSlack (groups r.budget) (r.group ℓ))
    omega

/-! ### The test of the positions in the layout of the visits -/

/-- **The layout of the visits** at the cursor `x`: the layout of a visit (`visR` without its
node) for some stack `s` and catalytic state `T`, with `(s + 1) * b ^ (R + 1) ≤ V`, so that a run
of at most `R` steps fits the budget `V` of the visits. -/
def visLayout (Lg cur node ctx v vis vb Bv n₀ b V R : ℕ) (g : List ℕ) (x : ℕ) : Prop :=
  ∃ (s : ℕ) (T : VertexCatState Bv n₀), (s + 1) * b ^ (R + 1) ≤ V ∧
    CtxRb Lg cur node ctx v (visKept vis vb) (visVals vis vb s (visBlock Bv n₀ T)) g x

open Classical in
/-- **W7's test of the positions meets the contract of the representative test**: a procedure
`rep` that meets `PositionDescent.repSpec` meets `RepAtCall` in the layout of the visits, with
the block of the vertex test apart from the cursor, the context, the stack and the node
registers, legal cursors below `2 ^ n₀`, room for runs of `R` steps, the numbers of the legal
walk nodes and twice the counts of their groups below `2 ^ sF`, the pairs of twice the counts
below `2 ^ sK`, and the budget `m` above that of `repSpec` at the legal walk nodes. -/
theorem repAtCall_of_repSpec {Q : WithCalls} {w : List Bool} {W G : ℕ} {sel : ℕ → Spec}
    {root : DescentRow P} {Lb : ℕ → Prop}
    {B Lg cur node ctx v vis vb Bv n₀ b V R sK sF sL rep m : ℕ} {nr : List Record → ℕ → ℕ}
    (hsel : sel rep = (𝒟).repSpec root Lb B Lg cur node ctx v vis vb Bv n₀ b V sK sF sL nr)
    (hrep : ∀ g args, (sel rep).HoldsAt Q w W G rep g args) (hv : (𝒟).Valid root Lb)
    (hR : (descentDigits p.walk N tokens + 5) * (root.budget + 1) + 1 ≤ R)
    (hLb : ∀ {y}, Lb y → y < 2 ^ n₀) (hB : 7 ≤ B) (hL : vb + 12 ≤ Lg)
    (hvis : vis < vb ∨ vb + 12 ≤ vis) (hc : cur < vb ∨ vb + 12 ≤ cur)
    (hr : ctx < vb ∨ vb + 12 ≤ ctx) (hn : node < vb ∨ vb + 12 ≤ node)
    (hsz : ∀ x rs ℓ o (r : DescentRow P), (𝒟).Legal root Lb (x, .walk rs ℓ o) →
      (𝒟).row root rs = some r → rs.length < 2 ^ sF ∧ ℓ < 2 ^ sF ∧ o < 2 ^ sF ∧
      2 * (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
        (r.group ℓ) < 2 ^ sF ∧
      Nat.pair (2 * (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
        (r.group ℓ)) (2 * (descentCandidates read p N ζBits ηBits c margin r
          (x : ZMod P)).count r.cap (r.group ℓ)) < 2 ^ sK)
    (hm : ∀ x rs ℓ o, (𝒟).Legal root Lb (x, .walk rs ℓ o) →
      16 * (2 * sK + 1) + 1 + (4 * (2 * sK + 1) + 1 + (16 * (2 * sF + 1) + 1 +
        (8 * (2 * sL + 1) + 1 + nr rs ℓ))) ≤ m) :
    RepAtCall read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G (Spec.pick sel)
      root Lb (fun _ => visLayout Lg cur node ctx v vis vb Bv n₀ b V R) node B rep m := by
  intro g x rs ℓ o r k hE hz hrow hk _
  obtain ⟨⟨s, T, hsV, hC⟩, hnd⟩ := hE
  obtain ⟨hl, hgb, hT⟩ := visR_block (D := 𝒟) (root := root) (B := B) ⟨hC, hnd⟩ hL hvis hc hr hn
  obtain ⟨hF, hℓ, ho, h2c, hpair⟩ := hsz x rs ℓ o r hz hrow
  have hN₀ : CandidateRow.oldLen r.cap (r.group ℓ) ≤
      (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap (r.group ℓ) := by
    rw [CandidateRow.count_eq]
    omega
  set cnt := (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
    (r.group ℓ)
  set N₀ := CandidateRow.oldLen r.cap (r.group ℓ)
  have hcode : ∀ j < cnt, candCode N₀ j < 2 * cnt := fun j hj => by
    rw [candCode_eq]
    split_ifs <;> omega
  have hlp := Nat.left_le_pair (2 * cnt) (2 * cnt)
  rw [Spec.pick_call, hsel]
  rw [hsel] at hrep
  refine ⟨hrep g _, ⟨k, N₀, T, g.take vb, g.drop (vb + 12), x, rs, ℓ, o, s, rfl, hgb, hl, hT, hz,
    by omega, hℓ, ho, hF, fun j hj => ?_⟩, ?_, fun g' v' ⟨hg', hv'⟩ => ⟨hg', ?_⟩⟩
  · have hjc : j < cnt := by omega
    have hzj := capDescent_candNode_legal (x : ZMod P) hz hrow hjc
    obtain ⟨M, ye, hM, hst, he⟩ := PositionDescent.run_ends capDescent_budgeted
      (fun {c _} h => c.slack_bounds h) hv hzj
    exact ⟨hzj, (hcode j hjc).trans_le (by omega), ((Nat.pair_lt_pair_left _ (hcode j hjc)).trans
      (Nat.pair_lt_pair_right _ (hcode j hjc))).trans hpair,
      candRun_of_end hv hzj ⟨M, ye, hM.trans hR, hst, he⟩ hLb hsV⟩
  · simp only [PositionDescent.repSpec, PositionDescent.candEqSpec, heldNode_eq hB hnd]
    exact hm x rs ℓ o hz
  · rw [hv' rs ℓ o (heldNode_eq hB hnd), hC.1.2.1]
    rfl

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
