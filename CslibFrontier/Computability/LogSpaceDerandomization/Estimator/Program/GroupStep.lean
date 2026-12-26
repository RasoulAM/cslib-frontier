/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupCand

/-!
# One group of the clamped row from the previous group

The procedures of a group `j` at the budget `M` read the previous group `j - 1` only through its
updated entry (`UpdatedEntryAt`) and its default (`DefaultAt`), both at the need
`P = groupNeed α β c₀ M (j - 1)`. The group `0` reads no previous group, and there `P` is `0`.

The old entry procedure of the group (`oldEntryBody_oldEntryAt`) states its calls at the previous
group with the same three need constants as its own need. Those constants are free at a fixed
budget and group. For `0 < j < groups M` and the slack `d` of the group, the constants `ω * d`,
`ω * (M - 1)` and `P` give the need `P` at the group `j - 1` and `P + ω * d` at the group `j`
(`groupNeed_shift`). So the old entry procedure costs `P + ω * d`, where `ω` pays its frame and
the representative test.

The candidate entries combine the old entry, the delayed increment of need `nI` and the compiled
input expression. They cost
`max (P + ω * d) (nI + 3 * (2 * s + 1) + 1) + exprCost D retentionInputExpr`. This file does not
compare that cost with the budget `groupNeed α β c₀ M j` of the group; the assembly of the group
step does.

## Main results

* `candEntryAt_of_prev`: the candidate entries of a group from the updated entry and the default
  of the previous group, with the old entry procedure at `P + ω * d` and the cost above.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- **The need of the old entry procedure** of a group `0 < j < groups M`, for the slack `d` of
the group: the need constants `ω * d`, `ω * (M - 1)`
and `P` give the need `P` at the group `j - 1` and `P + ω * d` at the group `j`. -/
private theorem groupNeed_shift {ω M j : ℕ} (P : ℕ) (hj : 0 < j) (hjM : j < groups M) :
    groupNeed (ω * dyadicSlack (groups M) j) (ω * (M - 1)) P M (j - 1) = P ∧
      groupNeed (ω * dyadicSlack (groups M) j) (ω * (M - 1)) P M j =
        P + ω * dyadicSlack (groups M) j := by
  have h2 := dyadicSlack_succ (m := groups M) (i := j - 1) (by omega)
  rw [Nat.sub_add_cancel hj] at h2
  obtain ⟨e, rfl⟩ : ∃ e, M = e + 2 := by
    refine ⟨M - 2, (Nat.sub_add_cancel ?_).symm⟩
    by_contra h
    interval_cases M <;> simp [groups] at hjM <;> omega
  unfold groupNeed
  rw [h2, show e + 2 - 1 = e + 1 by omega]
  generalize dyadicSlack (groups (e + 2)) j = d
  constructor
  · rw [Nat.sub_eq_zero_of_le ((Nat.le_add_right _ (ω * d * e)).trans_eq (by ring))]
    omega
  · rw [Nat.sub_eq_of_eq_add (show ω * d * (e + 2) = ω * d + ω * (e + 1) * d by ring)]
    omega

section Specs

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {Q : WithCalls} {w : List Bool} {W G pl : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx} {J D α β c₀ : ℕ}

/-- **The candidate entries of a group from the previous group.** The compiled input expression
(`candEntry_candEntryAt`) over the old entry procedure `lf false` (`oldEntryBody_oldEntryAt`) and
the delayed increment procedure `inc` (`IncrAt`, of need `nI`) meets `CandEntryAt` at the group
`j`, with the updated entry procedure `ue` and the default procedure `df` of the previous group
at the need constants `α β c₀`. The old entry procedure, with need constants of its own at the
fixed budget and group (`groupNeed_shift`), costs the need of the previous group plus `ω * d`,
where `ω` covers its frame and the representative test (`hω`). The candidate entries cost the
larger of that and the cost of the increment, plus the cost of the expression. Whether this fits
the budget of the group `j` is left to the assembly of the group step. -/
theorem candEntryAt_of_prev {a : DescentIdx} {S : Spec} {ix : List ℕ → ℕ} {lf : Bool → ℕ}
    {cap rp ue df reach same nR nS sh inc nI ω J' B L s j : ℕ}
    (hp : Q.body (lf false) = oldEntryBody E.index E.group A.budget E.signal cap rp ue df)
    (hcap : PrimComputes Q cap fun M j =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (hrp : Q.body rp = isRepBody a reach same) (hpair : PrimComputes Q a.pair Nat.pair)
    (hR : RepCallsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J S reach same nR nS j)
    (hue : 0 < j →
      UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl ue Ok Y A E J D α β c₀ (j - 1))
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl df Ok Y A E J D α β c₀ (j - 1))
    (hOk : ∀ g, E.At A Ok M j g → 0 < j → Ok (write g E.group (j - 1)))
    (hcall : ∀ g v, A.call concreteParams.m Y (write g E.group v) = A.call concreteParams.m Y g)
    (hcur : Y.cur ≠ E.group) (hidx : E.index ≠ E.group) (hsig : E.signal ≠ E.group)
    (hg : ∀ g, E.At A Ok M j g → Small L s g ∧
      ∀ i ≤ g.getD E.index 0, Nat.pair
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i)
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i) <
          2 ^ s)
    (hN : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j < 2 ^ s)
    (hc : Compiled Q pl ix lf [] retentionInputExpr)
    (hdl : Q.body (lf true) = delayVarBody pl inc sh A.budget E.group)
    (hsh : (Q.prim sh).f ([M, j], w) = 3 * dyadicSlack (groups M) j)
    (hI : IncrAt P read p N ζBits ηBits c margin M Q w W G pl inc Ok Y A E J D 0 0 nI j)
    (hii : E.index ≠ pl) (hig : E.group ≠ pl) (hib : A.budget ≠ pl) (his : E.signal ≠ pl)
    (hpl : pl < L) (hMs : M < 2 ^ s) (hk : 3 * dyadicSlack (groups M) j < 2 ^ s)
    (hJ : J < 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 2 ≤ D) (hWB : 12 * (2 * B + 1) ≤ W) (hB : J' + 10 + 1024 ≤ 2 ^ B) (hJ' : J' + 10 ≤ J)
    (hω : 7 * (2 * s + 1) + 1 + (16 * (2 * s + 1) + 1 + max nR nS) ≤ ω) :
    CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl (ix []) Ok Y A E J' D 0 0
      (max ((if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + ω * dyadicSlack (groups M) j)
        (nI + 3 * (2 * s + 1) + 1) + exprCost D retentionInputExpr) j := by
  have hd := dyadicSlack_pos (groups M) j
  have hs : 16 ≤ 2 ^ s := by
    rcases Nat.lt_or_ge s 4 with h | h
    · interval_cases s <;> simp at hJ <;> omega
    · exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
  have hωd : ω ≤ ω * dyadicSlack (groups M) j := Nat.le_mul_of_pos_right _ hd
  have hO : OldEntryAt P read p N ζBits ηBits c margin M Q w W G pl (lf false) Ok Y A E J D 0 0
      ((if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + ω * dyadicSlack (groups M) j) j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine DigitProc.mono (oldEntryBody_oldEntryAt (α := 0) (β := 0)
        (c₀ := ω * dyadicSlack (groups M) 0) hp hcap hrp hpair hR (fun h => absurd h (by omega))
        (fun h => absurd h (by omega)) hOk hcall hcur hidx hsig hg hN hii hig hib his hpl hJ hs hW
        hG (by simp only [groupNeed]; omega) (fun h => absurd h (by omega))) (by simp [groupNeed])
    by_cases hjM : j < groups M
    · obtain ⟨h1, h3⟩ := groupNeed_shift (ω := ω) (groupNeed α β c₀ M (j - 1)) hj hjM
      refine DigitProc.mono (oldEntryBody_oldEntryAt hp hcap hrp hpair hR
        (fun h => DigitProc.mono (hue h) h1.ge) (fun h => DigitProc.mono (hdf h) h1.ge) hOk hcall
        hcur hidx hsig hg hN hii hig hib his hpl hJ hs hW hG (by omega) (fun _ => by omega)) ?_
      exact h3.le.trans (by simp [groupNeed, show j ≠ 0 by omega])
    · exact fun g hg => absurd hg.2.2.2 hjM
  exact candEntry_candEntryAt hc hdl hsh hO hI hMs hk hib hig (by omega) (by omega) hD hWB hB hJ'
    (by simp only [groupNeed, Nat.zero_mul, Nat.zero_sub, Nat.zero_add]; omega)

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
