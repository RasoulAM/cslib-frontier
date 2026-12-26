/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupCand
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupIncr
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Increment
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.PrimSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The increment procedure of a group

The increment of a group at the representative `y` of a candidate is the doubled sum tree over
the contributions of the descriptors of the group (`incrementLeaves_sumHyp`,
`incrementDigits_digitProc`). The tree reads the number of descriptors, the number of its leaves
and of its doublings, and the decoding reads the slack of the group, from global registers; the
tree also needs its offset register and the fields of the decoding at zero. This file asks the
tree in a frame that saves those registers, sets them from the budget and the group, and restores
them afterwards (`withPrimsBody`), so that the tree answers the increment digits at the registers
of a request (`incrSum_digitProc`). The frame needs no known values of the registers at the
request: an increment asked again inside the tree, by a leaf that reads a child row, finds the
registers of the outer frame and puts them back. The file also gives the representative test of a
candidate as a test procedure (`repTestBody_testProc`), which gates the increment: without a
representative the increment is zero.

The increment procedure of a group is that gate around the sum tree (`gateBody`), with the
endpoint test of `incrTestBody` at the leaves (`incrTestBody_sumTestProc`); it meets its
specification `IncrAt` (`incrBody_incrAt`).

## Main definitions

* `repTestBody`: the representative test of the candidate of a request.
* `incrSumRegs`: the registers of the sum tree, as the frame sets them.

## Main results

* `incrSumRegs_dblOk`: the set registers start the doubled sum tree.
* `repTestBody_testProc`: the representative test answers `IsRep`.
* `incrSum_digitProc`: the sum tree in its frame answers the increment digits at the registers of
  a request.
* `incrTestBody_sumTestProc`: the endpoint test is the test of the leaves of the sum tree.
* `incrBody_incrAt`: the gated increment sum meets `IncrAt`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open Turing.MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The bodies -/

/-- **The representative test** of the candidate in global register `ii` of the group in `ig`,
with the budget in `ib`: the primitive `cap` gives the length `n` of the list before the group,
and procedure `rp` tests the candidate on `[c, n]`. -/
@[expose] def repTestBody (ii ib ig cap rp : ℕ) : Stmt :=
  .seq (.load 1 ii) <| .seq (.load 2 ib) <| .seq (.load 3 ig) <|
  .seq (.prim 4 cap [.reg 2, .reg 3]) (.call 0 rp [.reg 1, .reg 4])

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The representative test -/

section Specs

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {pl J : ℕ} {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx}
  {E : GroupArgIdx}

open Classical in
/-- **The representative test meets its test specification**: at the registers of the group `j`,
`repTestBody` answers whether the candidate in the index register is a representative of the
candidates of the group (`IsRep`), from the position tests `RepCallsAt` that `isRepBody` asks.
The frame holds the candidate, the budget, the group and the length `n` of the list before the
group; `hg` and `hN` are as for `oldEntryBody_oldEntryAt`. -/
theorem repTestBody_testProc {a : DescentIdx} {S : Spec} {rt cap rp reach same nR nS L s j n : ℕ}
    (hb : Q.body rt = repTestBody E.index A.budget E.group cap rp)
    (hcap : (Q.prim cap).f ([M, j], w) =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (hrp : Q.body rp = isRepBody a reach same) (hpair : PrimComputes Q a.pair Nat.pair)
    (hR : RepCallsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J S reach same nR nS j)
    (hg : ∀ g, E.At A Ok M j g → Small L s g ∧
      ∀ i ≤ g.getD E.index 0, Nat.pair
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i)
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i) <
          2 ^ s)
    (hN : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j < 2 ^ s)
    (hii : E.index ≠ pl) (hib : A.budget ≠ pl) (hig : E.group ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hs : 0 < s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hn : 5 * (2 * s + 1) + 1 + (16 * (2 * s + 1) + 1 + max nR nS) ≤ n) :
    TestProc Q w W G pl rt (E.At A Ok M j) (fun g => decide
      (IsRep (candRead P read p N ζBits ηBits c margin Y A j g) (g.getD E.index 0))) J n := by
  intro g hA t ht
  rw [hb]
  obtain ⟨hgs, hsz⟩ := hg g hA
  have s0 : Small L s (write g pl t) := hgs.write hpl (by omega)
  have hG0 := s0.width_le.trans hG
  refine Triple.load_seq_of_small (i := 1) (c := 5) (r := []) (by omega) hG0
    ⟨Nat.zero_le _, by simp⟩ (by omega) (s0.getD_lt _) fun s1 => ?_
  refine Triple.load_seq_of_small (i := 2) (by omega) hG0 s1 (by omega) (s0.getD_lt _) fun s2 => ?_
  refine Triple.load_seq_of_small (i := 3) (by omega) hG0 s2 (by omega) (s0.getD_lt _) fun s3 => ?_
  rw [getD_write_ne hii, getD_write_ne hib, getD_write_ne hig, hA.2.1, hA.2.2.1] at s3 ⊢
  have e4 : (Q.prim cap).f ([Expr.reg 2, .reg 3].map (·.eval (write (write (write [] 1
      (g.getD E.index 0)) 2 M) 3 j)), w) =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j := by
    simp [hcap, getD_write]
  refine Triple.prim_seq_of_small (i := 4) (by omega) hG0 s3 (by omega) (by rw [e4]; exact hN)
    fun s4 => ?_
  rw [e4] at s4 ⊢
  rintro _ rfl
  obtain ⟨⟨g', r'⟩, hr, hg', hv⟩ := isRep_triple (n := 16 * (2 * s + 1) + 1 + max nR nS) hW hs
    hpair hG0 hN hsz (hR g hA t ht) le_rfl _ rfl
  dsimp only at hg' hv
  subst hg'
  have ha : [Expr.reg 1, .reg 4].map (·.eval (write (write (write (write [] 1 (g.getD E.index 0))
      2 M) 3 j) 4 (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j))) =
      [g.getD E.index 0,
        CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j] := by
    simp [getD_write]
  have hv1 : r'.getD 0 0 < 2 ^ s := by
    rw [hv]
    exact (Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hs.ne')
  refine ⟨_, .call (fits_of_small (by omega) hG0 s4) (by rw [ha, hrp]; exact hr)
    (fits_of_small (by omega) hG0 (s4.write (by omega) hv1)) (by have := s4.width_le; omega),
    rfl, ?_⟩
  simp only [getD_write_self, hv]
  by_cases h : IsRep (candRead P read p N ζBits ηBits c margin Y A j g) (g.getD E.index 0) <;>
    simp [h]

end Specs

/-! ### The sum tree in its frame -/

/-- The registers of the sum tree of the group `j` at budget `M`, as its frame sets them: the
slack `d` in `R.slack`, the number `n` of descriptors in `a.cnt`, the number `u + 1` of doublings
in `a.dk` and the number `2 ^ (u + 1)` of leaves in `a.half`, for `u` the binary logarithm of
`n`, and zeros in the offset register `a.off` and in the fields of the decoding. -/
@[expose] def incrSumRegs (a : SumIdx) (R : DecodeIdx) (m walk N M j : ℕ) (g : List ℕ) :
    List ℕ :=
  writes g ([(R.slack, dyadicSlack (groups M) j),
    (a.cnt, descCount m walk N (dyadicSlack (groups M) j)),
    (a.dk, (descCount m walk N (dyadicSlack (groups M) j)).log2 + 1),
    (a.half, 2 ^ ((descCount m walk N (dyadicSlack (groups M) j)).log2 + 1))] ++
    (a.off :: R.outputs).map (·, 0))

/-- **The sum tree starts at the set registers.** For global registers `g₀` of length `L` with
values at most `V`, the registers `incrSumRegs … g₀` start a doubled tree of `2 ^ (u + 1)` leaves
with `u + 1` doublings, for `u` the binary logarithm of the number `k` of descriptors, over base
registers (`DecodeIdx.SumBase`) that agree with `incrSumRegs … g₀` outside the registers that the
tree writes; the count is `k`. The offset and the three other registers of the tree are distinct,
and the half, count and doubling registers are not fields of the decoding; the offset may be one,
as both writes to it are zero. -/
theorem incrSumRegs_dblOk {m V L : ℕ} {a : SumIdx} {R : DecodeIdx} {g₀ : List ℕ}
    {p : EstimatorParams} {τ : RowTaskData m} {N M j P' ζBits c margin : ℕ}
    (hreg : a.off ≠ a.half ∧ a.off ≠ a.cnt ∧ a.off ≠ a.dk ∧ a.half ≠ a.cnt ∧ a.half ≠ a.dk ∧
      a.cnt ≠ a.dk)
    (hhalf : a.half ∉ R.outputs ∧ a.half < L) (hdk : a.dk ∉ R.outputs ∧ a.dk < L)
    (hcnt : a.cnt ∉ R.outputs ∧ a.cnt < L) (hslL : R.slack < L) (hoffL : a.off < L)
    (hout : ∀ o ∈ R.outputs, o < L) (hg₀ : g₀.length = L ∧ ∀ v ∈ g₀, v ≤ V)
    (hpin : R.Pinned p τ N M (dyadicSlack (groups M) j) P' ζBits c margin
      (incrSumRegs a R m p.walk N M j g₀))
    (hbd : ∀ i < descCount m p.walk N (dyadicSlack (groups M) j),
      R.Bounded m V (write (incrSumRegs a R m p.walk N M j g₀) R.idx i))
    (hdV : dyadicSlack (groups M) j ≤ V)
    (huV : 2 ^ ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1) ≤ V) :
    DblOk a (R.SumBase m p τ N M (dyadicSlack (groups M) j) P' ζBits c margin V L a.cnt
        fun g => ∀ r ∉ [a.off, a.half, a.dk],
          g.getD r 0 = (incrSumRegs a R m p.walk N M j g₀).getD r 0)
      V (descCount m p.walk N (dyadicSlack (groups M) j)).log2
      ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1)
      (incrSumRegs a R m p.walk N M j g₀) ∧
    (incrSumRegs a R m p.walk N M j g₀).getD a.cnt 0 =
      descCount m p.walk N (dyadicSlack (groups M) j) := by
  obtain ⟨hoh, hoc, hodk, hhc, hhdk, hcdk⟩ := hreg
  obtain ⟨hL, hV⟩ := hg₀
  set k := descCount m p.walk N (dyadicSlack (groups M) j)
  have hku : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
  have hu : k.log2 + 1 < 2 ^ (k.log2 + 1) := Nat.lt_two_pow_self
  have hF : incrSumRegs a R m p.walk N M j g₀ = writes (write (write (write (write g₀ R.slack
      (dyadicSlack (groups M) j)) a.cnt k) a.dk (k.log2 + 1)) a.half (2 ^ (k.log2 + 1)))
      ((a.off :: R.outputs).map (·, 0)) := rfl
  have hrd : ∀ r, r ≠ a.off → r ∉ R.outputs → (incrSumRegs a R m p.walk N M j g₀).getD r 0 =
      (write (write (write (write g₀ R.slack (dyadicSlack (groups M) j)) a.cnt k) a.dk
        (k.log2 + 1)) a.half (2 ^ (k.log2 + 1))).getD r 0 := fun r h₁ h₂ => by
    rw [hF, getD_writes_of_not_mem (by simp [Function.comp_def, h₁, h₂])]
  have Fz : ∀ o ∈ a.off :: R.outputs, (incrSumRegs a R m p.walk N M j g₀).getD o 0 = 0 :=
    fun o ho => by
      rw [hF]
      exact getD_writes_of_forall (by simpa [Function.comp_def] using ho) fun q hq _ => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
        rfl
  have Fcn : (incrSumRegs a R m p.walk N M j g₀).getD a.cnt 0 = k := by
    rw [hrd _ (Ne.symm hoc) hcnt.1, getD_write_ne (Ne.symm hhc), getD_write_ne hcdk,
      getD_write_self]
  have hkeys : ∀ q ∈ [(R.slack, dyadicSlack (groups M) j), (a.cnt, k), (a.dk, k.log2 + 1),
      (a.half, 2 ^ (k.log2 + 1))] ++ (a.off :: R.outputs).map (·, 0),
      q.1 < g₀.length ∧ q.2 ≤ V := by
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false, hL]
    rintro q ((rfl | rfl | rfl | rfl) | ⟨o, rfl | ho, rfl⟩)
    exacts [⟨hslL, hdV⟩, ⟨hcnt.2, by omega⟩, ⟨hdk.2, by omega⟩, ⟨hhalf.2, huV⟩,
      ⟨hoffL, Nat.zero_le _⟩, ⟨hout o ho, Nat.zero_le _⟩]
  have Foff := Fz a.off List.mem_cons_self
  refine ⟨⟨⟨⟨(length_writes fun q hq => (hkeys q hq).1).trans hL,
    forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hV fun q hq => (hkeys q hq).2,
    fun o ho => Fz o (List.mem_cons_of_mem _ ho), hpin, fun i hi => hbd i (Fcn ▸ hi),
    fun _ _ => rfl⟩, by rw [hrd _ (Ne.symm hoh) hhalf.1, getD_write_self],
    by rw [Foff, Nat.zero_add]; exact huV, Fcn ▸ (hku.trans_le huV).le⟩, Foff,
    by rw [hrd _ (Ne.symm hodk) hdk.1, getD_write_ne (Ne.symm hhdk), getD_write_self],
    (hu.trans_le huV).le⟩, Fcn⟩

/-- **Digits in the frame of the sum tree.** If the body at `sb` asks the doubled sum tree `a.dbl`
with the registers of the sum tree saved, set from the budget `M` in `ib` and the group `j` in
`ig` by the primitives `ksl`, `kcn`, `kdk`, `khf` and the zero primitive `kz`, and restored
(`withPrimsBody`), and `a.dbl` answers the digits `x` at the set registers `incrSumRegs … g₀`,
then `sb` answers them at `g₀`. The `L` registers of `g₀` and the set values are at most
`V < 2 ^ s`. -/
private theorem incrFrame_digitProc {m sb ksl kcn kdk khf kz ib ig pl walk N M j J D b V L s : ℕ}
    {a : SumIdx} {R : DecodeIdx} {g₀ : List ℕ} {Ok' : List ℕ → Prop} {x : List ℕ → ℕ → Dig}
    (hsb : Q.body sb = withPrimsBody ([(R.slack, ksl), (a.cnt, kcn), (a.dk, kdk), (a.half, khf)] ++
      (a.off :: R.outputs).map (·, kz)) ib ig a.dbl)
    (h₁ : (Q.prim ksl).f ([M, j], w) = dyadicSlack (groups M) j)
    (h₂ : (Q.prim kcn).f ([M, j], w) = descCount m walk N (dyadicSlack (groups M) j))
    (h₃ : (Q.prim kdk).f ([M, j], w) = (descCount m walk N (dyadicSlack (groups M) j)).log2 + 1)
    (h₄ : (Q.prim khf).f ([M, j], w) =
      2 ^ ((descCount m walk N (dyadicSlack (groups M) j)).log2 + 1))
    (h₀ : (Q.prim kz).f ([M, j], w) = 0)
    (hd : DigitProc Q w W G pl a.dbl Ok' (fun g t => (x g t).val) J D b)
    (hOk : Ok' (incrSumRegs a R m walk N M j g₀))
    (hg₀ : g₀.length = L ∧ (∀ v ∈ g₀, v ≤ V) ∧ g₀.getD ib 0 = M ∧ g₀.getD ig 0 = j)
    (hreg : ∀ r ∈ [R.slack, a.cnt, a.dk, a.half, a.off] ++ R.outputs, r ≠ pl ∧ r < L)
    (hib : ib ≠ pl) (hig : ig ≠ pl) (hpl : pl < L) (hdV : dyadicSlack (groups M) j ≤ V)
    (huV : 2 ^ ((descCount m walk N (dyadicSlack (groups M) j)).log2 + 1) ≤ V) (hVs : V < 2 ^ s)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 27 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    DigitProc Q w W G pl sb (· = g₀) (fun _ t => (x (incrSumRegs a R m walk N M j g₀) t).val)
      J D (b + 27 * (2 * s + 1) + 1) := by
  obtain ⟨hL, hV, hM, hj⟩ := hg₀
  set k := descCount m walk N (dyadicSlack (groups M) j)
  have hku : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
  have hu : k.log2 + 1 < 2 ^ (k.log2 + 1) := Nat.lt_two_pow_self
  have hmem : ∀ {e : ℕ × ℕ} {P : ℕ × ℕ → Prop},
      e ∈ [(R.slack, ksl), (a.cnt, kcn), (a.dk, kdk), (a.half, khf)] ++
        (a.off :: R.outputs).map (·, kz) →
      P (R.slack, ksl) → P (a.cnt, kcn) → P (a.dk, kdk) → P (a.half, khf) →
      (∀ r ∈ a.off :: R.outputs, P (r, kz)) → P e := by
    intro e P he p₁ p₂ p₃ p₄ p₀
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩
    exacts [p₁, p₂, p₃, p₄, p₀ r (by simpa using hr)]
  have hr : ∀ r ∈ a.off :: R.outputs, r ≠ pl ∧ r < L := fun r hr => hreg r (by simp_all)
  have hF : ∀ g, g = g₀ → writes g (([(R.slack, ksl), (a.cnt, kcn), (a.dk, kdk), (a.half, khf)] ++
      (a.off :: R.outputs).map (·, kz)).map fun e =>
        (e.1, (Q.prim e.2).f ([g.getD ib 0, g.getD ig 0], w))) =
      incrSumRegs a R m walk N M j g₀ := by
    rintro g rfl
    simp [incrSumRegs, hM, hj, h₁, h₂, h₃, h₄, h₀, Function.comp_def, k]
  refine (withPrimsBody_digitProc (L := L) (s := s) (x := x) hsb hd (fun g hg => hF g hg ▸ hOk)
    (fun g hg => ?_) (fun e he => hmem (P := fun e => e.1 ≠ pl) he (hreg _ (by simp)).1
      (hreg _ (by simp)).1 (hreg _ (by simp)).1 (hreg _ (by simp)).1 fun r h => (hr r h).1)
    hib hig hpl hJ hs (by simpa [DecodeIdx.outputs] using hW) hG).congr fun g hg => by rw [hF g hg]
  rw [hg]
  have hv : ∀ v ≤ V, v < 2 ^ s := fun v h => h.trans_lt hVs
  refine ⟨⟨hL.le, fun v h => hv v (hV v h)⟩, fun e he => hmem (P := fun e =>
    e.1 < g₀.length ∧ (Q.prim e.2).f ([g₀.getD ib 0, g₀.getD ig 0], w) < 2 ^ s) he ?_ ?_ ?_ ?_ ?_⟩
  · exact ⟨hL ▸ (hreg _ (by simp)).2, by
    simpa [h₁, hM, hj] using hv _ hdV⟩
  · exact ⟨hL ▸ (hreg _ (by simp)).2, by
    simpa [h₂, hM, hj] using hv _ (hku.trans_le huV).le⟩
  · exact ⟨hL ▸ (hreg _ (by simp)).2, by
    simpa [h₃, hM, hj] using hv _ (hu.trans_le huV).le⟩
  · exact ⟨hL ▸ (hreg _ (by simp)).2, by
    simpa [h₄, hM, hj] using hv _ huV⟩
  · exact fun r h => ⟨hL ▸ (hr r h).2, by simp [hM, hj, h₀]⟩

/-- **The increment in its frame.** At the global registers `g₀` of a request with the budget `M`
in `ib` and the group `j` in `ig`, the procedure `sb` saves the registers of the sum tree, sets
them (`withPrimsBody`, `incrSumRegs`), asks the doubled sum tree over the contribution leaves
(`incrementLeaves_sumHyp`, `incrementDigits_digitProc`) and restores them; it answers the
increment digits of the group at `y` with the signal `ν`. The primitive `kz` gives the zeros of
the offset register and of the fields. The test `tst` of the leaves (`htst`) and the operand
procedure `t.opnd` (`hz`) are asked at the decoded registers of the tree, which agree with
`incrSumRegs … g₀` outside the registers of the tree (`a.off`, `a.half`, `a.dk`). So they agree
with the request `g₀` itself outside the frame targets (the set registers and the fields) and the
place: the request registers that the leaves read, such as the cursor and the stored call, keep
their values. The
parameters of the row are pinned and the decoding is bounded at the set registers; the values are
at most `V < 2 ^ s`. -/
theorem incrSum_digitProc {m sb ksl kcn kdk khf kz ib ig st' dd cl' tst pl J JL Jt D b B V L
    s n bb : ℕ} {a : SumIdx} {R : DecodeIdx} {t : TermIdx} {g₀ : List ℕ}
    (read : DescriptorRead m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M P' ζBits c margin : ℕ) (σ : EnvData 3) (x j y : ℕ) (ν : Fin 2)
    (hsb : Q.body sb = withPrimsBody ([(R.slack, ksl), (a.cnt, kcn), (a.dk, kdk), (a.half, khf)] ++
      (a.off :: R.outputs).map (·, kz)) ib ig a.dbl)
    (h₁ : (Q.prim ksl).f ([M, j], w) = dyadicSlack (groups M) j)
    (h₂ : (Q.prim kcn).f ([M, j], w) = descCount m p.walk N (dyadicSlack (groups M) j))
    (h₃ : (Q.prim kdk).f ([M, j], w) = (descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1)
    (h₄ : (Q.prim khf).f ([M, j], w) =
      2 ^ ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1))
    (h₀ : (Q.prim kz).f ([M, j], w) = 0)
    (hnode : Q.body a.node = nodeBody a) (hclip : Q.body a.clip = clipBody pl a.avg 0)
    (havg : Q.body a.avg = avgBody pl a.left a.right) (hleft : Q.body a.left = leftBody a)
    (hright : Q.body a.right = rightBody a) (hdbl : Q.body a.dbl = dblBody a)
    (hdclip : Q.body a.dclip = clipBody pl a.davg 1)
    (hdavg : Q.body a.davg = avgBody pl a.dwrap a.dwrap) (hdwrap : Q.body a.dwrap = dwrapBody a)
    (hself : Q.body a.leaf = setBody st' dd cl') (hst' : Q.body st' = decodeBody m R)
    (hcl' : Q.body cl' = clearBody R) (hdd : Q.body dd = gateBody tst t.self)
    (hterm : Q.body t.self = termBody t) (hneg : Q.body t.neg = negBody t.mul)
    (hmul : Q.body t.mul = prodBody pl t.cst t.opnd)
    (hcst : Q.body t.cst = constVarBody pl t.num t.den)
    (ht : t.num = R.num ∧ t.den = R.den ∧ t.flag = R.neg) (hidx : R.idx = a.off)
    (hpl : pl ≠ a.half ∧ pl ≠ a.cnt ∧ pl ≠ a.dk ∧ pl ≠ ib ∧ pl ≠ ig)
    (hreg : a.half ≠ a.cnt ∧ a.half ≠ a.dk ∧ a.cnt ≠ a.dk)
    (hhalf : a.half ∉ R.inputs ∧ a.half ∉ R.outputs ∧ a.half < L)
    (hdk : a.dk ∉ R.inputs ∧ a.dk ∉ R.outputs ∧ a.dk < L)
    (hcnt : a.off ≠ a.cnt ∧ a.cnt ∉ R.outputs ∧ a.cnt < L)
    (hidxT : R.idx ∉ R.inputs.tail) (hidxL : R.idx < L) (hslL : R.slack < L)
    (hnd : R.outputs.Nodup) (hio : ∀ i ∈ R.inputs, i ∉ R.outputs)
    (hout : ∀ o ∈ R.outputs, o < L) (hplL : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs)
    (hg₀ : g₀.length = L ∧ (∀ v ∈ g₀, v ≤ V) ∧ g₀.getD ib 0 = M ∧ g₀.getD ig 0 = j)
    (hpin : R.Pinned p τ N M (dyadicSlack (groups M) j) P' ζBits c margin
      (incrSumRegs a R m p.walk N M j g₀))
    (hbd : ∀ i < descCount m p.walk N (dyadicSlack (groups M) j),
      R.Bounded m V (write (incrSumRegs a R m p.walk N M j g₀) R.idx i))
    (htst : TestProc Q w W G pl tst (fun g' => ∃ g,
        (R.SumBase m p τ N M (dyadicSlack (groups M) j) P' ζBits c margin V L a.cnt
          (fun g => ∀ r ∉ [a.off, a.half, a.dk],
            g.getD r 0 = (incrSumRegs a R m p.walk N M j g₀).getD r 0) g ∧
          g.getD a.off 0 < g.getD a.cnt 0) ∧ g' = R.decoded m g)
      (fun g => decide ((R.desc m g).encodedEndpoint read.basePort p τ rounds N M
        (dyadicSlack (groups M) j) P' σ read.position x = some y ∧
        ν = (R.desc m g).kind.signal)) JL n)
    (hz : DigitProc Q w W G pl t.opnd (R.EndsOk m (fun g =>
        R.SumBase m p τ N M (dyadicSlack (groups M) j) P' ζBits c margin V L a.cnt
          (fun g => ∀ r ∉ [a.off, a.half, a.dk],
            g.getD r 0 = (incrSumRegs a R m p.walk N M j g₀).getD r 0) g ∧
          g.getD a.off 0 < g.getD a.cnt 0) read p τ rounds N M (dyadicSlack (groups M) j) P' σ
        x y ν)
      (fun g t => ((R.desc m g).portDigits read c p τ rounds N M (dyadicSlack (groups M) j) P' σ
        x t).val) Jt D b)
    (hzv : ∀ i < descCount m p.walk N (dyadicSlack (groups M) j),
      (Desc.ofNat m N (dyadicSlack (groups M) j) i).encodedEndpoint read.basePort p τ rounds N M
        (dyadicSlack (groups M) j) P' σ read.position x = some y →
      ν = (Desc.ofNat m N (dyadicSlack (groups M) j) i).kind.signal →
      |streamVal fun t => ((Desc.ofNat m N (dyadicSlack (groups M) j) i).portDigits read c p τ
        rounds N M (dyadicSlack (groups M) j) P' σ x t).val| ≤ 1)
    (hq : ∀ i < descCount m p.walk N (dyadicSlack (groups M) j),
      (Desc.ofNat m N (dyadicSlack (groups M) j) i).encodedEndpoint read.basePort p τ rounds N M
        (dyadicSlack (groups M) j) P' σ read.position x = some y →
      ν = (Desc.ofNat m N (dyadicSlack (groups M) j) i).kind.signal →
      0 < (Desc.ofNat m N (dyadicSlack (groups M) j) i).scaleDen ζBits margin P' τ.frame.a p.walk M
        (dyadicSlack (groups M) j) ∧
      (Desc.ofNat m N (dyadicSlack (groups M) j) i).scaleNum P' τ.frame.a
        (dyadicSlack (groups M) j) ≤
        (Desc.ofNat m N (dyadicSlack (groups M) j) i).scaleDen ζBits margin P' τ.frame.a p.walk M
          (dyadicSlack (groups M) j))
    (hdV : dyadicSlack (groups M) j ≤ V)
    (huV : 2 ^ ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1) ≤ V)
    (hVs : V < 2 ^ s) (hJV : JL ≤ V)
    (hJ : J + 21 * ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1) ≤ JL)
    (hG : L * (2 * s + 1) ≤ G) (hW : 27 * (2 * s + 1) ≤ W) (hD : 8 ≤ D)
    (hWB : 16 * (2 * B + 1) ≤ W) (hB : Jt / 4 + 24 ≤ B) (hJt : JL + 16 ≤ Jt)
    (hbb : max (b + 16 * D + 2008) n + 4 + 10 + 12 +
      ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1) * sumLevelCost D +
      ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1) * sumDblCost D +
      27 * (2 * s + 1) + 1 ≤ bb) :
    DigitProc Q w W G pl sb (· = g₀)
      (fun _ t => (read.incrementDigits p τ rounds N M P' ζBits c margin σ x j y ν t).val) J D
      bb := by
  obtain ⟨hL, hV, hM, hj⟩ := hg₀
  obtain ⟨hplh, hplc, hpldk, hplib, hplig⟩ := hpl
  obtain ⟨hhc, hhdk, hcdk⟩ := hreg
  have hoffI : a.off ∈ R.inputs := by simp [← hidx, DecodeIdx.inputs]
  have hslI : R.slack ∈ R.inputs.tail := by simp [DecodeIdx.inputs]
  have hplsl : pl ≠ R.slack := fun h => hplI (h ▸ List.mem_of_mem_tail hslI)
  have hoh : a.off ≠ a.half := fun h => hhalf.1 (h ▸ hoffI)
  have hodk : a.off ≠ a.dk := fun h => hdk.1 (h ▸ hoffI)
  set k := descCount m p.walk N (dyadicSlack (groups M) j)
  set F := incrSumRegs a R m p.walk N M j g₀ with hF
  have hVl : (encNat V).length ≤ s := length_encNat_le_of_lt_two_pow hVs
  obtain ⟨hF₀, Fcn⟩ := incrSumRegs_dblOk ⟨hoh, hcnt.1, hodk, hhc, hhdk, hcdk⟩ hhalf.2 hdk.2
    hcnt.2 hslL (hidx ▸ hidxL) hout ⟨hL, hV⟩ hpin hbd hdV huV
  have hsum := incrementLeaves_sumHyp (P := Q) (w := w) (W := W) (G := G) (B := B) (Jt := Jt)
    (JL := JL) (D := D) (b := b) (V := V) (L := L) (n := n) (Extra := fun g =>
      ∀ r ∉ [a.off, a.half, a.dk], g.getD r 0 = F.getD r 0) read p τ rounds N M _ P' ζBits c
    margin σ x y ν hnode hclip havg hleft hright hdbl hdclip hdavg hdwrap hself hst' hcl' hdd
    hterm hneg hmul hcst ht hidx ⟨hplh, hplc, hpldk⟩ ⟨hoh, hcnt.1, hodk, hhc, hhdk, hcdk⟩ hhalf hdk
    hidxT hidxL (fun g r v hg hr _ r' hr' => (getD_write_ne (by rintro rfl; simp_all)).trans
      (hg r' hr')) hnd hio hout hplL hplI hplO htst hz hzv hq
    (fun g hg => by rw [hg.2.2.2.2.2 a.cnt (by simp [hcnt.1.symm, hhc.symm, hcdk]), Fcn])
    hJV ((Nat.mul_le_mul_left _ (by omega)).trans hG)
    ((Nat.mul_le_mul (show 21 ≤ 27 by norm_num) (by omega)).trans hW)
    hD hWB hB hJt
  have hplo : pl ≠ a.off := fun h => hplI (h ▸ hoffI)
  refine (incrFrame_digitProc (x := fun _ t => read.incrementDigits p τ rounds N M P' ζBits c
      margin σ x j y ν t) hsb h₁ h₂ h₃ h₄ h₀
    (incrementDigits_digitProc read p τ rounds N M P' ζBits c margin σ x j y ν hsum hJ)
    ⟨hF₀, Fcn⟩ ⟨hL, hV, hM, hj⟩ ?_ (Ne.symm hplib) (Ne.symm hplig) hplL hdV huV hVs (by omega)
    (by omega) hW hG).mono (by omega)
  simp only [List.cons_append, List.nil_append, List.mem_cons]
  rintro r (rfl | rfl | rfl | rfl | rfl | hr)
  exacts [⟨Ne.symm hplsl, hslL⟩, ⟨Ne.symm hplc, hcnt.2.2⟩, ⟨Ne.symm hpldk, hdk.2.2⟩,
    ⟨Ne.symm hplh, hhalf.2.2⟩, ⟨Ne.symm hplo, hidx ▸ hidxL⟩, ⟨fun h => hplO (h ▸ hr), hout r hr⟩]

/-! ### The increment procedure -/

section Incr

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {pl : ℕ} {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx}
  {E : GroupArgIdx}

/-- **The endpoint test at the leaves of the sum tree.** At the registers `g₀` of a request of
the group `j` whose candidate is the candidate `y` of the task `τ` (`hτ`, `hy`), the endpoint test
`incrTestBody` is the test of the leaves of `incrSum_digitProc`: at the decoded registers of the
sum tree over `incrSumRegs … g₀`, it answers whether the descriptor ends at `y` with the signal of
the request. The comparisons (`EndCallsAt`) are asked at registers that agree with `g₀` outside
the place register, the registers of the tree and the fields. -/
theorem incrTestBody_sumTestProc {ad : DescentIdx} {a : SumIdx} {R : DecodeIdx} {S : Spec}
    {tst cap same nS JL n V L s j : ℕ} {g₀ : List ℕ} {τ : RowTask P concreteParams}
    {σ : Environment P 3} {x y : ZMod P}
    (ht : Q.body tst = incrTestBody ad R.kind E.signal R.idx E.index A.budget E.group cap same)
    (hcap : PrimComputes Q cap fun M j =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (hpair : PrimComputes Q ad.pair Nat.pair)
    (hE : EndCallsAt P read p N ζBits ηBits c margin M Q w W G Ok Y A E S same nS
      (pl :: a.off :: a.half :: a.dk :: a.cnt :: R.slack :: R.outputs) j)
    (hA : E.At A Ok M j g₀)
    (hτ : candRead P read p N ζBits ηBits c margin Y A j g₀ =
      encodedCand read p N ζBits ηBits c margin τ M σ x j)
    (hy : encodedCand read p N ζBits ηBits c margin τ M σ x j (g₀.getD E.index 0) = some y)
    (hlt : ∀ e < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j), ∀ v,
      (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint
        read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
        read.position x.val = some v → v < P)
    (hsz : ∀ e < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j),
      Nat.pair (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
          (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + e))
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
          (g₀.getD E.index 0)) < 2 ^ s)
    (hN : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j < 2 ^ s)
    (hidx : R.idx = a.off) (hidxL : R.idx < L)
    (hcnt : a.cnt ≠ a.off ∧ a.cnt ≠ a.half ∧ a.cnt ≠ a.dk ∧ a.cnt ∉ R.outputs)
    (hnd : R.outputs.Nodup)
    (hio : ∀ i ∈ R.inputs, i ∉ R.outputs) (hout : ∀ o ∈ R.outputs, o < L) (hplL : pl < L)
    (hplI : pl ∉ R.inputs) (hplO : pl ∉ R.outputs)
    (hreq : ∀ r ∈ [E.signal, E.index, A.budget, E.group],
      r ∉ pl :: a.off :: a.half :: a.dk :: a.cnt :: R.slack :: R.outputs)
    (hVs : V < 2 ^ s) (hJ : JL < 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) (hn : 16 * (2 * s + 1) + 1 + nS ≤ n) :
    TestProc Q w W G pl tst (fun g' => ∃ g,
        (R.SumBase concreteParams.m p (.ofTask τ) N M (dyadicSlack (groups M) j) P ζBits c margin
          V L a.cnt (fun g => ∀ r ∉ [a.off, a.half, a.dk],
            g.getD r 0 = (incrSumRegs a R concreteParams.m p.walk N M j g₀).getD r 0) g ∧
          g.getD a.off 0 < g.getD a.cnt 0) ∧ g' = R.decoded concreteParams.m g)
      (fun g => decide ((R.desc concreteParams.m g).encodedEndpoint read.basePort p (.ofTask τ)
        concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ) read.position x.val =
          some y.val ∧ E.signalAt g₀ = (R.desc concreteParams.m g).kind.signal)) JL n := by
  have hidxI : R.idx ∈ R.inputs := by simp [DecodeIdx.inputs]
  have hkey : ∀ g, ∀ q ∈ R.fieldsAt concreteParams.m g, q.1 ∈ R.outputs := fun g q hq =>
    (show (R.fieldsAt concreteParams.m g).map Prod.fst = R.outputs from rfl) ▸
      List.mem_map_of_mem hq
  refine incrTestBody_testProc ht hcap hpair hE hA hτ hy (fun g' ⟨g, ⟨hB, hlt'⟩, he⟩ => ?_) hlt
    hsz hN (by simp) (hreq _ (by simp)) (hreq _ (by simp)) (hreq _ (by simp)) (hreq _ (by simp))
    (fun h => hplO (h ▸ by simp [DecodeIdx.outputs])) (fun h => hplI (h ▸ hidxI)) hplL hJ hW
    hG hn
  subst he
  have hidxO : R.idx ∉ R.outputs := hio _ hidxI
  have hbd := hB.2.2.2.2.1 _ hlt'
  rw [← hidx, write_getD_self (by rw [hB.1]; exact hidxL)] at hbd
  obtain ⟨c₁, c₂, c₃, c₄⟩ := hcnt
  have hc : g.getD a.cnt 0 = descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) := by
    rw [hB.2.2.2.2.2 a.cnt (by simp [c₁, c₂, c₃])]
    simp only [incrSumRegs, List.cons_append, List.nil_append, List.map_cons, writes]
    rw [getD_writes_of_not_mem (by simpa [Function.comp_def] using c₄)]
    simp [getD_write, c₁, c₂, c₃]
  refine ⟨⟨((length_writes fun q hq => hB.1 ▸ hout _ (hkey g q hq)).trans hB.1).le,
    forall_mem_writes (p := (· < 2 ^ s)) (Nat.two_pow_pos s)
      (fun v hv => (hB.2.1 v hv).trans_lt hVs) fun q hq => (hbd.2.2.2 q hq).trans_lt hVs⟩,
    fun r hr => ?_, by rw [R.desc_decoded hio, hB.2.2.2.1.desc_eq, R.getD_decoded_of_not_mem hidxO],
    by rw [R.getD_decoded_of_not_mem hidxO, hidx, ← hc]; exact hlt', by
      rw [R.desc_decoded hio]
      exact R.getD_decoded hnd (by simp [DecodeIdx.fieldsAt, DecodeIdx.fields])⟩
  simp only [List.mem_cons, not_or] at hr
  obtain ⟨-, r₁, r₂, r₃, r₄, r₅, r₆⟩ := hr
  rw [R.getD_decoded_of_not_mem r₆, hB.2.2.2.2.2 r (by simp [r₁, r₂, r₃]), incrSumRegs,
    getD_writes_of_not_mem (by simp [Function.comp_def, r₁, r₂, r₃, r₄, r₅, r₆])]

open Classical in
/-- **The increment procedure meets its specification** (`IncrAt`) at the group `j`. The body at
`d` gates the increment sum `sb` of `incrSum_digitProc` by the representative test `rt`
(`repTestBody_testProc`, from the position tests `RepCallsAt`); the leaves of the sum tree ask the
endpoint test `tst` (`incrTestBody_sumTestProc`, from the comparisons `EndCallsAt`). Without a
representative the gate answers zero, as does the increment. At every request the `L` registers
are at most `V < 2 ^ s` and the codes of the representative test are below `2 ^ s`; at a request
with a representative (`hrow`) the codes of the endpoint test are below `2 ^ s`, and on the stored
task the decoding inputs are pinned at the set registers and bounded, the endpoints are below
`P`, and the value operand procedure `t.opnd` with its bounds is given, at the registers of the
tree that agree with the set registers of the request outside `a.off`, `a.half` and `a.dk`. The
frame of the sum tree saves and restores its registers, so nothing is asked of their values at a
request. -/
theorem incrBody_incrAt {ad : DescentIdx} {a : SumIdx} {R : DecodeIdx} {t : TermIdx} {S : Spec}
    {d rt sb ksl kcn kdk khf kz cap rp reach same tst st' dd cl' nR nS J JL Jt D b B V L s α β c₀
      j : ℕ}
    (hd : Q.body d = gateBody rt sb)
    (hrt : Q.body rt = repTestBody E.index A.budget E.group cap rp)
    (hcap : PrimComputes Q cap fun M j =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (hrp : Q.body rp = isRepBody ad reach same) (hpair : PrimComputes Q ad.pair Nat.pair)
    (hR : RepCallsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J S reach same nR nS j)
    (hsb : Q.body sb = withPrimsBody ([(R.slack, ksl), (a.cnt, kcn), (a.dk, kdk), (a.half, khf)] ++
      (a.off :: R.outputs).map (·, kz)) A.budget E.group a.dbl)
    (h₁ : (Q.prim ksl).f ([M, j], w) = dyadicSlack (groups M) j)
    (h₂ : (Q.prim kcn).f ([M, j], w) =
      descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
    (h₃ : (Q.prim kdk).f ([M, j], w) =
      (descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)).log2 + 1)
    (h₄ : (Q.prim khf).f ([M, j], w) =
      2 ^ ((descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)).log2 + 1))
    (h₀ : (Q.prim kz).f ([M, j], w) = 0)
    (hnode : Q.body a.node = nodeBody a) (hclip : Q.body a.clip = clipBody pl a.avg 0)
    (havg : Q.body a.avg = avgBody pl a.left a.right) (hleft : Q.body a.left = leftBody a)
    (hright : Q.body a.right = rightBody a) (hdbl : Q.body a.dbl = dblBody a)
    (hdclip : Q.body a.dclip = clipBody pl a.davg 1)
    (hdavg : Q.body a.davg = avgBody pl a.dwrap a.dwrap) (hdwrap : Q.body a.dwrap = dwrapBody a)
    (hself : Q.body a.leaf = setBody st' dd cl') (hst' : Q.body st' = decodeBody concreteParams.m R)
    (hcl' : Q.body cl' = clearBody R) (hdd : Q.body dd = gateBody tst t.self)
    (hterm : Q.body t.self = termBody t) (hneg : Q.body t.neg = negBody t.mul)
    (hmul : Q.body t.mul = prodBody pl t.cst t.opnd)
    (hcst : Q.body t.cst = constVarBody pl t.num t.den)
    (ht : t.num = R.num ∧ t.den = R.den ∧ t.flag = R.neg) (hidx : R.idx = a.off)
    (htst : Q.body tst = incrTestBody ad R.kind E.signal R.idx E.index A.budget E.group cap same)
    (hE : EndCallsAt P read p N ζBits ηBits c margin M Q w W G Ok Y A E S same nS
      (pl :: a.off :: a.half :: a.dk :: a.cnt :: R.slack :: R.outputs) j)
    (hpl : pl ≠ a.half ∧ pl ≠ a.cnt ∧ pl ≠ a.dk)
    (hreg : a.half ≠ a.cnt ∧ a.half ≠ a.dk ∧ a.cnt ≠ a.dk)
    (hhalf : a.half ∉ R.inputs ∧ a.half ∉ R.outputs ∧ a.half < L)
    (hdk : a.dk ∉ R.inputs ∧ a.dk ∉ R.outputs ∧ a.dk < L)
    (hcnt : a.off ≠ a.cnt ∧ a.cnt ∉ R.outputs ∧ a.cnt < L)
    (hidxT : R.idx ∉ R.inputs.tail) (hidxL : R.idx < L) (hslL : R.slack < L)
    (hnd : R.outputs.Nodup) (hio : ∀ i ∈ R.inputs, i ∉ R.outputs)
    (hout : ∀ o ∈ R.outputs, o < L) (hplL : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs)
    (hreq : ∀ r ∈ [E.signal, E.index, A.budget, E.group],
      r ∉ pl :: a.off :: a.half :: a.dk :: a.cnt :: R.slack :: R.outputs)
    (hgr : ∀ g, E.At A Ok M j g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧
      ∀ i ≤ g.getD E.index 0, Nat.pair
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i)
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i) <
          2 ^ s)
    (hrow : ∀ g, E.At A Ok M j g →
      IsRep (candRead P read p N ζBits ηBits c margin Y A j g) (g.getD E.index 0) →
      (∀ e < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j),
        Nat.pair (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
            (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + e))
          (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
            (g.getD E.index 0)) < 2 ^ s) ∧
      RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ _ σ =>
        R.Pinned p (.ofTask τ) N M (dyadicSlack (groups M) j) P ζBits c margin
          (incrSumRegs a R concreteParams.m p.walk N M j g) ∧
        (∀ i < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j),
          R.Bounded concreteParams.m V (write (incrSumRegs a R concreteParams.m p.walk N M j g)
            R.idx i)) ∧
        (∀ e < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j), ∀ v,
          (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint
            read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P
            (ofEnv σ) read.position (Y.curAt g : ZMod P).val = some v → v < P) ∧
        ∀ y, encodedCand read p N ζBits ηBits c margin τ M σ (Y.curAt g) j (g.getD E.index 0) =
            some y →
          DigitProc Q w W G pl t.opnd (R.EndsOk concreteParams.m (fun g' =>
              R.SumBase concreteParams.m p (.ofTask τ) N M (dyadicSlack (groups M) j) P ζBits c
                margin V L a.cnt (fun g'' => ∀ r ∉ [a.off, a.half, a.dk],
                  g''.getD r 0 = (incrSumRegs a R concreteParams.m p.walk N M j g).getD r 0) g' ∧
                g'.getD a.off 0 < g'.getD a.cnt 0) read p
              (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
              (Y.curAt g : ZMod P).val y.val (E.signalAt g))
            (fun g' t => ((R.desc concreteParams.m g').portDigits read c p (.ofTask τ)
              concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
              (Y.curAt g : ZMod P).val t).val) Jt D b ∧
          (∀ i < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j),
            (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) i).encodedEndpoint
              read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P
              (ofEnv σ) read.position (Y.curAt g : ZMod P).val = some y.val →
            E.signalAt g =
              (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) i).kind.signal →
            |streamVal fun t => ((Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j)
              i).portDigits read c p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P
              (ofEnv σ) (Y.curAt g : ZMod P).val t).val| ≤ 1 ∧
            0 < (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) i).scaleDen ζBits
              margin P τ.frame.a p.walk M (dyadicSlack (groups M) j) ∧
            (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) i).scaleNum P τ.frame.a
              (dyadicSlack (groups M) j) ≤
              (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) i).scaleDen ζBits margin
                P τ.frame.a p.walk M (dyadicSlack (groups M) j))) False)
    (hN : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j < 2 ^ s)
    (hdV : dyadicSlack (groups M) j ≤ V)
    (huV : 2 ^ ((descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)).log2 + 1) ≤ V)
    (hVs : V < 2 ^ s) (hJV : JL ≤ V)
    (hJ : J + 21 * ((descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)).log2 + 1) ≤
      JL)
    (hG : L * (2 * s + 1) ≤ G) (hW : 27 * (2 * s + 1) ≤ W) (hD : 8 ≤ D)
    (hWB : 16 * (2 * B + 1) ≤ W) (hB : Jt / 4 + 24 ≤ B) (hJt : JL + 16 ≤ Jt)
    (hneed : max (max (b + 16 * D + 2008) (16 * (2 * s + 1) + 1 + nS) + 4 + 10 + 12 +
      ((descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)).log2 + 1) *
        sumLevelCost D +
      ((descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)).log2 + 1) *
        sumDblCost D + 27 * (2 * s + 1) + 1)
        (5 * (2 * s + 1) + 1 + (16 * (2 * s + 1) + 1 + max nR nS)) + 4 ≤
      groupNeed α β c₀ M j) :
    IncrAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀ j := by
  have hne : ∀ r ∈ [E.signal, E.index, A.budget, E.group], r ≠ pl := fun r hr h =>
    hreq r hr (h ▸ List.mem_cons_self)
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num)
      (Nat.succ_pos (descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)).log2)
    rw [h, pow_zero] at hVs
    omega
  have htest := repTestBody_testProc (L := L) (s := s) hrt (hcap _) hrp hpair hR
    (fun g hg => ⟨⟨(hgr g hg).1.le, fun v hv => ((hgr g hg).2.1 v hv).trans_lt hVs⟩,
      (hgr g hg).2.2⟩)
    hN (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) hplL (by omega) hs (by omega) hG le_rfl
  let X : List ℕ → ℕ → ℤ := fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g)
    (fun τ M' σ => encodedCandIncr read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
      (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig) t |>.val
  refine ((gateBody_digitProc (x := X) hd htest (fun g₀ ⟨hA, hT⟩ => ?_)
    (fun _ _ _ => isSignedStream_val _)
    (le_trans (by decide) (show 27 ≤ W by omega))).congr fun g hA => ?_).mono hneed
  · have hT' := of_decide_eq_true hT
    obtain ⟨hsz, hrd⟩ := hrow g₀ hA hT'
    by_cases hv : (A.call concreteParams.m Y g₀).task.frame.source ≠
        (A.call concreteParams.m Y g₀).task.frame.terminal ∧
        (A.call concreteParams.m Y g₀).task.frame.a ≤ (A.call concreteParams.m Y g₀).task.frame.t
    swap
    · simp [candRead, RowCallData.taskRead, hv, IsRep] at hT'
    have hclock : (A.call concreteParams.m Y g₀).clock = M := hA.2.1
    have hτ : candRead P read p N ζBits ηBits c margin Y A j g₀ = encodedCand read p N ζBits ηBits
        c margin ((A.call concreteParams.m Y g₀).task.toTask hv.1 hv.2) M
        (toEnv P (A.call concreteParams.m Y g₀).environment) (Y.curAt g₀) j := by
      rw [candRead, RowCallData.taskRead, dite_eq_left hv, hclock]
    rw [hτ] at hT'
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hT'.1
    rw [RowCallData.taskRead, dite_eq_left hv] at hrd
    obtain ⟨hpin, hbd, hlt, hzy⟩ := hrd
    obtain ⟨hz, hzq⟩ := hzy y hy
    refine ((incrSum_digitProc (s := s) (V := V) (L := L) (n := 16 * (2 * s + 1) + 1 + nS)
      read p _ concreteParams.k N M P ζBits c margin _ _ j y.val (E.signalAt g₀) hsb h₁ h₂ h₃ h₄
      h₀ hnode hclip havg hleft hright hdbl hdclip hdavg hdwrap hself hst' hcl' hdd hterm hneg
      hmul hcst ht hidx ⟨hpl.1, hpl.2.1, hpl.2.2, hne _ (by simp) |>.symm,
        hne _ (by simp) |>.symm⟩ hreg hhalf hdk hcnt hidxT hidxL hslL hnd hio hout hplL hplI hplO
      ⟨(hgr g₀ hA).1, (hgr g₀ hA).2.1, hA.2.1, hA.2.2.1⟩ hpin hbd
      (incrTestBody_sumTestProc htst hcap hpair hE hA hτ hy hlt (hsz) hN hidx hidxL
        ⟨Ne.symm hcnt.1, Ne.symm hreg.1, hreg.2.2, hcnt.2.1⟩ hnd hio hout hplL hplI
        hplO hreq hVs (by omega) (by omega) hG le_rfl)
      hz (fun i hi h1 h2 => (hzq i hi h1 h2).1) (fun i hi h1 h2 => (hzq i hi h1 h2).2) hdV huV hVs
      hJV hJ hG hW hD hWB hB hJt le_rfl).congr (y := X) fun g hg => ?_) g₀ rfl
    subst hg
    funext t
    simp only [X, RowCallData.taskRead, dite_eq_left hv, hclock, encodedCandIncr,
      representatives_eq, hT', ↓reduceIte, hy, Option.elim_some]
    rfl
  · funext t
    by_cases hT : IsRep (candRead P read p N ζBits ηBits c margin Y A j g) (g.getD E.index 0)
    · simp only [hT, decide_true, ↓reduceIte, X]
    simp only [hT, decide_false, Bool.false_eq_true, ↓reduceIte, RowCallData.taskRead]
    split_ifs with hv
    · simp only [candRead, RowCallData.taskRead, dite_eq_left hv] at hT
      rw [encodedCandIncr, representatives_eq, ite_eq_right hT]
      rfl
    · rfl

end Incr

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
