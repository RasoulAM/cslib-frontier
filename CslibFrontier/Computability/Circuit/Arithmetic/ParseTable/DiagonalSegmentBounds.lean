/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalJobRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitJobIssueCost

/-!
# The issuer segments of the diagonal verifier

The diagonal verifier issues one local job `NativeLocalJob.orbitLocalJob` per terminal position
`x = (b, s)` of a layout, as the issuer segments `localJobSegments` of its base, its lane data, the
words of its claim, its halo words and the bits that `x` receives from a directory record. This file
bounds four quantities of these segments at once: the bits of every window record and of the
encoded lane data, by `n`; the sum of the arenas of the segments, by `diagonalArenaBudget`; their
issue clock, by `diagonalIssueBudget`; and the bits of every job, by `n.sqrt`, the length threshold
at which the diagonal agreement reads jobs.

The arena and the issue clock come from `NativeLocalJob.orbit_jobs_issue_le`, with the input lanes
coarsened to `wc + 1` as in `NativeLocalJob.diagonalJobLength` and the charge of the window records
bounded by `windows`. The bits of every job come from
`NativeLocalJob.length_eLocalJob_le_diagonalJobLength` and a bound `diagonalJobLength … ≤ n.sqrt`,
and by `NativeLocalJob.orbit_job_caps` every window record has fewer bits than the encoded lane
data, which has at most as many bits as the job.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalSegmentOverhead`: the per-job bound
  `orbitJobOverhead` at `wc + 1` input lanes.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_segment_bounds`: the window
  records and lane data fit `n` bits, the arena and the issue clock fit `diagonalArenaBudget` and
  `diagonalIssueBudget`, and every job has at most `n.sqrt` bits.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open CompressorClaims

/-- The per-job bound `orbitJobOverhead` of the diagonal verifier, at `wc + 1` input lanes:
`4 * baseMax + 4 * (wc + 1) + card * (8 * digits + 4) + 12 * haloMax + 11`. -/
@[expose] def diagonalSegmentOverhead (baseMax wc card digits haloMax : ℕ) : ℕ :=
  orbitJobOverhead baseMax (wc + 1) card digits haloMax

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The issuer segments of the diagonal verifier.** Let the jobs be the issuer segments
`orbitJobSegments` of the bases `orbitLocalJobBase`, the claims `claims i` of `card` words of
`digits` bits, the guess bits `c` and a directory record `dir` with `qDir`-bit directory words and
`Rc` payload bits.
Assume that every base encodes in at most `baseMax` bits, that there are at most `wc + 1` input
lanes, that the window record of every lane `ℓ < 2 ^ T.inputLanes r depth` has the room
`DiagonalWindowRoom rV wc low`, that `diagonalJobLength … ≤ n.sqrt`, and that the charges
`diagonalWindowCost d pref` of the entries of the lane data of all positions sum to at most
`windows`. Then every window record of the lane data has fewer than `n` bits, the encoded lane
data has at most `n` bits, the arenas `jobArena` sum to at most the arena bound
`diagonalArenaBudget` with the per-job bound `diagonalSegmentOverhead`, the issue clock, the steps
`(segs.map fun sg => sg.ticks + 1).sum + 2` of `SegmentIssuer.emit_jobs`, is at most
`diagonalIssueBudget` of that arena bound, and every job has at most `n.sqrt` bits. -/
theorem diagonal_segment_bounds (rep : List (List Bool) → I)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (Wd root m padded qDir R wc sz low clock kBus mLit : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ)
    (lam : List (List Bool)) (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (L' : Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r) {Rc : ℕ}
    (dir : DirectoryTape.Rec (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r qDir Rc)
    {digits : ℕ} (claims : Fin (T.outputBases depth k * 2 ^ r) → Claim card digits)
    {d pref baseMax windows : ℕ}
    (hBase : ∀ b, (eLocalJobBase (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd
      root m padded qDir low clock kBus wc mLit startRow lam b)).length ≤ baseMax)
    (hh : T.inputLanes r depth ≤ wc + 1)
    (hwin : ∀ ℓ < 2 ^ T.inputLanes r depth, DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
        (Cslib.Encoding.delimit (eDesc checker)).length R wc sz (T.inputLanes r depth) low clock
        mLit ν ℓ))
    (hJob : diagonalJobLength T depth Wd baseMax rV wc low card digits qDir ≤ n.sqrt)
    (hWindows : ∑ x, ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock
      mLit ν lam x).windowParams.map (diagonalWindowCost d pref)).sum ≤ windows) :
    let J := T.outputBases depth k * 2 ^ r
    let lane (x : NumberedPosition (T.outputBases depth k) r) :=
      orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
        dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock mLit ν lam x
    let segs := orbitJobSegments e scalar fixed emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock
      mLit ν lam (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root m padded qDir
        low clock kBus wc mLit startRow lam) c L' dir claims
    let arena := diagonalArenaBudget J
      (T.outputBases depth k * 2 ^ T.degrees.headD T.port * 2 ^ r) qDir Rc
      (diagonalSegmentOverhead baseMax wc card digits (unionLengthBound T T.fieldGrowth depth Wd))
      windows
    (∀ b s win, some win ∈ (lane (b, s)).windowParams → (eFreeWindowParamsBin win).length + 1 ≤ n) ∧
      (∀ b s, (eLocalJobLane ⟨List.replicate (T.inputLanes r depth - r) false ++ List.ofFn s,
        (lane (b, s)).windowParams⟩).length ≤ n) ∧
      (segs.map LocalDirectoryGather.jobArena).sum ≤ arena ∧
      (segs.map fun sg => sg.ticks + 1).sum + 2 ≤ diagonalIssueBudget J arena ∧
      ∀ sg ∈ segs, sg.bits.length ≤ n.sqrt := by
  intro J lane segs arena
  have hjob (x : NumberedPosition (T.outputBases depth k) r) (claim : Claim card digits) :=
    (length_eLocalJob_le_diagonalJobLength e scalar fixed rep emit addr sel cmp family alu w n t p
      pc origStartRow adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock
      kBus mLit startRow ν lam c L' dir x claim (hBase x.1) hh hwin).trans hJob
  have hcap (b : Fin (T.outputBases depth k)) (s : BitString r) :=
    orbit_job_caps scalar fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
      (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock mLit ν lam b s
      (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root m padded qDir low clock
        kBus wc mLit startRow lam b)
      (CompressorClaimRow.words (claims (finProdFinEquiv (b, BitString.equivFin r s))))
      (orbitHaloWords e L c (b, s)) (DirectoryTape.recvList L' (b, s) dir)
  have hlane (b : Fin (T.outputBases depth k)) (s : BitString r) := (hcap b s).2.trans
    (((congrArg List.length (localJobSegments_bits _ _ _ _)).trans_le (hjob (b, s) _)).trans
      (Nat.sqrt_le_self n))
  obtain ⟨ha, ht⟩ := orbit_jobs_issue_le e scalar fixed emit addr sel cmp family alu w n t p pc
    origStartRow adviceV dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock mLit
    ν lam _ hBase c L' dir claims d pref
  have hle : diagonalArenaBudget J (T.outputBases depth k * 2 ^ T.degrees.headD T.port * 2 ^ r)
      qDir Rc (orbitJobOverhead baseMax (T.inputLanes r depth) card digits
        (unionLengthBound T T.fieldGrowth depth Wd))
      (∑ x, ((lane x).windowParams.map (diagonalWindowCost d pref)).sum) ≤ arena := by
    dsimp only [arena, lane, diagonalArenaBudget, diagonalSegmentOverhead, orbitJobOverhead]
    gcongr
  refine ⟨fun b s win hw => ((hcap b s).1 win hw).trans (hlane b s), hlane, ha.trans hle,
    ht.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hle) _) 2),
    fun sg hsg => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hsg
  rw [localJobSegments_bits]
  exact hjob _ (claims i)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
