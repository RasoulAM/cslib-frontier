/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalWindowCost
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryGatherProgram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLocalJob
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryHalfArcXor
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalGatherClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLengths
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitJobSizes

/-!
# The issue clock of the local jobs of a lane orbit

The directory gather stores, for every terminal position `x = (b, s)` of a layout, the issuer
segments `localJobSegments` of a local job: a base, the lane data `orbitLocalJobLane` of `x`, the
words of a claim, the halo words `orbitHaloWords` of `x` and the bits that `x` receives from a
directory record. The issuer then reads all of them. This file bounds the arena and the issue
clock of these segments, and the step budget of the gather, by quantities linear in the number of
jobs, the bits of the directory record and the charge `diagonalWindowCost` of the lane entries.

The window records are charged lane by lane. The issuer segments of a job have as many bits as
the encoded job (`localJobSegments_bits`), and by `length_eLocalJob_orbit_le` the encoded job has
at most four times the bits of its encoded base, plus twice the bits of its encoded lane data,
plus `4 * (cc * (2 * digits + 1))` bits for a claim of `cc` words of `digits` bits,
`4 * (unionLengthBound T T.fieldGrowth depth Wd * 3)` bits for the halo, two bits per received
bit and `9` more. The encoded lane data have `2 * T.inputLanes r depth + 1` bits for the shift,
plus one bit for each entry without a window and `2 * (eFreeWindowParamsBin win).length + 3` bits
for each entry with a window record `win` (`length_eLocalJobLane`), and twice the bits of an
entry are at most its charge `diagonalWindowCost`. So the window term of the bound is the sum of
`diagonalWindowCost` over the lane data of all terminal positions, which
`diagonal_orbit_windows_le` bounds through the partition of the lanes into orbits.

The received bits need no premise on the directory record: every arc is read twice
(`sum_halfArc_eq_two_mul`), each time with its directory word and the part of its payload slice
inside the payload bits, and the payload slices do not overlap. The gather, in contrast, charges
the announced width of every arc, so its bound takes the extent bound of the directory record, the
first half of the public check `DirectoryTape.PubOK`: the announced widths sum to at most the
payload bits.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.orbit_job_caps`: a window record of the
  lane data fits the encoded lane data, which fits the issuer segments of the job.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.orbit_jobs_issue_le`: the arena and the
  issue clock of the jobs of all terminal positions.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_gather_ticks_le_of_extent_le`:
  the step budget of the gather of a layout, with the payload widths read from a directory record
  whose announced widths sum to at most its payload bits.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.Encoding
open Turing.MultiTapeTM (encOfEquiv_apply)
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open CompressorClaims

/-! ### The directory -/

/-- The payload slices of the arcs do not overlap, so the parts of them inside the `size` payload
bits of a directory record have at most `size` bits in all. -/
private theorem sum_min_width_le {n d r q size : ℕ} (dir : DirectoryTape.Rec n d r q size) :
    let T := DirectoryTape.layout (DirectoryTape.width dir)
    ∑ a, min (DirectoryTape.width dir a) (size - (T.slice a).start) ≤ size := by
  classical
  intro T
  let I (a : Arc n d r) := Finset.Ico (T.slice a).start ((T.slice a).start + T.width a) ∩
    Finset.range size
  have hEnd {a b : Arc n d r} (h : T.order a < T.order b) :
      (T.slice a).start + T.width a ≤ (T.slice b).start := by
    have := Packing.offset_add_le_offset T.lengths id h
    rw [T.slice_start, T.slice_start]
    simpa only [BitString.FieldTape.lengths, Equiv.symm_apply_apply] using this
  have hDisj : (Set.univ : Set (Arc n d r)).PairwiseDisjoint I := fun a _ b _ hab =>
    Finset.disjoint_left.mpr fun x hx hy => by
      simp only [I, Finset.mem_inter, Finset.mem_Ico] at hx hy
      rcases lt_or_gt_of_ne (T.order.injective.ne hab) with h | h
      · have := hEnd h
        omega
      · have := hEnd h
        omega
  calc ∑ a, min (DirectoryTape.width dir a) (size - (T.slice a).start)
      = ∑ a, (I a).card := Finset.sum_congr rfl fun a _ => by
        simp only [I, Finset.range_eq_Ico, Finset.Ico_inter_Ico, Nat.card_Ico]
        change _ = min _ size - max _ 0
        have : T.width a = DirectoryTape.width dir a := rfl
        omega
    _ = (Finset.univ.biUnion I).card := (Finset.card_biUnion (hDisj.subset (by simp))).symm
    _ ≤ size := (Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ =>
        Finset.inter_subset_right)).trans_eq (Finset.card_range size)

/-- All positions of a level receive every arc twice, each time with its `q`-bit directory word and
the part of its payload slice inside the `size` payload bits of the directory record, so they
receive at most `2 * (n * d * 2 ^ r * q + size)` bits in all. -/
private theorem sum_length_recvList_le {n d r q size : ℕ} (L : Level n d r)
    (dir : DirectoryTape.Rec n d r q size) :
    ∑ x, (DirectoryTape.recvList L x dir).length ≤ 2 * (n * d * 2 ^ r * q + size) := by
  let T := DirectoryTape.layout (DirectoryTape.width dir)
  have hLen (x : NumberedPosition n r) : (DirectoryTape.recvList L x dir).length =
      ∑ side : Fin (d + d), (q + min (DirectoryTape.width dir (L.halfArc x
        (finSumFinEquiv.symm side))) (size - (T.slice (L.halfArc x
          (finSumFinEquiv.symm side))).start)) := by
    simp only [DirectoryTape.recvList, List.length_flatten, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, List.length_append, List.length_ofFn, List.length_take,
      List.length_drop]
    rfl
  rw [Finset.sum_congr rfl fun x _ => hLen x, sum_halfArc_eq_two_mul L
    (fun a => q + min (DirectoryTape.width dir a) (size - (T.slice a).start)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr (arcNumber n d r), Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left (sum_min_width_le dir) _)

/-! ### The jobs of an orbit -/

/-- Twice the bits of the entries of a lane in its encoding are at most their charge
`diagonalWindowCost`. -/
private theorem two_mul_sum_le_cost (d pref : ℕ) (l : List (Option FreeWindowParams)) :
    2 * (l.map fun ow => ow.elim 1 fun win => 2 * (eFreeWindowParamsBin win).length + 3).sum ≤
      (l.map (diagonalWindowCost d pref)).sum := by
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun ow _ => by
    cases ow <;> simp only [Option.elim, diagonalWindowCost] <;> omega

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
  (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
  (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ)
  (lam : List (List Bool))

/-- **Window and lane caps.** Write the lane data `orbitLocalJobLane` at a terminal position
`(b, s)` with its shift as `T.inputLanes r depth - r` zero bits followed by `s`. Then every window
record of the lane data encodes in fewer bits than the encoded lane data, and the encoded lane data
has at most as many bits as the issuer segments `localJobSegments` of a job with this lane data and
any base, claims, halo words and received bits. -/
theorem orbit_job_caps (b : Fin (T.outputBases depth k)) (s : BitString r) (base : LocalJobBase)
    (claims haloWords : List ℕ) (recv : List Bool) :
    let lane := orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst headLen R wc sz low clock mLit ν lam (b, s)
    let laneBits := (eLocalJobLane ⟨List.replicate (T.inputLanes r depth - r) false ++
      List.ofFn s, lane.windowParams⟩).length
    (∀ win, some win ∈ lane.windowParams → (eFreeWindowParamsBin win).length + 1 ≤ laneBits) ∧
      laneBits ≤ (localJobSegments ⟨base, lane⟩ claims haloWords recv).bits.length := by
  intro lane laneBits
  have hLane : laneBits = (eLocalJobLane lane).length := by
    dsimp only [laneBits]
    rw [← T.isPrefixZeroEmbed_iterationLaneEmbed r depth s]
    rfl
  rw [hLane, localJobSegments_bits]
  refine ⟨fun win hw => ?_, ?_⟩
  · have : 2 * (eFreeWindowParamsBin win).length + 3 ≤ (lane.windowParams.map fun ow =>
        ow.elim 1 fun win => 2 * (eFreeWindowParamsBin win).length + 3).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨some win, hw, rfl⟩)
    rw [length_eLocalJobLane]
    omega
  · simp only [eLocalJob, encOfEquiv_apply, LocalJob.equivTuple, Equiv.coe_fn_mk,
      eLocalJobStatic_apply, length_encProd]
    omega

/-- The issuer segments of the job at a terminal position `x` with a base of at most `baseMax`
bits have at most `4 * baseMax + 4 * T.inputLanes r depth + cc * (8 * digits + 4) +
12 * unionLengthBound T T.fieldGrowth depth Wd + 11` bits, plus two per received bit and the
charge `diagonalWindowCost` of the entries of its lane data. -/
private theorem bits_length_le (base : LocalJobBase) {baseMax : ℕ}
    (hBase : (eLocalJobBase base).length ≤ baseMax) {Wd : ℕ}
    (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (x : NumberedPosition (T.outputBases depth k) r) (recv : List Bool) {cc digits : ℕ}
    (claim : Claim cc digits) (d pref : ℕ) :
    let lane := orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst headLen R wc sz low clock mLit ν lam x
    (localJobSegments ⟨base, lane⟩ (CompressorClaimRow.words claim) (orbitHaloWords e L c x)
        recv).bits.length ≤
      4 * baseMax + 4 * T.inputLanes r depth + cc * (8 * digits + 4) +
        12 * unionLengthBound T T.fieldGrowth depth Wd + 11 + 2 * recv.length +
        (lane.windowParams.map (diagonalWindowCost d pref)).sum := by
  intro lane
  have hJob := length_eLocalJob_orbit_le e (L := L) ⟨base, lane⟩ c x recv claim
  have hLane := length_eLocalJobLane lane
  have hShift : lane.shift.length = T.inputLanes r depth := List.length_ofFn
  have hWin := two_mul_sum_le_cost d pref lane.windowParams
  have hClaim : 4 * (cc * (2 * digits + 1)) = cc * (8 * digits + 4) := by ring
  rw [localJobSegments_bits]
  dsimp only at hJob
  omega

/-- **The arena and the issue clock of the jobs of an orbit.** Number the terminal positions
`(b, s)` by `finProdFinEquiv` and `BitString.equivFin`, and let job `i` have the base `base b`,
where every base encodes in at most `baseMax` bits, the lane data `orbitLocalJobLane`, the words
of the claim `claims i` of `cc` words of `digits` bits, the halo words `orbitHaloWords` of the
guess bits `c` and the bits `DirectoryTape.recvList` that its position receives from a directory
record `dir` of a level `L'` of degree `deg`, with `q`-bit directory words and `Rc` payload bits.
Let `B` be the sum of three terms: for each of the `J` jobs,
`4 * baseMax + 4 * T.inputLanes r depth + cc * (8 * digits + 4) +
12 * unionLengthBound T T.fieldGrowth depth Wd + 11`; four times the sum of the bits of the
`q`-bit directory words of the `T.outputBases depth k * deg * 2 ^ r` arcs and the `Rc` payload
bits; and the charge
`diagonalWindowCost d pref` of every entry of the lane data of every position. Then the arenas
`jobArena` of the issuer segments `localJobSegments` of the jobs sum to at most `B`, and the
issue clock, the sum over the jobs of one more than their steps `ticks`, is at most
`5 * B + 41 * J`. -/
theorem orbit_jobs_issue_le (base : Fin (T.outputBases depth k) → LocalJobBase) {baseMax : ℕ}
    (hBase : ∀ b, (eLocalJobBase (base b)).length ≤ baseMax) {Wd : ℕ}
    (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd)) {deg q Rc : ℕ}
    (L' : Level (T.outputBases depth k) deg r) (dir : DirectoryTape.Rec _ deg r q Rc)
    {cc digits : ℕ} (claims : Fin (T.outputBases depth k * 2 ^ r) → Claim cc digits) (d pref : ℕ) :
    let J := T.outputBases depth k * 2 ^ r
    let lane (x : NumberedPosition (T.outputBases depth k) r) :=
      orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
        dst headLen R wc sz low clock mLit ν lam x
    let segs := List.ofFn fun i : Fin J =>
      let x : NumberedPosition _ r :=
        ((finProdFinEquiv.symm i).1, (BitString.equivFin r).symm (finProdFinEquiv.symm i).2)
      localJobSegments ⟨base x.1, lane x⟩ (CompressorClaimRow.words (claims i))
        (orbitHaloWords e L c x) (DirectoryTape.recvList L' x dir)
    let B := J * (4 * baseMax + 4 * T.inputLanes r depth + cc * (8 * digits + 4) +
        12 * unionLengthBound T T.fieldGrowth depth Wd + 11) +
      4 * (T.outputBases depth k * deg * 2 ^ r * q + Rc) +
      ∑ x, ((lane x).windowParams.map (diagonalWindowCost d pref)).sum
    (segs.map LocalDirectoryGather.jobArena).sum ≤ B ∧
      (segs.map fun sg => sg.ticks + 1).sum ≤ 5 * B + 41 * J := by
  intro J lane segs B
  let pos : Fin J ≃ NumberedPosition (T.outputBases depth k) r :=
    finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (BitString.equivFin r).symm)
  let seg (i : Fin J) := localJobSegments ⟨base (pos i).1, lane (pos i)⟩
    (CompressorClaimRow.words (claims i)) (orbitHaloWords e L c (pos i))
    (DirectoryTape.recvList L' (pos i) dir)
  let f (x : NumberedPosition (T.outputBases depth k) r) := (DirectoryTape.recvList L' x dir).length
  let g (x : NumberedPosition (T.outputBases depth k) r) :=
    ((lane x).windowParams.map (diagonalWindowCost d pref)).sum
  let ov := 4 * baseMax + 4 * T.inputLanes r depth + cc * (8 * digits + 4) +
    12 * unionLengthBound T T.fieldGrowth depth Wd + 11
  have hBits (i : Fin J) : (seg i).bits.length ≤ ov + 2 * f (pos i) + g (pos i) :=
    bits_length_le e scalar fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
      headLen R wc sz low clock mLit ν lam _ (hBase _) c (pos i) _ (claims i) d pref
  have hSum : ∑ i : Fin J, (ov + 2 * f (pos i) + g (pos i)) ≤ B := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp pos f,
      Equiv.sum_comp pos g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := sum_length_recvList_le L' dir
    dsimp only [B, ov, f, g]
    omega
  have hTicks : ∑ i : Fin J, ((seg i).ticks + 1) ≤ ∑ i : Fin J, (5 * (ov + 2 * f (pos i) +
      g (pos i)) + 41) := Finset.sum_le_sum fun i _ => by
    have := SegmentIssuer.Segments.ticks_le (seg i)
    have := hBits i
    omega
  rw [show segs = List.ofFn seg from rfl, List.map_ofFn, List.sum_ofFn, List.map_ofFn,
    List.sum_ofFn]
  refine ⟨(Finset.sum_le_sum fun i _ =>
    (LocalDirectoryGather.jobArena_le_bits_length _).trans (hBits i)).trans hSum, hTicks.trans ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-! ### The gather -/

/-- **The step budget of a layout, under the extent bound.** Under the premises of
`diagonal_gather_ticks_le` (the received rows of layout `lam` are the half-arc entries of a level
`L` of degree `deg`, and every base and halo of the layout has at most `baseMax` bits and
`haloMax` rows), let the payload width of arc number `i` be the width announced by a directory
record `dir` with `Rc` payload bits, and let the extent of its layout be at most `Rc`, as the
first half of the public check `DirectoryTape.PubOK` states. Then the step budget `totalTicks` of
the gather program is at most the bound of `diagonal_gather_ticks_le` with `14 * Rc` in place of
`14` times the sum of the announced widths. -/
theorem diagonal_gather_ticks_le_of_extent_le (inp : StaticRegionInput) (lam : Fin inp.numLayouts)
    {deg : ℕ} (L : Level inp.outB deg inp.r)
    (hRecv : inp.recvs lam = fun b => List.ofFn (levelArcEntry L b))
    (wps : Fin inp.outB → BitString inp.r → List (Option FreeWindowParams)) {q Rc : ℕ}
    (dir : DirectoryTape.Rec inp.outB deg inp.r q Rc)
    (hExtent : (DirectoryTape.layout (DirectoryTape.width dir)).extent ≤ Rc)
    {baseMax haloMax : ℕ} (hBase : ∀ b, (eLocalJobBase (inp.baseObjs lam b)).length ≤ baseMax)
    (hHalo : ∀ b, (inp.halos lam b).length ≤ haloMax) :
    let wFn (a : ℕ) : ℕ :=
      if h : a < inp.outB * deg * 2 ^ inp.r then
        DirectoryTape.width dir ((arcNumber inp.outB deg inp.r).symm ⟨a, h⟩)
      else 0
    LocalDirectoryGather.totalTicks (packStaticRegion inp).gcfg (packStaticRegion inp).wcfg
        inp.prefBits.length ((packStaticRegion inp).baseEntries lam) (inp.halos lam)
        (inp.recvs lam) wps wFn ≤
      22 + 8 * inp.outB +
        inp.outB * 2 ^ inp.r * (25 * inp.prefZeros + 27 * inp.r + 28 * baseMax + 16 * haloMax +
          2 * deg * (7 * inp.qDir + 36) + 183) + 14 * Rc +
        ∑ x : Fin inp.outB × BitString inp.r,
          ((wps x.1 x.2).map (diagonalWindowCost inp.winDSub1 inp.prefBits.length)).sum := by
  intro wFn
  have hW : ∑ a, wFn (arcNumber inp.outB deg inp.r a) ≤ Rc := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_)
      ((DirectoryTape.layout (DirectoryTape.width dir)).extent_eq_sum.symm.trans_le hExtent)
    simp only [wFn, Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    rfl
  have := diagonal_gather_ticks_le inp lam L hRecv wps wFn hBase hHalo
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
