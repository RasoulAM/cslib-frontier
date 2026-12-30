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
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLocalJobLane
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryHalfArcXor
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalWindowSum
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLengths
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# The step budget of the directory gather of the diagonal verifier

The directory gather `LocalDirectoryGather.code` runs one job per base and lane of a layout.
`LocalDirectoryGather.totalTicks` is its step budget: `22`, plus for every base `8` and the charge
`slotTicks` of every lane number below the lane count `twoPowR` of the header `gcfg`, which is
zero from `2 ^ rVal` on. This file bounds `totalTicks`. The bounds are on `totalTicks`, not on a
run of `code`: the lane loop of `code` runs up to the lane count that it reads from the header.
`LocalDirectoryGather.exec` shows that `code` runs within `totalTicks` steps under
`GatherJobSpec`, whose header is `gcfg` with `twoPowR = 2 ^ rVal` (its field `twoPow`), and the
other premises of `exec`.

`LocalDirectoryGather.totalTicks_le` bounds `totalTicks` for any header: the charge of each base
and lane below `2 ^ rVal` is at most a fixed amount, linear in the lane bits, in bounds on the
tagged base, the halo rows and the received rows, plus seven per received payload bit and the
charge `diagonalWindowCost` of each entry of its lane. `diagonal_gather_ticks_le` specializes this
to the static region `packStaticRegion`, whose received rows are the half-arc entries
`levelArcEntry` of a level. The half-arcs of all positions read every arc twice
(`sum_halfArc_eq_two_mul`), so the payload bits of all jobs number twice the payload widths of the
arcs.

`diagonal_orbit_windows_le` bounds the window charge of all terminal positions of a vertex
iteration: every lane's window record is charged at most once
(`sum_orbitLocalJobLane_windowParams_le`), the sum of those charges is bounded by
`diagonal_all_windows_le`, and every other entry costs at most the charge of an entry without a
window. The premise of `diagonal_all_windows_le` that the gate offset of the window header is at
least `2 ^ low` follows from `2 ^ low ≤ t + 2`, since the advice sorter's gate offset is at least
`t + 2` for `t` clock rows.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalGatherBudget`: the bound of
  `diagonal_gather_ticks_le` on the step budget of the gather.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalDirectoryGather.totalTicks_le`: a
  bound on the step budget `totalTicks` of the gather program for any header.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_gather_ticks_le`: a bound on
  `totalTicks` on a layout of the static region.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_orbit_windows_le`: the window
  charge of all terminal positions of a vertex iteration.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

/-! ### The gather program for any header -/

namespace LocalDirectoryGather

/-- Writing the entries `l` of a lane and copying their bits, nine steps each, is covered by the
charge `diagonalWindowCost` of the entries. -/
private theorem sum_seedTicks_add_le (d pref : ℕ) (l : List (Option FreeWindowParams)) :
    (l.map (WriteLocalJobLane.seedTicks d pref)).sum +
        9 * (l.map fun ow => ow.elim 1 fun win => 2 * (eFreeWindowParamsBin win).length + 3).sum ≤
      (l.map (diagonalWindowCost d pref)).sum := by
  induction l with
  | nil => simp
  | cons ow l ih =>
    have : WriteLocalJobLane.seedTicks d pref ow +
        9 * ow.elim 1 (fun win => 2 * (eFreeWindowParamsBin win).length + 3) ≤
          diagonalWindowCost d pref ow := by
      cases ow <;> simp only [diagonalWindowCost, Option.elim] <;> omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The receive steps of a job with payload widths `l`. -/
private theorem sum_map_recv (q : ℕ) (l : List ℕ) :
    (l.map fun len => 7 * q + 7 * len + 36).sum = l.length * (7 * q + 36) + 7 * l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

variable (gcfg : GatherCfg) (wcfg : WindowConfig) (prefLen : ℕ)
  (baseEntries : Fin gcfg.outB → BaseEntry) (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
  (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
  (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams)) (wFn : ℕ → ℕ)

/-- The charge `slotTicks` of base `b` at lane `s`. -/
private theorem slotTicks_equivFin_le {baseMax haloMax recvMax : ℕ}
    (hBase : ∀ b, (baseEntries b).baseTagLen ≤ baseMax)
    (hHalo : ∀ b, (haloEntries b).length ≤ haloMax)
    (hRecv : ∀ b, (recvEntries b).length ≤ recvMax) (b : Fin gcfg.outB)
    (s : BitString gcfg.rVal) :
    slotTicks gcfg wcfg prefLen baseEntries haloEntries recvEntries wps wFn b
        (BitString.equivFin gcfg.rVal s) ≤
      (25 * gcfg.prefZeros + 27 * gcfg.rVal + 7 * baseMax + 16 * haloMax +
          recvMax * (7 * gcfg.qDir + 36) + 169) +
        7 * ((recvEntries b).map fun e =>
          wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).sum +
        ((wps b s).map (diagonalWindowCost wcfg.dSub1 prefLen)).sum := by
  simp only [slotTicks, Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply, jobTicks,
    WriteLocalJobLane.ticks, length_eLocalJobLane, List.length_append, List.length_replicate,
    List.length_ofFn, sum_map_recv, List.length_map]
  have := sum_seedTicks_add_le wcfg.dSub1 prefLen (wps b s)
  have := Nat.mul_le_mul_right (7 * gcfg.qDir + 36) (hRecv b)
  have := hBase b
  have := hHalo b
  omega

/-- **The step budget of the gather program.** If every base entry has a tagged base of at most
`baseMax` bits, at most `haloMax` halo rows and at most `recvMax` received rows, then `totalTicks`
is at most `22 + 8 * outB` plus, for each of the `outB * 2 ^ rVal` pairs `(b, s)` of a base and a
lane, `25 * prefZeros + 27 * rVal + 7 * baseMax + 16 * haloMax + recvMax * (7 * qDir + 36) + 169`,
seven per bit of its received payloads, whose widths `wFn` gives, and the charge
`diagonalWindowCost` of each entry of its lane. This is a bound on `totalTicks`, which charges
nothing to lane numbers from `2 ^ rVal` on; it bounds the run of `code` through `exec`, whose
`GatherJobSpec` makes the lane count `twoPowR` equal to `2 ^ rVal`. -/
theorem totalTicks_le {baseMax haloMax recvMax : ℕ}
    (hBase : ∀ b, (baseEntries b).baseTagLen ≤ baseMax)
    (hHalo : ∀ b, (haloEntries b).length ≤ haloMax)
    (hRecv : ∀ b, (recvEntries b).length ≤ recvMax) :
    totalTicks gcfg wcfg prefLen baseEntries haloEntries recvEntries wps wFn ≤
      22 + 8 * gcfg.outB +
        gcfg.outB * 2 ^ gcfg.rVal * (25 * gcfg.prefZeros + 27 * gcfg.rVal + 7 * baseMax +
          16 * haloMax + recvMax * (7 * gcfg.qDir + 36) + 169) +
        7 * ∑ x : Fin gcfg.outB × BitString gcfg.rVal,
          ((recvEntries x.1).map fun e =>
            wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal x.2).val))).sum +
        ∑ x : Fin gcfg.outB × BitString gcfg.rVal,
          ((wps x.1 x.2).map (diagonalWindowCost wcfg.dSub1 prefLen)).sum := by
  let slot := slotTicks gcfg wcfg prefLen baseEntries haloEntries recvEntries wps wFn
  -- `slotTicks` is zero at lane numbers from `2 ^ rVal` on, so the sum up to `twoPowR` is at most
  -- the sum over the lanes.
  have row (b : Fin gcfg.outB) :
      ((List.range gcfg.twoPowR).map (slot b)).sum ≤
        ∑ s : BitString gcfg.rVal, slot b (BitString.equivFin gcfg.rVal s) := by
    rw [List.sum_map_range_eq_sum_range]
    calc ∑ k ∈ Finset.range gcfg.twoPowR, slot b k
        ≤ ∑ k ∈ Finset.range (2 ^ gcfg.rVal), slot b k :=
          Finset.sum_le_sum_of_ne_zero fun k _ hk => Finset.mem_range.mpr <| by
            by_contra hlt
            exact hk (by simp [slot, slotTicks, hlt])
      _ = ∑ s, slot b (BitString.equivFin gcfg.rVal s) := by
          rw [Finset.sum_range]
          exact (Equiv.sum_comp _ fun k : Fin (2 ^ gcfg.rVal) => slot b k).symm
  simp only [totalTicks, List.sum_map_range_eq_sum_range gcfg.outB, Finset.sum_range, Fin.is_lt,
    dite_true, Fin.eta]
  refine (Nat.add_le_add_left (Finset.sum_le_sum fun b _ => Nat.add_le_add_left ((row b).trans
    (Finset.sum_le_sum fun s _ => slotTicks_equivFin_le gcfg wcfg prefLen baseEntries
      haloEntries recvEntries wps wFn hBase hHalo hRecv b s)) 8) 22).trans_eq ?_
  set C := 25 * gcfg.prefZeros + 27 * gcfg.rVal + 7 * baseMax + 16 * haloMax +
    recvMax * (7 * gcfg.qDir + 36) + 169
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    BitString.card, smul_eq_mul, Fintype.sum_prod_type, ← Finset.mul_sum, Nat.mul_assoc]
  omega

end LocalDirectoryGather

/-! ### The gather program on the static region -/

/-- The half-arc entries of a level read every arc twice, so a weight `wFn` of the arc numbers read
by all jobs sums to twice its sum over the arcs. -/
private theorem sum_levelArcEntry_eq {outB deg r : ℕ} (L : Level outB deg r) (wFn : ℕ → ℕ) :
    (∑ x : Fin outB × BitString r, ((List.ofFn (levelArcEntry L x.1)).map fun e =>
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin r x.2).val))).sum) =
      2 * ∑ a, wFn (arcNumber outB deg r a) := by
  rw [← sum_halfArc_eq_two_mul L]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun side _ => ?_
  simp only [Function.comp_apply, ← arcNumber_halfArc_eq_xor L x.1 x.2 side]

/-- The bound on the step budget of the gather of a layout with `outB` bases and `2 ^ r` lanes:
`22 + 8 * outB`, plus for each pair of a base and a lane
`25 * prefZeros + 27 * r + 28 * baseMax + 16 * haloMax + 2 * deg * (7 * qDir + 36) + 183`, plus
`14 * Rc` for payload widths summing to `Rc`, plus the window charge `windows`. -/
@[expose] def diagonalGatherBudget (outB r prefZeros deg qDir Rc baseMax haloMax windows : ℕ) :
    ℕ :=
  22 + 8 * outB + outB * 2 ^ r * (25 * prefZeros + 27 * r + 28 * baseMax + 16 * haloMax +
    2 * deg * (7 * qDir + 36) + 183) + 14 * Rc + windows

/-- **The step budget of a layout of the static region.** Let the received rows of layout `lam`
be the half-arc entries `levelArcEntry` of a level `L` of degree `deg`, and let every base of the
layout encode in at most `baseMax` bits and have at most `haloMax` halo rows. Then the step budget
`totalTicks` of the gather program, reading the payload width of arc number `i` as `wFn i`, is at
most `diagonalGatherBudget`, with `Rc` the sum of `wFn` over the arc numbers of `L` and `windows`
the sum, over the `outB * 2 ^ r` pairs of a base and a lane, of the charges `diagonalWindowCost` of
the entries of the lane. -/
theorem diagonal_gather_ticks_le (inp : StaticRegionInput) (lam : Fin inp.numLayouts) {deg : ℕ}
    (L : Level inp.outB deg inp.r)
    (hRecv : inp.recvs lam = fun b => List.ofFn (levelArcEntry L b))
    (wps : Fin inp.outB → BitString inp.r → List (Option FreeWindowParams)) (wFn : ℕ → ℕ)
    {baseMax haloMax : ℕ} (hBase : ∀ b, (eLocalJobBase (inp.baseObjs lam b)).length ≤ baseMax)
    (hHalo : ∀ b, (inp.halos lam b).length ≤ haloMax) :
    LocalDirectoryGather.totalTicks (packStaticRegion inp).gcfg (packStaticRegion inp).wcfg
        inp.prefBits.length ((packStaticRegion inp).baseEntries lam) (inp.halos lam)
        (inp.recvs lam) wps wFn ≤
      diagonalGatherBudget inp.outB inp.r inp.prefZeros deg inp.qDir
        (∑ a, wFn (arcNumber inp.outB deg inp.r a)) baseMax haloMax
        (∑ x : Fin inp.outB × BitString inp.r,
          ((wps x.1 x.2).map (diagonalWindowCost inp.winDSub1 inp.prefBits.length)).sum) := by
  unfold diagonalGatherBudget
  have hTag (b : Fin inp.outB) :
      ((packStaticRegion inp).baseEntries lam b).baseTagLen ≤ 4 * baseMax + 2 := by
    refine (packOneLayout_baseTagLen b).trans_le ?_
    simp only [WordEmitter.length_stream, Bool.toNat_true, Cslib.Encoding.length_delimit]
    have := hBase b
    omega
  have hLen (b : Fin inp.outB) : (inp.recvs lam b).length ≤ 2 * deg := by
    rw [hRecv, List.length_ofFn]
    omega
  have hR : (∑ x : Fin inp.outB × BitString inp.r, ((inp.recvs lam x.1).map fun e =>
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin inp.r x.2).val))).sum) =
        2 * ∑ a, wFn (arcNumber inp.outB deg inp.r a) := by
    rw [hRecv]
    exact sum_levelArcEntry_eq L wFn
  refine (LocalDirectoryGather.totalTicks_le (packStaticRegion inp).gcfg (packStaticRegion inp).wcfg
    inp.prefBits.length _ _ _ wps wFn hTag hHalo hLen).trans (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) (Nat.mul_le_mul_left 7 hR.le |>.trans ?_))
        le_rfl)
  · change 25 * inp.prefZeros + 27 * inp.r + 7 * (4 * baseMax + 2) + 16 * haloMax +
      2 * deg * (7 * inp.qDir + 36) + 169 ≤ _
    omega
  · omega

/-! ### The windows of a vertex iteration -/

/-- A circuit of the event emitter with a status bus has a gate: an all-true input has a nonzero
status, so its first output bit is false, which no input bit is. -/
private theorem one_le_size_circuitry (emit : EventOutput.Family) {w k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (emit.circuitry w k).size := by
  let st : BitString k := fun _ => true
  let pk : BitString (OutputBuses.packetWidth w) := fun _ => true
  have hst : (BitString.equivFin k st : ℕ) ≠ 0 := by
    intro h0
    have hfalse : st = fun _ => false := (BitString.equivFin k).injective
      (Fin.ext (h0.trans (BitString.val_equivFin_false k).symm))
    exact absurd (congrFun hfalse ⟨0, hk⟩) (by simp [st])
  have hOut : 0 < EventOutput.outputWidth w := Nat.succ_pos _
  let o : Fin (EventOutput.outputWidth w) := ⟨0, hOut⟩
  have inactive : (emit.circuitry w k).eval Cslib.Circuits.Boolean.interpretation
      (Fin.append st pk) o = false := by
    have h := congrArg (fun l => l[0]?) (EventOutput.eval_family emit st pk)
    simpa only [o, List.getElem?_ofFn, dite_eq_left hOut, EventOutput.format, hst, ↓reduceIte,
      show (0 : ℕ) ≠ 6 by decide, show (0 : ℕ) ≠ 8 by decide, EventOutput.encoded,
      List.cons_append, List.getElem?_cons_zero, Option.some.injEq] using h
  have hx (j : Fin (k + OutputBuses.packetWidth w)) : Fin.append st pk j = true :=
    Fin.addCases (fun i => by simp [st]) (fun i => by simp [pk]) j
  cases h : (emit.circuitry w k).outputs o with
  | input j =>
    simp [Cslib.Circuits.Circuit.eval, h, Cslib.Circuits.Program.trace_input, hx] at inactive
  | gate g => exact Nat.zero_lt_of_lt g.isLt

/-- The gate offset of the window header is at least `t + 2`, for `t` clock rows: it is two more
than the gates of the clock node of the advice sorter, which realizes the event circuitry, and that
has a gate in each of its `t` rows. -/
private theorem t_add_two_le_gOff (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)
    (headLen adviceLen R sz hLanes low clock mLit : ℕ) :
    t + 2 ≤ (freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen adviceLen R sz
      hLanes low clock mLit 0 0 0 0 0).gOff := by
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  change t + 2 ≤ D0.cache.size (augmentedDagAdviceSubIdx t p - 3) + 2
  have clock := augmentedDagSlice_realizes_clock emit addr sel cmp family alu w n t p pc dst
    adviceLen 0 [] []
  have hCacheSize : D0.cache.size (augmentedDagAdviceSubIdx t p - 3) =
      (EventOutput.circuitry emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth rV (w + 1) pc t) t
        (PublicBuses.word_le_busWidth rV (w + 1) pc t) p).size := by
    rw [(Cslib.Circuits.Boolean.Dag.cache_valid _ _).1, clock.code]
    simp only [Cslib.Circuits.Circuit.code, Cslib.Circuits.Program.code_eq_ofFn_lines,
      List.length_ofFn]
  rw [hCacheSize]
  simp only [EventOutput.circuitry, EventOutput.bindEvents, EventOutput.emitRow,
    Cslib.Circuits.Circuit.size_comp, Cslib.Circuits.Circuit.size_append,
    Cslib.Circuits.Circuit.size_replicate]
  have hEmit := one_le_size_circuitry emit (w := w + 1)
    ((Nat.succ_pos w).trans_le (PublicBuses.word_le_busWidth rV (w + 1) pc t))
  have := Nat.le_mul_of_pos_right t (show 0 <
    (Cslib.Circuits.Circuit.wiring Cslib.Circuits.Boolean.signature
      (EventOutput.emitterPins rV (w + 1) (RowAdjacency.busWidth rV (w + 1) pc t))).size +
      (emit.circuitry (w + 1) (RowAdjacency.busWidth rV (w + 1) pc t)).size by omega)
  omega

/-- **The window charge of a vertex iteration.** Let the level have `k` cursors and
`h = T.inputLanes r depth` lane bits, and let `j` be a summand. If `2 ^ low ≤ t + 2`, the window
records of the `2 ^ h` lanes have the bit bounds `DiagonalWindowSizes rV wc`, `rV ≤ wc`,
`d ≤ wc + 1` and the prefix length `pref` is at most that of the records, then the charges
`diagonalWindowCost d pref` of the entries of `orbitLocalJobLane` at all terminal positions sum to
at most `(wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * L + 149 * qSpan)`, for
advice of length `L` and `qSpan = counterSpan (n * 2) sz n` query literals, plus `28` for each of
the `(k - 1) * 2 ^ h` entries without a window. -/
theorem diagonal_orbit_windows_le {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} {v : T.Valid} {card : ℕ} (scalar : Fin card → K)
    {r depth k : ℕ} {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)}
    {N : L.Network K} {I : Type}
    {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
    {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth k) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (j : I)
    {d pref : ℕ} (hlow : 2 ^ low ≤ t + 2) (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hf : pref ≤ (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length)
    (hwin : ∀ ℓ : Fin (2 ^ T.inputLanes r depth), DiagonalWindowSizes rV wc
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz (T.inputLanes r depth) low clock mLit ν ℓ)) :
    let h := T.inputLanes r depth
    (∑ x : NumberedPosition (T.outputBases depth k) r,
      ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst headLen R wc sz low clock mLit ν (paths j).layouts x).windowParams.map
          (diagonalWindowCost d pref)).sum) ≤
      (wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * adviceV.length +
        149 * counterSpan (n * 2) sz n) + (k - 1) * 2 ^ h * 28 := by
  intro h
  have hg := hlow.trans (t_add_two_le_gOff emit addr sel cmp family alu w n t p pc dst headLen
    adviceV.length R sz h low clock mLit)
  exact (sum_orbitLocalJobLane_windowParams_le scalar fixed emit addr sel cmp family alu w n t p pc
    origStartRow adviceV dst headLen R wc sz low clock mLit ν j (diagonalWindowCost d pref)).trans
      (Nat.add_le_add (diagonal_all_windows_le emit addr sel cmp family alu w n t p pc dst
        origStartRow adviceV headLen R wc sz h low clock mLit ν hg hr hd hf hwin) le_rfl)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
