/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLocalJob
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalLocalRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalLayout
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalScale
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixTally
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedVisit
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorDirectoryTally
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedClock
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedScalarCoverage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateWeight
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen

/-!
# The local guard sum of the free verifier diagram

The public verifier guesses two arrays: the exponent claims of every terminal position, and the
guard bits, which hold the admission bits of a selection tape and a directory record. This file
shows that the number of wiring records of the free verifier diagram is, modulo `q`, the sum over
both arrays of the evaluated claim totals times the private weight of the local jobs that the
guesses issue (`NativeLocalJob.freeDiagramCoefficient_eq_localGuardFlatSum`).

The coefficient clock of the augmented free diagram gives the wiring count. The width-level plan
`BlockTables.widthIteration` writes its value as a sum over the decoded summands, and
`DirectoryTape.sum_value_eq_directoryTally` turns this sum into a tally over admitted tapes,
public directories and claim assignments. Two facts about the local jobs
`NativeLocalJob.orbitLocalJob` feed it. On a clean directory, the verdict count of a job is the
terminal tensor entry for its claim (`Recipe.tensor_eq_portRecipeCounts`); the owner leads of its
lane are the port leads, and its compact head decodes to the recipe of the summand. A job whose
verdict accepts some witness checks the departure widths of its received directory blocks, so
directories that disagree with the summand widths count zero. Finally the residue evaluator
reduces the scalar monomials modulo `q`, and the flat guard array is split into the admission bits
and the directory record.

The right side, `NativeLocalJob.localGuardFlatSum`, depends on the input network only through its
widths (`NativeLocalJob.localGuardFlatSum_congr`): the compact head and the seed table of every
local job read the input network only through its widths. The two selections follow the fixed grid
on the same tapes, so they agree under translation by the zero lane, and one has a scalar bank at a
position exactly when the other does. So the local guard sum of the coefficient network equals
that of any network with the same widths, such as one with zero tensors.

The theorem is stated at the choices of the diagonal verifier: the root `clockRoot m`, the witness
cap `NativeLocalJob.localPadded`, claim words of `m.log2` bits and the least directory width. It
takes the room of the local jobs (the witness cap and the budget of
`NativeLocalJob.DiagonalJobRoom`, and the copy bound of `NativeLocalJob.DiagonalRecordBounds`)
and derives the bounds that the tally needs from it. Every recipe has at most `localPadded` hidden
bits (`NativeLocalJob.hidden_le_localPadded`), every claim fits in `m.log2` bits, and every issued
job is short enough for the local processor
(`NativeLocalJob.length_eLocalJob_le_diagonalJobLength`). The literal advice is never empty, so
the coefficient clock fits in `wc + 1` bits.

At the scales of one diagonal verifier run, `NativeLocalJob.DiagonalScale`, the theorem takes a
shorter form (`NativeLocalJob.freeDiagramCoefficient_eq_localGuardFlatSum_of_diagonalScale`): the
scales give the bounds on the clocks, the queries, the headers and the local jobs, and the start
row depends on the advice only through its length.

## Main definitions

* `NativeLocalJob.decodedLevel`: the terminal level of the decoded summand.
* `NativeLocalJob.flatAdmitBits`, `NativeLocalJob.flatDirectoryRec`: the admission bits and the
  directory record of the flat guard array.
* `NativeLocalJob.flatGuard`: the admission bits of a flat guard array are admitted and its
  directory record is public.
* `NativeLocalJob.flatGuardSum`: the sum over the claim array and the admitted flat guard arrays
  of the evaluated claim totals times the private weight of given job bits.
* `NativeLocalJob.localGuardFlatSum`: the flat guard sum of the local jobs of a width-level plan.

## Main results

* `NativeLocalJob.freeDiagramCoefficient_eq_localGuardFlatSum`: the wiring count modulo `q` is
  the flat guard sum of the local jobs.
* `NativeLocalJob.freeDiagramCoefficient_eq_localGuardFlatSum_of_diagonalScale`: the same at the
  diagonal scales.
* `NativeLocalJob.localGuardFlatSum_congr`: the local guard sum reads the input network only
  through its widths.
* `NativeLocalJob.flatGuard_read`: memory that holds the flat guard array holds its admission
  bits, the directory bits of each arc and the payload at their offsets.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (pp. 62–63)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing Turing.SignedReplay.PrivateBatch Turing.MultiTapeTM Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram
open Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.Writer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

/-! ### The decoded level -/

/-- **The terminal level of the decoded summand** of the width-level plan of the level `L` and
the widths `width`. A rejected tape (`none`) reads the level of an arbitrary summand. -/
@[expose] noncomputable def decodedLevel {K D : Type} [CommSemiring K] [Nontrivial K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) (v : T.Valid) {r depth n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth))
    (width : BinaryLane.Arc n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth) → ℕ)
    (idx : Option (T.widthIteration v r depth L width).Index) :
    Level (T.outputBases depth n) (2 ^ T.degrees.headD T.port) r :=
  (T.widthIteration v r depth L width).final
    (idx.getD (Classical.choice (T.widthIteration_selects v r depth L width).nonempty))

/-! ### The flat guard array -/

/-- The admission bits: the first `G` bits of the flat guard array `cB`. -/
@[expose] def flatAdmitBits (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) : BitString G :=
  fun i => cB ((i.castAdd (outB * deg * 2 ^ r * qDir)).castAdd Rc) 0

/-- The directory record of the flat guard array: the `qDir` bits of each arc `a`, at the
number of `a` after the admission bits, and the payload, the last `Rc` bits. -/
@[expose] def flatDirectoryRec (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) :
    DirectoryTape.Rec outB deg r qDir Rc :=
  (fun a j => cB ((Fin.natAdd G (finProdFinEquiv (arcNumber outB deg r a, j))).castAdd Rc) 0,
    fun i => cB (Fin.natAdd (G + outB * deg * 2 ^ r * qDir) i) 0)

/-- Memory that holds the flat guard array `cB` from `base`, one bit per word, holds the admission
bits from `base`, the `qDir` bits of each arc `a` of the directory record from `base + G` plus
`qDir` times the number of `a`, and the payload after the directory bits. -/
theorem flatGuard_read {G outB deg r qDir Rc : ℕ} {mem : ℕ → ℕ} {base : ℕ}
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1)
    (hRead : ∀ i, mem (base + i.val) = (BitString.equivFin 1 (cB i)).val) :
    (∀ q : Fin G, mem (base + q.val) = (flatAdmitBits G outB deg r qDir Rc cB q).toNat) ∧
    (∀ (a : BinaryLane.Arc outB deg r) (j : Fin qDir),
      mem (base + G + ((arcNumber outB deg r a).val * qDir + j.val)) =
        ((flatDirectoryRec G outB deg r qDir Rc cB).1 a j).toNat) ∧
    ∀ q : Fin Rc, mem (base + G + outB * deg * 2 ^ r * qDir + q.val) =
      ((flatDirectoryRec G outB deg r qDir Rc cB).2 q).toNat := by
  have read (i : Fin (guardBitCount G outB deg r qDir Rc)) :
      mem (base + i.val) = (cB i 0).toNat := by
    rw [hRead, BitString.val_equivFin_eq_sum, Fin.sum_univ_one]
    simp
  unfold guardBitCount at read
  refine ⟨fun q => ?_, fun a j => ?_, fun q => ?_⟩
  · simp only [flatAdmitBits, ← read, Fin.val_castAdd]
  · simp only [flatDirectoryRec, ← read, Fin.val_castAdd, Fin.val_natAdd,
      finProdFinEquiv_apply_val, Nat.add_assoc]
    rw [Nat.mul_comm qDir, Nat.add_comm j.val]
  · simp only [flatDirectoryRec, ← read, Fin.val_natAdd, Nat.add_assoc]

/-- The flat guard array is the admission bits together with the directory record. -/
private noncomputable def flatGuardEquiv (G outB deg r qDir Rc : ℕ) :
    (Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) ≃
      BitString G × DirectoryTape.Rec outB deg r qDir Rc :=
  let E := outB * deg * 2 ^ r
  have h1 : (Fin (G + E * qDir + Rc) → BitString 1) ≃
      BitString (G + E * qDir) × BitString Rc :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.funUnique (Fin 1) Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have h2 : BitString (G + E * qDir) ≃ BitString G × BitString (E * qDir) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have h3 : BitString (E * qDir) ≃ (BinaryLane.Arc outB deg r → BitString qDir) :=
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin E) (Fin qDir) Bool)).trans
        (Equiv.arrowCongr (arcNumber outB deg r).symm (Equiv.refl _))
  (h1.trans (Equiv.prodCongr (h2.trans (Equiv.prodCongr (Equiv.refl _) h3)) (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)

/-- **The flat guard**: the admission bits of the flat guard array `cB` satisfy `admit` and its
directory record is public. -/
abbrev flatGuard (G outB deg r qDir Rc : ℕ) (admit : BitString G → Prop)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) : Prop :=
  admit (flatAdmitBits G outB deg r qDir Rc cB) ∧
    DirectoryTape.PubOK (flatDirectoryRec G outB deg r qDir Rc cB)

/-- **The flat guard sum** of the job bits `bits`: the sum, over the claim array `cA` and the guard
array `cB` whose admission bits satisfy `admit` and whose directory record is public (`flatGuard`),
of the evaluated claim totals times the private weight of the job bits of the positions, listed in
the order `pos`. -/
@[expose] def flatGuardSum (G outB deg r qDir Rc : ℕ) {scalars digits : ℕ}
    (eval : (Fin scalars → ℕ) → ℕ) (admit : BitString G → Prop) [DecidablePred admit]
    (bits : BitString G → DirectoryTape.Rec outB deg r qDir Rc → NumberedPosition outB r →
      Claim scalars digits → List Bool)
    (n : ℕ) (P : Desc) (pos : NumberedPosition outB r ≃ Fin (outB * 2 ^ r)) : ℤ :=
  ∑ cA : Fin (scalars * (outB * 2 ^ r)) → BitString digits,
    ∑ cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1,
      if flatGuard G outB deg r qDir Rc admit cB then
        (eval (totals (guessedClaims cA)) : ℤ) * privateWeight n P (List.ofFn fun idx =>
          bits (flatAdmitBits G outB deg r qDir Rc cB) (flatDirectoryRec G outB deg r qDir Rc cB)
            (pos.symm idx) (guessedClaims cA idx))
      else 0

/-- **The residue and flat reindexing step.** Let `k` be the tally, over admitted tapes `c`,
public directories `dir` and claim assignments, of the products of the local counts `count`
weighted by the scalar monomials of the claim totals. Let `eval` reduce these monomials modulo
`q` (`hred`), and let the private weight of each job bit string `bits c dir u claim` be its count
whenever `c` is admitted and `dir` is public (`hw`). Then `k` modulo `q` is the flat guard sum
`flatGuardSum` of the job bits, listed in the order `pos` of the positions. -/
private theorem cast_eq_flatGuardSum {q : ℕ} {K : Type*} [CommSemiring K] {scalars : ℕ}
    {scalar : Fin scalars → K} {eval : (Fin scalars → ℕ) → ℕ}
    {G outB deg r qDir Rc digits : ℕ}
    (hred : CompressorMatrix.ReducesTo scalar (fun t => (eval t : ZMod q))
      (Fintype.card (NumberedPosition outB r) * (2 ^ digits - 1) + 1))
    (admit : BitString G → Prop) [DecidablePred admit]
    (count : BitString G → DirectoryTape.Rec outB deg r qDir Rc → NumberedPosition outB r →
      Claim scalars digits → ℕ)
    (bits : BitString G → DirectoryTape.Rec outB deg r qDir Rc → NumberedPosition outB r →
      Claim scalars digits → List Bool)
    (n : ℕ) (P : Desc)
    (hw : ∀ c, admit c → ∀ dir, DirectoryTape.PubOK dir → ∀ u claim,
      privateWeight n P [bits c dir u claim] = count c dir u claim)
    (pos : NumberedPosition outB r ≃ Fin (outB * 2 ^ r)) (k : ℕ)
    (hk : (k : K) = ∑ c, if admit c then ∑ dir, if DirectoryTape.PubOK dir then
      ∑ claims : NumberedPosition outB r → Claim scalars digits,
        (∏ u, (count c dir u (claims u) : K)) * ∏ i, scalar i ^ ∑ u, (claims u i).val
      else 0 else 0) :
    (k : ZMod q) = (flatGuardSum G outB deg r qDir Rc eval admit bits n P pos : ZMod q) := by
  classical
  refine (hred.directoryTally admit DirectoryTape.PubOK
    (fun c dir claims => ∏ u, count c dir u (claims u))
    (fun c dir claims => privateWeight n P (List.ofFn fun idx =>
      bits c dir (pos.symm idx) (claims (pos.symm idx))))
    (fun c hc dir hdir claims => ?_) (Nat.lt_succ_self _) k
    (by simpa only [Nat.cast_prod, totals] using hk)).trans ?_
  · rw [privateWeight_ofFn, Nat.cast_prod]
    exact Fintype.prod_equiv pos.symm _ _ fun idx => hw c hc dir hdir _ _
  rw [flatGuardSum]
  push_cast
  rw [Finset.sum_comm]
  simp only [Finset.ite_sum_zero]
  conv_lhs => rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (flatGuardEquiv G outB deg r qDir Rc) _ _ fun cB => ?_).symm
  refine Fintype.sum_equiv (guessedClaimsEquiv scalars digits pos) _ _ fun cA => ?_
  simp only [totals_guessedClaims pos, guessedClaimsEquiv_apply, ite_and,
    Equiv.apply_symm_apply]
  rw [mul_comm]
  rfl

/-! ### The departure headers -/

/-- The `k`-th block parsed from a clean list has as header the width of the `k`-th
departure. -/
private theorem lsbValue_parseBlocks_cleanList {n d r q : ℕ} (L : Level n d r)
    {w : BinaryLane.Arc n d r → ℕ} (hq : ∀ e, w e < 2 ^ q) (x : NumberedPosition n r)
    (words : (e : BinaryLane.Arc n d r) → BitString (w e)) (k : Fin d) :
    BitString.lsbValue ((DirectoryTape.parseBlocks q (d + d)
      (DirectoryTape.cleanList q L w x words)).getD k.val ⟨[], []⟩).header =
      w ((x.1, k), x.2) := by
  rw [DirectoryTape.parseBlocks_cleanList L x (fun _ => hq _),
    show k.val = (Fin.castAdd d k).val from rfl, List.getD_ofFn]
  change BitString.lsbValue (BitString.lowBits q (w (L.halfArc x
    (finSumFinEquiv.symm (Fin.castAdd d k))))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  exact BitString.lsbValue_lowBits (hq _)

/-- Under the public check, the `k`-th block parsed from the received list of a position has as
header the guessed width of the `k`-th departure. -/
private theorem lsbValue_parseBlocks_recvList {n d r q Rc : ℕ} (L : Level n d r)
    (x : NumberedPosition n r) (rec : DirectoryTape.Rec n d r q Rc)
    (pub : DirectoryTape.PubOK rec) (k : Fin d) :
    BitString.lsbValue ((DirectoryTape.parseBlocks q (d + d)
      (DirectoryTape.recvList L x rec)).getD k.val ⟨[], []⟩).header =
      DirectoryTape.width rec ((x.1, k), x.2) := by
  rw [DirectoryTape.recvList_eq_cleanList L x rec rfl pub.1]
  exact lsbValue_parseBlocks_cleanList L (fun e => (BitString.equivFin q (rec.1 e)).isLt) x _ k

/-! ### The owner leads of an orbit lane -/

/-- **The owner leads of an orbit lane are the port leads.** Let the literal advice of the
augmented free diagram be `advice`, let `2 ^ low ≤ root ^ 10` (`hlow`), and let the summand `j` have
banks at the terminal position `x` and at the cursor-zero position of its base. Then the lead that
`ownerLeads` with the cursor-zero lead `bucketLeadC` gives each owner of `x`, on the seeds, the
shift and the literal windows of `orbitLocalJobLane` at the layouts of `j`, is its port lead. -/
private theorem getD_ownerLeads_orbitLocalJobLane {K D : Type} [CommSemiring K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} {v : T.Valid} {card : ℕ} (scalar : Fin card → K)
    {r depth : ℕ}
    {L : Level (T.inputLanes r depth) (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)}
    {N : L.Network K} {I : Type}
    {F : I → Level (T.outputBases depth (T.inputLanes r depth)) (2 ^ T.degrees.headD T.port) r}
    {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV w n t : ℕ} (p : List (Instruction .exact rV)) (s : Registers rV)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hrV : 1 ≤ rV) (ht2 : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t)
    (checker innerProcessor : Desc) (src R : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Cslib.Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc innerProcessor).length + 64 ≤ n)
    (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
      dst hfit) n + processorCount (w + 1) n t ≤ R)
    {sz : ℕ} (ν : Param (n * 2) sz n →₀ ℕ) (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (rV + 2),
      origStartRow.getD c.val 0 = (RowAdjacency.columnAt c).observe (some (.next s)))
    {wc low clock mLit root kBus : ℕ} (hm : mLit ≤ 2 ^ wc)
    (hb : ∀ a < mLit, Fits wc (freeDiagramInput (2 * n - 1) (augmentedFreeDiagram emit addr sel
      cmp family alu w n t p s adviceV dst (by omega) hfit checker innerProcessor src R hn hh hp
      hcap) ν a))
    (hlow : 2 ^ low ≤ root ^ 10) (start : PublicWiring.Row 115 kBus) (j : I)
    (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r)
    (bank₀ : ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).prepared
      (RecordFamily.original _)).ScalarBank (x.1, 0) scalar)
    (bank : ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).prepared
      (RecordFamily.original _)).ScalarBank x scalar)
    (owner : {u // (paths j).place u = x}) :
    let lane := orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p s.pc
      origStartRow adviceV dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock
      mLit ν (paths j).layouts x
    let advice := literalAdvice mLit hm (freeDiagramInput (2 * n - 1) (augmentedFreeDiagram emit
      addr sel cmp family alu w n t p s adviceV dst (by omega) hfit checker innerProcessor src R
      hn hh hp hcap) ν) hb
    (ownerLeads bucketLeadC (bucketConsts (T.inputLanes r depth) low clock kBus wc mLit start)
      ((orbitSeedTable (laneOrders canonicalOrders) scalar fixed x.1).getD
        (BitString.lsbValue (paths j).layouts.flatten) []) lane.shift
      (lane.windowParams.map (evalOptionWindowLits emit addr sel cmp family alu p dst
        (Cslib.Encoding.delimit (eDesc checker)) (Cslib.Encoding.delimit (eDesc innerProcessor))
        root))).getD
      (((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).bundle
        (laneOrders canonicalOrders) _ (AddrOrder.original _) x bank).owners owner) (false, []) =
      portLead (T.inputLanes r depth) low clock kBus wc advice start owner.val := by
  intro lane advice
  rw [show mLit = advice.length by simp [advice, literalAdvice]]
  obtain ⟨hi, hcur, hlane⟩ := owner_eq_orbitSeedTable _ _ fixed
    (laneOrders_laneInvariant canonicalOrders).shrinkOwnersShift j x ⟨j, rfl, ⟨bank₀⟩⟩ bank owner
  refine getD_ownerLeads_bucketLeadC advice start hi owner.val hcur
    (fun _ => (congrArg BitString.lsbValue hlane).trans (BitString.lsbValue_ofFn _)) fun hzero => ?_
  dsimp only [lane, orbitLocalJobLane]
  rw [List.getD_map_of_lt _ _ none _ (by rwa [List.length_map]),
    List.getD_map_of_lt _ _ (⟨0, []⟩ : OwnerSeed) _ hi, ite_eq_left (hcur.trans hzero)]
  dsimp only [evalOptionWindowLits, Option.elim]
  rw [min_eq_right (a := root ^ 10), hlane, BitString.lsbValue_ofFn]
  · exact augmentedBucketLiterals_eq emit addr sel cmp family alu p dst s adviceV hrV ht2 hfit
      checker innerProcessor src R hn hh hp hcap ν origStartRow hstart hm hb
      ((numberedButterflyPosition (T.inputLanes r depth)).symm owner.val).2
  · exact (LiteralSlices.count_le ..).trans hlow

/-! ### The verdict count of a local job -/

/-- **The verdict count of a local job.** Let the halo words of `j` read as the bits `halo`
(`hhalo`), let the departure headers of its received bits be the last registers of its compact
head run on `halo` (`hdep`), let its head decode to `R` on `halo` (`hR`), and let its witness cap
and its clock be at most `root ^ 10` and `root ^ 40` for its root (`hcap`, `hclock`). Then the
witnesses that `localJobVerdict` accepts are the witnesses of `capBin` bits that the recipe verdict
of `R` accepts with the owner verdict of the owner plan of `j` at the clock `clockBin`. -/
private theorem card_localJobVerdict {cat : CompactCatalog} {d : ℕ} {bucket relay : Desc}
    {emit : EventOutput.Family} {addr : PublicWiring.AddressFamily}
    {sel : PublicWiring.SelectFamily} {cmp : RowAdjacency.Family}
    {family : PublicControl.Family} {alu : ExactArithmetic.Family}
    {rV : ℕ} {p : List (Instruction .exact rV)} {dst : Fin 23}
    (j : LocalJob) {halo : List Bool} (hhalo : j.haloWords.map (fun x => decide (x ≠ 0)) = halo)
    (hdep : ∀ k : Fin d, BitString.lsbValue ((DirectoryTape.parseBlocks j.static.base.qDir
      (d + d) j.recv).getD k.val ⟨[], []⟩).header = (runCompactRegs (j.static.base.root ^ 10)
        halo j.static.base.head.1).getD (j.static.base.head.1.length - d + k.val) 0)
    {R : LocalRecipe}
    (hR : decodeCompactRecipe cat j.static.base.root j.static.base.head halo = R)
    (hcap : j.static.base.capBin ≤ j.static.base.root ^ 10)
    (hclock : j.static.base.clockBin ≤ j.static.base.root ^ 40) :
    Nat.card {g : BitString (localJobLen j) //
        localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst
          (j, List.ofFn g) = true} =
      Nat.card {g : BitString j.static.base.capBin //
        recipeVerdict R (ownerVerdict bucket relay j.static.base.clockBin
          (ownerPlan bucketLeadC j.static.base.consts R j.static.base.seeds j.static.lane.shift
            (j.static.lane.windowParams.map (evalOptionWindowLits emit addr sel cmp family alu p
              dst j.static.base.checkerHdr j.static.base.procHdr j.static.base.root))))
          j.static.base.capBin j.claims ((DirectoryTape.parseBlocks j.static.base.qDir (d + d)
            j.recv).map DirectoryTape.Block.payload).flatten (List.ofFn g) = true} := by
  obtain ⟨⟨base, lane⟩, claims, haloWords, recv⟩ := j
  dsimp only at hhalo hdep hR hcap hclock ⊢
  have hok : departureWidthsOK d base.head.1.length (runCompactRegs (base.root ^ 10) halo
      base.head.1) (DirectoryTape.parseBlocks base.qDir (d + d) recv) = true :=
    List.all_eq_true.mpr fun k _ => beq_iff_eq.mpr (hdep k)
  have hov : ownerVerdictRoot bucket relay base.clockBin base.root =
      ownerVerdict bucket relay base.clockBin :=
    funext fun p' => funext (ownerVerdictRoot_eq _ _ hclock p')
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.cast (congrArg BitString (show localJobLen _ = _ from min_eq_right hcap))) fun g => ?_)
  have hg : ∀ {a b : ℕ} (h : a = b) (x : BitString a),
      List.ofFn (Equiv.cast (congrArg BitString h) x) = List.ofFn x := by
    rintro _ _ rfl _
    rfl
  rw [hg (show localJobLen _ = _ from min_eq_right hcap)]
  generalize List.ofFn g = w'
  unfold localJobVerdict
  dsimp only
  rw [hhalo, hok, Bool.true_and, hR, min_eq_right hcap, hov]

/-- **The departure headers of a counted local job.** If the verdict of `j` accepts some witness,
then the departure header of every block `k < d` of its received bits is the register
`progLen - d + k` of its compact head run on its halo bits `halo` (`hhalo`). -/
private theorem departure_of_card_ne_zero {cat : CompactCatalog} {d : ℕ} {bucket relay : Desc}
    {emit : EventOutput.Family} {addr : PublicWiring.AddressFamily}
    {sel : PublicWiring.SelectFamily} {cmp : RowAdjacency.Family}
    {family : PublicControl.Family} {alu : ExactArithmetic.Family}
    {rV : ℕ} {p : List (Instruction .exact rV)} {dst : Fin 23}
    (j : LocalJob) {halo : List Bool} (hhalo : j.haloWords.map (fun x => decide (x ≠ 0)) = halo)
    (hne : Nat.card {g : BitString (localJobLen j) //
      localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst
        (j, List.ofFn g) = true} ≠ 0) (k : Fin d) :
    BitString.lsbValue ((DirectoryTape.parseBlocks j.static.base.qDir (d + d) j.recv).getD k.val
      ⟨[], []⟩).header = (runCompactRegs (j.static.base.root ^ 10) halo
        j.static.base.head.1).getD (j.static.base.head.1.length - d + k.val) 0 := by
  obtain ⟨⟨base, lane⟩, claims, haloWords, recv⟩ := j
  obtain ⟨⟨g, hg⟩⟩ := (Nat.card_ne_zero.mp hne).1
  dsimp only at hhalo hg ⊢
  subst hhalo
  exact beq_iff_eq.mp (List.all_eq_true.mp ((Bool.and_eq_true ..).mp hg).1 k
    (List.mem_finRange k))

/-! ### The coefficient identity -/

/-- The halo words of a job, read back as bits. -/
private theorem map_decide_map_toNat (bits : List Bool) :
    (bits.map Bool.toNat).map (fun w => decide (w ≠ 0)) = bits := by
  simp [Function.comp_def]

/-- **The local guard sum** of the summands that `fixed` selects through the width-level plan of
the input network `N` on the level `L`, with guess tapes of public widths `Wd` (`bound`): the flat
guard sum `flatGuardSum` of the encoded local jobs `orbitLocalJob`. A guess tape is admitted when
the charged decoder reads a summand from it, and the received bits of a position are read from the
directory record on the terminal level of that summand (`decodedLevel`). -/
@[expose] noncomputable def localGuardFlatSum {K D : Type} [CommSemiring K] [Nontrivial K]
    [Fintype D] [DecidableEq D] (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) {card : ℕ} (scalar : Fin card → K) {r depth k : ℕ}
    {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K}
    {M : (i : (T.widthIteration v r depth L N.width).Index) →
      ((T.widthIteration v r depth L N.width).final i).Network K}
    (fixed : ∀ i, ((T.widthIteration v r depth L N.width).paths i).MatchesGridWords T v N (M i)
      ((T.widthIteration v r depth L N.width).decoder.write i))
    {Wd : ℕ} (bound : ∀ i, TapeFits T e T.fieldGrowth r depth k Wd
      ((T.widthIteration v r depth L N.width).decoder.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (root m padded qDir R wc sz low clock kBus mLit : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ) (Rc digits : ℕ)
    (pos : NumberedPosition (T.outputBases depth k) r ≃ Fin (T.outputBases depth k * 2 ^ r))
    (eval : (Fin card → ℕ) → ℕ) (P_loc : Desc) : ℤ :=
  let plan := T.widthIteration v r depth L N.width
  let decode := (chargedDecoder T e T.fieldGrowth plan.decoder bound).read
  let lam := fun c => (decode c).elim [] fun j => (plan.paths j).layouts
  flatGuardSum (guessBitCharge T T.fieldGrowth r depth k Wd) (T.outputBases depth k)
    (2 ^ T.degrees.headD T.port) r qDir Rc (digits := digits) eval (fun c => (decode c).isSome)
    (fun c dir u claim => eLocalJob (orbitLocalJob e scalar fixed (widthRep T v L N.width) emit
      addr sel cmp family alu w n t p pc origStartRow adviceV dst checker innerProcessor Wd root m
      padded qDir R wc sz low clock kBus mLit startRow ν (lam c) c u
      (DirectoryTape.recvList (decodedLevel T v L N.width (decode c)) u dir) claim))
    n P_loc pos

/-! ### Translation by the zero lane -/

/-- The history lane embedding sends the zero lane to zero. -/
private theorem historyLaneEmbed_zero (port suffix : ℕ) :
    (js : List ℕ) → historyLaneEmbed port suffix js 0 = 0
  | [] => rfl
  | j :: js => by
    simp only [historyLaneEmbed, shrinkLaneEmbed, historyLaneEmbed_zero port suffix js,
      (show Fin.append (0 : BitString _) 0 = 0 from Fin.append_const false)]
    rfl

/-- The iteration lane embedding sends the zero lane to zero. -/
private theorem iterationLaneEmbed_zero {K D : Type} [Fintype D] (T : BlockTables K D) (r : ℕ) :
    (t : ℕ) → T.iterationLaneEmbed r t 0 = 0
  | 0 => rfl
  | t + 1 => by
    simp only [iterationLaneEmbed, BlockVertexHistory.blockLaneEmbed,
      RefreshNumbering.refreshLaneEmbed, iterationLaneEmbed_zero T r t, historyLaneEmbed_zero,
      (show Fin.append (0 : BitString _) 0 = 0 from Fin.append_const false)]
    rfl

/-- Translation by the zero lane fixes every descriptor row. -/
private theorem rowShift_zero (n j r Q : ℕ) (i : Fin (bundleCount n j r * Q)) :
    rowShift n j r Q 0 i = i := by
  simpa [rowShift, Geometry.positionShift, Geometry.shiftPosition] using
    finProdFinEquiv.apply_symm_apply i

/-- Translation by the zero lane fixes every row of the shrinking stages. -/
private theorem rowsPerm_zero (port suffix : ℕ) : (js : List ℕ) → (n : ℕ) →
    (i : Fin (guessRows port suffix js n)) → rowsPerm port suffix js n 0 i = i
  | [], _, i => i.elim0
  | j :: js, n, i => by
    refine Fin.addCases
      (m := bundleCount n j (laneBits port suffix js) * (3 * Geometry.quarter (2 ^ j)))
      (n := guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))) ?_ ?_ i
    · intro k
      rw [rowsPerm_castAdd, historyLaneEmbed_zero, rowShift_zero]
    · intro k
      rw [rowsPerm_natAdd, rowsPerm_zero]

/-- Translation by the zero lane fixes every iteration tape. -/
private theorem tapeShift_zero {K D : Type} [Fintype D] (T : BlockTables K D) {r : ℕ} :
    (t n : ℕ) → (τ : T.IterationTape r t n) → T.tapeShift 0 t n τ = τ
  | 0, _, _ => rfl
  | t + 1, _, τ => by
    rw [tapeShift, tapeShift_zero T t, iterationLaneEmbed_zero]
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun y => ?_)) rfl
    · simp [selectionShift, RefreshNumbering.refreshLaneEmbed, rowsPerm_zero,
        (show Fin.append (0 : BitString _) 0 = 0 from Fin.append_const false)]
    · simp [selectionShift, shiftNum_zero]

open NativeOwnerSchedule PreparedContraction in
/-- Two selections of one history on one tape, from input networks with the same widths, both
following the fixed grid: the second has a bank into `scalar` at a terminal position when the first
has one. They agree under translation by the zero lane. -/
private theorem nonempty_scalarBank_of_width_eq {K D : Type} [CommSemiring K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} {v : T.Valid} {card : ℕ} {scalar : Fin card → K}
    {r t n : ℕ} {A : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r t)}
    {F : Level (T.outputBases t n) (2 ^ T.degrees.headD T.port) r}
    {h : VertexIteration T r t A F} {N₁ N₂ : A.Network K} {M₁ M₂ : F.Network K}
    {τ : T.IterationTape r t n} (fixed₁ : h.MatchesGridWords T v N₁ M₁ τ)
    (fixed₂ : h.MatchesGridWords T v N₂ M₂ τ) (hw : ∀ a, N₁.width a = N₂.width a)
    (x : NumberedPosition (T.outputBases t n) r)
    (bank : Nonempty (((SelectedBlocks.ofMatchesGridWords fixed₁).prepared
      (RecordFamily.original _)).ScalarBank x scalar)) :
    Nonempty (((SelectedBlocks.ofMatchesGridWords fixed₂).prepared
      (RecordFamily.original _)).ScalarBank x scalar) := by
  have hs := (SelectedBlocks.ofMatchesGridWords fixed₂).shiftAgree_of_tapeShift 0
    (SelectedBlocks.ofMatchesGridWords fixed₁) (tapeShift_zero T _ _ _).symm
    (SelectedBlocks.ofMatchesGridWords_allFollowGrid fixed₂)
    (SelectedBlocks.ofMatchesGridWords_allFollowGrid fixed₁)
    fun a => by rw [iterationLaneEmbed_zero, shiftNum_zero, hw]
  refine ScalarBank.nonempty_iff.mpr
    (SelectedBlocks.scalar_mem_range_of_shiftAgree 0 _ _ _ hs.1 x ?_)
  rw [shiftNum_zero]
  exact ScalarBank.nonempty_iff.mp bank

/-- **The local guard sum reads the input network only through its widths.** Let `fixed` and
`fixed'` select the summands of the width-level plans of input networks `N` and `N'` with the same
widths, with any output networks, and let their guess tapes have public widths `Wd` (`bound`,
`bound'`). Then the two local guard sums are equal.

Once the widths are identified, the two selections of a summand follow the fixed grid on the same
tape, so they agree under translation by the zero lane: one has a scalar bank at a position exactly
when the other does. So the compact heads and the seed tables of both sides agree, whether or not
the banks exist. -/
theorem localGuardFlatSum_congr {K D : Type} [CommSemiring K] [Nontrivial K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D))
    {card : ℕ} (scalar : Fin card → K) {r depth k : ℕ}
    {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N N' : L.Network K}
    {M : (i : (T.widthIteration v r depth L N.width).Index) →
      ((T.widthIteration v r depth L N.width).final i).Network K}
    {M' : (i : (T.widthIteration v r depth L N'.width).Index) →
      ((T.widthIteration v r depth L N'.width).final i).Network K}
    (fixed : ∀ i, ((T.widthIteration v r depth L N.width).paths i).MatchesGridWords T v N (M i)
      ((T.widthIteration v r depth L N.width).decoder.write i))
    (fixed' : ∀ i, ((T.widthIteration v r depth L N'.width).paths i).MatchesGridWords T v N'
      (M' i) ((T.widthIteration v r depth L N'.width).decoder.write i))
    {Wd : ℕ} (bound : ∀ i, TapeFits T e T.fieldGrowth r depth k Wd
      ((T.widthIteration v r depth L N.width).decoder.write i))
    (bound' : ∀ i, TapeFits T e T.fieldGrowth r depth k Wd
      ((T.widthIteration v r depth L N'.width).decoder.write i))
    (hw : ∀ a, N.width a = N'.width a)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (root m padded qDir R wc sz low clock kBus mLit : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ) (Rc digits : ℕ)
    (pos : NumberedPosition (T.outputBases depth k) r ≃ Fin (T.outputBases depth k * 2 ^ r))
    (eval : (Fin card → ℕ) → ℕ) (P_loc : Desc) :
    localGuardFlatSum T v e scalar fixed bound emit addr sel cmp family alu w n t p pc
        origStartRow adviceV dst checker innerProcessor root m padded qDir R wc sz low clock kBus
        mLit startRow ν Rc digits pos eval P_loc =
      localGuardFlatSum T v e scalar fixed' bound' emit addr sel cmp family alu w n t p pc
        origStartRow adviceV dst checker innerProcessor root m padded qDir R wc sz low clock kBus
        mLit startRow ν Rc digits pos eval P_loc := by
  obtain ⟨width, f, hf⟩ := N
  obtain ⟨width', g, hg⟩ := N'
  obtain rfl : width = width' := funext hw
  have hbank (b) (j) :=
    (⟨nonempty_scalarBank_of_width_eq (fixed j) (fixed' j) (fun _ => rfl) (b, 0),
      nonempty_scalarBank_of_width_eq (fixed' j) (fixed j) (fun _ => rfl) (b, 0)⟩ :
      Nonempty (((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).prepared
        (RecordFamily.original _)).ScalarBank (b, 0) scalar) ↔ _)
  have hseed (b) := orbitSeedTable_congr (laneOrders canonicalOrders) scalar fixed fixed' b
    fun _ => exists_congr fun i => and_congr_right fun _ => hbank b i
  have hhead (j) (b) := summandCompactHead_eq_of_width_eq e (laneOrders canonicalOrders) scalar
    fixed fixed' (fun _ => rfl) Wd j b (hbank b j)
  simp only [localGuardFlatSum, orbitLocalJob, orbitLocalJobBase, orbitLocalJobLane,
    orbitCompactHead, hseed, hhead]

/-- **The local guard sum of the free verifier diagram.** Let `N` be the coefficient clock of
the augmented free diagram, and let the width-level plan `plan` of the padded butterfly level `Lp`
expand it into the summand networks `M i` (`hd`, `hval`), whose directory layouts have extent at
most `Rc` (`hMext`), with a scalar bank into `scalar` at every terminal position (`bank`) and the
old checks ready (`hBReady`, `hRReady`). Take the choices of the diagonal verifier: lane bits
`low = m.log2 / 20`, public widths from the port width `W0`, directory words of
`qDir = ⌈log₂ (T.fieldGrowth ^ depth * (W0 + 1) + 1)⌉` bits, claim words of `m.log2` bits, the
root `clockRoot m` and the witness cap `localPadded T depth W0`. Let the witness cap be at most
`clockRoot m ^ 10` (`hPadded`) and the copy bound below `2 ^ m.log2` (`hCopies`). Let `P_loc`
count the accepting witnesses of every local job `j` with
`c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20` (`hproc`), and let this budget hold at the
job length `diagonalJobLength` of an encoded base of at most `diagonalBaseLength` bits
(`hBudget`), for headers of at most `hdrBound` bits (`hChecker`, `hProcessor`) and window records
with the room `DiagonalWindowRoom rV wc low`. Let `eval` reduce the scalar monomials modulo `q`.
Then the number of wiring records of the verifier diagram, modulo `q`, is the local guard sum
`localGuardFlatSum` of any network `N'` with the widths of `N`, for any selection `fixed'` of the
summands of its plan. -/
theorem freeDiagramCoefficient_eq_localGuardFlatSum
    {q : ℕ} {K D : Type} [CommRing K] [Nontrivial K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
    (scalar : Fin card → K) (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    {bucketTapes relayTapes : ℕ} {BQ RQ : Type} [Fintype BQ] [Fintype RQ]
    (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold : ℕ}
    (hBucket : VerifiesOldBucket bucketThreshold bucketMachine)
    (hRelay : VerifiesOldRelay relayThreshold relayMachine)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (s : Registers rV)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hrV : 1 ≤ rV) (ht2 : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t)
    (checker innerProcessor : Desc) (src R : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Cslib.Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc innerProcessor).length + 64 ≤ n)
    (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (rV + 2),
      origStartRow.getD c.val 0 = (RowAdjacency.columnAt c).observe (some (.next s)))
    (P_loc : Desc) {c_loc d_loc : ℕ}
    (hproc : ∀ j : LocalJob, c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20 →
      privateWeight n P_loc [eLocalJob j] =
        (Nat.card {g : BitString (localJobLen j) //
          localJobVerdict (numberedCatalog label T) (2 ^ T.degrees.headD T.port)
            (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
            emit addr sel cmp family alu p dst (j, List.ofFn g) = true} : ℤ)) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let Nl := nativeLayout C (checkerCircuitBase checker innerProcessor src n)
    let links := 2 * (PairSweep.consumerLayout C Nl.consumers).count +
      processorCount (w + 1) n t * (n / 8)
    let free := augmentedFreeSiteCount rV (w + 1) n t s.pc C.size
    ∀ (hcap : checkerWordCount C n + processorCount (w + 1) n t ≤ R)
      {wc sz r depth clock m Rc hdrBound : ℕ}
      (ν : Param (n * 2) sz n →₀ ℕ)
      (hhigh : 2 ≤ T.inputLanes r depth)
      (hop : Fits wc (maxOperand (NativeLinked.program.map Jobs.Instruction.native)))
      (hspace : Fits wc (NativeVerifier.space sz n (2 * n - 1) R))
      (hqν : ∀ a, Fits wc (ν a))
      (hclock : pathTicks wc sz n (2 * n - 1) R (links + free) ≤ clock),
      let low := m.log2 / 20
      let F_aug := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst
        (by omega) hfit checker innerProcessor src R hn hh hp hcap
      let m_lit := (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves
      let hm_lit : m_lit ≤ 2 ^ wc :=
        Nat.le_of_lt (Fits.of_le hspace (adviceLength_bounds wc sz n (2 * n - 1) R 0).1)
      let hb_lit : ∀ a < m_lit, Fits wc (freeDiagramInput (2 * n - 1) F_aug ν a) := fun a _ =>
        diagramImage.fits_of_space wc (2 * n - 1) F_aug.endpointSlot F_aug.diagram.literal ν
          (Fits.of_le (NativeVerifier.records_fit hspace)
            ((Nat.le_mul_of_pos_right R (show 0 < 2 * n - 1 by omega)).trans
              (Nat.le_mul_of_pos_right _ (by decide)))) hspace hqν a
      let adviceC := literalAdvice m_lit hm_lit (freeDiagramInput (2 * n - 1) F_aug ν) hb_lit
      ∀ (hcapC : adviceC.length + clock ≤ 2 ^ (T.inputLanes r depth + low))
      (cmpC : RowAdjacency.Family) (controlC : PublicControl.Family)
      (aluC : ExactArithmetic.Family),
      let N := freeCoefficientClock (R := K) F_aug ν hhigh T.two_le_degree clock adviceC hcapC
        cmpC controlC aluC
      let kBus := RowAdjacency.busWidth 115 wc 0 clock
      let xStart := start wc sz n (2 * n - 1) R (links + free) 0
        (freeDiagramInput (2 * n - 1) F_aug ν)
      let startRow := PublicBuses.initialRow kBus (⟨0, xStart.regs⟩ : Registers 115)
      let W0 := PhysicalBucket.inputPortSize (T.inputLanes r depth) low 115 kBus wc
      let Lp := paddedButterflyLevel hhigh (2 ^ T.degrees.headD T.port)
      let plan := T.widthIteration v r depth Lp N.width
      let outB := T.outputBases depth (T.inputLanes r depth)
      let qDir := Nat.clog 2 (T.fieldGrowth ^ depth * (W0 + 1) + 1)
      ∀ (M : (i : plan.Index) → (plan.final i).Network K)
        (hd : T.IterationDecision v r depth Lp N plan.Index plan.final M plan.paths plan.decoder)
        (fixed : ∀ i, (plan.paths i).MatchesGridWords T v N (M i) (plan.decoder.write i))
        (hval : N.value = ∑ i, (M i).value)
        (hMext : ∀ i, (DirectoryTape.layout (M i).width).extent ≤ Rc)
        (bank : ∀ i y, ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords
          (fixed i)).prepared (RecordFamily.original _)).ScalarBank y scalar)
        (profile : NativeLinked.BorderBucketBounds m (T.inputLanes r depth) low kBus wc)
        (hBReady : bucketThreshold ≤ m) (hRReady : relayThreshold ≤ m)
        (hPadded : localPadded T depth W0 ≤ clockRoot m ^ 10)
        (hCopies : T.localCopyBound depth W0 < 2 ^ m.log2)
        (hChecker : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
        (hProcessor : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
        (hBudget : c_loc * (diagonalJobLength T depth W0 (diagonalBaseLength T depth W0 W0.size
          (clockRoot m) m (localPadded T depth W0) qDir wc hdrBound) rV wc low card m.log2 qDir +
            1) ^ d_loc ≤ n ^ 20),
        (∀ ℓ < 2 ^ T.inputLanes r depth, DiagonalWindowRoom rV wc low
          (freeWindowForLane emit addr sel cmp family alu w n t p s.pc dst origStartRow adviceV
            (Cslib.Encoding.delimit (eDesc checker)).length R wc sz (T.inputLanes r depth) low
            clock m_lit ν ℓ)) →
      ∀ {N' : Lp.Network K}
        {M' : (i : (T.widthIteration v r depth Lp N'.width).Index) →
          ((T.widthIteration v r depth Lp N'.width).final i).Network K}
        (hw : ∀ a, N.width a = N'.width a)
        (fixed' : ∀ i, ((T.widthIteration v r depth Lp N'.width).paths i).MatchesGridWords T v
          N' (M' i) ((T.widthIteration v r depth Lp N'.width).decoder.write i))
        (pos : NumberedPosition outB r ≃ Fin (outB * 2 ^ r)) (eval : (Fin card → ℕ) → ℕ),
        CompressorMatrix.ReducesTo scalar (fun t => (eval t : ZMod q))
          (Fintype.card (NumberedPosition outB r) * (2 ^ m.log2 - 1) + 1) →
        let bound' i := tapeFits_of_matchesWords e _
          (VertexIteration.MatchesAnnotatedWords.matchesWords T (fixed' i))
          fun a => (hw a).symm.trans_le (paddedButterflyWidth_le W0 a)
        let Dg := verifierDiagram (src := src) (augmentedExteriorSpec w n t s) hn hh hp
          (augmentedReadOutputIndex rV (w + 1) n t)
          (augmentedReadOutputIndex_injective rV (w + 1) n t) hcap
        ((wiringRecords sz (diagramWords Dg) ν).card : ZMod q) =
          (localGuardFlatSum T v e scalar fixed' bound' emit addr sel cmp family alu w n t p s.pc
            origStartRow adviceV dst checker innerProcessor (clockRoot m) m
            (localPadded T depth W0) qDir R wc sz low clock kBus m_lit startRow ν Rc m.log2 pos
            eval P_loc : ZMod q) := by
  intro C Nl links free hcap wc sz r depth clock m Rc hdrBound ν hhigh hop hspace hqν hclock
    low F_aug m_lit hm_lit hb_lit adviceC hcapC cmpC controlC aluC N kBus xStart startRow W0 Lp
    plan outB qDir M hd fixed hval hMext bank profile hBReady hRReady hPadded hCopies hChecker
    hProcessor hBudget hwin N' M' hw fixed' pos eval hred bound' Dg
  have hdeg : 2 ≤ 2 ^ T.degrees.headD T.port := T.two_le_degree
  have hN_W0 (a) : N.width a ≤ W0 := paddedButterflyWidth_le W0 a
  have bound (i) : TapeFits T e T.fieldGrowth r depth (T.inputLanes r depth) W0
      (plan.decoder.write i) :=
    tapeFits_of_matchesWords e (plan.paths i)
      (VertexIteration.MatchesAnnotatedWords.matchesWords T (fixed i)) hN_W0
  rw [← localGuardFlatSum_congr e scalar fixed fixed' bound bound' hw]
  have hMwidth (i) (a) : (M i).width a < 2 ^ qDir := Nat.lt_of_lt_of_le (hd.width_le W0 hN_W0 i a)
    ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _))
  have hCompile := (compileCeiling_le_localPadded T depth W0).trans hPadded
  have hLowRoot := two_pow_log2_div_le_clockRoot_pow
    ((by omega : 0 < 2 * wc + 17).trans_le profile.wordWidth)
  have hlanes : T.inputLanes r depth ≤ wc + 1 := (Nat.le_add_right ..).trans profile.clockWidth
  -- The literal advice is not empty, so the coefficient clock is below `2 ^ (wc + 1)`.
  have hclk : clock.size ≤ wc + 1 := by
    have hlit : 0 < adviceC.length := by
      simp only [adviceC, literalAdvice, List.length_ofFn, m_lit, NativeVerifier.packedLayout]
      positivity
    exact Nat.size_le.mpr (Nat.lt_of_lt_of_le (by omega)
      (hcapC.trans (Nat.pow_le_pow_right (by decide) profile.clockWidth)))
  have hbase (lam) (b) := diagonal_base_bounds e scalar fixed (widthRep T v Lp N.width) checker
    innerProcessor W0 W0.size (clockRoot m) m (localPadded T depth W0) qDir low clock kBus wc m_lit
    hdrBound startRow (fun a => Nat.size_le_size (hN_W0 a)) (hlanes.trans Nat.lt_two_pow_self.le)
    hlanes ((Nat.le_add_left ..).trans profile.clockWidth) profile.busWidth hclk
    (Nat.size_le.mpr (hm_lit.trans_lt (Nat.pow_lt_pow_succ (by decide)))) hChecker hProcessor lam b
  let decode := (chargedDecoder T e T.fieldGrowth plan.decoder bound).read
  let admit : BitString (guessBitCharge T T.fieldGrowth r depth (T.inputLanes r depth) W0) →
      Prop := fun c => (decode c).isSome
  let lam := fun c => (decode c).elim [] fun j => (plan.paths j).layouts
  let finalAt := fun c => decodedLevel T v Lp N.width (decode c)
  let job := fun c u recv (claim : Claim card m.log2) =>
    orbitLocalJob e scalar fixed (widthRep T v Lp N.width) emit addr sel cmp family alu w n t p
      s.pc origStartRow adviceV dst checker innerProcessor W0 (clockRoot m) m
      (localPadded T depth W0) qDir R wc sz low clock kBus m_lit startRow ν (lam c) c u recv claim
  let count := fun c u recv claim =>
    Nat.card {g : BitString (localJobLen (job c u recv claim)) //
      localJobVerdict (numberedCatalog label T) (2 ^ T.degrees.headD T.port)
        (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
        emit addr sel cmp family alu p dst (job c u recv claim, List.ofFn g) = true}
  have hLoc (c) (_ : admit c) (dir : DirectoryTape.Rec outB (2 ^ T.degrees.headD T.port) r qDir Rc)
      (_ : DirectoryTape.PubOK dir) (u) (claim) :
      privateWeight n P_loc [eLocalJob (job c u (DirectoryTape.recvList (finalAt c) u dir) claim)] =
        count c u (DirectoryTape.recvList (finalAt c) u dir) claim :=
    hproc _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
      (length_eLocalJob_le_diagonalJobLength e scalar fixed _ emit addr sel cmp family alu w n t p
        s.pc origStartRow adviceV dst checker innerProcessor W0 (clockRoot m) m
        (localPadded T depth W0) qDir R wc sz low clock kBus m_lit startRow ν _ c _ dir u claim
        (hbase _ u.1) hlanes hwin)) _)).trans hBudget)
  have hFitsHid (i) (x) := hidden_le_localPadded e fixed
    (fun a b h => Fin.ext (by rw [← hlabel a, ← hlabel b, h])) bound hd x (fun _ => rfl) hN_W0 i
    (bank i x)
  have hClaimWidth (i) (x) (z) (bits) (c') :=
    (NativeOwnerSchedule.SelectedBlocks.claim_le_localCopyBound
      (NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed i)) (RecordFamily.original _)
      hN_W0 x (bank i x) z bits c').trans_lt hCopies
  have hCapRoot := hPadded
  have hClockRoot := le_clockRoot_pow m
  obtain ⟨-, hmemC, hdense⟩ := literalAdvice_spec hm_lit hb_lit
    (fun a ha => diagramImage.zero (2 * n - 1) F_aug.endpointSlot F_aug.diagram.literal ν
      F_aug.endpoint_tape_le a (by
        simpa only [m_lit, NativeVerifier.packedLayout, Nat.add_assoc] using ha))
  have hlam (c j) (hj : decode c = some j) : lam c = (plan.paths j).layouts := by simp [lam, hj]
  have hdep_regs (c j) (hj : decode c = some j) (u) := by
    have h := runCompactRegs_summandCompactHead_departure e (laneOrders canonicalOrders) scalar
      fixed bound hd u (fun _ => rfl) hN_W0 ((le_max_left ..).trans hCompile) hj
      (layouts_widthRep T v Lp N.width j)
    rwa [← hlam c j hj] at h
  refine cast_eq_flatGuardSum hred admit
    (fun c dir u claim => count c u (DirectoryTape.recvList (finalAt c) u dir) claim)
    (fun c dir u claim => eLocalJob (job c u (DirectoryTape.recvList (finalAt c) u dir) claim))
    n P_loc hLoc pos _ ?_
  refine (cast_card_wiringRecords_diagramWords_eq_freeCoefficientClock_value (R₀ := K)
    emit addr sel cmp family alu w n t p s adviceV dst (by omega) hfit checker innerProcessor src
    R hn hh hp hcap ν hhigh hdeg hop hspace hqν clock adviceC hcapC cmpC controlC aluC
    hclock (hmemC.trans (start_mem ..).symm)).trans ?_
  change N.value = _
  rw [hval, (chargedDecoder T e T.fieldGrowth plan.decoder bound).sum_read]
  refine DirectoryTape.sum_value_eq_directoryTally M hMwidth hMext decode admit (fun _ => Iff.rfl)
    finalAt (fun c j hj => by simp [finalAt, hj, decodedLevel, plan]) scalar count ?_ ?_
  · -- On a clean directory, the local verdict counts the corresponding tensor entries.
    intro c j hj u words
    set bund := (NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).bundle
      (laneOrders canonicalOrders) _ (AddrOrder.original _) u (bank j u)
    have hRec := decodeCompactRecipe_orbitCompactHead e scalar fixed label hlabel bound hd u
      (fun _ => rfl) hN_W0 hCompile hj (layouts_widthRep T v Lp N.width j) (bank _ _) (bank j u)
    rw [← hlam c j hj] at hRec
    rw [Recipe.tensor_eq_portRecipeCounts (K := K) hhigh hdeg cmpC controlC aluC
      adviceC hcapC startRow eBucket eRelay hBucket hRelay profile hBReady hRReady hdense bund.rep
      (getD_ownerLeads_orbitLocalJobLane scalar fixed emit addr sel cmp family alu p s adviceV dst
        hrV ht2 hfit checker innerProcessor src R hn hh hp hcap ν origStartRow hstart hm_lit hb_lit
        hLowRoot startRow j u (bank j (u.1, 0)) (bank j u))
      words (hFitsHid j u) (fun z => hClaimWidth j u z words)]
    refine Finset.sum_congr rfl fun claim _ => ?_
    congr 2
    refine Eq.trans ?_ (card_localJobVerdict
      (job c u (DirectoryTape.cleanList qDir (plan.final j) (M j).width u words) claim)
      (map_decide_map_toNat _) (fun k => (lsbValue_parseBlocks_cleanList (plan.final j)
        (hMwidth j) u words k).trans ((hdep_regs c j hj u).2 k).symm) hRec hCapRoot
      hClockRoot).symm
    dsimp only [job, orbitLocalJob, orbitLocalJobBase]
    rw [hlam c j hj, DirectoryTape.flatten_parseBlocks_cleanList (plan.final j) u
      (fun _ => hMwidth j _) words]
    rfl
  · -- Every counted witness checks the departure widths of its directory.
    intro c j hj u rec claim hpub hne k
    exact (lsbValue_parseBlocks_recvList (finalAt c) u rec hpub k).symm.trans
      ((departure_of_card_ne_zero (job c u (DirectoryTape.recvList (finalAt c) u rec) claim)
        (map_decide_map_toNat _) hne k).trans
        ((hdep_regs c j hj u).2 k))

section DiagonalScale

variable {K D : Type} [Fintype D] {T : BlockTables K D} {card : ℕ} {iDec tDec : Params}
  {per C eDir rV hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc pad budget : ℕ}
  (hscale : DiagonalScale T card iDec tDec per C eDir rV hdrBound c_loc d_loc n R sz wc clock
    clockC m r k Rc pad budget)
include hscale

/-- At the diagonal scales, `16 * hdrBound + 32 ≤ n`: the job length is at most `n.sqrt` and at
least four times the base bound, which has the term `4 * hdrBound + 8`. -/
private theorem DiagonalScale.header_room : 16 * hdrBound + 32 ≤ n := by
  have := (four_mul_le_diagonalJobLength ..).trans (hscale.jobs.budget.1.trans n.sqrt_le_self)
  unfold diagonalBaseLength at this
  omega

/-- At the diagonal scales, a delimited checker header of at most `hdrBound` bits fits the
verifier's input. -/
theorem DiagonalScale.checker_fits {x : List Bool}
    (h : (Cslib.Encoding.delimit x).length ≤ hdrBound) :
    2 * ((Cslib.Encoding.delimit x).length + 1) ≤ n := by
  have := hscale.header_room
  omega

/-- At the diagonal scales, a processor whose delimited header has at most `hdrBound` bits fits
the verifier's input. -/
theorem DiagonalScale.processor_fits {x : List Bool}
    (h : (Cslib.Encoding.delimit x).length ≤ hdrBound) : 16 * x.length + 64 ≤ n := by
  have := hscale.header_room
  have := hscale.large
  enc_len at h ⊢

end DiagonalScale

open NativeOwnerSchedule in
/-- **The local guard sum at the diagonal scales.** Let the scales of a diagonal verifier run
satisfy `DiagonalScale`, with input length `n`, `R` active words, border size `sz`, word width
`wc`, the verifier's clock `t`, the large clock `clockC`, local clock `m`, suffix `r`, depth `k + 1`
and record charge `Rc`. Let every scalar of the grid and of the tables occur in `scalar`
(`hS`, `hR`), let the checker rows and the processors fit in `R` rows (`hcap`), let every exponent
of the query `ν` fit in `wc` bits (`hqν`), let the headers have at most `hdrBound` bits
(`hChecker`, `hProcessor`), and let `P_loc` count the accepting witnesses of every local job short
enough for its budget (`hproc`). Let every network `N` with the widths of the port width
`W0 = diagonalPortWidth T r k m wc clockC` expand through its width-level plan into summands whose
directory layouts have extent at most `Rc` (`hexp`), and let the window records have the room
`DiagonalWindowRoom rV wc low`. Let `eval` reduce the scalar monomials modulo `q` (`hred`). Then
the number of wiring records of the verifier diagram, modulo `q`, is the local guard sum
`localGuardFlatSum` of any network `N'` with these widths, for any selection `fixed'` of the
summands of its plan, at the start row that depends on the advice only through its length.

This is `freeDiagramCoefficient_eq_localGuardFlatSum` with its bounds taken from the scales: the
input bound, the header bounds, the operands, the clock of the coefficient parser, the word width
of the verifier's space, the capacity of the literal tape, the bucket bounds, the room of the
local jobs and the copy bound. -/
theorem freeDiagramCoefficient_eq_localGuardFlatSum_of_diagonalScale
    {q : ℕ} {K D : Type} [CommRing K] [Nontrivial K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
    (scalar : Fin card → K) (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (hS : ∀ z i, T.grid.scalar z i ∈ Set.range scalar)
    (hR : ∀ z i u x y, (T.table z).entry i u x y ∈ Set.range scalar)
    {bucketTapes relayTapes : ℕ} {BQ RQ : Type} [Fintype BQ] [Fintype RQ]
    (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold : ℕ}
    (hBucket : VerifiesOldBucket bucketThreshold bucketMachine)
    (hRelay : VerifiesOldRelay relayThreshold relayMachine)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (s : Registers rV)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hrV : 1 ≤ rV) (hfit : WriterFits rV (w + 1) n t)
    (checker innerProcessor : Desc) (src R : ℕ)
    (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (rV + 2),
      origStartRow.getD c.val 0 = (RowAdjacency.columnAt c).observe (some (.next s)))
    (P_loc : Desc) {c_loc d_loc : ℕ}
    (hproc : ∀ j : LocalJob, c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20 →
      privateWeight n P_loc [eLocalJob j] =
        (Nat.card {g : BitString (localJobLen j) //
          localJobVerdict (numberedCatalog label T) (2 ^ T.degrees.headD T.port)
            (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
            emit addr sel cmp family alu p dst (j, List.ofFn g) = true} : ℤ))
    {iDec tDec : Params} {per C eDir hdrBound sz wc clockC m r k Rc pad budget : ℕ}
    (hscale : DiagonalScale T card iDec tDec per C eDir rV hdrBound c_loc d_loc n R sz wc t clockC
      m r k Rc pad budget)
    (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
      dst hfit) n + processorCount (w + 1) n t ≤ R)
    (ν : Param (n * 2) sz n →₀ ℕ) (hqν : ∀ a, Fits wc (ν a))
    (hBReady : bucketThreshold ≤ m) (hRReady : relayThreshold ≤ m)
    (hChecker : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
    (hProcessor : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound) :
    let low := m.log2 / 20
    let W0 := diagonalPortWidth T r k m wc clockC
    let Lp := paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
      (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)
    let m_lit := (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves
    let kBus := RowAdjacency.busWidth 115 wc 0 clockC
    let outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
    let links := diagonalLinkCount emit addr sel cmp family alu w n t p s.pc dst adviceV.length
    let startRow := PublicBuses.initialRow kBus
      (⟨0, (start wc sz n (2 * n - 1) R links 0 fun _ => 0).regs⟩ : Registers 115)
    (∀ N : Lp.Network K, (∀ a, N.width a = paddedButterflyWidth W0 a) →
      let plan := T.widthIteration v r (k + 1) Lp N.width
      ∃ M : (i : plan.Index) → (plan.final i).Network K,
        T.IterationDecision v r (k + 1) Lp N plan.Index plan.final M plan.paths plan.decoder ∧
        (∀ i, (plan.paths i).MatchesGridWords T v N (M i) (plan.decoder.write i)) ∧
        N.value = ∑ i, (M i).value ∧ ∀ i, (DirectoryTape.layout (M i).width).extent ≤ Rc) →
    (∀ ℓ < 2 ^ T.inputLanes r (k + 1), DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p s.pc dst origStartRow adviceV
        (Cslib.Encoding.delimit (eDesc checker)).length R wc sz (T.inputLanes r (k + 1)) low
        clockC m_lit ν ℓ)) →
    ∀ {N' : Lp.Network K}
      {M' : (i : (T.widthIteration v r (k + 1) Lp N'.width).Index) →
        ((T.widthIteration v r (k + 1) Lp N'.width).final i).Network K}
      (hw : ∀ a, N'.width a = paddedButterflyWidth W0 a)
      (fixed' : ∀ i, ((T.widthIteration v r (k + 1) Lp N'.width).paths i).MatchesGridWords T v
        N' (M' i) ((T.widthIteration v r (k + 1) Lp N'.width).decoder.write i))
      (pos : NumberedPosition outB r ≃ Fin (outB * 2 ^ r)) (eval : (Fin card → ℕ) → ℕ),
      CompressorMatrix.ReducesTo scalar (fun t => (eval t : ZMod q))
        (Fintype.card (NumberedPosition outB r) * (2 ^ m.log2 - 1) + 1) →
      let bound' i := tapeFits_of_matchesWords e _
        (VertexIteration.MatchesAnnotatedWords.matchesWords T (fixed' i))
        fun a => (hw a).trans_le (paddedButterflyWidth_le W0 a)
      let Dg := verifierDiagram (src := src) (augmentedExteriorSpec w n t s) hscale.large
        (hscale.checker_fits hChecker) (hscale.processor_fits hProcessor)
        (augmentedReadOutputIndex rV (w + 1) n t)
        (augmentedReadOutputIndex_injective rV (w + 1) n t) hcap
      ((wiringRecords sz (diagramWords Dg) ν).card : ZMod q) =
        (localGuardFlatSum T v e scalar fixed' bound' emit addr sel cmp family alu w n t p s.pc
          origStartRow adviceV dst checker innerProcessor (clockRoot m) m
          (localPadded T (k + 1) W0) (Nat.clog 2 (T.fieldGrowth ^ (k + 1) * (W0 + 1) + 1)) R wc
          sz low clockC kBus m_lit startRow ν Rc m.log2 pos eval P_loc : ZMod q) := by
  intro low W0 Lp m_lit kBus outB links startRow hexp hwin N' M' hw fixed' pos eval hred bound' Dg
  have hn := hscale.large
  have ht2 : 2 ≤ t := (by decide : 2 ≤ 4096).trans (hn.trans hscale.inputTime)
  have hspace : Fits wc (NativeVerifier.space sz n (2 * n - 1) R) := by
    have := hscale.space
    fits
  have hh := hscale.checker_fits hChecker
  have hp := hscale.processor_fits hProcessor
  let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst (by omega) hfit
    checker innerProcessor src R hn hh hp hcap
  -- The parser's clock and literal tape take at most `columnParameterBudget` parameters.
  have hspan : counterSpan (n * 2) sz n ≤ columnParameterBudget (sz + n + wc) :=
    counterSpan_eq_card (n * 2) sz n ▸ card_signedColumnParam_le (by omega) (by omega)
  have hclock := (pathTicks_le_of_links_le wc sz (by omega) F.links_add_free_le).trans
    ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 14 hspan) _) 21).trans
      hscale.parser)
  have hhigh := T.inputLanes_two_le v.degrees_ne_nil r (k + 1) (Nat.zero_lt_succ k)
  let adviceC := literalAdvice m_lit (diagonal_freeDiagram_fits F hspace).1.le
    (freeDiagramInput (2 * n - 1) F ν) fun a _ =>
      diagramImage.fits_of_space wc (2 * n - 1) F.endpointSlot F.diagram.literal ν
        (Fits.of_le (NativeVerifier.records_fit hspace)
          ((Nat.le_mul_of_pos_right R (show 0 < 2 * n - 1 by omega)).trans
            (Nat.le_mul_of_pos_right _ (by decide)))) hspace hqν a
  have hcapC : adviceC.length + clockC ≤ 2 ^ (T.inputLanes r (k + 1) + low) := by
    simp only [adviceC, literalAdvice, List.length_ofFn]
    exact (Nat.add_le_add_right (Nat.add_le_add_left hspan _) clockC).trans hscale.tape
  obtain ⟨M, hd, fixed, hval, hMext⟩ := hexp (freeCoefficientClock (R := K) F ν hhigh
    T.two_le_degree clockC adviceC hcapC cmp family alu) fun _ => rfl
  -- The start row depends on the advice only through its length.
  have hrow := congrArg (fun regs => PublicBuses.initialRow kBus (⟨0, regs⟩ : Registers 115))
    (diagonal_start_regs emit addr sel cmp family alu w n t p s adviceV dst hfit wc sz
      (2 * n - 1) R 0 (nativeLayout (augmentedGraphCircuit emit addr sel cmp family alu w n t p s
        adviceV dst hfit) (checkerCircuitBase checker innerProcessor src n)).consumers
      (freeDiagramInput (2 * n - 1) F ν))
  rw [show startRow = _ from hrow.symm]
  exact freeDiagramCoefficient_eq_localGuardFlatSum T v e scalar label hlabel eBucket
    eRelay bucketMachine relayMachine hBucket hRelay emit addr sel cmp family alu w n t p s adviceV
    dst hrV ht2 hfit checker innerProcessor src R hn hh hp origStartRow hstart P_loc hproc hcap ν
    hhigh hscale.operand hspace hqν hclock hcapC cmp family alu M hd fixed hval hMext
    (fun i y => PreparedContraction.ScalarBank.ofCovers ((SelectedBlocks.ofMatchesGridWords
      (fixed i)).scalar_mem_range hS hR (RecordFamily.original _)
        (SelectedBlocks.ofMatchesGridWords_allFollowGrid _) y))
    hscale.profile hBReady hRReady hscale.jobs.padded hscale.copies hChecker hProcessor
    hscale.jobs.budget.2 hwin (fun a => (hw a).symm) fixed' pos eval hred

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
