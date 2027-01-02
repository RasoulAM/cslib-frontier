/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SignedCountingPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BucketOldChecks
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalAdmission
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalAgreement
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalScale
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalSeedOutput
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalTallySupply
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobProcessor
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBorderDiagonalInput
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalCartierBounds
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInput
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RelayOldChecks
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusCartierEntry
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockScalarCatalog
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.EnergyPathWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingBlock
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRows

/-!
# The ports case of the signed diagonal bound

Over an algebraically closed field admitting ports (`PartyTensor.HasPorts`), the signed counting
polynomial `Signed.polynomial n` eventually has no degree-bounded border approximation of size
`⌊2 ^ (n ^ σ)⌋₊` for some `σ > 0`.

The common argument `signed_diagonal_of_columns` fixes the block tables, the bucket and relay
verifiers, the shrinking and preparation programs, the Cartier entry code, the public wiring
families and the verifier's scales before the input length. Any degree-bounded approximation at
the diagonal size then supplies a prime `p₀` with an effective graph column and a valid tally
(`DiagonalColumns`), hence a disagreeing seed where `exists_diagonal_output_at` establishes both
identities of `DiagonalOutput` and `exists_diagonal_agreement` forces agreement, a contradiction.

In positive characteristic (`signed_diagonal_of_prime_ports`), the block tables live over a finite
Galois field and the prime `p₀` is fixed in advance via `diagonalColumns_charP`. In
characteristic zero (`signed_diagonal_of_charZero_ports`), the block tables live over
`AlgebraicClosure ℚ` with a finite scalar catalog (`BlockTables.nonempty_scalarCatalog`), and
`exists_diagonalColumns_charZero` chooses a good prime for each approximation by prime descent.

## Main results

* `NativeLocalJob.signed_diagonal_of_prime_ports`: under ports in positive characteristic `p₀`,
  the signed counting polynomial eventually has no degree-`n` approximation of size
  `⌊2 ^ (n ^ σ)⌋₊` over `AlgebraicClosure (ZMod p₀)`.
* `NativeLocalJob.signed_diagonal_of_charZero_ports`: under ports in characteristic zero, the
  signed counting polynomial eventually has no degree-`n` approximation of size `⌊2 ^ (n ^ σ)⌋₊`
  over `AlgebraicClosure ℚ`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open NativeFixedTallyCartier NativeBoundary RecordWords Real

attribute [local instance] degreeIndexFintype

/-- Choose the machines before the input length, with a list `scalar` covering the shrinking grid
and the port tables and inverted by `label`. The column hypothesis then supplies a prime and tally
for each approximation, contradicting the disagreeing seed through `exists_diagonal_output_at` and
`exists_diagonal_agreement`. -/
private theorem signed_diagonal_of_columns {K D : Type} [Field K]
    [Fintype D] [DecidableEq D] (T : BlockTables K D)
    (v : T.Valid) (power : 0 < T.grid.power) {card : ℕ} (scalar : Fin card → K)
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (hS : ∀ z i, T.grid.scalar z i ∈ Set.range scalar)
    (hR : ∀ z i u x y, (T.table z).entry i u x y ∈ Set.range scalar)
    {F : Type} [Field F]
    {branch : ∀ rA rC, LocalGuardTail.TallyCode (LocalGuardTail.totalRegs rA rC)}
    {N : ℕ} {extra : ℕ → ℕ}
    (hx : PolynomiallyBounded extra) (columns : DiagonalColumns scalar branch F N extra) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom F) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ := by
  obtain ⟨bucketThreshold, _, BQ, _, bucketMachine, hBucket⟩ := exists_verifiesOldBucket
  obtain ⟨relayThreshold, _, RQ, _, relayMachine, hRelay⟩ := exists_verifiesOldRelay
  let _ := Fintype.ofFinite BQ
  let _ := Fintype.ofFinite RQ
  let eBucket := (Fintype.equivFin BQ).toEmbedding.trans Fin.valEmbedding
  let eRelay := (Fintype.equivFin RQ).toEmbedding.trans Fin.valEmbedding
  obtain ⟨iDec, tDec, shrink, machine⟩ := NativeDecidingGraph.Block.exists_program
  obtain ⟨extraDec, perDec, prep, generate⟩ :=
    NativeDecidingGraph.Block.prepare_program T iDec tDec v.degrees_ne_nil
  obtain ⟨rCartier, cartierCode, cartierCfgReg, cartierOut, T_entry, sd, se, U,
      ht, hd, he, hu, hentry⟩ := exists_fixed_cartier_entry
  let emit := Classical.choice EventOutput.exists_family
  let addr := Classical.choice PublicWiring.exists_address
  let sel := Classical.choice PublicWiring.exists_select
  let cmp := Classical.choice RowAdjacency.exists_family
  let family := Classical.choice PublicControl.exists_family
  let alu := Classical.choice ExactArithmetic.exists_family
  let eD := Fintype.equivFin D
  let rV := LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T iDec tDec extraDec) rCartier
  let prog :=
    fixedDiagonalProgram T eD (branch _ _) prep shrink cartierCode cartierCfgReg cartierOut
  obtain ⟨c_loc, d_loc, P_loc, hLoc⟩ :=
    exists_localProcessor (numberedCatalog label T) (2 ^ T.degrees.headD T.port)
    (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
    emit addr sel cmp family alu prog 0
  obtain ⟨checker, innerProcessor, threshold, -, hag⟩ := exists_diagonal_agreement P_loc
  let hdrBound := max (Cslib.Encoding.delimit (eDesc checker)).length
    (Cslib.Encoding.delimit (eDesc innerProcessor)).length
  obtain ⟨C, e, hadm⟩ := exists_diagonalAdmission T iDec tDec
  obtain ⟨cost, hc, hcost⟩ := exists_cartier_poly_budget T_entry sd se U ht hd he hu
  obtain ⟨C_en, -, hext⟩ := T.exists_widthIteration_extent_le v
  obtain ⟨b, ρ, σ, pad, hb1, hρb, hσ, hσρ, hpad, hres, hscales⟩ := exists_diagonalScale T card
    iDec tDec perDec C e rV prog.length hdrBound
    (max threshold (max bucketThreshold relayThreshold))
    c_loc d_loc C_en emit addr sel cmp family alu (hc.add hx)
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hscales,
    hres σ hσ hσρ _ (polynomiallyBounded_diagonalVerifierBudget prog.length hpad),
    eventually_border_diagonalVerifier_inputs hσ hσρ (hρb.trans hb1).le prog pad hpad,
    eventually_ge_atTop N] with n hn hcapacity hinputs hnN happrox
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let sz := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  dsimp only at hn hcapacity hinputs
  generalize ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊ = wc at hn hcapacity hinputs
  obtain ⟨-, hadv, m, clockC, r, k, hm, hscale⟩ := hn
  obtain ⟨hlarge, hreg, h40, hfields, hsource⟩ := hinputs
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wc ≠ 0)
  obtain ⟨hwriter, hcap⟩ := hcapacity.2 w rfl rV hreg _ le_rfl
  obtain ⟨p₀, hprime₀, hprime, heff, htally⟩ := columns (R := R) (sz := sz) (wc := w + 1)
    (budget := (cost + extra) (sz + n + (w + 1))) (le_trans (by decide) hlarge) hnN
    (Nat.le_add_left ..) happrox
  let : Fact p₀.Prime := ⟨hprime₀⟩
  obtain ⟨eAdv, u, seed, hu, ⟨hbox, hbasis, hdegree, hdiff⟩, hS', hgrid, -, hgraph, -, -, -,
      hwords⟩ := hsource hprime heff
  let B_e := Module.finBasis (ZMod p₀) (graphAdviceField p₀ (n * 2) sz n)
  obtain ⟨regs, hregs, output⟩ := exists_diagonal_output_at (u := u) (R := R) T v power eD scalar
    label hlabel hS hR eBucket eRelay bucketMachine relayMachine hBucket hRelay emit addr sel cmp
    family alu 0 generate (machine _) (@hentry) checker innerProcessor P_loc B_e eAdv pad htally
    (fun j => hLoc j n) hadm hscale (fun N hN => by
      obtain ⟨M, hd, fixed, hval, hMext⟩ := hext N (T.widthIteration_selects v r _ _ N.width)
        fun a => (hN a).trans_le (paddedButterflyWidth_le _ a)
      exact ⟨M, hd, fixed, hval, fun i => (Nat.cast_le (α := ℝ)).mp
        ((hMext i).trans (Nat.le_ceil _))⟩)
    ((le_max_left ..).trans ((le_max_right ..).trans hm))
    ((le_max_right ..).trans ((le_max_right ..).trans hm)) (le_max_left ..) (le_max_right ..)
    hwriter (hcost (Nat.le_add_right ..)) seed hu hS' hgrid hprime hgraph
    (fun regs advice hlen => hcap prog ⟨0, regs⟩ advice 0 (Nat.two_pow_pos _) hlen)
    (fun words hlen target => by
      obtain ⟨advice, hlen', _, _, haddr, _, haddrs, hvals, _⟩ := (hwords words hlen.le).2 target
      exact ⟨advice, hlen', haddr, haddrs, hvals⟩) hadv
  obtain ⟨_, _, word, hagree⟩ := hag emit addr sel cmp family alu B_e (counterIndex (n * 2) sz n)
    eAdv.equations u prog regs 0 hwriter ((le_max_left ..).trans (hm.trans hscale.size))
    (lt_of_lt_of_le (by decide) (hscale.large.trans hscale.inputTime)) hfields hregs seed output
  obtain ⟨target, hne⟩ := hdiff word
  exact hne (hagree hbox hbasis hdegree target)

/-- Under ports in positive characteristic, the signed polynomial eventually has no degree-bounded
approximation at the diagonal size over the algebraic closure of the prime field. -/
theorem signed_diagonal_of_prime_ports {p₀ : ℕ} [Fact p₀.Prime]
    (hp : PartyTensor.HasPorts (AlgebraicClosure (ZMod p₀))) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree
        (MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p₀))) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ := by
  obtain ⟨deg, _, D, _, _, T, v, encT⟩ := BlockTables.exists_encoded
    (PartyTensor.TableFields.galois p₀) hp
  let K := GaloisField p₀ deg
  let _ := Fintype.ofFinite K
  let e := Fintype.equivFin K
  refine signed_diagonal_of_columns T v encT.gridPower e.symm (fun k => (e k).val)
    (fun i => by rw [e.apply_symm_apply]) (fun _ _ => e.symm.surjective _)
    (fun _ _ _ _ _ => e.symm.surjective _) (N := Nat.clog 2 p₀)
    (branch := LocalGuardTail.fieldBranch) (PolynomiallyBounded.const 0) ?_
  exact diagonalColumns_charP (extra := fun _ => 0) e.symm

/-- Under ports in characteristic zero, the signed polynomial eventually has no degree-bounded
approximation at the diagonal size over the algebraic closure of `ℚ`. The catalog of algebraic
constants and its common exceptional factor are fixed before the input length; each approximation
chooses a prime outside that factor and evaluates the matrix tally and graph column modulo it. -/
theorem signed_diagonal_of_charZero_ports (hp : PartyTensor.HasPorts (AlgebraicClosure ℚ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree
        (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ := by
  obtain ⟨_, _, D, _, _, T, v, encT⟩ :=
    BlockTables.exists_encoded (PartyTensor.TableFields.constant (AlgebraicClosure ℚ)) hp
  obtain ⟨C⟩ := T.nonempty_scalarCatalog
  obtain ⟨N, extra, hx, columns⟩ :=
    exists_diagonalColumns_charZero C.scalar (Fin.pos C.zero.choose)
  let : Nonempty (Fin C.size) := ⟨C.zero.choose⟩
  exact signed_diagonal_of_columns T v encT.gridPower C.scalar
    (fun k => (Function.invFun C.scalar k).val)
    (fun i => congrArg Fin.val (Function.leftInverse_invFun C.scalar.injective i)) C.shrink
    C.refresh hx (columns _)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
