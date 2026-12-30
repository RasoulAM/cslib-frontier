/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase

import CslibFrontier.Computability.Circuit.Quantum.DeferredRoundsHadamard
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BlockFold
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Quantum Circuit Compilers for Prime-Modulus LWE Search-to-Decision

Circuit-compilation layer supporting
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Quantum` (an independent, unregistered
rule-2 intermediate step toward `#23186` after `[Regev2009]`, Section 4, Lemmas 4.1 and 4.2,
pp. 30-31, May 2, 2009 author PDF).

Without duplicating any Hoeffding or total-variation proofs from `SearchToDecision.WorstCase`, this
module compiles:

1. Any `UniformOracleCircuitFamily` distinguisher (against the all-zero XOR oracle) into a
   fixed-width `ZeroCoinBoolCircuit` acting on fixed-width packed LWE samples
   (`exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily`).
2. `amplifyDistinguisherWord` over any `ZeroCoinBoolCircuit` distinguisher into another
   `ZeroCoinBoolCircuit` (`exists_zeroCoinBoolCircuit_amplify`).
3. `reduceSearchToDecisionWord` over any `ZeroCoinBoolCircuit` distinguisher into a zero-coin
   `QuantumLWESolverCircuit` (`exists_quantumLWESolverCircuit_reduceSearchToDecision`).
4. Any zero-coin `QuantumLWESolverCircuit` at grid depth `g = 0` into a fixed-width
   `UniformCircuitFamily` matching `quantumTorusLWESolverPMF` identically
   (`exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver`).

## Main definitions

* `Cslib.Crypto.PrimeLWE.rowsToSamples`: converts `[b, a_0, ..., a_{n-1}]` matrix row lists into
  `(a, b)` sample pairs matching `packTorusSamplesFixed`.
* `Cslib.Crypto.PrimeLWE.ZeroCoinBoolCircuit`: fixed-width uniform quantum circuit family with
  zero external classical coins and a 1-bit Boolean measurement readout (`evalPMF`).

## Main results

* `Cslib.Crypto.PrimeLWE.exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily`: length-unrolled
  deferred-measurement compilation of a `UniformOracleCircuitFamily` on fixed-width LWE samples.
* `Cslib.Crypto.PrimeLWE.exists_zeroCoinBoolCircuit_amplify`: Hadamard-coin deferred-measurement
  realization of `amplifyDistinguisherWord`.
* `Cslib.Crypto.PrimeLWE.exists_quantumLWESolverCircuit_reduceSearchToDecision`: Hadamard-coin
  deferred-measurement realization of `reduceSearchToDecisionWord` as a zero-coin
  `QuantumLWESolverCircuit`.
* `Cslib.Crypto.PrimeLWE.exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver`: compiles any
  zero-coin `QuantumLWESolverCircuit` (at depth `g = 0`) into a fixed-width `UniformCircuitFamily`
  matching `quantumTorusLWESolverPMF`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  author's version of May 2, 2009 (`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Section 4,
  Lemmas 4.1 and 4.2 (pp. 30-31).
* [M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum
  Information*][NielsenChuang2010], Section 4.4 (Principle of deferred measurement).
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp
open Cslib.Quantum Cslib.Quantum.GateCode Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal _root_.Matrix

attribute [local irreducible] encIntBin encNat encUnary

/-! ### 1. Row/Sample Conversion and `ZeroCoinBoolCircuit` -/

private def samplesToRows (samples : List (List ℕ × ℕ)) : List (List ℕ) :=
  samples.map fun p => p.2 :: p.1

/-- Convert `[b, a_0, ..., a_{n-1}]` matrix rows into `(a, b)` sample pairs matching
`packTorusSamplesFixed`. -/
@[expose] def rowsToSamples (rows : List (List ℕ)) : List (List ℕ × ℕ) :=
  rows.map fun r => (r.drop 1, r.getD 0 0)

private theorem samplesToRows_rowsToSamples {n : ℕ} {rows : List (List ℕ)}
    (hrows : ∀ r ∈ rows, r.length = n + 1) :
    samplesToRows (rowsToSamples rows) = rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hr := hrows r List.mem_cons_self
    cases r with
    | nil => simp at hr
    | cons b a =>
      simp only [rowsToSamples, samplesToRows, List.map_cons, List.drop_succ_cons, List.drop_zero,
        List.getD_cons_zero, List.cons.injEq, true_and]
      exact ih fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr')

private theorem rowsToSamples_bounds {n q m : ℕ} {rows : List (List ℕ)}
    (hlen : rows.length = m) (hrows : ∀ r ∈ rows, r.length = n + 1 ∧ ∀ x ∈ r, x < q) :
    (rowsToSamples rows).length = m ∧
      ∀ p ∈ rowsToSamples rows, p.1.length = n ∧ (∀ x ∈ p.1, x < q) ∧ p.2 < q * 2 ^ 0 := by
  refine ⟨by simp [rowsToSamples, hlen], fun p hp => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hl, hlt⟩ := hrows r hr
  cases r with
  | nil => simp at hl
  | cons b a =>
    refine ⟨by simpa using hl, fun x hx => hlt x (List.mem_cons_of_mem b hx), ?_⟩
    simpa only [List.getD_cons_zero, pow_zero, mul_one] using hlt b List.mem_cons_self

private theorem samplesToRows_unpack_pack_rowsToSamples {n q m : ℕ} {rows : List (List ℕ)}
    (hlen : rows.length = m) (hrows : ∀ r ∈ rows, r.length = n + 1 ∧ ∀ x ∈ r, x < q) :
    samplesToRows (unpackTorusSamplesFixed n q 0 m
      (packTorusSamplesFixed n q 0 m (rowsToSamples rows))) = rows := by
  obtain ⟨hs_len, hs_b⟩ := rowsToSamples_bounds hlen hrows
  rw [unpackTorusSamplesFixed_packTorusSamplesFixed hs_len hs_b,
    samplesToRows_rowsToSamples (fun r hr => (hrows r hr).1)]

private abbrev encNatRows : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

private abbrev encRoundPrepInput : (ℕ × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd encUnary encUnary) encBits

private abbrev encTrialInput : ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encProd encUnary encBits)

private abbrev encTrialResults : ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encList encBool)

private theorem computableInPolyTime_samplesToRows :
    ComputableInPolyTime samplesToRows encLWESamples encNatRows := by
  realize_ppt [samplesToRows]

private def maxEncMatrixLen (n m q : ℕ) : ℕ :=
  m * (2 * (2 * ((n + 1) * (lweModBits q + 1)) + (n + 1)) + 1)

private theorem length_encodeNatRows_unpack_le (n q m : ℕ) (raw : List Bool) :
    (encodeNatRows (samplesToRows (unpackTorusSamplesFixed n q 0 m raw))).length ≤
      maxEncMatrixLen n m q := by
  have hrow (r : List ℕ) (hr : r ∈ samplesToRows (unpackTorusSamplesFixed n q 0 m raw)) :
      (encList encIntBin (r.map Int.ofNat)).length ≤
        2 * ((n + 1) * (lweModBits q + 1)) + (n + 1) := by
    obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hw
    have hplen : (unpackTorusSampleFixed n q 0 w).1.length = n := by
      simp [unpackTorusSampleFixed, BitString.unpackFixedWidth, BitString.listRows]
    have hs := Cslib.Tactic.CircuitBound.sum_map_le_length_mul
      (l := (unpackTorusSampleFixed n q 0 w).2 :: (unpackTorusSampleFixed n q 0 w).1)
      (f := fun x => (encIntBin (x : ℤ)).length) (B := lweModBits q + 1) fun x hx => by
        rw [length_encIntBin, Int.natAbs_natCast]
        refine Nat.add_le_add_right (Nat.size_le.mpr ?_) 1
        rcases List.mem_cons.mp hx with rfl | hx1
        · simpa only [unpackTorusSampleFixed, Nat.add_zero] using (ofBits_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right zero_lt_two (List.length_take_le _ _))
        · obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hbs
          exact (ofBits_lt_two_pow _).trans_le (by simp [BitString.listRow])
    rw [Cslib.Encoding.length_encList, List.length_map, List.map_map]
    simp only [List.length_cons, hplen, Function.comp_def, Int.ofNat_eq_natCast] at hs ⊢
    omega
  rw [encodeNatRows, Cslib.Encoding.length_encList, List.length_map, List.map_map]
  have houter := Cslib.Tactic.CircuitBound.sum_map_le_length_mul
    (l := samplesToRows (unpackTorusSamplesFixed n q 0 m raw))
    (f := fun r => (encList encIntBin (r.map Int.ofNat)).length) hrow
  simp only [Function.comp_def, samplesToRows, unpackTorusSamplesFixed, BitString.listRows,
    List.length_map, List.length_range] at houter ⊢
  rw [maxEncMatrixLen, Nat.mul_add, mul_one, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
  omega

/-- Fixed-width uniform `{H, NOT, CNOT, Toffoli}` Boolean quantum circuit family with zero external
classical coins, taking `inLen κ` input bits and reading out the single bit at `outOff κ`. -/
structure ZeroCoinBoolCircuit (inLen : ℕ → ℕ) where
  /-- Register width (in qubits) at security parameter `κ`. -/
  width : ℕ → ℕ
  /-- Zero-based output wire offset carrying the single Boolean decision bit. -/
  outOff : ℕ → ℕ
  /-- Uniform gate list over `{H, NOT, CNOT, Toffoli}` at security parameter `κ`. -/
  gates : ℕ → List GateCode
  hwidth : ComputableInPolyTime width encUnary encUnary
  houtOff : ComputableInPolyTime outOff encUnary encUnary
  hgates : ComputableInPolyTime gates encUnary (encList encGateCode)
  hin_le : ∀ κ, inLen κ ≤ width κ
  hout_le : ∀ κ, outOff κ + 1 ≤ width κ
  hwellFormed : ∀ κ, ∀ g ∈ gates κ, g.WellFormed (width κ)

/-- Boolean measurement law of a `ZeroCoinBoolCircuit` on an input bitstring `raw`. -/
@[expose] noncomputable def ZeroCoinBoolCircuit.evalPMF {inLen : ℕ → ℕ}
    (O : ZeroCoinBoolCircuit inLen) (κ : ℕ) (raw : List Bool) : PMF Bool :=
  (Circuit.measure (Circuit.ofCodes (O.width κ) (O.gates κ))
    (inputState (O.width κ) raw)).map fun y => ((List.ofFn y).drop (O.outOff κ)).headD false

private theorem headD_drop_ofFn_eq {w off : ℕ} (h : off + 1 ≤ w) (y : Fin w → Bool) :
    ((List.ofFn y).drop off).headD false = y ⟨off, by omega⟩ := by
  have h0 : 0 < ((List.ofFn y).drop off).length := by simp; omega
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.getD_some,
    List.getElem_drop, List.getElem_ofFn]
  exact congrArg y (Fin.ext (Nat.add_zero off))

private theorem headD_take_one (bs : List Bool) : (bs.take 1).headD false = bs.headD false := by
  cases bs <;> rfl

private theorem headD_ofList_one (bs : List Bool) :
    (List.ofFn (BitString.ofList 1 bs)).headD false = bs.headD false := by
  cases bs <;> rfl

private theorem computableInPolyTime_lowerOracle_prepPost {n q m : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (F : UniformOracleCircuitFamily) :
    let inLen (κ : ℕ) : ℕ := torusSamplesBitLen (n κ) (q κ) 0 (m κ)
    let rW (κ ℓ : ℕ) : ℕ := (F.description κ ℓ).width + 1
    let wordOf (κ : ℕ) (raw : List Bool) : List Bool :=
      encodeNatRows (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (m κ) raw))
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool =>
        encProd encUnary encBits (p.1.1, wordOf p.1.1 (p.2.take (inLen p.1.1))))
      encRoundPrepInput encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool =>
        let ℓ := (wordOf p.1 (p.2.take (inLen p.1))).length
        [(p.2.drop (deferredRoundOffset (inLen p.1) (rW p.1) ℓ +
          lowerOracleOutOff (F.description p.1 ℓ))).headD false])
      (encProd encUnary encBits) encBits := by
  intro inLen rW wordOf
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hm
  obtain ⟨hrW, -, hloOut⟩ := computableInPolyTime_lowerOracle_pair F
  have hwordOf := computableInPolyTime_encodeNatRows (computableInPolyTime_samplesToRows.comp
    (computableInPolyTime_unpackTorusSamplesFixed (hn.comp (fst _ _)) (hq.comp (fst _ _))
      (const 0) (hm.comp (fst _ _)) (snd _ _)))
  refine ⟨?_, ?_⟩
  · have hκ := (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    exact (hκ.prod (hwordOf.comp
      (hκ.prod (bitsTakeWithInput (snd _ _) (hinLen.comp hκ))))).encoding_comp
  · have hκ := fst encUnary encBits
    have hℓ : ComputableInPolyTime (fun p : ℕ × List Bool =>
        (wordOf p.1 (p.2.take (inLen p.1))).length) (encProd encUnary encBits) encUnary := by
      have _ := hwordOf.comp (hκ.prod (bitsTakeWithInput (snd encUnary encBits) (hinLen.comp hκ)))
      polytime
    have hoff := computableInPolyTime_deferredRoundOffset
      (rW := fun (p : ℕ × List Bool) ℓ => rW p.1 ℓ) (hinLen.comp hκ)
      ((hrW.comp ((hκ.comp (fst _ _)).prod (snd _ _))).of_enc_eq fun _ => rfl) hℓ
    refine (ComputableInPolyTime.of_finite (encIn := encBool) fun b : Bool => [b]).comp ?_
    have _ := bitsDropWithInput (snd encUnary encBits) (unary_add' hoff (hloOut.comp (hκ.prod hℓ)))
    polytime

/-- Compile any `UniformOracleCircuitFamily` (evaluated against the all-zero XOR oracle on zero
quantum input) into a fixed-width `ZeroCoinBoolCircuit` acting on packed `m κ`-sample matrices. -/
theorem exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily {n q m : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (F : UniformOracleCircuitFamily) :
    ∃ O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)),
      ∀ (κ : ℕ) (rows : List (List ℕ)),
        rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
        O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
          (F.output κ (encodeNatRows rows) (fun _ _ => false) (ket fun _ => false)
            (norm_ket _)).map (fun output => output.headD false) := by
  let inLen (κ : ℕ) : ℕ := torusSamplesBitLen (n κ) (q κ) 0 (m κ)
  let K (κ : ℕ) : ℕ := maxEncMatrixLen (n κ) (m κ) (q κ) + 1
  let rW (κ ℓ : ℕ) : ℕ := (F.description κ ℓ).width + 1
  let wordOf (κ : ℕ) (raw : List Bool) : List Bool :=
    encodeNatRows (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (m κ) raw))
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hm
  have hK : ComputableInPolyTime K encUnary encUnary := by
    have _ := computableInPolyTime_lweModBits hq
    realize_ppt [K, maxEncMatrixLen]
  obtain ⟨hrW, hrOrc, -⟩ := computableInPolyTime_lowerOracle_pair F
  obtain ⟨hprepFn, hpostFn⟩ := computableInPolyTime_lowerOracle_prepPost hn hq hm F
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hin_le, hout_le, hwf, heval⟩ :=
    exists_deferredRoundsPostCircuit_eval
      (prepFn := fun κ _ bs => encProd encUnary encBits (κ, wordOf κ (bs.take (inLen κ))))
      (postFn := fun κ bs =>
        let ℓ := (wordOf κ (bs.take (inLen κ))).length
        [(bs.drop (deferredRoundOffset (inLen κ) (rW κ) ℓ +
          lowerOracleOutOff (F.description κ ℓ))).headD false])
      hinLen hK hrW hrOrc (const 1) hprepFn hpostFn
      (fun κ ℓ _ => wellFormed_lowerOracleGates (F.wellFormed κ ℓ))
  refine ⟨⟨wU, outOff, gU, hwU, houtOff, hgU, hin_le, hout_le, hwf⟩, fun κ rows hlen hrows => ?_⟩
  set raw := packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)
  have hword_eq : wordOf κ raw = encodeNatRows rows :=
    congrArg encodeNatRows (samplesToRows_unpack_pack_rowsToSamples hlen hrows)
  have hℓ_lt : (encodeNatRows rows).length < K κ :=
    Nat.lt_succ_of_le (hword_eq ▸ length_encodeNatRows_unpack_le (n κ) (q κ) (m κ) raw)
  have hstep := heval κ 1 (fun ℓ => lowerOracleOutOff (F.description κ ℓ))
    (fun bs => bs.headD false) (fun bs => bs.headD false) headD_take_one headD_ofList_one
    (fun ℓ _ => by have := lowerOracleOutOff_lt (F.description κ ℓ); omega)
    raw (length_packTorusSamplesFixed ..)
    (fun _ => encProd encUnary encBits (κ, encodeNatRows rows))
    (fun _ _ bs htake => by dsimp only [inLen]; rw [htake, hword_eq]; rfl)
    (fun resps => resps.getD (encodeNatRows rows).length false)
    (fun bs htake => by
      dsimp only [inLen]
      rw [htake, hword_eq]
      simp only [List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hℓ_lt, Option.map_some, Option.getD_some]
      rfl)
  rw [ZeroCoinBoolCircuit.evalPMF, hstep, foldlM_append_eq_map_piFin, PMF.map_comp,
    Probability.PMF.piFin_eq_pi,
    show ((fun resps => resps.getD (encodeNatRows rows).length false) ∘ List.ofFn) =
      fun v : Fin (K κ) → Bool => v ⟨(encodeNatRows rows).length, hℓ_lt⟩ from funext fun v => by
        rw [Function.comp_apply, List.getD_eq_getElem _ _
          (by simpa only [List.length_ofFn] using hℓ_lt), List.getElem_ofFn],
    Probability.PMF.pi_map_eval, zeroOracleHeadBit_eq_lowerOracle F κ (encodeNatRows rows)]
  exact congrArg (PMF.map · _) (funext fun y => headD_drop_ofFn_eq
    (by have := lowerOracleOutOff_lt (F.description κ (encodeNatRows rows).length); dsimp; omega) y)

/-! ### 2. Shared Hadamard-Coin Trial Compiler -/

private theorem take_drop_of_take_add_eq {a b : ℕ} {bs x y : List Bool}
    (hx : x.length = a) (h : bs.take (a + b) = x ++ y) :
    bs.take a = x ∧ (bs.drop a).take b = y := by
  have h1 := congrArg (List.take a) h
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right a b), List.take_left' hx] at h1
  have h2 := congrArg (List.drop a) h
  rw [List.drop_take, List.drop_left' hx, Nat.add_sub_cancel_left] at h2
  exact ⟨h1, h2⟩

private def hadamardTrialPrep (n m q M_in K bPre : ℕ → ℕ)
    (evalPre : (ℕ × ℕ × List Bool) → List Bool → List (List ℕ)) (κ i : ℕ) (bs : List Bool) :
    List Bool :=
  let inLen := torusSamplesBitLen (n κ) (q κ) 0 (M_in κ)
  packTorusSamplesFixed (n κ) (q κ) 0 (m κ)
    (rowsToSamples (evalPre (κ, (i, bs.take inLen))
      (BitString.listBlock (bPre κ) ((bs.drop inLen).take (K κ * bPre κ)) i)))

private def hadamardTrialPost {n m q : ℕ → ℕ} (M_in K bPre : ℕ → ℕ)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    (postProc : ℕ → List Bool → List Bool) (κ : ℕ) (bs : List Bool) : List Bool :=
  let pref := torusSamplesBitLen (n κ) (q κ) 0 (M_in κ) + K κ * bPre κ
  postProc κ ((List.range (K κ)).map fun j =>
    (bs.drop (deferredRoundOffset pref (fun _ => O.width κ) j + O.outOff κ)).headD false)

private theorem computableInPolyTime_hadamardTrial_prepPost {n m q M_in K bPre : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hM_in : ComputableInPolyTime M_in encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    (hbPre : ComputableInPolyTime bPre encUnary encUnary)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {evalPre : (ℕ × ℕ × List Bool) → List Bool → List (List ℕ)}
    (hevalPre : ComputableInPolyTime (fun x : (ℕ × ℕ × List Bool) × List Bool => evalPre x.1 x.2)
      (encProd encTrialInput encBits) encNatRows)
    {postProc : ℕ → List Bool → List Bool}
    (hpostProc : ComputableInPolyTime (fun p : ℕ × List Bool => postProc p.1 p.2)
      encTrialResults encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => hadamardTrialPrep n m q M_in K bPre evalPre p.1.1 p.1.2 p.2)
      encRoundPrepInput encBits ∧
    ComputableInPolyTime
      (fun p : ℕ × List Bool => hadamardTrialPost M_in K bPre O postProc p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hM_in
  refine ⟨?_, ?_⟩
  · have hκ := (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hi := (snd encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hcs := bitsTakeWithInput (bitsDropWithInput (snd _ _) (hinLen.comp hκ))
      (unary_mul' (hK.comp hκ) (hbPre.comp hκ))
    have hc := bitsTakeWithInput (bitsDropWithInput hcs (unary_mul' hi (hbPre.comp hκ)))
      (hbPre.comp hκ)
    have hr2s : ComputableInPolyTime rowsToSamples (encList (encList encNat)) encLWESamples := by
      realize_ppt [rowsToSamples]
    exact computableInPolyTime_packTorusSamplesFixed (hn.comp hκ) (hq.comp hκ) (const 0)
      (hm.comp hκ) (hr2s.comp (hevalPre.comp ((hκ.prod
        (hi.prod (bitsTakeWithInput (snd _ _) (hinLen.comp hκ)))).prod hc)))
  · have hκ := fst encUnary encBits
    have hpref := unary_add' (hinLen.comp hκ) (unary_mul' (hK.comp hκ) (hbPre.comp hκ))
    have h1 := fst (encProd encUnary encBits) encUnary
    have hoff := computableInPolyTime_deferredRoundOffset
      (rW := fun (p : (ℕ × List Bool) × ℕ) _ => O.width p.1.1) (hpref.comp h1)
      ((O.hwidth.comp (hκ.comp (h1.comp (fst _ _)))).of_enc_eq fun _ => rfl) (snd _ _)
    refine hpostProc.comp (hκ.prod (mapWithInput (unary_range' (hK.comp hκ)) ?_))
    have _ := bitsDropWithInput ((snd encUnary encBits).comp h1)
      (unary_add' hoff (O.houtOff.comp (hκ.comp h1)))
    polytime

private theorem exists_hadamardTrialCircuit {n m q M_in K outLen : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hM_in : ComputableInPolyTime M_in encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {D : ℕ → List Bool → ProbComp Bool}
    (hOD : ∀ (κ : ℕ) (rows : List (List ℕ)),
      rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
      O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
        ProbComp.eval (D κ (encodeNatRows rows)))
    {trialPre : ℕ → List Bool → ℕ → ProbComp (List (List ℕ))}
    (htrial : IsPPTOn encTrialInput encNatRows fun x => trialPre x.1 x.2.2 x.2.1)
    {postProc : ℕ → List Bool → List Bool}
    (hpostProc : ComputableInPolyTime (fun p : ℕ × List Bool => postProc p.1 p.2)
      encTrialResults encBits) :
    ∃ (wU outOff : ℕ → ℕ) (gU : ℕ → List GateCode),
      ComputableInPolyTime wU encUnary encUnary ∧
      ComputableInPolyTime outOff encUnary encUnary ∧
      ComputableInPolyTime gU encUnary (encList encGateCode) ∧
      (∀ κ, torusSamplesBitLen (n κ) (q κ) 0 (M_in κ) ≤ wU κ) ∧
      (∀ κ, outOff κ + outLen κ ≤ wU κ) ∧
      (∀ κ, ∀ g ∈ gU κ, g.WellFormed (wU κ)) ∧
      ∀ {ρ : Type} (κ : ℕ) (decodeOut : List Bool → ρ),
        (∀ bs, decodeOut (List.ofFn (BitString.ofList (outLen κ) bs)) = decodeOut bs) →
        ∀ (raw : List Bool), raw.length = torusSamplesBitLen (n κ) (q κ) 0 (M_in κ) →
          (∀ k < K κ, ∀ blk ∈ (ProbComp.eval (trialPre κ raw k)).support,
            blk.length = m κ ∧ ∀ r ∈ blk, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
          (Circuit.measure (Circuit.ofCodes (wU κ) (gU κ)) (inputState (wU κ) raw)).map
              (fun bits => decodeOut ((List.ofFn bits).drop (outOff κ))) =
            (PMF.piFin fun k : Fin (K κ) =>
              (ProbComp.eval (trialPre κ raw k.val)).bind fun blk =>
                ProbComp.eval (D κ (encodeNatRows blk))).map fun v =>
              decodeOut (postProc κ (List.ofFn v)) := by
  obtain ⟨cP, dP, evalPre, hevalPre, -, hlawPre⟩ := htrial.exists_total_seeded_evaluator
  let inLen (κ : ℕ) : ℕ := torusSamplesBitLen (n κ) (q κ) 0 (M_in κ)
  let bPre (κ : ℕ) : ℕ := cP * (2 * κ + 2 * K κ + inLen κ + 4) ^ dP
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hM_in
  have hbPre : ComputableInPolyTime bPre encUnary encUnary := by realize_ppt [bPre]
  obtain ⟨hprepFn, hpostFn⟩ := computableInPolyTime_hadamardTrial_prepPost hn hm hq hM_in hK hbPre
    O hevalPre hpostProc
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hpref_out, hout_le, hwf, heval⟩ :=
    exists_deferredRoundsPostCircuit_hadamard_eval (K := K) (rW := fun κ _ => O.width κ)
      (rOrc := fun κ _ => O.gates κ) hinLen (unary_mul' hK hbPre) hK
      (O.hwidth.comp (fst encUnary encUnary)) (O.hgates.comp (fst encUnary encUnary))
      houtLen hprepFn hpostFn (fun κ _ _ => O.hwellFormed κ)
  refine ⟨wU, outOff, gU, hwU, houtOff, hgU,
    fun κ => (Nat.le_add_right _ _).trans
      ((hpref_out κ).trans (Nat.le_of_add_right_le (hout_le κ))),
    hout_le, hwf, fun κ decO hdO raw hraw_len hbounds => ?_⟩
  have hstep := heval κ 1 (fun _ => O.outOff κ) (fun bs => bs.headD false) decO headD_take_one hdO
    (fun _ _ => O.hout_le κ) raw hraw_len
    (fun coins i => packTorusSamplesFixed (n κ) (q κ) 0 (m κ)
      (rowsToSamples (evalPre (κ, (i, raw)) (BitString.listBlock (bPre κ) coins i))))
    (fun coins _ _ _ bs htake => by
      obtain ⟨h1, h2⟩ := take_drop_of_take_add_eq hraw_len htake
      simp only [hadamardTrialPrep, h1, h2]
      rfl)
    (fun _ res => decO (postProc κ res)) (fun _ _ _ _ => rfl)
  have hfold := bind_uniformList_mul_foldlM (K κ) (bPre κ) ([] : List Bool) (fun _ _ => True)
    trivial
    (fun idx acc blk =>
      (O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ)
        (rowsToSamples (evalPre (κ, (idx, raw)) blk)))).map fun b => acc ++ [b])
    (fun idx acc =>
      ((ProbComp.eval (trialPre κ raw idx)).bind fun blk =>
        ProbComp.eval (D κ (encodeNatRows blk))).map fun b => acc ++ [b])
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun idx hidx acc _ => by
      have hlaw := hlawPre (κ, (idx, raw)) (bPre κ) (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by
        simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
          List.length_replicate, hraw_len, inLen]
        omega) dP))
      rw [PMF.map_bind, hlaw, PMF.bind_map]
      refine bind_congr_on_support _ _ _ fun blk hblk => ?_
      have hblk' : evalPre (κ, (idx, raw)) blk ∈ (ProbComp.eval (trialPre κ raw idx)).support :=
        hlaw ▸ (PMF.mem_support_map_iff ..).mpr ⟨blk, hblk, rfl⟩
      obtain ⟨hbl, hbb⟩ := hbounds idx hidx _ hblk'
      simp only [Function.comp_apply, hOD κ _ hbl hbb])
  simp only [ZeroCoinBoolCircuit.evalPMF] at hfold
  rw [hstep, ← PMF.map_bind, hfold, foldlM_append_eq_map_piFin, PMF.map_comp]
  rfl

/-! ### 3. Lifting `amplifyDistinguisherWord` and `reduceSearchToDecisionWord` -/

private theorem unflattenRows_sampleModNat_bounds {n m q width : ℕ} [NeZero q]
    {blk : List (List ℕ)}
    (hblk : blk ∈ (ProbComp.eval (do
      let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
      return unflattenRows m (n + 1) flat)).support) :
    blk.length = m ∧ ∀ r ∈ blk, r.length = n + 1 ∧ ∀ x ∈ r, x < q := by
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hblk
  obtain ⟨flat, hflat, hblk'⟩ := hblk
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hblk'
  subst hblk'
  rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hflat
  obtain ⟨v, hv, rfl⟩ := hflat
  have hv' := (Probability.PMF.mem_support_iid_iff _ _).mp hv
  refine ⟨by simp [unflattenRows], fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hle : i * (n + 1) + (n + 1) ≤ m * (n + 1) :=
    (Nat.add_one_mul i (n + 1)).symm ▸ Nat.mul_le_mul_right (n + 1) (List.mem_range.mp hi)
  refine ⟨by rw [List.length_take, List.length_drop, List.length_ofFn]; omega, fun x hx => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hmem := hv' j
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hmem
  obtain ⟨_, -, hw⟩ := hmem
  exact hw ▸ Nat.mod_lt _ (NeZero.pos q)

private theorem isPPTOn_uniformRowsPre {n m q width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn encTrialInput encNatRows (fun x => do
      let flat ← OracleComp.replicate (m x.1 * (n x.1 + 1))
        (ProbComp.sampleModNat (width x.1) (q x.1))
      return unflattenRows (m x.1) (n x.1 + 1) flat) := by
  have hκ := fst encUnary (encProd encUnary encBits)
  have hrep := (isPPTOn_sampleModNat (hwidth.comp hκ) (hq.comp hκ)).replicate
    (unary_mul' (hm.comp hκ) (unary_add' (hn.comp hκ) (const 1)))
  have h1 := fst encTrialInput (encList encNat)
  have hunf : ComputableInPolyTime (fun p : (ℕ × ℕ × List Bool) × List ℕ =>
      unflattenRows (m p.1.1) (n p.1.1 + 1) p.2) (encProd encTrialInput (encList encNat))
      encNatRows := by
    have _ := hm.comp (hκ.comp h1)
    have _ := hn.comp (hκ.comp h1)
    realize_ppt [unflattenRows]
  exact hrep.bind_with hunf.isPPTOn

private theorem piFin_split_equiv {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Finite α]
    {M : ℕ} (e : ι₁ ⊕ ι₂ ≃ Fin M) (step : Fin M → PMF α) :
    PMF.piFin step =
      (PMF.pi fun i => step (e (Sum.inl i))).bind fun x₁ =>
        (PMF.pi fun j => step (e (Sum.inr j))).map fun x₂ =>
          Equiv.piCongrLeft (fun _ => α) e (Sum.elim x₁ x₂) := by
  classical
  let _ := Fintype.ofFinite α
  have hsplit : PMF.pi (fun s : ι₁ ⊕ ι₂ => step (e s)) =
      (PMF.pi fun i => step (e (Sum.inl i))).bind fun x₁ =>
        (PMF.pi fun j => step (e (Sum.inr j))).map fun x₂ => Sum.elim x₁ x₂ := by
    ext v
    rw [PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (v ∘ Sum.inl) (fun x₁ _ hne => by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ => by
          rw [ite_eq_right fun h => hne (funext fun i => (congrFun h (Sum.inl i)).symm)], mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim),
      PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single (v ∘ Sum.inr) (fun x₂ _ hne => by
        rw [ite_eq_right fun h => hne (funext fun j => (congrFun h (Sum.inr j)).symm)])
        (fun h => (h (Finset.mem_univ _)).elim),
      ite_eq_left (funext fun s => by cases s <;> rfl), PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
      Fintype.prod_sum_type]
    rfl
  rw [Probability.PMF.piFin_eq_pi]
  have hback := congrArg (PMF.map (Equiv.piCongrLeft (fun _ => α) e))
    ((Probability.PMF.pi_map_piCongrLeft_symm step e).trans hsplit)
  simp only [PMF.map_comp, PMF.map_bind] at hback
  rw [show (Equiv.piCongrLeft (fun _ => α) e) ∘ (Equiv.piCongrLeft (fun _ => α) e).symm = id from
    funext fun v => Equiv.apply_symm_apply _ v, PMF.map_id] at hback
  simpa only [Function.comp_def] using hback

private theorem take_drop_ofFn_of_eq {M off len : ℕ} (h : off + len ≤ M)
    (v : Fin M → Bool) (w : Fin len → Bool)
    (heq : ∀ i : Fin len, v ⟨off + i.val, by omega⟩ = w i) :
    ((List.ofFn v).drop off).take len = List.ofFn w := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  have hil : i < len := by simp at hi; omega
  simpa only [List.getElem_take, List.getElem_drop, List.getElem_ofFn] using heq ⟨i, hil⟩

private theorem take_ofFn_piCongrLeft_inl {ι₂ : Type*} {M N : ℕ} (h : N ≤ M)
    (e : Fin N ⊕ ι₂ ≃ Fin M) (he : ∀ i : Fin N, (e (Sum.inl i)).val = i.val)
    (x₁ : Fin N → Bool) (x₂ : ι₂ → Bool) :
    (List.ofFn (Equiv.piCongrLeft (fun _ => Bool) e (Sum.elim x₁ x₂))).take N = List.ofFn x₁ := by
  simpa only [List.drop_zero] using take_drop_ofFn_of_eq (off := 0) (by omega) _ x₁ fun i => by
    rw [show (⟨0 + i.val, by omega⟩ : Fin M) = e (Sum.inl i) from Fin.ext (by simp [he]),
      Equiv.piCongrLeft_apply_apply]
    rfl

private noncomputable def ampTrialRowsPre (n m q N width : ℕ)
    (rows : List (List ℕ)) (k : ℕ) : ProbComp (List (List ℕ)) :=
  if k < N then pure ((rows.drop (k * m)).take m)
  else do
    let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
    return unflattenRows m (n + 1) flat

private theorem ampTrialRowsPre_bounds {n m q N width : ℕ} [NeZero q]
    {rows : List (List ℕ)} (hlen : rows.length = N * m)
    (hrows : ∀ r ∈ rows, r.length = n + 1 ∧ ∀ x ∈ r, x < q) {k : ℕ}
    {blk : List (List ℕ)}
    (hblk : blk ∈ (ProbComp.eval (ampTrialRowsPre n m q N width rows k)).support) :
    blk.length = m ∧ ∀ r ∈ blk, r.length = n + 1 ∧ ∀ x ∈ r, x < q := by
  unfold ampTrialRowsPre at hblk
  split_ifs at hblk with hlt
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hblk
    subst hblk
    have hle : k * m + m ≤ N * m := (Nat.add_one_mul k m).symm ▸ Nat.mul_le_mul_right m hlt
    exact ⟨by rw [List.length_take, List.length_drop, hlen]; omega,
      fun r hr => hrows r (List.mem_of_mem_drop (List.mem_of_mem_take hr))⟩
  · exact unflattenRows_sampleModNat_bounds hblk

private theorem computableInPolyTime_trialRowBlock {n m q M : ℕ → ℕ}
    {idx : ℕ × ℕ × List Bool → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) (hM : ComputableInPolyTime M encUnary encUnary)
    (hidx : ComputableInPolyTime idx encTrialInput encUnary) :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool =>
      ((samplesToRows (unpackTorusSamplesFixed (n x.1) (q x.1) 0 (M x.1) x.2.2)).drop
        (idx x * m x.1)).take (m x.1)) encTrialInput encNatRows :=
  have hκ := fst encUnary (encProd encUnary encBits)
  listTakeWithInput (listDropWithInput (computableInPolyTime_samplesToRows.comp
    (computableInPolyTime_unpackTorusSamplesFixed (hn.comp hκ) (hq.comp hκ) (const 0)
      (hM.comp hκ) ((snd encUnary encBits).comp (snd encUnary (encProd encUnary encBits)))))
    (unary_mul' hidx (hm.comp hκ))) (hm.comp hκ)

private theorem isPPTOn_ampTrialRowsPre {n m q N width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn encTrialInput encNatRows
      (fun x => ampTrialRowsPre (n x.1) (m x.1) (q x.1) (N x.1) (width x.1)
        (samplesToRows (unpackTorusSamplesFixed (n x.1) (q x.1) 0 (N x.1 * m x.1) x.2.2))
        x.2.1) := by
  have hκ := fst encUnary (encProd encUnary encBits)
  have hk := (fst encUnary encBits).comp (snd encUnary (encProd encUnary encBits))
  exact IsPPTOn.ite (unary_lt' hk (hN.comp hκ))
    (computableInPolyTime_trialRowBlock hn hm hq (unary_mul' hN hm) hk).isPPTOn
    (isPPTOn_uniformRowsPre hn hm hq hwidth)

private def twoMulEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul N).symm)

private theorem eval_amplifyDistinguisherWord_eq_piFin {n m q N width C : ℕ}
    (κ : ℕ) (D : ℕ → List Bool → ProbComp Bool)
    (P : Matrix (Fin (N * m)) (Fin (n + 1)) (ZMod q)) :
    let rows := decodeZModRows q (encMatrix (N * m) (n + 1) q P)
    ProbComp.eval (amplifyDistinguisherWord κ n m q N width C D
        (encMatrix (N * m) (n + 1) q P)) =
      (PMF.piFin fun k : Fin (2 * N) =>
        (ProbComp.eval (ampTrialRowsPre n m q N width rows k.val)).bind fun blk =>
          ProbComp.eval (D κ (encodeNatRows blk))).map fun v =>
        decide (N ≤ 2 * C * countDist (((List.ofFn v).take N).count true)
          (((List.ofFn v).drop N).count true)) := by
  intro rows
  let stepL (k : ℕ) : PMF Bool :=
    (ProbComp.eval (ampTrialRowsPre n m q N width rows k)).bind fun blk =>
      ProbComp.eval (D κ (encodeNatRows blk))
  rw [piFin_split_equiv (twoMulEquiv N) (fun k => stepL k.val), PMF.map_bind]
  unfold amplifyDistinguisherWord
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_mapM_range,
    Probability.PMF.piFin_eq_pi, PMF.bind_map, ProbComp.eval_countTrue]
  have h1 (t : Fin N) : stepL (twoMulEquiv N (Sum.inl t)).val =
      ProbComp.eval (D κ (encodeNatRows ((rows.drop (t.val * m)).take m))) := by
    simp [stepL, ampTrialRowsPre, twoMulEquiv, t.isLt]
  have h2 (t : Fin N) : stepL (twoMulEquiv N (Sum.inr t)).val =
      ProbComp.eval (uniformTrialWord κ m n q width D) := by
    simp [stepL, ampTrialRowsPre, uniformTrialWord, twoMulEquiv, Function.comp_def]
  simp_rw [h1, h2]
  refine congrArg _ (funext fun xIn => ?_)
  rw [PMF.map_comp]
  change (PMF.pi _).map _ = _
  refine congrArg (PMF.map · _) (funext fun xU => ?_)
  have htk := take_ofFn_piCongrLeft_inl (by omega) (twoMulEquiv N)
    (fun i => by simp [twoMulEquiv]) xIn xU
  have hdr : (List.ofFn (Equiv.piCongrLeft (fun _ => Bool) (twoMulEquiv N)
      (Sum.elim xIn xU))).drop N = List.ofFn xU := by
    have h := take_drop_ofFn_of_eq (off := N) (by omega)
      (Equiv.piCongrLeft (fun _ => Bool) (twoMulEquiv N) (Sum.elim xIn xU)) xU fun i => by
        rw [show (⟨N + i.val, by omega⟩ : Fin (2 * N)) = twoMulEquiv N (Sum.inr i) from
          Fin.ext (by simp [twoMulEquiv]; omega), Equiv.piCongrLeft_apply_apply]
        rfl
    rwa [List.take_of_length_le (by simp; omega)] at h
  simp only [Function.comp_apply, htk, hdr, list_count_ofFn_true, sum_toNat_eq_trueCount]

/-- Lift `amplifyDistinguisherWord` over any `ZeroCoinBoolCircuit` distinguisher `O` (matching a
`ProbComp Bool` distinguisher `D`) to a `ZeroCoinBoolCircuit` on `N κ * m κ` packed samples. -/
theorem exists_zeroCoinBoolCircuit_amplify {n m q N width C : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary encUnary)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {D : ℕ → List Bool → ProbComp Bool}
    (hOD : ∀ (κ : ℕ) (rows : List (List ℕ)),
      rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
      O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
        ProbComp.eval (D κ (encodeNatRows rows))) :
    ∃ O_amp : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (N κ * m κ)),
      ∀ (κ : ℕ) (rows : List (List ℕ)),
        rows.length = N κ * m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
        O_amp.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) (rowsToSamples rows)) =
          ProbComp.eval (amplifyDistinguisherWord κ (n κ) (m κ) (q κ) (N κ) (width κ) (C κ) D
            (encodeNatRows rows)) := by
  let postProc (κ : ℕ) (res : List Bool) : List Bool :=
    [decide (N κ ≤ 2 * C κ * countDist ((res.take (N κ)).count true) ((res.drop (N κ)).count true))]
  have hpostProc : ComputableInPolyTime (fun p : ℕ × List Bool => postProc p.1 p.2)
      encTrialResults encBits := by
    have hκ := fst encUnary (encList encBool)
    have hres := snd encUnary (encList encBool)
    have hcIn := countWithInput (listTakeWithInput hres (hN.comp hκ)) (const true)
    have hcU := countWithInput (listDropWithInput hres (hN.comp hκ)) (const true)
    have hdec := unary_le' (hN.comp hκ) (unary_mul' (unary_mul' (const 2) (hC.comp hκ))
      (ite_decide (unary_lt' hcIn hcU) (unary_sub' hcU hcIn) (unary_sub' hcIn hcU)))
    exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hdec
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hin_le, hout_le, hwf, heval⟩ :=
    exists_hadamardTrialCircuit (trialPre := fun κ raw k =>
      ampTrialRowsPre (n κ) (m κ) (q κ) (N κ) (width κ)
        (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) raw)) k)
      hn hm hq (unary_mul' hN hm) (unary_mul' (const 2) hN) (const 1)
      O hOD (isPPTOn_ampTrialRowsPre hn hm hq hN hwidth) hpostProc
  refine ⟨⟨wU, outOff, gU, hwU, houtOff, hgU, hin_le, hout_le, hwf⟩, fun κ rows hlen hrows => ?_⟩
  let P : Matrix (Fin (N κ * m κ)) (Fin (n κ + 1)) (ZMod (q κ)) :=
    fun i c => (((rows.getD i.val []).getD c.val 0 : ℕ) : ZMod (q κ))
  have hrows_enc := encodeNatRows_eq_encMatrix rows P hlen hrows fun _ _ => rfl
  have hrows_dec : decodeZModRows (q κ) (encMatrix (N κ * m κ) (n κ + 1) (q κ) P) = rows := by
    rw [decodeZModRows_encMatrix]
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    have hi' : i < rows.length := hlen.symm ▸ (by simpa using hi)
    obtain ⟨hrl, hrlt⟩ := hrows rows[i] (List.getElem_mem hi')
    simp only [List.getElem_ofFn, P]
    refine List.ext_getElem (by simp [hrl]) fun c hc _ => ?_
    have hc' : c < rows[i].length := hrl.symm ▸ (by simpa using hc)
    simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hc',
      ZMod.val_natCast_of_lt (hrlt _ (List.getElem_mem hc'))]
  set raw := packTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) (rowsToSamples rows)
  have hunp : samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) raw) = rows :=
    samplesToRows_unpack_pack_rowsToSamples hlen hrows
  rw [ZeroCoinBoolCircuit.evalPMF, hrows_enc,
    heval κ (fun bs => bs.headD false) headD_ofList_one raw (length_packTorusSamplesFixed ..)
      (fun _ _ _ hblk => ampTrialRowsPre_bounds hlen hrows (hunp ▸ hblk)),
    eval_amplifyDistinguisherWord_eq_piFin κ D P]
  simp only [hrows_dec, hunp, postProc, List.headD_cons]

private noncomputable def searchTrialRowsPre (n m q N width : ℕ)
    (rows : List (List ℕ)) (k : ℕ) : ProbComp (List (List ℕ)) :=
  if k < N then do
    let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
    return unflattenRows m (n + 1) flat
  else do
    let idx := k - N
    let jg := idx / N
    let j := jg / q
    let g := jg % q
    let block := (rows.drop (idx * m)).take m
    let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
    let r ← OracleComp.replicate m (ProbComp.sampleModNat width q)
    return shiftRerandomizeRows n m q j g block s' r

private theorem searchTrialRowsPre_bounds {n m q N width : ℕ} [NeZero q]
    (rows : List (List ℕ)) (k : ℕ) {blk : List (List ℕ)}
    (hblk : blk ∈ (ProbComp.eval (searchTrialRowsPre n m q N width rows k)).support) :
    blk.length = m ∧ ∀ r ∈ blk, r.length = n + 1 ∧ ∀ x ∈ r, x < q := by
  unfold searchTrialRowsPre at hblk
  split_ifs at hblk
  · exact unflattenRows_sampleModNat_bounds hblk
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hblk
    obtain ⟨_, _, _, _, rfl⟩ := hblk
    refine ⟨by simp [shiftRerandomizeRows], fun row hrow => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact Nat.mod_lt _ (NeZero.pos q)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
      split_ifs <;> exact Nat.mod_lt _ (NeZero.pos q)

private theorem isPPTOn_searchTrialRowsPre {n m q N width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn encTrialInput encNatRows
      (fun x => searchTrialRowsPre (n x.1) (m x.1) (q x.1) (N x.1) (width x.1)
        (samplesToRows (unpackTorusSamplesFixed (n x.1) (q x.1) 0
          (searchSamples (n x.1) (q x.1) (N x.1) (m x.1)) x.2.2)) x.2.1) := by
  have hq_bin := unary_to_binary.comp' hq
  have hκ := fst encUnary (encProd encUnary encBits)
  have hk := (fst encUnary encBits).comp (snd encUnary (encProd encUnary encBits))
  refine IsPPTOn.ite (unary_lt' hk (hN.comp hκ)) (isPPTOn_uniformRowsPre hn hm hq_bin hwidth) ?_
  have hs1 := fst encTrialInput (encList encNat)
  have hra := hs1.comp (fst (encProd encTrialInput (encList encNat)) (encList encNat))
  have hκr := hκ.comp hra
  have hidx := unary_sub' hk (hN.comp hκ)
  have hjg := (unary_div' hidx (hN.comp hκ)).comp hra
  exact ((isPPTOn_sampleModNat (hwidth.comp hκ) (hq_bin.comp hκ)).replicate (hn.comp hκ)).bind_with
    (((isPPTOn_sampleModNat (hwidth.comp (hκ.comp hs1)) (hq_bin.comp (hκ.comp hs1))).replicate
      (hm.comp (hκ.comp hs1))).bind_with (computableInPolyTime_shiftRerandomizeRows (hn.comp hκr)
        (hm.comp hκr) (hq_bin.comp hκr) (unary_div' hjg (hq.comp hκr))
        (unary_to_binary.comp' (unary_mod' hjg (hq.comp hκr)))
        ((computableInPolyTime_trialRowBlock hn hm hq_bin
          (computableInPolyTime_searchSamples hn hq hN hm) hidx).comp hra)
        ((snd encTrialInput (encList encNat)).comp (fst _ _)) (snd _ _)).isPPTOn)

private def searchSelectGuesses (n q N : ℕ) (res : List Bool) : List ℕ :=
  let cU := (res.take N).count true
  (List.range n).map fun j =>
    let counts := (List.range q).map fun g =>
      ((res.drop (N + (j * q + g) * N)).take N).count true
    argmaxGuess q cU counts

private def searchSlotEquiv (n q N : ℕ) :
    Fin N ⊕ (Fin n × (Fin q × Fin N)) ≃ Fin ((n * q + 1) * N) :=
  ((Equiv.refl (Fin N)).sumCongr
    ((Equiv.prodAssoc (Fin n) (Fin q) (Fin N)).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl (Fin N))).trans finProdFinEquiv))).trans
    (finSumFinEquiv.trans (finCongr (by rw [Nat.add_one_mul, Nat.add_comm])))

private theorem searchSlotEquiv_inr_val (n q N : ℕ) (j : Fin n) (g : Fin q) (t : Fin N) :
    (searchSlotEquiv n q N (Sum.inr (j, g, t))).val = N + ((j.val * q + g.val) * N + t.val) := by
  simp only [searchSlotEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd, finProdFinEquiv]
  dsimp only [Equiv.coe_fn_mk]
  ring

private theorem searchSelectGuesses_of_slotEquiv {n q N : ℕ}
    (xU : Fin N → Bool) (Xc : Fin n → Fin q → Fin N → Bool) :
    searchSelectGuesses n q N (List.ofFn ((Equiv.piCongrLeft (fun _ => Bool)
        (searchSlotEquiv n q N))
        (Sum.elim xU (Function.uncurry fun j => Function.uncurry (Xc j))))) =
      List.ofFn fun j : Fin n =>
        argmaxGuess q (trueCount xU) (List.ofFn fun g : Fin q => trueCount (Xc j g)) := by
  rw [searchSelectGuesses,
    take_ofFn_piCongrLeft_inl (Nat.le_mul_of_pos_left N (Nat.succ_pos _)) (searchSlotEquiv n q N)
      (fun i => by simp [searchSlotEquiv]) xU _, list_count_ofFn_true]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjn : j < n := by simpa using hj
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  refine congrArg _ (List.ext_getElem (by simp) fun g hg _ => ?_)
  have hgq : g < q := by simpa using hg
  have hbd : N + (j * q + g) * N + N ≤ (n * q + 1) * N := by
    have : j * q + g + 1 ≤ n * q := by nlinarith
    nlinarith
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [take_drop_ofFn_of_eq hbd _ (Xc ⟨j, hjn⟩ ⟨g, hgq⟩) fun t => by
      rw [show (⟨N + (j * q + g) * N + t.val, by have := t.isLt; omega⟩ : Fin ((n * q + 1) * N)) =
          searchSlotEquiv n q N (Sum.inr (⟨j, hjn⟩, ⟨g, hgq⟩, t)) from
          Fin.ext (by rw [searchSlotEquiv_inr_val]; dsimp; omega), Equiv.piCongrLeft_apply_apply]
      rfl, list_count_ofFn_true]

private theorem piFin_searchSlot_eq {n q N : ℕ} (stepL : ℕ → PMF Bool) :
    (PMF.piFin fun k : Fin ((n * q + 1) * N) => stepL k.val) =
      (PMF.pi fun t : Fin N => stepL t.val).bind fun xU =>
        (PMF.pi fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
          stepL (N + ((j.val * q + g.val) * N + t.val))).map fun Xc =>
            (Equiv.piCongrLeft (fun _ => Bool) (searchSlotEquiv n q N))
              (Sum.elim xU (Function.uncurry fun j => Function.uncurry (Xc j))) := by
  rw [piFin_split_equiv (searchSlotEquiv n q N) (fun k => stepL k.val)]
  refine congrArg₂ PMF.bind (congrArg PMF.pi (funext fun t => by simp [searchSlotEquiv]))
    (funext fun xU => (congrArg (PMF.map _) ?_).trans (PMF.map_comp _ _ _))
  ext f
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j g t => f (j, g, t))
    (fun _ _ hne => by
      rw [ite_eq_right fun h => hne (funext fun j => funext fun g => funext fun t =>
        (congrFun h (j, g, t)).symm)]) (fun h => (h (Finset.mem_univ _)).elim),
    ite_eq_left (funext fun ⟨_, _, _⟩ => rfl)]
  simp only [PMF.pi_apply, ← Fintype.prod_prod_type']
  exact Finset.prod_congr rfl fun ⟨j, g, t⟩ _ => by rw [searchSlotEquiv_inr_val]

private theorem eval_reduceSearchToDecisionWord_eq_piFin {n m q N width : ℕ}
    (κ : ℕ) (D : ℕ → List Bool → ProbComp Bool)
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q)) :
    let rows := decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)
    ProbComp.eval (reduceSearchToDecisionWord κ n m q N width D
        (encMatrix (searchSamples n q N m) (n + 1) q P)) =
      (PMF.piFin fun k : Fin ((n * q + 1) * N) =>
        (ProbComp.eval (searchTrialRowsPre n m q N width rows k.val)).bind fun blk =>
          ProbComp.eval (D κ (encodeNatRows blk))).map fun v =>
        encList encIntBin ((searchSelectGuesses n q N (List.ofFn v)).map Int.ofNat) := by
  intro rows
  let stepL (k : ℕ) : PMF Bool :=
    (ProbComp.eval (searchTrialRowsPre n m q N width rows k)).bind fun blk =>
      ProbComp.eval (D κ (encodeNatRows blk))
  rw [piFin_searchSlot_eq stepL, PMF.map_bind, reduceSearchToDecisionWord_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_countTrue, PMF.bind_map]
  have hdm {a b k : ℕ} (hb : b < k) : (a * k + b) / k = a ∧ (a * k + b) % k = b :=
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero],
     by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hC (j : Fin n) (g : Fin q) (t : Fin N) :
      stepL (N + ((j.val * q + g.val) * N + t.val)) = ProbComp.eval (do
        let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
        let r ← OracleComp.replicate m (ProbComp.sampleModNat width q)
        D κ (encodeNatRows (shiftRerandomizeRows n m q j.val g.val
          (((decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)).drop
            (((j.val * q + g.val) * N + t.val) * m)).take m) s' r))) := by
    simp [stepL, rows, searchTrialRowsPre, Nat.not_lt.mpr (Nat.le_add_right N _),
      (hdm t.isLt).1, (hdm g.isLt).1, (hdm g.isLt).2, Function.comp_def]
  simp_rw [show ∀ t : Fin N, stepL t.val = ProbComp.eval (uniformTrialWord κ m n q width D) from
    fun t => by simp [stepL, searchTrialRowsPre, uniformTrialWord, t.isLt, Function.comp_def]]
  refine congrArg _ (funext fun xU => ?_)
  change (ProbComp.eval ((List.range n).mapM _)).bind _ = _
  rw [ProbComp.eval_mapM_range_map n (fun j : Fin n => PMF.pi fun g : Fin q =>
      PMF.pi fun t : Fin N => stepL (N + ((j.val * q + g.val) * N + t.val))) _
      (fun _ Xjg => argmaxGuess q (∑ i : Fin N, (xU i).toNat)
        (List.ofFn fun g : Fin q => trueCount (Xjg g))) fun j => by
    rw [ProbComp.eval_bind, ProbComp.eval_mapM_range_map q _ _ (fun _ => trueCount) fun g => by
      rw [ProbComp.eval_bind, ProbComp.eval_mapM_range, Probability.PMF.piFin_eq_pi, PMF.bind_map]
      simp only [ProbComp.eval_pure, PMF.map, Function.comp_def]
      simp_rw [← hC j g]
      exact congrArg (PMF.bind _) (funext fun x => congrArg PMF.pure (list_count_ofFn_true x)),
      PMF.bind_map]
    rfl, PMF.bind_map, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun Xc => by
    simp only [Function.comp_apply, searchSelectGuesses_of_slotEquiv xU Xc, sum_toNat_eq_trueCount])

private theorem decodeSecretFixed_ofList_bitString_of_le {n q m : ℕ}
    (hm : lweSecretBitLen n q ≤ m) (bs : List Bool) :
    decodeSecretFixed n q (List.ofFn (BitString.ofList m bs)) = decodeSecretFixed n q bs := by
  unfold decodeSecretFixed BitString.unpackFixedWidth BitString.listRows
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hiw : i * lweModBits q + lweModBits q ≤ m :=
    ((Nat.succ_mul i (lweModBits q)).symm ▸ Nat.mul_le_mul_right _ (List.mem_range.mp hi)).trans hm
  refine List.ext_getElem (by simp) fun b hb _ => ?_
  have hbw : b < lweModBits q := by simpa using hb
  rw [BitString.getElem_listRow hbw, BitString.getElem_listRow hbw,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  rfl

private theorem computableInPolyTime_searchSelectGuesses {n q N : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => searchSelectGuesses (n p.1) (q p.1) (N p.1) p.2)
      encTrialResults (encList encUnary) := by
  have hκ := fst encUnary (encList encBool)
  have hA1 := fst encTrialResults encUnary
  have hG1 := fst (encProd encTrialResults encUnary) encUnary
  have hκG := hκ.comp (hA1.comp hG1)
  have hcnt := countWithInput (listTakeWithInput (listDropWithInput
    ((snd encUnary (encList encBool)).comp (hA1.comp hG1)) (unary_add' (hN.comp hκG)
      (unary_mul' (unary_add' (unary_mul' ((snd encTrialResults encUnary).comp hG1)
        (hq.comp hκG)) (snd _ _)) (hN.comp hκG)))) (hN.comp hκG)) (const true)
  exact mapWithInput (unary_range' (hn.comp hκ)) (computableInPolyTime_argmaxGuess
    (hq.comp (hκ.comp hA1))
    ((countWithInput (listTakeWithInput (snd _ _) (hN.comp hκ)) (const true)).comp hA1)
    (mapWithInput (f := fun (p : (ℕ × List Bool) × ℕ) (g : ℕ) =>
      ((p.1.2.drop (N p.1.1 + (p.2 * q p.1.1 + g) * N p.1.1)).take (N p.1.1)).count true)
      (unary_range' (hq.comp (hκ.comp hA1))) (hcnt.of_enc_eq fun _ => rfl)))

private theorem samplesToRows_unpack_of_matrix {n q M : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin M) (Fin (n + 1)) (ZMod q)) :
    samplesToRows (unpackTorusSamplesFixed n q 0 M
        (packTorusSamplesFixed n q 0 M
          (List.ofFn fun i => lweSampleToList (fun c => P i c.succ, P i 0)))) =
      decodeZModRows q (encMatrix M (n + 1) q P) := by
  have hsamps : (List.ofFn fun i => lweSampleToList (fun c => P i c.succ, P i 0)) =
      rowsToSamples (decodeZModRows q (encMatrix M (n + 1) q P)) := by
    rw [decodeZModRows_encMatrix, rowsToSamples, List.map_ofFn]
    refine List.ext_getElem (by simp) fun i _ _ => Prod.ext
      (List.ext_getElem (by simp [lweSampleToList]) fun _ _ _ => by simp [lweSampleToList])
      (by simp [lweSampleToList])
  rw [hsamps]
  refine samplesToRows_unpack_pack_rowsToSamples (by rw [decodeZModRows_encMatrix]; simp)
    fun r hr => ?_
  rw [decodeZModRows_encMatrix] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact ⟨by simp, fun x hx => by obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx; exact ZMod.val_lt _⟩

private theorem decodeSecretFixed_packSecretFixed_of_encList_eq {n q : ℕ} [Fact (Nat.Prime q)]
    {gs : List ℕ} {s : Fin n → ZMod q}
    (hwin : encList encIntBin (gs.map Int.ofNat) = encZModVec n q s) (j : Fin n) :
    ((decodeSecretFixed n q (packSecretFixed n q (gs.map Int.ofNat))).getD j.val 0 : ZMod q) =
      s j := by
  rw [decodeSecretFixed_packSecretFixed_zmod (Nat.Prime.pos Fact.out)]
  have hzs : encZModVec n q s = encList encIntBin (List.ofFn fun i : Fin n => ((s i).val : ℤ)) := by
    dsimp only [encZModVec, Function.Embedding.coeFn_mk]
    rw [encList_eq_encList_bits_map, encList_eq_encList_bits_map (enc := encIntBin),
      List.map_ofFn, List.map_ofFn]
    exact congrArg (encList encBits) (congrArg List.ofFn (funext fun i => by
      simp only [encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val]
      rfl))
  rw [(encList encIntBin).injective (hwin.trans hzs)]
  simp [j.isLt]

/-- Lift `reduceSearchToDecisionWord` over any `ZeroCoinBoolCircuit` distinguisher `O` (matching a
`ProbComp Bool` distinguisher `D`) to a zero-coin `QuantumLWESolverCircuit` whose coordinate-wise
secret recovery probability dominates that of `reduceSearchToDecisionWord`. -/
theorem exists_quantumLWESolverCircuit_reduceSearchToDecision {n m q N width : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {D : ℕ → List Bool → ProbComp Bool}
    (hOD : ∀ (κ : ℕ) (rows : List (List ℕ)),
      rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
      O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
        ProbComp.eval (D κ (encodeNatRows rows))) :
    ∃ O_s : QuantumLWESolverCircuit encUnary n q (fun _ => 0)
        (fun κ => searchSamples (n κ) (q κ) (N κ) (m κ)),
      (∀ κ, O_s.coinLen κ = 0) ∧
      ∀ (κ : ℕ) (P : Matrix (Fin (searchSamples (n κ) (q κ) (N κ) (m κ)))
          (Fin (n κ + 1)) (ZMod (q κ))) (s : Fin (n κ) → ZMod (q κ)),
        ((ProbComp.eval (reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) D
            (encMatrix (searchSamples (n κ) (q κ) (N κ) (m κ)) (n κ + 1) (q κ) P))).map
              fun w => decide (w = encZModVec (n κ) (q κ) s)) true ≤
          ((O_s.evalPMF κ (List.ofFn fun i =>
              lweSampleToList (fun c => P i c.succ, P i 0))).map
            fun raw => decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true := by
  have hq_bin := unary_to_binary.comp' hq
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hin_le, hout_le, hwf, heval⟩ :=
    exists_hadamardTrialCircuit (trialPre := fun κ raw k =>
      searchTrialRowsPre (n κ) (m κ) (q κ) (N κ) (width κ)
        (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0
          (searchSamples (n κ) (q κ) (N κ) (m κ)) raw)) k)
      (postProc := fun κ res =>
        packSecretFixed (n κ) (q κ) ((searchSelectGuesses (n κ) (q κ) (N κ) res).map Int.ofNat))
      hn hm hq_bin (computableInPolyTime_searchSamples hn hq hN hm)
      (unary_mul' (unary_add' (unary_mul' hn hq) (const 1)) hN)
      (computableInPolyTime_lweSecretBitLen hn hq_bin) O hOD
      (isPPTOn_searchTrialRowsPre hn hm hq hN hwidth)
      (computableInPolyTime_packSecretFixed (hn.comp (fst _ _)) (hq_bin.comp (fst _ _))
        (mapWithInput (computableInPolyTime_searchSelectGuesses hn hq hN)
          (intBin_natCast_unary.comp (snd _ _))))
  refine ⟨⟨fun _ => 0, fun p => wU p.1, fun p => outOff p.1, fun p => gU p.1, const 0,
      hwU.comp (fst _ _), houtOff.comp (fst _ _), hgU.comp (fst _ _),
      fun κ _ => hin_le κ, fun κ _ => hout_le κ, fun p => hwf p.1⟩, fun _ => rfl, fun κ P s => ?_⟩
  simp only [QuantumLWESolverCircuit.evalPMF, BitString.uniformList_zero, PMF.pure_bind, measureOut]
  rw [← Circuit.measure, heval κ (decodeSecretFixed (n κ) (q κ))
    (decodeSecretFixed_ofList_bitString_of_le le_rfl) _ (length_packTorusSamplesFixed ..)
    (fun k _ _ hblk => searchTrialRowsPre_bounds _ k hblk),
    samplesToRows_unpack_of_matrix P, eval_reduceSearchToDecisionWord_eq_piFin κ D P,
    PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun v => ?_
  by_cases hwin : encList encIntBin ((searchSelectGuesses (n κ) (q κ) (N κ) (List.ofFn v)).map
      Int.ofNat) = encZModVec (n κ) (q κ) s
  · dsimp only [Function.comp_apply]
    rw [ite_eq_left (decide_eq_true hwin).symm,
      ite_eq_left (decide_eq_true (decodeSecretFixed_packSecretFixed_of_encList_eq hwin)).symm]
  · simp [hwin]

/-! ### 4. Compiling Zero-Coin `QuantumLWESolverCircuit` to `UniformCircuitFamily` -/

private theorem decodeSecretFixed_drop_glue_blockEmb {n q w₁ w₂ off : ℕ}
    (hle : w₁ ≤ w₂) (hout : off + lweSecretBitLen n q ≤ w₁) (z : Fin w₁ → Bool)
    (x : Fin w₂ → Bool) :
    decodeSecretFixed n q ((List.ofFn (glue (blockEmb 0 (by omega : 0 + w₁ ≤ w₂)) z x)).drop off) =
      decodeSecretFixed n q ((List.ofFn z).drop off) := by
  rw [← decodeSecretFixed_take, ← decodeSecretFixed_take _ _ ((List.ofFn z).drop off)]
  congr 1
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  have hj' : j < lweSecretBitLen n q := by simp at hj; omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, glue_blockEmb_apply]
  rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩]
  exact congrArg z (Fin.ext (Nat.sub_zero _))

private theorem decodeSecretFixed_classicalRun_prefixSwapCodes {n q ℓ outOff W : ℕ}
    (hsec : lweSecretBitLen n q ≤ ℓ) (hinit : ℓ ≤ outOff) (hout : outOff + ℓ ≤ W)
    (y : Fin W → Bool) :
    decodeSecretFixed n q (List.ofFn (classicalRun (prefixSwapCodes outOff ℓ) y)) =
      decodeSecretFixed n q ((List.ofFn y).drop outOff) := by
  rw [← decodeSecretFixed_take, ← decodeSecretFixed_take _ _ ((List.ofFn y).drop outOff)]
  congr 1
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  have hj' : j < lweSecretBitLen n q := by simp at hj; omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rw [← readBit_of_lt (classicalRun (prefixSwapCodes outOff ℓ) y) (by omega),
    readBit_classicalRun_prefixSwapCodes hinit hout y (by omega), readBit_of_lt y (by omega)]

private theorem length_torusLWEInputWord_bounds (κ n q g m : ℕ) (samples : List (List ℕ × ℕ)) :
    (torusLWEInputWord κ n q g m samples).length = torusLWEInputLen κ n q g m ∧
      κ < (torusLWEInputWord κ n q g m samples).length ∧
      lweSecretBitLen n q ≤ (torusLWEInputWord κ n q g m samples).length := by
  have hlen : (torusLWEInputWord κ n q g m samples).length = torusLWEInputLen κ n q g m := by
    simp only [torusLWEInputWord, torusLWEInputLen, torusLWEPayload, torusLWEPayloadLen,
      encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
      List.length_replicate, length_packTorusSamplesFixed]
    omega
  refine ⟨hlen, ?_, hlen ▸ lweSecretBitLen_le_torusLWEInputLen κ n q g m⟩
  rw [hlen, torusLWEInputLen]
  omega

private def zeroCoinUnrollPrep (n q M : ℕ → ℕ) (ℓ k : ℕ) (bs : List Bool) : List Bool :=
  let q' := (Decoder.pair Decoder.unary Decoder.bits).decode (bs.take ℓ)
  if q'.1 == k then q'.2.take (torusSamplesBitLen (n k) (q k) 0 (M k)) else []

private def zeroCoinUnrollPost {n q M : ℕ → ℕ}
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) (ℓ : ℕ) (bs : List Bool) :
    List Bool :=
  let k := ((Decoder.pair Decoder.unary Decoder.bits).decode (bs.take ℓ)).1
  (bs.drop (deferredRoundOffset ℓ (fun j => O.width (j, []) + ℓ) k + O.outOff (k, []))).take
    (lweSecretBitLen (n k) (q k))

private theorem computableInPolyTime_zeroCoinUnroll_prepPost {n q M : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hM : ComputableInPolyTime M encUnary encUnary)
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) :
    ComputableInPolyTime (fun p : ℕ × ℕ => O.width (p.2, []) + p.1)
      (encProd encUnary encUnary) encUnary ∧
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => zeroCoinUnrollPrep n q M p.1.1 p.1.2 p.2)
      encRoundPrepInput encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => zeroCoinUnrollPost O p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hdec := (Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime
  have hrW : ComputableInPolyTime (fun p : ℕ × ℕ => O.width (p.2, []) + p.1)
      (encProd encUnary encUnary) encUnary :=
    unary_add' (O.hwidth.comp ((snd encUnary encUnary).prod (const []))) (fst encUnary encUnary)
  refine ⟨hrW, ?_, ?_⟩
  · have hℓ := (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hk := (snd encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hp := hdec.comp (bitsTakeWithInput (snd _ _) hℓ)
    exact ite' (unary_beq ((fst encUnary encBits).comp hp) hk)
      (bitsTakeWithInput ((snd encUnary encBits).comp hp)
        (computableInPolyTime_torusSamplesBitLen (hn.comp hk) (hq.comp hk) (const 0) (hM.comp hk)))
      (const [])
  · have hℓ := fst encUnary encBits
    have hk := (fst encUnary encBits).comp (hdec.comp (bitsTakeWithInput (snd encUnary encBits) hℓ))
    have hoff := computableInPolyTime_deferredRoundOffset
      (rW := fun (p : ℕ × List Bool) k => O.width (k, []) + p.1) hℓ
      ((hrW.comp ((hℓ.comp (fst _ _)).prod (snd _ _))).of_enc_eq fun _ => rfl) hk
    exact bitsTakeWithInput (bitsDropWithInput (snd encUnary encBits)
        (unary_add' hoff (O.houtOff.comp (hk.prod (const [])))))
      (computableInPolyTime_lweSecretBitLen (hn.comp hk) (hq.comp hk))

private theorem zeroCoinUnroll_piFin_eval_eq_evalPMF {n q M : ℕ → ℕ}
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) (h0 : ∀ κ, O.coinLen κ = 0)
    (κ ℓ : ℕ) (hκ_lt : κ < ℓ) (hsec_le : lweSecretBitLen (n κ) (q κ) ≤ ℓ)
    (samples : List (List ℕ × ℕ)) :
    (PMF.piFin fun k : Fin ℓ =>
        (Circuit.measure (Circuit.ofCodes (O.width (k.val, []) + ℓ) (O.gates (k.val, [])))
            (inputState (O.width (k.val, []) + ℓ)
              (if κ == k.val then packTorusSamplesFixed (n κ) (q κ) 0 (M κ) samples else []))).map
          fun y => BitString.ofList ℓ ((List.ofFn y).drop (O.outOff (k.val, [])))).map
        (fun v => decodeSecretFixed (n κ) (q κ)
          (List.ofFn ((List.ofFn v).getD κ (fun _ => false)))) =
      O.evalPMF κ samples := by
  rw [Probability.PMF.piFin_eq_pi,
    show (fun v : Fin ℓ → BitString ℓ => decodeSecretFixed (n κ) (q κ)
        (List.ofFn ((List.ofFn v).getD κ (fun _ => false)))) =
      (fun b => decodeSecretFixed (n κ) (q κ) (List.ofFn b)) ∘ fun v => v ⟨κ, hκ_lt⟩ from
      funext fun v => by simp [hκ_lt],
    ← PMF.map_comp, Probability.PMF.pi_map_eval, PMF.map_comp]
  simp only [beq_self_eq_true, ↓reduceIte, QuantumLWESolverCircuit.evalPMF, h0 κ,
    BitString.uniformList_zero, PMF.pure_bind, measureOut]
  rw [← Circuit.measure,
    measure_ofCodes_of_width_le (Nat.le_add_right (O.width (κ, [])) ℓ) (O.hwellFormed (κ, [])),
    PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun z => by
    simp only [Function.comp_apply, decodeSecretFixed_ofList_bitString_of_le hsec_le]
    exact decodeSecretFixed_drop_glue_blockEmb (Nat.le_add_right _ ℓ) (O.hout_le κ []) z _)

/-- Compile any zero-coin `QuantumLWESolverCircuit` (at depth `g = 0`) into a fixed-width
`UniformCircuitFamily` with identical `quantumTorusLWESolverPMF` output law on every
`(κ, samples)`. -/
theorem exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver {n q M : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hM : ComputableInPolyTime M encUnary encUnary)
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) (h0 : ∀ κ, O.coinLen κ = 0) :
    ∃ F : UniformCircuitFamily,
      ∀ (κ : ℕ) (samples : List (List ℕ × ℕ)),
        quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (M κ) samples = O.evalPMF κ samples := by
  obtain ⟨hrW, hprepFn, hpostFn⟩ := computableInPolyTime_zeroCoinUnroll_prepPost hn hq hM O
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hinit_out, hout_le, hwf, heval⟩ :=
    exists_deferredRoundsPostCircuit_hadamard_eval (initLen := id) (coinLen := fun _ => 0)
      (K := id) (outLen := fun ℓ => ℓ + 1) (rW := fun ℓ k => O.width (k, []) + ℓ)
      (rOrc := fun _ k => O.gates (k, [])) id' (const 0) id' hrW
      (O.hgates.comp ((snd encUnary encUnary).prod (const []))) (unary_add' id' (const 1))
      hprepFn hpostFn (fun ℓ k _ g hg => (O.hwellFormed (k, []) g hg).mono (Nat.le_add_right _ ℓ))
  have hle_out (ℓ : ℕ) : ℓ ≤ outOff ℓ := by simpa only [id, Nat.add_zero] using hinit_out ℓ
  have hout_w (ℓ : ℕ) : outOff ℓ + ℓ ≤ wU ℓ :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_succ ℓ) _) (hout_le ℓ)
  have hclsSwap (ℓ : ℕ) : IsClassical (wU ℓ) (prefixSwapCodes (outOff ℓ) ℓ) :=
    isClassical_prefixSwapCodes (hle_out ℓ) (hout_w ℓ)
  refine ⟨⟨wU, fun ℓ => gU ℓ ++ prefixSwapCodes (outOff ℓ) ℓ, hwU,
      (listAppend encGateCode).comp (hgU.prod (computableInPolyTime_prefixSwapCodes houtOff id')),
      fun ℓ => (hle_out ℓ).trans (Nat.le_of_add_right_le (hout_w ℓ)),
      fun ℓ => lt_of_lt_of_le (Nat.succ_pos _) ((Nat.le_add_left _ _).trans (hout_le ℓ)),
      fun ℓ g hg => (List.mem_append.mp hg).elim (hwf ℓ g) (fun h => (hclsSwap ℓ g h).2)⟩,
    fun κ samples => ?_⟩
  set word := torusLWEInputWord κ (n κ) (q κ) 0 (M κ) samples
  set ℓ := word.length
  obtain ⟨_, (hκ_lt : κ < ℓ), (hsec_le : lweSecretBitLen (n κ) (q κ) ≤ ℓ)⟩ :=
    length_torusLWEInputWord_bounds κ (n κ) (q κ) 0 (M κ) samples
  have hdec_word := (Decoder.pair Decoder.unary Decoder.bits).decode_enc
    (κ, torusLWEPayload (n κ) (q κ) 0 (M κ) samples)
  have hstep := heval ℓ ℓ (fun k => O.outOff (k, [])) (BitString.ofList ℓ)
    (decodeSecretFixed (n κ) (q κ))
    (fun bs => funext fun j => by
      simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt])
    (decodeSecretFixed_ofList_bitString_of_le (by omega))
    (fun k _ => Nat.add_le_add_right (Nat.le_of_add_right_le (O.hout_le k [])) ℓ) word rfl
    (fun _ k => if κ == k then packTorusSamplesFixed (n κ) (q κ) 0 (M κ) samples else [])
    (fun _ hc k _ bs htake => by
      simp only [List.eq_nil_of_length_eq_zero hc, List.append_nil, Nat.add_zero, id] at htake
      simp only [zeroCoinUnrollPrep, htake, word, torusLWEInputWord, hdec_word]
      split_ifs with hκk
      · obtain rfl : κ = k := beq_iff_eq.mp hκk
        simp only [torusLWEPayload, List.take_left' (length_packTorusSamplesFixed ..)]
        rfl
      · rfl)
    (fun _ resps => decodeSecretFixed (n κ) (q κ) (List.ofFn (resps.getD κ (fun _ => false))))
    (fun _ hc bs htake => by
      simp only [List.eq_nil_of_length_eq_zero hc, List.append_nil, Nat.add_zero, id] at htake
      simp only [zeroCoinUnrollPost, htake, word, torusLWEInputWord, hdec_word, id,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hκ_lt,
        Option.map_some, Option.getD_some, Nat.add_zero, decodeSecretFixed_take,
        decodeSecretFixed_ofList_bitString_of_le hsec_le])
  change (Circuit.measure (Circuit.ofCodes (wU ℓ) (gU ℓ ++ prefixSwapCodes (outOff ℓ) ℓ))
      (inputState (wU ℓ) word)).map (fun y => decodeSecretFixed (n κ) (q κ) (List.ofFn y)) = _
  rw [measure_run_append_classical _ _ (hclsSwap ℓ), PMF.map_comp,
    show ((fun y => decodeSecretFixed (n κ) (q κ) (List.ofFn y)) ∘
        classicalRun (prefixSwapCodes (outOff ℓ) ℓ)) =
      fun y => decodeSecretFixed (n κ) (q κ) ((List.ofFn y).drop (outOff ℓ)) from
      funext (decodeSecretFixed_classicalRun_prefixSwapCodes hsec_le (hle_out ℓ) (hout_w ℓ)),
    hstep, BitString.uniformList_zero, PMF.pure_bind, foldlM_append_eq_map_piFin, PMF.map_comp]
  exact zeroCoinUnroll_piFin_eval_eq_evalPMF O h0 κ ℓ hκ_lt hsec_le samples

end Cslib.Crypto.PrimeLWE
