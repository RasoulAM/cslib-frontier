/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.DecryptionCircuit
public import CslibFrontier.Crypto.Primitives.Garbling.Efficient

import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Secret-independent BHR12 decryption circuit for prime-modulus GSW

Compiles `PrimeGSW.DecryptionCircuit.circuit kF pF` with a hardwired `PrimeGSW` secret key
`skFhe` into a valid Bellare-Hoang-Rogaway [BellareHoangRogaway2012] conventional Boolean circuit
(`decValidCircuit kF pF skFhe : Garbling.ValidCircuit`) whose topology
`phiTopo.phi (decValidCircuit kF pF skFhe)` is literally `decValidTopo kF pF`, completely
independent of `skFhe`.

Every gate of `PrimeGSW.DecryptionCircuit.circuit kF pF` (constant, unary negation, or binary
AND/OR, including gates that duplicate an input wire) is lowered into a valid BHR12 binary gate
with strictly ordered 1-indexed input wires `1 ≤ A(g) < B(g) < g` and disjoint single output wire
`n + q`, preceded by `secretWidth kF pF` constant gates holding the bits of `skFhe`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.GKP13.decInLen`: BHR12 input width `max 2 (ciphertextWidth kF pF)`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.decValidTopo`: secret-independent BHR12 valid topology of
  `PrimeGSW.DecryptionCircuit.circuit kF pF`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.decValidCircuit`: BHR12 valid conventional decryption circuit
  with hardwired secret key `skFhe`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.decValidShape`: exact shape sum `n + m + q` of
  `decValidCircuit kF pF skFhe`, independent of `skFhe`.

## Main results

* `Cslib.Crypto.Obfuscation.FE.GKP13.decInLen_eq_of_two_le`: `decInLen kF pF =
  ciphertextWidth kF pF` whenever `2 ≤ pF`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.phiTopo_decValidCircuit`: exact secret-independence of the
  garbled topology (`phiTopo.phi (decValidCircuit kF pF skFhe) = decValidTopo kF pF`).
* `Cslib.Crypto.Obfuscation.FE.GKP13.evalCirc_decValidCircuit`: exact agreement of `evalCirc` with
  `[PrimeGSW.decryptSerialized kF pF skFhe ct]`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.decValidCircuit_shape_eq`,
  `.polynomiallyBounded_decValidShape`: shape identity and polynomial bound for
  `Garbling.eventually_circuitIndistinguishableAt_pointPermute_ggm`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.computableInPolyTime_decValidCircuit`,
  `.computableInPolyTime_decValidTopo`: uniform polynomial-time synthesis into `encValidCircuit`
  and `encValidTopo`.

## References

* [M. Bellare, V. T. Hoang, and P. Rogaway, *Foundations of Garbled
  Circuits*][BellareHoangRogaway2012]
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013]
* S. Goldwasser, Y. T. Kalai, R. A. Popa, V. Vaikuntanathan, and N. Zeldovich, *Reusable Garbled
  Circuits and Succinct Functional Encryption*, STOC 2013 (background; exact section locators are
  not audited here).
* Builds natively on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, `origin/main` commit `9071a64f565b03f04deb386b57b032f3fafc6500`):
  `CslibFrontier/Crypto/Computational/Homomorphic/PrimeGSW/DecryptionCircuit.lean` and
  `CslibFrontier/Crypto/Primitives/Garbling/Efficient.lean` (Samuel Schlesinger), and
  `CslibFrontier/Crypto/Primitives/Garbling/CircuitInverters.lean` (Karn Seth).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.GKP13

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.Crypto.Homomorphic PrimeGSW Cslib.Crypto.Garbling
open Turing.MultiTapeTM ComputableInPolyTime

local notation "Code" => List (Op × List ℕ) × List ℕ

/-- Input width of the BHR12 conventional decryption circuit (`max 2 (ciphertextWidth kF pF)`). -/
@[expose] def decInLen (kF pF : ℕ) : ℕ :=
  max 2 (ciphertextWidth kF pF)

/-- When `2 ≤ pF`, `ciphertextWidth kF pF ≥ 4`, so `decInLen kF pF = ciphertextWidth kF pF`. -/
theorem decInLen_eq_of_two_le {kF pF : ℕ} (hp : 2 ≤ pF) :
    decInLen kF pF = ciphertextWidth kF pF := by
  have h2 := two_le_bitWidth hp
  have hrow : 2 ≤ rows kF pF := by
    unfold rows
    nlinarith
  have h4 : 2 ≤ ciphertextWidth kF pF := by
    unfold ciphertextWidth
    nlinarith
  exact max_eq_right h4

private def mapDecWire (n sW cW w : ℕ) : ℕ :=
  if w < sW then n + 1 + w
  else if w < sW + cW then 1 + (w - sW)
  else n + 1 + sW + (w - (sW + cW))

private theorem mapDecWire_bounds {n sW cW g w : ℕ} (hcW : cW ≤ n) (hw : w < sW + cW + g) :
    1 ≤ mapDecWire n sW cW w ∧ mapDecWire n sW cW w < n + 1 + (sW + g) := by
  unfold mapDecWire
  split_ifs <;> omega

private def pairUnaryWire (u : ℕ) : ℕ × ℕ :=
  if u = 1 then (1, 2) else (1, u)

private def pairBinaryWires (u v : ℕ) : ℕ × ℕ :=
  if u < v then (u, v) else if v < u then (v, u) else pairUnaryWire u

private theorem pairUnaryWire_valid {u lim : ℕ} (hu1 : 1 ≤ u) (hu2 : u < lim) (hlim : 2 < lim) :
    1 ≤ (pairUnaryWire u).1 ∧ (pairUnaryWire u).1 < (pairUnaryWire u).2 ∧
      (pairUnaryWire u).2 < lim := by
  unfold pairUnaryWire
  split_ifs <;> omega

private theorem pairBinaryWires_valid {u v lim : ℕ} (hu1 : 1 ≤ u) (hu2 : u < lim)
    (hv1 : 1 ≤ v) (hv2 : v < lim) (hlim : 2 < lim) :
    1 ≤ (pairBinaryWires u v).1 ∧ (pairBinaryWires u v).1 < (pairBinaryWires u v).2 ∧
      (pairBinaryWires u v).2 < lim := by
  unfold pairBinaryWires
  split_ifs
  · exact ⟨hu1, ‹u < v›, hv2⟩
  · exact ⟨hv1, ‹v < u›, hu2⟩
  · exact pairUnaryWire_valid hu1 hu2 hlim

private def decLineAB (n sW cW : ℕ) (gate : Op × List ℕ) : ℕ × ℕ :=
  match gate.1 with
  | .const _ => (1, 2)
  | .not => pairUnaryWire (mapDecWire n sW cW (gate.2.getD 0 0))
  | .and | .or =>
    pairBinaryWires (mapDecWire n sW cW (gate.2.getD 0 0))
      (mapDecWire n sW cW (gate.2.getD 1 0))

private def decLineTruth (n sW cW : ℕ) (gate : Op × List ℕ) (a b : Bool) : Bool :=
  match gate.1 with
  | .const c => c
  | .not =>
    let u := mapDecWire n sW cW (gate.2.getD 0 0)
    !(if u = 1 then a else b)
  | .and =>
    let u := mapDecWire n sW cW (gate.2.getD 0 0)
    let v := mapDecWire n sW cW (gate.2.getD 1 0)
    if u < v then a && b
    else if v < u then b && a
    else
      let t := if u = 1 then a else b
      t && t
  | .or =>
    let u := mapDecWire n sW cW (gate.2.getD 0 0)
    let v := mapDecWire n sW cW (gate.2.getD 1 0)
    if u < v then a || b
    else if v < u then b || a
    else
      let t := if u = 1 then a else b
      t || t

private theorem mem_code_lines_lt {n g : ℕ} (p : Program signature n g)
    (j : Fin g) {w : ℕ} (hw : w ∈ (p.lines j).code.2) : w < n + j.val := by
  simp only [Line.code, List.mem_ofFn] at hw
  obtain ⟨a, rfl⟩ := hw
  cases h : (p.lines j).wires a with
  | input i =>
    have := i.isLt
    simp only [Wire.toNat_input]
    omega
  | gate b =>
    have : b.val < j.val := p.lt_of_lines_wires_eq_gate j a b h
    simp only [Wire.toNat_gate]
    omega

private theorem line_code_getD_wire {n g : ℕ} (line : Line signature n g)
    {k : ℕ} (hk : k < signature.Arity line.op) :
    line.code.2.getD k 0 = (line.wires ⟨k, hk⟩).toNat := by
  simp [Line.code, List.getD_eq_getElem?_getD, hk]

private def decRawTopo (kF pF : ℕ) : Topo :=
  let D := DecryptionCircuit.circuit kF pF
  let n := decInLen kF pF
  let sW := secretWidth kF pF
  let cW := ciphertextWidth kF pF
  let gCount := D.size
  let q := sW + gCount + 1
  let pairAt : Fin q → ℕ × ℕ := fun idx =>
    if h1 : idx.val < sW then (1, 2)
    else if h2 : idx.val < sW + gCount then
      decLineAB n sW cW (D.program.lines ⟨idx.val - sW, by omega⟩).code
    else
      pairUnaryWire (mapDecWire n sW cW (D.outputs 0).toNat)
  ⟨n, 1, q, fun idx => (pairAt idx).1, fun idx => (pairAt idx).2⟩

private theorem decRawTopo_line_valid (kF pF : ℕ) (g : Fin (DecryptionCircuit.circuit kF pF).size) :
    let line := (DecryptionCircuit.circuit kF pF).program.lines g
    let ab := decLineAB (decInLen kF pF) (secretWidth kF pF) (ciphertextWidth kF pF) line.code
    1 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 < decInLen kF pF + 1 + (secretWidth kF pF + g.val) := by
  dsimp only
  have hn2 : 2 ≤ decInLen kF pF := le_max_left 2 (ciphertextWidth kF pF)
  have hcWn : ciphertextWidth kF pF ≤ decInLen kF pF := le_max_right 2 (ciphertextWidth kF pF)
  have hlim : 2 < decInLen kF pF + 1 + (secretWidth kF pF + g.val) := by omega
  set line := (DecryptionCircuit.circuit kF pF).program.lines g
  have hlen : line.code.2.length = signature.Arity line.op := Line.length_code_snd line
  have hgetLt (k : ℕ) (hk : k < line.code.2.length) :
      line.code.2.getD k 0 < secretWidth kF pF + ciphertextWidth kF pF + g.val := by
    rw [List.getD_eq_getElem _ _ hk]
    exact mem_code_lines_lt (DecryptionCircuit.circuit kF pF).program g (List.getElem_mem hk)
  unfold decLineAB
  rw [Line.code_fst]
  cases hop : line.op with
  | const c =>
    dsimp only
    omega
  | not =>
    have hb0 := mapDecWire_bounds hcWn (hgetLt 0 (by
      rw [hlen, hop]
      decide))
    exact pairUnaryWire_valid hb0.1 hb0.2 hlim
  | and | or =>
    have hb0 := mapDecWire_bounds hcWn (hgetLt 0 (by
      rw [hlen, hop]
      decide))
    have hb1 := mapDecWire_bounds hcWn (hgetLt 1 (by
      rw [hlen, hop]
      decide))
    exact pairBinaryWires_valid hb0.1 hb0.2 hb1.1 hb1.2 hlim

private theorem decRawTopo_isValid (kF pF : ℕ) : (decRawTopo kF pF).IsValid := by
  have hn2 : 2 ≤ decInLen kF pF := le_max_left 2 (ciphertextWidth kF pF)
  have hcWn : ciphertextWidth kF pF ≤ decInLen kF pF := le_max_right 2 (ciphertextWidth kF pF)
  have hAB : ∀ idx : Fin (secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size + 1),
      1 ≤ (decRawTopo kF pF).A idx ∧ (decRawTopo kF pF).A idx < (decRawTopo kF pF).B idx ∧
        (decRawTopo kF pF).B idx < decInLen kF pF + 1 + idx.val := by
    intro idx
    unfold decRawTopo
    dsimp only
    split_ifs with h1 h2
    · omega
    · have h := decRawTopo_line_valid kF pF ⟨idx.val - secretWidth kF pF, by omega⟩
      dsimp only at h
      simpa [show secretWidth kF pF + (idx.val - secretWidth kF pF) = idx.val by omega] using h
    · have hidx : idx.val = secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size := by omega
      have hout : ((DecryptionCircuit.circuit kF pF).outputs 0).toNat <
          secretWidth kF pF + ciphertextWidth kF pF + (DecryptionCircuit.circuit kF pF).size :=
        ((DecryptionCircuit.circuit kF pF).outputs 0).toNat_lt
      have hb := mapDecWire_bounds hcWn hout
      simpa [hidx] using pairUnaryWire_valid hb.1 hb.2 (by omega)
  exact
    { two_le_n := hn2
      one_le_m := le_rfl
      one_le_q := by simp [decRawTopo]
      m_le_q := by simp [decRawTopo]
      one_le_A := fun idx => (hAB idx).1
      A_lt_B := fun idx => (hAB idx).2.1
      B_lt_gate := fun idx => (hAB idx).2.2
      B_le_n_add_q_sub_m := fun idx => by
        have h := (hAB idx).2.2
        have hq : idx.val ≤ secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size :=
          Nat.lt_succ_iff.mp idx.isLt
        change (decRawTopo kF pF).B idx ≤
          decInLen kF pF + (secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size + 1) - 1
        omega }

/-- Secret-independent BHR12 valid topology of the `PrimeGSW` decryption circuit. -/
def decValidTopo (kF pF : ℕ) : ValidTopo :=
  ⟨decRawTopo kF pF, decRawTopo_isValid kF pF⟩

/-- Input width of `decValidTopo kF pF`. -/
@[simp] theorem decValidTopo_n (kF pF : ℕ) :
    (decValidTopo kF pF).val.n = decInLen kF pF := by
  unfold decValidTopo decRawTopo
  rfl

/-- Output width of `decValidTopo kF pF` is `1`. -/
@[simp] theorem decValidTopo_m (kF pF : ℕ) :
    (decValidTopo kF pF).val.m = 1 := by
  unfold decValidTopo decRawTopo
  rfl

/-- Gate count of `decValidTopo kF pF`. -/
@[simp] theorem decValidTopo_q (kF pF : ℕ) :
    (decValidTopo kF pF).val.q =
      secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size + 1 := by
  unfold decValidTopo decRawTopo
  rfl

/-- BHR12 valid conventional circuit computing `PrimeGSW.decryptSerialized kF pF skFhe ct` with
hardwired secret key `skFhe` and secret-independent topology `decValidTopo kF pF`. -/
def decValidCircuit (kF pF : ℕ) (skFhe : List Bool) : ValidCircuit :=
  let D := DecryptionCircuit.circuit kF pF
  let n := decInLen kF pF
  let sW := secretWidth kF pF
  let cW := ciphertextWidth kF pF
  let gCount := D.size
  let G : Fin (sW + gCount + 1) → Bool → Bool → Bool := fun idx a b =>
    if h1 : idx.val < sW then skFhe.getD idx.val false
    else if h2 : idx.val < sW + gCount then
      decLineTruth n sW cW (D.program.lines ⟨idx.val - sW, by omega⟩).code a b
    else
      if mapDecWire n sW cW (D.outputs 0).toNat = 1 then a else b
  ⟨ofTopo (decRawTopo kF pF) G, decRawTopo_isValid kF pF⟩

/-- The BHR12 topology `phiTopo` of `decValidCircuit kF pF skFhe` is literally `decValidTopo kF pF`,
independent of the FHE secret key `skFhe`. -/
@[simp] theorem phiTopo_decValidCircuit (kF pF : ℕ) (skFhe : List Bool) :
    phiTopo.phi (decValidCircuit kF pF skFhe) = decValidTopo kF pF := by
  unfold decValidCircuit decValidTopo
  rfl

/-- Input width of `decValidCircuit kF pF skFhe`. -/
@[simp] theorem decValidCircuit_n (kF pF : ℕ) (skFhe : List Bool) :
    (decValidCircuit kF pF skFhe).val.n = decInLen kF pF := by
  unfold decValidCircuit ofTopo decRawTopo
  rfl

/-- Output width of `decValidCircuit kF pF skFhe` is `1`. -/
@[simp] theorem decValidCircuit_m (kF pF : ℕ) (skFhe : List Bool) :
    (decValidCircuit kF pF skFhe).val.m = 1 := by
  unfold decValidCircuit ofTopo decRawTopo
  rfl

/-- Gate count of `decValidCircuit kF pF skFhe`. -/
@[simp] theorem decValidCircuit_q (kF pF : ℕ) (skFhe : List Bool) :
    (decValidCircuit kF pF skFhe).val.q =
      secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size + 1 := by
  unfold decValidCircuit ofTopo decRawTopo
  rfl

/-- Exact BHR12 shape sum `n + m + q` of `decValidCircuit kF pF skFhe`, independent of `skFhe`. -/
@[expose] def decValidShape (kF pF : ℕ) : ℕ :=
  decInLen kF pF + 1 + (secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size + 1)

/-- `decValidCircuit kF pF skFhe` has exact shape sum `decValidShape kF pF`. -/
theorem decValidCircuit_shape_eq (kF pF : ℕ) (skFhe : List Bool) :
    (decValidCircuit kF pF skFhe).val.n + (decValidCircuit kF pF skFhe).val.m +
      (decValidCircuit kF pF skFhe).val.q = decValidShape kF pF := by
  rw [decValidCircuit_n, decValidCircuit_m, decValidCircuit_q, decValidShape]

/-- `decValidShape (kF κ) (pF κ)` is polynomially bounded whenever `kF κ` and `bitWidth (pF κ)` are
polynomially bounded. -/
theorem polynomiallyBounded_decValidShape {kF pF : ℕ → ℕ}
    (hk : Cslib.PolynomiallyBounded kF) (hp : Cslib.PolynomiallyBounded fun κ => bitWidth (pF κ)) :
    Cslib.PolynomiallyBounded fun κ => decValidShape (kF κ) (pF κ) := by
  obtain ⟨c, d, hcd⟩ := DecryptionCircuit.computableInPolyTime_code.polyBounded_length.exists_le
  have hsize_le (κ : ℕ) : (DecryptionCircuit.circuit (kF κ) (pF κ)).size ≤
      c * ((encProd encUnary encNat (kF κ, pF κ)).length + 1) ^ d := by
    have h1 : (DecryptionCircuit.circuit (kF κ) (pF κ)).size =
        (DecryptionCircuit.code (kF κ) (pF κ)).1.length := by
      rw [DecryptionCircuit.code_eq_code]
      exact (Program.length_code _).symm
    have h2 : (DecryptionCircuit.code (kF κ) (pF κ)).1.length ≤
        (encList encGate (DecryptionCircuit.code (kF κ) (pF κ)).1).length :=
      length_le_length_encList encGate _
    have h3 : (encList encGate (DecryptionCircuit.code (kF κ) (pF κ)).1).length ≤
        (encCode (DecryptionCircuit.code (kF κ) (pF κ))).length := by
      change (encList encGate (DecryptionCircuit.code (kF κ) (pF κ)).1).length ≤
        (encProd (encList encGate) (encList encNat) (DecryptionCircuit.code (kF κ) (pF κ))).length
      rw [length_encProd]
      omega
    exact (h1 ▸ h2.trans h3).trans (hcd (kF κ, pF κ))
  have hlen_pb :
      Cslib.PolynomiallyBounded fun κ => (encProd encUnary encNat (kF κ, pF κ)).length := by
    have hle : ∀ κ, (encProd encUnary encNat (kF κ, pF κ)).length ≤
        2 * kF κ + 1 + bitWidth (pF κ) := fun κ => by
      rw [length_encProd, encUnary_apply, List.length_replicate]
      dsimp only
      have hbl : (encNat (pF κ)).length ≤ bitWidth (pF κ) :=
        Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (lt_pow_bitWidth (pF κ))
      omega
    exact Cslib.PolynomiallyBounded.mono_of_le (by fun_prop) hle
  have hsize_pb :
      Cslib.PolynomiallyBounded fun κ => (DecryptionCircuit.circuit (kF κ) (pF κ)).size :=
    Cslib.PolynomiallyBounded.mono_of_le (by fun_prop) hsize_le
  have hsW_pb : Cslib.PolynomiallyBounded fun κ => secretWidth (kF κ) (pF κ) := by
    unfold secretWidth
    fun_prop
  have hcW_pb : Cslib.PolynomiallyBounded fun κ => ciphertextWidth (kF κ) (pF κ) := by
    unfold ciphertextWidth rows
    fun_prop
  have hn_pb : Cslib.PolynomiallyBounded fun κ => decInLen (kF κ) (pF κ) :=
    Cslib.PolynomiallyBounded.mono_of_le (show Cslib.PolynomiallyBounded
      (fun κ => 2 + ciphertextWidth (kF κ) (pF κ)) by fun_prop)
      fun κ => by
        dsimp only [decInLen]
        omega
  unfold decValidShape
  fun_prop

private theorem wireVal_wires_mono (f : ConventionalCircuit) (x : List Bool)
    {s₁ s₂ w : ℕ} (hs₁ : s₁ ≤ s₂) (hs₂ : s₂ ≤ f.q) (hw1 : 1 ≤ w) (hw2 : w ≤ f.n + s₁) :
    ConventionalCircuit.wireVal (f.wires x s₂) w =
      ConventionalCircuit.wireVal (f.wires x s₁) w := by
  induction hs₁ with
  | refl => rfl
  | @step s hle ih =>
    have hsq : s < f.q := hs₂
    have hlen : (f.wires x s).length = f.n + s := f.length_wires x hsq.le
    rw [ConventionalCircuit.wires, dite_eq_left hsq]
    unfold ConventionalCircuit.wireVal
    have hle' : s₁ ≤ s := hle
    have hlt : w - 1 < (f.wires x s).length := by
      rw [hlen]
      omega
    rw [List.getElem?_append_left hlt]
    exact ih hsq.le

private theorem wireVal_wires_gate (f : ConventionalCircuit) (x : List Bool) (g : Fin f.q) :
    ConventionalCircuit.wireVal (f.wires x (g.val + 1)) (f.n + 1 + g.val) =
      f.G g (ConventionalCircuit.wireVal (f.wires x g.val) (f.A g))
        (ConventionalCircuit.wireVal (f.wires x g.val) (f.B g)) := by
  have hlen : (f.wires x g.val).length = f.n + g.val := f.length_wires x g.isLt.le
  rw [ConventionalCircuit.wires, dite_eq_left g.isLt]
  unfold ConventionalCircuit.wireVal
  rw [show f.n + 1 + g.val - 1 = (f.wires x g.val).length by omega,
    List.getElem?_append_right le_rfl]
  simp

private theorem wireVal_wires_gate_final (f : ValidCircuit) (x : List Bool) (g : Fin f.val.q) :
    ConventionalCircuit.wireVal (f.val.wires x f.val.q) (f.val.n + 1 + g.val) =
      f.val.G g
        (ConventionalCircuit.wireVal (f.val.wires x f.val.q) (f.val.A g))
        (ConventionalCircuit.wireVal (f.val.wires x f.val.q) (f.val.B g)) := by
  have hA1 : 1 ≤ f.val.A g := f.property.one_le_A g
  have hAB : f.val.A g < f.val.B g := f.property.A_lt_B g
  have hBg : f.val.B g < f.val.n + 1 + g.val := f.property.B_lt_gate g
  rw [wireVal_wires_mono f.val x g.isLt le_rfl (by omega) (by omega),
    wireVal_wires_gate f.val x g,
    (wireVal_wires_mono f.val x g.isLt.le le_rfl hA1 (by omega)).symm,
    (wireVal_wires_mono f.val x g.isLt.le le_rfl (by omega) (by omega)).symm]

private theorem decLineTruth_eval {n sW cW : ℕ} (gate : Op × List ℕ) (val : ℕ → Bool) :
    let ab := decLineAB n sW cW gate
    decLineTruth n sW cW gate (val ab.1) (val ab.2) =
      match gate.1 with
      | .const c => c
      | .not => !(val (mapDecWire n sW cW (gate.2.getD 0 0)))
      | .and => val (mapDecWire n sW cW (gate.2.getD 0 0)) &&
          val (mapDecWire n sW cW (gate.2.getD 1 0))
      | .or => val (mapDecWire n sW cW (gate.2.getD 0 0)) ||
          val (mapDecWire n sW cW (gate.2.getD 1 0)) := by
  dsimp only
  cases hop : gate.1 <;>
    simp only [decLineAB, decLineTruth, hop, pairUnaryWire, pairBinaryWires] <;>
    split_ifs <;> grind

private def evalWireVals {n g : ℕ} (xIn : Fin n → Bool) (vals : Fin g → Bool) :
    Wire n g → Bool
  | .input i => xIn i
  | .gate j => vals j

private theorem wireVal_decValidCircuit_gate (kF pF : ℕ) (skFhe ct : List Bool) (idx : ℕ)
    (hidx : idx < secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size + 1) :
    let f := (decValidCircuit kF pF skFhe).val
    let ws := f.wires ct f.q
    let j : Fin f.q := ⟨idx, decValidCircuit_q kF pF skFhe ▸ hidx⟩
    ConventionalCircuit.wireVal ws (decInLen kF pF + 1 + idx) =
      f.G j (ConventionalCircuit.wireVal ws (f.A j))
        (ConventionalCircuit.wireVal ws (f.B j)) := by
  simpa only [decValidCircuit_n] using
    wireVal_wires_gate_final (decValidCircuit kF pF skFhe) ct
      ⟨idx, decValidCircuit_q kF pF skFhe ▸ hidx⟩

private theorem decValidCircuit_gate_eq (kF pF : ℕ) (skFhe ct : List Bool)
    (xIn : Fin (DecryptionCircuit.inputWidth kF pF) → Bool)
    (htrace :
      ∀ w : Wire (DecryptionCircuit.inputWidth kF pF) (DecryptionCircuit.circuit kF pF).size,
      ConventionalCircuit.wireVal
        ((decValidCircuit kF pF skFhe).val.wires ct (decValidCircuit kF pF skFhe).val.q)
        (mapDecWire (decInLen kF pF) (secretWidth kF pF) (ciphertextWidth kF pF) w.toNat) =
      evalWireVals xIn (fun g => ConventionalCircuit.wireVal
        ((decValidCircuit kF pF skFhe).val.wires ct (decValidCircuit kF pF skFhe).val.q)
        (decInLen kF pF + 1 + secretWidth kF pF + g.val)) w)
    (g : Fin (DecryptionCircuit.circuit kF pF).size) :
    ((DecryptionCircuit.circuit kF pF).program.lines g).eval interpretation xIn
      (fun g' => ConventionalCircuit.wireVal
        ((decValidCircuit kF pF skFhe).val.wires ct (decValidCircuit kF pF skFhe).val.q)
        (decInLen kF pF + 1 + secretWidth kF pF + g'.val)) =
      ConventionalCircuit.wireVal
        ((decValidCircuit kF pF skFhe).val.wires ct (decValidCircuit kF pF skFhe).val.q)
        (decInLen kF pF + 1 + secretWidth kF pF + g.val) := by
  rw [Nat.add_assoc (decInLen kF pF + 1),
    wireVal_decValidCircuit_gate kF pF skFhe ct (secretWidth kF pF + g.val) (by omega)]
  set ws := (decValidCircuit kF pF skFhe).val.wires ct (decValidCircuit kF pF skFhe).val.q
  simp only [decValidCircuit, ofTopo, decRawTopo,
    show ¬ (secretWidth kF pF + g.val < secretWidth kF pF) by omega,
    show secretWidth kF pF + g.val < secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size by
      omega,
    ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [decLineTruth_eval, Line.code_fst]
  rcases hline : (DecryptionCircuit.circuit kF pF).program.lines g with ⟨op, wires⟩
  cases op with
  | const c => rfl
  | not =>
    rw [line_code_getD_wire ⟨Op.not, wires⟩ (k := 0) Nat.zero_lt_one, htrace]
    rfl
  | and | or =>
    rw [line_code_getD_wire ⟨_, wires⟩ (k := 0) Nat.zero_lt_two,
      line_code_getD_wire ⟨_, wires⟩ (k := 1) Nat.one_lt_two, htrace, htrace]
    rfl

private theorem decValidCircuit_trace_eq (kF pF : ℕ) (skFhe ct : List Bool)
    (hs : skFhe.length = secretWidth kF pF) (hc : ct.length = ciphertextWidth kF pF) :
    let f := (decValidCircuit kF pF skFhe).val
    let D := DecryptionCircuit.circuit kF pF
    let ws := f.wires ct f.q
    ∀ w : Wire (DecryptionCircuit.inputWidth kF pF) D.size,
      ConventionalCircuit.wireVal ws (mapDecWire (decInLen kF pF) (secretWidth kF pF)
        (ciphertextWidth kF pF) w.toNat) =
        D.program.trace interpretation (ofList (DecryptionCircuit.inputWidth kF pF) (skFhe ++ ct))
          w := by
  intro f D ws
  let xIn := ofList (DecryptionCircuit.inputWidth kF pF) (skFhe ++ ct)
  have hcWn : ciphertextWidth kF pF ≤ decInLen kF pF := le_max_right 2 (ciphertextWidth kF pF)
  have hfn : f.n = decInLen kF pF := decValidCircuit_n kF pF skFhe
  let vals : Fin D.size → Bool := fun g =>
    ConventionalCircuit.wireVal ws (decInLen kF pF + 1 + secretWidth kF pF + g.val)
  have htrace (w : Wire (DecryptionCircuit.inputWidth kF pF) D.size) :
      ConventionalCircuit.wireVal ws (mapDecWire (decInLen kF pF) (secretWidth kF pF)
        (ciphertextWidth kF pF) w.toNat) = evalWireVals xIn vals w := by
    cases w with
    | input i =>
      simp only [Wire.toNat_input]
      by_cases hlt : i.val < secretWidth kF pF
      · rw [mapDecWire, ite_eq_left hlt,
          wireVal_decValidCircuit_gate kF pF skFhe ct i.val (by omega)]
        simp [decValidCircuit, ofTopo, decRawTopo, hlt, evalWireVals, xIn, ofList,
          List.getElem?_append_left (by omega : i.val < skFhe.length),
          List.getD_eq_getElem?_getD]
      · have hlt2 : i.val < secretWidth kF pF + ciphertextWidth kF pF := i.isLt
        rw [mapDecWire, ite_eq_right hlt, ite_eq_left hlt2,
          wireVal_wires_mono f ct (Nat.zero_le f.q) le_rfl (by omega) (by omega)]
        unfold ConventionalCircuit.wireVal ConventionalCircuit.wires
        have htake : (ct.take f.n).length = ciphertextWidth kF pF := by simp [hc, hfn, hcWn]
        rw [Nat.add_sub_cancel_left, List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt (by omega)]
        simp [evalWireVals, xIn, ofList,
          List.getElem?_append_right (by omega : skFhe.length ≤ i.val), hs]
    | gate g =>
      simp only [Wire.toNat_gate, DecryptionCircuit.inputWidth, mapDecWire,
        show ¬ (secretWidth kF pF + ciphertextWidth kF pF + g.val < secretWidth kF pF) by omega,
        show ¬ (secretWidth kF pF + ciphertextWidth kF pF + g.val <
          secretWidth kF pF + ciphertextWidth kF pF) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, evalWireVals, vals]
  have hvals : vals = D.program.eval interpretation xIn :=
    Program.eq_eval_of_forall_lines_eval D.program interpretation xIn vals
      (decValidCircuit_gate_eq kF pF skFhe ct xIn htrace)
  intro w
  rw [htrace w, hvals]
  cases w <;> rfl

/-- Exact correctness of `decValidCircuit`: on every well-sized secret key and serialized
ciphertext, `evalCirc` outputs the singleton list `[PrimeGSW.decryptSerialized kF pF skFhe ct]`. -/
theorem evalCirc_decValidCircuit (kF pF : ℕ) (skFhe ct : List Bool)
    (hs : skFhe.length = secretWidth kF pF) (hc : ct.length = ciphertextWidth kF pF) :
    (decValidCircuit kF pF skFhe).val.evalCirc ct =
      [PrimeGSW.decryptSerialized kF pF skFhe ct] := by
  let f := (decValidCircuit kF pF skFhe).val
  let D := DecryptionCircuit.circuit kF pF
  set ws := f.wires ct f.q
  have hfn : f.n = decInLen kF pF := decValidCircuit_n kF pF skFhe
  have hfm : f.m = 1 := decValidCircuit_m kF pF skFhe
  have hfq : f.q = secretWidth kF pF + D.size + 1 := decValidCircuit_q kF pF skFhe
  obtain ⟨outBit, houtBit⟩ := List.length_eq_one_iff.mp
    (by simpa [hfm] using f.length_evalCirc ct (by omega))
  change f.evalCirc ct = _
  rw [houtBit]
  congr 1
  have hget : outBit = ConventionalCircuit.wireVal ws (f.n + f.q) := by
    have h0 := congrArg (fun l => l.getD 0 false)
      (houtBit.symm.trans (by simp [ConventionalCircuit.evalCirc, hfm, ws] :
        f.evalCirc ct = ws.drop (f.n + f.q - 1)))
    simpa [ConventionalCircuit.wireVal, List.getD_eq_getElem?_getD, List.getElem?_drop] using h0
  have hlast : ConventionalCircuit.wireVal ws (f.n + f.q) =
      ConventionalCircuit.wireVal ws (mapDecWire (decInLen kF pF) (secretWidth kF pF)
        (ciphertextWidth kF pF) (D.outputs 0).toNat) := by
    rw [show f.n + f.q = decInLen kF pF + 1 + (secretWidth kF pF + D.size) by omega,
      wireVal_decValidCircuit_gate kF pF skFhe ct (secretWidth kF pF + D.size) (Nat.lt_succ_self _),
      show (decValidCircuit kF pF skFhe).val.wires ct (decValidCircuit kF pF skFhe).val.q = ws from
        rfl]
    simp only [D, decValidCircuit, ofTopo, decRawTopo,
      show ¬ (secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size < secretWidth kF pF) by
        omega,
      lt_irrefl, ↓reduceDIte, pairUnaryWire]
    split_ifs with hu <;> simp only [hu]
  rw [hget, hlast, decValidCircuit_trace_eq kF pF skFhe ct hs hc (D.outputs 0)]
  exact DecryptionCircuit.correct kF pF skFhe ct hs hc

/-! ### Uniform polynomial-time synthesis -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

private def decGateEntryFromLine (n sW cW : ℕ) (gate : Op × List ℕ) : ℕ × ℕ × List Bool :=
  let ab := decLineAB n sW cW gate
  (ab.1, ab.2,
    [decLineTruth n sW cW gate false false, decLineTruth n sW cW gate false true,
     decLineTruth n sW cW gate true false, decLineTruth n sW cW gate true true])

private def decGateListFromCode (kF pF : ℕ) (skFhe : List Bool) (code : Code) :
    List (ℕ × ℕ × List Bool) :=
  let n := decInLen kF pF
  let sW := secretWidth kF pF
  let cW := ciphertextWidth kF pF
  let skGates := (List.range sW).map fun i =>
    let b := skFhe.getD i false
    (1, 2, [b, b, b, b])
  let simGates := code.1.map (decGateEntryFromLine n sW cW)
  let u := mapDecWire n sW cW (code.2.headD 0)
  let ab := pairUnaryWire u
  let outGate := (ab.1, ab.2,
    if u = 1 then [false, false, true, true] else [false, true, false, true])
  skGates ++ simGates ++ [outGate]

private theorem gateList_decValidCircuit_eq (kF pF : ℕ) (skFhe : List Bool) :
    (decValidCircuit kF pF skFhe).val.gateList =
      decGateListFromCode kF pF skFhe (DecryptionCircuit.code kF pF) := by
  rw [DecryptionCircuit.code_eq_code]
  have hcode1 : (DecryptionCircuit.circuit kF pF).code.1.length =
      (DecryptionCircuit.circuit kF pF).size :=
    Program.length_code (DecryptionCircuit.circuit kF pF).program
  have hcode2 : (DecryptionCircuit.circuit kF pF).code.2.headD 0 =
      ((DecryptionCircuit.circuit kF pF).outputs 0).toNat := by
    simp [Circuit.code, List.ofFn_succ]
  refine List.ext_getElem (by
      simp only [ConventionalCircuit.length_gateList, decValidCircuit_q, decGateListFromCode,
        List.length_append, List.length_map, List.length_range, List.length_singleton, hcode1])
    fun idx hi _ => ?_
  have hi' : idx < secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size + 1 := by
    simpa only [ConventionalCircuit.length_gateList, decValidCircuit_q] using hi
  simp only [ConventionalCircuit.gateList, List.getElem_ofFn, decGateListFromCode, hcode2]
  by_cases h1 : idx < secretWidth kF pF
  · rw [List.getElem_append_left (by
        simp
        omega),
      List.getElem_append_left (by simp [h1])]
    simp only [List.getElem_map, List.getElem_range, decValidCircuit, ofTopo, decRawTopo, h1,
      ↓reduceDIte]
  · by_cases h2 : idx < secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size
    · rw [List.getElem_append_left (by simp [hcode1, h2]),
        List.getElem_append_right (by simpa using Nat.le_of_not_lt h1)]
      have hgate : (DecryptionCircuit.circuit kF pF).code.1[idx - secretWidth kF pF]'(by omega) =
          ((DecryptionCircuit.circuit kF pF).program.lines
            ⟨idx - secretWidth kF pF, by omega⟩).code := by
        simp [Circuit.code, Program.code_eq_ofFn_lines]
      simp only [List.length_map, List.length_range, List.getElem_map, hgate, decGateEntryFromLine,
        decValidCircuit, ofTopo, decRawTopo, h1, h2, ↓reduceDIte]
    · have heq : idx = secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size := by omega
      rw [List.getElem_append_right (by simp [hcode1, heq])]
      simp only [List.length_append, List.length_map, List.length_range, hcode1, heq, Nat.sub_self,
        List.getElem_singleton, decValidCircuit, ofTopo, decRawTopo,
        show ¬ (secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size < secretWidth kF pF) by
          omega,
        show ¬ (secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size <
          secretWidth kF pF + (DecryptionCircuit.circuit kF pF).size) by omega, ↓reduceDIte]
      by_cases hu : mapDecWire (decInLen kF pF) (secretWidth kF pF) (ciphertextWidth kF pF)
          ((DecryptionCircuit.circuit kF pF).outputs 0).toNat = 1 <;> simp [hu]

@[local fun_prop]
private theorem computableInPolyTime_mapDecWire {n sW cW w : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hs : ComputableInPolyTime sW enc encNat)
    (hc : ComputableInPolyTime cW enc encNat) (hw : ComputableInPolyTime w enc encNat) :
    ComputableInPolyTime (fun a => mapDecWire (n a) (sW a) (cW a) (w a)) enc encNat := by
  polytime [mapDecWire]

@[local fun_prop]
private theorem computableInPolyTime_pairUnaryWire {u : α → ℕ}
    (hu : ComputableInPolyTime u enc encNat) :
    ComputableInPolyTime (fun a => pairUnaryWire (u a)) enc (encProd encNat encNat) := by
  polytime [pairUnaryWire]

@[local fun_prop]
private theorem computableInPolyTime_pairBinaryWires {u v : α → ℕ}
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => pairBinaryWires (u a) (v a)) enc (encProd encNat encNat) := by
  polytime [pairBinaryWires]

@[local fun_prop]
private theorem computableInPolyTime_decLineAB {n sW cW : α → ℕ} {gate : α → Op × List ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hs : ComputableInPolyTime sW enc encNat)
    (hc : ComputableInPolyTime cW enc encNat) (hg : ComputableInPolyTime gate enc encGate) :
    ComputableInPolyTime (fun a => decLineAB (n a) (sW a) (cW a) (gate a)) enc
      (encProd encNat encNat) := by
  refine finite_cases (branch := fun op a => decLineAB (n a) (sW a) (cW a) (op, (gate a).2))
    hg.fst' fun op => ?_
  cases op <;> polytime [decLineAB]

@[local fun_prop]
private theorem computableInPolyTime_decLineTruth {n sW cW : α → ℕ} {gate : α → Op × List ℕ}
    (aVal bVal : Bool)
    (hn : ComputableInPolyTime n enc encNat) (hs : ComputableInPolyTime sW enc encNat)
    (hc : ComputableInPolyTime cW enc encNat) (hg : ComputableInPolyTime gate enc encGate) :
    ComputableInPolyTime (fun x => decLineTruth (n x) (sW x) (cW x) (gate x) aVal bVal) enc
      encBool := by
  refine finite_cases (branch := fun op x =>
      decLineTruth (n x) (sW x) (cW x) (op, (gate x).2) aVal bVal) hg.fst' fun op => ?_
  cases op <;> polytime [decLineTruth]

@[local fun_prop]
private theorem computableInPolyTime_decGateEntryFromLine {n sW cW : α → ℕ}
    {gate : α → Op × List ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hs : ComputableInPolyTime sW enc encNat)
    (hc : ComputableInPolyTime cW enc encNat) (hg : ComputableInPolyTime gate enc encGate) :
    ComputableInPolyTime (fun a => decGateEntryFromLine (n a) (sW a) (cW a) (gate a)) enc
      (encProd encNat (encProd encNat encBits)) := by
  have hab := computableInPolyTime_decLineAB hn hs hc hg
  have h00 := computableInPolyTime_decLineTruth false false hn hs hc hg
  have h01 := computableInPolyTime_decLineTruth false true hn hs hc hg
  have h10 := computableInPolyTime_decLineTruth true false hn hs hc hg
  have h11 := computableInPolyTime_decLineTruth true true hn hs hc hg
  have htbl : ComputableInPolyTime (fun a =>
      [decLineTruth (n a) (sW a) (cW a) (gate a) false false,
       decLineTruth (n a) (sW a) (cW a) (gate a) false true,
       decLineTruth (n a) (sW a) (cW a) (gate a) true false,
       decLineTruth (n a) (sW a) (cW a) (gate a) true true]) enc encBits :=
    (bits_encList_polyTime encBool).2.comp (by polytime)
  exact hab.fst'.prod (hab.snd'.prod htbl)

/-- `decValidCircuit kF pF skFhe` is computable in uniform polynomial time into `encValidCircuit`
from unary `kF`, binary `pF`, and `skFhe : encBits`. -/
@[fun_prop]
theorem computableInPolyTime_decValidCircuit {kF pF : α → ℕ} {skFhe : α → List Bool}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat)
    (hsk : ComputableInPolyTime skFhe enc encBits) :
    ComputableInPolyTime (fun a => decValidCircuit (kF a) (pF a) (skFhe a))
      enc encValidCircuit := by
  have _ := computableInPolyTime_secretWidth hk hp
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have hcode : ComputableInPolyTime (fun a => DecryptionCircuit.code (kF a) (pF a)) enc encCode :=
    DecryptionCircuit.computableInPolyTime_code.comp (hk.prod hp)
  have hdata : ComputableInPolyTime
      (fun a => (decInLen (kF a) (pF a), 1,
        decGateListFromCode (kF a) (pF a) (skFhe a) (DecryptionCircuit.code (kF a) (pF a))))
      enc encCircuitData := by
    realize_ppt [decGateListFromCode, decInLen]
  exact hdata.of_enc_eq fun a => by
    simp only [encValidCircuit_apply, gateList_decValidCircuit_eq]
    rfl

/-- `decValidTopo kF pF` is computable in uniform polynomial time into `encValidTopo`. -/
@[fun_prop]
theorem computableInPolyTime_decValidTopo {kF pF : α → ℕ}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat) :
    ComputableInPolyTime (fun a => decValidTopo (kF a) (pF a)) enc encValidTopo :=
  (phiTopo_polyTime.comp (computableInPolyTime_decValidCircuit hk hp (const []))).of_enc_eq
    fun _ => by simp only [Function.comp_apply, phiTopo_decValidCircuit]

end PolyTime

end Cslib.Crypto.Obfuscation.FE.GKP13
