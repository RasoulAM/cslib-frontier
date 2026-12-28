/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.DeferredMeasurementPolyTime
public import CslibFrontier.Computability.Circuit.Quantum.HybridQPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FixedWidth
public import CslibFrontier.Crypto.Computational.LWE.Rerandomize
public import CslibFrontier.Probability.BitString

import CslibFrontier.Computability.Circuit.Quantum.DeferredRounds
import CslibFrontier.Computability.Circuit.Quantum.MultiBitFromPPT
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Complexity.Classes.BQP.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.FixedWidth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Fixed-Width Quantum-Oracle Wire Format and Classical Recovery for Search-LWE

Independent, unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]), defining
the fixed-width bitstring wire format for fine-grid torus search-LWE instances on
`(Fin n → ZMod q) × ZMod (q * 2 ^ g)` used to query fixed-width quantum circuit families
(`Cslib.Quantum.UniformCircuitFamily` and `Cslib.Quantum.UniformChannelCircuitFamily`) inside
`Cslib.Quantum.IsHybridQPTOn`. This module is **not** registered in `CslibFrontierResults/` and
claims no exact theorem-level correspondence with [Regev2009].

## Scope and model boundaries

* **Fixed-width wire convention:** Samples are packed into exact bit width `torusSamplesBitLen`
  and padded to at least `lweSecretBitLen n q` bits (`torusLWEPayload`), ensuring
  `lweSecretBitLen n q ≤ torusLWEInputLen κ n q g m ≤ F.width word.length` unconditionally so that
  `UniformChannelCircuitFamily.toCircuitFamily` preserves every multi-bit secret event probability
  identically (`quantumTorusLWESolverPMF_toCircuitFamily_eq`).
* **Parameterized unitary LWE solver interface (`QuantumLWESolverCircuit`):** Encapsulates a
  saved-coin unitary `{H, NOT, CNOT, Toffoli}` LWE solver family with `IsHybridQPTOn` evaluation,
  `ProbComp` semantic realization (via `Cslib.Complexity.QuantumContraction.sampleOutput`), uniform
  wrapping of any `UniformCircuitFamily` with a polynomial-time sample preprocessor, and exact
  multi-bit recovery of classical `IsPPTOn` solvers (via `MultiBitFromPPT`).

## Main definitions

* `Cslib.Crypto.lweModBits`, `Cslib.Crypto.lweSecretBitLen`, `Cslib.Crypto.torusSampleBitLen`,
  `Cslib.Crypto.torusSamplesBitLen`, `Cslib.Crypto.torusLWEPayloadLen`,
  `Cslib.Crypto.torusLWEInputLen`: fixed-width bit budgets.
* `Cslib.Crypto.packTorusSampleFixed`, `Cslib.Crypto.packTorusSamplesFixed`,
  `Cslib.Crypto.torusLWEPayload`, `Cslib.Crypto.torusLWEInputWord`,
  `Cslib.Crypto.unpackTorusSampleFixed`, `Cslib.Crypto.unpackTorusSamplesFixed`,
  `Cslib.Crypto.packSecretFixed`, `Cslib.Crypto.decodeSecretFixed`: fixed-width sample and secret
  packing and unpacking.
* `Cslib.Crypto.quantumTorusLWESolverPMF`, `Cslib.Crypto.channelTorusLWESolverProb`: multi-bit
  secret output law for `UniformCircuitFamily` and density-matrix event probability for
  `UniformChannelCircuitFamily`.
* `Cslib.Crypto.QuantumLWESolverCircuit`, `Cslib.Crypto.QuantumLWESolverCircuit.evalPMF`:
  parameterized unitary quantum LWE solver interface.

## Main results

* `Cslib.Crypto.length_packTorusSamplesFixed`, `Cslib.Crypto.lweSecretBitLen_le_torusLWEInputLen`,
  `Cslib.Crypto.decodeSecretFixed_take`,
  `Cslib.Crypto.unpackTorusSamplesFixed_packTorusSamplesFixed`,
  `Cslib.Crypto.decodeSecretFixed_packSecretFixed_zmod`: fixed-width length, prefix-invariance, and
  round-trip lemmas.
* `Cslib.Crypto.quantumTorusLWESolverPMF_toCircuitFamily_eq`: exact multi-bit channel-to-unitary
  probability preservation.
* `Cslib.Crypto.QuantumLWESolverCircuit.isHybridQPTOn_evalPMF`,
  `Cslib.Crypto.exists_probComp_eval_eq_quantumLWESolver`,
  `Cslib.Crypto.exists_probComp_eval_eq_quantumTorusLWESolverPMF`,
  `Cslib.Crypto.exists_quantumLWESolverCircuit_of_uniformCircuitFamily`: hybrid-QPT evaluation,
  `ProbComp` semantic bridge, and `UniformCircuitFamily` wrapping.
* `Cslib.Crypto.exists_quantumTorusLWESolver_of_isPPTOn`: exact multi-bit classical `IsPPTOn`
  recovery inside `UniformCircuitFamily`.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008], via `HadamardLayer`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp
open Cslib.Quantum Cslib.Quantum.GateCode Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real

/-! ### 1. Fixed-Width Torus LWE Wire Format and Channel Preservation -/

section FixedWidthLWE

/-- Bit width `Nat.clog 2 q` needed to encode canonical residues modulo `q` (`0` for `q ≤ 1`). -/
@[expose] def lweModBits (q : ℕ) : ℕ :=
  Nat.clog 2 q

/-- Fixed bit length `n * lweModBits q` of an `n`-coordinate mod-`q` secret vector. -/
@[expose] def lweSecretBitLen (n q : ℕ) : ℕ :=
  n * lweModBits q

/-- Fixed bit length of one fine-grid torus sample `(a, b)` on `(ZMod q)^n × ZMod (q * 2 ^ g)`. -/
@[expose] def torusSampleBitLen (n q g : ℕ) : ℕ :=
  lweSecretBitLen n q + (lweModBits q + g)

/-- Fixed bit length of `m` fine-grid torus samples. -/
@[expose] def torusSamplesBitLen (n q g m : ℕ) : ℕ :=
  m * torusSampleBitLen n q g

/-- Fixed payload bit length `max (torusSamplesBitLen n q g m) (lweSecretBitLen n q)`, equal to
`torusSamplesBitLen n q g m` whenever `1 ≤ m` and ensuring `lweSecretBitLen n q` always fits. -/
@[expose] def torusLWEPayloadLen (n q g m : ℕ) : ℕ :=
  max (torusSamplesBitLen n q g m) (lweSecretBitLen n q)

/-- Exact constant bit length of `torusLWEInputWord κ n q g m samples`. -/
@[expose] def torusLWEInputLen (κ n q g m : ℕ) : ℕ :=
  2 * κ + 1 + torusLWEPayloadLen n q g m

/-- Fixed-width packing of a single fine-grid torus sample `(a, b)` into `torusSampleBitLen n q g`
bits (`a` padded or truncated to length `n` with `lweModBits q` bits per entry, followed by `b` in
`lweModBits q + g` LSB-first bits). -/
@[expose] def packTorusSampleFixed (n q g : ℕ) (sample : List ℕ × ℕ) : List Bool :=
  let aPad := (List.range n).map fun j => sample.1.getD j 0
  BitString.packFixedWidth (lweModBits q) aPad ++ BitString.lowBits (lweModBits q + g) sample.2

/-- Fixed-width packing of `m` fine-grid torus samples into exact length `torusSamplesBitLen`. -/
@[expose] def packTorusSamplesFixed (n q g m : ℕ) (samples : List (List ℕ × ℕ)) : List Bool :=
  ((List.range m).map fun i => packTorusSampleFixed n q g (samples.getD i ([], 0))).flatten

/-- Fixed-width sample payload padded to at least `lweSecretBitLen n q` bits (no padding when
`1 ≤ m`). -/
@[expose] def torusLWEPayload (n q g m : ℕ) (samples : List (List ℕ × ℕ)) : List Bool :=
  let raw := packTorusSamplesFixed n q g m samples
  raw ++ List.replicate (lweSecretBitLen n q - raw.length) false

/-- Constant-length input word for a fixed-width `UniformCircuitFamily` /
`UniformChannelCircuitFamily` LWE solver: unary security parameter `κ` framed with
`torusLWEPayload n q g m samples`. -/
@[expose] def torusLWEInputWord (κ n q g m : ℕ) (samples : List (List ℕ × ℕ)) : List Bool :=
  encProd encUnary encBits (κ, torusLWEPayload n q g m samples)

/-- Inverse fixed-width unpacking of a single fine-grid torus sample. -/
@[expose] def unpackTorusSampleFixed (n q g : ℕ) (word : List Bool) : List ℕ × ℕ :=
  let aBits := lweSecretBitLen n q
  (BitString.unpackFixedWidth n (lweModBits q) (word.take aBits),
   Turing.MultiTapeTM.ofBits ((word.drop aBits).take (lweModBits q + g)))

/-- Inverse fixed-width unpacking of `m` fine-grid torus samples. -/
@[expose] def unpackTorusSamplesFixed (n q g m : ℕ) (word : List Bool) : List (List ℕ × ℕ) :=
  (BitString.listRows m (torusSampleBitLen n q g) word).map (unpackTorusSampleFixed n q g)

/-- Fixed-width packing of an integer secret candidate reduced canonically modulo `q` into
`lweSecretBitLen n q` bits. -/
@[expose] def packSecretFixed (n q : ℕ) (s : List ℤ) : List Bool :=
  let residues := (List.range n).map fun j => (s.getD j 0 % (q : ℤ)).toNat
  BitString.packFixedWidth (lweModBits q) residues

/-- Fixed-width decoding of an `n`-coordinate integer secret candidate from the leading
`lweSecretBitLen n q` bits of a measurement outcome. -/
@[expose] def decodeSecretFixed (n q : ℕ) (bits : List Bool) : List ℤ :=
  (BitString.unpackFixedWidth n (lweModBits q) bits).map Nat.cast

private theorem length_packTorusSampleFixed (n q g : ℕ) (sample : List ℕ × ℕ) :
    (packTorusSampleFixed n q g sample).length = torusSampleBitLen n q g := by
  simp [packTorusSampleFixed, torusSampleBitLen, lweSecretBitLen]

@[simp, scoped grind =]
theorem length_packTorusSamplesFixed (n q g m : ℕ) (samples : List (List ℕ × ℕ)) :
    (packTorusSamplesFixed n q g m samples).length = torusSamplesBitLen n q g m := by
  simp [packTorusSamplesFixed, torusSamplesBitLen, List.length_flatten, List.map_map,
    Function.comp_def, length_packTorusSampleFixed]

private theorem length_torusLWEInputWord (κ n q g m : ℕ) (samples : List (List ℕ × ℕ)) :
    (torusLWEInputWord κ n q g m samples).length = torusLWEInputLen κ n q g m := by
  simp only [torusLWEInputWord, torusLWEInputLen, torusLWEPayload, torusLWEPayloadLen,
    length_encProd, encUnary_apply, encBits_apply, List.length_replicate, List.length_append,
    length_packTorusSamplesFixed]
  omega

/-- Unconditional width guarantee: `lweSecretBitLen n q ≤ torusLWEInputLen κ n q g m`. -/
theorem lweSecretBitLen_le_torusLWEInputLen (κ n q g m : ℕ) :
    lweSecretBitLen n q ≤ torusLWEInputLen κ n q g m := by
  unfold torusLWEInputLen torusLWEPayloadLen
  omega

/-- `decodeSecretFixed n q` depends only on the first `lweSecretBitLen n q` bits of `bits`. -/
theorem decodeSecretFixed_take (n q : ℕ) (bits : List Bool) :
    decodeSecretFixed n q (bits.take (lweSecretBitLen n q)) = decodeSecretFixed n q bits := by
  unfold decodeSecretFixed BitString.unpackFixedWidth BitString.listRows
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hle : i * lweModBits q + lweModBits q ≤ lweSecretBitLen n q := by
    rw [lweSecretBitLen, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (List.mem_range.mp hi)
  unfold BitString.listRow
  rw [List.drop_take, List.take_append, List.take_append, List.take_take,
    Nat.min_eq_left (by omega)]
  have hmin : lweModBits q - min (lweSecretBitLen n q - i * lweModBits q)
      (bits.length - i * lweModBits q) = lweModBits q - (bits.length - i * lweModBits q) := by
    omega
  simp [hmin]

private theorem decodeSecretFixed_ofFn_comp_castLE {n q m W : ℕ}
    (hsec : lweSecretBitLen n q ≤ m) (hmW : m ≤ W) (z : Fin W → Bool) :
    decodeSecretFixed n q (List.ofFn (z ∘ Fin.castLE hmW)) =
      decodeSecretFixed n q (List.ofFn z) := by
  rw [← decodeSecretFixed_take, ← decodeSecretFixed_take n q (List.ofFn z)]
  congr 1
  exact List.ext_getElem (by simp [Nat.min_eq_left hsec, Nat.min_eq_left (hsec.trans hmW)])
    fun _ _ _ => by simp

/-- Exact round-trip for `unpackTorusSamplesFixed` on `packTorusSamplesFixed`. -/
theorem unpackTorusSamplesFixed_packTorusSamplesFixed {n q g m : ℕ} {samples : List (List ℕ × ℕ)}
    (hlen : samples.length = m)
    (hs : ∀ p ∈ samples, p.1.length = n ∧ (∀ x ∈ p.1, x < q) ∧ p.2 < q * 2 ^ g) :
    unpackTorusSamplesFixed n q g m (packTorusSamplesFixed n q g m samples) = samples := by
  let blocks := (List.range m).map fun i => packTorusSampleFixed n q g (samples.getD i ([], 0))
  have hrows : BitString.listRows m (torusSampleBitLen n q g) blocks.flatten = blocks := by
    simpa [blocks] using BitString.listRows_flatten blocks fun w hw => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact length_packTorusSampleFixed n q g _
  rw [unpackTorusSamplesFixed, packTorusSamplesFixed, hrows]
  refine List.ext_getElem (by simp [blocks, hlen]) fun i hi _ => ?_
  have his : i < samples.length := hlen.symm ▸ (by simpa [blocks] using hi)
  obtain ⟨hl, ha, hb⟩ := hs samples[i] (List.getElem_mem his)
  simp only [blocks, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ his]
  rcases hsi : samples[i] with ⟨a, b⟩
  simp only [hsi] at hl ha hb
  have hqpow : q ≤ 2 ^ lweModBits q := Nat.le_pow_clog Nat.one_lt_two q
  have hpad : ((List.range n).map fun j => a.getD j 0) = a :=
    List.ext_getElem (by simp [hl]) fun j hj _ => by simp [hl ▸ (by simpa using hj : j < n)]
  have h1 : (BitString.packFixedWidth (lweModBits q) a).length = lweSecretBitLen n q := by
    simp [hl, lweSecretBitLen]
  dsimp only [unpackTorusSampleFixed, packTorusSampleFixed]
  rw [hpad, List.take_left' h1, List.drop_left' h1, List.take_of_length_le (by simp), ← hl,
    BitString.unpackFixedWidth_packFixedWidth fun x hx => lt_of_lt_of_le (ha x hx) hqpow,
    Turing.MultiTapeTM.ofBits_lowBits
      (lt_of_lt_of_le hb (by rw [pow_add]; exact Nat.mul_le_mul_right _ hqpow))]

private theorem unpackTorusSamplesFixed_torusLWEPayload {n q g m : ℕ} {samples : List (List ℕ × ℕ)}
    (hlen : samples.length = m)
    (hs : ∀ p ∈ samples, p.1.length = n ∧ (∀ x ∈ p.1, x < q) ∧ p.2 < q * 2 ^ g) :
    unpackTorusSamplesFixed n q g m (torusLWEPayload n q g m samples) = samples := by
  have hrows : BitString.listRows m (torusSampleBitLen n q g) (torusLWEPayload n q g m samples) =
      BitString.listRows m (torusSampleBitLen n q g) (packTorusSamplesFixed n q g m samples) := by
    unfold BitString.listRows torusLWEPayload
    refine List.map_congr_left fun i hi => ?_
    have hle : i * torusSampleBitLen n q g + torusSampleBitLen n q g ≤
        (packTorusSamplesFixed n q g m samples).length := by
      rw [length_packTorusSamplesFixed, torusSamplesBitLen, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (List.mem_range.mp hi)
    have hld : torusSampleBitLen n q g ≤
        ((packTorusSamplesFixed n q g m samples).drop (i * torusSampleBitLen n q g)).length := by
      rw [List.length_drop]; omega
    unfold BitString.listRow
    rw [List.drop_append_of_le_length (by omega), List.append_assoc,
      List.take_append_of_le_length hld, List.take_append_of_le_length hld]
  rw [unpackTorusSamplesFixed, hrows]
  exact unpackTorusSamplesFixed_packTorusSamplesFixed hlen hs

/-- Packing a secret candidate with `packSecretFixed` and decoding via `decodeSecretFixed`
preserves every coordinate modulo `q` (for `0 < q`). -/
theorem decodeSecretFixed_packSecretFixed_zmod {n q : ℕ} (hq : 0 < q) (s : List ℤ) (j : Fin n) :
    ((decodeSecretFixed n q (packSecretFixed n q s)).getD j.val 0 : ZMod q) =
      (s.getD j.val 0 : ZMod q) := by
  let residues := (List.range n).map fun k => (s.getD k 0 % (q : ℤ)).toNat
  have hlt : ∀ x ∈ residues, x < 2 ^ lweModBits q := fun x hx => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    have hqZ : (0 : ℤ) < q := Nat.cast_pos.mpr hq
    have := Int.emod_lt_of_pos (s.getD k 0) hqZ
    have := Int.emod_nonneg (s.getD k 0) hqZ.ne'
    exact lt_of_lt_of_le (by omega) (Nat.le_pow_clog Nat.one_lt_two q)
  have hunp : BitString.unpackFixedWidth n (lweModBits q)
      (BitString.packFixedWidth (lweModBits q) residues) = residues := by
    simpa [residues] using BitString.unpackFixedWidth_packFixedWidth hlt
  have hget : (decodeSecretFixed n q (packSecretFixed n q s)).getD j.val 0 =
      ((s.getD j.val 0 % (q : ℤ)).toNat : ℤ) := by
    change ((BitString.unpackFixedWidth n (lweModBits q)
      (BitString.packFixedWidth (lweModBits q) residues)).map Nat.cast).getD j.val 0 = _
    rw [hunp]; simp [residues, j.isLt]
  rw [hget, Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hq.ne'))]
  exact ZMod.intCast_mod (s.getD j.val 0) q

section FixedWidthPolyTime

attribute [local irreducible] encIntBin encNat encUnary

/-- Polynomial-time certificate for `lweModBits`. -/
@[fun_prop]
theorem computableInPolyTime_lweModBits {α : Type} {encIn : α ↪ List Bool} {q : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun a => lweModBits (q a)) encIn encUnary :=
  binary_clog_two.comp hq

/-- Polynomial-time certificate for `lweSecretBitLen`. -/
@[fun_prop]
theorem computableInPolyTime_lweSecretBitLen {α : Type} {encIn : α ↪ List Bool} {n q : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun a => lweSecretBitLen (n a) (q a)) encIn encUnary := by
  have _ := computableInPolyTime_lweModBits hq
  realize_ppt [lweSecretBitLen]

/-- Polynomial-time certificate for `torusSamplesBitLen`. -/
@[fun_prop]
theorem computableInPolyTime_torusSamplesBitLen {α : Type} {encIn : α ↪ List Bool}
    {n q g m : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat) (hg : ComputableInPolyTime g encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun a => torusSamplesBitLen (n a) (q a) (g a) (m a)) encIn encUnary := by
  have _ := computableInPolyTime_lweModBits hq
  realize_ppt [torusSamplesBitLen, torusSampleBitLen, lweSecretBitLen]

/-- Polynomial-time certificate for `packTorusSamplesFixed`. -/
@[fun_prop]
theorem computableInPolyTime_packTorusSamplesFixed {α : Type} {encIn : α ↪ List Bool}
    {n q g m : α → ℕ} {samples : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hs : ComputableInPolyTime samples encIn encLWESamples) :
    ComputableInPolyTime (fun a => packTorusSamplesFixed (n a) (q a) (g a) (m a) (samples a))
      encIn encBits := by
  have _ := computableInPolyTime_lweModBits hq
  realize_ppt [packTorusSamplesFixed, packTorusSampleFixed]

/-- Polynomial-time certificate for `unpackTorusSamplesFixed`. -/
@[fun_prop]
theorem computableInPolyTime_unpackTorusSamplesFixed {α : Type} {encIn : α ↪ List Bool}
    {n q g m : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun a => unpackTorusSamplesFixed (n a) (q a) (g a) (m a) (word a))
      encIn encLWESamples := by
  have _ := computableInPolyTime_lweModBits hq
  have _ := computableInPolyTime_lweSecretBitLen hn hq
  realize_ppt [unpackTorusSamplesFixed, unpackTorusSampleFixed, torusSampleBitLen]

/-- Polynomial-time certificate for `packSecretFixed`. -/
@[fun_prop]
theorem computableInPolyTime_packSecretFixed {α : Type} {encIn : α ↪ List Bool}
    {n q : α → ℕ} {s : α → List ℤ}
    (hn : ComputableInPolyTime n encIn encUnary) (hq : ComputableInPolyTime q encIn encNat)
    (hs : ComputableInPolyTime s encIn (encList encIntBin)) :
    ComputableInPolyTime (fun a => packSecretFixed (n a) (q a) (s a)) encIn encBits := by
  have hres : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun j => ((s a).getD j 0 % (q a : ℤ)).toNat)
      encIn (encList encNat) :=
    mapWithInput (encA := encUnary) (encB := encNat) (range.comp hn) <|
      intBin_emodNat'
        (listGetDWithInput (hs.comp (fst encIn encUnary)) (snd encIn encUnary) 0)
        (hq.comp (fst encIn encUnary))
  exact bitsPackFixedWidth (computableInPolyTime_lweModBits hq) hres

/-- Polynomial-time certificate for `decodeSecretFixed`. -/
@[fun_prop]
theorem computableInPolyTime_decodeSecretFixed {α : Type} {encIn : α ↪ List Bool}
    {n q : α → ℕ} {bits : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hq : ComputableInPolyTime q encIn encNat)
    (hb : ComputableInPolyTime bits encIn encBits) :
    ComputableInPolyTime (fun a => decodeSecretFixed (n a) (q a) (bits a))
      encIn (encList encIntBin) := by
  have _ := computableInPolyTime_lweModBits hq
  have _ := intBin_natCast
  realize_ppt [decodeSecretFixed]

end FixedWidthPolyTime

/-- Multi-bit decoded secret law of a fixed-width `UniformCircuitFamily` LWE solver `F` on
`samples` at parameters `(κ, n, q, g, m)`. -/
@[expose] noncomputable def quantumTorusLWESolverPMF (F : UniformCircuitFamily)
    (κ n q g m : ℕ) (samples : List (List ℕ × ℕ)) : PMF (List ℤ) :=
  let word := torusLWEInputWord κ n q g m samples
  measureOut
    ((Circuit.ofCodes (F.width word.length) (F.gates word.length)).run
      (inputState (F.width word.length) word))
    (Circuit.norm_run _ _)
    (fun y => decodeSecretFixed n q (List.ofFn y))

/-- Density-matrix event probability for a general `UniformChannelCircuitFamily` LWE solver `F`
(with mid-circuit measurements, qubit resets, and classically controlled gates) evaluated natively
via `UniformChannelCircuitFamily.measureProb` on the original `F.width` qubits. -/
@[expose] noncomputable def channelTorusLWESolverProb (F : UniformChannelCircuitFamily)
    (κ n q g m : ℕ) (samples : List (List ℕ × ℕ)) (P : List ℤ → Prop) [DecidablePred P] : ℝ :=
  F.measureProb (torusLWEInputWord κ n q g m samples)
    (Finset.univ.filter fun y => P (decodeSecretFixed n q (List.ofFn y)))

/-- Exact multi-bit secret probability preservation under `toCircuitFamily`: compiling a
`UniformChannelCircuitFamily` `F` preserves the probability of every decidable predicate `P` on
`decodeSecretFixed n q` identically, with no extra width assumptions. -/
theorem quantumTorusLWESolverPMF_toCircuitFamily_eq (F : UniformChannelCircuitFamily)
    (κ n q g m : ℕ) (samples : List (List ℕ × ℕ)) (P : List ℤ → Prop) [DecidablePred P] :
    ((quantumTorusLWESolverPMF F.toCircuitFamily κ n q g m samples).toOuterMeasure
        {raw | P raw}).toReal =
      channelTorusLWESolverProb F κ n q g m samples P := by
  set word := torusLWEInputWord κ n q g m samples
  have hsec : lweSecretBitLen n q ≤ F.width word.length :=
    (lweSecretBitLen_le_torusLWEInputLen κ n q g m).trans
      (by simpa [word, length_torusLWEInputWord] using F.le_width word.length)
  let S : Finset (Fin (F.width word.length) → Bool) :=
    Finset.univ.filter fun y => P (decodeSecretFixed n q (List.ofFn y))
  have hfilt : (Finset.univ.filter fun z : Fin (F.toCircuitFamily.width word.length) → Bool =>
        P (decodeSecretFixed n q (List.ofFn z))) =
      Finset.univ.filter fun z =>
        z ∘ Fin.castLE (F.width_le_toCircuitFamily word.length) ∈ S := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      decodeSecretFixed_ofFn_comp_castLE hsec (F.width_le_toCircuitFamily word.length) z]
  have hmeas := measureOut_toOuterMeasure_apply
    ((Circuit.ofCodes (F.toCircuitFamily.width word.length)
      (F.toCircuitFamily.gates word.length)).run
      (inputState (F.toCircuitFamily.width word.length) word))
    (Circuit.norm_run _ _) (fun z => decodeSecretFixed n q (List.ofFn z)) P
  rw [quantumTorusLWESolverPMF]
  change (measureOut _ _ _ |>.toOuterMeasure {raw | P raw}).toReal = _
  rw [hmeas, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]
  simpa only [channelTorusLWESolverProb, word, S, hfilt] using
    F.measureProb_toCircuitFamily word S

end FixedWidthLWE

/-! ### 2. Parameterized Unitary Quantum LWE Solver Interface -/

section QuantumLWESolverInterface

attribute [local irreducible] encIntBin encNat encUnary

/-- Parameterized unitary `GateCode` LWE solver interface: given context `a : α` and classical
saved coins `coins` of unary length `coinLen a`, emits a well-formed `GateCode` circuit on
`width (a, coins)` qubits taking `packTorusSamplesFixed (n a) (q a) (g a) (m a) samples` on the
leading wires and returning `decodeSecretFixed (n a) (q a)` on wires starting at `outOff`. -/
structure QuantumLWESolverCircuit {α : Type} (encCtx : α ↪ List Bool)
    (n q g m : α → ℕ) where
  /-- Unary classical saved-coin length for context `a`. -/
  coinLen : α → ℕ
  /-- Unary register width for context `a` and coin tape `coins`. -/
  width : α × List Bool → ℕ
  /-- Unary starting wire offset of the `lweSecretBitLen (n a) (q a)` output qubits. -/
  outOff : α × List Bool → ℕ
  /-- Unitary `{H, NOT, CNOT, Toffoli}` gate list for `(a, coins)`. -/
  gates : α × List Bool → List GateCode
  hcoinLen : ComputableInPolyTime coinLen encCtx encUnary
  hwidth : ComputableInPolyTime width (encProd encCtx encBits) encUnary
  houtOff : ComputableInPolyTime outOff (encProd encCtx encBits) encUnary
  hgates : ComputableInPolyTime gates (encProd encCtx encBits) (encList encGateCode)
  hin_le : ∀ a c, torusSamplesBitLen (n a) (q a) (g a) (m a) ≤ width (a, c)
  hout_le : ∀ a c, outOff (a, c) + lweSecretBitLen (n a) (q a) ≤ width (a, c)
  hwellFormed : ∀ s, ∀ g' ∈ gates s, g'.WellFormed (width s)

/-- Averaged `PMF (List ℤ)` output law of a `QuantumLWESolverCircuit` on `samples`. -/
@[expose] noncomputable def QuantumLWESolverCircuit.evalPMF {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α)
    (samples : List (List ℕ × ℕ)) : PMF (List ℤ) :=
  (BitString.uniformList (O.coinLen a)).bind fun coins =>
    let w := O.width (a, coins)
    let word := packTorusSamplesFixed (n a) (q a) (g a) (m a) samples
    measureOut ((Circuit.ofCodes w (O.gates (a, coins))).run (inputState w word))
      (Circuit.norm_run _ _)
      (fun y => decodeSecretFixed (n a) (q a) ((List.ofFn y).drop (O.outOff (a, coins))))

/-- Exact `PMF` realization of `QuantumLWESolverCircuit.evalPMF` via `IsHybridQPTOn`. -/
theorem QuantumLWESolverCircuit.isHybridQPTOn_evalPMF {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m)
    (hn : ComputableInPolyTime n encCtx encUnary) (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary) (hm : ComputableInPolyTime m encCtx encUnary) :
    IsHybridQPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => O.evalPMF p.1 p.2) := by
  let encIn := encProd encCtx encLWESamples
  let encS := encProd encIn encBits
  have hcoins : IsHybridQPTOn encIn encBits (fun p => BitString.uniformList (O.coinLen p.1)) :=
    (O.hcoinLen.comp (fst encCtx encLWESamples)).sampleList.isHybridQPTOn.congr fun p =>
      BitString.eval_sampleList (O.coinLen p.1)
  have ha' : ComputableInPolyTime (fun s : (α × List (List ℕ × ℕ)) × List Bool => s.1.1)
      encS encCtx := (fst encCtx encLWESamples).comp (fst encIn encBits)
  have hac := ha'.prod (snd encIn encBits)
  have hinit := computableInPolyTime_packTorusSamplesFixed (hn.comp ha') (hq.comp ha') (hg.comp ha')
    (hm.comp ha') ((snd encCtx encLWESamples).comp (fst encIn encBits))
  have hdec := computableInPolyTime_decodeSecretFixed (hn.comp (ha'.comp (fst encS encBits)))
    (hq.comp (ha'.comp (fst encS encBits)))
    (bitsDropWithInput (snd encS encBits) ((O.houtOff.comp hac).comp (fst encS encBits)))
  have hbody := IsHybridQPTOn.measureCircuitOut (input := encS) (output := encList encIntBin)
    (width := fun s : (α × List (List ℕ × ℕ)) × List Bool => O.width (s.1.1, s.2))
    (gates := fun s : (α × List (List ℕ × ℕ)) × List Bool => O.gates (s.1.1, s.2))
    (init := fun s : (α × List (List ℕ × ℕ)) × List Bool =>
      packTorusSamplesFixed (n s.1.1) (q s.1.1) (g s.1.1) (m s.1.1) s.1.2)
    (decode := fun (s : (α × List (List ℕ × ℕ)) × List Bool) bits =>
      decodeSecretFixed (n s.1.1) (q s.1.1) (bits.drop (O.outOff (s.1.1, s.2))))
    (O.hwidth.comp hac) (O.hgates.comp hac) hinit
    (fun s => by simpa [length_packTorusSamplesFixed] using O.hin_le s.1.1 s.2)
    (fun s => O.hwellFormed (s.1.1, s.2)) hdec
  exact (hcoins.bind_with hbody).congr fun _ => rfl

private theorem eval_sampleOutput_inputState {w : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed w) (word : List Bool) :
    ProbComp.eval (Cslib.Complexity.QuantumContraction.sampleOutput gs
      (List.ofFn (inputState w word))) =
      (Circuit.measure (Circuit.ofCodes w gs) (inputState w word)).map List.ofFn := by
  have h := Cslib.Complexity.QuantumContraction.eval_sampleOutput
    (gs := gs) (X := List.ofFn (inputState w word)) (by simpa using hgs)
  have hrew : ∀ (n : ℕ), n = w →
      (Circuit.measure (Circuit.ofCodes n gs)
        (inputState n (List.ofFn (inputState w word)))).map List.ofFn =
      (Circuit.measure (Circuit.ofCodes w gs) (inputState w word)).map List.ofFn := by
    rintro _ rfl
    congr 2
    funext i
    simp [inputState]
  exact h.trans (hrew _ List.length_ofFn)

/-- Semantic `ProbComp` realization of `QuantumLWESolverCircuit.evalPMF` at any fixed context `a`,
enabling reuse of `ProbComp`-indexed semantic LWE and `BDD` bounds. -/
theorem exists_probComp_eval_eq_quantumLWESolver {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α) :
    ∃ W : List (List ℕ × ℕ) → ProbComp (List ℤ),
      ∀ samples, ProbComp.eval (W samples) = O.evalPMF a samples := by
  let rawProg (samples : List (List ℕ × ℕ)) (coins : List Bool) : ProbComp (List ℤ) :=
    let w := O.width (a, coins)
    let word := packTorusSamplesFixed (n a) (q a) (g a) (m a) samples
    (fun bits => decodeSecretFixed (n a) (q a) (bits.drop (O.outOff (a, coins)))) <$>
      Cslib.Complexity.QuantumContraction.sampleOutput (O.gates (a, coins))
        (List.ofFn (inputState w word))
  refine ⟨fun samples => BitString.sampleList (O.coinLen a) >>= rawProg samples, fun samples => ?_⟩
  rw [ProbComp.eval_bind, BitString.eval_sampleList, QuantumLWESolverCircuit.evalPMF]
  refine congrArg _ (funext fun coins => ?_)
  rw [ProbComp.eval_map, eval_sampleOutput_inputState (O.hwellFormed (a, coins)), PMF.map_comp]
  rfl

/-- Semantic `ProbComp` realization of `quantumTorusLWESolverPMF F` at any fixed parameters. -/
theorem exists_probComp_eval_eq_quantumTorusLWESolverPMF (F : UniformCircuitFamily)
    (κ n q g m : ℕ) :
    ∃ W : List (List ℕ × ℕ) → ProbComp (List ℤ),
      ∀ samples, ProbComp.eval (W samples) = quantumTorusLWESolverPMF F κ n q g m samples := by
  refine ⟨fun samples =>
      let word := torusLWEInputWord κ n q g m samples
      decodeSecretFixed n q <$>
        Cslib.Complexity.QuantumContraction.sampleOutput (F.gates word.length)
          (List.ofFn (inputState (F.width word.length) word)),
    fun samples => ?_⟩
  rw [ProbComp.eval_map, eval_sampleOutput_inputState (F.wellFormed _), PMF.map_comp]
  rfl

private theorem decodeSecretFixed_drop_glue_blockEmb {n q L w W : ℕ} (h : L + w ≤ W)
    (hsec : lweSecretBitLen n q ≤ w) (z : Fin w → Bool) (X : Fin W → Bool) :
    decodeSecretFixed n q ((List.ofFn (glue (blockEmb L h) z X)).drop L) =
      decodeSecretFixed n q (List.ofFn z) := by
  rw [← decodeSecretFixed_take, ← decodeSecretFixed_take n q (List.ofFn z)]
  congr 1
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  have hj' : j < lweSecretBitLen n q := by simp at hj; omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, glue_blockEmb_apply,
    show L ≤ L + j ∧ L + j < L + w by omega]
  exact congrArg z (Fin.ext (by simp))

/-- Wrap a fixed-width `UniformCircuitFamily` `F` (at output grid depth `gOut`) with an arbitrary
polynomial-time sample preprocessor `sampleMap` into a zero-coin `QuantumLWESolverCircuit`. -/
theorem exists_quantumLWESolverCircuit_of_uniformCircuitFamily {α : Type} {encCtx : α ↪ List Bool}
    {κ n q g gOut m : α → ℕ} {sampleMap : α → List (List ℕ × ℕ) → List (List ℕ × ℕ)}
    (hκ : ComputableInPolyTime κ encCtx encUnary) (hn : ComputableInPolyTime n encCtx encUnary)
    (hq : ComputableInPolyTime q encCtx encNat) (hg : ComputableInPolyTime g encCtx encUnary)
    (hgOut : ComputableInPolyTime gOut encCtx encUnary)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (hmap : ComputableInPolyTime (fun p : α × List (List ℕ × ℕ) => sampleMap p.1 p.2)
      (encProd encCtx encLWESamples) encLWESamples)
    (F : UniformCircuitFamily) :
    ∃ O : QuantumLWESolverCircuit encCtx n q g m,
      (∀ a, O.coinLen a = 0) ∧
      ∀ a samples,
        samples.length = m a →
        (∀ p ∈ samples, p.1.length = n a ∧ (∀ x ∈ p.1, x < q a) ∧ p.2 < q a * 2 ^ g a) →
        O.evalPMF a samples =
          quantumTorusLWESolverPMF F (κ a) (n a) (q a) (gOut a) (m a) (sampleMap a samples) := by
  have hL := computableInPolyTime_torusSamplesBitLen hn hq hg hm
  have hLin : ComputableInPolyTime
      (fun a => torusLWEInputLen (κ a) (n a) (q a) (gOut a) (m a)) encCtx encUnary := by
    have _ := unary_max' (computableInPolyTime_torusSamplesBitLen hn hq hgOut hm)
      (computableInPolyTime_lweSecretBitLen hn hq)
    realize_ppt [torusLWEInputLen, torusLWEPayloadLen]
  have ha := fst encCtx encBits
  let prepWord (p : α × List Bool) : List Bool :=
    torusLWEInputWord (κ p.1) (n p.1) (q p.1) (gOut p.1) (m p.1)
      (sampleMap p.1 (unpackTorusSamplesFixed (n p.1) (q p.1) (g p.1) (m p.1) p.2))
  have hprepFn : ComputableInPolyTime prepWord (encProd encCtx encBits) encBits := by
    have _ := computableInPolyTime_lweSecretBitLen (hn.comp ha) (hq.comp ha)
    have hraw := computableInPolyTime_packTorusSamplesFixed (hn.comp ha) (hq.comp ha)
      (hgOut.comp ha) (hm.comp ha) (hmap.comp (ha.prod
        (computableInPolyTime_unpackTorusSamplesFixed (hn.comp ha) (hq.comp ha) (hg.comp ha)
          (hm.comp ha) (snd encCtx encBits))))
    exact ((hκ.comp ha).prod
      (bitsAppend hraw ((bitsReplicate false).comp (by realize_ppt)))).encoding_comp
  obtain ⟨wPrep, prep, -, hwPrep, hprep, hlePrep, -, hclsPrep, hPrepKet⟩ :=
    exists_reversibleXorFamily_param hL (F.computableInPolyTime_width.comp hLin) hprepFn
  have hsh : ComputableInPolyTime (fun s : α × List Bool =>
      (F.gates (torusLWEInputLen (κ s.1) (n s.1) (q s.1) (gOut s.1) (m s.1))).map
        (GateCode.shift (torusSamplesBitLen (n s.1) (q s.1) (g s.1) (m s.1))))
      (encProd encCtx encBits) (encList encGateCode) := by
    have _ := hL.comp ha
    have _ := (F.computableInPolyTime_gates.comp hLin).comp ha
    polytime [GateCode.shift, GateCode.relabel]
  refine ⟨⟨fun _ => 0, fun s => wPrep s.1,
      fun s => torusSamplesBitLen (n s.1) (q s.1) (g s.1) (m s.1),
      fun s => prep s.1 ++
        (F.gates (torusLWEInputLen (κ s.1) (n s.1) (q s.1) (gOut s.1) (m s.1))).map
          (GateCode.shift (torusSamplesBitLen (n s.1) (q s.1) (g s.1) (m s.1))),
      const 0, hwPrep.comp ha, hL.comp ha, (listAppend encGateCode).comp ((hprep.comp ha).prod hsh),
      fun a _ => (Nat.le_add_right _ _).trans (hlePrep a),
      fun a _ => (Nat.add_le_add_left
        ((lweSecretBitLen_le_torusLWEInputLen ..).trans (F.le_width _)) _).trans (hlePrep a),
      fun s g' hg' => (List.mem_append.mp hg').elim (fun h => (hclsPrep s.1 g' h).2) fun h => by
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp h
        exact (F.wellFormed _ g₀ hg₀).shift (hlePrep s.1)⟩,
    fun _ => rfl, fun a samples hlen hbounds => ?_⟩
  rw [QuantumLWESolverCircuit.evalPMF]
  simp only [BitString.uniformList_zero, PMF.pure_bind]
  have hstep := measureOut_prep_shift_drop_eq (hlePrep a) (hclsPrep a) (F.wellFormed _)
    (f := fun w => prepWord (a, w)) (hPrepKet a (wPrep a) le_rfl)
    (packTorusSamplesFixed (n a) (q a) (g a) (m a) samples) (length_packTorusSamplesFixed ..)
    (decodeSecretFixed (n a) (q a)) (decodeSecretFixed_drop_glue_blockEmb (hlePrep a)
      ((lweSecretBitLen_le_torusLWEInputLen ..).trans (F.le_width _)))
  rw [show prepWord (a, packTorusSamplesFixed (n a) (q a) (g a) (m a) samples) =
      torusLWEInputWord (κ a) (n a) (q a) (gOut a) (m a) (sampleMap a samples) by
    simp only [prepWord, unpackTorusSamplesFixed_packTorusSamplesFixed hlen hbounds]] at hstep
  refine hstep.trans ?_
  dsimp only [quantumTorusLWESolverPMF, measureOut]
  rw [← Circuit.measure]
  have hlenW := length_torusLWEInputWord (κ a) (n a) (q a) (gOut a) (m a) (sampleMap a samples)
  generalize (torusLWEInputWord (κ a) (n a) (q a) (gOut a) (m a) (sampleMap a samples)).length = L'
    at hlenW ⊢
  subst hlenW
  rfl

/-- Exact classical-to-quantum recovery for multi-bit `IsPPTOn` search-LWE solvers: any strict-PPT
solver `W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)` compiles to a fixed-width
`UniformCircuitFamily` `F` whose decoded secret distribution agrees modulo `q` identically with `W`
on every `(κ, samples)` meeting the fixed-width bounds. -/
theorem exists_quantumTorusLWESolver_of_isPPTOn {n q g m : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hg : ComputableInPolyTime g encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    ∃ F : UniformCircuitFamily,
      ∀ (κ : ℕ) (samples : List (List ℕ × ℕ)),
        0 < q κ → samples.length = m κ →
        (∀ p ∈ samples, p.1.length = n κ ∧ (∀ x ∈ p.1, x < q κ) ∧ p.2 < q κ * 2 ^ g κ) →
        ∀ s : Fin (n κ) → ZMod (q κ),
          (quantumTorusLWESolverPMF F κ (n κ) (q κ) (g κ) (m κ) samples).map
              (fun raw => decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) =
            (ProbComp.eval (W κ samples)).map
              (fun raw => decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) := by
  let decPair : Decoder (encProd encUnary encBits) := Decoder.pair Decoder.unary Decoder.bits
  have hdec_pt := decPair.computableInPolyTime
  let κOf (w : List Bool) : ℕ := (decPair.decode w).1
  let sampsOf (w : List Bool) : List (List ℕ × ℕ) :=
    unpackTorusSamplesFixed (n (κOf w)) (q (κOf w)) (g (κOf w)) (m (κOf w)) (decPair.decode w).2
  have hκOf : ComputableInPolyTime κOf encBits encUnary := (fst encUnary encBits).comp hdec_pt
  have hsampsOf := computableInPolyTime_unpackTorusSamplesFixed (hn.comp hκOf) (hq.comp hκOf)
    (hg.comp hκOf) (hm.comp hκOf) ((snd encUnary encBits).comp hdec_pt)
  have hWbits : IsPPTOn encBits encBits
      (fun w => packSecretFixed (n (κOf w)) (q (κOf w)) <$> W (κOf w) (sampsOf w)) :=
    (hW.preprocess (hκOf.prod hsampsOf)).map_with
      (computableInPolyTime_packSecretFixed (hn.comp (hκOf.comp (fst encBits _)))
        (hq.comp (hκOf.comp (fst encBits _))) (snd encBits _))
  obtain ⟨F, -, hF⟩ := exists_uniformCircuitFamily_of_isPPTOn hWbits (id' (encIn := encUnary))
  refine ⟨F, fun κ samples hq0 hlen hbounds s => ?_⟩
  set word := torusLWEInputWord κ (n κ) (q κ) (g κ) (m κ) samples
  have hdec_eq := decPair.decode_enc (κ, torusLWEPayload (n κ) (q κ) (g κ) (m κ) samples)
  have hs_eq : sampsOf word = samples := by
    simp only [sampsOf, κOf, word, torusLWEInputWord, hdec_eq]
    exact unpackTorusSamplesFixed_torusLWEPayload hlen hbounds
  have hsec_le : lweSecretBitLen (n κ) (q κ) ≤ word.length := by
    simpa [word, length_torusLWEInputWord] using lweSecretBitLen_le_torusLWEInputLen κ (n κ) (q κ)
      (g κ) (m κ)
  let pred (bits : List Bool) : Bool :=
    decide (∀ j : Fin (n κ), ((decodeSecretFixed (n κ) (q κ) bits).getD j.val 0 : ZMod (q κ)) = s j)
  have hmap := congrArg (PMF.map pred) (hF word)
  simp only [PMF.map_comp, Function.comp_def, ProbComp.eval_map,
    show κOf word = κ from congrArg Prod.fst hdec_eq, hs_eq] at hmap
  have hlhs (y : Fin (F.width word.length) → Bool) :
      pred (List.ofFn fun i : Fin word.length => readBit y i.val) =
        decide (∀ j : Fin (n κ),
          ((decodeSecretFixed (n κ) (q κ) (List.ofFn y)).getD j.val 0 : ZMod (q κ)) = s j) := by
    have hread : (List.ofFn fun i : Fin word.length => readBit y i.val) =
        List.ofFn (y ∘ Fin.castLE (F.le_width word.length)) :=
      congrArg List.ofFn (funext fun i => readBit_of_lt y (lt_of_lt_of_le i.isLt (F.le_width _)))
    simp only [pred, hread, decodeSecretFixed_ofFn_comp_castLE hsec_le (F.le_width word.length) y]
  have hrhs (raw : List ℤ) :
      pred (List.ofFn (BitString.ofList word.length (packSecretFixed (n κ) (q κ) raw))) =
        decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j) := by
    have hlen_pack : (packSecretFixed (n κ) (q κ) raw).length = lweSecretBitLen (n κ) (q κ) := by
      simp [packSecretFixed, lweSecretBitLen]
    have htake : (List.ofFn (BitString.ofList word.length
        (packSecretFixed (n κ) (q κ) raw))).take (lweSecretBitLen (n κ) (q κ)) =
        packSecretFixed (n κ) (q κ) raw :=
      List.ext_getElem (by
          rw [List.length_take, List.length_ofFn, Nat.min_eq_left hsec_le, hlen_pack])
        fun i hi _ => by
          have hi' : i < lweSecretBitLen (n κ) (q κ) := by
            simpa [Nat.min_eq_left hsec_le] using hi
          rw [List.getElem_take, List.getElem_ofFn]
          exact List.getD_eq_getElem _ _ (by omega)
    simp only [pred, ← decodeSecretFixed_take (n κ) (q κ) (List.ofFn _), htake,
      decodeSecretFixed_packSecretFixed_zmod hq0 raw]
  simpa only [quantumTorusLWESolverPMF, measureOut, Circuit.measure, PMF.map_comp,
    Function.comp_def, hlhs, hrhs] using hmap

end QuantumLWESolverInterface

end Cslib.Crypto

end
