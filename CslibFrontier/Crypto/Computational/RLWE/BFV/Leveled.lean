/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Game

import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind

/-!
# Leveled Circuits and Decryption Failure for Scale-Invariant BFV

Defines and analyzes multi-gate arithmetic circuit evaluation for scale-invariant BFV (background:
[Brakerski2012], [FanVercauteren2012]). Circuits are the straight-line programs
`Cslib.Circuits.Circuit` over `circuitSignature d t m`: the arithmetic basis
`Cslib.Circuits.ArithOp` over plaintexts `Negacyclic (ZMod t) d` (addition, multiplication,
plaintext constants) together with `m` Galois automorphisms. One circuit is read under three
interpretations: `plainInterpretation` (plaintext semantics), `ctInterpretation` (homomorphic
evaluation by the single-gate operations of `CslibFrontier.Crypto.Computational.RLWE.BFV.Basic`
and `CslibFrontier.Crypto.Computational.RLWE.BFV`), and `noiseInterpretation` (a worst-case noise
bound in `ℕ`):

* each input carries its own bound and plaintext constants are noiseless trivial ciphertexts;
* addition adds the operand bounds plus the wrap-around term `q % t`;
* multiplication takes `⌊tensorNoiseBound⌋₊` plus the relinearization noise
  `ksLen * d * (2 ^ b - 1) * kskBd` (the integer noise is at most the floor of the rational bound);
* an automorphism adds the key-switching noise and `q % t`.

Under valid keys, if every input ciphertext has noise at most its bound, then every wire of every
program carries a ciphertext whose noise is at most the wire's bound, with no side condition on
the circuit. The single-gate multiplication theorem asks for operand noise below `q / 2`. A
product whose bound is below `q / 2` has such operands, because `tensorNoiseBound` is at least the
sum of the operand bounds (`add_le_tensorNoiseBound`); and a bound of at least `q / 2` holds for
every ciphertext, because every phase has a representative with coefficients of magnitude at most
`q / 2`. When the bound of an output passes the decryption guard
`2 * (t * B + (q % t) * (t - 1)) < q`, the output decrypts to its plaintext value. A sampled-noise
game then bounds the probability of a decryption failure by the sum of the active tail
probabilities that the secret, input noise, or key errors leave their bounds (collapsing to `0`
on subsingleton regimes `o = 0`, `d = 0`, or `t = 1`).

## Scope

* `BGV.Circuit` and `CKKS.Circuit` are expression trees indexed by a level of a descending modulus
  chain, switching modulus (or rescaling) after each multiplication. Scale-invariant BFV stays at
  one modulus `q`, so no level index is needed and circuits reuse `Cslib.Circuits`: subcircuits
  can be shared, circuits can have several outputs, and formulas (`Cslib.Circuits.Formula`) embed
  by `Formula.toCircuit`.
* The automorphism table `auts : Fin m → {k // Odd k ∧ k.Coprime d}` has one key-switching key
  per entry, so a circuit uses finitely many keys and the game samples all of them.
* Deterministic correctness uses the unsigned base-`2 ^ b` relinearization and key switching of
  `RLWE.BFV`, with worst-case noise bounds. The failure game takes the tail probabilities `δ_s`,
  `δ_in`, `δ_rlk`, `δ_aut` of the secret, input-noise, and key-error laws as inputs; it does not
  cover RNS variants, bootstrapping, sub-Gaussian concentration, public-key encryption, or
  security. No theorem of a cited paper is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.LeveledParams`: gadget parameters and key bounds at modulus `q`.
* `Cslib.Crypto.RLWE.BFV.CircuitOp`, `Cslib.Crypto.RLWE.BFV.circuitSignature`: arithmetic and
  automorphism gates.
* `Cslib.Crypto.RLWE.BFV.plainInterpretation`, `Cslib.Crypto.RLWE.BFV.ctInterpretation`,
  `Cslib.Crypto.RLWE.BFV.noiseInterpretation`: plaintext semantics, homomorphic evaluation, and
  noise bound.
* `Cslib.Crypto.RLWE.BFV.LeveledParams.ValidKeys`: valid evaluation keys.
* `Cslib.Crypto.RLWE.BFV.circuitDecodeErrorGame`: sampled-noise decryption-failure game.

## Main results

* `Cslib.Crypto.RLWE.BFV.gate_phase_and_noise_le`: single-gate phase invariant and noise bound.
* `Cslib.Crypto.RLWE.BFV.program_trace_phase_and_noise_le`: phase invariant and noise bound on
  every wire of a program.
* `Cslib.Crypto.RLWE.BFV.decrypt_circuit_eval`: decryption correctness of circuit outputs.
* `Cslib.Crypto.RLWE.BFV.toOuterMeasure_circuitDecodeErrorGame_le`: shared outer-measure tail
  bound peeling all seven `PMF.bind` layers of `circuitDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_circuitDecodeErrorGame_le`: guarded decryption-failure
  probability bound collapsing to `0` when `o = 0`, `d = 0`, or `t = 1` and dropping `δ_in` /
  `δ_aut` when `n = 0` / `m = 0`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012: scale-invariant encryption at a single modulus.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144: the ring variant with relinearization
  and its multiplicative noise growth.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open scoped NNReal ENNReal

/-! ### Parameters, gates, and interpretations -/

/-- Gadget parameters and key bounds for leveled BFV evaluation at the single modulus `q`:
base-`2 ^ b` key-switching digits of length `ksLen` covering `q`, and `ℓ_∞` bounds on the
key-switching-key errors and on the integer secret. -/
structure LeveledParams (q : ℕ) where
  /-- Gadget digit bit-width. -/
  b : ℕ
  /-- Gadget decomposition length. -/
  ksLen : ℕ
  /-- `ℓ_∞` bound on relinearization- and automorphism-key errors. -/
  kskBd : ℕ
  /-- `ℓ_∞` bound on the integer secret. -/
  secretBd : ℕ
  /-- The base-`2 ^ b` decomposition of length `ksLen` covers `q`. -/
  hq_decomp : q ≤ 2 ^ (ksLen * b)

/-- Gates of leveled BFV circuits over plaintexts `Negacyclic (ZMod t) d`: the arithmetic basis,
and the automorphism with the `j`-th exponent of a table of `m` Galois exponents. -/
inductive CircuitOp (d t m : ℕ) : Type
  /-- Addition, multiplication, or a plaintext constant. -/
  | arith (op : ArithOp (Negacyclic (ZMod t) d))
  /-- Galois automorphism with the `j`-th exponent of the table. -/
  | automorph (j : Fin m)

/-- Signature of leveled BFV circuits: arithmetic gates keep their arity, automorphisms are
unary. -/
abbrev circuitSignature (d t m : ℕ) : Signature where
  Op := CircuitOp d t m
  Arity
    | .arith op => ArithOp.arity _ op
    | .automorph _ => 1

variable {d t m : ℕ}

/-- Plaintext semantics: the arithmetic basis on `Negacyclic (ZMod t) d`, and `τ_k` for the
`j`-th exponent `k` of `auts`. -/
@[expose] def plainInterpretation (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) :
    Interpretation (circuitSignature d t m) (Negacyclic (ZMod t) d)
  | .arith op, x => arithInterpretation _ op x
  | .automorph j, x => galoisAutomorph (auts j).val (auts j).property.1 (x 0)

/-- Homomorphic evaluation: ciphertext addition, `BFV.mul` with relinearization key `rlk`,
constants as `trivialCt`, and automorphism `j` key-switched with `autk j`. Every gate output is
materialized via `RLWE.materializeCiphertext` so evaluating shared DAG subcircuits does not stack
unmemoized `Fin d` coefficient closures. -/
@[expose] def ctInterpretation {q : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (rlk : KeySwitchKey d q P.ksLen)
    (autk : Fin m → KeySwitchKey d q P.ksLen) :
    Interpretation (circuitSignature d t m) (Ciphertext d q)
  | .arith .add, x => materializeCiphertext (x 0 + x 1)
  | .arith .mul, x => materializeCiphertext (BFV.mul t P.b P.ksLen rlk (x 0) (x 1))
  | .arith (.const msg), _ => materializeCiphertext (trivialCt t (plainLift msg))
  | .automorph j, x =>
      materializeCiphertext
        (automorphKeySwitch P.b P.ksLen (auts j).val (auts j).property.1 (autk j) (x 0))

/-- Worst-case `ℓ_∞` noise bound in `ℕ`: `B₁ + B₂ + q % t` for addition,
`mulNoise` for multiplication, `0` for constants, and key-switching noise plus `q % t` for
automorphisms. -/
@[expose] def noiseInterpretation {q : ℕ} (P : LeveledParams q) :
    Interpretation (circuitSignature d t m) ℕ
  | .arith .add, B => B 0 + B 1 + q % t
  | .arith .mul, B => mulNoise d t q P.b P.ksLen P.kskBd P.secretBd (B 0) (B 1)
  | .arith (.const _), _ => 0
  | .automorph _, B => B 0 + P.ksLen * d * (2 ^ P.b - 1) * P.kskBd + q % t

/-- Valid evaluation keys for the integer secret `s`: `s` is `secretBd`-bounded, `rlk` switches
`s ^ 2` to `s`, and `autk j` switches `τ_{k_j}(s)` to `s`, all with `kskBd`-bounded integer
errors. -/
structure LeveledParams.ValidKeys {q : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (s : Negacyclic ℤ d)
    (rlk : KeySwitchKey d q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (autk : Fin m → KeySwitchKey d q P.ksLen) (e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d) :
    Prop where
  /-- The secret is `secretBd`-bounded. -/
  secret_le : ∀ i, |s.coeffs i| ≤ P.secretBd
  /-- `rlk` switches `s ^ 2` to `s` with errors `e_rlk`. -/
  rlk_isKSK : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk
  /-- The relinearization-key errors are `kskBd`-bounded. -/
  rlk_err_le : ∀ r i, |(e_rlk r).coeffs i| ≤ P.kskBd
  /-- `autk j` switches `τ_{k_j}(s)` to `s` with errors `e_aut j`. -/
  aut_isKSK : ∀ j, IsKSK P.b (castPoly s)
    (galoisAutomorph (auts j).val (auts j).property.1 (castPoly s)) (autk j) (e_aut j)
  /-- The automorphism-key errors are `kskBd`-bounded. -/
  aut_err_le : ∀ j r i, |(e_aut j r).coeffs i| ≤ P.kskBd

/-! ### Noise invariant and correctness -/

/-- One gate preserves the phase invariant: if its operands encrypt their plaintext values with
noise at most their bounds, its output encrypts the gate's plaintext value with noise at most the
gate's bound. A multiplication whose bound is below `q / 2` has operand bounds below `q / 2`, as
`mul_phase_and_noise_le` requires; otherwise its bound holds for every ciphertext. -/
theorem gate_phase_and_noise_le {q : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) {s : Negacyclic ℤ d}
    {rlk : KeySwitchKey d q P.ksLen} {e_rlk : Fin P.ksLen → Negacyclic ℤ d}
    {autk : Fin m → KeySwitchKey d q P.ksLen} {e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d}
    (hkeys : P.ValidKeys auts s rlk e_rlk autk e_aut) (op : CircuitOp d t m)
    (cts : Fin ((circuitSignature d t m).Arity op) → Ciphertext d q)
    (ms : Fin ((circuitSignature d t m).Arity op) → Negacyclic (ZMod t) d)
    (B : Fin ((circuitSignature d t m).Arity op) → ℕ)
    (h : ∀ a, ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (cts a) (plainLift (ms a)) v ∧ ∀ i, |v.coeffs i| ≤ B a) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (ctInterpretation P auts rlk autk op cts)
        (plainLift (plainInterpretation auts op ms)) v ∧
      ∀ i, |v.coeffs i| ≤ noiseInterpretation P op B := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · exact ⟨0, Negacyclic.ext (funext fun i => i.elim0), fun i => i.elim0⟩
  rcases op with (_ | _ | msg) | j
  · obtain ⟨v₁, hph₁, hv₁⟩ := h 0
    obtain ⟨v₂, hph₂, hv₂⟩ := h 1
    rw [ctInterpretation, materializeCiphertext_eq]
    exact ⟨_, phase_add_noise_le _ _ _ _ _ v₁ v₂ hph₁ hph₂ hv₁ hv₂⟩
  · rw [ctInterpretation, materializeCiphertext_eq]
    exact mul_phaseRel_le P.b P.ksLen P.kskBd P.secretBd (B 0) (B 1) P.hq_decomp s
      hkeys.secret_le rlk e_rlk hkeys.rlk_isKSK hkeys.rlk_err_le (h 0) (h 1)
  · refine ⟨0, ?_, fun i => by simp [noiseInterpretation]⟩
    simp [ctInterpretation, materializeCiphertext_eq, plainInterpretation, arithInterpretation,
      PhaseRel]
  · obtain ⟨v, hph, hv⟩ := h 0
    rw [ctInterpretation, materializeCiphertext_eq]
    exact automorphKeySwitch_phase_and_noise_le P.b P.ksLen P.kskBd _ P.hq_decomp _
      (auts j).property.1 (auts j).property.2 (castPoly s) (autk j) (e_aut j) (hkeys.aut_isKSK j)
      (hkeys.aut_err_le j) _ _ v hph hv

/-- **Noise invariant of homomorphic evaluation**: under valid keys, if every input ciphertext
`cts idx` has phase `Δ • plainLift (inputs idx) + v` with `‖v‖_∞ ≤ B idx`, then every wire `w` of
a program carries a ciphertext with phase `Δ • plainLift m + v`, where `m` is the wire's plaintext
value and `‖v‖_∞` is at most the wire's noise bound. The statement has content on the wires whose
bound is below `q / 2`; a bound of at least `q / 2` holds for every ciphertext. -/
theorem program_trace_phase_and_noise_le {q n g : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) {s : Negacyclic ℤ d}
    {rlk : KeySwitchKey d q P.ksLen} {e_rlk : Fin P.ksLen → Negacyclic ℤ d}
    {autk : Fin m → KeySwitchKey d q P.ksLen} {e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d}
    (hkeys : P.ValidKeys auts s rlk e_rlk autk e_aut)
    {inputs : Fin n → Negacyclic (ZMod t) d} {cts : Fin n → Ciphertext d q} {B : Fin n → ℕ}
    (hin : ∀ idx, ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (cts idx) (plainLift (inputs idx)) v ∧ ∀ i, |v.coeffs i| ≤ B idx)
    (p : Program (circuitSignature d t m) n g) (w : Wire n g) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (p.trace (ctInterpretation P auts rlk autk) cts w)
        (plainLift (p.trace (plainInterpretation auts) inputs w)) v ∧
      ∀ i, |v.coeffs i| ≤ p.trace (noiseInterpretation P) B w := by
  induction w using p.wire_induction with
  | input i => exact hin i
  | gate k ih =>
    rw [p.trace_gate, p.trace_gate, p.trace_gate]
    exact gate_phase_and_noise_le P auts hkeys _ _ _ _ ih

/-- **Decryption correctness of circuit outputs**: under valid keys and input ciphertexts with
noise at most `B idx`, an output `j` whose noise bound `B_out` satisfies
`2 * (t * B_out + (q % t) * (t - 1)) < q` decrypts to its plaintext value. -/
theorem decrypt_circuit_eval {q n o : ℕ} [NeZero t] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) {s : Negacyclic ℤ d}
    {rlk : KeySwitchKey d q P.ksLen} {e_rlk : Fin P.ksLen → Negacyclic ℤ d}
    {autk : Fin m → KeySwitchKey d q P.ksLen} {e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d}
    (hkeys : P.ValidKeys auts s rlk e_rlk autk e_aut)
    {inputs : Fin n → Negacyclic (ZMod t) d} {cts : Fin n → Ciphertext d q} {B : Fin n → ℕ}
    (hin : ∀ idx, ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (cts idx) (plainLift (inputs idx)) v ∧ ∀ i, |v.coeffs i| ≤ B idx)
    (c : Circuit (circuitSignature d t m) n o) (j : Fin o)
    (hdec : 2 * (t * c.eval (noiseInterpretation P) B j + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (c.eval (ctInterpretation P auts rlk autk) cts j) =
      c.eval (plainInterpretation auts) inputs j := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨v, hph, hv⟩ := program_trace_phase_and_noise_le P auts hkeys hin c.program
    (c.outputs j)
  exact decrypt_correct_of_nat_bound _ _ _ v hph hv hdec

/-! ### Sampled-noise decryption failure -/

/-- Sampled-noise decryption-failure game for a BFV circuit: samples an integer secret, fresh
encryptions of `inputs` with uniform masks and sampled noise, and relinearization and automorphism
keys with uniform masks and sampled integer errors, evaluates `c`, and reports whether some output
decrypts to a value other than its plaintext value. -/
@[expose] noncomputable def circuitDecodeErrorGame {q n o : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (secretLaw : PMF (Negacyclic ℤ d))
    (inErrLaw : PMF (Fin n → Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin P.ksLen → Negacyclic ℤ d))
    (autErrLaw : PMF (Fin m → Fin P.ksLen → Negacyclic ℤ d))
    (inputs : Fin n → Negacyclic (ZMod t) d) (c : Circuit (circuitSignature d t m) n o) :
    Game := do
  let s ← secretLaw
  let a_in ← Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)
  let v_in ← inErrLaw
  let a_rlk ← Probability.PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod q) d)
  let e_rlk ← rlkErrLaw
  let a_aut ← Probability.PMF.uniformOfFintype (Fin m → Fin P.ksLen → Negacyclic (ZMod q) d)
  let e_aut ← autErrLaw
  let sq : Negacyclic (ZMod q) d := castPoly s
  let rlk := kskEncrypt P.b sq (sq ^ 2) a_rlk e_rlk
  let autk j := kskEncrypt P.b sq (galoisAutomorph (auts j).val (auts j).property.1 sq)
    (a_aut j) (e_aut j)
  let cts idx := encrypt t sq (a_in idx) (v_in idx) (inputs idx)
  pure (decide (∃ j, decrypt t sq (c.eval (ctInterpretation P auts rlk autk) cts j) ≠
    c.eval (plainInterpretation auts) inputs j))

private theorem succProbability_circuitDecodeErrorGame_zero_outputs {q n : ℕ} [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin P.ksLen → Negacyclic ℤ d))
    (autErrLaw : PMF (Fin m → Fin P.ksLen → Negacyclic ℤ d))
    (inputs : Fin n → Negacyclic (ZMod t) d) (c : Circuit (circuitSignature d t m) n 0) :
    (circuitDecodeErrorGame P auts secretLaw inErrLaw rlkErrLaw autErrLaw inputs c).succProbability
      = 0 := by
  have hpure : circuitDecodeErrorGame P auts secretLaw inErrLaw rlkErrLaw autErrLaw inputs c =
      PMF.pure false := by
    unfold circuitDecodeErrorGame
    simp
  simp [Game.succProbability, hpure]

private theorem succProbability_circuitDecodeErrorGame_eq_zero_of_subsingleton
    {q n o : ℕ} [NeZero q] [Subsingleton (Negacyclic (ZMod t) d)]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin P.ksLen → Negacyclic ℤ d))
    (autErrLaw : PMF (Fin m → Fin P.ksLen → Negacyclic ℤ d))
    (inputs : Fin n → Negacyclic (ZMod t) d) (c : Circuit (circuitSignature d t m) n o) :
    (circuitDecodeErrorGame P auts secretLaw inErrLaw rlkErrLaw autErrLaw inputs c).succProbability
      = 0 := by
  have hpure : circuitDecodeErrorGame P auts secretLaw inErrLaw rlkErrLaw autErrLaw inputs c =
      PMF.pure false := by
    unfold circuitDecodeErrorGame
    have hfalse : ∀ (s : Negacyclic ℤ d) (a_in : Fin n → Negacyclic (ZMod q) d)
        (v_in : Fin n → Negacyclic ℤ d) (a_rlk : Fin P.ksLen → Negacyclic (ZMod q) d)
        (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
        (a_aut : Fin m → Fin P.ksLen → Negacyclic (ZMod q) d)
        (e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d),
        decide (∃ j, decrypt t (castPoly s) (c.eval (ctInterpretation P auts
          (kskEncrypt P.b (castPoly s) (castPoly s ^ 2) a_rlk e_rlk)
          (fun j => kskEncrypt P.b (castPoly s)
            (galoisAutomorph (auts j).val (auts j).property.1 (castPoly s))
            (a_aut j) (e_aut j)))
          (fun idx => encrypt t (castPoly s) (a_in idx) (v_in idx) (inputs idx)) j) ≠
          c.eval (plainInterpretation auts) inputs j) = false := fun _ _ _ _ _ _ _ =>
      decide_eq_false fun ⟨_, hj⟩ => hj (Subsingleton.elim _ _)
    simp_rw [hfalse]
    simp
  simp [Game.succProbability, hpure]

/-- Shared outer-measure tail bound peeling all seven `PMF.bind` layers of
`circuitDecodeErrorGame` with optional additive input-noise shift `δ_e`, dropping `δ_in` /
`δ_aut` when `n = 0` / `m = 0`. -/
theorem toOuterMeasure_circuitDecodeErrorGame_le {q n o : ℕ} [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin P.ksLen → Negacyclic ℤ d))
    (autErrLaw : PMF (Fin m → Fin P.ksLen → Negacyclic ℤ d))
    (inputs : Fin n → Negacyclic (ZMod t) d) (c : Circuit (circuitSignature d t m) n o)
    (B : Fin n → ℕ) (δ_e : Fin n → Negacyclic ℤ d) (ev : Set Bool)
    (δ_s δ_in δ_rlk δ_aut : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hin : n ≠ 0 → inErrLaw.toOuterMeasure
      {v | ¬ ∀ idx i, |(v idx - δ_e idx).coeffs i| ≤ (B idx : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ r i, |(e r).coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (haut : m ≠ 0 → autErrLaw.toOuterMeasure
      {e | ¬ ∀ j r i, |(e j r).coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_aut)
    (hgood : ∀ (s : Negacyclic ℤ d) (a_in : Fin n → Negacyclic (ZMod q) d)
      (v_in : Fin n → Negacyclic ℤ d) (a_rlk : Fin P.ksLen → Negacyclic (ZMod q) d)
      (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
      (a_aut : Fin m → Fin P.ksLen → Negacyclic (ZMod q) d)
      (e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d),
      let sq : Negacyclic (ZMod q) d := castPoly s
      let rlk := kskEncrypt P.b sq (sq ^ 2) a_rlk e_rlk
      let autk j := kskEncrypt P.b sq (galoisAutomorph (auts j).val (auts j).property.1 sq)
        (a_aut j) (e_aut j)
      let cts idx := encrypt t sq (a_in idx) (v_in idx) (inputs idx)
      P.ValidKeys auts s rlk e_rlk autk e_aut →
      (∀ idx i, |(v_in idx - δ_e idx).coeffs i| ≤ (B idx : ℤ)) →
      decide (∃ j, decrypt t sq (c.eval (ctInterpretation P auts rlk autk) cts j) ≠
        c.eval (plainInterpretation auts) inputs j) ∉ ev) :
    (circuitDecodeErrorGame P auts secretLaw inErrLaw rlkErrLaw autErrLaw inputs c).toOuterMeasure
        ev ≤
      (δ_s + (if n ≠ 0 then δ_in else 0) + δ_rlk + (if m ≠ 0 then δ_aut else 0) : ℝ≥0) := by
  simp only [ENNReal.coe_add]
  have hin' : inErrLaw.toOuterMeasure
      {v | ¬ ∀ idx i, |(v idx - δ_e idx).coeffs i| ≤ (B idx : ℤ)} ≤
      ((if n ≠ 0 then δ_in else 0 : ℝ≥0) : ℝ≥0∞) := by
    by_cases hn : n ≠ 0
    · simpa only [ite_eq_left hn] using hin hn
    · have h0 : n = 0 := not_not.mp hn
      subst h0
      simp
  have haut' : autErrLaw.toOuterMeasure
      {e | ¬ ∀ j r i, |(e j r).coeffs i| ≤ (P.kskBd : ℤ)} ≤
      ((if m ≠ 0 then δ_aut else 0 : ℝ≥0) : ℝ≥0∞) := by
    by_cases hm : m ≠ 0
    · rw [ite_eq_left hm]
      exact haut hm
    · have h0 : m = 0 := not_not.mp hm
      subst h0
      simp
  unfold circuitDecodeErrorGame
  simp only [Bind.bind, Pure.pure]
  refine (PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev _ fun s _ hs_ok => ?_).trans
    (by
      simp only [add_assoc]
      exact add_le_add hs le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_in => ?_
  refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ ev
    ((δ_rlk : ℝ≥0∞) + ((if m ≠ 0 then δ_aut else 0 : ℝ≥0) : ℝ≥0∞))
    fun v_in _ hv_ok => ?_).trans (add_le_add hin' le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk => ?_
  refine (PMF.toOuterMeasure_bind_le_add rlkErrLaw _ _ ev
    ((if m ≠ 0 then δ_aut else 0 : ℝ≥0) : ℝ≥0∞)
    fun e_rlk _ he_ok => ?_).trans (add_le_add hrlk le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_aut => ?_
  refine (PMF.toOuterMeasure_bind_le_add autErrLaw _ _ ev 0 fun e_aut _ hea_ok => ?_).trans
    (by simpa only [add_zero] using haut')
  have hkeys : P.ValidKeys auts s _ e_rlk _ e_aut :=
    ⟨not_not.mp hs_ok, isKSK_kskEncrypt P.b _ _ a_rlk e_rlk, not_not.mp he_ok,
      fun j => isKSK_kskEncrypt P.b _ _ (a_aut j) (e_aut j), not_not.mp hea_ok⟩
  rw [PMF.toOuterMeasure_pure_apply]
  exact (ite_eq_right (hgood s a_in v_in a_rlk e_rlk a_aut e_aut hkeys (not_not.mp hv_ok))).le

/-- **Decryption-failure bound**: guards `hdec`, `hs`, and `hrlk` on `o ≠ 0 → d ≠ 0 → t ≠ 1 →`,
`hin` on `o ≠ 0 → d ≠ 0 → t ≠ 1 → n ≠ 0 →`, and `haut` on `o ≠ 0 → d ≠ 0 → t ≠ 1 → m ≠ 0 →`
(noting `hdec` and `P.hq_decomp` force `P.ksLen ≠ 0`), collapsing to `0` on subsingleton regimes
and dropping `δ_in` / `δ_aut` when `n = 0` / `m = 0`. -/
theorem succProbability_circuitDecodeErrorGame_le {q n o : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin P.ksLen → Negacyclic ℤ d))
    (autErrLaw : PMF (Fin m → Fin P.ksLen → Negacyclic ℤ d))
    (inputs : Fin n → Negacyclic (ZMod t) d) (c : Circuit (circuitSignature d t m) n o)
    (B : Fin n → ℕ)
    (hdec : o ≠ 0 → d ≠ 0 → t ≠ 1 →
      ∀ j, 2 * (t * c.eval (noiseInterpretation P) B j + (q % t) * (t - 1)) < q)
    (δ_s δ_in δ_rlk δ_aut : ℝ≥0)
    (hs : o ≠ 0 → d ≠ 0 → t ≠ 1 →
      secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hin : o ≠ 0 → d ≠ 0 → t ≠ 1 → n ≠ 0 →
      inErrLaw.toOuterMeasure {v | ¬ ∀ idx i, |(v idx).coeffs i| ≤ (B idx : ℤ)} ≤ δ_in)
    (hrlk : o ≠ 0 → d ≠ 0 → t ≠ 1 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ r i, |(e r).coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (haut : o ≠ 0 → d ≠ 0 → t ≠ 1 → m ≠ 0 →
      autErrLaw.toOuterMeasure {e | ¬ ∀ j r i, |(e j r).coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_aut) :
    (circuitDecodeErrorGame P auts secretLaw inErrLaw rlkErrLaw autErrLaw inputs c).succProbability
      ≤ if o ≠ 0 ∧ d ≠ 0 ∧ t ≠ 1 then
          δ_s + (if n ≠ 0 then δ_in else 0) + δ_rlk + (if m ≠ 0 then δ_aut else 0)
        else 0 := by
  by_cases ho : o = 0
  · subst ho
    rw [succProbability_circuitDecodeErrorGame_zero_outputs]
    exact bot_le
  by_cases hd : d = 0
  · subst hd
    have : Subsingleton (Negacyclic (ZMod t) 0) :=
      ⟨fun _ _ => Negacyclic.ext (funext fun i => i.elim0)⟩
    rw [succProbability_circuitDecodeErrorGame_eq_zero_of_subsingleton]
    exact bot_le
  by_cases ht1 : t = 1
  · subst ht1
    have : Subsingleton (Negacyclic (ZMod 1) d) :=
      ⟨fun _ _ => Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)⟩
    rw [succProbability_circuitDecodeErrorGame_eq_zero_of_subsingleton]
    exact bot_le
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have houter := toOuterMeasure_circuitDecodeErrorGame_le P auts secretLaw inErrLaw rlkErrLaw
    autErrLaw inputs c B 0 {true} δ_s δ_in δ_rlk δ_aut (hs ho hd ht1)
    (fun hn => by simpa only [Pi.zero_apply, sub_zero] using hin ho hd ht1 hn)
    (hrlk ho hd ht1) (haut ho hd ht1)
    fun s a_in v_in a_rlk e_rlk a_aut e_aut hkeys hv => by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
      intro j
      exact decrypt_circuit_eval P auts hkeys (inputs := inputs)
        (fun idx => ⟨v_in idx, phase_encrypt t _ (a_in idx) (v_in idx) (inputs idx),
          by simpa only [Pi.zero_apply, sub_zero] using hv idx⟩) c j (hdec ho hd ht1 j)
  simpa only [ho, hd, ht1, ne_eq, not_false_eq_true, true_and, ↓reduceIte, ENNReal.coe_add] using
    houter

/-- `τ₃ (x₀ * x₁ + 1)` over `d = 2`, `t = 2`, `m = 1`: one multiplication, one constant, one
addition, and one automorphism. -/
private def exampleCircuit : Circuit (circuitSignature 2 2 1) 2 1 :=
  ⟨(((Program.empty.gate ⟨CircuitOp.arith .mul, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨CircuitOp.arith (.const 1), Fin.elim0⟩).gate
    ⟨CircuitOp.arith .add, ![Wire.gate 0, Wire.gate 1]⟩).gate
    ⟨CircuitOp.automorph 0, ![Wire.gate 2]⟩, fun _ => Wire.gate 3⟩

/-- Every gate at once, with `q = 2 ^ 12`, `b = 4`, `ksLen = 3`, and unit bounds: the output
noise bound of `exampleCircuit` is `203`, which passes the decryption guard, and evaluating it on
concrete fresh ciphertexts (noise `±1`, secret `1 - X`) with keys of error `±1` decrypts to its
plaintext value. -/
private example :
    let P : LeveledParams 4096 := ⟨4, 3, 1, 1, by norm_num⟩
    let auts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} := fun _ => ⟨3, by decide, by decide⟩
    let sq : Negacyclic (ZMod 4096) 2 := castPoly (Negacyclic.ofCoeffs ![1, -1])
    let key (target : Negacyclic (ZMod 4096) 2) : KeySwitchKey 2 4096 3 :=
      kskEncrypt 4 sq target (fun _ => Negacyclic.ofCoeffs ![5, 7])
        (fun _ => Negacyclic.ofCoeffs ![1, -1])
    let inputs : Fin 2 → Negacyclic (ZMod 2) 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 1]]
    let cts : Fin 2 → Ciphertext 2 4096 := fun idx =>
      encrypt 2 sq (Negacyclic.ofCoeffs ![11, 13]) (Negacyclic.ofCoeffs ![1, -1]) (inputs idx)
    exampleCircuit.eval (noiseInterpretation P) (fun _ => 1) 0 = 203 ∧
      2 * (2 * 203 + (4096 % 2) * (2 - 1)) < 4096 ∧
      decrypt 2 sq (exampleCircuit.eval (ctInterpretation P auts (key (sq ^ 2))
        (fun _ => key (galoisAutomorph 3 (by decide) sq))) cts 0) =
        exampleCircuit.eval (plainInterpretation auts) inputs 0 := by
  decide +kernel

/-- The decryption guard is needed, and the game reports failures: at `d = 2`, `t = 2`, `q = 8`,
the input bound `3` violates `2 * (t * 3 + (q % t) * (t - 1)) < q`, and for the circuit that
outputs its input, with input noise `3` in every coefficient and no secret or key error (so all
four tail probabilities are `0`), the game reports a decryption failure with probability `1`. -/
private example :
    ¬ 2 * (2 * 3 + (8 % 2) * (2 - 1)) < 8 ∧
      circuitDecodeErrorGame (d := 2) (t := 2) (⟨1, 3, 0, 0, by norm_num⟩ : LeveledParams 8)
        (Fin.elim0 : Fin 0 → _) (PMF.pure 0) (PMF.pure fun _ => Negacyclic.ofCoeffs fun _ => 3)
        (PMF.pure 0) (PMF.pure 0) (fun _ : Fin 1 => 0) (Circuit.wiring _ id) = PMF.pure true := by
  have h (a : Negacyclic (ZMod 8) 2) :
      decrypt 2 (0 : Negacyclic (ZMod 8) 2) (encrypt 2 0 a (Negacyclic.ofCoeffs fun _ => 3) 0) ≠
        (0 : Negacyclic (ZMod 2) 2) := by
    rw [decrypt, phase_encrypt]
    decide +kernel
  refine ⟨by decide, ?_⟩
  unfold circuitDecodeErrorGame
  simp [h]

/-- Shared 2-gate squaring DAG `((x₀ * x₀) * (x₀ * x₀))` over `d = 2`, `t = 3`, `m = 0`: gate 1
reads gate 0 on both wires, exercising materialized DAG subcircuit sharing in `ctInterpretation`. -/
private def squaringDag : Circuit (circuitSignature 2 3 0) 1 1 :=
  ⟨(Program.empty.gate ⟨CircuitOp.arith .mul, ![Wire.input 0, Wire.input 0]⟩).gate
    ⟨CircuitOp.arith .mul, ![Wire.gate 0, Wire.gate 0]⟩, fun _ => Wire.gate 1⟩

/-- Evaluating `squaringDag` via materialized `ctInterpretation` at `d = 2`, `t = 3`, `q = 2 ^ 18`
passes the decryption guard and decrypts to `x₀ ^ 4` (`1 + 2 X` has `(1 + 2 X) ^ 4 = 1`). -/
private example :
    let P : LeveledParams (2 ^ 18) := ⟨6, 3, 1, 1, by decide⟩
    let sq : Negacyclic (ZMod (2 ^ 18)) 2 := castPoly (Negacyclic.ofCoeffs ![1, -1])
    let rlk : KeySwitchKey 2 (2 ^ 18) 3 :=
      kskEncrypt 6 sq (sq ^ 2) (fun _ => Negacyclic.ofCoeffs ![5, 7])
        (fun _ => Negacyclic.ofCoeffs ![1, -1])
    let inputs : Fin 1 → Negacyclic (ZMod 3) 2 := ![Negacyclic.ofCoeffs ![1, 2]]
    let cts : Fin 1 → Ciphertext 2 (2 ^ 18) := fun idx =>
      encrypt 3 sq (Negacyclic.ofCoeffs ![11, 13]) (Negacyclic.ofCoeffs ![1, -1]) (inputs idx)
    2 * (3 * squaringDag.eval (noiseInterpretation P) (fun _ => 1) 0 + (2 ^ 18 % 3) * (3 - 1)) <
        2 ^ 18 ∧
      decrypt 3 sq (squaringDag.eval (ctInterpretation P Fin.elim0 rlk Fin.elim0) cts 0) =
        squaringDag.eval (plainInterpretation Fin.elim0) inputs 0 := by
  decide +kernel

end Cslib.Crypto.RLWE.BFV
