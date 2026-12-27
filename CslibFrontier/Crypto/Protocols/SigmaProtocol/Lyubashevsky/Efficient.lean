/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ZMod
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Verifier
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
public import CslibFrontier.Foundations.Data.List.DotProduct
public import CslibFrontier.Languages.Probabilistic.IntBox
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Probabilistic.IntBox
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Game.CloseTo.IntBox
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.DotProduct
import CslibFrontier.Tactic.RealizePPT

/-!
# Efficiency certificates for Lyubashevsky identification and knowledge extraction

`SigmaProtocol.lyubashevsky` (`CslibFrontier/Crypto/Protocols/SigmaProtocol/Lyubashevsky.lean`)
defines Lyubashevsky's lattice identification protocol ([Lyubashevsky2009], [Lyubashevsky2012]) with
Dilithium-style uniform-box rejection sampling ([DucasEtAl2018]) over `PMF`. In the strict
polynomial-time Turing machine model with fair coins, sampling the integer box `[-B, B]^m` of
odd cardinality `(2 B + 1)^m` is approximate rather than exact.

This module connects the strict-PPT integer-box samplers of
`CslibFrontier/Languages/Probabilistic/IntBox.lean` (`sampleIntBoxList`, `sampleIntBoxVec`, with
their certificates in `CslibFrontier/Computability/Probabilistic/IntBox.lean` and statistical
distance bounds in `CslibFrontier/Crypto/Game/CloseTo/IntBox.lean`) to uniform machine-backed
efficiency certificates for `SigmaProtocol.lyubashevsky`:

1. **Uniform serialized extractor** (`lyubashevskyExtractList`, `lyubashevskyExtractWord`):
   parses unary dimensions `(m, k)` and two challenge/optional-response rows, computes `z - z'`
   and the signed reversed challenge difference `ĉ' - ĉ`, and agrees with `lyubashevskyExtract`
   across all dimensions (`lyubashevskyExtractWord_eq_extract`).
2. **Efficient special soundness** (`efficientSpecialSoundness_lyubashevsky`): connects
   `lyubashevskyExtractWord` to `SigmaProtocol.EfficientSpecialSoundness` over the indexed protocol
   family `lyubashevskyFamily`.
3. **Efficient verification** (`efficientVerifier_lyubashevsky`): a uniform polynomial-time word
   verifier `lyubashevskyVerifyWord` requires `1 < p.q`, validates canonical statement, commitment,
   challenge, and response word encodings (including `encProd` framing, exact matrix dimensions
   `p.n × p.m` and `p.n × p.k`, and canonical `ZMod p.q` representatives), and delegates to the
   exact-dimension list verifier `lyubashevskyVerifyList` to check inner-box membership
   `z ∈ [-(γ - β), γ - β]^m` and the linear relation `A z = w + T ĉ` modulo `q`
   (`lyubashevskyVerifyList_eq_true_iff`, `lyubashevskyVerifyWord_eq_true_iff`,
   `lyubashevskyVerifyWord_eq_true_iff_acceptsWord`, `EfficientVerifier`, from
   `CslibFrontier/Crypto/Protocols/SigmaProtocol/Efficient/Verifier.lean`).
4. **Strict-PPT non-abort special HVZK simulator** (`NonAbortSimulator`,
   `EfficientNonAbortSpecialHVZK`, `lyubashevskySimulator`,
   `efficientNonAbortSpecialHVZK_lyubashevsky`): the typed simulator `lyubashevskySimulator`
   samples the integer box with fair bits and is within statistical distance
   `m * ((2 * γ + 1) / 2 ^ width)` of `lyubashevskySimulate`.
5. **Strict-PPT rewinding proof of knowledge** (`lyubashevskyKnowledgeExtractor`,
   `isPPTOn_lyubashevskyKnowledgeExtractor`, `sq_sub_le_lyubashevskyExtractionGame`): draws two
   uniform `k`-bit challenges and extracts a relaxed `[A | T]` SIS solution with
   `ε ^ 2 - ε / 2 ^ k ≤ ε'`.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.LyubashevskyExtractInput`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyExtractList`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyExtractWord`: runtime extractor input record
  and uniform serialized extractor.
* `Cslib.Crypto.Protocols.SigmaProtocol.NonAbortSimulator`,
  `Cslib.Crypto.Protocols.SigmaProtocol.NonAbortSimulator.IsPPT`,
  `Cslib.Crypto.Protocols.SigmaProtocol.EfficientNonAbortSpecialHVZK`: typed simulators that may
  abort, their uniform strict PPT admissibility, and strict-PPT simulator certificates for Sigma
  protocols with aborts.
* `Cslib.Crypto.Protocols.SigmaProtocol.encCommitResponseOrAbort`: the encoding of the optional
  commitment-response pair output by a program that may abort.
* `Cslib.Crypto.Protocols.SigmaProtocol.LyubashevskyParams`,
  `Cslib.Crypto.Protocols.SigmaProtocol.encLyubashevskyParams`: parameter record and encoding.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyFamily`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyEncoding`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyVerifyList`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyVerifyWord`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyFamilySimulate`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySimulator`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySimulateCoins`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySimulateWord`.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySampleChallenge`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyKnowledgeExtractor`: uniform `k`-bit challenge
  sampler and rewinding knowledge extractor.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.computableInPolyTime_lyubashevskyExtractWord`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyExtractWord_eq_extract`.
* `Cslib.Crypto.Protocols.SigmaProtocol.efficientSpecialSoundness_lyubashevsky`.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyVerifyList_eq_true_iff`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyVerifyWord_eq_true_iff`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyVerifyWord_eq_true_iff_acceptsWord`,
  `Cslib.Crypto.Protocols.SigmaProtocol.efficientVerifier_lyubashevsky`.
* `Cslib.Crypto.Protocols.SigmaProtocol.SimulatorRealizedBy.closeTo_acceptedTranscript`: a
  simulator realizing a non-abort simulator is close to the honest accepted transcript.
* `Cslib.Crypto.Protocols.SigmaProtocol.computableInPolyTime_lyubashevskySimulateCoins`,
  `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskySimulateWord`,
  `Cslib.Crypto.Protocols.SigmaProtocol.eval_lyubashevskySimulateWord`,
  `Cslib.Crypto.Protocols.SigmaProtocol.isPPT_lyubashevskySimulator`,
  `Cslib.Crypto.Protocols.SigmaProtocol.simulatorRealizedBy_lyubashevskySimulator`,
  `Cslib.Crypto.Protocols.SigmaProtocol.efficientNonAbortSpecialHVZK_lyubashevsky`.
* `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskySampleChallenge`,
  `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskyKnowledgeExtractor`,
  `Cslib.Crypto.Protocols.SigmaProtocol.sq_sub_le_lyubashevskyExtractionGame`.

## References

* [M. Bellare, O. Goldreich, *On Defining Proofs of Knowledge*][BellareGoldreich1992]
* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009]
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][Lyubashevsky2012]
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature
  Scheme*][DucasEtAl2018]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Uniform serialized Lyubashevsky extractor -/

section NativeExtract

open Turing.MultiTapeTM

/-- The runtime dimensions of the extractor. -/
structure LyubashevskyExtractDims where
  /-- The number of response coordinates. -/
  m : ℕ
  /-- The number of challenge bits. -/
  k : ℕ

/-- Both dimensions in unary, `m` framed first. -/
enc_structure encLyubashevskyExtractDims : LyubashevskyExtractDims where
  m : encUnary, k : encUnary

/-- One conversation's raw challenge bits and optional response coordinates. -/
structure LyubashevskyExtractRow where
  /-- The challenge bits. -/
  challenge : List Bool
  /-- The response coordinates, or `none` for an aborted response. -/
  response : Option (List ℤ)

/-- The framed raw challenge bits, then the optional list of framed binary signed integers. -/
enc_structure encLyubashevskyExtractRow : LyubashevskyExtractRow where
  challenge : encBits, response : (encSilentOption (encList encIntBin))

/-- The extractor input: runtime dimensions and two challenge/optional-response rows. -/
structure LyubashevskyExtractInput where
  /-- The runtime dimensions. -/
  dims : LyubashevskyExtractDims
  /-- The first conversation. -/
  first : LyubashevskyExtractRow
  /-- The second conversation. -/
  second : LyubashevskyExtractRow

/-- The framed unary dimensions, then the two rows with the first one framed. -/
enc_structure encLyubashevskyExtractInput : LyubashevskyExtractInput where
  dims : encLyubashevskyExtractDims, first : encLyubashevskyExtractRow,
  second : encLyubashevskyExtractRow

/-- Parse every input word with the existing framing conventions; malformed fields have total
zero/default interpretations. -/
def decodeLyubashevskyExtractInput (word : List Bool) : LyubashevskyExtractInput :=
  let dimensions := undelimit word
  let rows := dropDelimited word
  let response (w : List Bool) : Option (List ℤ) :=
    if w.isEmpty then none else some ((frames w.tail).map decodeIntBin)
  let row (w : List Bool) : LyubashevskyExtractRow := ⟨undelimit w, response (dropDelimited w)⟩
  ⟨⟨(undelimit dimensions).length, (dropDelimited dimensions).length⟩,
    row (undelimit rows), row (dropDelimited rows)⟩

private theorem extractInput_decoder :
    ∃ D : Decoder encLyubashevskyExtractInput, D.decode = decodeLyubashevskyExtractInput := by
  let row := Decoder.pair Decoder.bits (Decoder.option (Decoder.list Decoder.intBin))
  let decoder := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) (Decoder.pair row row)
  exact ⟨decoder.map (fun p => ⟨⟨p.1.1, p.1.2⟩, ⟨p.2.1.1, p.2.1.2⟩, ⟨p.2.2.1, p.2.2.2⟩⟩)
    (fun r => ((r.dims.m, r.dims.k), ((r.first.challenge, r.first.response),
      (r.second.challenge, r.second.response)))) (fun _ => rfl) (fun _ => rfl), rfl⟩

/-- Parsing inverts the complete canonical input encoding. -/
theorem decodeLyubashevskyExtractInput_enc (input : LyubashevskyExtractInput) :
    decodeLyubashevskyExtractInput (encLyubashevskyExtractInput input) = input := by
  obtain ⟨decoder, hdecoder⟩ := extractInput_decoder
  rw [← hdecoder]
  exact decoder.decode_enc input

/-- The total input parser has a plain polynomial-time certificate, including malformed words. -/
@[fun_prop]
theorem computableInPolyTime_decodeLyubashevskyExtractInput :
    ComputableInPolyTime decodeLyubashevskyExtractInput encBits encLyubashevskyExtractInput := by
  obtain ⟨decoder, hdecoder⟩ := extractInput_decoder
  rw [← hdecoder]
  exact decoder.computableInPolyTime

/-- Compute `z-z′` first, then the SIGNED challenge difference `c′-c`. The unary dimensions
control both output segments; optional responses default to zero coordinatewise. -/
def lyubashevskyExtractList (input : LyubashevskyExtractInput) : List ℤ :=
  ((List.range input.dims.m).map fun i =>
    (input.first.response.getD []).getD i 0 - (input.second.response.getD []).getD i 0) ++
  ((List.range input.dims.k).map fun i =>
    (if input.second.challenge.getD i false then (1 : ℤ) else 0) -
      (if input.first.challenge.getD i false then (1 : ℤ) else 0))

/-- Extraction always writes the two declared segments, even on malformed-length inputs. -/
@[simp] theorem length_lyubashevskyExtractList (input : LyubashevskyExtractInput) :
    (lyubashevskyExtractList input).length = input.dims.m + input.dims.k := by
  simp [lyubashevskyExtractList]

/-- One native extractor handles runtime dimensions and all binary integer magnitudes. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskyExtractList :
    ComputableInPolyTime lyubashevskyExtractList encLyubashevskyExtractInput
      (encList encIntBin) := by
  -- The tidy calculus reads tuple components, so compute on the record's field tuple.
  have htuple : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((List Bool × Option (List ℤ)) × (List Bool × Option (List ℤ))) =>
        lyubashevskyExtractList ⟨⟨p.1.1, p.1.2⟩, ⟨p.2.1.1, p.2.1.2⟩, ⟨p.2.2.1, p.2.2.2⟩⟩)
      (encProd (encProd encUnary encUnary)
        (encProd (encProd encBits (encSilentOption (encList encIntBin)))
          (encProd encBits (encSilentOption (encList encIntBin)))))
      (encList encIntBin) := by
    unfold lyubashevskyExtractList
    dsimp only
    fun_prop
  have hfields : ComputableInPolyTime
      (fun r : LyubashevskyExtractInput => ((r.dims.m, r.dims.k),
        ((r.first.challenge, r.first.response), (r.second.challenge, r.second.response))))
      encLyubashevskyExtractInput
      (encProd (encProd encUnary encUnary)
        (encProd (encProd encBits (encSilentOption (encList encIntBin)))
          (encProd encBits (encSilentOption (encList encIntBin))))) :=
    (.of_eq fun _ => rfl)
  -- Elaborating the composite first avoids a costly higher-order unification with the goal.
  exact (htuple.comp hfields :)

private theorem getD_optional_ofFn {m : ℕ} (z : Option (Fin m → ℤ)) (i : Fin m) :
    ((z.map List.ofFn).getD []).getD i.val 0 = (z.getD 0) i := by
  cases z <;> simp [List.getD_eq_getElem?_getD]

/-- Canonical typed vectors give exactly the ordered response difference and signed reversed
challenge difference. This formula is independent of statement matrices and the modulus. -/
theorem lyubashevskyExtractList_ofFn {m k : ℕ} (c : Fin k → Bool) (z : Option (Fin m → ℤ))
    (c' : Fin k → Bool) (z' : Option (Fin m → ℤ)) :
    lyubashevskyExtractList
      ⟨⟨m, k⟩, ⟨List.ofFn c, z.map List.ofFn⟩, ⟨List.ofFn c', z'.map List.ofFn⟩⟩ =
      List.ofFn (Fin.append (fun i => (z.getD 0) i - (z'.getD 0) i)
        (fun i => (if c' i then (1 : ℤ) else 0) - (if c i then (1 : ℤ) else 0))) := by
  rw [List.ofFn_fin_append]
  unfold lyubashevskyExtractList
  dsimp only
  congr 1
  · rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn <| funext fun i => by rw [getD_optional_ofFn, getD_optional_ofFn]
  · rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn <| funext fun i => by simp [List.getD_eq_getElem?_getD]

/-- The complete serialized program: parse, extract, and frame every signed output coordinate. -/
def lyubashevskyExtractWord (word : List Bool) : List Bool :=
  encList encIntBin (lyubashevskyExtractList (decodeLyubashevskyExtractInput word))

/-- The complete extractor is one plain polynomial-time word function, not a separate machine
for each fixed dimension. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskyExtractWord :
    ComputableInPolyTime lyubashevskyExtractWord encBits encBits := by
  exact (computableInPolyTime_lyubashevskyExtractList.comp
    computableInPolyTime_decodeLyubashevskyExtractInput).encoding_comp

/-- The word program exactly implements the integer-list extractor on canonical encoded data. -/
theorem lyubashevskyExtractWord_enc (input : LyubashevskyExtractInput) :
    lyubashevskyExtractWord (encLyubashevskyExtractInput input) =
      encList encIntBin (lyubashevskyExtractList input) := by
  rw [lyubashevskyExtractWord, decodeLyubashevskyExtractInput_enc]

/-- Canonical vectors realize the actual typed extractor for every statement and commitment.
The ignored statement dimensions and modulus do not need to be supplied to the word program. -/
theorem lyubashevskyExtractList_eq_extract (n m k q : ℕ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (w : Fin n → ZMod q) (c : BitString k) (z : Option (Fin m → ℤ))
    (c' : BitString k) (z' : Option (Fin m → ℤ)) :
    lyubashevskyExtractList
      ⟨⟨m, k⟩, ⟨List.ofFn c, z.map List.ofFn⟩, ⟨List.ofFn c', z'.map List.ofFn⟩⟩ =
      List.ofFn (fun i : Fin (m + k) =>
        lyubashevskyExtract n m k q y w c z c' z' (finSumFinEquiv.symm i)) := by
  rw [lyubashevskyExtractList_ofFn]
  congr 1 with i : 1
  cases i using Fin.addCases <;> simp [lyubashevskyExtract, lyubashevskyChallenge]

/-- The complete word program agrees exactly with the named typed extractor, including absent
responses and zero dimensions, without assuming acceptance of either conversation. -/
theorem lyubashevskyExtractWord_eq_extract (n m k q : ℕ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (w : Fin n → ZMod q) (c : BitString k) (z : Option (Fin m → ℤ))
    (c' : BitString k) (z' : Option (Fin m → ℤ)) :
    lyubashevskyExtractWord (encLyubashevskyExtractInput
      ⟨⟨m, k⟩, ⟨List.ofFn c, z.map List.ofFn⟩, ⟨List.ofFn c', z'.map List.ofFn⟩⟩) =
      encList encIntBin (List.ofFn (fun i : Fin (m + k) =>
        lyubashevskyExtract n m k q y w c z c' z' (finSumFinEquiv.symm i))) := by
  rw [lyubashevskyExtractWord_enc, lyubashevskyExtractList_eq_extract n m k q y w]

end NativeExtract

/-! ### Identification efficiency certificates -/

section IdentificationEfficient

open Mathlib.Tactic.Matrix

open Probability Probability.PMF Interactive Turing.MultiTapeTM
open scoped ENNReal _root_.Matrix

/-! #### Non-abort simulator interfaces -/

variable {I : Type} {X Y T C Z : I → Type}

/-- Output of a word program that may abort, such as a non-abort simulator or a signing attempt:
`some (t, z)`, a commitment and a response as bit words, or `none` on an abort. `encSilentOption`
encodes `none` as the empty word and `some` by a `true` tag bit before the pair, whose commitment
is framed. -/
abbrev encCommitResponseOrAbort : Option (List Bool × List Bool) ↪ List Bool :=
  encSilentOption (encProd encBits encBits)

variable (I Y T C Z) in
/-- A family of non-abort special HVZK simulators: at index `i`, a probabilistic program from a
statement and a challenge to a commitment and a response, or `none` on an abort.
`NonAbortSimulator.IsPPT` states its efficiency on encodings. -/
abbrev NonAbortSimulator : Type :=
  ∀ i, Y i → C i → ProbComp (Option (T i × Z i))

/-- A family of simulators that may abort is uniform strict PPT: one machine reads
`encSimulatorInput enc` and writes the encoded commitment and response, or the empty word on an
abort (`encCommitResponseOrAbort`). The response encoding is that of the protocol's optional
responses at `some`. -/
def NonAbortSimulator.IsPPT (enc : Encoding I Y T C (fun i => Option (Z i)))
    (sim : NonAbortSimulator I Y T C Z) : Prop :=
  IsPPTOn (encSimulatorInput enc) encCommitResponseOrAbort fun s =>
    Option.map (fun tz => (enc.commitment s.index tz.1, enc.response s.index (some tz.2))) <$>
      sim s.index s.statement s.challenge

/-- **Efficient special HVZK up to aborts**, with statistical error `δ`. At every index `simulate i`
is a perfect `NonAbortSpecialHVZK` simulator for `P i`, and one uniform strict PPT simulator family
realizes the family up to `δ`. -/
structure EfficientNonAbortSpecialHVZK
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Option (Z i)))
    (R : ∀ i, X i → Y i → Prop)
    (enc : Encoding I Y T C (fun i => Option (Z i)))
    (simulate : ∀ i, Y i → C i → PMF (Option (T i × Z i))) (δ : I → ℝ≥0∞) : Prop where
  /-- `simulate i` is a perfect non-abort special HVZK simulator at every index. -/
  nonAbortSpecialHVZK : ∀ i, (P i).NonAbortSpecialHVZK (R i) (simulate i)
  /-- One uniform strict PPT simulator family realizes `simulate` up to `δ`. -/
  realized : ∃ sim : NonAbortSimulator I Y T C Z, NonAbortSimulator.IsPPT enc sim ∧
    SimulatorRealizedBy simulate sim δ

/-- A simulator realizing a non-abort simulator is `δ i`-close to the honest prover's
`acceptedTranscript` (published transcripts and aborts) at every challenge. -/
theorem SimulatorRealizedBy.closeTo_acceptedTranscript
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Option (Z i))}
    {R : ∀ i, X i → Y i → Prop}
    {simulate : ∀ i, Y i → C i → PMF (Option (T i × Z i))}
    {sim : NonAbortSimulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).NonAbortSpecialHVZK (R i) (simulate i))
    (h : SimulatorRealizedBy simulate sim δ)
    {i : I} {x : X i} {y : Y i} (hxy : R i x y) (c : C i) :
    CloseTo ((P i).acceptedTranscript x y c) (ProbComp.eval (sim i y c)) (δ i) := by
  rw [← (hS i).acceptedTranscript_eq x y hxy c]
  exact h i y c

/-! #### Word encodings for Lyubashevsky's identification family -/

/-- Runtime parameters for an indexed family of Lyubashevsky identification protocols:
unary dimensions `(n, m, k)` and per-coordinate sampling bit width `width`, paired with binary
modulus and box radii `(q, γ, β)`. -/
@[ext]
structure LyubashevskyParams where
  /-- Number of rows `n` in the public matrix `A`. -/
  n : ℕ
  /-- Number of columns `m` in the public matrix `A` (and response dimension). -/
  m : ℕ
  /-- Challenge bit length `k` (and number of columns in `T`). -/
  k : ℕ
  /-- Per-coordinate sampling bit width `width`. -/
  width : ℕ
  /-- Modulus `q`. -/
  q : ℕ
  /-- Outer commitment box radius `γ`. -/
  γ : ℕ
  /-- Rejection margin `β` (inner response box radius is `γ - β`). -/
  β : ℕ
  deriving DecidableEq, Repr

/-- Word encoding of `LyubashevskyParams`: `(n, m, k, width)` in unary and `(q, γ, β)` in
binary. -/
enc_structure encLyubashevskyParams : LyubashevskyParams where
  n : encUnary,
  m : encUnary,
  k : encUnary,
  width : encUnary,
  q : encNat,
  γ : encNat,
  β : encNat

attribute [fun_prop] encLyubashevskyParams_n_polyTime encLyubashevskyParams_m_polyTime
  encLyubashevskyParams_k_polyTime encLyubashevskyParams_width_polyTime
  encLyubashevskyParams_q_polyTime encLyubashevskyParams_γ_polyTime
  encLyubashevskyParams_β_polyTime encLyubashevskyParams_mk_polyTime

/-- Encode an optional integer response `Option (Fin m → ℤ)` via
`encSilentOption (encList encIntBin)`. -/
def encIntVecOption (m : ℕ) : Option (Fin m → ℤ) ↪ List Bool :=
  ⟨fun oz => encSilentOption (encList encIntBin) (oz.map List.ofFn),
    (encSilentOption (encList encIntBin)).injective.comp
      (Option.map_injective List.ofFn_injective)⟩

/-- Encode an extracted SIS witness `Fin m ⊕ Fin k → ℤ` as a framed list of `m + k` binary
integers, matching `lyubashevskyExtractWord_eq_extract`. -/
def encExtractedWitness (m k : ℕ) : (Fin m ⊕ Fin k → ℤ) ↪ List Bool :=
  ⟨fun u => encList encIntBin
      (List.ofFn fun j : Fin (m + k) => u (finSumFinEquiv.symm j)), by
    intro u v huv
    have hlist := (encList encIntBin).injective huv
    have hfn := List.ofFn_injective hlist
    funext s
    have hs := congrFun hfn (finSumFinEquiv s)
    simpa only [Equiv.symm_apply_apply] using hs⟩

/-- Lyubashevsky's identification protocol indexed by `p : LyubashevskyParams`. At degenerate
moduli `p.q ≤ 1`, `respond` aborts unconditionally and `verify` rejects unconditionally; when
`1 < p.q`, it agrees with `lyubashevsky p.n p.m p.k p.q p.γ p.β`. -/
noncomputable def lyubashevskyFamily (p : LyubashevskyParams) :
    SigmaProtocol (Matrix (Fin p.m) (Fin p.k) ℤ)
      (Matrix (Fin p.n) (Fin p.m) (ZMod p.q) ×
        Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
      (Fin p.n → ZMod p.q) (BitString p.k) (Option (Fin p.m → ℤ)) where
  State := Fin p.m → ℤ
  commit := (lyubashevsky p.n p.m p.k p.q p.γ p.β).commit
  respond S y r c :=
    if 1 < p.q then (lyubashevsky p.n p.m p.k p.q p.γ p.β).respond S y r c else none
  verify y w c oz :=
    decide (1 < p.q) && (lyubashevsky p.n p.m p.k p.q p.γ p.β).verify y w c oz

/-- Word encodings for `lyubashevskyFamily`. -/
def lyubashevskyEncoding :
    Encoding LyubashevskyParams
      (fun p => Matrix (Fin p.n) (Fin p.m) (ZMod p.q) ×
        Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
      (fun p => Fin p.n → ZMod p.q)
      (fun p => BitString p.k)
      (fun p => Option (Fin p.m → ℤ)) where
  index := encLyubashevskyParams
  statement p := encProd (encZModMatrix p.n p.m p.q) (encZModMatrix p.n p.k p.q)
  commitment p := encZModVec p.n p.q
  challenge p := encBitString p.k
  response p := encIntVecOption p.m

/-- Extracted-witness encoding family for `lyubashevskyFamily`. -/
def encLyubashevskyExtracted (p : LyubashevskyParams) :
    (Fin p.m ⊕ Fin p.k → ℤ) ↪ List Bool :=
  encExtractedWitness p.m p.k

/-! #### Part 1a: Efficient special soundness via the serialized extractor -/

/-- Adapter feeding the `(m, k)` dimensions and encoded challenge/response pairs from an
`ExtractorRealizedBy` input tuple into `lyubashevskyExtractWord`. -/
def lyubashevskyExtractorAdapter
    (inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool ×
      List Bool × List Bool) : List Bool :=
  let (p, _, _, c, z, c', z') := inp
  lyubashevskyExtractWord
    (encProd (encProd encUnary encUnary)
      (encProd (encProd encBits encBits) (encProd encBits encBits))
      ((p.m, p.k), ((c, z), (c', z'))))

/-- `lyubashevskyExtractorAdapter` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskyExtractorAdapter :
    ComputableInPolyTime lyubashevskyExtractorAdapter
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits
        (encProd encBits (encProd encBits (encProd encBits encBits)))))) encBits := by
  realize_ppt [lyubashevskyExtractorAdapter]

/-- `lyubashevskyExtractorAdapter` realizes the typed extractor `lyubashevskyExtract` across all
parameter records `p : LyubashevskyParams`. -/
theorem extractorRealizedBy_lyubashevskyExtractorAdapter :
    ExtractorRealizedBy lyubashevskyEncoding encLyubashevskyExtracted
      (fun p => lyubashevskyExtract p.n p.m p.k p.q)
      lyubashevskyExtractorAdapter := by
  intro p y t c z c' z'
  have hinput :
      encProd (encProd encUnary encUnary)
        (encProd (encProd encBits encBits) (encProd encBits encBits))
        ((p.m, p.k),
          ((lyubashevskyEncoding.challenge p c, lyubashevskyEncoding.response p z),
            (lyubashevskyEncoding.challenge p c', lyubashevskyEncoding.response p z'))) =
      encLyubashevskyExtractInput
        ⟨⟨p.m, p.k⟩, ⟨List.ofFn c, z.map List.ofFn⟩, ⟨List.ofFn c', z'.map List.ofFn⟩⟩ := rfl
  dsimp only [lyubashevskyExtractorAdapter]
  rw [hinput, lyubashevskyExtractWord_eq_extract p.n p.m p.k p.q y t c z c' z']
  rfl

/-- **Lyubashevsky's identification protocol has efficient special soundness** for the relaxed SIS
relation with norm bound `max (2 * (γ - β)) 1`. -/
theorem efficientSpecialSoundness_lyubashevsky :
    EfficientSpecialSoundness lyubashevskyFamily
      (fun p u y => SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (p.γ - p.β)) 1) u)
      lyubashevskyEncoding encLyubashevskyExtracted
      (fun p => lyubashevskyExtract p.n p.m p.k p.q) where
  specialSoundness _ _ _ _ _ _ _ hc hz hz' := by
    simp only [Accepts, lyubashevskyFamily, Bool.and_eq_true, decide_eq_true_eq] at hz hz'
    exact lyubashevsky_specialSoundness _ _ _ _ _ _ hc hz.2 hz'.2
  polyTime := ⟨lyubashevskyExtractorAdapter,
    computableInPolyTime_lyubashevskyExtractorAdapter,
    extractorRealizedBy_lyubashevskyExtractorAdapter⟩

/-! #### Part 1b: Uniform polynomial-time verifier (`EfficientVerifier`) -/

/-- Total polynomial-time decoder for framed lists of signed binary integers. -/
def intListDecoder : Decoder (encList encIntBin) :=
  Decoder.list Decoder.intBin

/-- Total polynomial-time decoder for framed matrices of signed binary integers. -/
def intMatrixDecoder : Decoder (encList (encList encIntBin)) :=
  Decoder.list intListDecoder

/-- Total polynomial-time decoder for optional framed integer lists. -/
def responseListDecoder : Decoder (encSilentOption (encList encIntBin)) :=
  Decoder.option intListDecoder

@[local fun_prop]
private theorem computableInPolyTime_decodeIntList :
    ComputableInPolyTime intListDecoder.decode encBits (encList encIntBin) :=
  intListDecoder.computableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_decodeIntMatrix :
    ComputableInPolyTime intMatrixDecoder.decode encBits (encList (encList encIntBin)) :=
  intMatrixDecoder.computableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_decodeResponseList :
    ComputableInPolyTime responseListDecoder.decode encBits (encSilentOption (encList encIntBin)) :=
  responseListDecoder.computableInPolyTime

/-- Reduce an integer `a` to its canonical `ZMod q` representative `ZMod.cast (a : ZMod q)`, for any
`q : ℕ` (including `q = 0`). -/
def zmodReduce (q : ℕ) (a : ℤ) : ℤ :=
  if q == 0 then a else ((a % (q : ℤ)).toNat : ℤ)

/-- `zmodReduce` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_zmodReduce :
    ComputableInPolyTime (fun p : ℕ × ℤ => zmodReduce p.1 p.2)
      (encProd encNat encIntBin) encIntBin := by
  realize_ppt [zmodReduce]

/-- `zmodReduce q a` equals `ZMod.cast (a : ZMod q)` for every `q : ℕ` and `a : ℤ`. -/
theorem zmodReduce_eq_cast (q : ℕ) (a : ℤ) :
    zmodReduce q a = ZMod.cast (a : ZMod q) := by
  rw [zmodReduce, ZMod.coe_intCast]
  by_cases hq : q = 0
  · subst q
    simp
  · have hq' : (q == 0) = false := beq_false_of_ne hq
    simp only [hq', Bool.false_eq_true, ↓reduceIte]
    have hnonneg : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a (by omega)
    omega

/-- Convert the first `k` bits of a raw challenge word `c` into a `0`-`1` integer list. -/
def challengeIntList (k : ℕ) (c : List Bool) : List ℤ :=
  (List.range k).map fun j => if c.getD j false then 1 else 0

/-- Check whether the first `m` coordinates of `z` lie in `[-B, B]`. -/
def inBoxList (m B : ℕ) (z : List ℤ) : Bool :=
  (List.range m).all fun j => decide ((z.getD j 0).natAbs ≤ B)

/-- Polynomial-time evaluation on the displayed binary/unary encodings. -/
@[fun_prop]
theorem computableInPolyTime_challengeIntList :
    ComputableInPolyTime (fun p : ℕ × List Bool => challengeIntList p.1 p.2)
      (encProd encUnary encBits) (encList encIntBin) := by
  realize_ppt [challengeIntList]

/-- Polynomial-time evaluation on the displayed binary/unary encodings. -/
@[fun_prop]
theorem computableInPolyTime_inBoxList :
    ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ => inBoxList p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encNat (encList encIntBin))) encBool := by
  realize_ppt [inBoxList]

/-- Check whether `A z = w + T ĉ` modulo `q` across the first `n` rows. -/
def lyubashevskyVerifyEqList (n m k q : ℕ) (A T : List (List ℤ)) (w z : List ℤ)
    (c : List Bool) : Bool :=
  (List.range n).all fun i =>
    decide (zmodReduce q (ListMatrix.dotProduct m (A.getD i []) z) =
      zmodReduce q (w.getD i 0 + ListMatrix.dotProduct k (T.getD i []) (challengeIntList k c)))

/-- List-level verifier for Lyubashevsky's identification protocol. Rejects unconditionally unless
`1 < q`, `β ≤ γ`, `A` has `n` rows of length `m`, `T` has `n` rows of length `k`, `w` has length
`n`, `c` has length `k`, and `oz = some z` with `z` of length `m` lying in `[-(γ - β), γ - β]^m`
and satisfying `A z = w + T ĉ` modulo `q`. -/
def lyubashevskyVerifyList (n m k q γ β : ℕ) (A T : List (List ℤ)) (w : List ℤ)
    (c : List Bool) (oz : Option (List ℤ)) : Bool :=
  decide (1 < q) &&
    decide (β ≤ γ) &&
    decide (A.length = n) &&
    (A.all fun row => decide (row.length = m)) &&
    decide (T.length = n) &&
    (T.all fun row => decide (row.length = k)) &&
    decide (w.length = n) &&
    decide (c.length = k) &&
    oz.isSome &&
    decide ((oz.getD []).length = m) &&
    inBoxList m (γ - β) (oz.getD []) &&
    lyubashevskyVerifyEqList n m k q A T w (oz.getD []) c

/-- `lyubashevskyVerifyList` accepts if and only if `1 < q`, `β ≤ γ`, `A`, `T`, `w`, `c`, and `oz`
have exact dimensions `(n × m, n × k, n, k, some m)`, `z ∈ [-(γ - β), γ - β]^m`, and
`A z = w + T ĉ` modulo `q`. -/
theorem lyubashevskyVerifyList_eq_true_iff (n m k q γ β : ℕ) (A T : List (List ℤ))
    (w : List ℤ) (c : List Bool) (oz : Option (List ℤ)) :
    lyubashevskyVerifyList n m k q γ β A T w c oz = true ↔
      1 < q ∧ β ≤ γ ∧
        A.length = n ∧ (∀ row ∈ A, row.length = m) ∧
        T.length = n ∧ (∀ row ∈ T, row.length = k) ∧
        w.length = n ∧ c.length = k ∧
        ∃ z, oz = some z ∧ z.length = m ∧
          inBoxList m (γ - β) z = true ∧
          lyubashevskyVerifyEqList n m k q A T w z c = true := by
  cases oz <;>
    simp [lyubashevskyVerifyList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      and_assoc]

/-- Complete serialized verifier program for `lyubashevskyFamily`. Requires `1 < p.q` and
validates that the statement word `yw`, commitment word `ww`, challenge word `cw`, and response
word `zw` are canonical encodings under `lyubashevskyEncoding` (including `encProd` framing, exact
matrix dimensions `p.n × p.m` and `p.n × p.k`, and canonical `ZMod p.q` representatives) before
checking the box bound and modular linear relation via `lyubashevskyVerifyList`. -/
def lyubashevskyVerifyWord
    (inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool) : Bool :=
  let (p, yw, ww, cw, zw) := inp
  let A := intMatrixDecoder.decode (undelimit yw)
  let T := intMatrixDecoder.decode (dropDelimited yw)
  let w := intListDecoder.decode ww
  let oz := responseListDecoder.decode zw
  decide (1 < p.q) &&
    decide (encProd (encList (encList encIntBin)) (encList (encList encIntBin))
      (((List.range p.n).map fun i => (List.range p.m).map fun j =>
          zmodReduce p.q ((A.getD i []).getD j 0)),
        ((List.range p.n).map fun i => (List.range p.k).map fun j =>
          zmodReduce p.q ((T.getD i []).getD j 0))) = yw) &&
    decide (encList encIntBin ((List.range p.n).map fun i => zmodReduce p.q (w.getD i 0)) = ww) &&
    decide (cw.length = p.k) &&
    decide (encSilentOption (encList encIntBin)
      (oz.map fun z => (List.range p.m).map fun j => z.getD j 0) = zw) &&
    lyubashevskyVerifyList p.n p.m p.k p.q p.γ p.β A T w cw oz

private theorem computableInPolyTime_lyubashevskyVerifyList_word :
    ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        lyubashevskyVerifyList inp.1.n inp.1.m inp.1.k inp.1.q inp.1.γ inp.1.β
          (intMatrixDecoder.decode (undelimit inp.2.1))
          (intMatrixDecoder.decode (dropDelimited inp.2.1))
          (intListDecoder.decode inp.2.2.1)
          inp.2.2.2.1
          (responseListDecoder.decode inp.2.2.2.2))
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool := by
  have _ : ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        lyubashevskyVerifyEqList inp.1.n inp.1.m inp.1.k inp.1.q
          (intMatrixDecoder.decode (undelimit inp.2.1))
          (intMatrixDecoder.decode (dropDelimited inp.2.1))
          (intListDecoder.decode inp.2.2.1)
          ((responseListDecoder.decode inp.2.2.2.2).getD [])
          inp.2.2.2.1)
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool := by
    realize_ppt [lyubashevskyVerifyEqList]
  realize_ppt [lyubashevskyVerifyList]

/-- `lyubashevskyVerifyWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskyVerifyWord :
    ComputableInPolyTime lyubashevskyVerifyWord
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool := by
  have hyw : ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        encProd (encList (encList encIntBin)) (encList (encList encIntBin))
          (((List.range inp.1.n).map fun i => (List.range inp.1.m).map fun j =>
              zmodReduce inp.1.q
                (((intMatrixDecoder.decode (undelimit inp.2.1)).getD i []).getD j 0)),
            ((List.range inp.1.n).map fun i => (List.range inp.1.k).map fun j =>
              zmodReduce inp.1.q
                (((intMatrixDecoder.decode (dropDelimited inp.2.1)).getD i []).getD j 0))))
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        (((List.range inp.1.n).map fun i => (List.range inp.1.m).map fun j =>
            zmodReduce inp.1.q
              (((intMatrixDecoder.decode (undelimit inp.2.1)).getD i []).getD j 0)),
          ((List.range inp.1.n).map fun i => (List.range inp.1.k).map fun j =>
            zmodReduce inp.1.q
              (((intMatrixDecoder.decode (dropDelimited inp.2.1)).getD i []).getD j 0))))
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      (encProd (encList (encList encIntBin)) (encList (encList encIntBin)))).encoding_comp
  have hww : ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        encList encIntBin
          ((List.range inp.1.n).map fun i =>
            zmodReduce inp.1.q ((intListDecoder.decode inp.2.2.1).getD i 0)))
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        (List.range inp.1.n).map fun i =>
          zmodReduce inp.1.q ((intListDecoder.decode inp.2.2.1).getD i 0))
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      (encList encIntBin)).encoding_comp
  have hzw : ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        encSilentOption (encList encIntBin)
          ((responseListDecoder.decode inp.2.2.2.2).map fun z =>
            (List.range inp.1.m).map fun j => z.getD j 0))
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun inp : LyubashevskyParams × List Bool × List Bool × List Bool × List Bool =>
        (responseListDecoder.decode inp.2.2.2.2).map fun z =>
          (List.range inp.1.m).map fun j => z.getD j 0)
      (encProd encLyubashevskyParams (encProd encBits (encProd encBits (encProd encBits encBits))))
      (encSilentOption (encList encIntBin))).encoding_comp
  have hfn : lyubashevskyVerifyWord = fun inp =>
      lyubashevskyVerifyWord (inp.1, inp.2.1, inp.2.2.1, inp.2.2.2.1, inp.2.2.2.2) := by
    funext ⟨_, _, _, _, _⟩
    rfl
  rw [hfn]
  dsimp only [lyubashevskyVerifyWord]
  refine ComputableInPolyTime.bool_and' ?_ computableInPolyTime_lyubashevskyVerifyList_word
  refine ComputableInPolyTime.bool_and' ?_ (hzw.decide_eq' (by realize_ppt))
  refine ComputableInPolyTime.bool_and' ?_ (by realize_ppt)
  refine ComputableInPolyTime.bool_and' ?_ (hww.decide_eq' (by realize_ppt))
  exact ComputableInPolyTime.bool_and' (by realize_ppt) (hyw.decide_eq' (by realize_ppt))

theorem challengeIntList_ofFn {k : ℕ} (c : BitString k) :
    challengeIntList k (List.ofFn c) = List.ofFn (lyubashevskyChallenge c) := by
  rw [challengeIntList, ← List.map_coe_finRange_eq_range, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  simp [lyubashevskyChallenge]

theorem inBoxList_ofFn {m B : ℕ} (z : Fin m → ℤ) :
    inBoxList m B (List.ofFn z) = decide (z ∈ intBox (Fin m) B) := by
  rw [Bool.eq_iff_iff, inBoxList, List.all_eq_true, decide_eq_true_eq, mem_intBox]
  constructor
  · intro h i
    have hi := h i.val (List.mem_range.mpr i.isLt)
    simp only [List.getD_ofFn, decide_eq_true_eq] at hi
    zify at hi
    exact hi
  · intro h j hj
    have hj_lt : j < m := List.mem_range.mp hj
    have hi := h ⟨j, hj_lt⟩
    simp only [List.getD_ofFn_of_lt z hj_lt, decide_eq_true_eq]
    zify
    exact hi

theorem lyubashevskyVerifyEqList_ofFn (n m k q : ℕ)
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (T : Matrix (Fin n) (Fin k) (ZMod q))
    (w : Fin n → ZMod q) (z : Fin m → ℤ) (c : BitString k) :
    lyubashevskyVerifyEqList n m k q
      (List.ofFn fun r : Fin n => List.ofFn fun col : Fin m => ZMod.cast (A r col))
      (List.ofFn fun r : Fin n => List.ofFn fun col : Fin k => ZMod.cast (T r col))
      (List.ofFn fun r : Fin n => ZMod.cast (w r))
      (List.ofFn z) (List.ofFn c) =
      decide (A *ᵥ (Int.cast ∘ z) = w + T *ᵥ (Int.cast ∘ lyubashevskyChallenge c)) := by
  rw [Bool.eq_iff_iff, lyubashevskyVerifyEqList, challengeIntList_ofFn,
    List.all_eq_true, decide_eq_true_eq, funext_iff]
  have hrow (i : Fin n) :
      (zmodReduce q (ListMatrix.dotProduct m
          ((List.ofFn fun r : Fin n => List.ofFn fun col : Fin m => ZMod.cast (A r col)).getD
            i.val []) (List.ofFn z)) =
        zmodReduce q
          ((List.ofFn fun r : Fin n => ZMod.cast (w r)).getD i.val 0 +
            ListMatrix.dotProduct k
              ((List.ofFn fun r : Fin n => List.ofFn fun col : Fin k => ZMod.cast (T r col)).getD
                i.val []) (List.ofFn (lyubashevskyChallenge c)))) ↔
      (A *ᵥ (Int.cast ∘ z)) i = (w + T *ᵥ (Int.cast ∘ lyubashevskyChallenge c)) i := by
    rw [zmodReduce_eq_cast, zmodReduce_eq_cast,
      (Function.LeftInverse.injective ZMod.intCast_zmod_cast).eq_iff,
      ListMatrix.intCast_dotProduct_matrix_ofFn A z i, Int.cast_add,
      ListMatrix.intCast_dotProduct_matrix_ofFn T (lyubashevskyChallenge c) i,
      List.getD_ofFn, ZMod.intCast_zmod_cast]
    rfl
  refine ⟨fun h i => (hrow i).mp (decide_eq_true_eq.mp (h i.val (List.mem_range.mpr i.isLt))),
    fun h j hj => decide_eq_true ((hrow ⟨j, List.mem_range.mp hj⟩).mpr (h _))⟩

@[simp]
theorem decode_encZModMatrix (n m q : ℕ) (M : Matrix (Fin n) (Fin m) (ZMod q)) :
    intMatrixDecoder.decode (encZModMatrix n m q M) =
      List.ofFn fun i : Fin n => List.ofFn fun j : Fin m => ZMod.cast (M i j) :=
  intMatrixDecoder.decode_enc _

@[simp]
theorem decode_encZModVec (n q : ℕ) (v : Fin n → ZMod q) :
    intListDecoder.decode (encZModVec n q v) =
      List.ofFn fun i : Fin n => ZMod.cast (v i) :=
  intListDecoder.decode_enc _

@[simp]
theorem decode_encIntVecOption (m : ℕ) (oz : Option (Fin m → ℤ)) :
    responseListDecoder.decode (encIntVecOption m oz) = oz.map List.ofFn :=
  responseListDecoder.decode_enc _

private theorem canonical_statement_iff (p : LyubashevskyParams) (yw : List Bool) :
    encProd (encList (encList encIntBin)) (encList (encList encIntBin))
      (((List.range p.n).map fun i => (List.range p.m).map fun j =>
          zmodReduce p.q (((intMatrixDecoder.decode (undelimit yw)).getD i []).getD j 0)),
        ((List.range p.n).map fun i => (List.range p.k).map fun j =>
          zmodReduce p.q (((intMatrixDecoder.decode (dropDelimited yw)).getD i []).getD j 0))) =
      yw ↔
      ∃ y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q),
        lyubashevskyEncoding.statement p y = yw := by
  constructor
  · intro h
    refine ⟨(Matrix.of fun i j =>
        (((intMatrixDecoder.decode (undelimit yw)).getD i.val []).getD j.val 0 : ZMod p.q),
      Matrix.of fun i j =>
        (((intMatrixDecoder.decode (dropDelimited yw)).getD i.val []).getD j.val 0 : ZMod p.q)),
      ?_⟩
    simpa only [lyubashevskyEncoding, encProd_apply, encZModMatrix, Function.Embedding.coeFn_mk,
      List.map_range_eq_ofFn, Matrix.of_apply, zmodReduce_eq_cast] using h
  · rintro ⟨⟨A, T⟩, rfl⟩
    simp only [lyubashevskyEncoding, undelimit_encProd, dropDelimited_encProd,
      decode_encZModMatrix, List.map_range_eq_ofFn, List.getD_ofFn, zmodReduce_eq_cast,
      ZMod.intCast_zmod_cast]
    simp [encProd_apply, encZModMatrix]

private theorem canonical_commitment_iff (n q : ℕ) (ww : List Bool) :
    encList encIntBin
      ((List.range n).map fun i => zmodReduce q ((intListDecoder.decode ww).getD i 0)) = ww ↔
      ∃ t : Fin n → ZMod q, encZModVec n q t = ww := by
  constructor
  · intro h
    refine ⟨fun i => ((intListDecoder.decode ww).getD i.val 0 : ZMod q), ?_⟩
    simpa only [encZModVec, Function.Embedding.coeFn_mk, List.map_range_eq_ofFn,
      zmodReduce_eq_cast] using h
  · rintro ⟨t, rfl⟩
    simp only [decode_encZModVec, List.map_range_eq_ofFn, List.getD_ofFn, zmodReduce_eq_cast,
      ZMod.intCast_zmod_cast]
    rfl

private theorem canonical_challenge_iff (k : ℕ) (cw : List Bool) :
    cw.length = k ↔ ∃ c : BitString k, encBitString k c = cw := by
  constructor
  · intro h
    refine ⟨fun j => cw[j.val]'(h.symm ▸ j.isLt), ?_⟩
    rw [encBitString_apply]
    exact List.ext_getElem (by simp [h]) fun i hi _ => by simp
  · rintro ⟨c, rfl⟩
    simp

private theorem canonical_response_iff (m : ℕ) (zw : List Bool) :
    encSilentOption (encList encIntBin)
      ((responseListDecoder.decode zw).map fun z =>
        (List.range m).map fun j => z.getD j 0) = zw ↔
      ∃ oz : Option (Fin m → ℤ), encIntVecOption m oz = zw := by
  constructor
  · intro h
    refine ⟨(responseListDecoder.decode zw).map fun z j => z.getD j.val 0, ?_⟩
    cases hd : responseListDecoder.decode zw <;>
      · rw [hd] at h
        simpa only [encIntVecOption, Function.Embedding.coeFn_mk, Option.map_none,
          Option.map_some, List.map_range_eq_ofFn] using h
  · rintro ⟨oz, rfl⟩
    rw [decode_encIntVecOption]
    cases oz <;>
      simp only [encIntVecOption, Function.Embedding.coeFn_mk, Option.map_none, Option.map_some,
        List.map_range_eq_ofFn, List.getD_ofFn]

/-- `lyubashevskyVerifyWord` agrees with `(lyubashevskyFamily p).verify` on all encoded inputs. -/
theorem verifierRealizedBy_lyubashevskyVerifyWord :
    VerifierRealizedBy lyubashevskyFamily lyubashevskyEncoding lyubashevskyVerifyWord := by
  intro p y w c oz
  have hy := (canonical_statement_iff p (lyubashevskyEncoding.statement p y)).mpr ⟨y, rfl⟩
  have hw := (canonical_commitment_iff p.n p.q (encZModVec p.n p.q w)).mpr ⟨w, rfl⟩
  have hoz := (canonical_response_iff p.m (encIntVecOption p.m oz)).mpr ⟨oz, rfl⟩
  dsimp only [lyubashevskyVerifyWord, lyubashevskyEncoding] at hy ⊢
  rw [hy, hw, hoz, undelimit_encProd, dropDelimited_encProd,
    decode_encZModMatrix, decode_encZModMatrix, decode_encZModVec, decode_encIntVecOption,
    encBitString_apply, List.length_ofFn]
  have hrows {cols : ℕ} (M : Matrix (Fin p.n) (Fin cols) (ZMod p.q)) :
      ((List.ofFn fun i : Fin p.n => List.ofFn fun j : Fin cols => (ZMod.cast (M i j) : ℤ)).all
        fun row => decide (row.length = cols)) = true := by
    rw [List.all_eq_true]
    intro row hrow
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hrow
    simp
  cases oz with
  | none =>
    simp [lyubashevskyVerifyList, lyubashevskyFamily, lyubashevsky]
  | some z =>
    cases hq : decide (1 < p.q)
    · simp only [lyubashevskyFamily, hq, Bool.false_and]
    · simp [lyubashevskyVerifyList, hrows, inBoxList_ofFn, lyubashevskyVerifyEqList_ofFn,
        lyubashevskyFamily, lyubashevsky, hq, Bool.and_assoc]

/-- Complete raw-word characterization of `lyubashevskyVerifyWord`: it accepts `(p, yw, ww, cw, zw)`
if and only if `1 < p.q` and `yw`, `ww`, `cw`, and `zw` are the canonical encodings of a typed
statement `y`, commitment `w`, challenge `c`, and response `oz` accepted by
`lyubashevskyFamily p`. -/
theorem lyubashevskyVerifyWord_eq_true_iff (p : LyubashevskyParams)
    (yw ww cw zw : List Bool) :
    lyubashevskyVerifyWord (p, yw, ww, cw, zw) = true ↔
      1 < p.q ∧
        ∃ y w c oz,
          lyubashevskyEncoding.statement p y = yw ∧
          lyubashevskyEncoding.commitment p w = ww ∧
          lyubashevskyEncoding.challenge p c = cw ∧
          lyubashevskyEncoding.response p oz = zw ∧
          (lyubashevskyFamily p).Accepts y w c oz := by
  constructor
  · intro h
    have h' := h
    dsimp only [lyubashevskyVerifyWord] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨⟨hq, hy⟩, hw⟩, hc⟩, hoz⟩, _⟩ := h'
    obtain ⟨y, hy⟩ := (canonical_statement_iff p yw).mp hy
    obtain ⟨w, hw⟩ := (canonical_commitment_iff p.n p.q ww).mp hw
    obtain ⟨c, hc⟩ := (canonical_challenge_iff p.k cw).mp hc
    obtain ⟨oz, hoz⟩ := (canonical_response_iff p.m zw).mp hoz
    change lyubashevskyEncoding.commitment p w = ww at hw
    change lyubashevskyEncoding.challenge p c = cw at hc
    change lyubashevskyEncoding.response p oz = zw at hoz
    refine ⟨hq, y, w, c, oz, hy, hw, hc, hoz, ?_⟩
    rw [← hy, ← hw, ← hc, ← hoz, verifierRealizedBy_lyubashevskyVerifyWord] at h
    exact h
  · rintro ⟨_, y, w, c, oz, rfl, rfl, rfl, rfl, hacc⟩
    rw [verifierRealizedBy_lyubashevskyVerifyWord]
    exact hacc

/-- On any encoded statement and challenge, `lyubashevskyVerifyWord` decides `AcceptsWord` for
arbitrary raw commitment and response words `ww` and `zw`. -/
theorem lyubashevskyVerifyWord_eq_true_iff_acceptsWord (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (ww : List Bool) (c : BitString p.k) (zw : List Bool) :
    lyubashevskyVerifyWord
        (p, lyubashevskyEncoding.statement p y, ww,
          lyubashevskyEncoding.challenge p c, zw) = true ↔
      AcceptsWord lyubashevskyFamily lyubashevskyEncoding p y ww c zw := by
  rw [lyubashevskyVerifyWord_eq_true_iff]
  constructor
  · rintro ⟨_, y', w, c', oz, hy, hw, hc, hoz, hacc⟩
    obtain rfl := (lyubashevskyEncoding.statement p).injective hy
    obtain rfl := (lyubashevskyEncoding.challenge p).injective hc
    exact ⟨w, oz, hw, hoz, hacc⟩
  · rintro ⟨w, oz, hw, hoz, hacc⟩
    have hq : 1 < p.q := by
      simp only [Accepts, lyubashevskyFamily, Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact hacc.1
    exact ⟨hq, y, w, c, oz, rfl, hw, rfl, hoz, hacc⟩

/-- **Lyubashevsky's identification protocol has an efficient polynomial-time verifier.** -/
theorem efficientVerifier_lyubashevsky :
    EfficientVerifier lyubashevskyFamily lyubashevskyEncoding :=
  ⟨lyubashevskyVerifyWord, computableInPolyTime_lyubashevskyVerifyWord,
    verifierRealizedBy_lyubashevskyVerifyWord⟩

/-! #### Part 2: Strict-PPT simulator (`lyubashevskySimulateCoins`, `lyubashevskySimulateWord`) -/

/-- Compute the simulated commitment vector `w = (A z - T ĉ) mod q` as a list of `n` canonical
integer representatives. -/
def lyubashevskySimCommitList (n m k q : ℕ) (A T : List (List ℤ)) (z : List ℤ) (c : List Bool) :
    List ℤ :=
  (List.range n).map fun i =>
    zmodReduce q
      (ListMatrix.dotProduct m (A.getD i []) z -
        ListMatrix.dotProduct k (T.getD i []) (challengeIntList k c))

theorem lyubashevskySimCommitList_ofFn (n m k q : ℕ)
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (T : Matrix (Fin n) (Fin k) (ZMod q))
    (z : Fin m → ℤ) (c : BitString k) :
    lyubashevskySimCommitList n m k q
      (List.ofFn fun r : Fin n => List.ofFn fun col : Fin m => ZMod.cast (A r col))
      (List.ofFn fun r : Fin n => List.ofFn fun col : Fin k => ZMod.cast (T r col))
      (List.ofFn z) (List.ofFn c) =
      List.ofFn fun i : Fin n =>
        ZMod.cast ((A *ᵥ (Int.cast ∘ z) - T *ᵥ (Int.cast ∘ lyubashevskyChallenge c)) i) := by
  rw [lyubashevskySimCommitList, challengeIntList_ofFn, ← List.map_coe_finRange_eq_range,
    List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, zmodReduce_eq_cast, Int.cast_sub,
    ListMatrix.intCast_dotProduct_matrix_ofFn A z i,
    ListMatrix.intCast_dotProduct_matrix_ofFn T (lyubashevskyChallenge c) i]
  rfl

/-- Deterministic postprocessing of a candidate response list `z : List ℤ` in Lyubashevsky's
simulator: check `1 < q`, `β ≤ γ`, and `z ∈ [-(γ - β), γ - β]^m` and, if so, return the encoded
commitment `w = A z - T ĉ` and encoded response `some z`. -/
def lyubashevskySimulatePostprocess
    (inp : (LyubashevskyParams × List Bool × List Bool) × List ℤ) :
    Option (List Bool × List Bool) :=
  let ((p, yw, cw), z) := inp
  if decide (1 < p.q) && decide (p.β ≤ p.γ) && inBoxList p.m (p.γ - p.β) z then
    some (
      encList encIntBin
        (lyubashevskySimCommitList p.n p.m p.k p.q
          (intMatrixDecoder.decode (undelimit yw))
          (intMatrixDecoder.decode (dropDelimited yw))
          z cw),
      encSilentOption (encList encIntBin) (some z))
  else
    none

/-- `lyubashevskySimulatePostprocess` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskySimulatePostprocess :
    ComputableInPolyTime lyubashevskySimulatePostprocess
      (encProd (encSimulatorWordInput encLyubashevskyParams) (encList encIntBin))
      encCommitResponseOrAbort := by
  have _ : ComputableInPolyTime
      (fun inp : (LyubashevskyParams × List Bool × List Bool) × List ℤ =>
        encList encIntBin (lyubashevskySimCommitList inp.1.1.n inp.1.1.m inp.1.1.k inp.1.1.q
          (intMatrixDecoder.decode (undelimit inp.1.2.1))
          (intMatrixDecoder.decode (dropDelimited inp.1.2.1)) inp.2 inp.1.2.2))
      (encProd (encSimulatorWordInput encLyubashevskyParams) (encList encIntBin)) encBits :=
    (by realize_ppt [encSimulatorWordInput, lyubashevskySimCommitList] : ComputableInPolyTime
      (fun inp : (LyubashevskyParams × List Bool × List Bool) × List ℤ =>
        lyubashevskySimCommitList inp.1.1.n inp.1.1.m inp.1.1.k inp.1.1.q
          (intMatrixDecoder.decode (undelimit inp.1.2.1))
          (intMatrixDecoder.decode (dropDelimited inp.1.2.1)) inp.2 inp.1.2.2)
      (encProd (encSimulatorWordInput encLyubashevskyParams) (encList encIntBin))
      (encList encIntBin)).encoding_comp
  realize_ppt [lyubashevskySimulatePostprocess, encSimulatorWordInput]

/-- Coin-realized deterministic simulator for Lyubashevsky's identification protocol: map
`m * width` fair coin bits to `z ∈ [-γ, γ]^m` via `sampleIntBoxListCoins` and apply
`lyubashevskySimulatePostprocess`. -/
def lyubashevskySimulateCoins
    (inp : (LyubashevskyParams × List Bool × List Bool) × List Bool) :
    Option (List Bool × List Bool) :=
  let ((p, yw, cw), coins) := inp
  lyubashevskySimulatePostprocess
    ((p, yw, cw), sampleIntBoxListCoins p.γ p.m p.width coins)

/-- `lyubashevskySimulateCoins` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskySimulateCoins :
    ComputableInPolyTime lyubashevskySimulateCoins
      (encProd (encSimulatorWordInput encLyubashevskyParams) encBits)
      encCommitResponseOrAbort := by
  realize_ppt [lyubashevskySimulateCoins]

/-- Uniform strict-PPT simulator program for `lyubashevskyFamily` on words: the certificate of
`lyubashevskySimulator`, which it computes on encodings (`eval_lyubashevskySimulateWord`). -/
noncomputable def lyubashevskySimulateWord
    (inp : LyubashevskyParams × List Bool × List Bool) :
    ProbComp (Option (List Bool × List Bool)) :=
  let (p, _, _) := inp
  (fun z => lyubashevskySimulatePostprocess (inp, z)) <$>
    sampleIntBoxList p.γ p.m p.width

/-- `lyubashevskySimulateWord` is uniformly strict PPT. -/
theorem isPPTOn_lyubashevskySimulateWord :
    IsPPTOn (encSimulatorWordInput encLyubashevskyParams)
      encCommitResponseOrAbort lyubashevskySimulateWord :=
  (isPPTOn_sampleIntBoxList (by realize_ppt [encSimulatorWordInput])
    (by realize_ppt [encSimulatorWordInput]) (by realize_ppt [encSimulatorWordInput])).map_with
    computableInPolyTime_lyubashevskySimulatePostprocess

/-- `lyubashevskySimulateWord` has the same evaluation law as running `lyubashevskySimulateCoins`
on `m * width` uniform fair coin bits. -/
theorem eval_lyubashevskySimulateWord_eq_coins
    (inp : LyubashevskyParams × List Bool × List Bool) :
    ProbComp.eval (lyubashevskySimulateWord inp) =
      (BitString.uniformList (inp.1.m * inp.1.width)).map
        (fun coins => lyubashevskySimulateCoins (inp, coins)) := by
  rw [lyubashevskySimulateWord, ProbComp.eval_map, eval_sampleIntBoxList_eq_coins, PMF.map_comp]
  rfl

/-- On canonical encoded statements and challenges, `lyubashevskySimulatePostprocess` computes the
exact simulator's postprocessing of a candidate vector `z ∈ [-γ, γ]^m`. -/
theorem lyubashevskySimulatePostprocess_ofFn (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) ×
      Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (c : BitString p.k) (z : Fin p.m → ℤ) :
    lyubashevskySimulatePostprocess
      ((p, lyubashevskyEncoding.statement p y, lyubashevskyEncoding.challenge p c),
        List.ofFn z) =
      if 1 < p.q ∧ p.β ≤ p.γ ∧ z ∈ intBox (Fin p.m) (p.γ - p.β) then
        some (lyubashevskyEncoding.commitment p
            (y.1 *ᵥ (Int.cast ∘ z) - y.2 *ᵥ (Int.cast ∘ lyubashevskyChallenge c)),
          lyubashevskyEncoding.response p (some z))
      else
        none := by
  dsimp only [lyubashevskySimulatePostprocess, lyubashevskyEncoding]
  rw [undelimit_encProd, dropDelimited_encProd, decode_encZModMatrix, decode_encZModMatrix,
    encBitString_apply, inBoxList_ofFn, lyubashevskySimCommitList_ofFn]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  split_ifs <;> rfl

/-- Exact `PMF` non-abort simulator for `lyubashevskyFamily`: runs `lyubashevskySimulate` when
`1 < p.q`, and unconditionally aborts at degenerate moduli `p.q ≤ 1`. -/
noncomputable def lyubashevskyFamilySimulate (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (c : BitString p.k) : PMF (Option ((Fin p.n → ZMod p.q) × (Fin p.m → ℤ))) :=
  if 1 < p.q then lyubashevskySimulate p.n p.m p.k p.q p.γ p.β y c else PMF.pure none

/-- Lyubashevsky's simulator with fair coins: sample `z` from the fair-bit integer box
`sampleIntBoxVec γ m width`, keep it only when `1 < q`, `β ≤ γ`, and `z ∈ [-(γ - β), γ - β]^m`,
and solve the verification equation for the commitment `w = A z - T ĉ`. It approximates
`lyubashevskyFamilySimulate`, which samples `[-γ, γ]^m` exactly when `1 < q`
(`simulatorRealizedBy_lyubashevskySimulator`). -/
noncomputable def lyubashevskySimulator :
    NonAbortSimulator LyubashevskyParams
      (fun p => Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
      (fun p => Fin p.n → ZMod p.q) (fun p => BitString p.k) (fun p => Fin p.m → ℤ) :=
  fun p y c => (fun z => if 1 < p.q ∧ p.β ≤ p.γ ∧ z ∈ intBox (Fin p.m) (p.γ - p.β) then
      some (y.1 *ᵥ (Int.cast ∘ z) - y.2 *ᵥ (Int.cast ∘ lyubashevskyChallenge c), z)
    else none) <$> sampleIntBoxVec p.γ p.m p.width

/-- On encoded statements and challenges, `lyubashevskySimulateWord` computes the encoded output of
`lyubashevskySimulator`. -/
theorem eval_lyubashevskySimulateWord (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (c : BitString p.k) :
    ProbComp.eval (lyubashevskySimulateWord
        (p, lyubashevskyEncoding.statement p y, lyubashevskyEncoding.challenge p c)) =
      (ProbComp.eval (lyubashevskySimulator p y c)).map (Option.map fun tz =>
        (lyubashevskyEncoding.commitment p tz.1, lyubashevskyEncoding.response p (some tz.2))) := by
  rw [lyubashevskySimulateWord, ProbComp.eval_map, eval_sampleIntBoxList_eq_map_ofFn, PMF.map_comp,
    lyubashevskySimulator, ProbComp.eval_map, PMF.map_comp]
  congr 1 with z : 1
  simp only [Function.comp_apply, lyubashevskySimulatePostprocess_ofFn]
  split_ifs <;> rfl

/-- `lyubashevskySimulator` is uniformly strict PPT, certified by `lyubashevskySimulateWord`. -/
theorem isPPT_lyubashevskySimulator :
    NonAbortSimulator.IsPPT lyubashevskyEncoding lyubashevskySimulator :=
  isPPTOn_encSimulatorInput_of_word lyubashevskyEncoding isPPTOn_lyubashevskySimulateWord
    fun s => by rw [eval_lyubashevskySimulateWord, ProbComp.eval_map]

/-- **Simulator realization.** `lyubashevskySimulator` is within statistical distance
`m * ((2 * γ + 1) / 2 ^ width)` of `lyubashevskyFamilySimulate`. -/
theorem simulatorRealizedBy_lyubashevskySimulator :
    SimulatorRealizedBy lyubashevskyFamilySimulate
      lyubashevskySimulator
      (fun p => (p.m : ℝ≥0∞) * ((2 * p.γ + 1 : ℝ≥0∞) / 2 ^ p.width)) := by
  intro p y c
  by_cases hq : 1 < p.q
  · simp only [lyubashevskyFamilySimulate, hq, ↓reduceIte, lyubashevskySimulate, boxReject,
      shiftReject, PMF.map_comp, lyubashevskySimulator, ProbComp.eval_map, true_and]
    convert (closeTo_uniform_intBox_sampleIntBoxVec p.γ p.m p.width).map _ using 2
    congr 1 with z : 1
    simp only [Function.comp_apply, add_zero]
    by_cases hβ : p.β ≤ p.γ
    · simp only [hβ, ↓reduceIte, true_and]
      split_ifs <;> rfl
    · simp [hβ]
  · simp only [lyubashevskyFamilySimulate, hq, ↓reduceIte, lyubashevskySimulator,
      ProbComp.eval_map, false_and, PMF.map, Function.comp_def, PMF.bind_const]
    exact (CloseTo.refl _).mono zero_le

/-- Witness-statement relation for `lyubashevskyFamily` at norm bound `η p`, bundling the
rejection-sampling parameter conditions `p.β ≤ p.γ` and `p.k * η p ≤ p.β` required for perfect
non-abort HVZK. -/
def lyubashevskyFamilyRelation (η : LyubashevskyParams → ℕ) (p : LyubashevskyParams)
    (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q)) : Prop :=
  p.β ≤ p.γ ∧ p.k * η p ≤ p.β ∧ lyubashevskyRelation (η p) S y

instance (η : LyubashevskyParams → ℕ) (p : LyubashevskyParams)
    (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q)) :
    Decidable (lyubashevskyFamilyRelation η p S y) := by
  unfold lyubashevskyFamilyRelation lyubashevskyRelation
  infer_instance

/-- At every parameter record `p : LyubashevskyParams`, `lyubashevskyFamilySimulate` is a perfect
`NonAbortSpecialHVZK` simulator for `lyubashevskyFamilyRelation η p`. -/
theorem lyubashevskyFamily_nonAbortSpecialHVZK (η : LyubashevskyParams → ℕ)
    (p : LyubashevskyParams) :
    (lyubashevskyFamily p).NonAbortSpecialHVZK (lyubashevskyFamilyRelation η p)
      (lyubashevskyFamilySimulate p) where
  accepts y c t z h := by
    by_cases hq : 1 < p.q
    · rw [lyubashevskyFamilySimulate, ite_eq_left hq] at h
      obtain ⟨oz, hoz, hsome⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      cases oz with
      | none => cases hsome
      | some z' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        simp only [Accepts, lyubashevskyFamily, hq, decide_true, Bool.true_and]
        exact lyubashevsky_accepts_some_iff.mpr ⟨le_of_some_mem_support_boxReject hoz,
          mem_intBox_of_some_mem_support_boxReject hoz, (sub_add_cancel _ _).symm⟩
    · rw [lyubashevskyFamilySimulate, ite_eq_right hq, PMF.mem_support_pure_iff] at h
      cases h
  acceptedTranscript_eq S y hSy c := by
    by_cases hq : 1 < p.q
    · rw [lyubashevskyFamilySimulate, ite_eq_left hq]
      have hfam : (lyubashevskyFamily p).acceptedTranscript S y c =
          (lyubashevsky p.n p.m p.k p.q p.γ p.β).acceptedTranscript S y c := by
        simp only [acceptedTranscript, transcript, lyubashevskyFamily, hq, ↓reduceIte]
        rfl
      rw [hfam]
      exact (lyubashevsky_nonAbortSpecialHVZK hSy.1 hSy.2.1).acceptedTranscript_eq S y hSy.2.2 c
    · rw [lyubashevskyFamilySimulate, ite_eq_right hq, acceptedTranscript, transcript,
        PMF.map_comp]
      have hconst :
          ((fun tz : (Fin p.n → ZMod p.q) × Option (Fin p.m → ℤ) =>
              tz.2.map fun z => (tz.1, z)) ∘
            fun ts : (Fin p.n → ZMod p.q) × (lyubashevskyFamily p).State =>
              (ts.1, (lyubashevskyFamily p).respond S y ts.2 c)) =
          Function.const _ none := by
        funext ts
        change Option.map (fun z => (ts.1, z))
          (if 1 < p.q then (lyubashevsky p.n p.m p.k p.q p.γ p.β).respond S y ts.2 c else none) =
          none
        rw [ite_eq_right hq]
        rfl
      rw [hconst, PMF.map_const]

/-- **Efficient non-abort special HVZK for Lyubashevsky's identification protocol.** For any witness
norm schedule `η : LyubashevskyParams → ℕ`, `lyubashevskySimulator` realizes non-abort special
HVZK for `lyubashevskyFamilyRelation η` with statistical error `m * ((2 * γ + 1) / 2 ^ width)`. -/
theorem efficientNonAbortSpecialHVZK_lyubashevsky (η : LyubashevskyParams → ℕ) :
    EfficientNonAbortSpecialHVZK lyubashevskyFamily
      (lyubashevskyFamilyRelation η)
      lyubashevskyEncoding
      lyubashevskyFamilySimulate
      (fun p => (p.m : ℝ≥0∞) * ((2 * p.γ + 1 : ℝ≥0∞) / 2 ^ p.width)) where
  nonAbortSpecialHVZK := lyubashevskyFamily_nonAbortSpecialHVZK η
  realized := ⟨lyubashevskySimulator, isPPT_lyubashevskySimulator,
    simulatorRealizedBy_lyubashevskySimulator⟩

end IdentificationEfficient

/-! ### Proof of knowledge of relaxed SIS solutions -/

section ProofOfKnowledge

open Probability Turing.MultiTapeTM

/-- Uniform `k`-bit challenges for `lyubashevskyFamily p`. -/
noncomputable def lyubashevskySampleChallenge (p : LyubashevskyParams) :
    ProbComp (BitString p.k) :=
  ProbComp.uniform (BitString p.k)

/-- One machine samples the encoded challenges of `lyubashevskySampleChallenge` from the encoded
parameters, with `k` fair coins. -/
theorem isPPTOn_lyubashevskySampleChallenge :
    IsPPTOn encLyubashevskyParams encBits
      fun p => lyubashevskyEncoding.challenge p <$> lyubashevskySampleChallenge p :=
  ComputableInPolyTime.uniformBitString (k := LyubashevskyParams.k)
    (by fun_prop)

/-- The rewinding knowledge extractor for Lyubashevsky's protocol: run the prover `A` to its
commitment, answer two uniform `k`-bit challenges from the same state, and apply
`lyubashevskyExtractorAdapter` to the two conversations. -/
noncomputable def lyubashevskyKnowledgeExtractor (A : MaliciousProver LyubashevskyParams) :
    LyubashevskyParams × List Bool → ProbComp (List Bool) :=
  knowledgeExtractor lyubashevskyEncoding lyubashevskySampleChallenge
    lyubashevskyExtractorAdapter A

/-- **Lyubashevsky's knowledge extractor is uniform strict PPT** whenever the prover is. -/
theorem isPPTOn_lyubashevskyKnowledgeExtractor {A : MaliciousProver LyubashevskyParams}
    (hA : A.IsPPT encLyubashevskyParams) :
    IsPPTOn (encProd encLyubashevskyParams encBits) encBits
      (lyubashevskyKnowledgeExtractor A) :=
  isPPTOn_knowledgeExtractor (enc := lyubashevskyEncoding) isPPTOn_lyubashevskySampleChallenge
    computableInPolyTime_lyubashevskyExtractorAdapter hA

/-- **Lyubashevsky identification is a proof of knowledge of relaxed SIS solutions.** For the
parameters `p` and on every statement `(A, T)`, if the prover `A` convinces the honest verifier
with probability `ε`, the knowledge extractor outputs the encoding of a nonzero vector of infinity
norm at most `max (2 (γ - β)) 1` in the kernel of `[A | T]` with probability `ε'` such that
`ε ^ 2 - ε / 2 ^ k ≤ ε'`. -/
theorem sq_sub_le_lyubashevskyExtractionGame (A : MaliciousProver LyubashevskyParams)
    (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q)) :
    (Game.succProbability (acceptanceGame lyubashevskyFamily lyubashevskyEncoding A p y
        (PMF.uniformOfFintype (BitString p.k))) : ℝ) ^ 2 -
      Game.succProbability (acceptanceGame lyubashevskyFamily lyubashevskyEncoding A p y
        (PMF.uniformOfFintype (BitString p.k))) / 2 ^ p.k ≤
      Game.succProbability (extractionGame lyubashevskyEncoding encLyubashevskyExtracted
        (fun p u y => SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (p.γ - p.β)) 1) u)
        (lyubashevskyKnowledgeExtractor A) p y) := by
  have h := sq_sub_le_extractionGame efficientSpecialSoundness_lyubashevsky.specialSoundness
    extractorRealizedBy_lyubashevskyExtractorAdapter A p y
    (sampleChallenge := lyubashevskySampleChallenge) (ProbComp.eval_uniform _)
  simpa only [lyubashevskyKnowledgeExtractor, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

end ProofOfKnowledge

end Cslib.Crypto.Protocols.SigmaProtocol

end
