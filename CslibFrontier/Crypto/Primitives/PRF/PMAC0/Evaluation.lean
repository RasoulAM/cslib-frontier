/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# Deterministic word evaluation of PMAC0

This module develops the flat-word representation, affine mask evaluator, XOR digest
queries, ideal table digest, fair-bit mask wrapper, and deterministic word evaluator for
PMAC0 ([BonehShoup2023], v0.6, §6.11, Figure 6.9, and §7.3.3, printed p. 266).

* **Affine mask on words**: evaluates the affine mask of §7.3.3 on the existing XOR-hash
  query format, reading the unary position before the most-significant-first residue, adding
  the one-based multiple of the mask key modulo the public modulus, and returning the residue
  in binary.
* **Messages and XOR digest**: concatenates fixed-width binary residue encodings, recognizes
  that domain, splits flat words into blocks, queries an inner table at position-tagged
  blocks, XORs the replies, identifies the digest under a fixed table, and proves pairwise
  universality on bounded block words under a uniform table.
* **Mask reduction wrapper**: instantiates the word hash-then-PRF wrapper with a
  polynomial-time domain test for tagged input words and independent fair-bit sampling for
  the private mask. At parameter `n` the sampler reads the modulus bit length plus `n` fair
  bits; reading this word modulo `p` changes the uniform mask law by at most `1 / 2 ^ n`.
* **Deterministic evaluation**: accepts the flat encoding of a bounded residue list,
  evaluates the masked blocks in their positions, XORs the fixed-width replies, and applies
  the outer function.

## Main definitions

* `Cslib.Crypto.PRF.PMAC0MaskInput`: parameters, mask key, and position-tagged query.
* `Cslib.Crypto.PRF.pmac0MaskedWord`: the executable mask step on words.
* `Cslib.Crypto.PRF.pmac0MessageWord`: concatenate the padded binary residue words.
* `Cslib.Crypto.PRF.pmac0MessageWordValid`: accept a bounded concatenation of residue words.
* `Cslib.Crypto.PRF.pmac0DigestQueries`: execute the existing XOR digest on a flat message.
* `Cslib.Crypto.PRF.pmac0DigestFromTable`: the XOR digest of a flat word using a fixed table.
* `Cslib.Crypto.PRF.pmac0MaskKeyWidth`: the number of fair bits read for the mask.
* `Cslib.Crypto.PRF.pmac0MaskWordHash`: the scheduled affine mask with a fair-bit key.
* `Cslib.Crypto.PRF.PMAC0WordInput`: the parameters, key words and message.
* `Cslib.Crypto.PRF.encPMAC0WordInput`: the framed evaluator input.
* `Cslib.Crypto.PRF.pmac0WordEval`: the deterministic word evaluator.

## Main results

* `Cslib.Crypto.PRF.computableInPolyTime_pmac0MaskedWord`: a uniform polynomial-time
  certificate for the encoded evaluator.
* `Cslib.Crypto.PRF.pmac0MaskedWord_tagged`: the evaluator agrees with the residue
  construction on a tagged binary block.
* `Cslib.Crypto.PRF.pmac0MessageWordValid_iff`: exact recognition of encoded residue lists.
* `Cslib.Crypto.PRF.computableInPolyTime_pmac0MessageWordValid`: polynomial-time domain
  recognition.
* `Cslib.Crypto.PRF.isOraclePPTOn_pmac0DigestQueries`: the digest program is strict oracle PPT.
* `Cslib.Crypto.PRF.queriesSatisfy_pmac0DigestQueries_length`: exact tagged-request width.
* `Cslib.Crypto.PRF.run_pmac0DigestQueries`: agreement with the typed XOR digest.
* `Cslib.Crypto.PRF.run_pmac0DigestQueries_randomFunctionOracle`: agreement with the table
  digest.
* `Cslib.Crypto.PRF.isUniversalHash_pmac0DigestFromTable`: the pairwise collision bound.
* `Cslib.Crypto.PRF.closeTo_uniform_pmac0MaskKey`: statistical error of the fair-bit mask.
* `Cslib.Crypto.PRF.isOraclePPT_pmac0MaskReduction`: the strict oracle-PPT certificate
  for the existing hash-then-PRF wrapper specialized to this mask.
* `Cslib.Crypto.PRF.computableInPolyTime_pmac0WordEval`: uniform deterministic polynomial time.
* `Cslib.Crypto.PRF.pmac0WordEval_eq_table`: agreement with the fixed-key table evaluator.
* `Cslib.Crypto.PRF.pmac0WordEval_eq_pmac0`: agreement with the typed PMAC0 construction.
-/

public section

namespace Cslib.Crypto.PRF

/-! ## Word evaluation of the PMAC0 affine mask -/

section

open Turing.MultiTapeTM

/-- Input to the PMAC0 mask evaluator on an XOR-hash tagged word. -/
structure PMAC0MaskInput where
  /-- Modulus for block arithmetic. -/
  modulus : ℕ
  /-- Width of the padded unary position prefix. -/
  cap : ℕ
  /-- Minimum width of the binary result. -/
  width : ℕ
  /-- Mask key as a binary natural. -/
  mask : ℕ
  /-- Padded unary position followed by the binary residue. -/
  request : List Bool

/-- The delimited fields are the binary modulus, unary block cap, unary residue width and
binary mask key, in that order. The trailing request is the raw query word. -/
enc_structure encPMAC0MaskInput : PMAC0MaskInput where
  modulus : encNat,
  cap : encUnary,
  width : encUnary,
  mask : encNat,
  request : encBits

/-- Apply the PMAC0 affine mask to a block value at a zero-based position.
Return the most-significant-first residue word, padded to the requested width. -/
@[expose] def pmac0MaskedBlockWord (modulus width mask block position : ℕ) : List Bool :=
  BitString.binaryWord width ((block + (position + 1) * mask) % modulus)

/-- The mask can be composed with binary modulus, key, block and position computations
and a unary output-width computation. -/
theorem computableInPolyTime_pmac0MaskedBlockWord {α : Type} {enc : α ↪ List Bool}
    {modulus width mask block position : α → ℕ}
    (hp : ComputableInPolyTime modulus enc encNat)
    (hw : ComputableInPolyTime width enc encUnary)
    (hk : ComputableInPolyTime mask enc encNat)
    (hb : ComputableInPolyTime block enc encNat)
    (hi : ComputableInPolyTime position enc encNat) :
    ComputableInPolyTime (fun x => pmac0MaskedBlockWord
      (modulus x) (width x) (mask x) (block x) (position x)) enc encBits :=
  Complexity.binaryWord_polyTime hw (by realize_ppt)

/-- The binary affine mask represents the typed masked residue. -/
theorem pmac0MaskedBlockWord_eq {p ℓ : ℕ} [NeZero p] (width mask : ℕ)
    (block : ZMod p) (i : Fin ℓ) :
    pmac0MaskedBlockWord p width mask block.val i.val =
      BitString.binaryWord width (pmac0MaskedBlock (mask : ZMod p) (block, i)).val := by
  simp [pmac0MaskedBlockWord, ← ZMod.val_natCast, pmac0MaskedBlock, Nat.cast_add, Nat.cast_mul]

/-- Evaluate the PMAC0 affine mask on a position-tagged query. Decode the position by counting
true bits in the position prefix. Encode the resulting residue most significant bit first,
padded with leading zeros up to the supplied width. This total evaluator also processes
malformed requests. Prefixes with the same true-bit count and the same suffix give the
same result. The caller is responsible for validating requests. -/
@[expose] def pmac0MaskedWord (input : PMAC0MaskInput) : List Bool :=
  pmac0MaskedBlockWord input.modulus input.width input.mask
    (BitString.binaryValue (input.request.drop input.cap))
    ((input.request.take input.cap).count true)

/-- PMAC0 masking is uniform polynomial time for the framed input encoding. -/
@[fun_prop]
theorem computableInPolyTime_pmac0MaskedWord :
    ComputableInPolyTime pmac0MaskedWord encPMAC0MaskInput encBits :=
  computableInPolyTime_pmac0MaskedBlockWord (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

/-- With a positive modulus that fits the declared bit width, the output occupies exactly
that width, for every query word and mask key. -/
theorem length_pmac0MaskedWord (input : PMAC0MaskInput) (hpos : 0 < input.modulus)
    (hfit : input.modulus ≤ 2 ^ input.width) :
    (pmac0MaskedWord input).length = input.width :=
  BitString.length_binaryWord ((Nat.mod_lt _ hpos).trans_le hfit)

/-- On the tagged encoding of a residue, word evaluation represents the masked residue of
[BonehShoup2023], v0.6, §7.3.3, with the same one-based mask as the typed construction. -/
theorem pmac0MaskedWord_tagged {p ℓ : ℕ} [NeZero p] (width : ℕ)
    (mask block : ZMod p) (i : Fin ℓ) :
    pmac0MaskedWord ⟨p, ℓ, width, mask.val,
      UHF.xorHashTaggedWord ℓ (BitString.binaryWord width block.val) i.val⟩ =
      BitString.binaryWord width (pmac0MaskedBlock mask (block, i)).val := by
  simp only [pmac0MaskedWord, UHF.drop_xorHashTaggedWord i.isLt.le,
    UHF.count_take_xorHashTaggedWord i.isLt.le, BitString.binaryValue_binaryWord]
  simpa only [ZMod.natCast_zmod_val] using pmac0MaskedBlockWord_eq width mask.val block i

end

/-! ## PMAC0 messages and the XOR digest on words -/

section

open Cslib.Probability Turing.MultiTapeTM

/-- Encode the residues in list order as fixed-width, most-significant-first binary blocks,
with zero padding on the left and no separators. The modulus must fit for every block to have
the declared width. -/
@[expose] def pmac0MessageWord {p : ℕ} (width : ℕ) (blocks : List (ZMod p)) : List Bool :=
  blocks.flatMap fun block => BitString.binaryWord width block.val

/-- Test alignment and the cap, then check that every binary block represents a residue
strictly below the modulus. Blocks are most significant bit first. -/
@[expose] def pmac0MessageWordValid (p ℓ width : ℕ) (word : List Bool) : Bool :=
  boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 word &&
    (BitString.listRows (word.length / width) width word).all
      fun row => decide (BitString.binaryValue row < p)

private theorem pmac0Rows_flatMap {p width : ℕ} [NeZero p] (hwidth : 0 < width)
    (hfit : p ≤ 2 ^ width) (blocks : List (ZMod p)) :
    let encode := fun block : ZMod p => BitString.binaryWord width block.val
    let word := pmac0MessageWord width blocks
    word.length = blocks.length * width ∧
      BitString.listRows (word.length / width) width word = blocks.map encode := by
  intro encode word
  have hblock (block : ZMod p) : (encode block).length = width :=
    BitString.length_binaryWord ((ZMod.val_lt block).trans_le hfit)
  have hlen : word.length = blocks.length * width :=
    List.length_flatMap_of_forall_length_eq fun b _ => hblock b
  refine ⟨hlen, ?_⟩
  rw [hlen, Nat.mul_div_cancel _ hwidth]
  simpa only [word, pmac0MessageWord, List.length_map, List.flatMap_def] using
    BitString.listRows_flatten (blocks.map encode) (by
      intro row hrow
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hrow
      exact hblock b)

/-- With width large enough for the modulus, the accepted words are exactly the encoded
lists of at most `ℓ` residues. At width zero the only accepted word is empty. -/
theorem pmac0MessageWordValid_iff {p ℓ width : ℕ} [NeZero p]
    (hfit : p ≤ 2 ^ width) {word : List Bool} :
    pmac0MessageWordValid p ℓ width word = true ↔
      ∃ blocks : List (ZMod p), blocks.length ≤ ℓ ∧ word = pmac0MessageWord width blocks := by
  simp only [pmac0MessageWordValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hvalid, hrows⟩
    have halign := (boundedBlockWordValid_spec.mp hvalid).1
    let rows := BitString.listRows (word.length / width) width word
    let blocks := rows.map fun row => (BitString.binaryValue row : ZMod p)
    refine ⟨blocks, ?_, ?_⟩
    · simpa only [blocks, rows, List.length_map, BitString.length_listRows] using
        boundedBlockWordValid_blockCount_le hvalid
    · have hencode : blocks.map (fun block => BitString.binaryWord width block.val) = rows := by
        rw [show blocks = rows.map (fun row => (BitString.binaryValue row : ZMod p)) from rfl,
          List.map_map]
        conv_rhs => rw [← List.map_id rows]
        apply List.map_congr_left
        intro row hr
        have hlt := hrows row hr
        simp only [Function.comp_def, ZMod.val_natCast_of_lt hlt, id_eq]
        simpa only [BitString.length_of_mem_listRows hr] using BitString.binaryWord_binaryValue row
      rw [pmac0MessageWord, List.flatMap_def, hencode]
      exact (BitString.flatten_listRows_of_length
        (Nat.div_mul_cancel halign).symm).symm
  · rintro ⟨blocks, hcap, rfl⟩
    by_cases hzero : width = 0
    · subst width
      have hempty : pmac0MessageWord 0 blocks = [] :=
        List.flatMap_eq_nil_iff.mpr fun b _ =>
          List.length_eq_zero_iff.mp (BitString.length_binaryWord ((ZMod.val_lt b).trans_le hfit))
      simp [hempty, BitString.listRows, boundedBlockWordValid_spec]
    obtain ⟨hlen, hrows⟩ := pmac0Rows_flatMap (Nat.pos_of_ne_zero hzero) hfit blocks
    refine ⟨boundedBlockWordValid_spec.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hlen]
      exact Nat.dvd_of_mod_eq_zero (Nat.mul_mod_left _ _)
    · rw [hlen]
      exact Nat.mul_le_mul_right _ hcap
    · rw [hrows]
      intro row hrow
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hrow
      simpa only [BitString.binaryValue_binaryWord] using ZMod.val_lt b

/-- The flat residue domain is decidable in polynomial time when the encoded parameters
compute a binary modulus and unary block cap and width in polynomial time. -/
theorem computableInPolyTime_pmac0MessageWordValid {α : Type} {enc : α ↪ List Bool}
    {p ℓ width : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun x => pmac0MessageWordValid (p x.1) (ℓ x.1) (width x.1) x.2)
      (encProd enc encBits) encBool := by
  have _ := ComputableInPolyTime.bitsBinaryValue
  realize_ppt [pmac0MessageWordValid, boundedBlockWordValid]

/-- Split a flat message and evaluate the XOR digest through position-tagged calls.
The caller checks the message domain; this program takes only complete blocks up to the cap. -/
@[expose] def pmac0DigestQueries (ℓ width digestWidth : ℕ) (word : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  UHF.xorHashWordQueries ℓ digestWidth (BitString.listRows (word.length / width) width word)

/-- A retained block and its index produce a tag and block of the scheduled total width. -/
theorem length_xorHashTaggedWord_of_mem_pmac0Rows {ℓ width : ℕ} {word : List Bool}
    {pair : List Bool × ℕ}
    (hpair : pair ∈ ((BitString.listRows (word.length / width) width word).take ℓ).zipIdx) :
    (UHF.xorHashTaggedWord ℓ pair.1 pair.2).length = ℓ + width := by
  have hidx := List.snd_lt_add_of_mem_zipIdx hpair
  rw [Nat.zero_add] at hidx
  have hi := hidx.trans_le (List.length_take_le _ _)
  have hblock := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hpair)
  rw [UHF.length_xorHashTaggedWord hi.le, BitString.length_of_mem_listRows hblock]

/-- The digest queries have the scheduled width for every raw message and oracle reply. -/
theorem queriesSatisfy_pmac0DigestQueries_length (ℓ width digestWidth : ℕ) (word : List Bool) :
    (pmac0DigestQueries ℓ width digestWidth word).QueriesSatisfy
      (fun q => q.2.length = ℓ + width) :=
  UHF.queriesSatisfy_xorHashWordQueries (valid := fun q => q.length = ℓ + width)
    (fun _ hpair => length_xorHashTaggedWord_of_mem_pmac0Rows hpair)

/-- The flat-word digest runs in strict oracle polynomial time, including for short replies.
The encoded parameters compute unary block cap, block width and digest width in polynomial time. -/
theorem isOraclePPTOn_pmac0DigestQueries {α : Type} {enc : α ↪ List Bool}
    {ℓ width digestWidth : α → ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hdigest : ComputableInPolyTime digestWidth enc encUnary) :
    IsOraclePPTOn (encProd enc encBits) encBits
      (fun x => pmac0DigestQueries (ℓ x.1) (width x.1) (digestWidth x.1) x.2) := by
  have _ := UHF.isOraclePPTOn_xorHashWordQueries
  realize_ppt [pmac0DigestQueries]

/-- A fixed inner oracle on the encoded residues and tags gives exactly the typed XOR digest. -/
theorem run_pmac0DigestQueries {p ℓ width digestWidth : ℕ} [NeZero p]
    (hwidth : 0 < width) (hfit : p ≤ 2 ^ width)
    (msg : {xs : List (ZMod p) // xs.length ≤ ℓ})
    (f : ZMod p × Fin ℓ → BitString digestWidth) (table : List Bool → List Bool)
    (h : ∀ block (i : Fin ℓ),
      table (UHF.xorHashTaggedWord ℓ (BitString.binaryWord width block.val) i.val) =
        List.ofFn (f (block, i))) :
    (pmac0DigestQueries ℓ width digestWidth (pmac0MessageWord width msg.val)).run
        (fun q => pure (table q.2)) = pure (List.ofFn (UHF.xorHash f msg)) := by
  rw [pmac0DigestQueries, (pmac0Rows_flatMap hwidth hfit msg.val).2]
  exact UHF.run_xorHashWordQueries msg _ f table h

end

/-! ## PMAC0 XOR digests from an ideal table -/

section

open Cslib.Probability
open scoped ENNReal

/-- Split the message into fixed-width blocks and XOR the replies from the table on
position-tagged blocks. The table index consists of a padded unary tag followed by the block. -/
@[expose] def pmac0DigestFromTable {digestWidth : ℕ} (ℓ width : ℕ)
    (table : BitString (ℓ + width) → BitString digestWidth) (word : List Bool) :
    BitString digestWidth :=
  UHF.xorHashWordFromTable ℓ width (fun q => table (BitString.ofList (ℓ + width) q))
    (BitString.listRows (word.length / width) width word)

private theorem boundedBlockWordRows {ℓ width : ℕ} {word : List Bool}
    (hword : boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 word = true) :
    let rows := BitString.listRows (word.length / width) width word
    UHF.xorHashWordValid ℓ width rows = true ∧ rows.flatten = word := by
  have halign := (boundedBlockWordValid_spec.mp hword).1
  intro rows
  refine ⟨?_, BitString.flatten_listRows_of_length (Nat.div_mul_cancel halign).symm⟩
  simp only [UHF.xorHashWordValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, fun _ hr => BitString.length_of_mem_listRows hr⟩
  simpa only [rows, BitString.length_listRows] using
    boundedBlockWordValid_blockCount_le hword

/-- With the fixed-table function oracle the digest program computes the table digest of
the first `ℓ` complete blocks, including on words outside the PMAC0 message domain. -/
theorem run_pmac0DigestQueries_randomFunctionOracle {ℓ width digestWidth : ℕ}
    {word : List Bool}
    (table : BitString (ℓ + width) → BitString digestWidth) :
    (pmac0DigestQueries ℓ width digestWidth word).run
        (fun q => pure (randomFunctionOracle (ℓ + width) table q.2)) =
      pure (List.ofFn (pmac0DigestFromTable ℓ width table word)) := by
  exact UHF.run_xorHashWordQueries_of_blockWidth
    (fun _ hb => BitString.length_of_mem_listRows (List.mem_of_mem_take hb))
    (fun q => table (BitString.ofList (ℓ + width) q)) (randomFunctionOracle (ℓ + width) table)
    (UHF.randomFunctionOracle_xorHashTaggedWord table)

/-- A uniform tagged table gives collision probability at most `2⁻ᵈ` for distinct
aligned words within the block cap, where `d` is the digest width. -/
theorem isUniversalHash_pmac0DigestFromTable (ℓ width digestWidth : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (BitString (ℓ + width) → BitString digestWidth))
      (fun table (word : {w // boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 w = true}) =>
        pmac0DigestFromTable ℓ width table word.val)
      (Fintype.card (BitString digestWidth) : ℝ≥0∞)⁻¹ := by
  let splitBlocks (word : {w : List Bool //
      boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 w = true}) :
      {rows : List (List Bool) // UHF.xorHashWordValid ℓ width rows = true} :=
    ⟨BitString.listRows (word.val.length / width) width word.val,
      (boundedBlockWordRows word.property).1⟩
  have hinj : Function.Injective splitBlocks := by
    intro left right h
    have hflat := congrArg (fun rows => rows.val.flatten) h
    exact Subtype.ext ((boundedBlockWordRows left.property).2.symm.trans
      (hflat.trans (boundedBlockWordRows right.property).2))
  simpa only [pmac0DigestFromTable, splitBlocks] using
    (UHF.isUniversalHash_xorHashWordFromTable ℓ width digestWidth).precompose hinj

end

/-! ## Strict oracle reduction for the PMAC0 affine mask -/

section

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- The number of fair bits for the PMAC0 mask is the modulus bit length plus the security
parameter. -/
@[expose] def pmac0MaskKeyWidth (modulus n : ℕ) : ℕ :=
  modulus.size + n

/-- Apply the encoded PMAC0 mask using a modulus, block cap and width computed from the
input. The fair-bit key is interpreted as a binary natural and reduced modulo the modulus. -/
@[expose] def pmac0MaskWordHashOn {α : Type} (p ℓ width : α → ℕ) (input : α)
    (key request : List Bool) : List Bool :=
  pmac0MaskedWord ⟨p input, ℓ input, width input, BitString.binaryValue key % p input, request⟩

/-- The encoded PMAC0 mask specialized to parameters scheduled by security level. -/
@[expose] def pmac0MaskWordHash (p ℓ width : ℕ → ℕ) (n : ℕ)
    (key request : List Bool) : List Bool :=
  pmac0MaskWordHashOn p ℓ width n key request

/-- With a positive modulus that fits the declared width, the masked word encodes a residue
in exactly that width. -/
theorem pmac0MaskWordHash_width_and_residue {p ℓ width : ℕ → ℕ} {n : ℕ}
    (hfit : p n ≤ 2 ^ width n) (hp : 0 < p n) (key word : List Bool) :
    (pmac0MaskWordHash p ℓ width n key word).length = width n ∧
      BitString.binaryValue (pmac0MaskWordHash p ℓ width n key word) < p n := by
  refine ⟨length_pmac0MaskedWord _ hp hfit, ?_⟩
  simp only [pmac0MaskWordHash, pmac0MaskWordHashOn, pmac0MaskedWord, pmac0MaskedBlockWord,
    BitString.binaryValue_binaryWord]
  exact Nat.mod_lt _ hp

/-- The PMAC0 hash runs in polynomial time from its explicitly encoded parameters,
fair-bit key and tagged query. -/
theorem computableInPolyTime_pmac0MaskWordHashOn {α : Type} {enc : α ↪ List Bool}
    {p ℓ width : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun x => pmac0MaskWordHashOn p ℓ width x.1 x.2.1 x.2.2)
      (encKeyedWordInput enc) encBits := by
  realize_ppt [pmac0MaskWordHashOn]

/-- Polynomial-time PMAC0 masking for parameters scheduled by security level. -/
@[fun_prop]
theorem computableInPolyTime_pmac0MaskWordHash {p ℓ width : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (fun x => pmac0MaskWordHash p ℓ width x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_pmac0MaskWordHashOn hp hℓ hwidth

/-- The prime-field mask draw can be approximated by the actual fair-bit key of the
wrapper. The bound holds for any positive modulus. -/
theorem closeTo_uniform_pmac0MaskKey (p n : ℕ) [NeZero p] :
    CloseTo (PMF.uniformOfFintype (ZMod p))
      ((ProbComp.eval (BitString.sampleList (pmac0MaskKeyWidth p n))).map
        fun key => (BitString.binaryValue key : ZMod p))
      (1 / 2 ^ n) := by
  have hLaw : (ProbComp.eval (ProbComp.sampleModNat (pmac0MaskKeyWidth p n) p)).map
      (Nat.cast : ℕ → ZMod p) =
      (ProbComp.eval (BitString.sampleList (pmac0MaskKeyWidth p n))).map
        (fun key => (BitString.binaryValue key : ZMod p)) := by
    simp only [ProbComp.sampleModNat, ProbComp.sampleBinaryNat, rhl_inline, ZMod.natCast_mod]
  refine hLaw ▸ (closeTo_uniform_sampleModNat (pmac0MaskKeyWidth p n) p).mono ?_
  have hp : (p : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ p.size := by exact_mod_cast (Nat.lt_size_self p).le
  calc (p : ℝ≥0∞) / 2 ^ pmac0MaskKeyWidth p n
      ≤ 2 ^ p.size / (2 ^ p.size * 2 ^ n) := by
        rw [pmac0MaskKeyWidth, pow_add]
        exact ENNReal.div_le_div_right hp _
    _ = 1 / 2 ^ n := by
      simpa only [mul_one] using
        (ENNReal.mul_div_mul_left (c := (2 : ℝ≥0∞) ^ p.size) 1 (2 ^ n)
          (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))

/-- The existing hash-then-PRF wrapper for the affine mask is strict oracle PPT for
polynomial-time schedules, a polynomial-time tagged domain test, and a strict oracle-PPT test. -/
theorem isOraclePPT_pmac0MaskReduction {p ℓ width outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun x => valid x.1 x.2) (encProd encUnary encBits) encBool)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool
      (hashThenPRFWordReduction (fun n => pmac0MaskKeyWidth (p n) n) outLen valid
        (pmac0MaskWordHash p ℓ width) A) :=
  isOraclePPT_hashThenPRFWordReduction (by realize_ppt [pmac0MaskKeyWidth]) hout hvalid
    (computableInPolyTime_pmac0MaskWordHash hp hℓ hwidth) hA

end

/-! ## Deterministic evaluation of PMAC0 on words -/

section

open Cslib.Probability Turing.MultiTapeTM

/-- Input to the PMAC0 word evaluator. -/
structure PMAC0WordInput where
  /-- Public security level. -/
  level : ℕ
  /-- Most-significant-bit-first encoding of the modular mask key. -/
  maskKey : List Bool
  /-- Key of the masked-block function. -/
  innerKey : List Bool
  /-- Key of the digest function. -/
  outerKey : List Bool
  /-- Flat message word. -/
  message : List Bool

/-- The delimited fields are the unary security level and the three raw key words
in mask, inner and outer order. The final field is the flat message word. -/
enc_structure encPMAC0WordInput : PMAC0WordInput where
  level : encUnary,
  maskKey : encBits,
  innerKey : encBits,
  outerKey : encBits,
  message : encBits

/-- Evaluate PMAC0 on a supplied flat message and supplied keys.
Read the mask key most significant bit first and reduce it modulo the modulus.
Zero-pad or truncate each inner reply to the digest width. The outer reply has at
most the scheduled output width. A malformed message returns the empty word. -/
@[expose] def pmac0WordEval (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (input : PMAC0WordInput) : List Bool :=
  let n := input.level
  if pmac0MessageWordValid (p n) (ℓ n) (width n) input.message then
    let blocks := BitString.listRows (input.message.length / width n) (width n) input.message
    let replies := (blocks.take (ℓ n)).zipIdx.map fun (block, i) =>
      inner input.innerKey
        (pmac0MaskWordHash p ℓ width n input.maskKey (UHF.xorHashTaggedWord (ℓ n) block i))
    let digest := BitString.listXor (digestWidth n) replies
    (outer input.outerKey digest).take (outWidth n)
  else []

attribute [local fun_prop] UHF.computableInPolyTime_xorHashTaggedWord

/-- The flat-word PMAC0 evaluator is deterministic polynomial time for polynomial-time
schedules and polynomial-time inner and outer functions. -/
theorem computableInPolyTime_pmac0WordEval {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {inner outer : List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary)
    (hinner : ComputableInPolyTime (fun pair => inner pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (houter : ComputableInPolyTime (fun pair => outer pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (pmac0WordEval p ℓ width digestWidth outWidth inner outer)
      encPMAC0WordInput encBits := by
  have _ := computableInPolyTime_pmac0MessageWordValid hp hℓ hwidth
  have _ := computableInPolyTime_pmac0MaskWordHash hp hℓ hwidth
  have _ := ComputableInPolyTime.zipIdx encBits
  realize_ppt [pmac0WordEval]

/-- The deterministic evaluator agrees with the table interpretation for every
fixed key and input word, including the empty reply on malformed inputs. -/
theorem pmac0WordEval_eq_table (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (input : PMAC0WordInput) :
    let n := input.level
    pmac0WordEval p ℓ width digestWidth outWidth inner outer input =
      if pmac0MessageWordValid (p n) (ℓ n) (width n) input.message then
        (outer input.outerKey (List.ofFn (pmac0DigestFromTable (ℓ n) (width n)
          (fun q => BitString.ofList (digestWidth n)
            (inner input.innerKey (pmac0MaskWordHash p ℓ width n input.maskKey (List.ofFn q))))
          input.message))).take (outWidth n)
      else [] := by
  intro n
  unfold pmac0WordEval
  change (if pmac0MessageWordValid (p n) (ℓ n) (width n) input.message then _ else []) = _
  by_cases hv : pmac0MessageWordValid (p n) (ℓ n) (width n) input.message = true
  · simp only [hv, ite_true, pmac0DigestFromTable]
    let rows := BitString.listRows (input.message.length / width n) (width n) input.message
    have hblocks : ∀ block ∈ rows.take (ℓ n), block.length = width n :=
      fun _ h => BitString.length_of_mem_listRows (List.mem_of_mem_take h)
    rw [UHF.ofFn_xorHashWordFromTable_eq_listXor hblocks]
    refine congrArg (fun replies => (outer input.outerKey
      (BitString.listXor (digestWidth n) replies)).take (outWidth n)) ?_
    apply List.map_congr_left
    rintro ⟨block, i⟩ hi
    have hlen : (UHF.xorHashTaggedWord (ℓ n) block i).length = ℓ n + width n :=
      length_xorHashTaggedWord_of_mem_pmac0Rows hi
    simp only [BitString.ofFn_ofList hlen]
    rfl
  · simp [hv]

/-- Filling the tagged table with the encoded affine mask followed by a fixed inner
function gives the typed PMAC0 XOR digest on encoded messages. The mask-key word is
interpreted modulo the residue modulus. -/
private theorem pmac0DigestFromTable_masked_eq {p ℓ width digestWidth : ℕ} [NeZero p]
    (hwidth : 0 < width) (hfit : p ≤ 2 ^ width) (maskKey : List Bool)
    (F : List Bool → BitString digestWidth) (msg : {xs : List (ZMod p) // xs.length ≤ ℓ}) :
    pmac0DigestFromTable ℓ width (fun q =>
      F (pmac0MaskWordHash (fun _ => p) (fun _ => ℓ) (fun _ => width) 0 maskKey (List.ofFn q)))
        (pmac0MessageWord width msg.val) =
      UHF.xorHash (fun block =>
        F (BitString.binaryWord width (pmac0MaskedBlock (BitString.binaryValue maskKey) block).val))
        msg := by
  let table : BitString (ℓ + width) → BitString digestWidth := fun q =>
    F (pmac0MaskWordHash (fun _ => p) (fun _ => ℓ) (fun _ => width) 0 maskKey (List.ofFn q))
  let masked : ZMod p × Fin ℓ → BitString digestWidth := fun block =>
    F (BitString.binaryWord width (pmac0MaskedBlock (BitString.binaryValue maskKey) block).val)
  change pmac0DigestFromTable ℓ width table (pmac0MessageWord width msg.val) =
    UHF.xorHash masked msg
  have hword := run_pmac0DigestQueries_randomFunctionOracle (word := pmac0MessageWord width msg.val)
    table
  have htyped := run_pmac0DigestQueries hwidth hfit msg masked
    (randomFunctionOracle (ℓ + width) table) fun b i => by
      let block := BitString.binaryWord width b.val
      have hblock : block.length = width :=
        BitString.length_binaryWord ((ZMod.val_lt b).trans_le hfit)
      let request := UHF.xorHashTaggedWord ℓ block i.val
      have hlen : request.length = ℓ + width := by
        dsimp only [request]
        rw [UHF.length_xorHashTaggedWord i.isLt.le, hblock]
      have hreply : randomFunctionOracle (ℓ + width) table request =
          List.ofFn (table (BitString.ofList (ℓ + width) request)) := by
        simpa only [request, BitString.ofFn_ofList hblock] using
          UHF.randomFunctionOracle_xorHashTaggedWord table (BitString.ofList width block) i
      change randomFunctionOracle (ℓ + width) table request = List.ofFn (masked (b, i))
      rw [hreply]
      simp only [table, masked, BitString.ofFn_ofList hlen, pmac0MaskWordHash, pmac0MaskWordHashOn]
      dsimp only [request, block]
      rw [← ZMod.val_natCast, pmac0MaskedWord_tagged]
  exact List.ofFn_injective ((PFunctor.FreeM.pure_inj _ _).mp (hword.symm.trans htyped))

/-- At a positive fitted block width, deterministic word evaluation of an encoded
message gives the typed PMAC0 tag. The typed mask is the residue of the binary key
word. Inner replies are interpreted at the digest width and the outer reply is capped. -/
theorem pmac0WordEval_eq_pmac0 (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (n : ℕ) [NeZero (p n)]
    (hwidth : 0 < width n) (hfit : p n ≤ 2 ^ width n)
    (maskKey innerKey outerKey : List Bool) (msg : {xs : List (ZMod (p n)) // xs.length ≤ ℓ n}) :
    pmac0WordEval p ℓ width digestWidth outWidth inner outer
        ⟨n, maskKey, innerKey, outerKey, pmac0MessageWord (width n) msg.val⟩ =
      pmac0
        (fun key block => BitString.ofList (digestWidth n)
          (inner key (BitString.binaryWord (width n) block.val)))
        (fun key digest => (outer key (List.ofFn digest)).take (outWidth n))
        ⟨(BitString.binaryValue maskKey : ZMod (p n)), innerKey, outerKey⟩ msg := by
  rw [pmac0WordEval_eq_table]
  have hvalid : pmac0MessageWordValid (p n) (ℓ n) (width n)
      (pmac0MessageWord (width n) msg.val) = true :=
    (pmac0MessageWordValid_iff hfit).mpr ⟨msg.val, msg.property, rfl⟩
  simp only [hvalid, ite_true, pmac0]
  have hdigest := pmac0DigestFromTable_masked_eq hwidth hfit maskKey
    (fun block => BitString.ofList (digestWidth n) (inner innerKey block)) msg
  exact congrArg (fun digest => (outer outerKey (List.ofFn digest)).take (outWidth n)) hdigest

end

end Cslib.Crypto.PRF
