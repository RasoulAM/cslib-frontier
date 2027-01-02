/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Boolean circuits for prepared affine verifier tapes

A circuit instance fixes the tape plan and uses its request order. Every request
receives two field-width blocks. The count of ones in the first block gives the length of
the reply in the second, so all bounded replies, including the empty word, have a
fixed-width representation. The evaluator decodes the blocks in request order and uses a
finite lookup table.

## Main definitions

* `Cslib.PCP.BinaryAffinePairedTapePlan.decodeReplies`,
  `Cslib.PCP.BinaryAffinePairedTapePlan.decodeRepliesImpl`: decode the packed reply blocks in
  request order, and its single-pass compiled `@[csimp]` backend.
* `Cslib.PCP.BinaryAffinePairedTapePlan.evaluate`,
  `Cslib.PCP.BinaryAffinePairedTapePlan.evaluateImpl`: evaluate the circuit on packed bits,
  and its hoisted hash-table compiled `@[csimp]` backend.

## Main results

* `Cslib.PCP.BinaryAffinePairedTapePlan.decodeReplies_pack`: encoding an oracle and
  decoding the blocks keeps exactly its bounded replies.
* `Cslib.PCP.BinaryAffinePairedTapePlan.exists_circuitFamily`: a polynomial-time circuit
  constructor with one output bit and a polynomial gate bound in the encoded plan.
* `Cslib.PCP.BinaryAffinePairedTapePlan.decodeReplies_eq_decodeRepliesImpl`: unconditional
  `@[csimp]` replacement for `decodeReplies`.
* `Cslib.PCP.BinaryAffinePairedTapePlan.evaluate_eq_evaluateImpl`: unconditional `@[csimp]`
  replacement for `evaluate`.
-/

public section

namespace Cslib.PCP

open BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

namespace BinaryAffinePairedTapePlan

open scoped BinaryAffinePairedTapePlan BinaryAffineTapeComparisons

private def replyWidth (a : BinaryAffinePairedTapePlan) : ℕ :=
  a.comparisons.modulusTail.length

/-- Each request takes one field-width block for the length and one for the reply bits. -/
def inputWidth (a : BinaryAffinePairedTapePlan) : ℕ := a.requests.length * (2 * a.replyWidth)

/-- There are two field-width blocks for every request. -/
theorem inputWidth_eq (a : BinaryAffinePairedTapePlan) :
    a.inputWidth = a.requests.length * (2 * a.comparisons.modulusTail.length) := by
  rw [inputWidth, replyWidth]

/-- Pack one bounded reply as a length mask followed by its padded data. -/
def packReply (width : ℕ) (word : List Bool) : List Bool :=
  let length := min width word.length
  (List.replicate length true ++ List.replicate (width - length) false) ++ listRow width 0 word

/-- Read a reply using the count of set bits in the length block. -/
def unpackReply (width : ℕ) (bits : List Bool) : List Bool :=
  (bits.drop width).take ((bits.take width).count true)

/-- The length mask and data block both occupy the entire field width. -/
theorem length_packReply (width : ℕ) (word : List Bool) :
    (packReply width word).length = 2 * width := by
  simp only [packReply, List.length_append, List.length_replicate, length_listRow]
  have := Nat.min_le_left width word.length
  omega

/-- Packing and decoding retains the field-width prefix of the supplied reply. -/
theorem unpackReply_packReply (width : ℕ) (word : List Bool) :
    unpackReply width (packReply width word) = word.take width := by
  let length := min width word.length
  let mask := List.replicate length true ++ List.replicate (width - length) false
  have hlen : mask.length = width := by
    simp only [mask, List.length_append, List.length_replicate]
    have : length ≤ width := Nat.min_le_left _ _
    omega
  change ((mask ++ listRow width 0 word).drop width).take
    (((mask ++ listRow width 0 word).take width).count true) = _
  have ht : (mask ++ listRow width 0 word).take width = mask := by
    rw [← hlen, List.take_left]
  have hd : (mask ++ listRow width 0 word).drop width = listRow width 0 word := by
    rw [← hlen, List.drop_left]
  rw [ht, hd]
  have hc : mask.count true = length := by simp [mask, List.count_replicate]
  rw [hc]
  simp only [listRow, Nat.zero_mul, List.drop_zero, List.take_take]
  rw [min_eq_left (show length ≤ width from Nat.min_le_left _ _),
    List.take_append_of_le_length (show length ≤ word.length from Nat.min_le_right _ _)]
  calc
    _ = (word.take word.length).take width := by rw [List.take_take]
    _ = _ := by rw [List.take_length]

/-- Encode the bounded replies to the requests in the order used by the circuit. -/
def pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) : List Bool :=
  a.requests.flatMap fun q => packReply a.replyWidth (reply q)

/-- Encode a reply function as one Boolean word of exactly the circuit's input width. -/
theorem length_pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    (a.pack reply).length = a.inputWidth := by
  rw [pack, List.length_flatMap_of_forall_length_eq fun _ _ => length_packReply _ _, inputWidth]

/-- Decode the reply blocks and associate each word with its request. For arbitrary input
lengths, missing bits are read as zero. -/
def decodeReplies (a : BinaryAffinePairedTapePlan) (bits : List Bool) :
    List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool) :=
  a.requests.zip
    ((listRows a.requests.length (2 * a.replyWidth) bits).map (unpackReply a.replyWidth))

/-- Concatenated input blocks decode independently in request order. -/
theorem decodeReplies_blocks (a : BinaryAffinePairedTapePlan)
    (block : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (hlen : ∀ q ∈ a.requests, (block q).length = 2 * a.comparisons.modulusTail.length) :
    a.decodeReplies (a.requests.flatMap block) =
      a.requests.map fun q => (q, unpackReply a.comparisons.modulusTail.length (block q)) := by
  rw [decodeReplies]
  change a.requests.zip ((listRows a.requests.length (2 * a.replyWidth)
    (a.requests.map block).flatten).map (unpackReply a.replyWidth)) = _
  have hs : ∀ word ∈ a.requests.map block, word.length = 2 * a.replyWidth := by
    intro word hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact hlen q hq
  rw [← List.length_map (f := block), listRows_flatten _ hs, List.map_map]
  rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]
  rfl

/-- The packed input reconstructs each reply up to the field width, even when the request list
contains repeats or a reply is shorter than the field width. -/
theorem decodeReplies_pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    a.decodeReplies (a.pack reply) =
      a.requests.map fun q => (q, (reply q).take a.comparisons.modulusTail.length) := by
  rw [pack, decodeReplies_blocks]
  · simp only [replyWidth, unpackReply_packReply]
  · exact fun _ _ => length_packReply _ _

/-- The finite lookup table returns the decoded block for any listed request. -/
theorem lookup_decodeReplies_blocks (a : BinaryAffinePairedTapePlan)
    (block : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (hlen : ∀ q ∈ a.requests, (block q).length = 2 * a.comparisons.modulusTail.length)
    {q : AffineProximityWordOp Bool Bool × List Bool} (hq : q ∈ a.requests) :
    (a.decodeReplies (a.requests.flatMap block)).lookup q =
      some (unpackReply a.comparisons.modulusTail.length (block q)) := by
  rw [decodeReplies_blocks a block hlen]
  exact List.lookup_graph (fun r => unpackReply a.comparisons.modulusTail.length (block r)) hq

/-- The finite lookup table returns the bounded packed reply to any listed request. -/
theorem lookup_decodeReplies_pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    {q : AffineProximityWordOp Bool Bool × List Bool} (hq : q ∈ a.requests) :
    (a.decodeReplies (a.pack reply)).lookup q =
      some ((reply q).take a.comparisons.modulusTail.length) := by
  rw [pack, replyWidth, lookup_decodeReplies_blocks _ _ (fun _ _ => length_packReply _ _) hq,
    unpackReply_packReply]

/-- The circuit output is the Boolean verdict obtained from the decoded reply table. -/
def evaluate (a : BinaryAffinePairedTapePlan) (bits : List Bool) : List Bool :=
  [a.decision (fun q => ((a.decodeReplies bits).lookup q).getD [])]

/-- The output contains the decision for the decoded finite reply table. -/
theorem evaluate_eq (a : BinaryAffinePairedTapePlan) (bits : List Bool) :
    a.evaluate bits = [a.decision (fun q => ((a.decodeReplies bits).lookup q).getD [])] := by
  rw [evaluate]

private theorem computableInPolyTime_replyWidth :
    ComputableInPolyTime replyWidth enc encUnary :=
  length_bits.comp (BinaryAffineTapeComparisons.enc_modulusTail_polyTime
    (enc_comparisons_polyTime id'))

/-- The circuit's input width is polynomial-time computable in unary. -/
theorem computableInPolyTime_inputWidth : ComputableInPolyTime inputWidth enc encUnary :=
  unary_mul' ((length_list encRequest).comp computableInPolyTime_requests)
    (unary_mul' (const 2) computableInPolyTime_replyWidth)

private theorem computableInPolyTime_decodeReplies :
    ComputableInPolyTime (Function.uncurry decodeReplies) (encProd enc encBits)
      BinaryAffinePairedTapePlan.encReplies := by
  let input := encProd enc encBits
  let key := BinaryAffinePairedTapePlan.encRequest
  have hreq := computableInPolyTime_requests.comp (fst enc encBits)
  have hwidth := computableInPolyTime_replyWidth.comp (fst enc encBits)
  have hrows := bitsRowsWithInput ((length_list key).comp hreq)
    (unary_mul' (const 2) hwidth) (snd enc encBits)
  have hunpack : ComputableInPolyTime (fun (p : ℕ × List Bool) => unpackReply p.1 p.2)
      (encProd encUnary encBits) encBits :=
    bitsTakeWithInput (bitsDropWithInput (snd _ _) (fst _ _))
      (bitsCountWithInput (bitsTakeWithInput (snd _ _) (fst _ _)) (const true))
  exact (zip key encBits).comp (hreq.prod (mapWith hunpack hwidth hrows))

/-- A uniform one-output circuit family evaluates the prepared verifier on the packed bits,
with polynomial construction time and gate count in the framed static data. -/
theorem exists_circuitFamily :
    ∃ (circuits : (a : BinaryAffinePairedTapePlan) → Circuit signature a.inputWidth 1)
      (bound : Polynomial ℕ),
      ComputableInPolyTime (fun a => (circuits a).code) enc encCode ∧
      (∀ a, (circuits a).size ≤ bound.eval (enc a).length) ∧
      ∀ (a : BinaryAffinePairedTapePlan) (bits : List Bool), bits.length = a.inputWidth →
        evalCircuitOutputs (circuits a).code bits = a.evaluate bits := by
  have heval : ComputableInPolyTime (Function.uncurry evaluate) (encProd enc encBits) encBits :=
    bitsCons (computableInPolyTime_decision.comp
      ((fst enc encBits).prod computableInPolyTime_decodeReplies)) (const [])
  exact CircuitValue.exists_uniformCircuitFamily_exact computableInPolyTime_inputWidth
    (const 1) heval (fun _ _ _ => by
      simp only [evaluate, Function.uncurry_apply_pair, List.length_singleton])

/-- Result of counting set bits across a fixed-width prefix while advancing the bit stream. -/
private structure CountCursor where
  /-- Accumulated number of `true` bits seen in the prefix. -/
  count : ℕ
  /-- Remaining suffix of the bit stream after dropping the prefix. -/
  rest : List Bool

/-- Result of unpacking one reply word while advancing the bit stream. -/
private structure ReplyCursor where
  /-- Unpacked reply bits. -/
  reply : List Bool
  /-- Remaining suffix of the bit stream after the consumed block. -/
  rest : List Bool

private def countTrueAndDrop : ℕ → List Bool → ℕ → CountCursor
  | 0, bs, acc => ⟨acc, bs⟩
  | _ + 1, [], acc => ⟨acc, []⟩
  | n + 1, b :: bs, acc => countTrueAndDrop n bs (if b then acc + 1 else acc)

private theorem countTrueAndDrop_eq : ∀ (n : ℕ) (bs : List Bool) (acc : ℕ),
    countTrueAndDrop n bs acc = ⟨acc + (bs.take n).count true, bs.drop n⟩
  | 0, _, _ => by
    simp only [countTrueAndDrop, List.take_zero, List.count_nil, Nat.add_zero, List.drop_zero]
  | _ + 1, [], _ => by
    simp only [countTrueAndDrop, List.take_nil, List.count_nil, Nat.add_zero, List.drop_nil]
  | _ + 1, false :: _, _ => by
    simp only [countTrueAndDrop, Bool.false_eq_true, ↓reduceIte, countTrueAndDrop_eq,
      List.take_succ_cons, List.count_cons_of_ne, ne_eq, not_false_eq_true, List.drop_succ_cons]
  | _ + 1, true :: _, _ => by
    simp only [countTrueAndDrop, ↓reduceIte, countTrueAndDrop_eq, List.take_succ_cons,
      List.count_cons_self, Nat.add_assoc, Nat.add_comm 1, List.drop_succ_cons]

private def takePadAndDrop : ℕ → List Bool → List Bool → ReplyCursor
  | 0, bs, acc => ⟨acc.reverse, bs⟩
  | k + 1, [], acc => ⟨acc.reverseAux (List.replicate (k + 1) false), []⟩
  | k + 1, b :: bs, acc => takePadAndDrop k bs (b :: acc)

private theorem takePadAndDrop_eq : ∀ (k : ℕ) (bs acc : List Bool),
    takePadAndDrop k bs acc =
      ⟨acc.reverse ++ bs.take k ++ List.replicate (k - bs.length) false, bs.drop k⟩
  | 0, _, _ => by
    simp only [takePadAndDrop, List.take_zero, List.append_nil, Nat.zero_sub,
      List.replicate_zero, List.drop_zero]
  | _ + 1, [], _ => by
    simp only [takePadAndDrop, List.reverseAux_eq, List.take_nil, List.append_nil,
      List.length_nil, Nat.sub_zero, List.drop_nil]
  | _ + 1, _ :: _, _ => by
    simp only [takePadAndDrop, takePadAndDrop_eq, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.take_succ_cons, List.length_cons,
      Nat.add_sub_add_right, List.drop_succ_cons]

private def unpackStep (w : ℕ) (bits : List Bool) : ReplyCursor :=
  let c := countTrueAndDrop w bits 0
  let r := takePadAndDrop c.count c.rest []
  ⟨r.reply, r.rest.drop (w - c.count)⟩

private theorem unpackStep_eq (w : ℕ) (bits : List Bool) :
    unpackStep w bits = ⟨unpackReply w (listRow (2 * w) 0 bits), bits.drop (2 * w)⟩ := by
  simp only [unpackStep, countTrueAndDrop_eq, Nat.zero_add, takePadAndDrop_eq, List.reverse_nil,
    List.nil_append]
  set k := (bits.take w).count true
  have hk : k ≤ w := List.count_le_length.trans (List.length_take_le w bits)
  have hcnt : ((listRow (2 * w) 0 bits).take w).count true = k := by
    rw [listRow, Nat.zero_mul, List.drop_zero, List.take_take,
      Nat.min_eq_left (show w ≤ 2 * w by omega), List.take_append, List.take_replicate,
      List.count_append, List.count_replicate]
    simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, k]
  congr 1
  · rw [unpackReply, hcnt, listRow, Nat.zero_mul, List.drop_zero, List.drop_take,
      List.take_take, Nat.min_eq_left (show k ≤ 2 * w - w by omega), List.drop_append,
      List.drop_replicate, List.take_append, List.take_replicate,
      Nat.min_eq_left (show k - (bits.drop w).length ≤ 2 * w - (w - bits.length) by omega)]
  · simp only [List.drop_drop]
    congr 1
    omega

private theorem listRows_succ_eq (n d : ℕ) (bits : List Bool) :
    listRows (n + 1) d bits = listRow d 0 bits :: listRows n d (bits.drop d) := by
  simp only [listRows, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
    listRow, Nat.succ_mul, Nat.add_comm _ d, ← List.drop_drop]

private def decodeRepliesLoop (w : ℕ) :
    List (AffineProximityWordOp Bool Bool × List Bool) → List Bool →
      List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool) →
      List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool)
  | [], _, acc => acc.reverse
  | q :: qs, bits, acc =>
    let step := unpackStep w bits
    decodeRepliesLoop w qs step.rest ((q, step.reply) :: acc)

private theorem decodeRepliesLoop_eq (w : ℕ) :
    ∀ (qs : List (AffineProximityWordOp Bool Bool × List Bool)) (bits : List Bool)
      (acc : List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool)),
      decodeRepliesLoop w qs bits acc =
        acc.reverse ++ qs.zip ((listRows qs.length (2 * w) bits).map (unpackReply w))
  | [], _, _ => by
    simp only [decodeRepliesLoop, List.length_nil, listRows, List.range_zero, List.map_nil,
      List.zip_nil_left, List.append_nil]
  | _ :: _, _, _ => by
    simp only [decodeRepliesLoop, unpackStep_eq, decodeRepliesLoop_eq, List.length_cons,
      listRows_succ_eq, List.map_cons, List.zip_cons_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- Single-pass compiled implementation of `decodeReplies` avoiding repeated list slicing. -/
def decodeRepliesImpl (a : BinaryAffinePairedTapePlan) (bits : List Bool) :
    List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool) :=
  decodeRepliesLoop a.replyWidth a.requests bits []

/-- Unconditional `@[csimp]` replacement of `decodeReplies` by `decodeRepliesImpl`. -/
@[csimp] theorem decodeReplies_eq_decodeRepliesImpl : @decodeReplies = @decodeRepliesImpl := by
  funext a bits
  simp only [decodeReplies, decodeRepliesImpl, decodeRepliesLoop_eq, List.reverse_nil,
    List.nil_append]

private def channelTag : AffineProximityWordOp Bool Bool → UInt8
  | .inl (.inl ()) => 0
  | .inl (.inr false) => 1
  | .inl (.inr true) => 2
  | .inr (.inl ()) => 3
  | .inr (.inr (.inl ())) => 4
  | .inr (.inr (.inr false)) => 5
  | .inr (.inr (.inr true)) => 6

private theorem channelTag_beq (x y : AffineProximityWordOp Bool Bool) :
    (channelTag x == channelTag y) = (x == y) := by
  rcases x with (⟨⟩ | (_ | _)) | (⟨⟩ | ⟨⟩ | (_ | _)) <;>
    rcases y with (⟨⟩ | (_ | _)) | (⟨⟩ | ⟨⟩ | (_ | _)) <;> rfl

private def requestKey (q : AffineProximityWordOp Bool Bool × List Bool) : UInt8 × List Bool :=
  (channelTag q.1, q.2)

private theorem requestKey_beq (x y : AffineProximityWordOp Bool Bool × List Bool) :
    (requestKey x == requestKey y) = (x == y) := by
  change (channelTag x.1 == channelTag y.1 && x.2 == y.2) = (x.1 == y.1 && x.2 == y.2)
  rw [channelTag_beq]

private def buildReplyMap (w : ℕ) :
    List (AffineProximityWordOp Bool Bool × List Bool) → List Bool →
      Std.HashMap (UInt8 × List Bool) (List Bool) →
      Std.HashMap (UInt8 × List Bool) (List Bool)
  | [], _, m => m
  | q :: qs, bits, m =>
    let key := requestKey q
    if m.contains key then
      buildReplyMap w qs (bits.drop (2 * w)) m
    else
      let step := unpackStep w bits
      buildReplyMap w qs step.rest (m.insert key step.reply)

private theorem getElem?_buildReplyMap (w : ℕ) (q : AffineProximityWordOp Bool Bool × List Bool) :
    ∀ (qs : List (AffineProximityWordOp Bool Bool × List Bool)) (bits : List Bool)
      (m : Std.HashMap (UInt8 × List Bool) (List Bool)),
      (buildReplyMap w qs bits m)[requestKey q]? =
        m[requestKey q]?.or
          ((qs.zip ((listRows qs.length (2 * w) bits).map (unpackReply w))).lookup q)
  | [], _, _ => by
    simp only [buildReplyMap, List.length_nil, listRows, List.range_zero, List.map_nil,
      List.zip_nil_left, List.lookup_nil, Option.or_none]
  | r :: rs, bits, m => by
    simp only [buildReplyMap, List.length_cons, listRows_succ_eq, List.map_cons,
      List.zip_cons_cons, List.lookup_cons]
    by_cases hrq : r = q
    · subst hrq
      simp only [Std.HashMap.contains_eq_isSome_getElem?, beq_self_eq_true]
      cases hm : m[requestKey r]? with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unpackStep_eq,
          getElem?_buildReplyMap, Std.HashMap.getElem?_insert, beq_self_eq_true, Option.some_or,
          Option.none_or]
      | some v =>
        simp only [Option.isSome_some, ↓reduceIte, getElem?_buildReplyMap, hm, Option.some_or]
    · split_ifs
      · simp only [getElem?_buildReplyMap, beq_false_of_ne (Ne.symm hrq)]
      · simp only [unpackStep_eq, getElem?_buildReplyMap, Std.HashMap.getElem?_insert,
          requestKey_beq, beq_false_of_ne hrq, beq_false_of_ne (Ne.symm hrq), Bool.false_eq_true,
          ↓reduceIte]

/-- Compiled implementation of `evaluate` that decodes replies once in a single pass into a
hash table before invoking `a.decision`. -/
def evaluateImpl (a : BinaryAffinePairedTapePlan) (bits : List Bool) : List Bool :=
  let reqs := a.requests
  let table := buildReplyMap a.replyWidth reqs bits (Std.HashMap.emptyWithCapacity reqs.length)
  [a.decision (fun q => table.getD (requestKey q) [])]

/-- Unconditional `@[csimp]` replacement of `evaluate` by `evaluateImpl`. -/
@[csimp] theorem evaluate_eq_evaluateImpl : @evaluate = @evaluateImpl := by
  funext a bits
  simp only [evaluate, evaluateImpl]
  congr 2
  funext q
  rw [Std.HashMap.getD_eq_getD_getElem?, getElem?_buildReplyMap,
    Std.HashMap.getElem?_emptyWithCapacity, Option.none_or, decodeReplies]

end BinaryAffinePairedTapePlan

end Cslib.PCP
