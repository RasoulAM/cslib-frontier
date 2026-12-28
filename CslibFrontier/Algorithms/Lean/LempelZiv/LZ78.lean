/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Lempel–Ziv incremental parsing (LZ78)

The incremental parsing of [ZivLempel1978] cuts a word into phrases from left to right: each
phrase is the shortest prefix of the remaining input that is not an earlier phrase. When the
input runs out first, the last phrase is the whole (nonempty) remainder, which may repeat an
earlier phrase. For example ([CoverThomas2006], Ch. 13),
`ABBABBABBBAABABAA` parses as `A, B, BA, BB, AB, BBA, ABA, BAA`.

Every phrase is an earlier phrase (or `[]`) followed by one symbol, so the parse is encoded by
(pointer, symbol) pairs: the pair `(j, a)` stands for phrase `j` (with phrase `0` being `[]`)
followed by `a`. The example above becomes
`(0,A) (0,B) (2,A) (2,B) (1,B) (4,A) (5,A) (3,A)`.

This file defines the parse, the pair encoder and decoder, and proves that the code is lossless.
The number of phrases is bounded in `CslibFrontier.Algorithms.Lean.LempelZiv.LZ78Count`, and the
bit-level code and its length bound are in `CslibFrontier.Algorithms.Lean.LempelZiv.LZ78Bits`. The
defining functions serve as specifications for proofs, while compiled execution uses proved
`@[csimp]` array-backed implementations (`parseImpl`, `encodeImpl`, `decodePairsImpl`,
`decodeImpl`); no formal running-time theorem is claimed.

## Main definitions

* `Cslib.Algorithms.Lean.LempelZiv.LZ78.splitPhrase`: the next phrase and the remaining input.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.parse`: the LZ78 incremental parsing.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.IsTreeStructured`: every phrase is an earlier phrase or
  `[]` followed by one symbol.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.encode`, `Cslib.Algorithms.Lean.LempelZiv.LZ78.decode`:
  the (pointer, symbol) code.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.parseImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.encodeImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.decodePairsImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.decodeImpl`: array-backed compiler implementations.

## Main results

* `Cslib.Algorithms.Lean.LempelZiv.LZ78.flatten_parse`: the phrases concatenate to the input.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.ne_nil_of_mem_parse`: every phrase is nonempty.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.prefix_mem_take_parse`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.getElem_parse_notMem_take`: each phrase is the shortest
  new prefix: its nonempty proper prefixes are earlier phrases, and it is itself new unless it is
  the last phrase.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.nodup_dropLast_parse`: the phrases before the last are
  pairwise distinct.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.nodup_parse_of_getLast_notMem`: all phrases are pairwise
  distinct when the last phrase is new.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.isTreeStructured_parse`: the parse is tree structured.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.decode_encode`: the pair code is lossless.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.parse_eq_parseImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.encode_eq_encodeImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.decodePairs_eq_decodePairsImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.decode_eq_decodeImpl`: proved `@[csimp]` replacements.

## References

* [ZivLempel1978] J. Ziv and A. Lempel, *Compression of individual sequences via variable-rate
  coding*, IEEE Trans. Inf. Theory 24(5), 1978.
* [CoverThomas2006] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
  2006, Ch. 13.
-/

public section

namespace Cslib.Algorithms.Lean.LempelZiv.LZ78

variable {α : Type*} [DecidableEq α]

/-! ## Parsing -/

/-- Extend the current phrase `acc` symbol by symbol while it is in the dictionary. Returns the
phrase and the remaining input. -/
@[expose] def splitPhraseAux (dict : List (List α)) : List α → List α → List α × List α
  | acc, [] => (acc, [])
  | acc, a :: x =>
    if acc ++ [a] ∈ dict then splitPhraseAux dict (acc ++ [a]) x else (acc ++ [a], x)

/-- The next LZ78 phrase of `x` against the dictionary `dict` of earlier phrases, and the
remaining input: the shortest prefix of `x` not in `dict`, or all of `x` if every nonempty prefix
of `x` is in `dict`. -/
@[expose] def splitPhrase (dict : List (List α)) (x : List α) : List α × List α :=
  splitPhraseAux dict [] x

private theorem splitPhraseAux_append (dict : List (List α)) (acc x : List α) :
    (splitPhraseAux dict acc x).1 ++ (splitPhraseAux dict acc x).2 = acc ++ x := by
  fun_induction splitPhraseAux dict acc x <;> simp_all

/-- The phrase and the remaining input concatenate to the input. -/
theorem splitPhrase_append (dict : List (List α)) (x : List α) :
    (splitPhrase dict x).1 ++ (splitPhrase dict x).2 = x :=
  splitPhraseAux_append dict [] x

private theorem prefix_splitPhraseAux (dict : List (List α)) (acc x : List α) :
    acc <+: (splitPhraseAux dict acc x).1 := by
  fun_induction splitPhraseAux dict acc x with
  | case1 => exact List.prefix_rfl
  | case2 acc a x _ ih => exact (List.prefix_append acc [a]).trans ih
  | case3 acc a x => exact List.prefix_append acc [a]

/-- On nonempty input, the phrase consumes at least one symbol. -/
theorem length_splitPhrase_snd_lt (dict : List (List α)) (a : α) (x : List α) :
    (splitPhrase dict (a :: x)).2.length < (a :: x).length := by
  have h := congrArg List.length (splitPhrase_append dict (a :: x))
  have hpre : [a] <+: (splitPhrase dict (a :: x)).1 := by
    simp only [splitPhrase, splitPhraseAux]
    split_ifs
    exacts [prefix_splitPhraseAux _ _ _, List.prefix_rfl]
  have h' := hpre.length_le
  simp only [List.length_append, List.length_cons] at h h' ⊢; omega

private theorem splitPhraseAux_notMem (dict : List (List α)) (acc x : List α)
    (h : (splitPhraseAux dict acc x).2 ≠ []) : (splitPhraseAux dict acc x).1 ∉ dict := by
  fun_induction splitPhraseAux dict acc x <;> simp_all

/-- If input remains after the phrase, the phrase is new. -/
theorem splitPhrase_notMem (dict : List (List α)) (x : List α)
    (h : (splitPhrase dict x).2 ≠ []) : (splitPhrase dict x).1 ∉ dict :=
  splitPhraseAux_notMem dict [] x h

private theorem splitPhraseAux_prefix (dict : List (List α)) (acc x : List α)
    (hacc : ∀ q, q <+: acc → q ≠ [] → q ∈ dict) :
    ∀ q, q <+: (splitPhraseAux dict acc x).1 → q ≠ [] →
      q ≠ (splitPhraseAux dict acc x).1 → q ∈ dict := by
  fun_induction splitPhraseAux dict acc x with
  | case1 => exact fun q hq hne _ => hacc q hq hne
  | case2 acc a x ha ih =>
    exact ih fun q hq hne => (List.prefix_concat_iff.1 hq).elim (· ▸ ha) (hacc q · hne)
  | case3 acc a x =>
    exact fun q hq hne hne' => (List.prefix_concat_iff.1 hq).elim (absurd · hne') (hacc q · hne)

/-- Every nonempty proper prefix of the phrase is in the dictionary, so the phrase is the
shortest prefix of the input that is not. -/
theorem splitPhrase_prefix (dict : List (List α)) (x : List α) :
    ∀ q, q <+: (splitPhrase dict x).1 → q ≠ [] → q ≠ (splitPhrase dict x).1 → q ∈ dict :=
  splitPhraseAux_prefix dict [] x fun _ hq hne => absurd (List.prefix_nil.1 hq) hne

/-- LZ78 parsing of `x` against the dictionary `dict` of earlier phrases, with `fuel` steps.
Each step consumes at least one symbol, so `fuel = x.length` suffices. -/
@[expose] def parseAux : ℕ → List (List α) → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, dict, a :: x =>
    (splitPhrase dict (a :: x)).1 ::
      parseAux fuel (dict ++ [(splitPhrase dict (a :: x)).1]) (splitPhrase dict (a :: x)).2

/-- **LZ78 incremental parsing** ([ZivLempel1978]): cut `x` into phrases, each the shortest
prefix of the remaining input that is not an earlier phrase (the last phrase may repeat an
earlier one). -/
@[expose] def parse (x : List α) : List (List α) := parseAux x.length [] x

@[simp] theorem parse_nil : parse ([] : List α) = [] := rfl

private theorem flatten_parseAux (fuel : ℕ) (dict : List (List α)) (x : List α)
    (hx : x.length ≤ fuel) : (parseAux fuel dict x).flatten = x := by
  fun_induction parseAux fuel dict x with
  | case1 => simp_all
  | case2 => rfl
  | case3 fuel dict a x ih =>
    have hlt := length_splitPhrase_snd_lt dict a x
    rw [List.flatten_cons, ih (by simp only [List.length_cons] at hx hlt ⊢; omega),
      splitPhrase_append]

/-- The LZ78 phrases concatenate to the input. -/
@[simp] theorem flatten_parse (x : List α) : (parse x).flatten = x :=
  flatten_parseAux _ _ _ le_rfl

private theorem ne_nil_of_mem_parseAux (fuel : ℕ) (dict : List (List α)) (x : List α) :
    ∀ w ∈ parseAux fuel dict x, w ≠ [] := by
  fun_induction parseAux fuel dict x with
  | case1 | case2 => simp
  | case3 fuel dict a x ih =>
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · intro h
      have h1 := splitPhrase_append dict (a :: x)
      rw [h, List.nil_append] at h1
      exact (h1 ▸ length_splitPhrase_snd_lt dict a x).false
    · exact ih w hw

/-- Every LZ78 phrase is nonempty. -/
theorem ne_nil_of_mem_parse {x : List α} : ∀ w ∈ parse x, w ≠ [] :=
  ne_nil_of_mem_parseAux _ _ _

/-- The number of phrases is at most the input length. -/
theorem length_parse_le (x : List α) : (parse x).length ≤ x.length := by
  conv_rhs => rw [← flatten_parse x, List.length_flatten]
  have h (ws : List (List α)) (hws : ∀ w ∈ ws, w ≠ []) :
      ws.length ≤ (ws.map List.length).sum := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have := List.length_pos_iff.2 (hws w List.mem_cons_self)
      have := ih fun v hv => hws v (List.mem_cons_of_mem _ hv)
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  exact h _ ne_nil_of_mem_parse

private theorem parseAux_eq_nil_of_nil (fuel : ℕ) (dict : List (List α)) :
    parseAux fuel dict [] = [] := by
  rcases fuel with _ | _ <;> rfl

private theorem prefix_mem_parseAux (fuel : ℕ) (dict : List (List α)) (x : List α) (i : ℕ)
    (hi : i < (parseAux fuel dict x).length) (q : List α)
    (hq : q <+: (parseAux fuel dict x)[i]) (hne : q ≠ [])
    (hne' : q ≠ (parseAux fuel dict x)[i]) : q ∈ dict ++ (parseAux fuel dict x).take i := by
  fun_induction parseAux fuel dict x generalizing i with
  | case1 | case2 => simp at hi
  | case3 fuel dict a x ih =>
    rcases i with _ | i
    · simp only [List.getElem_cons_zero] at hq hne' ⊢
      exact List.mem_append_left _ (splitPhrase_prefix dict _ q hq hne hne')
    · simp only [List.getElem_cons_succ, List.take_succ_cons] at hq hne' hi ⊢
      simpa [List.append_assoc] using ih i (by simpa using hi) hq hne'

/-- **Prefix closure.** Every nonempty proper prefix of an LZ78 phrase is an earlier phrase. -/
theorem prefix_mem_take_parse (x : List α) (i : ℕ) (hi : i < (parse x).length) (q : List α)
    (hq : q <+: (parse x)[i]) (hne : q ≠ []) (hne' : q ≠ (parse x)[i]) :
    q ∈ (parse x).take i := by
  simpa [parse] using prefix_mem_parseAux x.length [] x i hi q hq hne hne'

private theorem notMem_parseAux (fuel : ℕ) (dict : List (List α)) (x : List α) (i : ℕ)
    (hi : i + 1 < (parseAux fuel dict x).length) :
    (parseAux fuel dict x)[i] ∉ dict ++ (parseAux fuel dict x).take i := by
  fun_induction parseAux fuel dict x generalizing i with
  | case1 | case2 => simp [parseAux] at hi
  | case3 fuel dict a x ih =>
    rcases i with _ | i
    · simp only [parseAux, List.getElem_cons_zero, List.take_zero, List.append_nil]
      refine splitPhrase_notMem dict _ fun h0 => ?_
      simp only [parseAux, List.length_cons, h0, parseAux_eq_nil_of_nil, List.length_nil] at hi
      omega
    · simp only [parseAux, List.getElem_cons_succ, List.take_succ_cons] at hi ⊢
      simpa [List.append_assoc] using ih i (by simpa using hi)

/-- **Novelty.** Every LZ78 phrase except the last is different from all earlier phrases. -/
theorem getElem_parse_notMem_take (x : List α) (i : ℕ) (hi : i + 1 < (parse x).length) :
    (parse x)[i] ∉ (parse x).take i := by
  simpa [parse] using notMem_parseAux x.length [] x i hi

private theorem nodup_parseAux (fuel : ℕ) (dict : List (List α)) (x : List α)
    (hd : dict.Nodup) : (dict ++ (parseAux fuel dict x).dropLast).Nodup := by
  fun_induction parseAux fuel dict x with
  | case1 | case2 => simpa using hd
  | case3 fuel dict a x ih =>
    set p := (splitPhrase dict (a :: x)).1
    set r := (splitPhrase dict (a :: x)).2
    rcases hr : parseAux fuel (dict ++ [p]) r with _ | ⟨w, R⟩
    · simpa using hd
    · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
      have hp : p ∉ dict := splitPhrase_notMem dict _ (by grind [parseAux_eq_nil_of_nil])
      simpa [hr] using ih (List.nodup_append.2 ⟨hd, List.nodup_singleton _,
        fun b hb c hc hbc => hp (List.mem_singleton.1 hc ▸ hbc ▸ hb)⟩)

/-- The LZ78 phrases before the last are pairwise distinct. -/
theorem nodup_dropLast_parse (x : List α) : (parse x).dropLast.Nodup := by
  simpa [parse] using nodup_parseAux x.length [] x List.nodup_nil

/-- All LZ78 phrases are pairwise distinct when the last phrase is new. -/
theorem nodup_parse_of_getLast_notMem (x : List α)
    (h : ∀ w ∈ (parse x).getLast?, w ∉ (parse x).dropLast) : (parse x).Nodup := by
  have hd := nodup_dropLast_parse x
  rcases List.eq_nil_or_concat (parse x) with h0 | ⟨vs, w, hw⟩
  · simp [h0]
  · simp only [hw, List.concat_eq_append, List.dropLast_concat, List.getLast?_concat] at hd h ⊢
    exact List.nodup_append.2 ⟨hd, List.nodup_singleton _, fun a ha b hb hab =>
      h w rfl (List.mem_singleton.1 hb ▸ hab ▸ ha)⟩

/-- A phrase sequence is *tree structured* over the dictionary `dict` if every phrase is an
earlier phrase, a dictionary entry, or `[]`, followed by one symbol. LZ78 parses are tree
structured over `[]` ([CoverThomas2006], Ch. 13). -/
def IsTreeStructured : List (List α) → List (List α) → Prop
  | _, [] => True
  | dict, w :: ws => (∃ q ∈ [] :: dict, ∃ a, w = q ++ [a]) ∧ IsTreeStructured (dict ++ [w]) ws

omit [DecidableEq α] in
@[simp] theorem isTreeStructured_nil (dict : List (List α)) : IsTreeStructured dict [] :=
  trivial

omit [DecidableEq α] in
@[simp] theorem isTreeStructured_cons (dict : List (List α)) (w : List α) (ws : List (List α)) :
    IsTreeStructured dict (w :: ws) ↔
      (∃ q ∈ [] :: dict, ∃ a, w = q ++ [a]) ∧ IsTreeStructured (dict ++ [w]) ws :=
  Iff.rfl

private theorem isTreeStructured_parseAux (fuel : ℕ) (dict : List (List α)) (x : List α) :
    IsTreeStructured dict (parseAux fuel dict x) := by
  fun_induction parseAux fuel dict x with
  | case1 | case2 => simp
  | case3 fuel dict a x ih =>
    set p := (splitPhrase dict (a :: x)).1 with hp
    have hne : p ≠ [] := ne_nil_of_mem_parseAux (fuel + 1) dict (a :: x) p
      (by simp [parseAux, hp])
    refine ⟨⟨p.dropLast, ?_, p.getLast hne, (List.dropLast_concat_getLast hne).symm⟩, ih⟩
    rcases eq_or_ne p.dropLast [] with h | h
    · simp [h]
    · refine List.mem_cons_of_mem _ (splitPhrase_prefix dict (a :: x) _
        (List.dropLast_prefix p) h fun heq => ?_)
      have h1 := congrArg List.length (heq.trans hp.symm)
      have h2 := List.length_pos_iff.2 hne
      rw [List.length_dropLast] at h1
      omega

/-- The LZ78 parse is tree structured. -/
theorem isTreeStructured_parse (x : List α) : IsTreeStructured [] (parse x) :=
  isTreeStructured_parseAux _ _ _

/-! ## The (pointer, symbol) code -/

/-- Encode each nonempty phrase `w` as the index of `w.dropLast` in `[] :: dict` (the
dictionary grows by every encoded phrase) and the last symbol of `w`. Empty phrases are
skipped. -/
@[expose] def encodePhrases : List (List α) → List (List α) → List (ℕ × α)
  | _, [] => []
  | dict, w :: ws =>
    match w.getLast? with
    | none => encodePhrases dict ws
    | some a => (([] :: dict).idxOf w.dropLast, a) :: encodePhrases (dict ++ [w]) ws

/-- **LZ78 encoder** ([ZivLempel1978]): the (pointer, symbol) pairs of the LZ78 parse. Pointer
`0` is the empty phrase and pointer `j ≥ 1` the `j`-th phrase. -/
@[expose] def encode (x : List α) : List (ℕ × α) := encodePhrases [] (parse x)

/-- Decode (pointer, symbol) pairs against the dictionary `dict` of earlier phrases. An
out-of-range pointer is read as the empty phrase. -/
@[expose] def decodePairs : List (List α) → List (ℕ × α) → List (List α)
  | _, [] => []
  | dict, (j, a) :: ps =>
    (([] :: dict).getD j [] ++ [a]) :: decodePairs (dict ++ [([] :: dict).getD j [] ++ [a]]) ps

/-- **LZ78 decoder**: rebuild the phrases from the pairs and concatenate them. -/
@[expose] def decode (ps : List (ℕ × α)) : List α := (decodePairs [] ps).flatten

/-- Decoding inverts encoding for a phrase sequence that is tree structured over `dict`. -/
theorem decodePairs_encodePhrases (dict ws : List (List α)) (ht : IsTreeStructured dict ws) :
    decodePairs dict (encodePhrases dict ws) = ws := by
  induction ws generalizing dict with
  | nil => simp [encodePhrases, decodePairs]
  | cons w ws ih =>
    obtain ⟨⟨q, hq, a, rfl⟩, ht⟩ := (isTreeStructured_cons _ _ _).1 ht
    simp only [encodePhrases, List.getLast?_concat, List.dropLast_concat, decodePairs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hq, Option.getD_some, ih _ ht]

/-- **The LZ78 code is lossless.** -/
@[simp] theorem decode_encode (x : List α) : decode (encode x) = x := by
  rw [decode, encode, decodePairs_encodePhrases _ _ (isTreeStructured_parse x), flatten_parse]

/-- A tree-structured phrase sequence is encoded with one pair per phrase. -/
theorem length_encodePhrases (dict ws : List (List α)) (ht : IsTreeStructured dict ws) :
    (encodePhrases dict ws).length = ws.length := by
  induction ws generalizing dict with
  | nil => simp [encodePhrases]
  | cons w ws ih =>
    obtain ⟨⟨q, -, a, rfl⟩, ht⟩ := (isTreeStructured_cons _ _ _).1 ht
    simp only [encodePhrases, List.getLast?_concat, List.length_cons, ih _ ht]

/-- There is one pair per phrase. -/
@[simp] theorem length_encode (x : List α) : (encode x).length = (parse x).length :=
  length_encodePhrases _ _ (isTreeStructured_parse x)

/-! ## Compiled implementations -/

private structure TrieInv (dict : List (List α)) (trie : Array (List (α × ℕ))) : Prop where
  size_eq : trie.size = dict.length + 1
  nodup : ([] :: dict).Nodup
  prefix_closed : ∀ q ∈ dict, ∀ r, r <+: q → r ≠ [] → r ∈ dict
  sound : ∀ (u : ℕ) (hu : u < trie.size) (a : α) (v : ℕ),
    trie[u].lookup a = some v →
      ∃ hv : v < trie.size,
        ([] :: dict)[v]'(by simp only [List.length_cons]; omega) =
          ([] :: dict)[u]'(by simp only [List.length_cons]; omega) ++ [a]
  complete : ∀ (u : ℕ) (hu : u < trie.size) (a : α),
    ([] :: dict)[u]'(by simp only [List.length_cons]; omega) ++ [a] ∈ dict →
      (trie[u].lookup a).isSome

private theorem trieInv_init : TrieInv ([] : List (List α)) #[[]] where
  size_eq := rfl
  nodup := List.nodup_singleton []
  prefix_closed _ hq := by simp at hq
  sound u hu a v h := by
    have hu0 : u = 0 := by
      have : (#[[]] : Array (List (α × ℕ))).size = 1 := rfl
      omega
    subst hu0
    simp at h
  complete _ _ _ h := by simp at h

private theorem trieInv_step_some {dict : List (List α)} {trie : Array (List (α × ℕ))}
    (hinv : TrieInv dict trie) {u : ℕ} (hu : u < trie.size) {a : α} {v : ℕ}
    (hfind : trie[u].lookup a = some v) :
    ∃ hv : v < trie.size,
      ([] :: dict)[v]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) =
        ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++ [a] ∧
      ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++ [a] ∈
        dict := by
  obtain ⟨hv, hval⟩ := hinv.sound u hu a v hfind
  refine ⟨hv, hval, ?_⟩
  have hmem : ([] :: dict)[v]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ∈
      [] :: dict := List.getElem_mem _
  rcases List.mem_cons.1 hmem with hnil | hmem'
  · have : ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++ [a] =
        [] := hval.symm.trans hnil
    simp at this
  · exact hval ▸ hmem'

private theorem trieInv_step_none {dict : List (List α)} {trie : Array (List (α × ℕ))}
    (hinv : TrieInv dict trie) {u : ℕ} (hu : u < trie.size) {a : α}
    (hfind : trie[u].lookup a = none) :
    ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++ [a] ∉
      dict := fun hmem => by
  have := hinv.complete u hu a hmem
  simp [hfind] at this

private theorem trieInv_insert {dict : List (List α)} {trie : Array (List (α × ℕ))}
    (hinv : TrieInv dict trie) {u : ℕ} (hu : u < trie.size) (a : α)
    (hnot : ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++
      [a] ∉ dict) :
    TrieInv
      (dict ++ [([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++
        [a]])
      ((trie.modify u fun cs => (a, trie.size) :: cs).push []) := by
  have hsz := hinv.size_eq
  have hlen : ([] :: dict).length = trie.size := by simp only [List.length_cons, hsz]
  set p := ([] :: dict)[u]'(by omega) ++ [a] with hp
  set trie' := (trie.modify u fun cs => (a, trie.size) :: cs).push []
  have htrie' : trie'.size = trie.size + 1 := by simp [trie']
  have hlen' : ([] :: (dict ++ [p])).length = trie'.size := by simp [htrie', hsz]
  have hget_lt {k : ℕ} (hk : k < trie.size) :
      ([] :: (dict ++ [p]))[k]'(by omega) = ([] :: dict)[k]'(by omega) :=
    List.getElem_append_left (as := [] :: dict) (bs := [p]) (by omega)
  have hget_eq : ([] :: (dict ++ [p]))[trie.size]'(by omega) = p := by
    simpa [hlen] using List.getElem_append_right (as := [] :: dict) (bs := [p])
      (i := trie.size) (h₁ := by omega) (h₂ := by simp [hsz])
  refine ⟨by simp [htrie', hsz], ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hinv.nodup, List.nodup_singleton p, fun b hb c hc hbc => ?_⟩
    exact (List.mem_cons.1 ((List.mem_singleton.1 hc ▸ hbc) ▸ hb)).elim (by simp [p]) hnot
  · intro q hq r hpre hr
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (hinv.prefix_closed q hq r hpre hr)
    · rcases List.prefix_concat_iff.1 (List.mem_singleton.1 hq ▸ hpre) with rfl | hpre'
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases u with _ | u'
        · exact absurd (List.prefix_nil.1 hpre') hr
        · exact List.mem_append_left _ (hinv.prefix_closed dict[u'] (List.getElem_mem _) r hpre' hr)
  · intro w hw b v hf
    simp only [trie', Array.getElem_push, Array.size_modify] at hf
    split_ifs at hf with hw'
    · by_cases hit : w = u ∧ a = b
      · obtain ⟨rfl, rfl⟩ := hit
        simp only [Array.getElem_modify_self, List.lookup_cons_self, Option.some.injEq] at hf
        subst hf
        exact ⟨by omega, by rw [hget_eq, hget_lt hw', hp]⟩
      · have hf' : trie[w].lookup b = some v := by
          rw [Array.getElem_modify] at hf
          split_ifs at hf with hwu
          · simpa [List.lookup_cons,
              beq_eq_false_iff_ne.2 fun h => hit ⟨hwu.symm, h.symm⟩] using hf
          · exact hf
        obtain ⟨hv, hval⟩ := hinv.sound w hw' b v hf'
        exact ⟨by omega, by rw [hget_lt hv, hget_lt hw', hval]⟩
    · simp at hf
  · intro w hw b hmem
    have hw' : w < trie.size := Nat.lt_of_le_of_ne (by omega) fun heq => by
      subst heq
      rw [hget_eq] at hmem
      rcases List.mem_append.1 hmem with hmem' | hmem'
      · exact hnot (hinv.prefix_closed _ hmem' p (List.prefix_append p [b]) (by simp [p]))
      · exact absurd (congrArg List.length (List.mem_singleton.1 hmem')) (by simp)
    rw [hget_lt hw'] at hmem
    simp only [trie', Array.getElem_push, Array.size_modify, hw', ↓reduceDIte, Array.getElem_modify]
    rcases List.mem_append.1 hmem with hmem' | hmem'
    · split_ifs
      · cases hba : b == a <;> simp [List.lookup_cons, hba, hinv.complete w hw' b hmem']
      · exact hinv.complete w hw' b hmem'
    · have heq := hp ▸ List.mem_singleton.1 hmem'
      have hba : b = a := by simpa using congrArg List.getLast? heq
      have hwu := (List.Nodup.getElem_inj_iff hinv.nodup).1
        (by simpa using congrArg List.dropLast heq)
      subst hwu hba
      simp

private theorem parseAux_eq_of_le {f₁ f₂ : ℕ} (dict : List (List α)) (x : List α)
    (h₁ : x.length ≤ f₁) (h₂ : x.length ≤ f₂) :
    parseAux f₁ dict x = parseAux f₂ dict x := by
  induction f₁ generalizing f₂ dict x with
  | zero =>
    have hx : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h₁)
    subst hx
    simp only [parseAux_eq_nil_of_nil]
  | succ f₁ ih =>
    rcases x with _ | ⟨a, x⟩
    · simp only [parseAux_eq_nil_of_nil]
    · rcases f₂ with _ | f₂
      · simp at h₂
      · have hlt := length_splitPhrase_snd_lt dict a x
        simp only [parseAux]
        exact congrArg _ (ih _ _ (by simp only [List.length_cons] at h₁ hlt; omega)
          (by simp only [List.length_cons] at h₂ hlt; omega))

private def parseTrieGo (trie : Array (List (α × ℕ))) (u : ℕ)
    (revAcc : List α) (out : Array (List α)) : List α → List (List α)
  | [] => if revAcc.isEmpty then out.toList else (out.push revAcc.reverse).toList
  | a :: rest =>
    match (trie.getD u []).lookup a with
    | some v => parseTrieGo trie v (a :: revAcc) out rest
    | none =>
      let p := (a :: revAcc).reverse
      let newId := trie.size
      let trie' := (trie.modify u fun cs => (a, newId) :: cs).push []
      parseTrieGo trie' 0 [] (out.push p) rest

private theorem parseTrieGo_eq (xs : List α) :
    ∀ (dict : List (List α)) (trie : Array (List (α × ℕ))) (u : ℕ)
      (revAcc : List α) (out : Array (List α)) (hinv : TrieInv dict trie) (hu : u < trie.size),
      revAcc.reverse =
          ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) →
      parseTrieGo trie u revAcc out xs =
        if revAcc.isEmpty then out.toList ++ parseAux xs.length dict xs
        else
          let sr := splitPhraseAux dict revAcc.reverse xs
          out.toList ++ sr.1 :: parseAux sr.2.length (dict ++ [sr.1]) sr.2 := by
  induction xs with
  | nil =>
    intro dict trie u revAcc out _ _ _
    dsimp only [parseTrieGo]
    split_ifs <;> simp [parseAux, splitPhraseAux]
  | cons a rest ih =>
    intro dict trie u revAcc out hinv hu hacc
    have hget : trie.getD u [] = trie[u] := (Array.getElem_eq_getD (h := hu) []).symm
    have hgoal :
        (if revAcc.isEmpty then out.toList ++ parseAux (a :: rest).length dict (a :: rest)
        else
          let sr := splitPhraseAux dict revAcc.reverse (a :: rest)
          out.toList ++ sr.1 :: parseAux sr.2.length (dict ++ [sr.1]) sr.2) =
        let sr := splitPhraseAux dict revAcc.reverse (a :: rest)
        out.toList ++ sr.1 :: parseAux sr.2.length (dict ++ [sr.1]) sr.2 := by
      split_ifs with hemp
      · have hnil : revAcc = [] := List.isEmpty_iff.1 hemp
        subst hnil
        have hlt := length_splitPhrase_snd_lt dict a rest
        simp only [splitPhrase, List.length_cons] at hlt
        simp only [List.reverse_nil, List.length_cons, parseAux, splitPhrase]
        rw [parseAux_eq_of_le (dict ++ [(splitPhraseAux dict [] (a :: rest)).1])
          (splitPhraseAux dict [] (a :: rest)).2 (by omega) le_rfl]
      · rfl
    rw [hgoal, parseTrieGo, hget]
    rcases hfind : trie[u].lookup a with _ | v
    · dsimp only
      have hnot := trieInv_step_none hinv hu hfind
      have hnot' : revAcc.reverse ++ [a] ∉ dict := hacc ▸ hnot
      have hinv' := trieInv_insert hinv hu a hnot
      have h0 : 0 < ((trie.modify u fun cs => (a, trie.size) :: cs).push []).size := by
        simp only [Array.size_push, Array.size_modify]
        omega
      have hp : (a :: revAcc).reverse =
          ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++ [a] :=
        by rw [List.reverse_cons, hacc]
      rw [hp, ih _ _ 0 [] (out.push _) hinv' h0 rfl]
      simp only [List.isEmpty_nil, ↓reduceIte, Array.toList_push, List.append_assoc,
        List.singleton_append, splitPhraseAux, hacc, hnot]
    · dsimp only
      obtain ⟨hv, hval, hmem⟩ := trieInv_step_some hinv hu hfind
      have hmem' : revAcc.reverse ++ [a] ∈ dict := hacc ▸ hmem
      have hacc' : (a :: revAcc).reverse =
          ([] :: dict)[v]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) := by
        rw [List.reverse_cons, hacc, hval]
      rw [ih dict trie v (a :: revAcc) out hinv hv hacc']
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, splitPhraseAux, hmem',
        List.reverse_cons]

/-- Compiler implementation of `parse`, maintaining the phrase dictionary as an array-backed trie
so each input symbol follows one trie edge without copying `dict` or recomputing `splitPhrase`. -/
def parseImpl (x : List α) : List (List α) :=
  parseTrieGo #[[]] 0 [] #[] x

/-- Proved compiler replacement of `parse` by `parseImpl`. -/
@[csimp] theorem parse_eq_parseImpl : @parse = @parseImpl := by
  funext α _ x
  rw [parseImpl, parseTrieGo_eq x [] #[[]] 0 [] #[] trieInv_init Nat.zero_lt_one rfl]
  simp [parse]

private def encodeTrieGo (trie : Array (List (α × ℕ))) (parentU u : ℕ)
    (lastSym : Option α) (out : Array (ℕ × α)) : List α → List (ℕ × α)
  | [] =>
    match lastSym with
    | none => out.toList
    | some a => (out.push (parentU, a)).toList
  | a :: rest =>
    match (trie.getD u []).lookup a with
    | some v => encodeTrieGo trie u v (some a) out rest
    | none =>
      let newId := trie.size
      let trie' := (trie.modify u fun cs => (a, newId) :: cs).push []
      encodeTrieGo trie' 0 0 none (out.push (u, a)) rest

private theorem encodeTrieGo_eq (xs : List α) :
    ∀ (dict : List (List α)) (trie : Array (List (α × ℕ))) (parentU u : ℕ)
      (lastSym : Option α) (out : Array (ℕ × α)) (hinv : TrieInv dict trie)
      (hpu : parentU < trie.size) (hu : u < trie.size),
      (lastSym = none → u = 0) →
      (∀ b, lastSym = some b →
        ([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) =
          ([] :: dict)[parentU]'(by simp only [List.length_cons]; have := hinv.size_eq; omega) ++
            [b]) →
      encodeTrieGo trie parentU u lastSym out xs =
        if lastSym.isNone then out.toList ++ encodePhrases dict (parseAux xs.length dict xs)
        else
          let sr := splitPhraseAux dict
            (([] :: dict)[u]'(by simp only [List.length_cons]; have := hinv.size_eq; omega)) xs
          out.toList ++
            encodePhrases dict (sr.1 :: parseAux sr.2.length (dict ++ [sr.1]) sr.2) := by
  induction xs with
  | nil =>
    intro dict trie parentU u lastSym out hinv hpu hu _ hsome
    have hsz := hinv.size_eq
    cases lastSym with
    | none => simp [encodeTrieGo, parseAux, encodePhrases]
    | some b =>
      have hlast := hsome b rfl
      simp only [encodeTrieGo, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        Array.toList_push, splitPhraseAux, List.length_nil, parseAux, encodePhrases, hlast,
        List.getLast?_concat, List.dropLast_concat]
      rw [hinv.nodup.idxOf_getElem]
  | cons a rest ih =>
    intro dict trie parentU u lastSym out hinv hpu hu hnone _
    have hsz := hinv.size_eq
    have hget : trie.getD u [] = trie[u] := (Array.getElem_eq_getD (h := hu) []).symm
    have hgoal :
        (if lastSym.isNone then
          out.toList ++ encodePhrases dict (parseAux (a :: rest).length dict (a :: rest))
        else
          let sr := splitPhraseAux dict
            (([] :: dict)[u]'(by simp only [List.length_cons]; omega)) (a :: rest)
          out.toList ++
            encodePhrases dict (sr.1 :: parseAux sr.2.length (dict ++ [sr.1]) sr.2)) =
        let sr := splitPhraseAux dict
          (([] :: dict)[u]'(by simp only [List.length_cons]; omega)) (a :: rest)
        out.toList ++
          encodePhrases dict (sr.1 :: parseAux sr.2.length (dict ++ [sr.1]) sr.2) := by
      split_ifs with his
      · have hu0 := hnone (Option.isNone_iff_eq_none.1 his)
        subst hu0
        have hlt := length_splitPhrase_snd_lt dict a rest
        simp only [splitPhrase, List.length_cons] at hlt
        simp only [List.getElem_cons_zero, List.length_cons, parseAux, splitPhrase]
        rw [parseAux_eq_of_le (dict ++ [(splitPhraseAux dict [] (a :: rest)).1])
          (splitPhraseAux dict [] (a :: rest)).2 (by omega) le_rfl]
      · rfl
    rw [hgoal, encodeTrieGo, hget]
    rcases hfind : trie[u].lookup a with _ | v
    · dsimp only
      have hnot := trieInv_step_none hinv hu hfind
      have hinv' := trieInv_insert hinv hu a hnot
      have h0 : 0 < ((trie.modify u fun cs => (a, trie.size) :: cs).push []).size := by
        simp only [Array.size_push, Array.size_modify]
        omega
      rw [ih _ _ 0 0 none (out.push (u, a)) hinv' h0 h0 (fun _ => rfl) (by simp)]
      simp only [Option.isNone_none, ↓reduceIte, Array.toList_push, splitPhraseAux, hnot,
        encodePhrases, List.getLast?_concat, List.dropLast_concat, List.append_assoc,
        List.singleton_append]
      rw [hinv.nodup.idxOf_getElem]
    · dsimp only
      obtain ⟨hv, hval, hmem⟩ := trieInv_step_some hinv hu hfind
      rw [ih dict trie u v (some a) out hinv hu hv (by simp)
        (fun b hb => Option.some.inj hb ▸ hval)]
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, splitPhraseAux, hmem, hval]

/-- Compiler implementation of `encode`, maintaining the phrase dictionary as an array-backed trie
and emitting each `(pointer, symbol)` pair directly without scanning `dict`. -/
def encodeImpl (x : List α) : List (ℕ × α) :=
  encodeTrieGo #[[]] 0 0 none #[] x

/-- Proved compiler replacement of `encode` by `encodeImpl`. -/
@[csimp] theorem encode_eq_encodeImpl : @encode = @encodeImpl := by
  funext α _ x
  rw [encodeImpl, encodeTrieGo_eq x [] #[[]] 0 0 none #[] trieInv_init Nat.zero_lt_one
    Nat.zero_lt_one (fun _ => rfl) (by simp)]
  simp [encode, parse]

omit [DecidableEq α] in
private def decodePairsLoop (dict : Array (List α)) (out : Array (List α)) :
    List (ℕ × α) → List (List α)
  | [] => out.toList
  | (j, a) :: ps =>
    let phrase := dict.getD j [] ++ [a]
    decodePairsLoop (dict.push phrase) (out.push phrase) ps

omit [DecidableEq α] in
private theorem decodePairsLoop_eq (ps : List (ℕ × α)) :
    ∀ (dict : List (List α)) (arr out : Array (List α)),
      arr.toList = [] :: dict →
      decodePairsLoop arr out ps = out.toList ++ decodePairs dict ps := by
  induction ps with
  | nil =>
    intro dict arr out _
    simp [decodePairsLoop, decodePairs]
  | cons p ps ih =>
    intro dict arr out harr
    rcases p with ⟨j, a⟩
    have hget : arr.getD j [] = ([] :: dict).getD j [] := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, harr, List.getD_eq_getElem?_getD]
    dsimp only [decodePairsLoop, decodePairs]
    rw [hget, ih (dict ++ [([] :: dict).getD j [] ++ [a]]) (arr.push _) (out.push _)
      (by simp [Array.toList_push, harr])]
    simp [Array.toList_push]

omit [DecidableEq α] in
/-- Compiler implementation of `decodePairs` backed by an `Array` dictionary for `O(1)` pointer
lookup and amortized `O(1)` dictionary extension. -/
def decodePairsImpl (dict : List (List α)) (ps : List (ℕ × α)) : List (List α) :=
  decodePairsLoop ([] :: dict).toArray #[] ps

/-- Proved compiler replacement of `decodePairs` by `decodePairsImpl`. -/
@[csimp] theorem decodePairs_eq_decodePairsImpl : @decodePairs = @decodePairsImpl := by
  funext α dict ps
  rw [decodePairsImpl, decodePairsLoop_eq ps dict ([] :: dict).toArray #[] (by simp)]
  simp

omit [DecidableEq α] in
private def decodeLoop (rdict : Array (List α)) (revOut : List α) : List (ℕ × α) → List α
  | [] => revOut.reverse
  | (j, a) :: ps =>
    let revPhrase := a :: rdict.getD j []
    decodeLoop (rdict.push revPhrase) (revPhrase ++ revOut) ps

omit [DecidableEq α] in
private theorem decodeLoop_eq (ps : List (ℕ × α)) :
    ∀ (dict : List (List α)) (rdict : Array (List α)) (revOut : List α),
      rdict.toList = ([] :: dict).map List.reverse →
      decodeLoop rdict revOut ps = revOut.reverse ++ (decodePairs dict ps).flatten := by
  induction ps with
  | nil =>
    intro dict rdict revOut _
    simp [decodeLoop, decodePairs]
  | cons p ps ih =>
    intro dict rdict revOut hrdict
    rcases p with ⟨j, a⟩
    have hget : rdict.getD j [] = (([] :: dict).getD j []).reverse := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hrdict, List.getElem?_map,
        List.getD_eq_getElem?_getD]
      cases ([] :: dict)[j]? <;> rfl
    dsimp only [decodeLoop, decodePairs]
    rw [hget, ih (dict ++ [([] :: dict).getD j [] ++ [a]]) (rdict.push _) _
      (by simp [Array.toList_push, hrdict, List.reverse_append])]
    simp [List.reverse_append, List.append_assoc]

omit [DecidableEq α] in
/-- Compiler implementation of `decode` storing reversed dictionary phrases in an `Array` so each
phrase is formed in `O(1)` and flattened into a single reversed output accumulator. -/
def decodeImpl (ps : List (ℕ × α)) : List α :=
  decodeLoop #[[]] [] ps

/-- Proved compiler replacement of `decode` by `decodeImpl`. -/
@[csimp] theorem decode_eq_decodeImpl : @decode = @decodeImpl := by
  funext α ps
  rw [decodeImpl, decodeLoop_eq ps [] #[[]] [] (by simp)]
  simp [decode]

end Cslib.Algorithms.Lean.LempelZiv.LZ78
