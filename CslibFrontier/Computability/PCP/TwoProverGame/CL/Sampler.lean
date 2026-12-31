/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.CL.Structure
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Conditionally linear samplers and degree-tracked `MultiTapeTM` bounds

A *conditionally linear (CL) sampler* is the question-sampling half of a normal-form `MIP*`
verifier ([Ji, Natarajan, Vidick, Wright and Yuen, §5.2, Definition 5.10][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)): a native multi-tape Turing machine
description `Turing.MultiTapeTM.Universal.Desc` that, on index `n`, presents a pair of `ℓ`-level
exact CL functions `(L^A_n, L^B_n)` on `(ZMod 2)^{s(n)}` through the 4-query interface
`(dimension, marginal, linear, factor)` and halts on every raw input `(n, x)`.

The `MIP* = RE` compression pipeline freezes `ℓ = 9` (`Cslib.PCP.CL.clLevels`): 7 base CL levels
plus 2 extra levels for independent anchoring masks supporting BVY17 anchored parallel repetition.

## Encodings and degree-tracked runtime bounds

* `Cslib.PCP.CL.encPlayer` / `Cslib.PCP.CL.decPlayer` and `Cslib.PCP.CL.encCLQuery` /
  `Cslib.PCP.CL.decCLQuery` are declared via `dec_inductive`, fixing canonical right-nested sum
  encodings with `encNat` (binary) for levels and `encBits` for bitstrings, together with total
  decoders and scoped `@[fun_prop]` certificates.
* `Cslib.PCP.CL.encIndexedBits` (`encProd encNat encBits`) frames a binary index `n` followed by a
  raw auxiliary bitstring `x`; `Cslib.PCP.CL.encIndexedCLQuery` (`encProd encNat encCLQuery`)
  frames `n` followed by an encoded query `q`, matching `encIndexedBits (n, encCLQuery q)`
  definitionally.
* `Cslib.PCP.CL.DescTimeBoundAt d n T deg` bounds the running time of a universal description `d`
  on every raw input `(n, x)` by `T * (x.length + 1) ^ deg`. Separating the index factor `T` from
  the auxiliary-input degree `deg` keeps bounds closed under universal simulation
  (`Cslib.PCP.CL.computableInO_runWord_of_clock`), even when `T(n)` is polynomial in `n` (hence
  exponential in `|encNat n|`).

## Main definitions

* `Cslib.PCP.CL.vecToBits`, `Cslib.PCP.CL.bitsToVec`, `Cslib.PCP.CL.indicatorBits`,
  `Cslib.PCP.CL.bitsToFinset`: round-trip conversions between `Fin s → ZMod 2` / `Finset (Fin s)`
  and `List Bool`.
* `Cslib.PCP.CL.Player`, `Cslib.PCP.CL.CLQuery`, `Cslib.PCP.CL.encPlayer`,
  `Cslib.PCP.CL.encCLQuery`, `Cslib.PCP.CL.encIndexedBits`, `Cslib.PCP.CL.encIndexedCLQuery`:
  the 4-query sampler interface and its canonical binary-indexed encodings.
* `Cslib.PCP.CL.DescTimeBoundAt`: degree-tracked step bound for `Universal.Desc`.
* `Cslib.PCP.CL.clLevels`, `Cslib.PCP.CL.CLSampler`: the 9-level freeze constant and native
  `MultiTapeTM`-backed `ℓ`-level CL sampler.
* `Cslib.PCP.CL.clDist`, `Cslib.PCP.CL.CLSampler.questionDist`,
  `Cslib.PCP.CL.CLSampler.questionBitDist`: CL question distributions as `PMF`s.
* `Cslib.PCP.CL.CLSampler.exists_bitLenIdentitySampler`: concrete non-trivial
  `MultiTapeTM`-backed `CLSampler (ℓ + 1)` witness with `dim n = (encNat n).length` and proved
  `DescTimeBoundAt`.

## Main results

* `Cslib.PCP.CL.DescTimeBoundAt.runWord_eq_of_exists`: deterministic clocked recovery of a
  bounded machine's output without knowing an existential halting witness.
* `Cslib.PCP.CL.exists_desc_of_computableInO_factored`,
  `Cslib.PCP.CL.exists_desc_of_computableInPolyTime`: realize factored `ComputableInOWithOutput`
  and `ComputableInPolyTime` functions as `Universal.Desc`s with explicit `DescTimeBoundAt`.
* `Cslib.PCP.CL.computableInPolyTime_polyClock`: polynomial-time certificate for derived
  polynomial index clocks `C * (T n + (encNat n).length + 1) ^ K`.
* `Cslib.PCP.CL.computableInO_factored_pair`, `Cslib.PCP.CL.computableInO_factored_comp_polyTime`,
  `Cslib.PCP.CL.computableInO_runWord_raw`, `Cslib.PCP.CL.computableInO_runWord_of_factored`,
  `Cslib.PCP.CL.computableInO_runWord_of_clock`: degree-tracked factored composition and
  universal-simulation closure for clocked `Universal.runWord` calls exporting explicit polynomial
  clock bounds in the input clock(s) and `(encNat n).length`.
* `Cslib.PCP.CL.CLSampler.TimeBound.mono`,
  `Cslib.PCP.CL.CLSampler.runWord_dimension_of_timeBoundAt`,
  `Cslib.PCP.CL.CLSampler.runWord_marginal_of_timeBoundAt`,
  `Cslib.PCP.CL.CLSampler.runWord_linear_of_timeBoundAt`,
  `Cslib.PCP.CL.CLSampler.runWord_factor_of_timeBoundAt`: monotonicity and exact clocked query
  answers under `CLSampler.TimeBoundAt`.
* `Cslib.PCP.CL.CLSampler.questionBitDist_eq_map_uniformBool`,
  `Cslib.PCP.CL.CLSampler.mem_support_questionBitDist_length`: equivalence with uniform
  `Fin (dim n) → Bool` seeds and exact support-length guarantee.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §5.2 (Definition 5.10).
* Architectural design of the 4-query sampler interface and degree-tracked `TimeBoundAt` informed
  by Thomas Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; reference only, no code copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner (`ZModSpace`),
  Erik Demaine (`Encodings/Decoder/Partial`), and Karn Seth (`Complexity/PolyTime/Nat/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (commit
  `01a5bc9c1a33869a895df29b7fa39e61270773a5`, Apache-2.0), and upstream `Cslib.Probability.PMF`
  authored by Josha Dekker, Devon Tuma, and Kexing Ying in `https://github.com/leanprover/cslib`
  (commit `b4c4db6e49352b4aafc625fd2a1e793002aca4dd`, Apache-2.0).
-/

public section

namespace Cslib.PCP.CL

open Cslib.BitString Cslib.Probability Turing.MultiTapeTM

/-! ## Vectors in `(ZMod 2)^s` and indicator bitstrings -/

/-- Convert a vector in `Fin s → ZMod 2` to its length-`s` bitstring via `toZModSpace`. -/
@[expose] def vecToBits {s : ℕ} (v : Fin s → ZMod 2) : List Bool :=
  List.ofFn ((toZModSpace (Fin s)).symm v)

/-- Read a vector in `Fin s → ZMod 2` from a bitstring via `toZModSpace` (missing bits default to
`0`, excess bits are ignored). -/
@[expose] def bitsToVec (s : ℕ) (w : List Bool) : Fin s → ZMod 2 :=
  toZModSpace (Fin s) fun i => w.getD i false

/-- Indicator bitstring of a coordinate subset `S : Finset (Fin s)`. -/
@[expose] def indicatorBits {s : ℕ} (S : Finset (Fin s)) : List Bool :=
  List.ofFn fun i => decide (i ∈ S)

/-- Recover a coordinate subset `Finset (Fin s)` from an indicator bitstring. -/
@[expose] def bitsToFinset (s : ℕ) (w : List Bool) : Finset (Fin s) :=
  Finset.univ.filter fun i => w.getD i false

/-- `vecToBits` produces a bitstring of length `s`. -/
@[simp, scoped grind =]
theorem length_vecToBits {s : ℕ} (v : Fin s → ZMod 2) : (vecToBits v).length = s :=
  List.length_ofFn

/-- `indicatorBits` produces a bitstring of length `s`. -/
@[simp, scoped grind =]
theorem length_indicatorBits {s : ℕ} (S : Finset (Fin s)) : (indicatorBits S).length = s :=
  List.length_ofFn

/-- `bitsToVec` is a left inverse of `vecToBits`. -/
@[simp, scoped grind =]
theorem bitsToVec_vecToBits {s : ℕ} (v : Fin s → ZMod 2) : bitsToVec s (vecToBits v) = v := by
  have h : (fun j : Fin s => (vecToBits v).getD j false) = (toZModSpace (Fin s)).symm v := by
    funext j
    simp [vecToBits]
  rw [bitsToVec, h, LinearEquiv.apply_symm_apply]

/-- `vecToBits` is a left inverse of `bitsToVec` on bitstrings of length `s`. -/
@[scoped grind =]
theorem vecToBits_bitsToVec {s : ℕ} {w : List Bool} (hw : w.length = s) :
    vecToBits (bitsToVec s w) = w := by
  refine List.ext_getElem (by simp [hw]) fun i hi hi' => ?_
  simp only [vecToBits, bitsToVec, List.getElem_ofFn, toZModSpace_symm_apply, toZModSpace_apply,
    bitEquiv.apply_symm_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    Option.getD_some]

/-- `vecToBits` is injective. -/
theorem vecToBits_injective {s : ℕ} : Function.Injective (vecToBits (s := s)) :=
  Function.LeftInverse.injective bitsToVec_vecToBits

/-- `bitsToFinset` is a left inverse of `indicatorBits`. -/
@[simp, scoped grind =]
theorem bitsToFinset_indicatorBits {s : ℕ} (S : Finset (Fin s)) :
    bitsToFinset s (indicatorBits S) = S := by
  ext i
  simp [bitsToFinset, indicatorBits]

/-- `indicatorBits` is a left inverse of `bitsToFinset` on bitstrings of length `s`. -/
@[scoped grind =]
theorem indicatorBits_bitsToFinset {s : ℕ} {w : List Bool} (hw : w.length = s) :
    indicatorBits (bitsToFinset s w) = w := by
  refine List.ext_getElem (by simp [hw]) fun i hi hi' => ?_
  simp only [indicatorBits, bitsToFinset, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ,
    true_and, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    Bool.decide_eq_true]

/-- `indicatorBits` is injective. -/
theorem indicatorBits_injective {s : ℕ} : Function.Injective (indicatorBits (s := s)) :=
  Function.LeftInverse.injective bitsToFinset_indicatorBits

/-- `vecToBits` of the zero vector is `List.replicate s false`. -/
@[simp, scoped grind =]
theorem vecToBits_zero (s : ℕ) : vecToBits (0 : Fin s → ZMod 2) = List.replicate s false := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [vecToBits, List.getElem_ofFn, List.getElem_replicate, map_zero]
  rfl

/-- `indicatorBits` of the empty set is `List.replicate s false`. -/
@[simp, scoped grind =]
theorem indicatorBits_empty (s : ℕ) :
    indicatorBits (∅ : Finset (Fin s)) = List.replicate s false := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [indicatorBits]

/-- `indicatorBits` of `Finset.univ` is `List.replicate s true`. -/
@[simp, scoped grind =]
theorem indicatorBits_univ (s : ℕ) :
    indicatorBits (Finset.univ : Finset (Fin s)) = List.replicate s true := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [indicatorBits]

/-- Reading `List.ofFn r` as a `ZMod 2` vector agrees with `toZModSpace`. -/
@[simp, scoped grind =]
theorem bitsToVec_ofFn {s : ℕ} (r : Fin s → Bool) :
    bitsToVec s (List.ofFn r) = toZModSpace (Fin s) r := by
  funext i
  simp only [bitsToVec, toZModSpace_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    i.isLt, dite_true, Option.getD_some, Fin.eta]

/-- Converting `toZModSpace (Fin s) r` to bits yields `List.ofFn r`. -/
@[simp, scoped grind =]
theorem vecToBits_toZModSpace {s : ℕ} (r : Fin s → Bool) :
    vecToBits (toZModSpace (Fin s) r) = List.ofFn r := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [vecToBits, List.getElem_ofFn]
  exact bitEquiv.apply_symm_apply _

/-! ## Players, queries, and canonical binary-indexed encodings -/

/-- The two players of a nonlocal game: Alice and Bob. -/
inductive Player where
  /-- First player (Alice). -/
  | alice
  /-- Second player (Bob). -/
  | bob
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Player`. -/
instance : Fintype Player :=
  ⟨{Player.alice, Player.bob}, fun w => by cases w <;> simp⟩

/-- Canonical sum encoding and total decoder for `Player`: `alice ↦ [false]`, `bob ↦ [true]`. -/
dec_inductive encPlayer decPlayer playerEquiv : Player where
  | alice
  | bob

/-- The 4-query interface of a conditionally linear sampler over `ZMod 2`
([Ji, Natarajan, Vidick, Wright and Yuen, §5.2, Definition 5.10][JNVWY2020]). -/
inductive CLQuery where
  /-- Request the seed/question dimension `s(n)` as `encNat (s n)`. -/
  | dimension
  /-- Request the `level`-th marginal `L^player_{≤ level}(seed)` (1-indexed level). -/
  | marginal (player : Player) (level : ℕ) (seed : List Bool)
  /-- Request the `level`-th stage linear map `L^player_{level, prefixBits}(input)`. -/
  | linear (player : Player) (level : ℕ) (prefixBits : List Bool) (input : List Bool)
  /-- Request the `level`-th stage factor subspace indicator `V^player_{level, prefixBits}`. -/
  | factor (player : Player) (level : ℕ) (prefixBits : List Bool)
  deriving DecidableEq, Repr

/-- Canonical right-nested sum encoding and total decoder for `CLQuery`: constructors are tagged
in declaration order (`dimension`, `marginal`, `linear`, `factor`), with `encPlayer` for players,
binary `encNat` for levels, and `encBits` for bitstrings. -/
dec_inductive encCLQuery decCLQuery clQueryEquiv : CLQuery where
  | dimension
  | marginal : decPlayer, Decoder.nat, Decoder.bits
  | linear : decPlayer, Decoder.nat, Decoder.bits, Decoder.bits
  | factor : decPlayer, Decoder.nat, Decoder.bits

/-- Strict partial decoder for `encCLQuery`, returning `none` on malformed query bitstrings. -/
@[expose] def partialDecCLQuery : PartialDecoder encCLQuery :=
  PartialDecoder.ofDecoder decCLQuery

/-- Canonical binary-indexed raw auxiliary input encoding: framed binary index `encNat n` followed
by an arbitrary raw bitstring `encBits x`. -/
abbrev encIndexedBits : ℕ × List Bool ↪ List Bool :=
  encProd encNat encBits

/-- Canonical binary-indexed CL query encoding: framed binary index `encNat n` followed by
`encCLQuery q` (definitionally equal to `encIndexedBits (n, encCLQuery q)`). -/
abbrev encIndexedCLQuery : ℕ × CLQuery ↪ List Bool :=
  encProd encNat encCLQuery

/-- Total decoding of `Player` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decPlayer {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => decPlayer.decode (f a)) enc encPlayer :=
  decPlayer.computableInPolyTime.comp hf

/-- Total decoding of `CLQuery` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decCLQuery {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => decCLQuery.decode (f a)) enc encCLQuery :=
  decCLQuery.computableInPolyTime.comp hf

/-- Strict partial decoding of `CLQuery` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_partialDecCLQuery {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => partialDecCLQuery.decode (f a)) enc
      (encSilentOption encCLQuery) :=
  partialDecCLQuery.computable.comp hf

/-- Encoding a computed `(n, q)` pair via `encIndexedCLQuery` as raw bits is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encIndexedCLQuery {α : Type} {enc : α ↪ List Bool}
    {idx : α → ℕ} {q : α → CLQuery}
    (hidx : ComputableInPolyTime idx enc encNat)
    (hq : ComputableInPolyTime q enc encCLQuery) :
    ComputableInPolyTime (fun a => encIndexedCLQuery (idx a, q a)) enc encBits :=
  ComputableInPolyTime.encoding_comp (hidx.prod hq)

/-! ## Degree-tracked `MultiTapeTM` runtime bounds (`DescTimeBoundAt`) -/

/-- Degree-tracked step bound for a native `MultiTapeTM` universal description `d` at game index
`n`: for every raw auxiliary bitstring `x` (well-formed or malformed), `Universal.runWord` halts
on `encIndexedBits (n, x)` within `T * (x.length + 1) ^ deg` steps.

Keeping the index factor `T` separate from the auxiliary-input degree `deg` ensures bounds stay
closed under universal simulation even when `T(n)` is polynomial in `n` (exponential in
`|encNat n|`). -/
@[expose] def DescTimeBoundAt (d : Universal.Desc) (n T deg : ℕ) : Prop :=
  ∀ x : List Bool,
    (Universal.runWord d (encIndexedBits (n, x)) (T * (x.length + 1) ^ deg)).isSome = true

private theorem runWord_eq_of_eq_some {d : Universal.Desc} {w o₁ o₂ : List Bool} {t₁ t₂ : ℕ}
    (h₁ : Universal.runWord d w t₁ = some o₁) (h₂ : Universal.runWord d w t₂ = some o₂) :
    o₁ = o₂ := by
  have hm₁ := Universal.runWord_mono (Nat.le_max_left t₁ t₂) h₁
  have hm₂ := Universal.runWord_mono (Nat.le_max_right t₁ t₂) h₂
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

namespace DescTimeBoundAt

/-- `DescTimeBoundAt` is monotone in both the index factor `T` and the degree `deg`. -/
theorem mono {d : Universal.Desc} {n T deg T' deg' : ℕ}
    (h : DescTimeBoundAt d n T deg) (hT : T ≤ T') (hdeg : deg ≤ deg') :
    DescTimeBoundAt d n T' deg' := by
  intro x
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (h x)
  have hle : T * (x.length + 1) ^ deg ≤ T' * (x.length + 1) ^ deg' :=
    Nat.mul_le_mul hT (Nat.pow_le_pow_right (Nat.succ_pos x.length) hdeg)
  rw [Universal.runWord_mono hle ho]
  rfl

/-- If `d` satisfies `DescTimeBoundAt d n T deg` and eventually halts with output `o` on
`encIndexedBits (n, x)`, then the clocked run for `T * (x.length + 1) ^ deg` steps already
returns `some o`. -/
theorem runWord_eq_of_exists {d : Universal.Desc} {n T deg : ℕ}
    (h : DescTimeBoundAt d n T deg) {x o : List Bool}
    (hex : ∃ t, Universal.runWord d (encIndexedBits (n, x)) t = some o) :
    Universal.runWord d (encIndexedBits (n, x)) (T * (x.length + 1) ^ deg) = some o := by
  obtain ⟨t, ht⟩ := hex
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (h x)
  rw [ho', runWord_eq_of_eq_some ho' ht]

/-- Under `DescTimeBoundAt d n T deg`, any output produced on `encIndexedBits (n, x)` has length
at most `T * (x.length + 1) ^ deg`. -/
theorem length_le_of_exists {d : Universal.Desc} {n T deg : ℕ}
    (h : DescTimeBoundAt d n T deg) {x o : List Bool}
    (hex : ∃ t, Universal.runWord d (encIndexedBits (n, x)) t = some o) :
    o.length ≤ T * (x.length + 1) ^ deg :=
  Universal.length_le_of_runWord_eq_some (h.runWord_eq_of_exists hex)

end DescTimeBoundAt

/-- Realize any `ComputableInTimeAndSpace` function on `ℕ × List Bool` with a factored time bound
`T n * (x.length + 1) ^ deg` as a concrete `Universal.Desc` satisfying `DescTimeBoundAt`. -/
theorem exists_desc_of_computableInTimeAndSpace_factored {f : ℕ × List Bool → List Bool}
    {T : ℕ → ℕ} {deg : ℕ} {s : ℕ × List Bool → ℕ}
    (hf : ComputableInTimeAndSpace f encIndexedBits encBits
      (fun p => T p.1 * (p.2.length + 1) ^ deg) s) :
    ∃ d : Universal.Desc,
      (∀ n x, Universal.runWord d (encIndexedBits (n, x)) (T n * (x.length + 1) ^ deg) =
        some (f (n, x))) ∧
      (∀ n, DescTimeBoundAt d n (T n) deg) := by
  obtain ⟨k, State, _, tm, htm⟩ := hf
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d := Universal.desc eS Universal.eBit tm
  have hrun : ∀ n x, Universal.runWord d (encIndexedBits (n, x))
      (T n * (x.length + 1) ^ deg) = some (f (n, x)) := by
    intro n x
    obtain ⟨p, hp_head, hp_halt, hp_out, hp_len, -⟩ :=
      (tm.computesInTimeAndSpace_iff_exists_runPath).mp (htm (n, x))
    have hlast : p.last = tm.runFrom (tm.initCfg (encIndexedBits (n, x))) p.length :=
      (tm.runPath_last_eq_runFrom p).trans (congrArg (fun c => tm.runFrom c p.length) hp_head)
    rw [hlast] at hp_halt hp_out
    have h := Universal.runWord_desc_of_halted eS tm hp_halt hp_len
    simpa only [hp_out, encBits_apply] using h
  exact ⟨d, hrun, fun n x => Option.isSome_iff_exists.mpr ⟨f (n, x), hrun n x⟩⟩

/-- Realize any `ComputableInOWithOutput` function with a factored index/auxiliary-length time
bound as a concrete `Universal.Desc` satisfying `DescTimeBoundAt`. Works for arbitrary `T : ℕ → ℕ`
(such as `T n = n ^ λ`) and arbitrary space bound `s`. -/
theorem exists_desc_of_computableInO_factored {f : ℕ × List Bool → List Bool}
    {T : ℕ → ℕ} {deg : ℕ} {s : ℕ × List Bool → ℕ}
    (hf : ComputableInOWithOutput f encIndexedBits encBits
      (fun p => T p.1 * (p.2.length + 1) ^ deg) s) :
    ∃ (d : Universal.Desc) (c : ℕ),
      (∀ n x, Universal.runWord d (encIndexedBits (n, x))
          (c * (T n + 1) * (x.length + 1) ^ deg) = some (f (n, x))) ∧
      (∀ n, DescTimeBoundAt d n (c * (T n + 1)) deg) := by
  obtain ⟨c, hcomp, -⟩ := hf
  have hmono : ComputableInTimeAndSpace f encIndexedBits encBits
      (fun p => (c * (T p.1 + 1)) * (p.2.length + 1) ^ deg)
      (fun p => c * (s p + 1)) :=
    hcomp.mono (fun p => by
      have hpow : 1 ≤ (p.2.length + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith) (fun _ => le_rfl)
  obtain ⟨d, hrun, hbd⟩ :=
    exists_desc_of_computableInTimeAndSpace_factored (T := fun n => c * (T n + 1)) hmono
  exact ⟨d, c, hrun, hbd⟩

/-- Realize any `ComputableInPolyTime` function `ℕ × List Bool → List Bool` as a `Universal.Desc`
with explicit `DescTimeBoundAt` whose index factor grows polynomially in `(encNat n).length`. -/
theorem exists_desc_of_computableInPolyTime {f : ℕ × List Bool → List Bool}
    (hf : ComputableInPolyTime f encIndexedBits encBits) :
    ∃ (d : Universal.Desc) (c deg : ℕ),
      (∀ n x, Universal.runWord d (encIndexedBits (n, x))
          (c * (2 * (encNat n).length + 2) ^ deg * (x.length + 1) ^ deg) = some (f (n, x))) ∧
      (∀ n, DescTimeBoundAt d n (c * (2 * (encNat n).length + 2) ^ deg) deg) := by
  obtain ⟨c, deg, hts⟩ := computableInPolyTime_exists_timeAndSpace hf
  have hmono : ComputableInTimeAndSpace f encIndexedBits encBits
      (fun p => (c * (2 * (encNat p.1).length + 2) ^ deg) * (p.2.length + 1) ^ deg)
      (fun p => c * ((encIndexedBits p).length + 1) ^ deg) :=
    hts.mono (fun p => by
      have hlen : (encIndexedBits p).length + 1 ≤
          (2 * (encNat p.1).length + 2) * (p.2.length + 1) := by
        simp only [encIndexedBits, length_encProd, encBits_apply]
        nlinarith
      calc c * ((encIndexedBits p).length + 1) ^ deg
          ≤ c * ((2 * (encNat p.1).length + 2) * (p.2.length + 1)) ^ deg :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen deg)
        _ = c * (2 * (encNat p.1).length + 2) ^ deg * (p.2.length + 1) ^ deg := by
            rw [Nat.mul_pow, Nat.mul_assoc])
      (fun _ => le_rfl)
  obtain ⟨d, hrun, hbd⟩ := exists_desc_of_computableInTimeAndSpace_factored
    (T := fun n => c * (2 * (encNat n).length + 2) ^ deg) hmono
  exact ⟨d, c, deg, hrun, hbd⟩

private theorem length_encIndexedBits_succ_le (p : ℕ × List Bool) :
    (encIndexedBits p).length + 1 ≤ (2 * (encNat p.1).length + 2) * (p.2.length + 1) := by
  simp only [encIndexedBits, length_encProd, encBits_apply]
  nlinarith

/-- Any `ComputableInPolyTime` function on `encIndexedBits` admits a factored
`ComputableInOWithOutput` bound with explicit index factor `(2 * (encNat n).length + 2) ^ deg`. -/
theorem computableInPolyTime_to_factored {α : Type} {encA : α ↪ List Bool}
    {f : ℕ × List Bool → α} (hf : ComputableInPolyTime f encIndexedBits encA) :
    ∃ deg : ℕ,
      ComputableInOWithOutput f encIndexedBits encA
        (fun p => (2 * (encNat p.1).length + 2) ^ deg * (p.2.length + 1) ^ deg)
        (fun p => (2 * (encNat p.1).length + 2) ^ deg * (p.2.length + 1) ^ deg) := by
  obtain ⟨d, _, hd⟩ := hf.exists_degree
  refine ⟨d, hd.inO.mono_le (fun p => ?_) (fun p => ?_)⟩
  · rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (length_encIndexedBits_succ_le p) d
  · rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (length_encIndexedBits_succ_le p) d

/-- Any polynomial clock `n ↦ C * (T n + (encNat n).length + 1) ^ K` built from a binary-computable
index clock `T` is again computable in polynomial time on `encNat`. -/
theorem computableInPolyTime_polyClock {T : ℕ → ℕ}
    (hT : ComputableInPolyTime T encNat encNat) (C K : ℕ) :
    ComputableInPolyTime (fun n => C * (T n + (encNat n).length + 1) ^ K) encNat encNat := by
  have hbase : ComputableInPolyTime (fun n => T n + (encNat n).length + 1) encNat encNat := by
    polytime
  have hpow : ComputableInPolyTime (fun n => (T n + (encNat n).length + 1) ^ K) encNat encNat :=
    ComputableInPolyTime.binary_pow' hbase (ComputableInPolyTime.const K)
  polytime

private theorem polyClock_add_le {a b C₁ C₂ K₁ K₂ M : ℕ} (hM : 1 ≤ M)
    (ha : a ≤ C₁ * M ^ K₁) (hb : b ≤ C₂ * M ^ K₂) :
    a + b ≤ (C₁ + C₂) * M ^ max K₁ K₂ := by
  have h1 := ha.trans (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right hM (le_max_left K₁ K₂)))
  have h2 := hb.trans (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right hM (le_max_right K₁ K₂)))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

private theorem polyClock_succ_mul_le {a c C K M : ℕ} (hM : 1 ≤ M) (ha : a ≤ C * M ^ K) :
    c * (a + 1) ≤ c * (C + 1) * M ^ K := by
  have h1 : 1 ≤ M ^ K := Nat.one_le_pow K M hM
  have h2 : a + 1 ≤ (C + 1) * M ^ K := by nlinarith
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h2

/-- Pairing two factored `ComputableInOWithOutput` computations preserves factored bounds. -/
theorem computableInO_factored_pair {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : ℕ × List Bool → α} {g : ℕ × List Bool → β} {T₁ T₂ : ℕ → ℕ} {d₁ d₂ : ℕ}
    (hf : ComputableInOWithOutput f encIndexedBits encA
      (fun p => T₁ p.1 * (p.2.length + 1) ^ d₁)
      (fun p => T₁ p.1 * (p.2.length + 1) ^ d₁))
    (hg : ComputableInOWithOutput g encIndexedBits encB
      (fun p => T₂ p.1 * (p.2.length + 1) ^ d₂)
      (fun p => T₂ p.1 * (p.2.length + 1) ^ d₂)) :
    ComputableInOWithOutput (fun p => (f p, g p)) encIndexedBits (encProd encA encB)
      (fun p => (T₁ p.1 + T₂ p.1) * (p.2.length + 1) ^ max d₁ d₂)
      (fun p => (T₁ p.1 + T₂ p.1) * (p.2.length + 1) ^ max d₁ d₂) := by
  have hle : ∀ p : ℕ × List Bool,
      T₁ p.1 * (p.2.length + 1) ^ d₁ + T₂ p.1 * (p.2.length + 1) ^ d₂ ≤
        (T₁ p.1 + T₂ p.1) * (p.2.length + 1) ^ max d₁ d₂ := by
    intro p
    have hX : 1 ≤ p.2.length + 1 := Nat.succ_pos _
    have h1 := Nat.mul_le_mul_left (T₁ p.1) (Nat.pow_le_pow_right hX (le_max_left d₁ d₂))
    have h2 := Nat.mul_le_mul_left (T₂ p.1) (Nat.pow_le_pow_right hX (le_max_right d₁ d₂))
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  exact (hf.prod hg).mono_le hle hle

private theorem factored_pow_deg_bound {A K X d e : ℕ} (hA : A ≤ K * X ^ d) :
    A ^ e ≤ K ^ e * X ^ (d * e) := by
  calc A ^ e ≤ (K * X ^ d) ^ e := Nat.pow_le_pow_left hA e
    _ = K ^ e * (X ^ d) ^ e := Nat.mul_pow _ _ e
    _ = K ^ e * X ^ (d * e) := by rw [← Nat.pow_mul]

private theorem factored_tri_pow_le {A C K X d e M : ℕ} (hA : A ≤ C * M ^ K * X ^ d) :
    A ^ e ≤ C ^ e * M ^ (K * e) * X ^ (d * e) := by
  calc A ^ e ≤ (C * M ^ K * X ^ d) ^ e := Nat.pow_le_pow_left hA e
    _ = C ^ e * (M ^ K) ^ e * (X ^ d) ^ e := by rw [Nat.mul_pow, Nat.mul_pow]
    _ = C ^ e * M ^ (K * e) * X ^ (d * e) := by rw [← Nat.pow_mul, ← Nat.pow_mul]

private theorem factored_tri_add_le {a b C₁ C₂ K₁ K₂ d₁ d₂ M X : ℕ} (hM : 1 ≤ M) (hX : 1 ≤ X)
    (ha : a ≤ C₁ * M ^ K₁ * X ^ d₁) (hb : b ≤ C₂ * M ^ K₂ * X ^ d₂) :
    a + b ≤ (C₁ + C₂) * M ^ max K₁ K₂ * X ^ max d₁ d₂ := by
  have h1 := ha.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right hM (le_max_left K₁ K₂)))
    (Nat.pow_le_pow_right hX (le_max_left d₁ d₂)))
  have h2 := hb.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right hM (le_max_right K₁ K₂)))
    (Nat.pow_le_pow_right hX (le_max_right d₁ d₂)))
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

private theorem factored_tri_mul_le {a b C₁ C₂ K₁ K₂ d₁ d₂ M X : ℕ}
    (ha : a ≤ C₁ * M ^ K₁ * X ^ d₁) (hb : b ≤ C₂ * M ^ K₂ * X ^ d₂) :
    a * b ≤ (C₁ * C₂) * M ^ (K₁ + K₂) * X ^ (d₁ + d₂) := by
  calc a * b ≤ (C₁ * M ^ K₁ * X ^ d₁) * (C₂ * M ^ K₂ * X ^ d₂) := Nat.mul_le_mul ha hb
    _ = (C₁ * C₂) * M ^ (K₁ + K₂) * X ^ (d₁ + d₂) := by
        rw [Nat.pow_add, Nat.pow_add]
        ring

private theorem length_encIndexedBits_le_tri {p : ℕ × List Bool} {M : ℕ}
    (hL : (encNat p.1).length + 1 ≤ M) :
    (encIndexedBits p).length ≤ 2 * M ^ 1 * (p.2.length + 1) ^ 1 := by
  have h := length_encIndexedBits_succ_le p
  have hB : 2 * (encNat p.1).length + 2 ≤ 2 * M := by omega
  have h2 := Nat.mul_le_mul_right (p.2.length + 1) hB
  rw [pow_one, pow_one]
  omega

/-- Post-composing a factored `ComputableInOWithOutput` computation `f` with a
`ComputableInPolyTime` function `g (p, f p)` preserves factored bounds with an explicit polynomial
index clock in `T n + (encNat n).length + 1`. -/
theorem computableInO_factored_comp_polyTime {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : ℕ × List Bool → α} {g : (ℕ × List Bool) × α → β}
    {T : ℕ → ℕ} {deg : ℕ}
    (hf : ComputableInOWithOutput f encIndexedBits encA
      (fun p => T p.1 * (p.2.length + 1) ^ deg)
      (fun p => T p.1 * (p.2.length + 1) ^ deg))
    (hg : ComputableInPolyTime g (encProd encIndexedBits encA) encB) :
    ∃ (C K deg' : ℕ),
      ComputableInOWithOutput (fun p => g (p, f p)) encIndexedBits encB
        (fun p => C * (T p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg')
        (fun p => C * (T p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg') := by
  obtain ⟨dg, _, hdg⟩ := hg.exists_degree
  obtain ⟨c_f, hc_f⟩ := hf.length_le
  have hcomp := hdg.inO.comp ((ComputableInOWithOutput.id' (encMid := encIndexedBits)).prod hf)
  let d0 : ℕ := max 1 deg
  refine ⟨3 + (c_f + 7) ^ dg, max 1 dg, max d0 (d0 * dg), ?_⟩
  have hbound : ∀ p : ℕ × List Bool,
      (encIndexedBits p).length + T p.1 * (p.2.length + 1) ^ deg +
        ((encProd encIndexedBits encA (p, f p)).length + 1) ^ dg ≤
        (3 + (c_f + 7) ^ dg) * (T p.1 + (encNat p.1).length + 1) ^ max 1 dg *
          (p.2.length + 1) ^ max d0 (d0 * dg) := by
    intro p
    set X := p.2.length + 1
    set B := 2 * (encNat p.1).length + 2
    set M := T p.1 + (encNat p.1).length + 1
    have hX : 1 ≤ X := Nat.succ_pos _
    have hM : 1 ≤ M := Nat.succ_pos _
    have h1X : 1 ≤ X ^ d0 := Nat.one_le_pow _ _ hX
    have hX1 : X ≤ X ^ d0 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hX (le_max_left 1 deg)
    have hXd : X ^ deg ≤ X ^ d0 := Nat.pow_le_pow_right hX (le_max_right 1 deg)
    have hAB : (encIndexedBits p).length + T p.1 * X ^ deg ≤ 3 * M ^ 1 * X ^ d0 := by
      have hA := length_encIndexedBits_le_tri (p := p) (M := M) (by omega)
      have hB : T p.1 * X ^ deg ≤ 1 * M ^ 1 * X ^ deg := by
        rw [one_mul, pow_one]
        exact Nat.mul_le_mul_right _ (by omega)
      simpa only [max_self] using factored_tri_add_le hM hX hA hB
    have hprod_len : (encProd encIndexedBits encA (p, f p)).length + 1 ≤
        (c_f + 7) * M ^ 1 * X ^ d0 := by
      have hf_len : (encA (f p)).length ≤ c_f * (T p.1 * X ^ deg + 1) := hc_f p
      have hlen : (encIndexedBits p).length + 1 ≤ B * X := length_encIndexedBits_succ_le p
      rw [length_encProd, pow_one]
      have hBX : B * X ≤ B * X ^ d0 := Nat.mul_le_mul_left B hX1
      have hTX : c_f * (T p.1 * X ^ deg) ≤ c_f * T p.1 * X ^ d0 := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left (c_f * T p.1) hXd
      have hcoef : 2 * B + c_f * T p.1 + c_f + 3 ≤ (c_f + 7) * M := by
        dsimp only [B, M]
        nlinarith
      exact (by nlinarith : _ ≤ (2 * B + c_f * T p.1 + c_f + 3) * X ^ d0).trans
        (Nat.mul_le_mul_right _ hcoef)
    have hpow_g := factored_tri_pow_le (e := dg) hprod_len
    rw [one_mul] at hpow_g
    exact factored_tri_add_le hM hX hAB hpow_g
  exact hcomp.mono_le hbound hbound

private theorem computableInPolyTime_rawClock {T : ℕ → ℕ}
    (hT : ComputableInPolyTime T encNat encNat) (deg : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => T p.1 * (p.2.length + 1) ^ deg)
      encIndexedBits encNat := by
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length + 1)
      encIndexedBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  polytime

private theorem computableInPolyTime_decodeRunWordOut :
    ComputableInPolyTime
      (fun r : List ℕ × Bool => if r.2 then some (r.1.map (· != 0)) else none)
      Universal.eOut (encSilentOption encBits) := by
  polytime

private theorem factored_raw_base_bound {d : Universal.Desc} {idx T : ℕ → ℕ}
    {deg d_in e_in c_in : ℕ}
    (hc_in : ∀ p : ℕ × List Bool,
      (Universal.eIn (d, (encIndexedBits (idx p.1, p.2)).map Universal.eBit,
        T p.1 * (p.2.length + 1) ^ deg)).length ≤ c_in * ((encIndexedBits p).length + 1) ^ e_in)
    (p : ℕ × List Bool) :
    let M := T p.1 + (encNat p.1).length + 1
    let sim := (d, (encIndexedBits (idx p.1, p.2)).map Universal.eBit,
      T p.1 * (p.2.length + 1) ^ deg)
    ((encIndexedBits p).length + 1) ^ d_in +
      ((Universal.eIn sim).length + 1) ^ 4 * (sim.2.2 + 1) ^ 2 ≤
      (2 ^ d_in + (c_in * 2 ^ e_in + 1) ^ 4) * M ^ max d_in (4 * e_in + 2) *
        (p.2.length + 1) ^ max d_in (4 * e_in + 2 * deg) := by
  intro M sim
  set X := p.2.length + 1
  have hpow (k : ℕ) : ((encIndexedBits p).length + 1) ^ k ≤ 2 ^ k * M ^ k * X ^ k := by
    have h : (encIndexedBits p).length + 1 ≤ 2 * M ^ 1 * X ^ 1 := by
      simpa only [pow_one] using (length_encIndexedBits_succ_le p).trans
        (Nat.mul_le_mul_right X (by omega : _ ≤ 2 * M))
    simpa only [one_mul] using factored_tri_pow_le (e := k) h
  have hIn : (Universal.eIn sim).length + 1 ≤ (c_in * 2 ^ e_in + 1) * M ^ e_in * X ^ e_in := by
    have hle := (hc_in p).trans (Nat.mul_le_mul_left c_in (hpow e_in))
    nlinarith [Nat.mul_pos (Nat.one_le_pow e_in M (Nat.succ_pos _))
      (Nat.one_le_pow e_in X (Nat.succ_pos _))]
  have hclk : sim.2.2 + 1 ≤ 1 * M ^ 1 * X ^ deg := by
    simpa only [one_mul, pow_one] using show T p.1 * X ^ deg + 1 ≤ M * X ^ deg by
      nlinarith [Nat.one_le_pow deg X (Nat.succ_pos _),
        Nat.mul_le_mul_right (X ^ deg) (by omega : T p.1 + 1 ≤ M)]
  exact factored_tri_add_le (Nat.succ_pos _) (Nat.succ_pos _) (hpow d_in) (by
    simpa only [mul_one, one_pow, one_mul, Nat.mul_comm e_in 4, Nat.mul_comm deg 2] using
      factored_tri_mul_le (factored_tri_pow_le (e := 4) hIn) (factored_tri_pow_le (e := 2) hclk))

/-- **Universal simulation degree closure (raw inputs with index remapping):** simulating a fixed
description `d` via `Universal.runWord` on `(idx n, x)` with binary-computable clock
`T n * (x.length + 1) ^ deg` admits factored `ComputableInOWithOutput` bounds with an explicit
polynomial index clock in `T n + (encNat n).length + 1`. -/
theorem computableInO_runWord_raw (d : Universal.Desc) (deg : ℕ) {idx T : ℕ → ℕ}
    (hidx : ComputableInPolyTime idx encNat encNat)
    (hT : ComputableInPolyTime T encNat encNat) :
    ∃ (C K deg_out : ℕ),
      ComputableInOWithOutput
        (fun p : ℕ × List Bool =>
          Universal.runWord d (encIndexedBits (idx p.1, p.2)) (T p.1 * (p.2.length + 1) ^ deg))
        encIndexedBits (encSilentOption encBits)
        (fun p => C * (T p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg_out)
        (fun p => C * (T p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg_out) := by
  let simIn : ℕ × List Bool → Universal.Desc × List ℕ × ℕ := fun p =>
    (d, (encIndexedBits (idx p.1, p.2)).map Universal.eBit, T p.1 * (p.2.length + 1) ^ deg)
  have hsimIn : ComputableInPolyTime simIn encIndexedBits Universal.eIn := by
    have hclk := computableInPolyTime_rawClock hT deg
    have hbits : ComputableInPolyTime
        (fun p : ℕ × List Bool => (encIndexedBits (idx p.1, p.2)).map Universal.eBit)
        encIndexedBits (encList encUnary) :=
      Universal.computableInPolyTime_map_eBit.comp
        (ComputableInPolyTime.encoding_comp (by polytime))
    polytime
  obtain ⟨d_in, e_in, hdeg_in⟩ := hsimIn.exists_degree
  obtain ⟨d_dec, _, hdeg_dec⟩ := computableInPolyTime_decodeRunWordOut.exists_degree
  obtain ⟨c_in, hc_in⟩ := hdeg_in.2
  obtain ⟨c_out, hc_out⟩ := Universal.computableInO_universal_polynomialBound.length_le
  have hcomp := hdeg_dec.inO.comp
    (Universal.computableInO_universal_polynomialBound.comp hdeg_in.inO)
  let baseDeg : ℕ := max d_in (4 * e_in + 2 * deg)
  let C₀ : ℕ := 2 ^ d_in + (c_in * 2 ^ e_in + 1) ^ 4
  let K₀ : ℕ := max d_in (4 * e_in + 2)
  let deg_out : ℕ := max baseDeg (baseDeg * d_dec)
  let C : ℕ := C₀ + (c_out * (C₀ + 1) + 1) ^ d_dec
  let K : ℕ := max K₀ (K₀ * d_dec)
  refine ⟨C, K, deg_out, ?_⟩
  have hsq : ∀ p : ℕ × List Bool,
      ((Universal.eIn (simIn p)).length + 1) ^ 2 * ((simIn p).2.2 + 1) ≤
        ((Universal.eIn (simIn p)).length + 1) ^ 4 * ((simIn p).2.2 + 1) ^ 2 := fun p =>
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      (Nat.le_self_pow (by omega) _)
  have hstep : ∀ p : ℕ × List Bool,
      ((encIndexedBits p).length + 1) ^ d_in +
        ((Universal.eIn (simIn p)).length + 1) ^ 4 * ((simIn p).2.2 + 1) ^ 2 +
        ((Universal.eOut ((Universal.universal ∘ simIn) p)).length + 1) ^ d_dec ≤
        C * (T p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg_out := by
    intro p
    set X := p.2.length + 1
    set M := T p.1 + (encNat p.1).length + 1
    have hX : 1 ≤ X := Nat.succ_pos _
    have hM : 1 ≤ M := Nat.succ_pos _
    have hbase := factored_raw_base_bound (d_in := d_in) hc_in p
    have hout1 : (Universal.eOut (Universal.universal (simIn p))).length + 1 ≤
        (c_out * (C₀ + 1) + 1) * M ^ K₀ * X ^ baseDeg := by
      have hS : ((Universal.eIn (simIn p)).length + 1) ^ 2 * ((simIn p).2.2 + 1) + 1 ≤
          (C₀ * M ^ K₀ + 1) * X ^ baseDeg := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add ((hsq p).trans ((Nat.le_add_left _ _).trans hbase))
          (Nat.one_le_pow baseDeg X hX)
      have hC1 : c_out * (C₀ * M ^ K₀ + 1) + 1 ≤ (c_out * (C₀ + 1) + 1) * M ^ K₀ := by
        have := polyClock_succ_mul_le (c := c_out) hM (le_refl (C₀ * M ^ K₀))
        have := Nat.one_le_pow K₀ M hM
        nlinarith
      have h1 := (hc_out (simIn p)).trans (Nat.mul_le_mul_left c_out hS)
      nlinarith [Nat.one_le_pow baseDeg X hX]
    exact factored_tri_add_le hM hX hbase (factored_tri_pow_le (e := d_dec) hout1)
  exact (hcomp.mono 2 (fun p => (hstep p).trans (by omega)) fun p =>
    (Nat.add_le_add_right (Nat.add_le_add_left (hsq p) _) _).trans
      ((hstep p).trans (by omega))).of_enc_eq (fun _ => rfl)

/-- **Chained universal simulation closure:** simulating `d` on a sub-query `q (n, x)` that is
itself factored-`ComputableInOWithOutput` (e.g., depending on an earlier `dimension` query)
preserves factored `ComputableInOWithOutput` bounds with an explicit polynomial index clock in
`T n + Tq n + (encNat n).length + 1`. -/
theorem computableInO_runWord_of_factored (d : Universal.Desc) (deg : ℕ) {idx T Tq : ℕ → ℕ}
    {dq : ℕ} {q : ℕ × List Bool → List Bool}
    (hidx : ComputableInPolyTime idx encNat encNat)
    (hT : ComputableInPolyTime T encNat encNat)
    (hq : ComputableInOWithOutput q encIndexedBits encBits
      (fun p => Tq p.1 * (p.2.length + 1) ^ dq)
      (fun p => Tq p.1 * (p.2.length + 1) ^ dq)) :
    ∃ (C K deg_out : ℕ),
      ComputableInOWithOutput
        (fun p : ℕ × List Bool =>
          Universal.runWord d (encIndexedBits (idx p.1, q p)) (T p.1 * ((q p).length + 1) ^ deg))
        encIndexedBits (encSilentOption encBits)
        (fun p =>
          C * (T p.1 + Tq p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg_out)
        (fun p =>
          C * (T p.1 + Tq p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg_out) := by
  obtain ⟨C_raw, K_raw, deg_raw, hraw⟩ := computableInO_runWord_raw d deg hidx hT
  obtain ⟨c_q, hc_q⟩ := hq.length_le
  have hfst : ComputableInOWithOutput (fun p : ℕ × List Bool => p.1) encIndexedBits encNat
      (fun p => (encIndexedBits p).length) (fun p => (encIndexedBits p).length) :=
    ComputableInOWithOutput.fst' (ComputableInOWithOutput.id' (encMid := encIndexedBits))
  have hcomp := hraw.comp (hfst.prod hq)
  refine ⟨3 + C_raw * (c_q + 1) ^ deg_raw, max 1 (K_raw + deg_raw),
    max (max 1 dq) (dq * deg_raw), ?_⟩
  have hbound : ∀ p : ℕ × List Bool,
      (encIndexedBits p).length + Tq p.1 * (p.2.length + 1) ^ dq +
        C_raw * (T p.1 + (encNat p.1).length + 1) ^ K_raw * ((q p).length + 1) ^ deg_raw ≤
        (3 + C_raw * (c_q + 1) ^ deg_raw) * (T p.1 + Tq p.1 + (encNat p.1).length + 1) ^
          max 1 (K_raw + deg_raw) * (p.2.length + 1) ^ max (max 1 dq) (dq * deg_raw) := by
    intro p
    set X := p.2.length + 1
    set M := T p.1 + Tq p.1 + (encNat p.1).length + 1
    have hX : 1 ≤ X := Nat.succ_pos _
    have hM : 1 ≤ M := Nat.succ_pos _
    have hAB : (encIndexedBits p).length + Tq p.1 * X ^ dq ≤ 3 * M ^ 1 * X ^ max 1 dq := by
      have hA := length_encIndexedBits_le_tri (p := p) (M := M) (by omega)
      have hB : Tq p.1 * X ^ dq ≤ 1 * M ^ 1 * X ^ dq := by
        rw [one_mul, pow_one]
        exact Nat.mul_le_mul_right _ (by omega)
      simpa only [max_self] using factored_tri_add_le hM hX hA hB
    have hqlen : (q p).length + 1 ≤ (c_q + 1) * M ^ 1 * X ^ dq := by
      have h0 : (q p).length ≤ c_q * (Tq p.1 * X ^ dq + 1) := hc_q p
      have h1X : 1 ≤ X ^ dq := Nat.one_le_pow _ _ hX
      have hcq : c_q * Tq p.1 + c_q + 1 ≤ (c_q + 1) * M := by
        dsimp only [M]
        nlinarith
      rw [pow_one]
      exact (by nlinarith : (q p).length + 1 ≤ (c_q * Tq p.1 + c_q + 1) * X ^ dq).trans
        (Nat.mul_le_mul_right _ hcq)
    have hC : C_raw * (T p.1 + (encNat p.1).length + 1) ^ K_raw * ((q p).length + 1) ^ deg_raw ≤
        C_raw * (c_q + 1) ^ deg_raw * M ^ (K_raw + deg_raw) * X ^ (dq * deg_raw) := by
      have hTr : C_raw * (T p.1 + (encNat p.1).length + 1) ^ K_raw ≤ C_raw * M ^ K_raw * X ^ 0 := by
        simpa only [pow_zero, mul_one] using
          Nat.mul_le_mul_left C_raw (Nat.pow_le_pow_left (by omega) K_raw)
      have hpow_q := factored_tri_pow_le (e := deg_raw) hqlen
      rw [one_mul] at hpow_q
      simpa only [Nat.zero_add] using factored_tri_mul_le hTr hpow_q
    exact factored_tri_add_le hM hX hAB hC
  have hfun : (fun p : ℕ × List Bool =>
      Universal.runWord d (encIndexedBits (idx p.1, q p)) (T p.1 * ((q p).length + 1) ^ deg)) =
      (fun p : ℕ × List Bool =>
        Universal.runWord d (encIndexedBits (idx p.1, p.2)) (T p.1 * (p.2.length + 1) ^ deg)) ∘
        (fun a : ℕ × List Bool => (a.1, q a)) := funext fun _ => rfl
  rw [hfun]
  exact hcomp.mono_le hbound hbound

/-- **Universal simulation degree closure:** simulating a fixed description `d` via
`Universal.runWord` on a polynomial-time sub-query `q (n, x)` with a binary-computable index
clock `T n * ((q (n, x)).length + 1) ^ deg` admits factored `ComputableInOWithOutput` bounds with
an explicit polynomial index clock in `T n + (encNat n).length + 1`.

This is the foundational machine-composition lemma used by CL sampler combinators and verifier
compilers (`Introspect`, `AnswerReduce`, `Repeat`) when `T n` grows polynomially in `n`. -/
theorem computableInO_runWord_of_clock (d : Universal.Desc) {T : ℕ → ℕ}
    {q : ℕ × List Bool → List Bool} (deg : ℕ)
    (hT : ComputableInPolyTime T encNat encNat)
    (hq : ComputableInPolyTime q encIndexedBits encBits) :
    ∃ (C K deg_out : ℕ),
      ComputableInOWithOutput
        (fun p : ℕ × List Bool =>
          Universal.runWord d (encIndexedBits (p.1, q p)) (T p.1 * ((q p).length + 1) ^ deg))
        encIndexedBits (encSilentOption encBits)
        (fun p => C * (T p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg_out)
        (fun p => C * (T p.1 + (encNat p.1).length + 1) ^ K * (p.2.length + 1) ^ deg_out) := by
  obtain ⟨dq, hqf⟩ := computableInPolyTime_to_factored hq
  obtain ⟨C₀, K₀, deg_out, hr⟩ := computableInO_runWord_of_factored (idx := fun n => n)
    (Tq := fun n => (2 * (encNat n).length + 2) ^ dq) d deg
    (ComputableInPolyTime.of_eq fun _ => rfl) hT hqf
  have hle : ∀ p : ℕ × List Bool,
      C₀ * (T p.1 + (2 * (encNat p.1).length + 2) ^ dq + (encNat p.1).length + 1) ^ K₀ *
          (p.2.length + 1) ^ deg_out ≤
        C₀ * (1 + 2 ^ dq) ^ K₀ * (T p.1 + (encNat p.1).length + 1) ^ (max 1 dq * K₀) *
          (p.2.length + 1) ^ deg_out := by
    intro p
    set M := T p.1 + (encNat p.1).length + 1
    have hM : 1 ≤ M := Nat.succ_pos _
    have hB : (2 * (encNat p.1).length + 2) ^ dq ≤ 2 ^ dq * M ^ dq := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) dq
    have hbase : T p.1 + (2 * (encNat p.1).length + 2) ^ dq + (encNat p.1).length + 1 ≤
        (1 + 2 ^ dq) * M ^ max 1 dq := by
      have h1 : M ≤ 1 * M ^ 1 := by simp
      have hsum := polyClock_add_le hM h1 hB
      have heq : T p.1 + (2 * (encNat p.1).length + 2) ^ dq + (encNat p.1).length + 1 =
          M + (2 * (encNat p.1).length + 2) ^ dq := by omega
      rwa [heq]
    have hpow : (T p.1 + (2 * (encNat p.1).length + 2) ^ dq + (encNat p.1).length + 1) ^ K₀ ≤
        (1 + 2 ^ dq) ^ K₀ * M ^ (max 1 dq * K₀) :=
      factored_pow_deg_bound hbase
    refine Nat.mul_le_mul_right _ ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C₀ hpow
  exact ⟨C₀ * (1 + 2 ^ dq) ^ K₀, max 1 dq * K₀, deg_out, hr.mono_le hle hle⟩

/-! ## Conditionally linear samplers (`CLSampler`) and the 9-level freeze -/

/-- The frozen number of CL levels across the `MIP* = RE` compression pipeline: 7 base levels
plus 2 extra levels for independent anchoring masks supporting BVY17 anchored parallel
repetition. -/
abbrev clLevels : ℕ := 9

/-- An `ℓ`-level **conditionally linear sampler** over `ZMod 2` backed by a native
`Turing.MultiTapeTM.Universal.Desc` ([JNVWY2020, §5.2, Definition 5.10][JNVWY2020]).

At every game index `n`, `desc` presents a pair of exact `ℓ`-level CL presentations on
`(ZMod 2)^{dim n}` via the 4-query interface (`dimension`, `marginal`, `linear`, `factor`) and
halts on every raw input `encIndexedBits (n, x)` (well-formed or malformed). -/
structure CLSampler (ℓ : ℕ) where
  /-- Native `MultiTapeTM` universal description answering sampler queries. -/
  desc : Universal.Desc
  /-- Seed and question bit-length `s(n)` at game index `n`. -/
  dim : ℕ → ℕ
  /-- The two `ℓ`-level CL presentations `(L^A_n, L^B_n)` on `(ZMod 2)^{dim n}`. -/
  funOf : (n : ℕ) → Player → CLFun (ZMod 2) (Fin (dim n)) ℓ
  /-- Stage factor subspaces partition `Fin (dim n)` at every index `n` and player `w`. -/
  exact : ∀ n w, (funOf n w).ExactlyOn Finset.univ
  /-- `(n, dimension)` halts with `encNat (dim n)`. -/
  runs_dimension : ∀ n,
    ∃ t, Universal.runWord desc (encIndexedCLQuery (n, .dimension)) t = some (encNat (dim n))
  /-- `(n, marginal w j z)` halts with `L^w_{≤ j}(z)` for `1 ≤ j ≤ ℓ` and `z.length = dim n`. -/
  runs_marginal : ∀ n w j z, 1 ≤ j → j ≤ ℓ → z.length = dim n →
    ∃ t, Universal.runWord desc (encIndexedCLQuery (n, .marginal w j z)) t =
      some (vecToBits (((funOf n w).truncate j).eval (bitsToVec (dim n) z)))
  /-- `(n, linear w j u y)` halts with `L^w_{j, u}(y)` for `1 ≤ j ≤ ℓ`, `u` in the image of
  `L^w_{< j}`, and `y.length = dim n`. -/
  runs_linear : ∀ n w j u y, 1 ≤ j → j ≤ ℓ →
    (∃ x, u = vecToBits (((funOf n w).truncate (j - 1)).eval x)) →
    y.length = dim n →
    ∃ t, Universal.runWord desc (encIndexedCLQuery (n, .linear w j u y)) t =
      some (vecToBits ((funOf n w).mapOfPrefix (j - 1)
        (bitsToVec (dim n) u) (bitsToVec (dim n) y)))
  /-- `(n, factor w j u)` halts with the indicator of `V^w_{j, u}` for `1 ≤ j ≤ ℓ` and `u` in
  the image of `L^w_{< j}`. -/
  runs_factor : ∀ n w j u, 1 ≤ j → j ≤ ℓ →
    (∃ x, u = vecToBits (((funOf n w).truncate (j - 1)).eval x)) →
    ∃ t, Universal.runWord desc (encIndexedCLQuery (n, .factor w j u)) t =
      some (indicatorBits ((funOf n w).factorOfPrefix (j - 1) (bitsToVec (dim n) u)))
  /-- `desc` halts on every raw input `encIndexedBits (n, x)` (well-formed or malformed). -/
  halts : ∀ n (x : List Bool),
    ∃ t, (Universal.runWord desc (encIndexedBits (n, x)) t).isSome = true

namespace CLSampler

variable {ℓ : ℕ} (S : CLSampler ℓ)

/-- Degree-tracked step bound for sampler `S` at game index `n`.

Note that `runs_dimension` outputs `dim n` in binary (`encNat (dim n)`), so `TimeBoundAt n T deg`
bounds `(encNat (S.dim n)).length` rather than `S.dim n` directly; downstream normal-form
verifiers carry an explicit dimension bound `S.dim n ≤ T n` where needed. -/
@[expose] def TimeBoundAt (n T deg : ℕ) : Prop :=
  DescTimeBoundAt S.desc n T deg

/-- Global degree-tracked step bound for sampler `S` across all game indices `n`. -/
@[expose] def TimeBound (T : ℕ → ℕ) (deg : ℕ) : Prop :=
  ∀ n, S.TimeBoundAt n (T n) deg

/-- `CLSampler.TimeBound` is monotone in the index clock and degree. -/
theorem TimeBound.mono {S : CLSampler ℓ} {T T' : ℕ → ℕ} {deg deg' : ℕ}
    (h : S.TimeBound T deg) (hT : ∀ n, T n ≤ T' n) (hdeg : deg ≤ deg') :
    S.TimeBound T' deg' :=
  fun n => (h n).mono (hT n) hdeg

/-- Encoded description length `|S|` in `Universal.eDesc`. -/
@[expose] def descLen : ℕ :=
  Universal.descLen S.desc

/-- Under `S.TimeBoundAt n T deg`, the clocked `dimension` query returns `encNat (S.dim n)`. -/
theorem runWord_dimension_of_timeBoundAt {n T deg : ℕ} (hT : S.TimeBoundAt n T deg) :
    Universal.runWord S.desc (encIndexedCLQuery (n, .dimension))
      (T * ((encCLQuery .dimension).length + 1) ^ deg) = some (encNat (S.dim n)) :=
  hT.runWord_eq_of_exists (S.runs_dimension n)

/-- Under `S.TimeBoundAt n T deg`, a valid clocked `marginal` query returns `L^w_{≤ j}(z)`. -/
theorem runWord_marginal_of_timeBoundAt {n T deg : ℕ} (hT : S.TimeBoundAt n T deg)
    (w : Player) {j : ℕ} {z : List Bool} (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ) (hz : z.length = S.dim n) :
    Universal.runWord S.desc (encIndexedCLQuery (n, .marginal w j z))
      (T * ((encCLQuery (.marginal w j z)).length + 1) ^ deg) =
      some (vecToBits (((S.funOf n w).truncate j).eval (bitsToVec (S.dim n) z))) :=
  hT.runWord_eq_of_exists (S.runs_marginal n w j z hj1 hj2 hz)

/-- Under `S.TimeBoundAt n T deg`, a valid clocked `linear` query returns `L^w_{j, u}(y)`. -/
theorem runWord_linear_of_timeBoundAt {n T deg : ℕ} (hT : S.TimeBoundAt n T deg)
    (w : Player) {j : ℕ} {u y : List Bool} (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ)
    (hu : ∃ x, u = vecToBits (((S.funOf n w).truncate (j - 1)).eval x))
    (hy : y.length = S.dim n) :
    Universal.runWord S.desc (encIndexedCLQuery (n, .linear w j u y))
      (T * ((encCLQuery (.linear w j u y)).length + 1) ^ deg) =
      some (vecToBits ((S.funOf n w).mapOfPrefix (j - 1)
        (bitsToVec (S.dim n) u) (bitsToVec (S.dim n) y))) :=
  hT.runWord_eq_of_exists (S.runs_linear n w j u y hj1 hj2 hu hy)

/-- Under `S.TimeBoundAt n T deg`, a valid clocked `factor` query returns the indicator of
`V^w_{j, u}`. -/
theorem runWord_factor_of_timeBoundAt {n T deg : ℕ} (hT : S.TimeBoundAt n T deg)
    (w : Player) {j : ℕ} {u : List Bool} (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ)
    (hu : ∃ x, u = vecToBits (((S.funOf n w).truncate (j - 1)).eval x)) :
    Universal.runWord S.desc (encIndexedCLQuery (n, .factor w j u))
      (T * ((encCLQuery (.factor w j u)).length + 1) ^ deg) =
      some (indicatorBits ((S.funOf n w).factorOfPrefix (j - 1) (bitsToVec (S.dim n) u))) :=
  hT.runWord_eq_of_exists (S.runs_factor n w j u hj1 hj2 hu)

end CLSampler

/-! ## Conditionally linear question distributions (`PMF`) -/

/-- The conditionally linear joint distribution `(f x, g x)` for `x` uniform on `Fin s → ZMod 2`
([JNVWY2020, §4.1][JNVWY2020]). -/
@[expose] noncomputable def clDist {s : ℕ} (f g : (Fin s → ZMod 2) → (Fin s → ZMod 2)) :
    PMF ((Fin s → ZMod 2) × (Fin s → ZMod 2)) :=
  (PMF.uniformOfFintype (Fin s → ZMod 2)).map fun x => (f x, g x)

/-- Exact mass of `(a, b)` under `clDist f g`: fiber cardinality divided by `2 ^ s`. -/
theorem clDist_apply {s : ℕ} (f g : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (a b : Fin s → ZMod 2) :
    clDist f g (a, b) =
      ((Finset.univ.filter fun x => f x = a ∧ g x = b).card : ENNReal) / (2 ^ s : ENNReal) := by
  classical
  rw [clDist, PMF.map_apply, tsum_fintype]
  have hcard : (Fintype.card (Fin s → ZMod 2) : ENNReal) = (2 ^ s : ENNReal) := by
    simp [Fintype.card_pi, ZMod.card]
  simp only [PMF.uniformOfFintype_apply, hcard, Prod.mk.injEq, eq_comm (a := a),
    eq_comm (a := b)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Support characterization of `clDist f g`: `(a, b)` is in the support iff `(a, b) = (f x, g x)`
for some `x`. -/
theorem mem_support_clDist_iff {s : ℕ} (f g : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    {a b : Fin s → ZMod 2} :
    (a, b) ∈ (clDist f g).support ↔ ∃ x, f x = a ∧ g x = b := by
  simp [clDist, Prod.ext_iff]

namespace CLSampler

variable {ℓ : ℕ} (S : CLSampler ℓ)

/-- The question distribution of `S` at index `n` over `(Fin (S.dim n) → ZMod 2)^2`. -/
@[expose] noncomputable def questionDist (n : ℕ) :
    PMF ((Fin (S.dim n) → ZMod 2) × (Fin (S.dim n) → ZMod 2)) :=
  clDist (S.funOf n .alice).eval (S.funOf n .bob).eval

/-- The bitstring question distribution of `S` at index `n` over `List Bool × List Bool`, matching
the question space of `Cslib.Complexity.GameVerifier.game`. -/
@[expose] noncomputable def questionBitDist (n : ℕ) : PMF (List Bool × List Bool) :=
  (S.questionDist n).map fun q => (vecToBits q.1, vecToBits q.2)

/-- `questionBitDist` equals sampling a uniform `Fin (S.dim n) → Bool` seed and applying the two
CL functions through `toZModSpace` and `vecToBits`. -/
theorem questionBitDist_eq_map_uniformBool (n : ℕ) :
    S.questionBitDist n =
      (PMF.uniformOfFintype (Fin (S.dim n) → Bool)).map fun r =>
        (vecToBits ((S.funOf n .alice).eval (toZModSpace (Fin (S.dim n)) r)),
          vecToBits ((S.funOf n .bob).eval (toZModSpace (Fin (S.dim n)) r))) := by
  simp only [questionBitDist, questionDist, clDist]
  relabel_uniform (toZModSpace (Fin (S.dim n))).toEquiv

/-- Every question pair in the support of `S.questionBitDist n` has both strings of length
`S.dim n`. -/
theorem mem_support_questionBitDist_length {n : ℕ} {x y : List Bool}
    (h : (x, y) ∈ (S.questionBitDist n).support) :
    x.length = S.dim n ∧ y.length = S.dim n := by
  rw [questionBitDist, PMF.mem_support_map_iff] at h
  obtain ⟨⟨a, b⟩, -, hxy⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  exact ⟨length_vecToBits a, length_vecToBits b⟩

/-! ## Concrete non-trivial `MultiTapeTM`-backed `CLSampler` witness -/

/-- The `(ℓ + 1)`-level identity CL presentation on `Fin s → ZMod 2`: stage `0` acts by the
identity on all coordinates `Finset.univ`, and stages `1 .. ℓ` act on `∅` by `0`. -/
@[expose] def identityCLFun (s ℓ : ℕ) : CLFun (ZMod 2) (Fin s) (ℓ + 1) :=
  .cons Finset.univ (RegLinear.id Finset.univ) fun _ => (CLFun.zero).truncate ℓ

private theorem exactlyOn_truncate_zero {ι : Type*} [DecidableEq ι] (k : ℕ) :
    ((CLFun.zero : CLFun (ZMod 2) ι 0).truncate k).ExactlyOn ∅ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CLFun.truncate_succ_zero_eq_cons]
    exact ⟨Finset.Subset.rfl, fun _ => by simpa using ih⟩

/-- `identityCLFun s ℓ` is exact on `Finset.univ`. -/
theorem exactlyOn_identityCLFun (s ℓ : ℕ) :
    (identityCLFun s ℓ).ExactlyOn Finset.univ := by
  refine ⟨Finset.Subset.rfl, fun _ => ?_⟩
  rw [Finset.sdiff_self]
  exact exactlyOn_truncate_zero ℓ

/-- Truncating `identityCLFun s ℓ` to any `j ≥ 1` evaluates to the identity function. -/
theorem eval_truncate_identityCLFun (s ℓ : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : Fin s → ZMod 2) :
    ((identityCLFun s ℓ).truncate j).eval x = x := by
  cases j with
  | zero => omega
  | succ j =>
    simp [identityCLFun, CLFun.eval_truncate_truncate]

/-- `factorOfPrefix` of `identityCLFun s ℓ` is `Finset.univ` at stage `0` and `∅` at later
stages. -/
theorem factorOfPrefix_identityCLFun (s ℓ k : ℕ) (u : Fin s → ZMod 2) :
    (identityCLFun s ℓ).factorOfPrefix k u = if k = 0 then Finset.univ else ∅ := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [identityCLFun, CLFun.factorOfPrefix_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
    have h0 : ∀ (r m : ℕ) (v : Fin s → ZMod 2),
        ((CLFun.zero : CLFun (ZMod 2) (Fin s) 0).truncate r).factorOfPrefix m v = ∅ := by
      intro r
      induction r with
      | zero => exact fun _ _ => rfl
      | succ r ih =>
        intro m v
        rw [CLFun.truncate_succ_zero_eq_cons]
        cases m with
        | zero => rfl
        | succ m => exact ih m _
    exact h0 ℓ k _

/-- `mapOfPrefix` of `identityCLFun s ℓ` is the identity at stage `0` and `0` at later stages. -/
theorem mapOfPrefix_identityCLFun (s ℓ k : ℕ) (u y : Fin s → ZMod 2) :
    (identityCLFun s ℓ).mapOfPrefix k u y = if k = 0 then y else 0 := by
  cases k with
  | zero => simp [identityCLFun]
  | succ k =>
    simp only [identityCLFun, CLFun.mapOfPrefix_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
    have h0 : ∀ (r m : ℕ) (v w : Fin s → ZMod 2),
        ((CLFun.zero : CLFun (ZMod 2) (Fin s) 0).truncate r).mapOfPrefix m v w = 0 := by
      intro r
      induction r with
      | zero => exact fun _ _ _ => rfl
      | succ r ih =>
        intro m v w
        rw [CLFun.truncate_succ_zero_eq_cons]
        cases m with
        | zero => rfl
        | succ m => exact ih m _ _
    exact h0 ℓ k _ _

private def bitLenIdentityHandler (p : ℕ × List Bool) : List Bool :=
  let n := p.1
  let s := (encNat n).length
  match decCLQuery.decode p.2 with
  | .dimension => encNat s
  | .marginal _ _ z => z
  | .linear _ j _ y => if j = 1 then y else List.replicate s false
  | .factor _ j _ => if j = 1 then List.replicate s true else List.replicate s false

private theorem computableInPolyTime_bitLenIdentityHandler :
    ComputableInPolyTime bitLenIdentityHandler encIndexedBits encBits :=
  ((encCLQuery_elim_polyTime (encP := encIndexedBits) (encE := encBits)
    (g0 := fun p => encNat (encNat p.1.1).length)
    (g1 := fun p => p.2.2.2)
    (g2 := fun p => if p.2.2.1 = 1 then p.2.2.2.2 else List.replicate (encNat p.1.1).length false)
    (g3 := fun p =>
      if p.2.2.1 = 1 then List.replicate (encNat p.1.1).length true
      else List.replicate (encNat p.1.1).length false)
    (by polytime) (by polytime) (by polytime) (by polytime)).comp
    (ComputableInPolyTime.id'.prod (g := fun p => decCLQuery.decode p.2) (by polytime)))
    |>.of_enc_eq fun p => by
      simp only [bitLenIdentityHandler, Function.comp_apply]
      cases decCLQuery.decode p.2 <;> rfl

/-- Non-vacuity witness: for every `ℓ` (including `ℓ = 8`, yielding a 9-level sampler
`CLSampler clLevels`), there exists a concrete `MultiTapeTM`-backed `CLSampler (ℓ + 1)` with
non-constant dimension `dim n = (encNat n).length`, identity stage-0 evaluation, and an explicit
polynomial `DescTimeBoundAt` at every index `n`. -/
theorem exists_bitLenIdentitySampler (ℓ : ℕ) :
    ∃ (S : CLSampler (ℓ + 1)) (c deg : ℕ),
      (∀ n, S.dim n = (encNat n).length) ∧
      (∀ n w, S.funOf n w = identityCLFun (S.dim n) ℓ) ∧
      (∀ n, S.TimeBoundAt n (c * (2 * (encNat n).length + 2) ^ deg) deg) := by
  obtain ⟨d, c, deg, hrun, hbd⟩ :=
    exists_desc_of_computableInPolyTime computableInPolyTime_bitLenIdentityHandler
  let S : CLSampler (ℓ + 1) :=
    { desc := d
      dim := fun n => (encNat n).length
      funOf := fun n _ => identityCLFun (encNat n).length ℓ
      exact := fun n _ => exactlyOn_identityCLFun (encNat n).length ℓ
      runs_dimension := fun n =>
        ⟨c * (2 * (encNat n).length + 2) ^ deg * ((encCLQuery .dimension).length + 1) ^ deg, by
          have h := hrun n (encCLQuery .dimension)
          rw [bitLenIdentityHandler, decCLQuery.decode_enc] at h
          exact h⟩
      runs_marginal := fun n w j z hj1 _ hz =>
        ⟨c * (2 * (encNat n).length + 2) ^ deg *
            ((encCLQuery (.marginal w j z)).length + 1) ^ deg, by
          have h := hrun n (encCLQuery (.marginal w j z))
          rw [bitLenIdentityHandler, decCLQuery.decode_enc] at h
          rw [eval_truncate_identityCLFun _ _ hj1, vecToBits_bitsToVec hz]
          exact h⟩
      runs_linear := fun n w j u y hj1 _ _ hy =>
        ⟨c * (2 * (encNat n).length + 2) ^ deg *
            ((encCLQuery (.linear w j u y)).length + 1) ^ deg, by
          have h := hrun n (encCLQuery (.linear w j u y))
          rw [bitLenIdentityHandler, decCLQuery.decode_enc] at h
          rw [mapOfPrefix_identityCLFun]
          by_cases hj : j = 1
          · subst hj
            simp only [↓reduceIte, Nat.sub_self, vecToBits_bitsToVec hy] at h ⊢
            exact h
          · have hj0 : j - 1 ≠ 0 := by omega
            simp only [hj, hj0, ↓reduceIte, vecToBits_zero] at h ⊢
            exact h⟩
      runs_factor := fun n w j u hj1 _ _ =>
        ⟨c * (2 * (encNat n).length + 2) ^ deg *
            ((encCLQuery (.factor w j u)).length + 1) ^ deg, by
          have h := hrun n (encCLQuery (.factor w j u))
          rw [bitLenIdentityHandler, decCLQuery.decode_enc] at h
          rw [factorOfPrefix_identityCLFun]
          by_cases hj : j = 1
          · subst hj
            simp only [↓reduceIte, Nat.sub_self, indicatorBits_univ] at h ⊢
            exact h
          · have hj0 : j - 1 ≠ 0 := by omega
            simp only [hj, hj0, ↓reduceIte, indicatorBits_empty] at h ⊢
            exact h⟩
      halts := fun n x =>
        ⟨_, by
          rw [hrun n x]
          rfl⟩ }
  exact ⟨S, c, deg, fun _ => rfl, fun _ _ => rfl, hbd⟩

end CLSampler

end Cslib.PCP.CL
