/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.CompactFE
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Foundations.Data.List.OfFnInsertNth
import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# Additive XOR secret sharing, `JKMS20` set systems, and `CircuitSetHSS`

Formalizes the information-theoretic foundations and parameterized `CircuitSetHSS` interface
underlying `JKMS20` unconditional functional-encryption security amplification (`Combiner.lean`,
`Boosting.lean`, `JKMS20.lean`):

1. **Additive XOR `Q`-out-of-`Q` secret sharing (`xorShare`)**: the additive sharing layer
   splitting a message `msg` into `Q` uniform shares summing bitwise to `msg` (reconstructed via
   `Cslib.BitString.listXor`), bridged directly to generic `ProbComp.sampleAdditiveShares`
   (`CslibFrontier/Languages/Probabilistic/Sharing.lean`) for exact slot-`j` closing-share
   resampling (`eval_xorShare_eq_map_insertClosingShare`) and perfect proper-subset privacy
   (`eval_xorShare_eraseIdx_eq_uniform`, `eval_xorShare_subset_eq_uniform`,
   `eval_xorShare_subset_eq`).
2. **`JKMS20` set systems and randomized `SetGen` (`SetSystem`, `singletonSetSystem`,
   `sampleBernoulliSetSystem`)**: incidence-matrix representation of `(ℓ, (T_i)_{i ∈ [m]})` with
   unmarked-element predicates (`SetSystem.IsUnmarked`, `SetSystem.HasUnmarked`), strict-PPT
   Bernoulli set-system sampling (`sampleBernoulliSetSystem_isPPT`), and the exact unmarked-element
   failure probability `(1 - (1 - 2 ^ (-r)) ^ |B|) ^ ℓ`
   (`eval_sampleBernoulliSetSystem_all_marked`).
3. **Parameterized `CircuitSetHSS` interface (`SetGen`, `InpEncode`, `FuncEncode`, `Decode`)**:
   carries a shared randomized parameter sampler `setup : ℕ → ProbComp Param` (matching
   `JKMS20` / Kitagawa-Nishimaki Def. 2.15) together with `IsPPT`, `Correct`, and
   `HasCompactParams`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.Amplify.shareFromRandom`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.xorShare`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.uniformShares`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.insertClosingShare`: additive XOR `Q`-out-of-`Q` sharing.
* `Cslib.Crypto.Obfuscation.FE.Amplify.SetSystem`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.singletonSetSystem`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.sampleBernoulliSetSystem`: `JKMS20` set systems and
  randomized `SetGen` sampler.
* `Cslib.Crypto.Obfuscation.FE.Amplify.CircuitSplit`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.CircuitSetHSS`: parameterized circuit `SetHSS` interface
  with shared `setup` (`SetGen`).

## Main results

* `Cslib.Crypto.Obfuscation.FE.Amplify.mem_support_xorShare_spec`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.listXor_xorShare`: share-length and reconstruction
  correctness for additive XOR sharing.
* `Cslib.Crypto.Obfuscation.FE.Amplify.eval_xorShare_eq_map_insertClosingShare`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.eval_xorShare_eraseIdx_eq_uniform`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.eval_xorShare_subset_eq_uniform`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.eval_xorShare_subset_eq`: slot-`j` resampling and perfect
  proper-subset privacy of additive XOR sharing.
* `Cslib.Crypto.Obfuscation.FE.Amplify.sampleBernoulliSetSystem_isPPT`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.eval_sampleBernoulliSetSystem_all_marked`: PPT efficiency
  and exact unmarked-element probability bound for randomized Bernoulli `SetGen`.

## References

* A. Jain, A. Korb, N. Manohar, A. Sahai, *Amplifying the Security of Functional Encryption,
  Unconditionally*, CRYPTO 2020 (ePrint 2020/951), Theorem 5.3, Lemmas 6.1-6.2, Theorem 8.1.
* F. Kitagawa, R. Nishimaki, *Functional Encryption with Secure Key Leasing*, arXiv:2209.13081,
  Definition 2.15 and Theorem 2.16 (p. 14).
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorem 5.3 Item 3 (p. 22).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.Amplify

open Cslib Cslib.BitString Cslib.Complexity
open Cslib.Crypto Cslib.Crypto.Obfuscation.FE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Additive XOR `Q`-out-of-`Q` secret sharing (`xorShare`) -/

/-- Complete `randomShares` into a `(randomShares.length + 1)`-share additive XOR sharing of `msg`
by appending the closing share `msg ⊕ ⨁ randomShares` at width `msg.length`. -/
@[expose] def shareFromRandom (msg : List Bool) (randomShares : List (List Bool)) :
    List (List Bool) :=
  randomShares ++ [listXor msg.length (msg :: randomShares)]

/-- Length of `shareFromRandom msg rs` is `rs.length + 1`. -/
@[simp, scoped grind =]
theorem length_shareFromRandom (msg : List Bool) (rs : List (List Bool)) :
    (shareFromRandom msg rs).length = rs.length + 1 := by
  simp [shareFromRandom]

/-- Additive XOR `Q`-out-of-`Q` secret sharing of `msg`: draws `Q - 1` uniform words of length
`msg.length` and appends their XOR with `msg` (returning `[]` when `Q = 0`). -/
@[expose] noncomputable def xorShare (Q : ℕ) (msg : List Bool) : ProbComp (List (List Bool)) :=
  if Q = 0 then pure []
  else (fun tape => shareFromRandom msg (listRows (Q - 1) msg.length tape)) <$>
    sampleList ((Q - 1) * msg.length)

/-- Every supported share list of `xorShare Q msg` has length `Q`, and each share has length
`msg.length` (including `Q = 0`). -/
theorem mem_support_xorShare_spec {Q : ℕ} {msg : List Bool} {shares : List (List Bool)}
    (h : shares ∈ (ProbComp.eval (xorShare Q msg)).support) :
    shares.length = Q ∧ ∀ s ∈ shares, s.length = msg.length := by
  by_cases hQ : Q = 0
  · subst hQ
    simp only [xorShare, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    subst h
    simp
  · simp only [xorShare, hQ, ↓reduceIte, ProbComp.eval_map, eval_sampleList,
      PMF.mem_support_map_iff] at h
    obtain ⟨tape, -, rfl⟩ := h
    refine ⟨by simp [shareFromRandom]; omega, fun s hs => ?_⟩
    simp only [shareFromRandom, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact length_of_mem_listRows hs
    · exact length_listXor _ _

private theorem listXor_cons_ofFn {k : ℕ} (msg : List Bool) (rs : Fin k → List Bool) :
    listXor msg.length (msg :: List.ofFn rs) =
      List.ofFn (ofList msg.length msg + ∑ i : Fin k, ofList msg.length (rs i)) := by
  have hcons : msg :: List.ofFn rs = List.ofFn (Fin.cons (α := fun _ => List Bool) msg rs) := by
    rw [List.ofFn_succ, Fin.cons_zero]
    rfl
  rw [hcons, listXor_eq_ofFn_sum, Fin.sum_univ_succ]
  rfl

/-- Bitwise XOR of `shareFromRandom msg rs` recovers `msg` exactly for any `rs`. -/
theorem listXor_shareFromRandom (msg : List Bool) (rs : List (List Bool)) :
    listXor msg.length (shareFromRandom msg rs) = msg := by
  let f : Fin rs.length → List Bool := fun i => rs[i]
  have hsnoc : shareFromRandom msg rs =
      List.ofFn (Fin.snoc (α := fun _ => List Bool) f (listXor msg.length (msg :: rs))) := by
    rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append]
    simp [shareFromRandom, f, Fin.snoc_castSucc]
  rw [hsnoc, listXor_eq_ofFn_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, show msg :: rs = msg :: List.ofFn f by simp [f],
    listXor_cons_ofFn, ofList_ofFn]
  rw [add_comm (ofList msg.length msg), ← add_assoc,
    ← BitString.sub_eq_add (∑ i : Fin rs.length, ofList msg.length (f i)), sub_self, zero_add,
    ofFn_ofList rfl]

/-- Perfect reconstruction correctness of additive XOR sharing `xorShare Q msg` for any `0 < Q`. -/
theorem listXor_xorShare {Q : ℕ} (hQ : 0 < Q) {msg : List Bool} {shares : List (List Bool)}
    (h : shares ∈ (ProbComp.eval (xorShare Q msg)).support) :
    listXor msg.length shares = msg := by
  have hne : Q ≠ 0 := Nat.ne_of_gt hQ
  simp only [xorShare, hne, ↓reduceIte, ProbComp.eval_map, eval_sampleList,
    PMF.mem_support_map_iff] at h
  obtain ⟨tape, -, rfl⟩ := h
  exact listXor_shareFromRandom msg _

/-- Distribution of `k` independent uniformly random words of bit-length `width`. -/
@[expose] noncomputable def uniformShares (k width : ℕ) : PMF (List (List Bool)) :=
  (uniformList (k * width)).map (listRows k width)

/-- Complete `others` into a share tuple for `msg` by inserting the closing share
`msg ⊕ ⨁ others` at index `j`. -/
@[expose] def insertClosingShare (j : ℕ) (msg : List Bool)
    (others : List (List Bool)) : List (List Bool) :=
  others.insertIdx j (listXor msg.length (msg :: others))

private theorem uniformShares_eq_pi (k width : ℕ) :
    uniformShares k width =
      (PMF.uniformOfFintype (Fin k → BitString width)).map
        fun f => List.ofFn fun i : Fin k => List.ofFn (f i) := by
  rw [uniformShares, uniformList, PMF.map_comp]
  relabel_uniform blocksEquiv (m := k) (k := width) with x
  simp only [Function.comp_apply, listRows_ofFn, blocksEquiv_apply]

private theorem eval_xorShare_eq_sampleAdditiveShares {Q : ℕ} [NeZero Q] (msg : List Bool) :
    ProbComp.eval (xorShare Q msg) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares Q (ofList msg.length msg))).map
        fun s => List.ofFn fun i : Fin Q => List.ofFn (s i) := by
  have hQ : Q ≠ 0 := NeZero.ne Q
  simp only [xorShare, hQ, ↓reduceIte, ProbComp.eval_map, eval_sampleList]
  rw [show (uniformList ((Q - 1) * msg.length)).map
        (fun tape => shareFromRandom msg (listRows (Q - 1) msg.length tape)) =
      (uniformShares (Q - 1) msg.length).map (shareFromRandom msg) from by
        rw [uniformShares, PMF.map_comp]; rfl,
    uniformShares_eq_pi, PMF.map_comp, ProbComp.sampleAdditiveShares, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.map_comp]
  refine congrArg (fun g => (PMF.uniformOfFintype _).map g) (funext fun rs => ?_)
  have hlen : (shareFromRandom msg (List.ofFn fun i : Fin (Q - 1) => List.ofFn (rs i))).length =
      Q := by simp; omega
  refine List.ext_getElem (by simpa using hlen) fun i hi _ => ?_
  have hiQ : i < Q := by simpa only [Function.comp_apply, hlen] using hi
  dsimp only [Function.comp_apply]
  rw [List.getElem_ofFn]
  by_cases hlt : i < Q - 1
  · simp [shareFromRandom, ProbComp.completeShares, hlt, List.getElem_append_left]
  · obtain rfl : i = Q - 1 := by omega
    simp [shareFromRandom, ProbComp.completeShares, BitString.sub_eq_add, listXor_cons_ofFn,
      ofList_ofFn]

/-- **Exact slot-`j` resampling law**: for any `j < Q`, `xorShare Q msg` has the exact same
distribution as drawing `Q - 1` uniform `msg.length`-bit shares independently and inserting the
closing share `msg ⊕ ⨁ others` at position `j`. -/
theorem eval_xorShare_eq_map_insertClosingShare {Q j : ℕ} (hj : j < Q) (msg : List Bool) :
    ProbComp.eval (xorShare Q msg) =
      (uniformShares (Q - 1) msg.length).map (insertClosingShare j msg) := by
  cases Q with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k =>
    let j₀ : Fin (k + 1) := ⟨j, hj⟩
    let m : BitString msg.length := ofList msg.length msg
    have he : Function.Bijective (fun t : Fin k =>
        (⟨j₀.succAbove t, Finset.mem_erase.mpr ⟨j₀.succAbove_ne t, Finset.mem_univ _⟩⟩ :
          Finset.univ.erase j₀)) :=
      ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
        exact ⟨t, rfl⟩⟩
    let e := Equiv.ofBijective _ he
    rw [eval_xorShare_eq_sampleAdditiveShares msg,
      ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ m, PMF.map_comp,
      Nat.add_sub_cancel, uniformShares_eq_pi, PMF.map_comp]
    relabel_uniform ← (Equiv.piCongrLeft' (fun _ => BitString msg.length) e) with rs
    have hcomp : (fun i : Fin (k + 1) =>
          List.ofFn (ProbComp.completeSharesErase j₀ m (fun x => rs (e.symm x)) i)) =
        j₀.insertNth (α := fun _ => List Bool)
          (listXor msg.length (msg :: List.ofFn fun t => List.ofFn (rs t)))
          (fun t => List.ofFn (rs t)) := by
      refine funext fun i => Fin.succAboveCases j₀ ?_ (fun t => ?_) i
      · simp only [ProbComp.completeSharesErase, ↓reduceDIte, Fin.insertNth_apply_same,
          BitString.sub_eq_add, listXor_cons_ofFn, ofList_ofFn, m]
        congr 2
        exact (Fintype.sum_equiv e (fun t => rs t) (fun x => rs (e.symm x)) fun t => by
          simp).symm
      · have hne : j₀.succAbove t ≠ j₀ := j₀.succAbove_ne t
        have het : (⟨j₀.succAbove t, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩ :
            Finset.univ.erase j₀) = e t := rfl
        simp only [ProbComp.completeSharesErase, hne, ↓reduceDIte, Fin.insertNth_apply_succAbove,
          het, Equiv.symm_apply_apply]
    have hpi : Equiv.piCongrLeft' (fun _ => BitString msg.length) e rs = fun x => rs (e.symm x) :=
      funext fun x => Equiv.piCongrLeft'_apply _ e rs x
    simpa only [Function.comp_apply, hpi, hcomp, Cslib.List.ofFn_insertNth, insertClosingShare,
      j₀] using
      (List.insertIdx_eq_take_append_cons_drop (l := List.ofFn fun t => List.ofFn (rs t)) (i := j)
        (listXor msg.length (msg :: List.ofFn fun t => List.ofFn (rs t)))
        (by simp; omega)).symm

/-- **Perfect `(Q - 1)`-share privacy**: erasing any single slot `j < Q` from `xorShare Q msg`
yields `Q - 1` independent uniform words of length `msg.length`, completely independent of `msg`. -/
theorem eval_xorShare_eraseIdx_eq_uniform {Q j : ℕ} (hj : j < Q) (msg : List Bool) :
    (ProbComp.eval (xorShare Q msg)).map (fun shares => shares.eraseIdx j) =
      uniformShares (Q - 1) msg.length := by
  rw [eval_xorShare_eq_map_insertClosingShare hj msg, PMF.map_comp]
  refine (PMF.bind_congr_on_support _ _ PMF.pure fun others _ => ?_).trans (PMF.bind_pure _)
  simp only [Function.comp_apply, insertClosingShare, List.eraseIdx_insertIdx_self]

private theorem eval_xorShare_map_subset {Q : ℕ} {idxs : List (Fin Q)}
    (hproper : idxs.toFinset ≠ Finset.univ) (msg : List Bool) :
    (ProbComp.eval (xorShare Q msg)).map (fun shares => idxs.map fun i => shares.getD i.val []) =
      (PMF.uniformOfFintype ((i : idxs.toFinset) → BitString msg.length)).map
        fun sub => idxs.attach.map fun ⟨i, hi⟩ =>
          List.ofFn (sub ⟨i, List.mem_toFinset.mpr hi⟩) := by
  have : NeZero Q := ⟨fun hQ => by subst hQ; exact hproper (by ext i; exact Fin.elim0 i)⟩
  rw [eval_xorShare_eq_sampleAdditiveShares msg, PMF.map_comp,
    ← ProbComp.eval_restrict_sampleAdditiveShares idxs.toFinset hproper (ofList msg.length msg),
    PMF.map_comp]
  refine congrArg (fun g => (ProbComp.eval _).map g) (funext fun s => ?_)
  refine List.ext_getElem (by simp) fun r h₁ _ => ?_
  simp [List.getD_eq_getElem?_getD, Finset.restrict]

/-- **Perfect proper-subset privacy (uniform marginal)**: for every duplicate-free proper subset of
share indices `idxs : List (Fin Q)` (`idxs.length < Q`), the marginal joint distribution of the
shares at `idxs` is exactly `uniformShares idxs.length msg.length`. -/
theorem eval_xorShare_subset_eq_uniform {Q : ℕ} {idxs : List (Fin Q)}
    (hnodup : idxs.Nodup) (hproper : idxs.length < Q) (msg : List Bool) :
    (ProbComp.eval (xorShare Q msg)).map (fun shares => idxs.map fun i => shares.getD i.val []) =
      uniformShares idxs.length msg.length := by
  have hI : idxs.toFinset ≠ Finset.univ := fun h => by
    have hcard := congrArg Finset.card h
    have hle := List.toFinset_card_le idxs
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have he : Function.Bijective (fun r : Fin idxs.length =>
      (⟨idxs[r], List.mem_toFinset.mpr (List.getElem_mem r.isLt)⟩ : idxs.toFinset)) :=
    ⟨fun _ _ h => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (congrArg Subtype.val h)),
      fun ⟨x, hx⟩ => by
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
        exact ⟨⟨r, hr⟩, rfl⟩⟩
  let e := Equiv.ofBijective _ he
  rw [eval_xorShare_map_subset hI msg, uniformShares_eq_pi]
  relabel_uniform ← (Equiv.piCongrLeft' (fun _ => BitString msg.length) e) with f
  refine List.ext_getElem (by simp) fun r h₁ _ => ?_
  have hr : r < idxs.length := by simpa using h₁
  have hsub : (⟨idxs[r], List.mem_toFinset.mpr (List.getElem_mem hr)⟩ : idxs.toFinset) =
      e ⟨r, hr⟩ := rfl
  simp [hsub]

/-- **Exact proper-subset indistinguishability**: for any two equal-length secrets `msg₀` and
`msg₁`, every list of share indices missing at least one slot (`idxs.toFinset ≠ Finset.univ`,
allowing arbitrary repeats even with `idxs.length ≥ Q`) has the exact same joint distribution. -/
theorem eval_xorShare_subset_eq {Q : ℕ} {idxs : List (Fin Q)}
    (hproper : idxs.toFinset ≠ Finset.univ) {msg₀ msg₁ : List Bool}
    (hlen : msg₀.length = msg₁.length) :
    (ProbComp.eval (xorShare Q msg₀)).map
        (fun shares => idxs.map fun i => shares.getD i.val []) =
      (ProbComp.eval (xorShare Q msg₁)).map
        (fun shares => idxs.map fun i => shares.getD i.val []) := by
  rw [eval_xorShare_map_subset hproper msg₀, eval_xorShare_map_subset hproper msg₁, hlen]

/-- Structured input `(numShares, msg)` to `xorShare`. -/
structure ShareInput where
  /-- Share count `Q` (unary). -/
  numShares : ℕ
  /-- Message bit string `msg`. -/
  msg : List Bool

/-- Framed binary encoding of `ShareInput`. -/
enc_structure encShareInput : ShareInput where
  numShares : encUnary, msg : encBits

/-- Additive XOR secret sharing `xorShare` is uniform strict PPT. -/
theorem xorShare_isPPT :
    IsPPTOn encShareInput (encList encBits) (fun x => xorShare x.numShares x.msg) := by
  have hcond : ComputableInPolyTime (fun x : ShareInput => decide (x.numShares = 0))
      encShareInput encBool := by polytime
  have hcount : ComputableInPolyTime (fun x : ShareInput => (x.numShares - 1) * x.msg.length)
      encShareInput encUnary := by polytime
  have hpost : ComputableInPolyTime
      (fun p : ShareInput × List Bool =>
        shareFromRandom p.1.msg (listRows (p.1.numShares - 1) p.1.msg.length p.2))
      (encProd encShareInput encBits) (encList encBits) := by
    polytime [shareFromRandom]
  exact IsPPTOn.ite hcond (by polytime : ComputableInPolyTime (fun _ : ShareInput =>
      ([] : List (List Bool))) encShareInput (encList encBits)).isPPTOn
    (IsPPTOn.of_seeded hcount hpost)

/-! ### `JKMS20` set systems and randomized `SetGen` -/

/-- A `JKMS20` set system `(ℓ, (T_i)_{i ∈ [m]})`: universe size `ℓ = universeSize` and `m` subset
indicator bit-vectors `T_i ⊆ [ℓ]` (bit `e` of `sets[i]` indicates `e ∈ T_i`). -/
structure SetSystem where
  /-- Universe size `ℓ` (number of underlying share elements `[ℓ]`). -/
  universeSize : ℕ
  /-- Subset incidence rows `[T_0, ..., T_{m-1}]`, each a bit-vector of length `universeSize`. -/
  sets : List (List Bool)
  deriving DecidableEq

/-- Framed binary encoding of `SetSystem`. -/
enc_structure encSetSystem : SetSystem where
  universeSize : encUnary, sets : (encList encBits)

/-- Total decoder inverting `encSetSystem`. -/
@[expose] def decSetSystem (bs : List Bool) : SetSystem :=
  ⟨(Cslib.Encoding.undelimit bs).length, frames (Cslib.Encoding.dropDelimited bs)⟩

/-- `decSetSystem` is a left inverse to `encSetSystem`. -/
@[scoped grind =]
theorem decSetSystem_encSetSystem (S : SetSystem) : decSetSystem (encSetSystem S) = S := by
  simp [decSetSystem, encSetSystem_apply, encSetSystemFields, encProd_apply, frames_encList]

/-- `decSetSystem` is computable in polynomial time. -/
theorem decSetSystem_polyTime : ComputableInPolyTime decSetSystem encBits encSetSystem := by
  polytime [decSetSystem]

namespace SetSystem

/-- Number of sets `m = |sets|` (matching the number of parallel FE slots). -/
@[expose] def numSets (S : SetSystem) : ℕ := S.sets.length

/-- Indicator bit testing whether element `e` belongs to set `T_i`. -/
@[expose] def memSet (S : SetSystem) (i e : ℕ) : Bool := (S.sets.getD i []).getD e false

/-- Every set row has length `S.universeSize`. -/
@[expose] def IsWellFormed (S : SetSystem) : Prop :=
  ∀ t ∈ S.sets, t.length = S.universeSize

/-- Every element `e ∈ [ℓ]` belongs to at least one set `T_i`. -/
@[expose] def IsCovering (S : SetSystem) : Prop :=
  ∀ e < S.universeSize, ∃ i < S.numSets, S.memSet i e = true

/-- Element `e ∈ [ℓ]` is unmarked by corrupted-slot indicator `marked`: `e ∉ ⋃_{i ∈ marked} T_i`. -/
@[expose] def IsUnmarked (S : SetSystem) (marked : List Bool) (e : ℕ) : Prop :=
  e < S.universeSize ∧ ∀ i < S.numSets, marked.getD i false = true → S.memSet i e = false

/-- Existence of an unmarked element `e ∈ [ℓ] \ ⋃_{i ∈ marked} T_i` (`JKMS20` / Kitagawa-Nishimaki
Def. 2.15). -/
@[expose] def HasUnmarked (S : SetSystem) (marked : List Bool) : Prop :=
  ∃ e, S.IsUnmarked marked e

/-- Executable Boolean test deciding `SetSystem.HasUnmarked`. -/
@[expose] def hasUnmarked (S : SetSystem) (marked : List Bool) : Bool :=
  (List.range S.universeSize).any fun e =>
    (marked.zip S.sets).all fun (m, row) => !m || !(row.getD e false)

/-- `hasUnmarked` decides `HasUnmarked`. -/
@[simp]
theorem hasUnmarked_eq_true_iff (S : SetSystem) (marked : List Bool) :
    S.hasUnmarked marked = true ↔ S.HasUnmarked marked := by
  simp only [hasUnmarked, HasUnmarked, IsUnmarked, List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine exists_congr fun e => and_congr_right fun _ =>
    ⟨fun hall i hi hm => ?_, fun hunm p hp => ?_⟩
  · have hiS : i < S.sets.length := hi
    have hlt : i < marked.length := by
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hm
      cases hm
    have hmem : (marked[i], S.sets[i]) ∈ marked.zip S.sets :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hlt, hiS], by rw [List.getElem_zip]⟩
    rcases hall _ hmem with h1 | h2
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hm
      rw [hm] at h1
      cases h1
    · simp only [SetSystem.memSet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS,
        Option.getD_some]
      exact h2
  · rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hiM : i < marked.length := by simp at hi; omega
    have hiS : i < S.sets.length := by simp at hi; omega
    simp only [List.getElem_zip]
    cases hm : marked[i]
    · exact Or.inl rfl
    · refine Or.inr ?_
      have h' := hunm i hiS (by simp [List.getD_eq_getElem?_getD, hiM, hm])
      simpa [SetSystem.memSet, List.getD_eq_getElem?_getD, hiS] using h'

end SetSystem

/-- Singleton partition set system on `Q` slots: `universeSize = Q` and `T_i = {i}`. -/
@[expose] def singletonSetSystem (Q : ℕ) : SetSystem :=
  ⟨Q, listSingles Q⟩

/-- `singletonSetSystem Q` has universe size `Q`. -/
@[simp, scoped grind =]
theorem universeSize_singletonSetSystem (Q : ℕ) : (singletonSetSystem Q).universeSize = Q := rfl

/-- `singletonSetSystem Q` has `Q` sets. -/
@[simp, scoped grind =]
theorem numSets_singletonSetSystem (Q : ℕ) : (singletonSetSystem Q).numSets = Q := by
  simp [singletonSetSystem, SetSystem.numSets, listSingles]

/-- `singletonSetSystem Q` is well-formed. -/
theorem singletonSetSystem_isWellFormed (Q : ℕ) : (singletonSetSystem Q).IsWellFormed := by
  intro t ht
  simp only [singletonSetSystem, listSingles, List.mem_map, List.mem_range] at ht
  obtain ⟨i, -, rfl⟩ := ht
  simp [listSingle, universeSize_singletonSetSystem]

private theorem memSet_singletonSetSystem {Q i e : ℕ} (hi : i < Q) (he : e < Q) :
    (singletonSetSystem Q).memSet i e = decide (i = e) := by
  simp only [singletonSetSystem, SetSystem.memSet, listSingles, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < ((List.range Q).map (listSingle Q)).length by simp [hi]),
    Option.getD_some, List.getElem_map, List.getElem_range]
  simp only [listSingle, List.getElem?_eq_getElem (show e < ((List.range Q).map _).length by
    simp [he]), Option.getD_some, List.getElem_map, List.getElem_range]

/-- `singletonSetSystem Q` covers `[Q]`. -/
theorem singletonSetSystem_isCovering (Q : ℕ) : (singletonSetSystem Q).IsCovering := by
  intro e he
  have heQ : e < Q := he
  refine ⟨e, by simpa using heQ, ?_⟩
  simp [memSet_singletonSetSystem heQ heQ]

/-- In `singletonSetSystem Q`, an unmarked element exists iff some slot `i < Q` is unmarked. -/
theorem singletonSetSystem_hasUnmarked_iff (Q : ℕ) (marked : List Bool) :
    (singletonSetSystem Q).HasUnmarked marked ↔ ∃ i < Q, marked.getD i false = false := by
  constructor
  · rintro ⟨e, he, hunm⟩
    have heQ : e < Q := he
    refine ⟨e, heQ, ?_⟩
    cases hm : marked.getD e false
    · rfl
    · have h0 := hunm e (by simpa using heQ) hm
      simp [memSet_singletonSetSystem heQ heQ] at h0
  · rintro ⟨i, hi, hfalse⟩
    refine ⟨i, hi, fun j hj hjm => ?_⟩
    have hjQ : j < Q := by simpa using hj
    have hij : j ≠ i := fun h => by subst h; rw [hfalse] at hjm; cases hjm
    rw [memSet_singletonSetSystem hjQ hi, decide_eq_false hij]

/-- `singletonSetSystem` is computable in polynomial time. -/
theorem singletonSetSystem_polyTime :
    ComputableInPolyTime singletonSetSystem encUnary encSetSystem := by
  polytime [singletonSetSystem, listSingles, listSingle]

/-- Build a `SetSystem` of `numSets` subsets over `[universeSize]` from a flat coin tape of length
`numSets * universeSize * coinBits`: element `e ∈ T_i` iff all `coinBits` coins in cell `(i, e)`
are `true` (inclusion probability `2 ^ (-coinBits)`). -/
@[expose] def setSystemFromCoins (numSets universeSize coinBits : ℕ) (tape : List Bool) :
    SetSystem :=
  let cells := listRows (numSets * universeSize) coinBits tape
  let bits := cells.map fun cell => cell.all id
  ⟨universeSize, listRows numSets universeSize bits⟩

/-- Randomized `JKMS20` Bernoulli `SetGen`: independently includes each `e ∈ [universeSize]` in
each `T_i` (`i < numSets`) with probability `2 ^ (-coinBits)`. -/
@[expose] noncomputable def sampleBernoulliSetSystem (numSets universeSize coinBits : ℕ) :
    ProbComp SetSystem :=
  setSystemFromCoins numSets universeSize coinBits <$>
    sampleList (numSets * universeSize * coinBits)

/-- Structured unary parameters `(numSets, universeSize, coinBits)` to
`sampleBernoulliSetSystem`. -/
structure SetGenInput where
  /-- Number of sets `m` (unary). -/
  numSets : ℕ
  /-- Universe size `ℓ` (unary). -/
  universeSize : ℕ
  /-- Coin bits `r` per `(i, e)` cell, giving inclusion probability `2 ^ (-r)` (unary). -/
  coinBits : ℕ

/-- Framed binary encoding of `SetGenInput`. -/
enc_structure encSetGenInput : SetGenInput where
  numSets : encUnary, universeSize : encUnary, coinBits : encUnary

/-- Randomized Bernoulli `SetGen` (`sampleBernoulliSetSystem`) is uniform strict PPT. -/
theorem sampleBernoulliSetSystem_isPPT :
    IsPPTOn encSetGenInput encSetSystem
      (fun x => sampleBernoulliSetSystem x.numSets x.universeSize x.coinBits) := by
  have hcount : ComputableInPolyTime
      (fun x : SetGenInput => x.numSets * x.universeSize * x.coinBits)
      encSetGenInput encUnary := by polytime
  have hpost : ComputableInPolyTime
      (fun p : SetGenInput × List Bool =>
        setSystemFromCoins p.1.numSets p.1.universeSize p.1.coinBits p.2)
      (encProd encSetGenInput encBits) encSetSystem := by
    polytime [setSystemFromCoins]
  exact IsPPTOn.of_seeded hcount hpost

/-- Every supported sample of `sampleBernoulliSetSystem` has exact shape and is well-formed. -/
theorem mem_support_sampleBernoulliSetSystem_spec {m ℓ r : ℕ} {S : SetSystem}
    (h : S ∈ (ProbComp.eval (sampleBernoulliSetSystem m ℓ r)).support) :
    S.numSets = m ∧ S.universeSize = ℓ ∧ S.IsWellFormed := by
  simp only [sampleBernoulliSetSystem, ProbComp.eval_map, eval_sampleList,
    PMF.mem_support_map_iff] at h
  obtain ⟨tape, -, rfl⟩ := h
  refine ⟨by simp [setSystemFromCoins, SetSystem.numSets], rfl, fun t ht => ?_⟩
  exact length_of_mem_listRows ht

private def setSystemTapeEquiv (m ℓ r : ℕ) :
    BitString (m * ℓ * r) ≃ (Fin ℓ → Fin m → BitString r) :=
  ((blocksEquiv (m := m * ℓ) (k := r)).trans
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.curry (Fin m) (Fin ℓ) (BitString r)))).trans (Equiv.piComm _)

private theorem memSet_setSystemFromCoins_tapeEquiv {m ℓ r : ℕ}
    (g : Fin ℓ → Fin m → BitString r) (i : Fin m) (e : Fin ℓ) :
    (setSystemFromCoins m ℓ r (List.ofFn ((setSystemTapeEquiv m ℓ r).symm g))).memSet i.val e.val =
      decide (∀ c : Fin r, g e i c = true) := by
  have hbits : (listRows (m * ℓ) r (List.ofFn ((setSystemTapeEquiv m ℓ r).symm g))).map
        (fun cell => cell.all id) =
      List.ofFn fun p : Fin (m * ℓ) =>
        decide (∀ c : Fin r, g (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 c = true) := by
    rw [listRows_ofFn, List.map_ofFn]
    refine congrArg List.ofFn (funext fun p => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_apply, List.all_eq_true, List.mem_ofFn, id_eq, decide_eq_true_iff,
      block_apply, setSystemTapeEquiv, Equiv.symm_trans_apply, Equiv.piComm_symm,
      Equiv.curry_symm_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.symm_symm,
      Equiv.refl_symm, Equiv.refl_apply, blocksEquiv_symm_apply, Equiv.symm_apply_apply]
    exact ⟨fun h c => h _ ⟨c, rfl⟩, fun h _ ⟨c, hc⟩ => hc ▸ h c⟩
  dsimp only [SetSystem.memSet, setSystemFromCoins]
  rw [hbits, listRows_ofFn]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, e.isLt, ↓reduceDIte,
    Option.getD_some, block_apply, Equiv.symm_apply_apply]

private theorem card_marked_column {m r : ℕ} (marked : Finset (Fin m)) :
    ((Finset.univ.filter fun col : Fin m → BitString r =>
        ∃ i ∈ marked, ∀ c : Fin r, col i c = true).card : ℝ≥0) /
      (Fintype.card (Fin m → BitString r) : ℝ≥0) =
    1 - (1 - ((2 : ℝ≥0) ^ r)⁻¹) ^ marked.card := by
  let complF := Fintype.piFinset fun i : Fin m =>
    if i ∈ marked then Finset.univ.erase (fun _ : Fin r => true) else Finset.univ
  have heq : complF = Finset.univ.filter fun col : Fin m → BitString r =>
      ¬ ∃ i ∈ marked, ∀ c : Fin r, col i c = true := by
    ext col
    simp only [complF, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists, not_and, ← funext_iff]
    exact ⟨fun h i hi => by
      simpa only [hi, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] using h i,
      fun h i => by
        split_ifs with hi
        · exact Finset.mem_erase.mpr ⟨h i hi, Finset.mem_univ _⟩
        · exact Finset.mem_univ _⟩
  have hdisj : (Finset.univ.filter fun col : Fin m → BitString r =>
        ∃ i ∈ marked, ∀ c : Fin r, col i c = true).card + complF.card =
      Fintype.card (Fin m → BitString r) := by
    simpa only [Finset.card_univ, heq] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → BitString r)))
        (p := fun col => ∃ i ∈ marked, ∀ c : Fin r, col i c = true)
  have hcompl : (complF.card : ℝ≥0) / (Fintype.card (Fin m → BitString r) : ℝ≥0) =
      (1 - ((2 : ℝ≥0) ^ r)⁻¹) ^ marked.card := by
    rw [Fintype.card_piFinset, Fintype.card_fun, BitString.card, Fintype.card_fin,
      Nat.cast_prod, Nat.cast_pow, show ((2 ^ r : ℕ) : ℝ≥0) ^ m = ∏ _ : Fin m, ((2 ^ r : ℕ) : ℝ≥0)
        by simp, ← Finset.prod_div_distrib]
    have hterm (i : Fin m) :
        ((if i ∈ marked then Finset.univ.erase (fun _ : Fin r => true) else Finset.univ).card :
          ℝ≥0) / ((2 ^ r : ℕ) : ℝ≥0) = if i ∈ marked then 1 - ((2 : ℝ≥0) ^ r)⁻¹ else 1 := by
      split_ifs with hi
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card]
        refine eq_tsub_of_add_eq ?_
        rw [← one_div, show ((2 : ℝ≥0) ^ r) = ((2 ^ r : ℕ) : ℝ≥0) by simp, ← add_div,
          ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel Nat.one_le_two_pow,
          div_self (by simp)]
      · simp
    simp only [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine eq_tsub_of_add_eq ?_
  rw [← hcompl, ← add_div, ← Nat.cast_add, hdisj, div_self (by simp)]

/-- **Exact `JKMS20` unmarked-element failure probability**: for any `marked : Finset (Fin m)` of
corrupted slots, the probability that `sampleBernoulliSetSystem m ℓ r` fails to leave an unmarked
element `e ∈ [ℓ] \ ⋃_{i ∈ marked} T_i` is `(1 - (1 - 2 ^ (-r)) ^ |marked|) ^ ℓ`. -/
theorem eval_sampleBernoulliSetSystem_all_marked (m ℓ r : ℕ) (marked : Finset (Fin m)) :
    let markedBits := List.ofFn fun i : Fin m => decide (i ∈ marked)
    Game.succProbability ((ProbComp.eval (sampleBernoulliSetSystem m ℓ r)).bind fun S =>
        PMF.pure (!(S.hasUnmarked markedBits))) =
      (1 - (1 - ((2 : ℝ≥0) ^ r)⁻¹) ^ marked.card) ^ ℓ := by
  intro markedBits
  simp only [Game.succProbability, sampleBernoulliSetSystem, ProbComp.eval_map, eval_sampleList,
    uniformList, PMF.map_comp, PMF.bind_map, Function.comp_def]
  have hrel : (PMF.uniformOfFintype (BitString (m * ℓ * r))).bind
      (fun bs => PMF.pure (!((setSystemFromCoins m ℓ r (List.ofFn bs)).hasUnmarked markedBits))) =
      (PMF.uniformOfFintype (Fin ℓ → Fin m → BitString r)).bind
      (fun g => PMF.pure (decide (∀ e : Fin ℓ, ∃ i ∈ marked, ∀ c : Fin r, g e i c = true))) := by
    relabel_uniform ← (setSystemTapeEquiv m ℓ r).symm with g
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, SetSystem.hasUnmarked_eq_true_iff,
      decide_eq_true_iff]
    simp only [SetSystem.HasUnmarked, SetSystem.IsUnmarked, not_exists, not_and, not_forall,
      setSystemFromCoins, SetSystem.numSets, length_listRows, Fin.forall_iff, Fin.exists_iff]
    refine forall₂_congr fun e he => exists_congr fun i => exists_congr fun hi => ?_
    have hEq := memSet_setSystemFromCoins_tapeEquiv g ⟨i, hi⟩ ⟨e, he⟩
    simp only [setSystemFromCoins] at hEq
    simp [markedBits, hi, hEq, Fin.forall_iff]
  rw [hrel, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true),
    decide_eq_true_eq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← div_eq_mul_inv,
    show (Finset.univ.filter fun g : Fin ℓ → Fin m → BitString r =>
        ∀ e : Fin ℓ, ∃ i ∈ marked, ∀ c : Fin r, g e i c = true) =
      Fintype.piFinset fun _ : Fin ℓ =>
        Finset.univ.filter fun col : Fin m → BitString r =>
          ∃ i ∈ marked, ∀ c : Fin r, col i c = true from by ext g; simp [Fintype.mem_piFinset],
    Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  rw [← card_marked_column, div_pow]
  ennreal_to_nnreal

/-! ### Parameterized `CircuitSetHSS` interface (`SetGen`, `InpEncode`, `FuncEncode`, `Decode`) -/

/-- Result of splitting a `MultiBoolCircuit` into `Q` per-slot circuits plus public reconstruction
metadata stored in the combined FE secret key. -/
structure CircuitSplit where
  /-- Per-slot multi-output De Morgan circuits `[f_0, ..., f_{Q-1}]`. -/
  slotCircuits : List MultiBoolCircuit
  /-- Public reconstruction metadata `recAux` passed to `reconstruct`. -/
  recAux : List Bool

/-- Framed binary encoding of `CircuitSplit`. -/
enc_structure encCircuitSplit : CircuitSplit where
  slotCircuits : (encList encMultiBoolCircuit), recAux : encBits

/-- **Parameterized `JKMS20` circuit Set-Homomorphic Secret Sharing (`CircuitSetHSS`)** interface
matching Kitagawa-Nishimaki Def. 2.15 (`SetGen`, `InpEncode`, `FuncEncode`, `Decode`), with a
shared randomized parameter sampler `setup : ℕ → ProbComp Param` stored in `CombinedMSK`. -/
structure CircuitSetHSS where
  /-- Public parameter type output by `setup` (`SetGen`), e.g. `SetSystem`. -/
  Param : Type
  /-- Framed binary encoding of `Param`. -/
  encParam : Param ↪ List Bool
  /-- Total left-inverse decoder for `encParam`. -/
  decParam : List Bool → Param
  /-- `decParam` inverts `encParam`. -/
  decParam_encParam : ∀ p, decParam (encParam p) = p
  /-- Randomized parameter / set-system sampler `SetGen(1^κ)`. -/
  setup : (κ : ℕ) → ProbComp Param
  /-- Slot / repetition count `Q(κ, param)` (i.e. `m`). -/
  numShares : (κ : ℕ) → Param → ℕ
  /-- Input share bit-length `shareLen κ param msgLen` (independent of circuit size `S`). -/
  shareLen : (κ : ℕ) → Param → (msgLen : ℕ) → ℕ
  /-- Per-slot circuit gate-count bound `slotSizeBound κ param msgLen sizeBound`. -/
  slotSizeBound : (κ : ℕ) → Param → (msgLen sizeBound : ℕ) → ℕ
  /-- Per-slot circuit output-width bound `slotOutBound κ param msgLen sizeBound`. -/
  slotOutBound : (κ : ℕ) → Param → (msgLen sizeBound : ℕ) → ℕ
  /-- Randomized input encoding `InpEncode(1^κ, param, msg)` producing `Q` input shares. -/
  share : (κ : ℕ) → Param → (msg : List Bool) → ProbComp (List (List Bool))
  /-- Randomized function encoding `FuncEncode(1^κ, param, C)` producing `Q` slot circuits and
  public reconstruction metadata `recAux`. -/
  splitCircuit : (κ : ℕ) → Param → (C : MultiBoolCircuit) → ProbComp CircuitSplit
  /-- Deterministic decoding `Decode(1^κ, param, recAux, [y_0, ..., y_{Q-1}])`. -/
  reconstruct : (κ : ℕ) → Param → (recAux : List Bool) → (evalShares : List (List Bool)) →
    List Bool

namespace CircuitSetHSS
variable (H : CircuitSetHSS)

/-- Uniform strict-PPT efficiency of a parameterized `CircuitSetHSS` scheme. -/
structure IsPPT : Prop where
  /-- `decParam` is computable in polynomial time. -/
  decParam_poly : ComputableInPolyTime H.decParam encBits H.encParam
  /-- `setup` (`SetGen`) is uniform strict PPT. -/
  setup_ppt : IsPPTOn encUnary H.encParam H.setup
  /-- `numShares` is computable in unary polynomial time. -/
  numShares_poly : ComputableInPolyTime (fun p : ℕ × H.Param => H.numShares p.1 p.2)
    (encProd encUnary H.encParam) encUnary
  /-- `shareLen` is computable in unary polynomial time. -/
  shareLen_poly : ComputableInPolyTime
    (fun p : (ℕ × H.Param) × ℕ => H.shareLen p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary H.encParam) encUnary) encUnary
  /-- `slotSizeBound` is computable in unary polynomial time. -/
  slotSizeBound_poly : ComputableInPolyTime
    (fun p : FESetupInput × H.Param => H.slotSizeBound p.1.secParam p.2 p.1.msgLen p.1.sizeBound)
    (encProd encFESetupInput H.encParam) encUnary
  /-- `slotOutBound` is computable in unary polynomial time. -/
  slotOutBound_poly : ComputableInPolyTime
    (fun p : FESetupInput × H.Param => H.slotOutBound p.1.secParam p.2 p.1.msgLen p.1.sizeBound)
    (encProd encFESetupInput H.encParam) encUnary
  /-- `share` (`InpEncode`) is uniform strict PPT. -/
  share_ppt : IsPPTOn (encProd (encProd encUnary H.encParam) encBits) (encList encBits)
    (fun p => H.share p.1.1 p.1.2 p.2)
  /-- `splitCircuit` (`FuncEncode`) is uniform strict PPT. -/
  splitCircuit_ppt : IsPPTOn (encProd (encProd encUnary H.encParam) encMultiBoolCircuit)
    encCircuitSplit (fun p => H.splitCircuit p.1.1 p.1.2 p.2)
  /-- `reconstruct` (`Decode`) is deterministic polynomial time. -/
  reconstruct_poly : ComputableInPolyTime
    (fun p : (ℕ × H.Param) × (List Bool × List (List Bool)) =>
      H.reconstruct p.1.1 p.1.2 p.2.1 p.2.2)
    (encProd (encProd encUnary H.encParam) (encProd encBits (encList encBits))) encBits

/-- Every supported share tuple under any supported `param ← H.setup κ` has length
`H.numShares κ param` with each share of length `H.shareLen κ param msg.length`. -/
@[expose] def HasShareShape : Prop :=
  ∀ (κ : ℕ) (param : H.Param), param ∈ (ProbComp.eval (H.setup κ)).support →
    ∀ (msg : List Bool) (sh : List (List Bool)),
      sh ∈ (ProbComp.eval (H.share κ param msg)).support →
        sh.length = H.numShares κ param ∧ ∀ s ∈ sh, s.length = H.shareLen κ param msg.length

/-- Exact multi-output functional correctness of a parameterized `CircuitSetHSS` scheme. -/
structure Correct : Prop where
  /-- Supported shares match `numShares` and `shareLen`. -/
  share_spec : H.HasShareShape
  /-- Supported splits have `numShares` slot circuits respecting `shareLen`, `slotSizeBound`,
  and `slotOutBound`. -/
  split_spec : ∀ (κ sizeBound : ℕ) (param : H.Param),
    param ∈ (ProbComp.eval (H.setup κ)).support →
    ∀ (C : MultiBoolCircuit), C.circuit.size ≤ sizeBound →
    ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
      sp.slotCircuits.length = H.numShares κ param ∧
      ∀ fi ∈ sp.slotCircuits,
        fi.numInputs = H.shareLen κ param C.numInputs ∧
        fi.circuit.size ≤ H.slotSizeBound κ param C.numInputs sizeBound ∧
        fi.numOutputs ≤ H.slotOutBound κ param C.numInputs sizeBound
  /-- Evaluating each slot circuit on its share and reconstructing yields `C.evalList msg`. -/
  reconstruct_eval : ∀ (κ : ℕ) (param : H.Param),
    param ∈ (ProbComp.eval (H.setup κ)).support →
    ∀ (C : MultiBoolCircuit) (msg : List Bool), msg.length = C.numInputs →
    ∀ sh ∈ (ProbComp.eval (H.share κ param msg)).support,
    ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
      H.reconstruct κ param sp.recAux
          (List.zipWith MultiBoolCircuit.evalList sp.slotCircuits sh) =
        C.evalList msg

/-- Compact parameter bounds sufficient to preserve `CompactSKFE.HasSublinearCiphertext`. -/
structure HasCompactParams : Prop where
  /-- Slot count `Q(κ, param)` is polynomially bounded in `κ` over supported `param`. -/
  numShares_poly : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ κ param, param ∈ (ProbComp.eval (H.setup κ)).support → H.numShares κ param ≤ p κ
  /-- Share bit-length is polynomially bounded in `κ + msgLen`, independent of `sizeBound`. -/
  shareLen_poly : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ κ param msgLen, param ∈ (ProbComp.eval (H.setup κ)).support →
      H.shareLen κ param msgLen ≤ p (κ + msgLen)
  /-- Per-slot circuit gate-count bound grows at most linearly in `sizeBound + 1`. -/
  slotSizeBound_linear : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ κ param msgLen sizeBound, param ∈ (ProbComp.eval (H.setup κ)).support →
      H.slotSizeBound κ param msgLen sizeBound + 1 ≤ p (κ + msgLen) * (sizeBound + 1)
  /-- Per-slot output-width bound grows at most linearly in `sizeBound + 1`. -/
  slotOutBound_linear : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ κ param msgLen sizeBound, param ∈ (ProbComp.eval (H.setup κ)).support →
      H.slotOutBound κ param msgLen sizeBound + 1 ≤ p (κ + msgLen) * (sizeBound + 1)
  /-- Supported shares match `numShares` and `shareLen`. -/
  share_spec : H.HasShareShape

end CircuitSetHSS

end Cslib.Crypto.Obfuscation.FE.Amplify
