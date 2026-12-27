/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Tactic.RealizePPT

/-!
# Efficiency of the small-domain programmable PRF (Figure 2 on GGM)

Figure 2 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] on GGM
(`Cslib.Crypto.GGM.smallDomainPRF`) is strict PPT (`ProgrammablePRF.IsPPT`): its domain test and
its four algorithms run in uniform polynomial time. Evaluation reads the bins of all
`2 ^ ballBits n` balls, so their number must be polynomially bounded; bins are handled in binary,
so the number of bins need not be.

## Deviations from Section 5.1

* **Strict PPT instead of a running time.** The paper states that `Eval`, `PEval` and `Prog` take
  `O(m · log n) · T_PRG(λ)` time. Here only strict PPT is proved; with the padded GGM tree of
  `smallDomainPRF`, evaluating a ball costs `max n (ballBits n)` generator calls instead of
  `log m`.

## Main results

* `Cslib.Crypto.GGM.smallDomainPRF_isPPT`: `smallDomainPRF` satisfies `ProgrammablePRF.IsPPT` for
  a generator computable in polynomial time.
* `Cslib.Crypto.GGM.computableInPolyTime_smallDomainValid`,
  `Cslib.Crypto.GGM.isPPTOn_smallDomainGen`, `Cslib.Crypto.GGM.computableInPolyTime_binParity`:
  the domain test, key generation and the parity of the load of a bin, which the pseudorandomness
  reduction runs.
* `Cslib.Crypto.computableInPolyTime_two_pow_unary`: a polynomially bounded power of two, such as
  the number of balls, in unary.
* `Cslib.Crypto.GGM.computableInPolyTime_padTo`, `Cslib.Crypto.GGM.computableInPolyTime_leafBin`,
  `Cslib.Crypto.GGM.computableInPolyTime_shiftBin`: padding a ball, reading the bin of a leaf and
  shifting it by the offset.

## Implementation notes

The certificates are found by `polytime`, `realize_ppt` and `ppt`, with
`Cslib.Complexity.binaryWord_polyTime` registered locally for `fun_prop`. Two steps are explicit:
the number of balls `2 ^ ballBits n` is computed in binary and converted to unary under its
polynomial bound (`ComputableInPolyTime.binary_to_unary_bounded`), and a sampled index, a binary
number below the unary number of balls in the bin, is converted to unary by taking a minimum
(`ComputableInPolyTime.binary_min_unary'`).

The certificate of the capped rejection sampler (`Cslib.Probability.isPPTOn_sampleSeededTrials`)
has one output type for all inputs, while `ProbComp.sampleUniformFinTrials L` returns `Fin L`. The
proof for `punctureInBin` therefore runs the same rejection rule on natural numbers and reads the
ball list at that index, which gives the same program.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1, Figure 2.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-- A polynomially bounded power of two `2 ^ f n` is computable in unary from unary `n` when `f`
is. -/
theorem computableInPolyTime_two_pow_unary {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary)
    (hpow : PolynomiallyBounded fun n => 2 ^ f n) :
    ComputableInPolyTime (fun n => 2 ^ f n) encUnary encUnary := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hpow
  exact ComputableInPolyTime.binary_to_unary_bounded (by polytime)
    (bound := fun n => c * (n + 1) ^ d) (by fun_prop) hcd

end Cslib.Crypto

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString

attribute [local fun_prop] Cslib.Complexity.binaryWord_polyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Padding a computed word to a computed unary length is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_padTo {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => padTo (n a) (w a)) input encBits := by
  polytime [padTo]

/-- The bin of a computed leaf, in binary, is polynomial time in a unary number of bin bits. -/
@[fun_prop]
theorem computableInPolyTime_leafBin {binBits : α → ℕ} {leaf : α → List Bool}
    (hbinBits : ComputableInPolyTime binBits input encUnary)
    (hleaf : ComputableInPolyTime leaf input encBits) :
    ComputableInPolyTime (fun a => leafBin (binBits a) (leaf a)) input encNat := by
  polytime [leafBin]

/-- Shifting a computed binary bin by a computed offset is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_shiftBin {binBits bin : α → ℕ} {offset : α → List Bool}
    (hbinBits : ComputableInPolyTime binBits input encUnary)
    (hbin : ComputableInPolyTime bin input encNat)
    (hoffset : ComputableInPolyTime offset input encBits) :
    ComputableInPolyTime (fun a => shiftBin (binBits a) (bin a) (offset a)) input encNat := by
  unfold shiftBin
  realize_ppt

/-! ### The scheme -/

section Scheme

variable {generator : List Bool → List Bool} {binBits ballBits : ℕ → ℕ}

/-- The words of `k a` bits are listed in polynomial time when their number is computed in
unary. -/
@[local fun_prop]
private theorem computableInPolyTime_allWords {k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hcount : ComputableInPolyTime (fun a => 2 ^ k a) input encUnary) :
    ComputableInPolyTime (fun a => allWords (k a)) input (encList encBits) := by
  unfold allWords
  realize_ppt

/-- The balls in a bin are listed in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_ballsInBin
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hcount : ComputableInPolyTime (fun n => 2 ^ ballBits n) encUnary encUnary)
    {n : α → ℕ} {key offset : α → List Bool} {target : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hoffset : ComputableInPolyTime offset input encBits)
    (htarget : ComputableInPolyTime target input encNat) :
    ComputableInPolyTime
      (fun a => ballsInBin generator binBits ballBits (n a) (key a) (offset a) (target a))
      input (encList encBits) := by
  unfold ballsInBin
  realize_ppt

/-- The parity of the load of a bin is computable in polynomial time. -/
theorem computableInPolyTime_binParity
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    {n : α → ℕ} {key offset : α → List Bool} {target : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hoffset : ComputableInPolyTime offset input encBits)
    (htarget : ComputableInPolyTime target input encNat) :
    ComputableInPolyTime
      (fun a => binParity generator binBits ballBits (n a) (key a) (offset a) (target a))
      input encBool := by
  have hcount := computableInPolyTime_two_pow_unary hballBits hballs
  polytime [binParity]

/-- Evaluation of Figure 2 is computable in polynomial time. -/
private theorem computableInPolyTime_smallDomainEval
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hcount : ComputableInPolyTime (fun n => 2 ^ ballBits n) encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × SmallDomainKey × List Bool =>
        smallDomainEval generator binBits ballBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encSmallDomainKey encBits)) encBits := by
  polytime [smallDomainEval, binParity, paddingBit]

/-- The rejection rule of `ProbComp.sampleUniformFinTrials`, with indices as natural numbers. -/
private def natIndexSpec (L : ℕ) : BlockRejectionSpec ℕ where
  width := Nat.log 2 L + 1
  attempt w := if binaryValue w < L then some (binaryValue w) else none

private theorem decodeTrials_natIndexSpec (L t : ℕ) (w : List Bool) :
    (natIndexSpec L).decodeTrials t w =
      ((dyadicFinRejectionSpec L).decodeTrials t w).map Fin.val := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    have hwidth : (dyadicFinRejectionSpec L).width = (natIndexSpec L).width := rfl
    rw [BlockRejectionSpec.decodeTrials_succ, BlockRejectionSpec.decodeTrials_succ, hwidth]
    split_ifs with hlt
    · rfl
    · have htake : (w.take (Nat.log 2 L + 1)).length = Nat.log 2 L + 1 :=
        List.length_take_of_le (Nat.le_of_not_lt hlt)
      have hattempt : (natIndexSpec L).attempt (w.take (natIndexSpec L).width) =
          ((dyadicFinRejectionSpec L).attempt (w.take (natIndexSpec L).width)).map Fin.val := by
        simp only [natIndexSpec, dyadicFinRejectionSpec, finCutoffSpec, Fin.ofNat?, htake,
          beq_self_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      rw [hattempt, ih]
      cases (dyadicFinRejectionSpec L).attempt (w.take (natIndexSpec L).width) <;> rfl

/-- Reading a list at a uniform index from `ProbComp.sampleUniformFinTrials` is reading it at the
index decoded by `natIndexSpec`. -/
private theorem sampleUniformFinTrials_map_getElem {β : Type} (f : List Bool → β)
    (balls : List (List Bool)) (t : ℕ) :
    (do
      let index? ← ProbComp.sampleUniformFinTrials balls.length t
      pure (index?.map fun index => f balls[index])) =
      (fun j? => j?.map fun j => f (balls.getD j [])) <$>
        ProbComp.sampleSeededTrials (natIndexSpec balls.length) t := by
  simp only [ProbComp.sampleUniformFinTrials, ProbComp.sampleSeededTrials, bind_pure_comp,
    Functor.map_map]
  congr 1
  funext w
  simp only [decodeTrials_natIndexSpec, Option.map_map]
  congr 1
  funext index
  simp [List.getD_eq_getElem?_getD]

/-- `punctureInBin`, with the ball's index sampled by `natIndexSpec`. -/
private theorem punctureInBin_eq (n : ℕ) (key offset : List Bool) (target : ℕ) :
    punctureInBin generator binBits ballBits n key offset target =
      let balls := ballsInBin generator binBits ballBits n key offset target
      if balls = [] then pure none else
        (fun j? => j?.map fun j => ggmPunctureWord generator key (padTo n (balls.getD j []))) <$>
          ProbComp.sampleSeededTrials (natIndexSpec balls.length) n := by
  simp only [punctureInBin]
  split_ifs
  · rfl
  · exact sampleUniformFinTrials_map_getElem
      (fun b => ggmPunctureWord generator key (padTo n b)) _ n

/-- One attempt of `natIndexSpec` is polynomial time, with the index in unary. -/
private theorem computableInPolyTime_natIndexSpec_attempt {L : α → ℕ}
    (hL : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun p : α × List Bool => (natIndexSpec (L p.1)).attempt p.2)
      (encProd input encBits) (encSilentOption encUnary) := by
  have hmin : ComputableInPolyTime (fun p : α × List Bool => min (L p.1) (binaryValue p.2))
      (encProd input encBits) encUnary :=
    ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)
  convert (by realize_ppt : ComputableInPolyTime (fun p : α × List Bool =>
    if binaryValue p.2 < L p.1 then some (min (L p.1) (binaryValue p.2)) else none)
      (encProd input encBits) (encSilentOption encUnary)) using 2 with p
  simp only [natIndexSpec]
  split_ifs with h
  · rw [min_eq_right h.le]
  · rfl

/-- Puncturing at a uniform ball of a bin is strict PPT. -/
private theorem isPPTOn_punctureInBin
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hcount : ComputableInPolyTime (fun n => 2 ^ ballBits n) encUnary encUnary)
    {n : α → ℕ} {key offset : α → List Bool} {target : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hoffset : ComputableInPolyTime offset input encBits)
    (htarget : ComputableInPolyTime target input encNat) :
    IsPPTOn input (encSilentOption encPuncturedKeyWord)
      (fun a => punctureInBin generator binBits ballBits (n a) (key a) (offset a) (target a)) := by
  have hballs : ComputableInPolyTime
      (fun a => ballsInBin generator binBits ballBits (n a) (key a) (offset a) (target a))
      input (encList encBits) := by fun_prop
  have hsample := isPPTOn_sampleSeededTrials (trials := n)
    (spec := fun a => natIndexSpec
      (ballsInBin generator binBits ballBits (n a) (key a) (offset a) (target a)).length)
    hn (by polytime [natIndexSpec])
    (computableInPolyTime_natIndexSpec_attempt hballs.length_list')
  simp only [punctureInBin_eq]
  realize_ppt

/-- The domain test of Figure 2 is polynomial time. -/
theorem computableInPolyTime_smallDomainValid
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => (smallDomainPRF generator binBits ballBits).valid p.1 p.2)
      (encProd encUnary encBits) encBool := by
  realize_ppt [smallDomainPRF]

/-- Key generation of Figure 2 is strict PPT. -/
theorem isPPTOn_smallDomainGen (hbinBits : ComputableInPolyTime binBits encUnary encUnary) :
    IsPPTOn encUnary encSmallDomainKey (smallDomainPRF generator binBits ballBits).gen := by
  realize_ppt [smallDomainPRF]

/-- Programming of Figure 2 is strict PPT. -/
private theorem isPPTOn_smallDomainProg
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hcount : ComputableInPolyTime (fun n => 2 ^ ballBits n) encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits)))
      (encOption encSmallDomainProgKey)
      (fun q : ℕ × SmallDomainKey × List Bool × List Bool =>
        smallDomainProg generator binBits ballBits q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have _ := @isPPTOn_punctureInBin
  realize_ppt [smallDomainProg, smallDomainEval, binParity, paddingBit, specialBin]

/-- Programmed evaluation of Figure 2 is polynomial time. -/
private theorem computableInPolyTime_smallDomainPEval
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hcount : ComputableInPolyTime (fun n => 2 ^ ballBits n) encUnary encUnary) :
    ComputableInPolyTime
      (fun q : ℕ × SmallDomainProgKey × List Bool =>
        smallDomainPEval generator binBits ballBits q.1 q.2.1 q.2.2)
      (encProd encUnary (encProd encSmallDomainProgKey encBits)) encBits := by
  unfold smallDomainPEval puncturedParity paddingBit
  realize_ppt

/-- **Efficiency of Figure 2 on GGM** ([GhoshalZhouShiPeng2025], Section 5.1): for a generator
computable in polynomial time, bin and ball bits computable in unary and a polynomially bounded
number of balls, the domain test and the four algorithms of `smallDomainPRF` run in uniform
polynomial time. A secure generator `hgenerator : PseudorandomGenerator generator length` gives
the first hypothesis as `hgenerator.polyTime`.

Length schedule: points of `binBits n` bits other than the all-ones word, a length polynomial in
`n` because `binBits` is computable from unary to unary in polynomial time, and one output bit;
the number of bins `2 ^ binBits n` need not be polynomially bounded, because bins are handled in
binary. There is no error term. -/
theorem smallDomainPRF_isPPT (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    (smallDomainPRF generator binBits ballBits).IsPPT encSmallDomainKey encSmallDomainProgKey := by
  have hcount := computableInPolyTime_two_pow_unary hballBits hballs
  exact ⟨computableInPolyTime_smallDomainValid hbinBits, isPPTOn_smallDomainGen hbinBits,
    computableInPolyTime_smallDomainEval hgenerator hbinBits hballBits hcount,
    isPPTOn_smallDomainProg hgenerator hbinBits hballBits hcount,
    computableInPolyTime_smallDomainPEval hgenerator hbinBits hballBits hcount⟩

end Scheme

end Cslib.Crypto.GGM
