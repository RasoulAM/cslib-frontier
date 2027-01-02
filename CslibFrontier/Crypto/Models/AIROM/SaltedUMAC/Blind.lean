/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.AXUCylinder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Information-Theoretic Tag-Oracle Bound for Nonce-Based UMAC

This module proves the ideal-pad Wegman-Carter-Shoup / UMAC unforgeability bound for an adaptive
`q`-signing-query nonce-respecting adversary interacting with a fresh uniform `(kh, fPad)` slice
`(kh <- uniformOfFintype KH, fPad <- uniformOracle N Tag)`.

Because `SaltedUMAC` masks the universal-hash digest additively (`h kh m + fPad nonce`) in an
additive group `Tag`, a forgery at a reused signing nonce reduces to predicting a hash
difference (`IsDeltaUniversalHash`) whereas a forgery at a fresh nonce requires guessing an
independent uniform pad (`1 / |Tag|`). The proof works for an arbitrary message type `M` with
`[DecidableEq M]` (no `[Finite M]` hypothesis), reusing the shared additive-mask cylinder lemmas
from `CslibFrontier.Crypto.Models.AIROM.AXUCylinder`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedUMAC.UmacLogEntry`: recorded signing query `(msg, nonce, tag)`.
* `Cslib.Crypto.AIROM.SaltedUMAC.blindUmacTagLoop`: adaptive `r`-signing-query nonce-respecting
  ideal-pad UMAC EUF-CMA loop against a direct `N -> Tag` pad oracle.

## Main results

* `Cslib.Crypto.AIROM.SaltedUMAC.blindUmacTagLoop_prob_le`: any adaptive `q`-signing-query
  nonce-respecting adversary succeeds against uniform `(kh, fPad)` with probability at most
  `max eps (1 / |Tag|)`.
-/

namespace Cslib.Crypto.AIROM.SaltedUMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- A logged nonce-respecting signing query `(msg, nonce, tag)`. -/
public structure UmacLogEntry (M N Tag : Type) where
  /-- Queried message. -/
  msg : M
  /-- Fresh nonce used for this signing query. -/
  nonce : N
  /-- Returned authentication tag `h kh msg + pad nonce`. -/
  tag : Tag

/-- Adaptive `r`-signing-query nonce-respecting ideal-pad UMAC EUF-CMA loop against a direct
`N -> Tag` pad oracle, driven by an arbitrary randomized round stepper `step`. -/
@[expose] public noncomputable def blindUmacTagLoop
    {KH M N Tag State : Type} [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (kh : KH)
    (step : Option (State × Option Tag) → ProbComp ((M × N × State) ⊕ (M × N × Tag))) :
    ℕ → List (UmacLogEntry M N Tag) → Option (State × Option Tag) →
      ProbOracleComp (fun _ : N => Tag) Bool
  | r, log, st => do
    match ← ProbOracleComp.sample (step st) with
    | Sum.inr (m, nonce, tag) =>
      let pad ← ProbOracleComp.query nonce
      return decide ((m, nonce) ∉ log.map (fun e => (e.msg, e.nonce)) ∧ h kh m + pad = tag)
    | Sum.inl (m, nonce, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if nonce ∈ log.map UmacLogEntry.nonce then
          blindUmacTagLoop h kh step r' log (some (st', none))
        else
          let pad ← ProbOracleComp.query nonce
          blindUmacTagLoop h kh step r' (⟨m, nonce, h kh m + pad⟩ :: log)
            (some (st', some (h kh m + pad)))

section CylinderBound

variable {KH M N Tag State : Type}

private theorem umacAvgCyl_blindTagLoop_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (step : Option (State × Option Tag) → ProbComp ((M × N × State) ⊕ (M × N × Tag))) :
    ∀ (r : ℕ) (log : List (UmacLogEntry M N Tag)) (st : Option (State × Option Tag)),
      axuAvgCyl h UmacLogEntry.msg UmacLogEntry.nonce UmacLogEntry.tag log
          (fun kh => blindUmacTagLoop h kh step r log st) ≤
        max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
          (1 / (Fintype.card Tag : ℝ) ^ (log.map UmacLogEntry.nonce).toFinset.card)
  | r, log, st => by
    unfold blindUmacTagLoop
    refine axuAvgCyl_sample_le h UmacLogEntry.msg UmacLogEntry.nonce UmacLogEntry.tag
      log _ _ fun resp => ?_
    cases resp with
    | inr p =>
      rcases p with ⟨m, nonce, tag⟩
      convert axuAvgCyl_forge_le h hAXU UmacLogEntry.msg UmacLogEntry.nonce UmacLogEntry.tag
        log m nonce tag ((m, nonce) ∉ log.map (fun e => (e.msg, e.nonce)))
        (fun e he hnonce hmsg _ hnot =>
          hnot (List.mem_map.mpr ⟨e, he, by rw [hmsg, hnonce]⟩))
    | inl p =>
      rcases p with ⟨m, nonce, st'⟩
      cases r with
      | zero =>
        simp only [axuAvgCyl, cylinderAcc_pure_false, mul_zero, Finset.sum_const_zero]
        positivity
      | succ r' =>
        by_cases hmem : nonce ∈ log.map UmacLogEntry.nonce
        · simp only [hmem, ↓reduceIte]
          exact umacAvgCyl_blindTagLoop_le h hAXU step r' log (some (st', none))
        · have hnotJ : nonce ∉ (log.map UmacLogEntry.nonce).toFinset := by simpa using hmem
          simp only [hmem, ↓reduceIte]
          rw [axuAvgCyl_fresh_eq h UmacLogEntry.msg UmacLogEntry.nonce UmacLogEntry.tag log m nonce
            (fun t => ⟨m, nonce, t⟩) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hnotJ
            (fun kh tag => blindUmacTagLoop h kh step r' (⟨m, nonce, tag⟩ :: log)
              (some (st', some tag)))]
          refine (Finset.sum_le_sum fun t _ =>
            (umacAvgCyl_blindTagLoop_le h hAXU step r' _ _).trans_eq (by
              rw [List.map_cons, List.toFinset_cons, Finset.card_insert_of_notMem hnotJ])).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          exact le_of_eq (by field_simp [Fintype.card_ne_zero])

/-- **Ideal-Pad Nonce-Respecting UMAC Forgery Bound.** Under a uniform hash key
`kh <- uniformOfFintype KH` and uniform nonce pad oracle `fPad <- uniformOracle N Tag`, any
`q`-signing-query nonce-respecting adaptive adversary `step` forges with probability at most
`max eps (1 / |Tag|)` whenever `h` is `eps`-Delta-universal. -/
public theorem blindUmacTagLoop_prob_le
    [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (step : Option (State × Option Tag) → ProbComp ((M × N × State) ⊕ (M × N × Tag)))
    (q : ℕ) :
    ∑ kh : KH, (PMF.uniformOfFintype KH kh).toReal *
      ∑ fPad : N → Tag, (uniformOracle N Tag fPad).toReal *
        Pr[(blindUmacTagLoop h kh step q [] none).run fun iv => pure (fPad iv)] ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  simpa only [axuAvgCyl, List.map_nil, List.toFinset_nil, Finset.card_empty, pow_zero, div_one,
    mul_one, cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal] using
    umacAvgCyl_blindTagLoop_le h hAXU step q [] none

end CylinderBound

end Cslib.Crypto.AIROM.SaltedUMAC
