/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMDBasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMDWeight

import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.UniformExtend

/-!
# Single-Compression HMAC-MD Indifferentiability

This module proves query-bounded indifferentiability of the single-compression HMAC-style
Merkle-Damgard construction `hmacMDConstruction` over arbitrary block lists `List B` (not required
to be prefix-free), using a single base `iv : H`, distinct domain-separation pads `ipad != opad`,
and an injective digest embedding `embed : H -> B` with partial inverse `embedInv`
(background: [CoronDodisMalinaudPuniya2005] and Dodis, Ristenpart, Steinberger, and Tessaro).

For any distinguisher `D` of compression-call cost at most `Q` (`hmacMDCost`), the distinguishing
advantage against the explicit tree-tracking simulator `simHMACMD iv ipad opad embedInv` is at most
`3 * Q^2 / (2 * |H|)`. We also deduce the `(qH, L, qF)` budget corollary with
`Q = qH * (L + 3) + qF`.

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers and simulators are arbitrary
  probabilistic oracle programs (`ProbOracleComp`) with no computational runtime bounds.
* **Simulator query bound (no runtime bound):** `simHMACMD` is `noncomputable` and carries no
  computational runtime bound; `simHMACMD_queryBounded` certifies only
  `(simHMACMD iv ipad opad embedInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query
  **per `P`-call**, ignoring private uniform draws).
* **Domain separation assumption:** Requires `ipad != opad` and an exact partial inverse
  `embedInv : B -> Option H` satisfying `embedInv b = some h <-> embed h = b` (which entails
  injectivity of `embed` and therefore `|H| <= |B|`).
* **Collision constant `3/2`:** Because `embedInv`-decoded blocks are included in the touched-value
  check (so a fresh `ivIn` cannot collide with a previously queried outer block `embed ivIn`), each
  fresh compression query incurs collision probability at most `(3 * |table| + 1) / |H|`, giving the
  upper bound `3 * Q^2 / (2 * |H|)`.
* **Citation status:** `[CoronDodisMalinaudPuniya2005]` is cited as background from bibliographic
  metadata only; no internal theorem, section, or page locators are claimed.

## Main results

* `Cslib.Crypto.indiffAdvantage_hmacMD_le`: query-bounded indifferentiability bound
  `3 * Q^2 / (2 * |H|)` for `hmacMDConstruction` over arbitrary `List B`.
* `Cslib.Crypto.indiffAdvantage_hmacMD_budget_le`: instantiation for `qH` hash queries of at most
  `L` blocks each and `qF` compression queries (`Q = qH * (L + 3) + qF`).

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgard Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open Cslib.Crypto.Internal
open scoped ENNReal


/-! ### Main indifferentiability bounds -/

open scoped Classical in
/-- Query-bounded indifferentiability of single-compression HMAC-style Merkle-Damgard
(`hmacMDConstruction`) over arbitrary block lists `List B` (not required to be prefix-free):
given distinct pads `ipad != opad` and an exact partial inverse `embedInv` for `embed : H -> B`,
every distinguisher `D` of compression-call cost at most `Q` (`hmacMDCost`) has distinguishing
advantage at most `3 * Q^2 / (2 * |H|)` against `simHMACMD iv ipad opad embedInv`.

Here `simHMACMD` is `noncomputable` and carries no computational runtime bound, only
`QueryBounded 1` (`simHMACMD_queryBounded`). Background: [CoronDodisMalinaudPuniya2005] and
Dodis, Ristenpart, Steinberger, and Tessaro. -/
theorem indiffAdvantage_hmacMD_le {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    (iv : H) (ipad opad : B) (hpad : ipad ≠ opad)
    (embed : H → B) (embedInv : B → Option H)
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (D : IndiffDistinguisher (List B) H (H × B) H) (Q : ℕ)
    (hQ : D.CostBounded hmacMDCost Q) :
    indiffAdvantage (hmacMDConstruction iv ipad opad embed) (indiffEagerUniformFunc (H × B) H)
      (indiffLazyUniformRO (List B) H) (simHMACMD iv ipad opad embedInv) D ≤
      3 * (Q : ℝ) ^ 2 / (2 * Fintype.card H) := by
  have hbad : (hmacMDCoupledRun iv ipad opad embed embedInv D).toOuterMeasure {x | x.2.bad = true} ≤
      ((3 * Q ^ 2 : ℕ) : ℝ≥0∞) * ((2 * Fintype.card H : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      hmacMDCoupledRun_bad_le iv ipad opad embed embedInv hQ
  have hc0 : ((2 * Fintype.card H : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := Fintype.card_pos (α := H); omega)
  have hB : (((3 * Q ^ 2 : ℕ) : ℝ≥0∞) * ((2 * Fintype.card H : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hc0)
  have h := indiffAdvantage_le_of_coupled_bound (hmacMDConstruction iv ipad opad embed)
    (PMF.uniformOfFintype (H × B → H)) (fun f p => f p)
    (indiffLazyUniformRO (List B) H) (simHMACMD iv ipad opad embedInv) D
    (hmacMDCoupledRun iv ipad opad embed embedInv D) (fun s => s.bad = true)
    (fun f s => ∀ p ∈ s.table, f p.1 = p.2)
    (fun f s => hmacMDConsistent iv ipad opad embed f s)
    (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length) hB
    (hmacMDCoupledRun_map_fst iv ipad opad embed embedInv D)
    (fun _ s hsupp hgood => by
      have hinv := (hmacMDCoupledRun_good_inv_and_done hpad hembedInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      rw [toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))])
    (fun _ s f hsupp hgood =>
      (hmacMDCoupledRun_good_inv_and_done hpad hembedInv D hsupp (Bool.eq_false_iff.mpr hgood)).2 f)
    (hmacMDCoupled_weighted_init hpad hembedInv D) hbad
  simpa [indiffEagerUniformFunc, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv,
    mul_assoc] using h

/-- Query-budget corollary of `indiffAdvantage_hmacMD_le`: for any distinguisher `D` making at most
`qH` hash queries of at most `L` blocks each and at most `qF` compression queries
(`Q = qH * (L + 3) + qF`), the distinguishing advantage against `simHMACMD iv ipad opad embedInv`
is at most `3 * (qH * (L + 3) + qF)^2 / (2 * |H|)`.

Here `simHMACMD` is `noncomputable` and carries no computational runtime bound, only
`QueryBounded 1` (`simHMACMD_queryBounded`). Background: [CoronDodisMalinaudPuniya2005] and
Dodis, Ristenpart, Steinberger, and Tessaro. -/
theorem indiffAdvantage_hmacMD_budget_le {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    (iv : H) (ipad opad : B) (hpad : ipad ≠ opad)
    (embed : H → B) (embedInv : B → Option H)
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (D : IndiffDistinguisher (List B) H (H × B) H)
    (qH L qF : ℕ)
    (hH : D.CostBounded indiffCountH qH)
    (hLen : ProbOracleComp.QueriesSatisfy (hmacMDPayloadLenLe L) D)
    (hF : D.CostBounded indiffCountP qF) :
    indiffAdvantage (hmacMDConstruction iv ipad opad embed) (indiffEagerUniformFunc (H × B) H)
      (indiffLazyUniformRO (List B) H) (simHMACMD iv ipad opad embedInv) D ≤
      3 * ((qH * (L + 3) + qF : ℕ) : ℝ) ^ 2 / (2 * Fintype.card H) := by
  have hcostH : D.CostBounded
      (fun | .inl (ms : List B) => ms.length + 3 | .inr _ => 0) (qH * (L + 3)) :=
    hH.mul_of_le_of_queriesSatisfy hLen fun
      | .inl _, _ | .inr (.inr _), _ => Nat.zero_le _
      | .inr (.inl ms), hlen => by
        change ms.length ≤ L at hlen
        simpa [indiffCountH] using Nat.add_le_add_right hlen 3
  have hQ : D.CostBounded hmacMDCost (qH * (L + 3) + qF) :=
    (hcostH.add hF).of_le fun q => by
      rcases q with _ | (_ | _) <;> simp [hmacMDCost, indiffCountP]
  exact indiffAdvantage_hmacMD_le iv ipad opad hpad embed embedInv hembedInv D
    (qH * (L + 3) + qF) hQ

/-! ### Closed non-vacuous witnesses -/

private abbrev WitnessH := Fin 16
private abbrev WitnessB := Fin 16 ⊕ Bool

private def witnessEmbedInv : WitnessB → Option WitnessH
  | .inl h => some h
  | .inr _ => none

private theorem witnessEmbedInv_spec (b : WitnessB) (h : WitnessH) :
    witnessEmbedInv b = some h ↔ Sum.inl h = b := by
  cases b <;> simp [witnessEmbedInv, eq_comm]

private example :
    (simHMACMD (0 : WitnessH) (Sum.inr false) (Sum.inr true) witnessEmbedInv).QueryBounded 1 :=
  simHMACMD_queryBounded _ _ _ _

private def witnessDistP :
    ProbOracleComp (IndiffSpec (List WitnessB) WitnessH (WitnessH × WitnessB) WitnessH) Bool := do
  let h ← indiffQueryP (HQuery := List WitnessB) (HDigest := WitnessH)
    ((0 : WitnessH), (Sum.inr false : WitnessB))
  return decide (h = 0)

private def witnessDistH :
    ProbOracleComp (IndiffSpec (List WitnessB) WitnessH (WitnessH × WitnessB) WitnessH) Bool := do
  let h ← indiffQueryH (PQuery := WitnessH × WitnessB) (PResp := WitnessH) ([] : List WitnessB)
  return decide (h = 0)

private example :
    indiffAdvantage (hmacMDConstruction (0 : WitnessH) (Sum.inr false) (Sum.inr true) Sum.inl)
      (indiffEagerUniformFunc (WitnessH × WitnessB) WitnessH)
      (indiffLazyUniformRO (List WitnessB) WitnessH)
      (simHMACMD (0 : WitnessH) (Sum.inr false) (Sum.inr true) witnessEmbedInv)
      witnessDistP ≤ 3 / 32 := by
  have hQ : IndiffDistinguisher.CostBounded
      (hmacMDCost (H := WitnessH) (B := WitnessB)) witnessDistP 1 := by
    unfold witnessDistP indiffQueryP IndiffDistinguisher.CostBounded
    exact ((ProbOracleComp.isCostBounded_query (spec := IndiffSpec (List WitnessB) WitnessH
      (WitnessH × WitnessB) WitnessH) hmacMDCost
      (Sum.inr (0, Sum.inr false))).mono (m := 1) le_rfl).bind fun h =>
        .pure (decide (h = 0)) 0
  refine (indiffAdvantage_hmacMD_le 0 (Sum.inr false) (Sum.inr true) (by decide)
    Sum.inl witnessEmbedInv witnessEmbedInv_spec witnessDistP 1 hQ).trans_eq ?_
  norm_num

private example :
    indiffAdvantage (hmacMDConstruction (0 : WitnessH) (Sum.inr false) (Sum.inr true) Sum.inl)
      (indiffEagerUniformFunc (WitnessH × WitnessB) WitnessH)
      (indiffLazyUniformRO (List WitnessB) WitnessH)
      (simHMACMD (0 : WitnessH) (Sum.inr false) (Sum.inr true) witnessEmbedInv)
      witnessDistH ≤ 27 / 32 := by
  have hH : IndiffDistinguisher.CostBounded indiffCountH witnessDistH 1 := by
    unfold witnessDistH indiffQueryH IndiffDistinguisher.CostBounded
    exact ((ProbOracleComp.isCostBounded_query (spec := IndiffSpec (List WitnessB) WitnessH
      (WitnessH × WitnessB) WitnessH) indiffCountH
      (Sum.inl ([] : List WitnessB))).mono (m := 1) le_rfl).bind fun h =>
        .pure (decide (h = 0)) 0
  have hLen : ProbOracleComp.QueriesSatisfy (hmacMDPayloadLenLe 0) witnessDistH := by
    unfold witnessDistH indiffQueryH
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨by simp [hmacMDPayloadLenLe], fun _ => OracleComp.QueriesSatisfy.pure _⟩
  have hF : IndiffDistinguisher.CostBounded indiffCountP witnessDistH 0 := by
    unfold witnessDistH indiffQueryH IndiffDistinguisher.CostBounded
    exact ((ProbOracleComp.isCostBounded_query (spec := IndiffSpec (List WitnessB) WitnessH
      (WitnessH × WitnessB) WitnessH) indiffCountP
      (Sum.inl ([] : List WitnessB))).mono (m := 0) le_rfl).bind fun h =>
        .pure (decide (h = 0)) 0
  refine (indiffAdvantage_hmacMD_budget_le 0 (Sum.inr false) (Sum.inr true) (by decide)
    Sum.inl witnessEmbedInv witnessEmbedInv_spec witnessDistH 1 0 0 hH hLen hF).trans_eq ?_
  norm_num

end Cslib.Crypto
