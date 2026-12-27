/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Tactic.RealizePPT

/-!
# Case Analysis on Composed Network Queries

`WordPort.hetMultiNet net subNet` encodes the queries of a composed protocol: a query of its outer
network, or a query of one of its `m` subroutine networks. An oracle-PPT program reading such a
query can be certified one summand at a time, which is what adversaries and simulators attacking a
composed protocol need.

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_of_hetMultiNet_snd`: certify a program with a composed
  query as second input from its restriction to outer queries and to each subroutine's queries.
* `Cslib.Crypto.Protocols.UC.computable_hetMultiNet_reply_outer`,
  `Cslib.Crypto.Protocols.UC.computable_hetMultiNet_reply_sub`: tagging replies.

This is library infrastructure for strict PPT in this library's word-port UC model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Case analysis on a composed network query as second input of an oracle-PPT program. -/
theorem isOraclePPTOn_of_hetMultiNet_snd {Op α δ : Type} [DecidableEq Op] [Finite Op] {m : ℕ}
    {NetQ NetR : Type} {SubQ SubR : Fin m → Type} {net : WordPort NetQ NetR}
    {subNet : (j : Fin m) → WordPort (SubQ j) (SubR j)} {ea : α ↪ List Bool} {ed : δ ↪ List Bool}
    {f : α × HetMultiNetQ m NetQ SubQ → FunctionOracleComp Op δ}
    (houter : IsOraclePPTOn (encProd ea net.query) ed fun p => f (p.1, .outer p.2))
    (hsub : ∀ j, IsOraclePPTOn (encProd ea (subNet j).query) ed fun p => f (p.1, .sub j p.2)) :
    IsOraclePPTOn (encProd ea (net.hetMultiNet subNet).query) ed f := by
  have hfst := ComputableInPolyTime.fst ea encBits
  have htail : ComputableInPolyTime (fun x : α × List Bool => x.2.tail) (encProd ea encBits)
      encBits := by realize_ppt
  have hno := houter.preprocess (hfst.prod (net.queryDecoder.computableInPolyTime.comp htail))
  have hyes : IsOraclePPTOn (encProd ea encBits) ed fun x : α × List Bool =>
      f (x.1, if hm : 0 < m then
        let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        let j := (Decoder.finite (Fin m)).decode (undelimit x.2.tail)
        .sub j ((subNet j).queryDecoder.decode (dropDelimited x.2.tail))
      else .outer (net.queryDecoder.decode [])) := by
    by_cases hm : 0 < m
    · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hfin := (Decoder.finite (Fin m)).computableInPolyTime
      have hdrop : ComputableInPolyTime (fun x : α × List Bool => dropDelimited x.2.tail)
          (encProd ea encBits) encBits := by realize_ppt
      refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Fin m))
        (tag := fun x : α × List Bool => (Decoder.finite (Fin m)).decode (undelimit x.2.tail))
        (branch := fun j x => f (x.1, .sub j ((subNet j).queryDecoder.decode
          (dropDelimited x.2.tail)))) (by realize_ppt) fun j => ?_).of_eq fun x => by
            simp only [dite_eq_left hm]
      exact (hsub j).preprocess
        (hfst.prod ((subNet j).queryDecoder.computableInPolyTime.comp hdrop))
    · simp only [dite_eq_right hm]
      exact houter.preprocess (hfst.prod (.const _))
  have hword : IsOraclePPTOn (encProd ea encBits) ed fun x : α × List Bool =>
      f (x.1, (net.hetMultiNet subNet).queryDecoder.decode x.2) := by
    refine (IsOraclePPTOn.cond (condition := fun x : α × List Bool => x.2.headD false)
      (by realize_ppt) hyes hno).of_eq fun x => ?_
    dsimp only [WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
      Decoder.map, Equiv.coe_fn_symm_mk]
    cases x.2.headD false
    · rfl
    · by_cases hm : 0 < m
      · simp only [dite_eq_left hm]; rfl
      · simp only [dite_eq_right hm]; rfl
  have hprep : ComputableInPolyTime
      (fun x : α × HetMultiNetQ m NetQ SubQ => (x.1, (net.hetMultiNet subNet).query x.2))
      (encProd ea (net.hetMultiNet subNet).query) (encProd ea encBits) := .of_eq fun _ => rfl
  exact (hword.preprocess hprep).of_eq fun x => by
    dsimp only [Function.comp_apply]
    rw [(net.hetMultiNet subNet).queryDecoder.decode_enc]

/-- Tagging a reply of the outer network as a composed reply is computable in polynomial time. -/
theorem computable_hetMultiNet_reply_outer {m : ℕ} {NetQ NetR : Type} {SubQ SubR : Fin m → Type}
    (net : WordPort NetQ NetR) (subNet : (j : Fin m) → WordPort (SubQ j) (SubR j)) :
    ComputableInPolyTime (fun r : NetR => (.inl r : NetR ⊕ ((j : Fin m) × SubR j))) net.reply
      (net.hetMultiNet subNet).reply := by
  have hr : ComputableInPolyTime net.reply net.reply encBits := .of_eq fun _ => rfl
  exact (by realize_ppt : ComputableInPolyTime (fun r => false :: net.reply r) net.reply
    encBits).of_enc_eq fun _ => rfl

/-- Tagging a reply of the `j`-th subroutine network as a composed reply is computable in polynomial
time. -/
theorem computable_hetMultiNet_reply_sub {m : ℕ} {NetQ NetR : Type} {SubQ SubR : Fin m → Type}
    (net : WordPort NetQ NetR) (subNet : (j : Fin m) → WordPort (SubQ j) (SubR j)) (j : Fin m) :
    ComputableInPolyTime (fun r : SubR j => (.inr ⟨j, r⟩ : NetR ⊕ ((j : Fin m) × SubR j)))
      (subNet j).reply (net.hetMultiNet subNet).reply := by
  have hr : ComputableInPolyTime (subNet j).reply (subNet j).reply encBits := .of_eq fun _ => rfl
  have hj : ComputableInPolyTime (fun _ : SubR j => j) (subNet j).reply (encFinite (Fin m)) :=
    .const j
  exact (by realize_ppt : ComputableInPolyTime
    (fun r => true :: encProd (encFinite (Fin m)) encBits (j, (subNet j).reply r))
    (subNet j).reply encBits).of_enc_eq fun _ => rfl

end Cslib.Crypto.Protocols.UC

end
