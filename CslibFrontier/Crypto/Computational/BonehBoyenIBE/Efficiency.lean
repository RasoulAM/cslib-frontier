/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Efficiency of the Boneh–Boyen `BB₁` selective-identity reduction

The Decision BDH distinguisher `bb1SelectiveToDBDH` of the selective-identity security reduction
of `BB₁` ([BonehBoyen2004]; [BonehShoup2023], Section 15.6) runs the selective adversary's
message and guessing stages against the simulated key oracle `bb1SimHandler`. This module shows
that it is a uniform strict PPT distinguisher whenever the adversary is uniform strict (oracle) PPT
and the `G_T` membership test is polynomial-time.

The simulated oracle answers each key query with one `sampleExp` draw and a fixed number of encoded
group operations, so its replies are polynomially bounded in the simulator data and the query; it
logs every queried word, adding storage linear in the query. These are the local bounds required by
efficient stateful oracle substitution (`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess`).

## Main results

* `computableInPolyTime_isCanonicalIdWord`: canonical identity words are decidable in polynomial
  time.
* `isPPT_bb1SelectiveToDBDH`: the Decision BDH reduction of `BB₁` is uniform strict PPT.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.6.1–15.6.2.
-/

public section

namespace Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped PairingGroupFamily Encryption

/-- Canonical identity words are decidable in polynomial time. -/
theorem computableInPolyTime_isCanonicalIdWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => isCanonicalIdWord p.1 p.2)
      (encProd encNat encBits) encBool := by
  polytime [isCanonicalIdWord]

@[local fun_prop]
private theorem computableInPolyTime_isCanonicalIdWord_fun {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → List Bool} (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => isCanonicalIdWord (q a) (w a)) encIn encBool :=
  computableInPolyTime_isCanonicalIdWord.comp (hq.prod hw)

variable (P : PairingGroupFamily)

private noncomputable def bb1SimReply (c : BB1SimCaller P) (w : List Bool) : ProbComp (List Bool) :=
  if isCanonicalIdWord (P.G₀.order c.groupParameters) w && !(w == c.target) &&
      (bb1SimBase P c w != P.G₀.encode c.groupParameters 0) then
    (fun r => bb1SimKeyWord P c w r) <$> P.G₀.sampleExp c.secParam c.groupParameters
  else pure []

private theorem bb1SimHandler_eq (c : BB1SimCaller P) (request : Unit × List Bool)
    (log : List (List Bool)) :
    bb1SimHandler P c request log =
      (fun r => (r, request.2 :: log)) <$> bb1SimReply P c request.2 := by
  unfold bb1SimHandler bb1SimReply
  split_ifs <;> simp

private theorem computableInPolyTime_bb1SimBase :
    ComputableInPolyTime (fun p : BB1SimCaller P × List Bool => bb1SimBase P p.1 p.2)
      (encProd (encBB1SimCaller P) encBits) encBits := by
  have _ : ComputableInPolyTime
      (fun p : BB1SimCaller P × List Bool =>
        bb1DiffNat (P.G₀.order p.1.groupParameters) p.2 p.1.target)
      (encProd (encBB1SimCaller P) encBits) encNat := by
    realize_ppt [bb1DiffNat]
  realize_ppt [bb1SimBase]

private theorem computableInPolyTime_bb1SimKeyWord :
    ComputableInPolyTime (fun p : BB1SimCaller P × List Bool × ℕ => bb1SimKeyWord P p.1 p.2.1 p.2.2)
      (encProd (encBB1SimCaller P) (encProd encBits encNat)) encBits := by
  have _ : ComputableInPolyTime
      (fun p : BB1SimCaller P × List Bool × ℕ => bb1SimBase P p.1 p.2.1)
      (encProd (encBB1SimCaller P) (encProd encBits encNat)) encBits :=
    (computableInPolyTime_bb1SimBase P).comp
      (ComputableInPolyTime.id'.fst'.prod ComputableInPolyTime.id'.snd'.fst')
  have _ : ComputableInPolyTime
      (fun p : BB1SimCaller P × List Bool × ℕ =>
        bb1InvNat (P.G₀.order p.1.groupParameters) p.2.1 p.1.target)
      (encProd (encBB1SimCaller P) (encProd encBits encNat)) encNat := by
    unfold bb1InvNat
    exact PrimeOrderGroupFamily.computableInPolyTime_extractNat
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  dsimp only [bb1SimKeyWord]
  exact (by realize_ppt : ComputableInPolyTime _ _ (encBB1SK P)).encoding_comp

private theorem isPPTOn_bb1SimReply :
    IsPPTOn (encProd (encBB1SimCaller P) encBits) encBits
      (fun p : BB1SimCaller P × List Bool => bb1SimReply P p.1 p.2) := by
  have _ := computableInPolyTime_bb1SimBase P
  have _ := computableInPolyTime_bb1SimKeyWord P
  realize_ppt [bb1SimReply]

@[local fun_prop]
private theorem isPPTOn_run_bb1SimHandler {β γ : Type} {encIn : γ ↪ List Bool}
    {output : β ↪ List Bool} {program : ℕ → List Bool → List Bool → FunctionOracleComp Unit β}
    (hprogram : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) output
      (fun p => program p.1 p.2.1 p.2.2))
    {caller : γ → BB1SimCaller P} {st word : γ → List Bool} {initLog : γ → List (List Bool)}
    (hcaller : ComputableInPolyTime caller encIn (encBB1SimCaller P))
    (hst : ComputableInPolyTime st encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits)
    (hlog : ComputableInPolyTime initLog encIn (encList encBits)) :
    IsPPTOn encIn (encProd output (encList encBits))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1SimHandler P (caller a)))
        (program (caller a).secParam (st a) (word a))).run (initLog a)) := by
  obtain ⟨cR, dR, hR⟩ := (isPPTOn_bb1SimReply P).length_le
  let resources (a : γ) (w : List Bool) : ℕ :=
    cR * ((encProd (encBB1SimCaller P) encBits (caller a, w)).length + 1) ^ dR + 2 * w.length + 2
  have _ := isPPTOn_bb1SimReply P
  have hhandler : IsPPTOn (encHandlerCall encIn (encFinEnum Unit) (encList encBits))
      (encProd encBits (encList encBits))
      (fun x => bb1SimHandler P (caller x.1) x.2.1 x.2.2) :=
    ((by realize_ppt [encHandlerCall] :
      IsPPTOn (encHandlerCall encIn (encFinEnum Unit) (encList encBits))
        (encProd encBits (encList encBits))
        fun x => (fun r => (r, x.2.1.2 :: x.2.2)) <$> bb1SimReply P (caller x.1) x.2.1.2).congr
      fun x => by rw [bb1SimHandler_eq])
  have hrun := hprogram.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun a => ((caller a).secParam, st a, word a))
    (handler := fun a => bb1SimHandler P (caller a))
    (initial := initLog) (resources := resources)
    (by realize_ppt) hhandler hlog
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt [resources])
  refine hrun fun a req log _ res hres => ?_
  rw [bb1SimHandler_eq] at hres
  supp_cases hres with ⟨r, hr, rfl⟩
  have hrlen := hR (caller a, req.2) r hr
  simp only [encBits_apply] at hrlen
  refine ⟨trivial, by dsimp only [resources]; lia, ?_⟩
  dsimp only [resources]
  enc_len

/-- **The Decision BDH reduction of `BB₁` is efficient** ([BonehBoyen2004]): for a
polynomial-time `G_T` membership test `isElemT` and a uniform strict (oracle) PPT selective
adversary `A`, the distinguisher `bb1SelectiveToDBDH P isElemT A bit` is uniform strict PPT. -/
theorem isPPT_bb1SelectiveToDBDH {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    (bb1SelectiveToDBDH P isElemT A bit).IsPPT := by
  have _ : ComputableInPolyTime (encBB1MPK P)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have _ : ComputableInPolyTime encBB1CT (encProd encBits (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have _ := hA.target
  have _ := hA.choose
  have _ := hA.guess
  realize_ppt [PairingGroupFamily.DBDHDistinguisher.IsPPT, bb1SelectiveToDBDH, bb1SimMPKWord,
    bb1SimCTWord]

end Cslib.Crypto.BonehBoyenIBE
