/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol.AlternatingRounds
public import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.PMF.Bind

/-!
# Sampling messages from a private-seed round protocol

One can defer sampling the independent private seeds of an alternating round protocol. At each
round the sender samples a message from their current seed law and updates that law by conditioning
on the message. The other player's seed law does not change. The public word determines which
continuation is used, since distinct leaves in the message tree have prefix-free words.

This is the message convention of Braverman and Rao, *Information equals amortized
communication*, arXiv:1106.3595v1, §3.2, for one fixed public coin and fixed output labels.
-/

public section

namespace Cslib.Communication.AlternatingProtocol

open Cslib.Probability.PMF

universe u v w

variable {X Y : Type u} {A B : Type v} {Z : Type w}

private theorem eval_eq_of_sentBits_prefix {U T : Type*} (p : BitTree U T) (x y : U)
    (h : p.sentBits x <+: p.sentBits y) : p.sentBits x = p.sentBits y ∧ p.eval x = p.eval y := by
  induction p with
  | leaf => exact ⟨rfl, rfl⟩
  | branch bit p₀ p₁ ih₀ ih₁ =>
    have hb : bit x = bit y := (List.cons_prefix_cons.mp h).1
    cases hx : bit x
    · have hy : bit y = false := hb.symm.trans hx
      simp only [BitTree.sentBits, BitTree.eval, hx, hy, Bool.cond_false, List.cons_prefix_cons,
        List.cons.injEq, true_and] at h ⊢
      exact ih₀ h
    · have hy : bit y = true := hb.symm.trans hx
      simp only [BitTree.sentBits, BitTree.eval, hx, hy, Bool.cond_true, List.cons_prefix_cons,
        List.cons.injEq, true_and] at h ⊢
      exact ih₁ h

private theorem bind_observation {U V T : Type*} (ρ : PMF U) (obs : U → V)
    (next : V → U → PMF T) :
    (ρ.bind fun a => next (obs a) a) =
      (ρ.map obs).bind fun v =>
        (conditionalSnd (ρ.map fun a => (obs a, a)) v).bind (next v) := by
  have h := congrArg (fun law : PMF (PMF T) => law.bind id)
    (bind_pure_eq_bind_conditionalSnd_map ρ obs next)
  simpa only [PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, id_eq] using h

private theorem conditionalSnd_roundObservation {U T : Type*} (p : BitTree U T)
    {S : Type*} (ρ : PMF S) (input : S → U) {v : List Bool × T}
    (hv : v ∈ (ρ.map fun a => (p.sentBits (input a), p.eval (input a))).support) :
    conditionalSnd (ρ.map fun a => ((p.sentBits (input a), p.eval (input a)), a)) v =
      conditionalSnd (ρ.map fun a => (p.sentBits (input a), a)) v.1 := by
  classical
  let word := p.sentBits ∘ input
  let obs := fun a => (word a, p.eval (input a))
  obtain ⟨a₀, _, rfl⟩ := (PMF.mem_support_map_iff obs ρ v).mp
    (show v ∈ (ρ.map obs).support from hv)
  have hf (a : S) : obs a = obs a₀ ↔ word a = word a₀ := by
    refine ⟨congrArg Prod.fst, fun h => Prod.ext h ?_⟩
    have hp : word a <+: word a₀ := by
      simpa only [h] using (List.prefix_rfl : word a₀ <+: word a₀)
    exact (eval_eq_of_sentBits_prefix p _ _ hp).2
  have hm : (ρ.map obs) (obs a₀) = (ρ.map word) (word a₀) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases h : word a = word a₀
    · rw [ite_eq_left ((hf a).mpr h).symm, ite_eq_left h.symm]
    · rw [ite_eq_right (fun e => h ((hf a).mp e.symm)), ite_eq_right (Ne.symm h)]
  have h₀ : (ρ.map obs) (obs a₀) ≠ 0 := (PMF.mem_support_iff _ _).mp hv
  have h₁ : (ρ.map word) (word a₀) ≠ 0 := hm ▸ h₀
  change conditionalSnd (ρ.map fun a => (obs a, a)) (obs a₀) =
    conditionalSnd (ρ.map fun a => (word a, a)) (word a₀)
  ext a
  rw [conditionalSnd_map_prodMk_apply ρ obs h₀, conditionalSnd_map_prodMk_apply ρ word h₁]
  simp only [hf, hm]

/-- In the current round, the sender samples the word and its continuation (determined by that
word), then updates only their own seed law. The terminal input is evaluated using the remaining
seed law; when the output function is constant this is a point mass. -/
@[expose] noncomputable def sampleRounds :
    ∀ {X Y : Type u} {A B : Type v} {k : ℕ},
      AlternatingProtocol (X × A) (Y × B) Z k →
      PMF A → PMF B → X → Y → PMF (List Bool × Z)
  | _, _, _, _, 0, out, ρA, _, x, _ => ρA.map fun a => ([], out (x, a))
  | _, _, _, _, _ + 1, p, ρA, ρB, x, y =>
    let obs := fun a => (BitTree.sentBits p (x, a), BitTree.eval p (x, a))
    (ρA.map obs).bind fun (w, next) =>
      let posterior := conditionalSnd (ρA.map fun a => (BitTree.sentBits p (x, a), a)) w
      (sampleRounds next ρB posterior y x).map fun (tail, z) => (w ++ tail, z)

/-- Sampling one message at a time gives the same joint law of sent bits and output as sampling
both private seeds once at the start. Only the sender's seed law changes after a message. -/
theorem sampleRounds_eq_seeded {k : ℕ}
    (p : AlternatingProtocol (X × A) (Y × B) Z k) (ρA : PMF A) (ρB : PMF B) (x : X) (y : Y) :
    sampleRounds p ρA ρB x y =
      ρA.bind fun a => ρB.map fun b => (p.sentBits (x, a) (y, b), p.run (x, a) (y, b)) := by
  induction k generalizing X Y A B with
  | zero =>
    simp only [sampleRounds, sentBits, run]
    exact congrArg ρA.bind (funext fun a => (PMF.map_const ρB ([], p (x, a))).symm)
  | succ k ih =>
    let obs := fun a => (BitTree.sentBits p (x, a), BitTree.eval p (x, a))
    let next := fun (v : List Bool × AlternatingProtocol (Y × B) (X × A) Z k) a =>
      ρB.map fun b => (v.1 ++ v.2.sentBits (y, b) (x, a), v.2.run (y, b) (x, a))
    rw [show (ρA.bind fun a => ρB.map fun b =>
        (p.sentBits (x, a) (y, b), p.run (x, a) (y, b))) =
        ρA.bind (fun a => next (obs a) a) from rfl, bind_observation]
    refine bind_congr_on_support _ _ _ ?_
    rintro ⟨word, cont⟩ hv
    have h := conditionalSnd_roundObservation p ρA (x, ·) hv
    change (sampleRounds cont ρB (conditionalSnd
      (ρA.map fun a => (BitTree.sentBits p (x, a), a)) word) y x).map
        (fun (tail, z) => (word ++ tail, z)) = _
    rw [← h, ih, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, next]
    exact PMF.bind_comm ρB (conditionalSnd (ρA.map fun a => (obs a, a)) (word, cont))
      (fun b a => PMF.pure (word ++ cont.sentBits (y, b) (x, a), cont.run (y, b) (x, a)))

private example (ρ : PMF Bool) :
    let last : AlternatingProtocol (Unit × Bool) (Unit × Unit) Bool 1 :=
      BitTree.branch Prod.snd (.leaf fun _ => false) (.leaf fun _ => true)
    let middle : AlternatingProtocol (Unit × Unit) (Unit × Bool) Bool 2 :=
      BitTree.branch (fun _ => false) (.leaf last) (.leaf last)
    let p : AlternatingProtocol (Unit × Bool) (Unit × Unit) Bool 3 :=
      BitTree.branch Prod.snd (.leaf middle) (.leaf middle)
    p.sampleRounds ρ (PMF.pure ()) () () = ρ.map fun b => ([b, false, b], b) := by
  intro last middle p
  rw [sampleRounds_eq_seeded p]
  refine congrArg ρ.bind (funext fun b => ?_)
  rw [PMF.pure_map]
  cases b <;> rfl

end Cslib.Communication.AlternatingProtocol
