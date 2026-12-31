/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT

/-!
# Strict PPT along State Equivalences

A machine family inherits a strict-PPT certificate from a second family that it simulates step by
step through a bijection of states. The states are encoded through the bijection, so no computation
on them is needed and the bijection carries no efficiency hypothesis.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PPTCertificate.ofStateEquiv`: transport of a `PPTCertificate` along
  step-preserving state equivalences.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.of_stateEquiv`: transport of
  `Machine.IsPPTFamily` along step-preserving state equivalences.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Transport a strict-PPT certificate along step-preserving state equivalences: the encoded state
word, and hence every lowered word activation, is unchanged. The equivalences need not be
computable. -/
@[expose] noncomputable def PPTCertificate.ofStateEquiv {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type} {M M' : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E}
    (e : ∀ κ C, (M κ C).State ≃ (M' κ C).State)
    (hinit : ∀ κ C, (M κ C).init.eval.map (e κ C) = (M' κ C).init.eval)
    (hstep : ∀ κ C q s, Prod.map _root_.id (e κ C) <$> ((M κ C).handle q).run s =
      ((M' κ C).handle q).run (e κ C s))
    (cert : PPTCertificate M' iI iE) : PPTCertificate M iI iE :=
  let codec : StateCodec M := fun κ C =>
    ⟨(e κ C).toEmbedding.trans (cert.codec κ C).enc,
      fun w => (e κ C).symm ((cert.codec κ C).decode w),
      fun s => by simp [(cert.codec κ C).decode_enc]⟩
  have hword : ∀ p r w, wordHandle M iI iE codec p r w = wordHandle M' iI iE cert.codec p r w :=
    fun p r w => by
      have hs := hstep p.secParam p.corrupted (iE.decodeQuery r.1 r.2)
        ((codec p.secParam p.corrupted).decode w)
      simp only [codec, Equiv.apply_symm_apply] at hs
      simp only [wordHandle, ← hs, ProbOracleComp.lowerWith_map, Functor.map_map]
      rfl
  { codec := codec
    init := cert.init.congr fun p => by
      rw [ProbComp.eval_map, ← hinit, PMF.map_comp, ProbComp.eval_map]
      rfl
    handle := cert.handle.congr fun x _ _ _ => by rw [hword]
    normalize := cert.normalize.of_enc_eq fun x => by simp [codec]
    growth := cert.growth
    growth_poly := cert.growth_poly
    preserve := fun p r s res hres => cert.preserve p r (e _ _ s) res (hword p r _ ▸ hres) }

/-- Strict PPT transports along step-preserving state equivalences: the encoded state word, and
hence every lowered word activation, is unchanged. The equivalences need not be computable. -/
theorem Machine.IsPPTFamily.of_stateEquiv {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M M' : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (e : ∀ κ C, (M κ C).State ≃ (M' κ C).State)
    (hinit : ∀ κ C, (M κ C).init.eval.map (e κ C) = (M' κ C).init.eval)
    (hstep : ∀ κ C q s, Prod.map _root_.id (e κ C) <$> ((M κ C).handle q).run s =
      ((M' κ C).handle q).run (e κ C s))
    (h : Machine.IsPPTFamily M' iI iE) : Machine.IsPPTFamily M iI iE :=
  h.elim fun cert => ⟨cert.ofStateEquiv e hinit hstep⟩

end Cslib.Crypto.Protocols.UC
