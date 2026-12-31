/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.Construction

import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime

/-!
# BGG+14 Encryption Strict-PPT Certificate from `ZMod.val` Noise Samplers

This module exposes `Cslib.Crypto.AdvancedEnc.BGG14.isPPTOn_encrypt_of_val`, a uniform strict-PPT
certificate for `BGG14.encrypt` parameterized by any strict-PPT `ZMod.val` noise sampler over
arbitrary (including zero) moduli. It delegates directly to `BGG14.isPPTOn_encrypt` on nonzero
moduli and collapses `BGG14.encrypt` to the deterministic zero ciphertext when `modulus = 0`.

## Main results

* `Cslib.Crypto.AdvancedEnc.BGG14.isPPTOn_encrypt_of_val`: uniform strict-PPT certificate for
  `BGG14.encrypt` from a strict-PPT `ZMod.val <$> sampleNoise` sampler without a `NeZero`
  assumption.

## References

* Builds natively on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, `origin/main` commit `bc35376e4625ddece4e44cce147c862fe533ccef`):
  `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Construction.lean`,
  `CslibFrontier/Computability/Probabilistic/PPT/Capture.lean`, and
  `CslibFrontier/Tactic/PolyTime.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.BGG14

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open scoped BGG14Params BGG14Mpk BGG14Ct EncryptInput

/-- Uniform strict-PPT certificate for `BGG14.encrypt` parameterized by any strict-PPT `ZMod.val`
noise sampler family over arbitrary (including zero) moduli, delegating to `BGG14.isPPTOn_encrypt`
on nonzero moduli and collapsing to the zero ciphertext when `(inp a).params.modulus = 0`. -/
theorem isPPTOn_encrypt_of_val {α : Type} {enc : α ↪ List Bool}
    {inp : α → EncryptInput} (hinp : ComputableInPolyTime inp enc EncryptInput.enc)
    {sampleNoise : (a : α) → ProbComp (ZMod (inp a).params.modulus)}
    (hval : IsPPTOn enc encNat (fun a => ZMod.val <$> sampleNoise a)) :
    IsPPTOn enc BGG14Ct.enc
      (fun a => encrypt (inp a).params (sampleNoise a) (inp a).mpk (inp a).attrs (inp a).msg) := by
  let P (a : α) : BGG14Params := (inp a).params
  have hP : ComputableInPolyTime P enc BGG14Params.enc := EncryptInput.enc_params_polyTime hinp
  let P' (a : α) : BGG14Params := if (P a).modulus = 0 then { P a with modulus := 1 } else P a
  have : ∀ a, NeZero (P' a).modulus := fun a =>
    ⟨by by_cases hm : (P a).modulus = 0 <;> simp [P', hm]⟩
  have h0 : ComputableInPolyTime (fun a => decide ((P a).modulus = 0)) enc encBool :=
    (binary_le' (BGG14Params.enc_modulus_polyTime hP) (const 0)).of_enc_eq fun a =>
      congrArg encBool (decide_eq_decide.mpr Nat.le_zero.symm)
  have hzero : IsPPTOn enc BGG14Ct.enc (fun a => pure
      ⟨(inp a).attrs, List.replicate ((P a).mbar + (P a).n * (P a).width) 0,
        List.replicate (P a).attrLen (List.replicate ((P a).n * (P a).width) 0), 0⟩) :=
    ComputableInPolyTime.isPPTOn (by polytime)
  let noise' (a : α) : ProbComp (ZMod (P' a).modulus) :=
    (fun n : ℕ => (n : ZMod (P' a).modulus)) <$> (ZMod.val <$> sampleNoise a)
  have hnoise : IsPPTOn enc encBits
      (fun a => PrimeLWE.encZMod (P' a).modulus <$> noise' a) := by
    refine (hval.keep_input.map (bitsAppend (const [false])
      ((ite_decide (h0.comp (fst enc encNat)) (const 0) (snd enc encNat)).of_enc_eq
        fun _ => rfl))).congr fun a => ?_
    simp only [noise', ProbComp.eval_map, PMF.map_comp, Function.comp_def, PrimeLWE.encZMod,
      Function.Embedding.coeFn_mk]
    refine congrArg (fun f => PMF.map f (ProbComp.eval (sampleNoise a))) (funext fun z => ?_)
    rw [ZMod.cast_eq_val, encIntBin_natCast]
    refine congrArg (fun n : ℕ => false :: n.bits) ?_
    by_cases hm : (P a).modulus = 0
    · simp only [hm, ↓reduceIte, ZMod.val_natCast, P', Nat.mod_one]
    · have : NeZero (P a).modulus := ⟨hm⟩
      simp only [hm, ↓reduceIte]
      exact (ZMod.val_natCast_of_lt (by simpa [P', hm] using ZMod.val_lt z)).symm
  have hpos := isPPTOn_encrypt (inp := fun a => ⟨P' a, (inp a).mpk, (inp a).attrs, (inp a).msg⟩)
    (EncryptInput.enc_mk_polyTime (by polytime [P']) (EncryptInput.enc_mpk_polyTime hinp)
      (EncryptInput.enc_attrs_polyTime hinp) (EncryptInput.enc_msg_polyTime hinp)) hnoise
  refine (IsPPTOn.ite h0 hzero hpos).congr fun a => ?_
  by_cases hm : (inp a).params.modulus = 0
  · simp [P, hm, encrypt, assembleCiphertext, canonModNat, PMF.map, Function.comp_def,
      PMF.bind_const]
  · have : NeZero (inp a).params.modulus := ⟨hm⟩
    have hne :
        ProbComp.eval (ZMod.val <$> noise' a) = ProbComp.eval (ZMod.val <$> sampleNoise a) := by
      simp only [noise', ProbComp.eval_map, PMF.map_comp, Function.comp_def]
      congr 1 with z
      exact ZMod.val_natCast_of_lt (by simpa [P', P, hm] using ZMod.val_lt z)
    have hrep : ∀ n, ProbComp.eval (OracleComp.replicate n (ZMod.val <$> noise' a)) =
        ProbComp.eval (OracleComp.replicate n (ZMod.val <$> sampleNoise a)) :=
      Nat.rec rfl fun _ ih => by
        rw [OracleComp.replicate_succ, OracleComp.replicate_succ, ProbComp.eval_bind,
          ProbComp.eval_bind, hne]
        simp only [ProbComp.eval_map, ih]
    simp only [hm, ↓reduceIte, encrypt, P', P, ProbComp.eval_bind, ProbComp.eval_pure, hrep, hne]

end Cslib.Crypto.AdvancedEnc.BGG14
