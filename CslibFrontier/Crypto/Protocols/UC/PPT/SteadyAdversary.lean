/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Construction of Steady Adversaries

`SteadyAdversaryAdmissible` adversaries are the callers that compose with every strict-PPT callee
(`SteadyAdversaryAdmissible.isPPT_compSim` and `SteadyAdversaryAdmissible.compSim` in
`UC.PPT.SteadyComposition`). `SteadyAdversaryAdmissible.of_decoder` builds one from a typed
handler with a polynomial bound on its state growth and request cost. Together with
`SteadyAdversaryAdmissible.compSim`, a simulator built by layering a relay on top of another
simulator can be placed beneath a further simulator, for example through
`SteadyAdversaryAdmissible.singleSlotSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_pow_bound_of_encProd_unary`: converts a `PolyBounded` bound
  over `encProd encUnary eK` into the explicit `c * (κ + m + 1) ^ e` form expected by
  `SteadyAdversaryAdmissible.of_decoder`, allowing a fixed additive slack `d` on `(eK k).length`.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.of_decoder`: steady adversaries from typed
  handlers.

These are library constructions for strict PPT in this library's word-port UC model, not statements
about interactive Turing machine UC (#5293).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Convert a `PolyBounded` bound on `(κ, k)` (measured by `encProd encUnary eK`) into an explicit
`c * (κ + m + 1) ^ e` bound valid whenever `(eK k).length ≤ m + d`, matching the growth and
request-cost shape of `SteadyAdversaryAdmissible.of_decoder`. -/
theorem exists_pow_bound_of_encProd_unary {K : Type*} {eK : K ↪ List Bool} {F : ℕ × K → ℕ}
    (hF : PolyBounded (fun x => (encProd encUnary eK x).length) F) (d : ℕ) :
    ∃ c e, ∀ κ k m, (eK k).length ≤ m + d → F (κ, k) ≤ c * (κ + m + 1) ^ e := by
  obtain ⟨c, e, h⟩ := hF.exists_le
  refine ⟨c * (d + 2) ^ e, e, fun κ k m hk => (h (κ, k)).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ e)
  have h2 : 2 * (κ + m) ≤ (d + 2) * (κ + m) := Nat.mul_le_mul_right _ (Nat.le_add_left 2 d)
  rw [Nat.mul_add, Nat.mul_one]
  enc_len

namespace SteadyAdversaryAdmissible

/-- A steady adversary from a typed handler over a decoder-backed state: for every state, both the
state growth and the request cost of an activation by `q` must be bounded by one polynomial in the
security parameter and the length of `q`. -/
theorem of_decoder {n : ℕ} {S NetQ NetR AdvQ AdvR : Type} {encS : S ↪ List Bool}
    (dS : Decoder encS) {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {s₀ : ℕ → Finset (Fin n) → S}
    {handle : ℕ → Finset (Fin n) → (q : AdvQ) →
      StateT S (ProbOracleComp (netSpec NetQ NetR)) (netSpec AdvQ AdvR q)}
    (hinit : ComputableInPolyTime (fun p : PPTParam n => s₀ p.secParam p.corrupted)
      (encPPTParam n) encS)
    (hhandle : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) control.query)
      (encProd control.reply encS) fun x : (PPTParam n × S) × AdvQ =>
        ProbOracleComp.lowerWith (WordInterface.net net) x.1.1.replyBound
          ((handle x.1.1.secParam x.1.1.corrupted x.2).run x.1.2))
    (c e : ℕ)
    (hgrowth : ∀ κ C q s, ∀ y ∈ OracleComp.support ((handle κ C q).run s),
      (encS y.2).length ≤ (encS s).length + c * (κ + (control.query q).length + 1) ^ e)
    (hcost : ∀ κ C q s, OracleComp.IsCostBounded (WordInterface.net net).requestCost
      ((handle κ C q).run s) (c * (κ + (control.query q).length + 1) ^ e)) :
    SteadyAdversaryAdmissible net control
      (fun κ C => ⟨S, pure (s₀ κ C), handle κ C⟩ : Adversary n AdvQ AdvR NetQ NetR) := by
  have hb : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      c * (x.1.secParam + (control.query (control.queryDecoder.decode x.2)).length + 1) ^ e)
      (encProd (encPPTParam n) encBits) encUnary := by
    have hl := ComputableInPolyTime.length_bits.comp
      (control.queryDecoder.computableInPolyTime.encoding_comp.comp
        (.snd (encPPTParam n) encBits))
    have hp := (ComputableInPolyTime.unary_pow e).comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        x.1.secParam + (control.query (control.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam n) encBits) encUnary)
    realize_ppt
  have hpoly := hb.polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hpoly
  exact ⟨⟨{
      codec := fun _ _ => WordCodec.ofDecoder dS
      init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => rfl
      handle := (PPTCertificate.ofDecoder_branch dS control hhandle).congr fun _ _ _ _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder dS
      growth := fun p w =>
        c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ e
      growth_poly := hpoly
      preserve := fun p req s res hres => by
        dsimp only [wordHandle] at hres
        rw [dS.decode_enc] at hres
        obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        exact hgrowth _ _ _ _ y (ProbOracleComp.support_lowerWith_subset _ _ _ hy) },
    fun _ _ _ => le_rfl⟩, _, hb, fun p w s => hcost p.secParam p.corrupted _ s⟩

end SteadyAdversaryAdmissible

end Cslib.Crypto.Protocols.UC
