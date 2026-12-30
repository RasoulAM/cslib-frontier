/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveHybridSim.Step
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT and reply-bound closure for `adaptiveHybridSim`

Library infrastructure toward #8377 (no cited result): the composed adaptive simulator
`adaptiveHybridSim mode C₀ S_D` of this library's snapshot adaptive UC word model inherits a global
reply bound and a strict-PPT certificate with bounded state from the subroutine simulator `S_D`, in
both corruption modes. The strict-PPT router certificate for `composeAdaptive` itself is not
covered.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.adaptiveHybridSim`: global reply bounds are
  preserved, with no computability hypothesis on `C₀`.
* `Cslib.Crypto.Protocols.UC.exists_adaptiveHybridSim_cert_boundedState`: strict-PPT certificates
  with a polynomially bounded state capacity are preserved for polynomial-time computable `C₀`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM AdaptiveHybridSimInternal

noncomputable section

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ : Type}
  {encViewρ : Viewρ ↪ List Bool} {encView₁ : View₁ ↪ List Bool} {encView₂ : View₂ ↪ List Bool}
  (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
  {dViewρ : Decoder encViewρ} {dView₁ : Decoder encView₁} {dView₂ : Decoder encView₂}
  {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}

/-! ### Global reply bound -/

private theorem length_combineSimCorruptRep_le (r : AdaptiveNetR SubOut NR₁ View₁)
    (outerRep : AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))
    {bR bO : ℕ} (hr : ((WordPort.adaptiveNet sub subNet₁ dView₁).reply r).length ≤ bR)
    (ho : ((simOuterNetPort party raw sub subNet₂ dViewρ dView₂).reply outerRep).length ≤ bO) :
    ((simOuterNetPort party raw sub subNet₁ dViewρ dView₁).reply
      (.corrupt (combineSimCorruptRep r outerRep))).length ≤ 4 * bO + 2 * bR + 16 := by
  rcases outerRep with _ | (_ | repO) | _ <;> rcases r with _ | (_ | repS) | _ <;>
    try exact show 2 ≤ _ by omega
  change (true :: false :: true :: encCorruptionReport _ _ repS).length ≤ bR at hr
  change (true :: false :: true :: encProd (encProd (encCorruptionReport Viewρ encViewρ)
    (encCorruptionReport View₂ encView₂)) _
    ((repO.current.outer, repO.current.sub), repO.history)).length ≤ bO at ho
  change (true :: false :: true :: encProd (encProd (encCorruptionReport Viewρ encViewρ)
    (encCorruptionReport View₁ encView₁)) _ ((repO.current.outer, repS), none)).length ≤ _
  enc_len at hr ho ⊢

/-- Library infrastructure (no cited result): `adaptiveHybridSim` preserves
`Machine.IsReplyBounded` for any outer/subroutine `WordPort`s and any initial corruption schedule
`C₀` (no computability hypothesis on `C₀`). -/
theorem Machine.IsReplyBounded.adaptiveHybridSim (C₀ : ℕ → Finset (Fin n))
    (hS : Machine.IsReplyBounded (n := 0) (fun κ _ => S_D.machine κ)
      (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂))
      (WordInterface.net (WordPort.adaptiveNet sub subNet₁ dView₁))) :
    Machine.IsReplyBounded (n := 0)
      (fun κ _ => (UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) mode C₀ S_D).machine κ)
      (WordInterface.net (WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum sub subNet₂))
        (adaptiveHybridViewDecoder dViewρ dView₂)))
      (WordInterface.net (WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum sub subNet₁))
        (adaptiveHybridViewDecoder dViewρ dView₁))) := by
  let iO₂ := WordInterface.net (simOuterNetPort party raw sub subNet₂ dViewρ dView₂)
  obtain ⟨cap, hcap, hfit⟩ := exists_subReplyFits sub subNet₂ dView₂
  obtain ⟨bS, hbS, hleS⟩ := hS
  obtain ⟨bO, hbO, hleO⟩ := iO₂.exists_polyBounded_reply_take (n := 0)
  have hshift : ComputableInPolyTime (fun p : PPTParam 0 => p.withCap (cap p)) (encPPTParam 0)
      (encPPTParam 0) := by fun_prop
  refine ⟨fun p => 4 * bO p + 2 * bS (p.withCap (cap p)) + (party.reply none).length +
      (sub.reply none).length + 20,
    by growth_poly [hbO, hbS.comp hshift.polyBounded_length], fun p q ⟨sS, C⟩ x hx => ?_⟩
  have hsub {C' q y} (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iO₂ p.replyBound
      (liftSimSubNet C' (((S_D.machine p.secParam).handle q).run sS)))) :=
    hleS (p.withCap (cap p)) q sS y
      (support_lowerWith_liftSimSubNet party raw dViewρ C' (hfit p) _ hy)
  have hout {q r} (hr : r ∈ OracleComp.support (ProbOracleComp.lowerWith iO₂ p.replyBound
      (ProbOracleComp.query q))) : (iO₂.reply q r).length ≤ bO p := by
    obtain ⟨u, hu, rfl⟩ := iO₂.exists_word_of_mem_support_lowerWith_query _ q hr
    simpa [List.take_of_length_le hu] using hleO p q u
  have hmax {m : ℕ} (h : m ≤ 4 * bO p + 2 * bS (p.withCap (cap p)) + 16 ∨
      m ≤ (party.reply none).length + 1) :
      m ≤ 4 * bO p + 2 * bS (p.withCap (cap p)) + (party.reply none).length +
        (sub.reply none).length + 20 := by omega
  rcases q with ⟨i, ix⟩ | i | (qO | qSub)
  · supp_cases hx [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_pure]
      with ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    cases r with
    | party o => exact hmax (.inl ((hout hr).trans (by omega)))
    | _ => exact hmax (.inr le_rfl)
  · dsimp only [adaptiveHybridSim_machine] at hx
    rw [adaptiveHybridSimMachine_handle_corrupt] at hx
    dsimp only [adaptiveHybridSimMachine] at hx
    split_ifs at hx
    · supp_cases hx [ProbOracleComp.lowerWith_pure]
      exact hmax (.inl (show 2 ≤ _ by omega))
    · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨y, hy, r, hr, rfl⟩
      exact hmax (.inl (length_combineSimCorruptRep_le (dViewρ := dViewρ) (dView₁ := dView₁)
        (dView₂ := dView₂) party raw y.1 r (hsub hy) (hout hr)))
  · supp_cases hx [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_pure]
      with ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases r with o | _ | (_ | _)
    · exact hmax (.inr le_rfl)
    · exact hmax (.inr le_rfl)
    · exact hmax (.inl ((hout hr).trans (by omega)))
    · exact hmax (.inr le_rfl)
  · supp_cases hx [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨y, hy, rfl⟩
    refine (congrArg List.length
      (toRoutedReplyWord_eq party raw sub subNet₁ dViewρ dView₁ y.1)).symm.trans_le ?_
    refine (length_toRoutedReplyWord_le sub _).trans ((Nat.add_le_add_right (hsub hy) _).trans ?_)
    dsimp only
    omega

/-! ### Strict-PPT certificate with bounded state -/

/-- Library infrastructure (no cited result): `adaptiveHybridSim` preserves `IsPPT` together with
a polynomially bounded state capacity (given a bounded-state certificate for `S_D` and a
polynomial-time computable initial corruption schedule `C₀`). -/
theorem exists_adaptiveHybridSim_cert_boundedState
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (cert : PPTCertificate (n := 0) (fun κ _ => S_D.machine κ)
      (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂))
      (WordInterface.net (WordPort.adaptiveNet sub subNet₁ dView₁)))
    (B : PPTParam 0 → ℕ) (hB : PolyBounded (fun p => (encPPTParam 0 p).length) B)
    (hstate : ∀ (p : PPTParam 0) q s
      (y : AdaptiveNetR SubOut NR₁ View₁ × (S_D.machine p.secParam).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.adaptiveNet sub subNet₂ dView₂)) p.replyBound
        (((S_D.machine p.secParam).handle q).run s)) →
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((cert.codec p.secParam p.corrupted).enc s).length) :
    let outerNet₁ := WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum sub subNet₁))
      (adaptiveHybridViewDecoder dViewρ dView₁)
    let outerNet₂ := WordPort.adaptiveNet party (WordPort.sum raw (WordPort.sum sub subNet₂))
      (adaptiveHybridViewDecoder dViewρ dView₂)
    let sim := UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D
    ∃ (cert' : PPTCertificate (n := 0) (fun κ _ => sim.machine κ)
        (WordInterface.net outerNet₂) (WordInterface.net outerNet₁))
      (B' : PPTParam 0 → ℕ),
      PolyBounded (fun p => (encPPTParam 0 p).length) B' ∧
      ∀ (p : PPTParam 0) q s
        (y : AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) ×
          (sim.machine p.secParam).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net outerNet₂) p.replyBound
          (((sim.machine p.secParam).handle q).run s)) →
        ((cert'.codec p.secParam p.corrupted).enc y.2).length ≤
          max (B' p) ((cert'.codec p.secParam p.corrupted).enc s).length := by
  intro outerNet₁ outerNet₂ sim
  let : Nonempty (Fin n) := ⟨(sub.queryDecoder.decode []).1⟩
  obtain ⟨cap, hcap, hfit⟩ := exists_subReplyFits sub subNet₂ dView₂
  let B' (p : PPTParam 0) : ℕ :=
    2 * B (p.withCap (cap p)) + 1 + ((setCodec n).enc ∅).length
  have hB' : PolyBounded (fun p => (encPPTParam 0 p).length) B' := by
    have hshift : ComputableInPolyTime (fun p : PPTParam 0 => p.withCap (cap p)) (encPPTParam 0)
        (encPPTParam 0) := by fun_prop
    growth_poly [hB.comp hshift.polyBounded_length]
  have hStep := length_simCodec_enc_le_of_step mode C₀ party raw dViewρ cert hfit B hstate
  refine ⟨{
    codec := fun κ _ => simCodec cert κ
    init := by
      have _ := computable_setCodec_enc n
      refine (WordCodec.init_prod (fun p : PPTParam 0 => cert.codec p.secParam ∅)
        (fun _ => setCodec n) (initA := fun p => (S_D.machine p.secParam).init)
        (initB := fun p => pure (C₀ p.secParam)) (cert.init.congr fun p => by
          rw [Subsingleton.elim p.corrupted ∅])
        ((by realize_ppt : ComputableInPolyTime (fun p : PPTParam 0 =>
          (setCodec n).enc (C₀ p.secParam)) (encPPTParam 0) encBits).isPPTOn.congr
          fun _ => by simp)).congr fun p => by
          rw [pure_bind]
          rfl
    normalize := computable_simCodec_normalize cert
    handle := (isOraclePPTOn_simWord mode party raw dViewρ cert
      (p := Prod.fst) (st := Prod.snd ∘ Prod.snd) (q := Prod.snd ∘ Prod.fst ∘ Prod.snd)
      (by realize_ppt [encHandlerCall]) (by realize_ppt [encHandlerCall]) hcap hfit
      (by realize_ppt [encHandlerCall])).of_eq
        fun ⟨p, ⟨_, q⟩, s⟩ => simWord_eq mode C₀ party raw dViewρ cert p s q
    growth := fun p _ => B' p
    growth_poly := hB'.comp (ComputableInPolyTime.fst (encPPTParam 0) encBits).polyBounded_length
    preserve := fun p req s res hres => by
      dsimp only [wordHandle] at hres
      erw [WordCodec.decode_enc] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      have h := hStep p _ s y hy
      dsimp only [B']
      omega
  }, B', hB', fun p q s y hy => hStep p q s y hy⟩

end

end Cslib.Crypto.Protocols.UC
