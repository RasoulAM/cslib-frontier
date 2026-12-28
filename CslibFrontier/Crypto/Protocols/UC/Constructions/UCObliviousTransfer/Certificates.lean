/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.SimStep
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition

/-!
# Strict-PPT certificates for the simulator of the dual-mode DDH 1-out-of-2 OT

This module certifies the dummy-adversary simulator `pvwOTSim F d` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Protocol.lean` in the uniform
strict-PPT word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377, #5293). Its two
steps are certified as word programs in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/SimStep.lean`; this module
adds the reply- and state-size bounds and assembles the certificate.

The simulator sanitizes its state on every entry and exit of an activation (`sanitizePVWSimState`):
stored words are clamped to `F.elemLenBound`, and stored exponents are reduced modulo the group
order. Hence every reply it exports and every state it reaches after an activation has size
polynomial in the security parameter, from every state, so `pvwOTSim F d` composes with every
strict-PPT adversary with no admissibility condition on the adversary.

## Model boundary

Everything here is stated in this library's static-corruption, pull-based, uniform strict-PPT word
model; no equivalence with ITM UC [Canetti2020] is claimed. The strict-PPT certificates assume that
the family of group descriptions `d : ℕ → F.Desc` hard-wired into the simulator is computable in
polynomial time from the unary security parameter; `pvwOTSim_isReplyBounded` assumes only that
`fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ)` is polynomially bounded.

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOTSim_isReplyBounded`: replies of `pvwOTSim F d` are polynomially
  bounded from every state.
* `Cslib.Crypto.Protocols.UC.pvwOTSim_isPPT`: `pvwOTSim F d` is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_pvwOTSim`: the composition of `pvwOTSim F d` with every
  strict-PPT adversary is strict PPT.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Size of a sanitized state -/

private theorem length_encOption_simPK_sanitize_le {q : ℕ} (hq : 0 < q) (B : ℕ)
    (st : PVWSimState) :
    (encSilentOption encPVWSimPK (sanitizePVWSimState B q st).simPK).length ≤
      6 * B + (encNat q).length + 4 := by
  cases hp : st.simPK with
  | none => simp [sanitizePVWSimState, hp]
  | some sp =>
    have ha := length_clampWord_le B sp.pk.a
    have hb := length_clampWord_le B sp.pk.b
    have ht := length_encNat_mono (Nat.mod_lt sp.trap hq).le
    simp only [sanitizePVWSimState, hp, Option.map_some, encSilentOption_some, List.length_cons,
      encPVWSimPK_apply, encPVWSimPKFields, length_encProd, length_encPVWRecvMsg, pvwClampRecvMsg]
    omega

private theorem length_encOption_simCT_sanitize_le (B q : ℕ) (st : PVWSimState) :
    (encSilentOption encPVWSendMsg (sanitizePVWSimState B q st).simCT).length ≤ 9 * B + 5 := by
  cases hc : st.simCT with
  | none => simp [sanitizePVWSimState, hc]
  | some ct =>
    obtain ⟨h1, h2, h3, h4⟩ := length_pvwClampSendMsg_le B ct
    simp only [sanitizePVWSimState, hc, Option.map_some, encSilentOption_some, List.length_cons,
      length_encPVWSendMsg]
    omega

/-- The encoding of a sanitized simulator state has length at most
`40 * B + 6 * (encNat q).length + 28`, for clamp bound `B` and every positive modulus `q`. -/
private theorem length_encPVWSimState_sanitize_le {q : ℕ} (hq : 0 < q) (B : ℕ)
    (st : PVWSimState) :
    (encPVWSimState (sanitizePVWSimState B q st)).length ≤
      40 * B + 6 * (encNat q).length + 28 := by
  obtain ⟨hh, hu, hv⟩ := length_clampCRS_le B st.crs
  have hα : (encNat (sanitizePVWSimState B q st).alpha).length ≤ (encNat q).length :=
    length_encNat_mono (Nat.mod_lt st.alpha hq).le
  have hy : (encNat (sanitizePVWSimState B q st).y).length ≤ (encNat q).length :=
    length_encNat_mono (Nat.mod_lt st.y hq).le
  have hpk := length_encOption_simPK_sanitize_le hq B st
  have hct := length_encOption_simCT_sanitize_le B q st
  simp only [encPVWSimState_apply, encPVWSimStateFields, length_encProd, length_encCRSTriple,
    encBool_apply, List.length_singleton, sanitizePVWSimState] at hα hy hpk hct ⊢
  omega

/-! ### Replies and states of one activation -/


private theorem simPK_sanitize_fits {B q : ℕ} {s : PVWSimState} {sp : PVWSimPK}
    (h : (sanitizePVWSimState B q s).simPK = some sp) :
    sp.pk.a.length ≤ B ∧ sp.pk.b.length ≤ B := by
  cases hs : s.simPK with
  | none => simp [sanitizePVWSimState, hs] at h
  | some sp₀ =>
    simp only [sanitizePVWSimState, hs, Option.map_some, Option.some.injEq] at h
    subst h
    exact length_pvwClampRecvMsg_le B sp₀.pk

private theorem simCT_sanitize_fits {B q : ℕ} {s : PVWSimState} {ct : PVWSendMsg}
    (h : (sanitizePVWSimState B q s).simCT = some ct) :
    ct.ct₀.c.length ≤ B ∧ ct.ct₀.d.length ≤ B ∧ ct.ct₁.c.length ≤ B ∧ ct.ct₁.d.length ≤ B := by
  cases hs : s.simCT with
  | none => simp [sanitizePVWSimState, hs] at h
  | some ct₀ =>
    simp only [sanitizePVWSimState, hs, Option.map_some, Option.some.injEq] at h
    subst h
    exact length_pvwClampSendMsg_le B ct₀

/-- Postcondition of one activation of `pvwOTSimAt` at description `desc`: the reply fits
`PVWOTReplyFits (F.elemLenBound desc)`, and the post-state is sanitized. -/
private abbrev SimPost (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (y : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState) : Prop :=
  PVWOTReplyFits (F.toPrimeOrderGroupFamily.elemLenBound desc) y.1 ∧
    ∃ st, y.2 = sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (F.order desc) st

private theorem allOut_simRet {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {r : RoutedNetR (OTOutput Bool) PVWFullNetR} {st' : PVWSimState}
    (hr : PVWOTReplyFits (F.toPrimeOrderGroupFamily.elemLenBound desc) r) :
    AllOut (SimPost F desc)
      (pure (r, sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) st') :
        ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
          (RoutedNetR (OTOutput Bool) OTBackdoorReply))
          (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState)) :=
  allOut_pure ⟨hr, st', rfl⟩

private theorem pvwOTReplyFits_simCT (B q : ℕ) (s : PVWSimState) :
    PVWOTReplyFits B (.inr (.inl (.ct (sanitizePVWSimState B q s).simCT))) := by
  cases hct : (sanitizePVWSimState B q s).simCT with
  | none => trivial
  | some ct => exact simCT_sanitize_fits hct

private theorem pvwOTReplyFits_crsBack (B q : ℕ) (s : PVWSimState) :
    PVWOTReplyFits B (.inr (.inr (.inr (sanitizePVWSimState B q s).crs))) :=
  length_clampCRS_le _ _

private theorem pvwOTSimAt_handle_post (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2))
    (qIn : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (s : PVWSimState) :
    AllOut (SimPost F desc) (((pvwOTSimAt F desc κ C).handle qIn).run s) := by
  have hlen := F.toPrimeOrderGroupFamily.length_smul_encode_le_elemLenBound desc
  rcases qIn with p | (_ | pk | _ | ct | _) | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [pvwOTSimAt, StateT.run] <;>
    repeat' first
      | split
      | with_reducible refine allOut_bind fun _ => ?_
      | exact allOut_simRet trivial
      | exact allOut_simRet (pvwOTReplyFits_crsBack _ _ _)
      | exact allOut_simRet (pvwOTReplyFits_simCT _ _ _)
      | exact allOut_simRet ⟨hlen _ _, hlen _ _⟩
      | exact allOut_simRet (simPK_sanitize_fits (by assumption))

/-! ### Reply-length and state bounds -/

/-- Every encoded reply that `pvwOTSim F d` exports on `pvwOTRealNetPort`, in any activation from
any state, has length at most `9 * F.elemLenBound (d κ) + 12` bits, provided
`fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ)` is polynomially bounded (#8377, #5293). -/
theorem pvwOTSim_isReplyBounded (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ)) :
    Machine.IsReplyBounded (pvwOTSim F d)
      (WordInterface.net fotBoolIdealNetPort) (WordInterface.net pvwOTRealNetPort) :=
  ⟨fun p => 9 * F.toPrimeOrderGroupFamily.elemLenBound (d p.secParam) + 12,
    ((PolyBounded.const 9).mul
      ((PolyBounded.of_polynomiallyBounded id hB).comp
        (by
          simpa only [encUnary_apply, List.length_replicate, id_eq] using
            (encPPTParam_secParam_polyTime 2 .id').polyBounded_length))).add
      (PolyBounded.const 12),
    fun p q s x hx => length_pvwOTRealNetPort_reply_le
      (pvwOTSimAt_handle_post F (d p.secParam) p.secParam p.corrupted q s x
        (ProbOracleComp.support_lowerWith_subset _ _ _ hx)).1⟩

/-! ### The certificate -/

private noncomputable abbrev pvwStateBound (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) : ℕ :=
  40 * F.toPrimeOrderGroupFamily.elemLenBound (d p.secParam) +
    6 * (encNat (F.order (d p.secParam))).length + 28

private theorem polyBounded_pvwStateBound (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (pvwStateBound F d) :=
  (((PolyBounded.const 40).mul (polyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)).add
    ((PolyBounded.const 6).mul
      (polyBounded_length_order F.toPrimeOrderGroupFamily hd))).add (PolyBounded.const 28)

private theorem length_encPVWSimState_handle_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (p : PPTParam 2) (q : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState) (y : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net fotBoolIdealNetPort) p.replyBound
        (((pvwOTSim F d p.secParam p.corrupted).handle q).run s))) :
    (encPVWSimState y.2).length ≤ pvwStateBound F d p := by
  obtain ⟨st, hst⟩ := (pvwOTSimAt_handle_post F (d p.secParam) p.secParam p.corrupted q s y
    (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2
  rw [hst]
  exact length_encPVWSimState_sanitize_le (F.prime_order _).pos _ _

/-- Strict-PPT certificate of the simulator `pvwOTSim F d` over `fotBoolIdealNetPort` and
`pvwOTRealNetPort` (#8377, #5293; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). -/
private noncomputable def pvwOTSimCertificate (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PPTCertificate (pvwOTSim F d)
      (WordInterface.net fotBoolIdealNetPort) (WordInterface.net pvwOTRealNetPort) where
  codec _ _ := pvwSimWordCodec
  init := pvwOTSim_init_isPPTOn F hd
  handle := pvwOTSim_handle_isOraclePPTOn F hd
  normalize := WordCodec.computable_normalize_ofDecoder pvwSimStateDecoder
  growth p _ := pvwStateBound F d p
  growth_poly := (polyBounded_pvwStateBound F hd).comp (g := Prod.fst)
    (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  preserve p request s result hresult := by
    unfold wordHandle at hresult
    dsimp only at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact (length_encPVWSimState_handle_le F d p _ _ y hy).trans (Nat.le_add_left _ _)

/-- The simulator `pvwOTSim F d` is uniform strict PPT over `fotBoolIdealNetPort` and
`pvwOTRealNetPort`, when the group descriptions `d κ` are computable in polynomial time from the
unary security parameter (#8377, #5293; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). -/
theorem pvwOTSim_isPPT (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (pvwOTSim F d).IsPPT fotBoolIdealNetPort pvwOTRealNetPort :=
  ⟨pvwOTSimCertificate F hd⟩

/-- Composing `pvwOTSim F d` with any uniform strict-PPT real adversary `A` yields a uniform
strict-PPT ideal adversary `compSim (pvwOTSim F d) A`, with no admissibility condition on `A`,
via `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` (#8377, #5293; static-corruption,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_pvwOTSim (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R}
    (hA : A.IsPPT pvwOTRealNetPort ctl) :
    (compSim (pvwOTSim F d) A).IsPPT fotBoolIdealNetPort ctl := by
  obtain ⟨certA⟩ := hA
  have hB : Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ) :=
    PolyBounded.polynomiallyBounded <| by
      simpa only [encUnary_apply, List.length_replicate, Function.id_def] using
        (F.toPrimeOrderGroupFamily.computableInPolyTime_elemLenBound hd).polyBounded_length
  exact certA.isPPT_comp_of_replyBounded_boundedState (pvwOTSimCertificate F hd)
    (pvwOTSim_isReplyBounded F hB) (pvwStateBound F d) (polyBounded_pvwStateBound F hd)
    fun p q s y hy => (length_encPVWSimState_handle_le F d p q s y hy).trans (le_max_left _ _)

end Cslib.Crypto.Protocols.UC
