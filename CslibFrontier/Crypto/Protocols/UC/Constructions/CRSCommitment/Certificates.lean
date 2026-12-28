/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.SimStep
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.ShortWords

/-!
# Strict-PPT certificates for the simulator of the dual-mode DDH commitment

This module certifies the dummy-adversary simulator `crsCommitSim F d` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean` in the uniform strict-PPT
word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377, #5293). Its two steps are
certified as word programs in
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/SimStep.lean`; this module adds the
size bounds and assembles the certificate.

The simulator sanitizes its state on every entry and exit of an activation
(`sanitizeSimState`): stored words are clamped to `elemLenBound`, stored exponents are reduced
modulo the group order. So every reply it exports and every state it reaches after an activation
has size polynomial in the security parameter, from every state. Hence the simulator composes with
every strict-PPT adversary, with no admissibility condition on the adversary.

## Model boundary

Everything here is stated in this library's static-corruption, pull-based, uniform strict-PPT word
model; no equivalence with ITM UC [Canetti2020] is claimed. The strict-PPT certificates assume that
the family of group descriptions `d : ℕ → F.Desc` hard-wired into the simulator is computable in
polynomial time from the unary security parameter; `crsCommitSim_isReplyBounded` assumes only that
`fun κ => F.elemLenBound (d κ)` is `Cslib.PolynomiallyBounded` (no computability of `d`).

## Main results

* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.length_encNat_order_le_elemLenBound`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.polynomiallyBounded_elemLenBound`: shared
  element-length and group-order encoding bounds used here and in `CRSCommitment.ExecCut`.
* `Cslib.Crypto.Protocols.UC.crsCommitSim_isReplyBounded`: replies of `crsCommitSim F d` are
  polynomially bounded from every state whenever `fun κ => F.elemLenBound (d κ)` is polynomially
  bounded.
* `Cslib.Crypto.Protocols.UC.crsCommitSim_isPPT`: `crsCommitSim F d` is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_crsCommitSim`: the composition of `crsCommitSim F d`
  with every strict-PPT adversary is strict PPT.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM CRSCommitmentInternal

/-! ### Size of a sanitized state -/

/-- The encoding of a sanitized simulator state has length at most
`26 * B + 6 * (encNat q).length + 24`, for the clamp bound `B` and every positive modulus `q`. -/
private theorem length_encCRSSimState_sanitizeSimState_le {q : ℕ} (hq : 0 < q) (B : ℕ)
    (st : CRSSimState) :
    (encCRSSimState (sanitizeSimState B q st)).length ≤ 26 * B + 6 * (encNat q).length + 24 := by
  have hex : (encSilentOption encBool st.extracted).length ≤ 2 := by
    cases st.extracted <;> simp
  simp only [sanitizeSimState_eq, encCRSSimState_apply, encCRSSimStateFields, length_encProd,
    encBits_apply]
  grind [length_encNat_mono (Nat.mod_lt st.x hq).le,
    length_encNat_mono (Nat.mod_lt st.s hq).le, length_clampWord_le B st.wh,
    length_clampWord_le B st.wu, length_clampWord_le B st.wv, length_clampWord_le B st.wDelta,
    length_encOption_simCommit_sanitize_le hq B st.simCommit,
    length_encCRSSimRec_sanitize_le B st.recState]

/-! ### Replies and states of one activation -/

/-- The postcondition of one activation of the simulator at the description `desc`: the reply fits
the size predicate of the real network port, and the new state is sanitized. -/
private abbrev SimPost (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y : RoutedNetR CommitmentOutput CRSCommitFullNetR × CRSSimState) : Prop :=
  CRSCommitReplyFits (F.elemLenBound desc) (encNat (F.order desc)).length y.1 ∧
    ∃ st, y.2 = sanitizeSimState (F.elemLenBound desc) (F.order desc) st

private theorem crsCommitSimWith_handle_post (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (sI sR : ProbComp ℕ)
    (qIn : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ) (s : CRSSimState) :
    AllOut (SimPost F desc) (((crsCommitSimWith F desc C sI sR).handle qIn).run s) := by
  have hq := (F.prime_order desc).pos
  rcases qIn with _ | (_ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [crsCommitSimWith, StateT.run] <;>
    repeat' first | (refine allOut_bind fun _ => ?_) | split
  all_goals refine allOut_pure ⟨?_, _, rfl⟩
  all_goals first
    | trivial
    | exact ⟨length_clampWord_le _ _, length_clampWord_le _ _, length_clampWord_le _ _⟩
    | exact ⟨F.length_smul_encode_le_elemLenBound _ _ _, F.length_smul_encode_le_elemLenBound _ _ _⟩
    | exact (simCommit_sanitize_fits hq (by assumption)).1
    | exact length_encNat_mono (Nat.mod_lt _ hq).le
    | exact length_encNat_mono (simCommit_sanitize_fits hq (by assumption)).2.le

/-! ### The reply-length and state bounds -/

namespace CRSCommitmentInternal

/-- Because `F.encode desc` injects `F.Carrier desc` (of cardinality `F.order desc`) into binary
words of length at most `F.elemLenBound desc`, `F.order desc < 2 ^ (F.elemLenBound desc + 1)`, so
the binary encoding of `F.order desc` has at most `F.elemLenBound desc + 1` bits. Shared with
`CRSCommitment.ExecCut` so reply-bound and cap theorems need no separate order-length bound. -/
theorem length_encNat_order_le_elemLenBound (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    (encNat (F.order desc)).length ≤ F.elemLenBound desc + 1 := by
  let f (g : F.Carrier desc) : Cslib.BitString.shortWords (F.elemLenBound desc) :=
    ⟨F.encode desc g, Cslib.BitString.mem_shortWords.mpr (F.length_encode_le_elemLenBound desc g)⟩
  have hle := Nat.card_le_card_of_injective f fun _ _ h =>
    F.encode_injective desc (congrArg Subtype.val h)
  rw [F.card_carrier, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  exact length_encNat_le_of_lt_two_pow (hle.trans_lt (Cslib.BitString.card_shortWords_lt _))

/-- If `d` is computable in polynomial time from the unary security parameter, then
`fun κ => F.elemLenBound (d κ)` is `Cslib.PolynomiallyBounded`. Shared with
`CRSCommitment.ExecCut`. -/
theorem polynomiallyBounded_elemLenBound (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ) := by
  obtain ⟨c, e, hle⟩ := (F.computableInPolyTime_elemLenBound hd).polyBounded_length.exists_le
  exact Cslib.PolynomiallyBounded.of_forall_le c e fun κ => by
    simpa only [encUnary_apply, List.length_replicate] using hle κ

end CRSCommitmentInternal

/-- Every encoded reply that `crsCommitSim F d` exports on `crsCommitRealNetPort`, in any
activation from any state, has length polynomial in the security parameter whenever
`fun κ => F.elemLenBound (d κ)` is polynomially bounded (no computability of `d` is needed): at most
`5 * F.elemLenBound (d κ) + (encNat (F.order (d κ))).length + 8 ≤ 6 * F.elemLenBound (d κ) + 9` bits
(#8377, #5293, #10521; static-corruption, pull-based word model, not ITM UC [Canetti2020]). -/
theorem crsCommitSim_isReplyBounded (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    Machine.IsReplyBounded (crsCommitSim F d)
      (WordInterface.net fcomIdealNetPort) (WordInterface.net crsCommitRealNetPort) := by
  have hκ : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have hsec : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (·.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using hκ.polyBounded_length
  have hBP := (PolyBounded.of_polynomiallyBounded id hB).comp hsec
  refine ⟨fun p => 6 * F.elemLenBound (d p.secParam) + 9,
    ((PolyBounded.const 6).mul hBP).add (PolyBounded.const 9), fun p q s x hx => ?_⟩
  have h1 := length_crsCommitRealNetPort_reply_le
    (crsCommitSimWith_handle_post F (d p.secParam) p.corrupted _ _ q s x
      (ProbOracleComp.support_lowerWith_subset _ _ _ hx)).1
  have h2 := CRSCommitmentInternal.length_encNat_order_le_elemLenBound F (d p.secParam)
  dsimp only
  exact h1.trans (by omega)

/-! ### The certificate -/

/-- The state bound of one activation at the parameter `p`. -/
private noncomputable abbrev stateBound (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) : ℕ :=
  26 * F.elemLenBound (d p.secParam) + 6 * (encNat (F.order (d p.secParam))).length + 24

private theorem polyBounded_stateBound (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (stateBound F d) :=
  (((PolyBounded.const 26).mul (polyBounded_elemLenBound F hd)).add
    ((PolyBounded.const 6).mul (polyBounded_length_order F hd))).add (PolyBounded.const 24)

private theorem length_encCRSSimState_handle_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) (q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ) (s : CRSSimState)
    (y : RoutedNetR CommitmentOutput CRSCommitFullNetR × CRSSimState)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net fcomIdealNetPort) p.replyBound
        (((crsCommitSim F d p.secParam p.corrupted).handle q).run s))) :
    (encCRSSimState y.2).length ≤ stateBound F d p := by
  obtain ⟨_, hst⟩ := (crsCommitSimWith_handle_post F (d p.secParam) p.corrupted _ _ q s y
    (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2
  exact hst ▸ length_encCRSSimState_sanitizeSimState_le (F.prime_order _).pos _ _

/-- Strict-PPT certificate of the simulator `crsCommitSim F d` over `fcomIdealNetPort` and
`crsCommitRealNetPort`, for group descriptions `d κ` computable in polynomial time from the unary
security parameter (#8377, #5293; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). States are presented by `crsSimWordCodec` at every security parameter and
corruption set. The growth bound `26 * F.elemLenBound (d κ) + 6 * (encNat (F.order (d κ))).length +
24` does not depend on the request: it bounds the encoding of every state reached by an activation,
because every activation ends in a sanitized state. -/
private noncomputable def crsCommitSimCertificate (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PPTCertificate (crsCommitSim F d)
      (WordInterface.net fcomIdealNetPort) (WordInterface.net crsCommitRealNetPort) where
  codec _ _ := crsSimWordCodec
  init := crsCommitSim_init_isPPTOn F hd
  handle := crsCommitSim_handle_isOraclePPTOn F hd
  normalize := WordCodec.computable_normalize_ofDecoder crsSimStateDecoder
  growth p _ := stateBound F d p
  growth_poly := (polyBounded_stateBound F hd).comp (g := Prod.fst)
    (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  preserve p request s result hresult := by
    unfold wordHandle at hresult
    dsimp only at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact (length_encCRSSimState_handle_le F d p _ _ y hy).trans (Nat.le_add_left _ _)

/-- The simulator `crsCommitSim F d` is uniform strict PPT over `fcomIdealNetPort` and
`crsCommitRealNetPort`, when the group descriptions `d κ` are computable in polynomial time from
the unary security parameter (#8377, #5293; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). -/
theorem crsCommitSim_isPPT (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (crsCommitSim F d).IsPPT fcomIdealNetPort crsCommitRealNetPort :=
  ⟨crsCommitSimCertificate F hd⟩

/-- Composing `crsCommitSim F d` with any uniform strict-PPT real adversary `A` yields a uniform
strict-PPT ideal adversary `compSim (crsCommitSim F d) A`, with no admissibility condition on `A`,
via `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` (#8377, #5293; static-corruption,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_crsCommitSim (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR Q R}
    (hA : A.IsPPT crsCommitRealNetPort ctl) :
    (compSim (crsCommitSim F d) A).IsPPT fcomIdealNetPort ctl :=
  hA.elim fun certA => certA.isPPT_comp_of_replyBounded_boundedState (crsCommitSimCertificate F hd)
    (crsCommitSim_isReplyBounded F (CRSCommitmentInternal.polynomiallyBounded_elemLenBound F hd))
    (stateBound F d) (polyBounded_stateBound F hd)
    fun p q s y hy => (length_encCRSSimState_handle_le F d p q s y hy).trans (le_max_left _ _)

end Cslib.Crypto.Protocols.UC
