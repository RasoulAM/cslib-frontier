/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedExecCut
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Sharp echo-doubling and inert-party separations for pairwise UC embedding

Original counterexamples and inline boundary checks (no cited theorem) accompanying
`CslibFrontier/Crypto/Protocols/UC/PPT/PairEmbedExecCut.lean` toward `#6043` and `#10521`
(related: `#5293`, `#11047`).

## Main results

* `Cslib.Crypto.Protocols.UC.exists_embedPair_partyEcho_separation`: strict-PPT echo-doubling
  environments hit exact `RepliesFitOn` threshold `2 ^ κ + 1 ≤ L` (`κ ≥ 1`) and fail
  `Profile.execCut` on honest embedded parties, yet are admitted on inert or corrupted parties
  (and all are admitted by `(Profile.all _).withAdversaryCap`).
* `Cslib.Crypto.Protocols.UC.exists_embedDummySim_adversaryCap_inert_separation`: whenever an inert
  party exists, a stateless `SteadyAdversaryAdmissible` non-reply-bounded simulator separates
  `AdversaryCap` on `restrictPairEnv` from `AdversaryCap` on `embedDummySim`.
* `Cslib.Crypto.Protocols.UC.exists_embedPair_witness_echo_separation`: `Profile.all` witness and
  `pairEmbedSteadyExecCutSource` hardening hold while the matched `Profile.execCut` witness fails
  for every pair of distinct parties.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM Computational

section Separations

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private def doubleLoop {ι : Type} {E : ι → Type} (mkQ : List Bool → ι)
    (getW : (w : List Bool) → E (mkQ w) → List Bool) (k : ℕ) (w : List Bool) :
    ProbOracleComp E (List Bool) :=
  OracleComp.iterate k (fun u => getW u <$> ProbOracleComp.query (mkQ u)) w

private theorem repliesFitOn_doubleLoop_iff {ιI ιE State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {mkQ : List Bool → ιE} {getW : (w : List Bool) → E (mkQ w) → List Bool}
    {mkR : (w : List Bool) → E (mkQ w)} {s : m.State} {sO : State}
    (hstep : ∀ w, (m.handle (mkQ w)).run s = pure (mkR w, s))
    (hget : ∀ w, getW w (mkR w) = w ++ w)
    (hlen : ∀ w, (iE.reply (mkQ w) (mkR w)).length = 2 * w.length + 1) :
    ∀ (k : ℕ) (w : List Bool), 1 ≤ k →
      (RepliesFitOn m iI iE b L o (doubleLoop mkQ getW k w >>= fun _ => pure true) s sO ↔
        2 ^ k * w.length + 1 ≤ L)
  | 0, _, hk => by omega
  | k + 1, w, _ => by
    dsimp only [doubleLoop]
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_map_left,
      repliesFitOn_query_pure_iff (hstep w), hlen w, hget w]
    cases k with
    | zero =>
      rw [OracleComp.iterate_zero, pure_bind, pow_one]
      exact ⟨And.left, fun h => ⟨h, RepliesFitOn.pure true s sO⟩⟩
    | succ k =>
      change _ ∧ RepliesFitOn m iI iE b L o
        (doubleLoop mkQ getW (k + 1) (w ++ w) >>= fun _ => pure true) s sO ↔ _
      rw [repliesFitOn_doubleLoop_iff hstep hget hlen (k + 1) (w ++ w) (Nat.succ_pos k),
        List.length_append, ← Nat.two_mul, ← Nat.mul_assoc, ← pow_succ]
      have h2 : 2 ≤ 2 ^ (k + 2) := (pow_one 2).symm.le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact ⟨And.right, fun h => ⟨(Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1).trans h, h⟩⟩

private theorem isOraclePPTOn_lowerWith_doubleLoop {ι α : Type} {E : ι → Type}
    (iE : WordInterface E) {ea : α ↪ List Bool} (ch : iE.Channel)
    {mkQ : List Bool → ι} {getW : (w : List Bool) → E (mkQ w) → List Bool}
    {decW : List Bool → List Bool} {cnt lim : α → ℕ}
    (hch : ∀ w, iE.channel (mkQ w) = ch)
    (hreq : ComputableInPolyTime (fun w => iE.request (mkQ w)) encBits encBits)
    (hdecW : ComputableInPolyTime decW encBits encBits)
    (hdecEq : ∀ w u, getW w (iE.decodeReply (mkQ w) u) = decW u)
    (hdecLen : ∀ u, (decW u).length ≤ u.length)
    (hcnt : ComputableInPolyTime cnt ea encUnary) (hlim : ComputableInPolyTime lim ea encUnary) :
    IsOraclePPTOn ea encBits fun a =>
      ProbOracleComp.lowerWith iE (lim a) (doubleLoop mkQ getW (cnt a) [true]) := by
  let step : α → List Bool → FunctionOracleComp iE.Channel (List Bool) := fun a w =>
    decW <$> (List.take (lim a) <$> ProbOracleComp.query (ch, iE.request (mkQ w)))
  have hstep : IsOraclePPTOn (encProd ea encBits) encBits (fun p => step p.1 p.2) :=
    (IsOraclePPTOn.query_take ch (hreq.comp (.snd _ _)) (hlim.comp (.fst _ _))).map hdecW
  refine (IsOraclePPTOn.iterateWith_of_bounded_growth hcnt (.const [true]) hstep hlim.polyBounded
    fun a w nxt hnxt => ?_).of_eq fun a => ?_
  · supp_cases hnxt [step] with ⟨_, ⟨u, _, rfl⟩, rfl⟩
    exact ((hdecLen _).trans (List.length_take_le _ u)).trans (Nat.le_add_left _ _)
  · simp only [doubleLoop, ProbOracleComp.lowerWith, ProbOracleComp.simulate,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
    refine congrArg (fun f => OracleComp.iterate (cnt a) f [true]) (funext fun w => ?_)
    change step a w = ProbOracleComp.simulate (iE.lowerQuery (lim a))
      (getW w <$> ProbOracleComp.query (mkQ w))
    simp only [step, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, hch w, Functor.map_map, hdecEq]

private theorem exists_envCap_lt_two_pow {cap : EnvParam → ℕ}
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) (rb : ℕ) :
    ∃ κ : ℕ, 1 ≤ κ ∧ cap ⟨κ, rb, []⟩ < 2 ^ κ := by
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, rb, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκ1, hκR⟩ := ((Filter.eventually_ge_atTop 1).and
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
      (by norm_num : (1 : ℝ) < 2))).exists
  have hle : cap ⟨κ, rb, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  exact ⟨κ, hκ1, lt_of_le_of_lt hle (by exact_mod_cast hκR)⟩

private def mkPUnitCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    (h : ℕ → Finset (Fin 2) → (q : ιE) → StateT PUnit (ProbOracleComp I) (E q))
    (hh : IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => ⟨PUnit, pure .unit, h κ C⟩) iI iE
        (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2)) :
    PPTCertificate (fun κ C => ⟨PUnit, pure .unit, h κ C⟩) iI iE where
  codec _ _ := punitWordCodec
  init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  normalize := .const []
  growth _ _ := 0
  growth_poly := .const 0
  handle := hh
  preserve _ _ _ _ hm := by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hm
    exact le_rfl

private def mkStatelessProto {In Out NQ NR : Type} (fP : In → Option Out) (fN : NQ → NR) :
    Protocol 2 In Out NQ NR :=
  fun _ _ => ⟨PUnit, pure .unit, fun | .inl (_, x) => pure (fP x) | .inr q => pure (fN q)⟩

private theorem mkStatelessProto_isPPT {In Out NQ NR : Type}
    (inPort : WordPort In Out) (net : WordPort NQ NR) {fP : In → Option Out} {fN : NQ → NR}
    (hP : ComputableInPolyTime fP inPort.query (encSilentOption inPort.reply))
    (hN : ComputableInPolyTime fN net.query net.reply) :
    (mkStatelessProto fP fN).IsPPT inPort.party net := by
  let p2 := WordPort.party (n := 2) inPort
  let E := encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits
  have hw : ComputableInPolyTime (fun x : PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool =>
      x.2.1.2) E encBits := by realize_ppt [E, encHandlerCall]
  exact ⟨mkPUnitCert _ (IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (tag := fun x : PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool => x.2.1.1)
    (branch := fun c (x : PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool) =>
      wordHandle (mkStatelessProto fP fN) .empty (.protocol p2 net)
        (fun _ _ => punitWordCodec) x.1 (c, x.2.1.2) x.2.2)
    (by realize_ppt [encHandlerCall]) fun
    | .inl () => (((hP.comp ((ComputableInPolyTime.snd _ _).comp
        (p2.queryDecoder.computableInPolyTime.comp hw))).encoding_comp).prod
        (.const [])).isOraclePPTOn
    | .inr () => (((hN.comp (net.queryDecoder.computableInPolyTime.comp hw)).encoding_comp).prod
        (.const [])).isOraclePPTOn)⟩

private theorem not_isReplyBounded_of_unbounded {n : ℕ} {ιI ιE : Type} {I : ιI → Type}
    {E : ιE → Type} {M : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E}
    (h : ∀ B : ℕ, ∃ (q : ιE) (s : (M 0 ∅).State) (r : E q),
      ((M 0 ∅).handle q).run s = pure (r, s) ∧ B < (iE.reply q r).length) :
    ¬ Machine.IsReplyBounded M iI iE := fun ⟨bd, _, hle⟩ => by
  obtain ⟨q, s, r, hrun, hlt⟩ := h (bd ⟨0, 0, ∅⟩)
  exact not_le_of_gt hlt (hle ⟨0, 0, ∅⟩ q s (r, s) (by
    rw [hrun, ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton_self _))

private def silentProto : Protocol 2 Unit Unit Unit Unit :=
  mkStatelessProto (fun _ => none) (fun _ => ())
private def netEchoProto : Protocol 2 Unit Unit (List Bool) (List Bool) :=
  mkStatelessProto (fun _ => none) (fun w => w ++ w)
private theorem silentProto_isPPT : silentProto.IsPPT uPort.party uPort :=
  mkStatelessProto_isPPT uPort uPort (.const none) (.const ())
private theorem netEchoProto_isPPT : netEchoProto.IsPPT uPort.party bPort :=
  mkStatelessProto_isPPT uPort bPort (.const none) (by realize_ppt [bPort, WordPort.ofDecoder])

private theorem length_cons_append_self (w : List Bool) :
    (true :: (w ++ w)).length = 2 * w.length + 1 := by simp [Nat.two_mul]

private theorem partyEchoEnv_isPPT {n : ℕ} [NeZero n] (i : Fin n) :
    Environment.IsPPT (n := n)
      (fun κ _ => doubleLoop (fun w => Sum.inl (i, w)) (fun _ r => r.getD []) κ [true] >>=
        fun _ => pure true) (WordPort.party (n := n) bPort)
      ((WordPort.party (n := n) bPort).sum uPort) := by
  let pN := WordPort.party (n := n) bPort
  have hreq : ComputableInPolyTime (fun w : List Bool => pN.query (i, w)) encBits encBits :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin n)) i).prod .id').encoding_comp
  exact ((isOraclePPTOn_lowerWith_doubleLoop (.exec pN (pN.sum uPort)) (ea := encEnvParam) (.inl ())
    (mkQ := fun w => Sum.inl (i, w)) (getW := fun _ r => r.getD []) (decW := List.tail)
    (cnt := EnvParam.secParam) (lim := EnvParam.replyBound) (fun _ => rfl) hreq .bitsTail
    (fun _ u => by cases u <;> rfl) (fun u => by simp) (by realize_ppt) (by realize_ppt)).map
      (.const true)).of_eq fun _ => by
    simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
      map_eq_bind_pure_comp, Function.comp_def]
    rfl

/-- **Active-vs-inert party echo-doubling separation (`#10521`):** strict-PPT `Z i` (none
`HasPolyRequestCost`, all admitted by `(Profile.all _).withAdversaryCap` under `dummyAdversary`) hit
exact `RepliesFitOn` threshold `2 ^ κ + 1 ≤ L` (`κ ≥ 1`) and fail `Profile.execCut` on honest
embedded parties, yet are admitted by `Profile.execCut` on inert or corrupted parties. -/
theorem exists_embedPair_partyEcho_separation {n : ℕ} [NeZero n] (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    let bp := WordPort.ofDecoder Decoder.bits Decoder.bits
    let up := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pN := WordPort.party (n := n) bp
    ∃ (φ : Protocol 2 (List Bool) (List Bool) Unit Unit)
      (Z : Fin n → Environment n (List Bool) (List Bool)
        (RoutedNetQ n (List Bool) Unit) (RoutedNetR (List Bool) Unit)),
      φ.IsPPT bp.party up ∧ ¬ Machine.IsReplyBounded (φ.embedPair p0 p1 hne) .empty
        (.protocol pN up) ∧
      (∀ i, (Z i).IsPPT pN (pN.sum up) ∧ ¬ HasPolyRequestCost pN (pN.sum up) (Z i)) ∧
      (∀ i C, ((Profile.all (pN.sum up)).withAdversaryCap pN (pN.sum up)).Tests
        pN (pN.sum up) (dummyAdversary n _ _) C (Z i)) ∧
      (∀ i C, (i = p0 ∨ i = p1) → i ∉ C →
        (∀ κ L, 1 ≤ κ → ((∀ s ∈ (φ.embedPair p0 p1 hne κ C).init.eval.support,
          RepliesFitOn (corruptRouter C (φ.embedPair p0 p1 hne κ C)) .empty (.exec pN (pN.sum up))
            0 L (fun q => q.1.elim) (Z i κ []) s ()) ↔ 2 ^ κ + 1 ≤ L)) ∧
        ¬ (Profile.execCut pN up (pN.sum up) (φ.embedPair p0 p1 hne)).Tests
          pN (pN.sum up) (dummyAdversary n _ _) C (Z i)) ∧
      (∀ i C, ((i ≠ p0 ∧ i ≠ p1) ∨ i ∈ C) →
        (Profile.execCut pN up (pN.sum up) (φ.embedPair p0 p1 hne)).Tests
          pN (pN.sum up) (dummyAdversary n _ _) C (Z i)) := by
  intro bp up pN
  let φ := mkStatelessProto (fun w : List Bool => some (w ++ w)) (fun _ : Unit => ())
  let Z (i : Fin n) : Environment n (List Bool) (List Bool)
      (RoutedNetQ n (List Bool) Unit) (RoutedNetR (List Bool) Unit) := fun κ _ =>
    doubleLoop (fun w => Sum.inl (i, w)) (fun _ r => r.getD []) κ [true] >>= fun _ => pure true
  refine ⟨φ, Z, mkStatelessProto_isPPT bp up ((by realize_ppt : ComputableInPolyTime
      (fun w : List Bool => true :: (w ++ w)) encBits encBits).of_enc_eq fun _ => rfl) (.const ()),
    fun hrb => not_isReplyBounded_of_unbounded (fun B =>
      ⟨.inl (0, List.replicate (B + 1) false), PUnit.unit, _, rfl,
        (length_cons_append_self _).symm ▸ by
          rw [List.length_replicate]
          omega⟩) ((Machine.isReplyBounded_embedPair_iff bp up p0 p1 hne φ).mp hrb),
    fun i => ⟨partyEchoEnv_isPPT i, fun ⟨B, _, hB⟩ => ?_⟩,
    fun i _ => ⟨partyEchoEnv_isPPT i, trivial, adversaryCap_dummy _ _ _ _⟩,
    fun i C hmem hiC => ?_, fun i C hsil => ⟨partyEchoEnv_isPPT i, adversaryCap_dummy _ _ _ _,
      fun _ => 0, .const 0, fun e _ o sO s0 _ => ?_⟩⟩
  · have h2 := hB 2 []
    simp only [Z, doubleLoop, OracleComp.iterate_succ_bind, OracleComp.iterate_zero, bind_assoc,
      bind_map_left, pure_bind] at h2
    have hq := (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.IsCostBounded.liftBind_iff.mp h2).2
        (some (List.replicate (B (2, []) + 1) false)))).1
    change (encProd (encFinEnum (Fin n)) encBits (i, List.replicate (B (2, []) + 1) false)).length +
      1 ≤ B (2, []) - _ at hq
    enc_len at hq
  · have hthr (κ L : ℕ) (hκ : 1 ≤ κ) : (∀ s ∈ (φ.embedPair p0 p1 hne κ C).init.eval.support,
        RepliesFitOn (corruptRouter C (φ.embedPair p0 p1 hne κ C)) .empty (.exec pN (pN.sum up))
          0 L (fun q => q.1.elim) (Z i κ []) s ()) ↔ 2 ^ κ + 1 ≤ L := by
      have hd := repliesFitOn_doubleLoop_iff (m := corruptRouter C (φ.embedPair p0 p1 hne κ C))
        (iI := .empty) (iE := .exec pN (pN.sum up)) (b := 0) (L := L) (o := fun q => q.1.elim)
        (mkQ := fun w => Sum.inl (i, w)) (getW := fun _ r => r.getD [])
        (mkR := fun w => some (w ++ w)) (s := PUnit.unit) (sO := ()) (fun w => by
          rw [corruptRouter_handle_inl_of_notMem C _ hiC]
          rcases hmem with h | h <;> simp only [φ, Protocol.embedPair, h, pairIndex_p0,
            pairIndex_p1, mkStatelessProto] <;> rfl) (fun _ => rfl) length_cons_append_self κ [true]
        hκ
      simp only [List.length_singleton, mul_one] at hd
      exact ⟨fun h => hd.mp (h .unit (show PUnit.unit ∈ (ProbComp.eval (pure .unit)).support by
        simp [ProbComp.eval_pure])), fun h ⟨⟩ _ => hd.mpr h⟩
    refine ⟨hthr, fun ⟨_, _, cap, hcap, hfit⟩ => ?_⟩
    obtain ⟨κ, hκ, hlt⟩ := exists_envCap_lt_two_pow hcap 0
    exact not_le_of_gt (Nat.lt_succ_of_lt hlt) ((hthr κ _ hκ).mp fun s hs => by
      simpa only [absorbAdversary_dummy] using hfit ⟨κ, 0, []⟩ Unit (fun q => q.1.elim) () s hs)
  · rw [absorbAdversary_dummy]
    have hnone (w : List Bool) : ((corruptRouter C (φ.embedPair p0 p1 hne e.secParam C)).handle
        (.inl (i, w))).run s0 = pure (none, s0) := by
      by_cases hiC : i ∈ C
      · simp only [corruptRouter_handle_inl_of_mem C _ hiC, StateT.run_pure]
      · simp only [corruptRouter_handle_inl_of_notMem C _ hiC,
          Protocol.embedPair_handle_inl_of_ne hne (hsil.resolve_right hiC).1
            (hsil.resolve_right hiC).2]
        rfl
    dsimp only [Z]
    generalize [true] = w
    induction e.secParam generalizing w with
    | zero => exact RepliesFitOn.pure true s0 sO
    | succ k ih =>
      simp only [doubleLoop, OracleComp.iterate_succ_bind, bind_assoc, bind_map_left]
      exact (repliesFitOn_query_pure_iff (hnone w)).mpr ⟨Nat.zero_le _, ih []⟩

private def echoDoubleSim : ExecAdversary 2 Unit Unit Unit Unit
    (RoutedNetQ 2 Unit (List Bool)) (RoutedNetR Unit (List Bool)) :=
  fun _ _ => ⟨PUnit, pure .unit, fun | .inl _ => pure (.inl none) | .inr w => pure (.inr (w ++ w))⟩

private theorem echoDoubleSim_steady :
    SteadyAdversaryAdmissible (uPort.party.sum uPort) (uPort.party.sum bPort) echoDoubleSim := by
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let cert : PPTCertificate echoDoubleSim (.net (uPort.party.sum uPort))
      (.net (uPort.party.sum bPort)) :=
    mkPUnitCert _ ((IsOraclePPTOn.cond (input := E)
      (condition := fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2.headD false)
      (by realize_ppt [E, encHandlerCall])
      ((by realize_ppt [E, encHandlerCall] : ComputableInPolyTime
        (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
          (true :: (x.2.1.2.tail ++ x.2.1.2.tail), ([] : List Bool)))
        E (encProd encBits encBits)).isOraclePPTOn)
      (ComputableInPolyTime.const ([false], [])).isOraclePPTOn).of_eq fun ⟨_, ⟨⟨⟩, w⟩, _⟩ => by
        dsimp only [wordHandle, WordInterface.net, WordPort.sum, Decoder.sum, echoDoubleSim,
          punitWordCodec, StateT.run]
        cases w.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl)
  exact ⟨⟨cert, fun _ _ _ => le_rfl⟩, fun _ _ => 0, .const 0, fun _ w _ => by
    dsimp only [echoDoubleSim, StateT.run]
    cases ((WordPort.party (n := 2) uPort).sum bPort).queryDecoder.decode w <;> exact .pure _ 0⟩

private def triggerEchoEnv {n : ℕ} (i : Fin n) :
    Environment n Unit Unit (RoutedNetQ n Unit (List Bool)) (RoutedNetR Unit (List Bool)) :=
  fun κ _ => queryParty i () >>= fun r => if r.isSome then
    doubleLoop (fun w => Sum.inr (Sum.inr w)) (fun _ => Sum.elim (fun _ => []) id) κ [true] >>=
      fun _ => pure true else pure true

private theorem triggerEchoEnv_isPPT {n : ℕ} [NeZero n] (i : Fin n) :
    (triggerEchoEnv i).IsPPT uPort.party (uPort.party.sum bPort) := by
  let pN := WordPort.party (n := n) uPort
  let iE := WordInterface.exec pN (pN.sum bPort)
  let decW : List Bool → List Bool := fun u => if u.headD false then u.tail else []
  have hne' : ComputableInPolyTime (fun w : List Bool => (pN.replyDecoder.decode w).isSome)
      encBits encBool := (by realize_ppt : ComputableInPolyTime (fun w : List Bool => !w.isEmpty)
        encBits encBool).of_enc_eq fun w => by cases w <;> rfl
  have hq := (IsOraclePPTOn.query_take (show iE.Channel from Sum.inl ()) (.const (pN.query (i, ())))
    (limit := EnvParam.replyBound) (by realize_ppt)).map hne'
  have hloop := (isOraclePPTOn_lowerWith_doubleLoop iE (ea := encProd encEnvParam encBool) (.inr ())
    (mkQ := fun w => Sum.inr (Sum.inr w)) (getW := fun _ => Sum.elim (fun _ => []) id)
    (decW := decW)
    (cnt := fun x => x.1.secParam) (lim := fun x => x.1.replyBound) (fun _ => rfl)
    (show ComputableInPolyTime (fun w : List Bool => true :: w) encBits encBits by realize_ppt)
    (by realize_ppt [decW])
    (fun _ u => by
      dsimp only [iE, WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.sum,
        Decoder.sum, decW]
      cases u.headD false <;> rfl)
    (fun u => by
      dsimp only [decW]
      split_ifs <;> simp)
    (by realize_ppt) (by realize_ppt)).map (output := encBool) (.const true)
  let k : EnvParam → Bool → FunctionOracleComp iE.Channel Bool := fun e b =>
    if b = true then (fun _ => true) <$> ProbOracleComp.lowerWith iE e.replyBound
      (doubleLoop (fun w => Sum.inr (Sum.inr w)) (fun _ => Sum.elim (fun _ => []) id)
        e.secParam [true]) else pure true
  have hk : IsOraclePPTOn (encProd encEnvParam encBool) encBool (fun pair => k pair.1 pair.2) :=
    IsOraclePPTOn.cond (.snd encEnvParam encBool) hloop
      (ComputableInPolyTime.const true).isOraclePPTOn
  refine (hq.bind_with hk).of_eq fun e => ?_
  simp only [triggerEchoEnv, queryParty, ProbOracleComp.lowerWith_bind, bind_map_left]
  have hr : ProbOracleComp.lowerWith (WordInterface.exec uPort.party (uPort.party.sum bPort))
      e.replyBound (ProbOracleComp.query (Sum.inl (i, ()))) =
      pN.replyDecoder.decode <$> (List.take e.replyBound <$>
        (ProbOracleComp.query (Sum.inl (), pN.query (i, ())) :
          FunctionOracleComp iE.Channel (List Bool))) := ProbOracleComp.simulate_query _ _
  rw [hr]
  refine Eq.trans ?_ (bind_map_left (m := FunctionOracleComp iE.Channel)
    pN.replyDecoder.decode _ _).symm
  refine Eq.trans ?_ (bind_map_left (m := FunctionOracleComp iE.Channel)
    (List.take e.replyBound) _ _).symm
  refine congrArg (Bind.bind (m := FunctionOracleComp iE.Channel) _) (funext fun a => ?_)
  dsimp only [k, iE, pN]
  cases ((WordPort.party (n := n) uPort).replyDecoder.decode (List.take e.replyBound a)).isSome
  · exact (ProbOracleComp.lowerWith_pure _ _ _).symm
  · refine (map_eq_bind_pure_comp _ (fun _ => true) _).trans ?_
    refine Eq.trans ?_ (ProbOracleComp.lowerWith_bind _ _ _ _).symm
    exact congrArg (Bind.bind _) (funext fun _ => (ProbOracleComp.lowerWith_pure _ _ _).symm)

private theorem not_adversaryCap_echoDoubleSim_trigger {n : ℕ} [NeZero n]
    (p0 p1 i : Fin n) (hne : p0 ≠ p1) (C : Finset (Fin n)) :
    ¬ AdversaryCap uPort.party (uPort.party.sum uPort) (uPort.party.sum bPort)
      (embedDummySim p0 p1 hne echoDoubleSim) C (triggerEchoEnv i) := fun ⟨cap, hcap, hfit⟩ => by
  obtain ⟨κ, hκ, hlt⟩ := exists_envCap_lt_two_pow hcap 1
  let pN := WordPort.party (n := n) uPort
  let oN : (Unit ⊕ Unit) × List Bool → StateT Unit PMF (List Bool) := fun _ => pure [true]
  let M := liftAdversary (n := n) (In := Unit) (Out := Unit)
    (embedDummySim p0 p1 hne echoDoubleSim κ C)
  have hf0 : RepliesFitOn M (.exec pN (pN.sum uPort)) (.exec pN (pN.sum bPort)) 1 (cap ⟨κ, 1, []⟩)
      oN (triggerEchoEnv i κ []) PUnit.unit () :=
    hfit ⟨κ, 1, []⟩ Unit oN () PUnit.unit (by
      change PUnit.unit ∈ (ProbComp.eval (pure PUnit.unit)).support
      simp [ProbComp.eval_pure])
  have hmem : ((some (), PUnit.unit), ()) ∈ (ProbOracleComp.runWith oN (ProbOracleComp.lowerWith
      (.exec pN (pN.sum uPort)) 1 ((M.handle (.inl (i, ()))).run PUnit.unit)) ()).support :=
    (runWith_lowerWith_liftAdv_inl pN (pN.sum uPort) 1
      (embedDummySim p0 p1 hne echoDoubleSim κ C) oN (i, ()) PUnit.unit ()).symm ▸
      (PMF.mem_support_map_iff _ _ _).mpr
        ⟨([true], ()), (PMF.mem_support_pure_iff _ _).mpr rfl, rfl⟩
  have hf := (repliesFitOn_query_iff.mp hf0 (some ()) PUnit.unit () hmem).2
  dsimp only [Option.isSome_some, ↓reduceIte] at hf
  have hle := (repliesFitOn_doubleLoop_iff (m := M) (iI := .exec pN (pN.sum uPort))
    (iE := .exec pN (pN.sum bPort)) (b := 1) (L := cap ⟨κ, 1, []⟩) (o := oN)
    (mkQ := fun w => Sum.inr (Sum.inr w)) (getW := fun _ => Sum.elim (fun _ => []) id)
    (mkR := fun w => Sum.inr (w ++ w)) (s := PUnit.unit) (sO := ()) (fun _ => rfl) (fun _ => rfl)
    length_cons_append_self κ [true] hκ).mp hf
  simp only [List.length_singleton, mul_one] at hle
  omega

/-- **Sharpness of `PairActivePartyEnv`:** whenever an inert party `i ∉ {p0, p1}` exists, a
stateless `SteadyAdversaryAdmissible` strict-PPT (non-reply-bounded) `S` and strict-PPT `Z` satisfy
`AdversaryCap` for `S` on `restrictPairEnv p0 p1 hne Z` yet fail `AdversaryCap` for
`embedDummySim p0 p1 hne S` on `Z` (for every `C`). -/
theorem exists_embedDummySim_adversaryCap_inert_separation {n : ℕ} [NeZero n]
    (p0 p1 i : Fin n) (hne : p0 ≠ p1) (h0 : i ≠ p0) (h1 : i ≠ p1) :
    let up := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bp := WordPort.ofDecoder Decoder.bits Decoder.bits
    let p2 := WordPort.party (n := 2) up
    let pN := WordPort.party (n := n) up
    ∃ (S : ExecAdversary 2 Unit Unit Unit Unit
        (RoutedNetQ 2 Unit (List Bool)) (RoutedNetR Unit (List Bool)))
      (Z : Environment n Unit Unit (RoutedNetQ n Unit (List Bool)) (RoutedNetR Unit (List Bool))),
      SteadyAdversaryAdmissible (p2.sum up) (p2.sum bp) S ∧ S.IsPPT (p2.sum up) (p2.sum bp) ∧
      Z.IsPPT pN (pN.sum bp) ∧ ¬ Machine.IsReplyBounded S (.net (p2.sum up)) (.net (p2.sum bp)) ∧
      (∀ C, AdversaryCap p2 (p2.sum up) (p2.sum bp) S (pairCorrupt p0 p1 hne C)
        (restrictPairEnv p0 p1 hne Z)) ∧
      (∀ C, ¬ AdversaryCap pN (pN.sum up) (pN.sum bp) (embedDummySim p0 p1 hne S) C Z) := by
  obtain ⟨cS, _⟩ := echoDoubleSim_steady.steady
  exact ⟨echoDoubleSim, triggerEchoEnv i, echoDoubleSim_steady, ⟨cS⟩, triggerEchoEnv_isPPT i,
    not_isReplyBounded_of_unbounded (fun B =>
      ⟨.inr (List.replicate (B + 1) false), PUnit.unit, _, rfl, by
        change B < (true :: (List.replicate (B + 1) false ++ List.replicate (B + 1) false)).length
        simp only [length_cons_append_self, List.length_replicate]
        omega⟩),
    fun C => ⟨fun _ => 0, .const 0, fun e _ o sO s0 _ => by
      rw [restrictPairEnv_eq_simulate]
      simp only [triggerEchoEnv, queryParty, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, restrictQuery, pairIndex_of_ne hne h0 h1, pure_bind,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.simulate_pure]
      exact RepliesFitOn.pure true s0 sO⟩,
    not_adversaryCap_echoDoubleSim_trigger p0 p1 i hne⟩

/-- **Sharp `Profile.all` vs `Profile.execCut` witness separation (`#10521`):** for every `n` and
`p0 ≠ p1 : Fin n`, a non-reply-bounded `π.embedPair` and stateless `SteadyAdversaryAdmissible`
`embedDummySim p0 p1 hne S` witness `Profile.all → Profile.all` (and harden to
`pairEmbedSteadyExecCutSource → Profile.execCut`), yet fail `Profile.execCut → Profile.execCut` on
a strict-PPT `Z` admitted by `Profile.execCut` of `π.embedPair`. -/
theorem exists_embedPair_witness_echo_separation {n : ℕ} [NeZero n]
    (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    let up := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bp := WordPort.ofDecoder Decoder.bits Decoder.bits
    let pN := WordPort.party (n := n) up
    ∃ (π : Protocol 2 Unit Unit (List Bool) (List Bool)) (φ : Protocol 2 Unit Unit Unit Unit)
      (S : ExecAdversary 2 Unit Unit Unit Unit
        (RoutedNetQ 2 Unit (List Bool)) (RoutedNetR Unit (List Bool))),
      π.IsPPT up.party bp ∧ φ.IsPPT up.party up ∧
      ¬ Machine.IsReplyBounded (π.embedPair p0 p1 hne) .empty (.protocol pN bp) ∧
      Witness pN (pN.sum bp) (Profile.all (pN.sum bp)) (Profile.all (pN.sum up))
        (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
        (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) ∧
      EmulatesOn pN (pN.sum bp)
        (pairEmbedSteadyExecCutSource pN bp (pN.sum bp) (π.embedPair p0 p1 hne))
        (Profile.execCut pN up (pN.sum bp) (φ.embedPair p0 p1 hne))
        (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) ∧
      ¬ Witness pN (pN.sum bp) (Profile.execCut pN bp (pN.sum bp) (π.embedPair p0 p1 hne))
        (Profile.execCut pN up (pN.sum bp) (φ.embedPair p0 p1 hne))
        (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
        (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) := by
  obtain ⟨cS, _⟩ := echoDoubleSim_steady.steady
  have hexec (C : Finset (Fin 2))
      (W : Environment 2 Unit Unit (RoutedNetQ 2 Unit (List Bool)) (RoutedNetR Unit (List Bool)))
      (κ : ℕ) (z : List Bool) :
      exec netEchoProto (dummyAdversary 2 _ _) C W κ z =
        exec silentProto echoDoubleSim C W κ z := by
    refine congrArg Machine.closeProgram ?_
    have h := Machine.link_simulate (execMachine netEchoProto (dummyAdversary 2 _ _) κ C)
      (execMachine silentProto echoDoubleSim κ C) (fun _ => (PUnit.unit, PUnit.unit))
      ProbOracleComp.query rfl (fun q s => ?_) (W κ z)
    · rwa [ProbOracleComp.simulate_query_self] at h
    · rw [ProbOracleComp.simulate_query_self]
      rcases q with ⟨j, ⟨⟩⟩ | ⟨⟨j, ⟨⟩⟩ | w⟩
      · by_cases hj : j ∈ C
        · refine (congrArg (StateT.run · (PUnit.unit, PUnit.unit))
            (execMachine_handle_inl_of_mem _ _ _ _ hj ())).trans (Eq.trans ?_
              (congrArg _ (congrArg (StateT.run · s)
                (execMachine_handle_inl_of_mem _ _ _ _ hj ()).symm)))
          rfl
        · refine (execMachine_handle_inl_of_notMem _ _ _ _ hj () _).trans
            (Eq.trans ?_ (congrArg _ (execMachine_handle_inl_of_notMem _ _ _ _ hj () _).symm))
          rfl
      · refine (execMachine_handle_inr _ _ _ _ _ _).trans
          (Eq.trans ?_ (congrArg _ (execMachine_handle_inr _ _ _ _ _ _).symm))
        have hc : ((corruptRouter C (netEchoProto κ C)).handle (.inr (.inl (j, ())))).run
            PUnit.unit = pure (.inl none, PUnit.unit) := by
          by_cases hj : j ∈ C <;>
            simp only [corruptRouter, routeNet, hj, ↓reduceIte, netEchoProto, mkStatelessProto] <;>
            rfl
        exact congrArg (fun t => (fun x : (RoutedNetR Unit (List Bool) × PUnit) × PUnit =>
          (x.1.1, x.1.2, x.2)) <$> (t >>= fun p => pure ((p.1, PUnit.unit), p.2))) hc
      · refine (execMachine_handle_inr _ _ _ _ _ _).trans
          (Eq.trans ?_ (congrArg _ (execMachine_handle_inr _ _ _ _ _ _).symm))
        rfl
  have hch : Witness uPort.party (uPort.party.sum bPort) (Profile.all (uPort.party.sum bPort))
      (Profile.all (uPort.party.sum uPort)) netEchoProto silentProto (dummyAdversary 2 _ _)
      echoDoubleSim :=
    ⟨⟨⟨cS⟩, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩,
      fun C W _ => Close.of_eval_eq fun κ z => congrArg ProbComp.eval (hexec C W κ z)⟩
  refine ⟨netEchoProto, silentProto, echoDoubleSim, netEchoProto_isPPT, silentProto_isPPT,
    fun hrb => not_isReplyBounded_of_unbounded (fun B =>
      ⟨.inr (List.replicate (B + 1) false), PUnit.unit, _, rfl, by
        change B < (List.replicate (B + 1) false ++ List.replicate (B + 1) false).length
        simp only [List.length_append, List.length_replicate]
        omega⟩) ((Machine.isReplyBounded_embedPair_iff uPort bPort p0 p1 hne netEchoProto).mp hrb),
    ⟨⟨hch.eligible.1.embedDummySim uPort p0 p1 hne, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩,
      fun _ _ h => close_embedPair_of_dummy p0 p1 hne
        (hch.close _ _ ⟨h.1.restrictPairEnv p0 p1 hne, trivial⟩)⟩,
    embedPair_steady_execCut_harden_of_all uPort bPort uPort _ p0 p1 hne silentProto_isPPT
      echoDoubleSim_steady.requestCostBounded hch, fun w => ?_⟩
  refine not_adversaryCap_echoDoubleSim_trigger p0 p1 p0 hne ∅ (w.carry ∅ (triggerEchoEnv p0)
    ⟨triggerEchoEnv_isPPT p0, adversaryCap_dummy _ _ _ _, fun _ => 0, .const 0,
      fun e _ o sO s0 _ => ?_⟩).2.1
  rw [absorbAdversary_dummy]
  have hp : ((corruptRouter ∅ (netEchoProto.embedPair p0 p1 hne e.secParam ∅)).handle
      (.inl (p0, ()))).run s0 = pure (none, s0) := by
    rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty p0)]
    simp only [Protocol.embedPair, pairIndex_p0, netEchoProto, mkStatelessProto]
    rfl
  exact (repliesFitOn_query_pure_iff hp).mpr ⟨Nat.zero_le _, RepliesFitOn.pure true s0 sO⟩

/-! ### Inline boundary and non-vacuity checks -/

/-- Tightness of `pairRestrictBudget`'s `+ 2` overhead and `1 ≤ b.replyCap` inert-reply floor. -/
private example :
    ((WordPort.party (n := 2) uPort).query (1, ())).length =
      ((WordPort.party (n := 3) uPort).query (0, ())).length + 2 ∧
    (((WordPort.party (n := 3) uPort).sum uPort).reply (.inl none)).length = 1 :=
  ⟨by
    change (encProd (encFinEnum (Fin 2)) encUnit (1, ())).length =
      (encProd (encFinEnum (Fin 3)) encUnit (0, ())).length + 2
    enc_len [encFinEnum_fin_apply, encUnit_apply], rfl⟩

/-- Non-reply-bounded `Fin 3` steady `EmulatesOn` + closed `IsPPT`, and `Fin 2` swap
`BoundedEmulation`. -/
private example :
    let p3 := WordPort.party (n := 3) uPort
    let X := netEchoProto.embedPair (0 : Fin 3) 2 (by decide)
    EmulatesOn p3 (p3.sum bPort) (pairEmbedSteadyExecCutSource p3 bPort (p3.sum bPort) X)
      (Profile.execCut p3 bPort (p3.sum bPort) X) X X ∧
    IsPPT encBool (fun κ z => exec X (dummyAdversary 3 _ _) ∅ (fun _ _ => pure true) κ z) ∧
    BoundedEmulation (WordPort.party (n := 2) uPort) uPort uPort uPort
      (silentProto.embedPair 1 0 (by decide)) (silentProto.embedPair 1 0 (by decide)) :=
  ⟨embedPair_steady_execCut_emulatesOn uPort bPort bPort _ 0 2 (by decide)
      (fun A hA => ⟨A, ⟨hA.1, trivial⟩, fun _ _ h => ⟨h.1, h.2.1⟩,
        fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩),
    isPPT_exec_embedPair_of_execCap 0 2 (by decide) netEchoProto_isPPT
      (Adversary.isPPT_dummyAdversary 3 _)
      (show Environment.IsPPT (fun _ _ => pure true) _ _ from
        WordInterface.isOraclePPTOn_lowerWith_pure _ (.const true)) ∅
      (execCap_of_cost _ bPort _ (WordPort.computable_partyIndex uPort)
        (netEchoProto_isPPT.embedPair 0 2 (by decide)) (Adversary.isPPT_dummyAdversary 3 _)
        (adversaryRequestCostBounded_dummyAdversary 3 _) ∅ _
        ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩),
    embedPair_boundedEmulation_of_subsingleton uPort uPort uPort uPort 1 0 (by decide)
      silentProto_isPPT silentProto_isPPT (Machine.isReplyBounded_id _)
      (fun _ _ => inferInstanceAs (Subsingleton PUnit))
      ⟨⟨Adversary.isPPT_dummyAdversary 2 _, trivial⟩, fun _ _ h => h,
        fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩⟩

/-- Exact `2 ^ 3 + 1 = 9` boundary (`L = 8` fails, `L = 9` holds), and `Fin 3` inert-party witness
failing `3`-party `AdversaryCap` while keeping a closed `IsPPT encBool` execution. -/
private example :
    let hne : (0 : Fin 3) ≠ 1 := by decide
    let p3b := WordPort.party (n := 3) bPort
    let p3u := WordPort.party (n := 3) uPort
    (∃ (φ : Protocol 2 (List Bool) (List Bool) Unit Unit)
        (Z : Fin 3 → Environment 3 (List Bool) (List Bool)
          (RoutedNetQ 3 (List Bool) Unit) (RoutedNetR (List Bool) Unit)),
      ¬ (∀ s ∈ (φ.embedPair 0 1 hne 3 ∅).init.eval.support,
        RepliesFitOn (corruptRouter ∅ (φ.embedPair 0 1 hne 3 ∅)) .empty (.exec p3b (p3b.sum uPort))
          0 8 (fun q => q.1.elim) (Z 0 3 []) s ()) ∧
      (∀ s ∈ (φ.embedPair 0 1 hne 3 ∅).init.eval.support,
        RepliesFitOn (corruptRouter ∅ (φ.embedPair 0 1 hne 3 ∅)) .empty (.exec p3b (p3b.sum uPort))
          0 9 (fun q => q.1.elim) (Z 0 3 []) s ()) ∧
      (Profile.execCut p3b uPort (p3b.sum uPort) (φ.embedPair 0 1 hne)).Tests
        p3b (p3b.sum uPort) (dummyAdversary 3 _ _) ∅ (Z 2) ∧
      (Profile.execCut p3b uPort (p3b.sum uPort) (φ.embedPair 0 1 hne)).Tests
        p3b (p3b.sum uPort) (dummyAdversary 3 _ _) {0} (Z 0)) ∧
    (∃ (S : ExecAdversary 2 Unit Unit Unit Unit
          (RoutedNetQ 2 Unit (List Bool)) (RoutedNetR Unit (List Bool)))
        (Z : Environment 3 Unit Unit (RoutedNetQ 3 Unit (List Bool)) (RoutedNetR Unit (List Bool))),
      ¬ AdversaryCap p3u (p3u.sum uPort) (p3u.sum bPort) (embedDummySim 0 1 hne S) ∅ Z ∧
      IsPPT encBool (fun κ z => exec (silentProto.embedPair 0 1 hne)
        (compSim (embedDummySim 0 1 hne S) (dummyAdversary 3 _ _)) ∅ Z κ z)) := by
  obtain ⟨φ, Z, _, _, _, _, hact, hsil⟩ :=
    exists_embedPair_partyEcho_separation (0 : Fin 3) 1 (by decide)
  obtain ⟨S, W, _, hS, hW, _, hcap2, hno3⟩ :=
    exists_embedDummySim_adversaryCap_inert_separation (0 : Fin 3) 1 2
      (by decide) (by decide) (by decide)
  have h0 := (hact 0 ∅ (Or.inl rfl) (Finset.notMem_empty 0)).1 3
  have hsilR := Machine.isReplyBounded_protocol_of_finite silentProto .empty uPort.party uPort
  exact ⟨⟨φ, Z, fun h => by
        have := (h0 8 (by omega)).mp h
        omega,
      (h0 9 (by omega)).mpr (by omega), hsil 2 ∅ (Or.inl ⟨by decide, by decide⟩),
      hsil 0 {0} (Or.inr (Finset.mem_singleton_self 0))⟩,
    ⟨S, W, hno3 ∅, isPPT_exec_embedPair_compSim_of_reachable 0 1 (by decide) silentProto_isPPT hS
      (Adversary.isPPT_dummyAdversary 3 _) hW ∅ (adversaryCap_dummy _ _ _ _)
      ⟨by simpa only [absorbAdversary_dummy] using hcap2 ∅,
        ReplyCap.of_global _ _ hsilR.routeCorrupt⟩⟩⟩

end Separations

end Cslib.Crypto.Protocols.UC

end
