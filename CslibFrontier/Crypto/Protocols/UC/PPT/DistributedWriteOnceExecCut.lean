/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.DistributedWriteOncePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-capped computational adaptive UC for per-party write-once distributed composition

Original library results (no cited theorem; not [Canetti2020] Theorem 3, Theorem 22, or Section
7.1.1), lifting `UC.DistributedWriteOnceComposition` into
`UC.PPT.AdaptiveExecCut` (`AdaptiveProfile.execCut` / `steadyExecCut`) in this library's
fixed-`n`-party (`n ≥ 1`), single-session, pull-only, snapshot adaptive-corruption, uniform
strict-PPT word-port UC model. No equivalence is claimed to Canetti's ITM UC model, to
`Realizes` / `BoundedEmulation`, or to unbounded-reply `AdaptiveProfile.all`.

Composition needs no `ViewStableOnCorrupt` on `ρ` (`memory := .erasing`) and requires
`S_D.CorruptSync` on the subroutine dummy simulator. The five reachable reply cuts are discharged
via `IsReachableReplyBounded` in `.erasing` mode or `AdaptiveProfile.withRequestCost` in both
`.erasing` and `.nonErasing` modes.

## Main definitions and results

* `AdaptiveProfile.withRequestCost`, `DistWriteOnceComposeCuts`.
* `AdaptiveHasPolyRequestCost.absorbAdaptiveHybrid_toWriteOnce`,
  `adaptiveExecCap_compose_toWriteOnce_of_requestCost`.
* `distWriteOnceComposeDummy_execCut_of_cuts`, `distWriteOnceCompose_steady_execCut_of_erasing`,
  `distWriteOnceCompose_steady_execCut_of_requestCost`.
* `distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts`,
  `distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing`,
  `distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 2.3 and 7.1.1: background model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM AdaptiveProfile
open scoped NNReal

/-! ### 1. Request-cost transport and `AdaptiveProfile.withRequestCost` -/

/-- Restrict an `AdaptiveProfile`'s admitted testers to those with `AdaptiveHasPolyRequestCost`. -/
@[expose] def AdaptiveProfile.withRequestCost {n : ℕ} {I O NQ NR View Q R : Type}
    (p : AdaptiveProfile n I O NQ NR View Q R) (party : WordPort (Fin n × I) (Option O))
    (control : WordPort Q R) : AdaptiveProfile n I O NQ NR View Q R :=
  p.andTester fun _ Z => AdaptiveHasPolyRequestCost party control Z

section RequestCost

variable {n : ℕ} {I O N B J K XQ XR FQ FR Vρ V₁ V₂ Q R : Type}
  {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
  {sub : WordPort (Fin n × J) (Option K)} {nq₁ : WordPort XQ XR} {nq₂ : WordPort FQ FR}
  {eVρ : Vρ ↪ List Bool} {eV₁ : V₁ ↪ List Bool} {eV₂ : V₂ ↪ List Bool}

private theorem isCostBounded_link {ιI ιE α : Type} {I' : ιI → Type} {E : ιE → Type}
    (iI : WordInterface I') (iE : WordInterface E) (M : Machine I' E)
    {prog : ProbOracleComp E α} {B K : ℕ}
    (hprog : OracleComp.IsCostBounded iE.requestCost prog B)
    (hstep : ∀ q s, (iE.request q).length ≤ B →
      OracleComp.IsCostBounded iI.requestCost ((M.handle q).run s) K) :
    OracleComp.IsCostBounded iI.requestCost (M.link prog) (B * K) := by
  have hrun : ∀ {k : ℕ} {p : ProbOracleComp E α},
      OracleComp.IsCostBounded iE.requestCost p k → k ≤ B → ∀ s : M.State,
      OracleComp.IsCostBounded iI.requestCost (M.runFrom p s) (k * K) := by
    intro k p hp
    induction hp with
    | pure _ _ => exact fun _ _ => .pure _ _
    | liftBind op cont m _ ih =>
      intro hm s
      rcases op with u | q
      · have hm' : m ≤ B := hm
        have heq : M.runFrom (.liftBind (.inl u) cont) s =
            ProbOracleComp.sample (ProbComp.unifFin u) >>= fun r => M.runFrom (cont r) s := by
          change M.runFrom (ProbOracleComp.sample (ProbComp.unifFin u) >>= cont) s = _
          rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
        exact heq.symm ▸ ((ProbOracleComp.isCostBounded_sample (spec := I')
          (fun t => (iI.request t).length + 1) _).bind fun r => ih r hm' s).mono (Nat.zero_add _).le
      · have hm' : m + ((iE.request q).length + 1) ≤ B := hm
        have heq : M.runFrom (.liftBind (.inr q) cont) s =
            (M.handle q).run s >>= fun y => M.runFrom (cont y.1) y.2 := by
          change M.runFrom (ProbOracleComp.query q >>= cont) s = _
          rw [Machine.runFrom_bind, Machine.runFrom_query]
        refine heq.symm ▸ ((hstep q s (by omega)).bind fun y => ih y.1 (by omega) y.2).mono ?_
        exact (by ring : K + m * K = (m + 1) * K).le.trans
          (Nat.mul_le_mul_right K (Nat.add_le_add_left (Nat.succ_pos _) m))
  exact ((ProbOracleComp.isCostBounded_sample (spec := I') (fun t => (iI.request t).length + 1)
    M.init).bind fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (hrun hprog le_rfl s)).mono (Nat.zero_add _).le

private theorem hasPolyRequestCost_link {I₁ O₁ Q₁ R₁ I₂ O₂ Q₂ R₂ : Type}
    {p₁ : WordPort (Fin n × I₁) (Option O₁)} {c₁ : WordPort Q₁ R₁}
    {p₂ : WordPort (Fin n × I₂) (Option O₂)} {c₂ : WordPort Q₂ R₂}
    {M : ℕ → Machine (adaptiveExecSpec n I₁ O₁ Q₁ R₁) (adaptiveExecSpec n I₂ O₂ Q₂ R₂)}
    {Z : AdaptiveEnvironment n I₂ O₂ Q₂ R₂} (c d : ℕ) (hZ : AdaptiveHasPolyRequestCost p₂ c₂ Z)
    (hM : ∀ κ q s, OracleComp.IsCostBounded (WordInterface.adaptiveExec p₁ c₁).requestCost
      (((M κ).handle q).run s)
      (c * (κ + ((WordInterface.adaptiveExec p₂ c₂).request q).length + 1) ^ d)) :
    AdaptiveHasPolyRequestCost p₁ c₁ (fun κ z => (M κ).link (Z κ z)) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  have _ := ComputableInPolyTime.unary_pow d
  exact ⟨fun x => B x * (c * (x.1 + B x + 1) ^ d), by realize_ppt, fun κ z =>
    isCostBounded_link _ _ (M κ) (hZB κ z) fun q s hq =>
      (hM κ q s).mono (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))⟩

private theorem le_poly_succ (c d κ L : ℕ) : L + 1 ≤ (c + 1) * (κ + L + 1) ^ (d + 1) :=
  (show L + 1 ≤ κ + L + 1 by omega).trans
    ((Nat.le_self_pow (Nat.succ_ne_zero d) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))

private theorem poly_scale_le {c d a k x : ℕ} (h : a ≤ k * x) (hx : 1 ≤ x) :
    c * a ^ d ≤ (c * k ^ d + 1) * x ^ (d + 1) :=
  (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)).trans <| by
    rw [Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hx (Nat.le_succ d))

private theorem rc_absorbAdv {NQ NR View : Type}
    {aNet : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)} {control : WordPort Q R}
    {A : AdaptiveAdversary n I O NQ NR View Q R} {Z : AdaptiveEnvironment n I O Q R}
    (hZ : AdaptiveHasPolyRequestCost party control Z)
    (hA : AdversaryRequestCostBounded (n := 0) aNet control (fun κ _ => A.machine κ)) :
    AdaptiveHasPolyRequestCost party aNet (absorbAdaptiveAdversary A Z) := by
  obtain ⟨_, hb, hsends⟩ := hA
  obtain ⟨c, d, hcd⟩ := hb.exists_le
  let k₀ := (encFinite (Finset (Fin 0)) ∅).length
  refine hasPolyRequestCost_link (c * (2 * k₀ + 6) ^ d + 1) (d + 1) hZ fun κ q s => ?_
  rcases q with pq | qc
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
      (cost := (WordInterface.adaptiveExec party aNet).requestCost) (Sum.inr (.inl pq)))).mono
      (le_poly_succ _ d κ _)
  · have h1 := hsends ⟨κ, 0, ∅⟩ (control.query qc) s
    rw [control.queryDecoder.decode_enc] at h1
    refine (isCostBounded_liftRightProgram (WordInterface.adaptiveParty party)
      (WordInterface.net aNet) h1).mono
      ((hcd (⟨κ, 0, ∅⟩, control.query qc)).trans (poly_scale_le ?_ (Nat.succ_pos _)))
    have hp : (encPPTParam 0 ⟨κ, 0, ∅⟩).length = 2 * κ + 2 + k₀ := by
      change (encProd encUnary (encProd encUnary (encFinite _)) (κ, 0, ∅)).length = _
      enc_len [k₀]
    change (encProd (encPPTParam 0) encBits (⟨κ, 0, ∅⟩, control.query qc)).length + 1 ≤
      (2 * k₀ + 6) * (κ + (control.query qc).length + 1)
    rw [length_encProd, hp, encBits_apply]
    nlinarith

private theorem isCostBounded_liftSimSubNet {α : Type} (dVρ : Decoder eVρ) (dV₂ : Decoder eV₂)
    (C : Finset (Fin n))
    {prog : ProbOracleComp (netSpec (AdaptiveNetQ n J FQ) (AdaptiveNetR K FR V₂)) α} {M : ℕ}
    (h : OracleComp.IsCostBounded (WordInterface.net (sub.adaptiveNet nq₂ dV₂)).requestCost
      prog M) :
    OracleComp.IsCostBounded
      (WordInterface.net (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂)).requestCost
      (liftSimSubNet (Out := O) (NetR := B) (Viewρ := Vρ) C prog) (M * 3) := by
  let aSub := sub.adaptiveNet nq₂ dV₂
  refine (h.mul_of_le (cost' := Sum.elim (fun _ => 0) fun q => (aSub.query q).length + 4)
    ?_).interpret ?_
  · rintro (_ | q)
    · exact Nat.zero_le _
    · have : 1 ≤ (aSub.query q).length := by rcases q with ⟨_, _⟩ | _ | _ <;> exact Nat.succ_pos _
      exact show (aSub.query q).length + 4 ≤ ((aSub.query q).length + 1) * 3 by omega
  · rintro (_ | (⟨_, _⟩ | _ | _))
    · exact .query _
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono le_rfl
    · dsimp only [OracleComp.sumHandler]
      split_ifs
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (Nat.le_add_right _ 3)
      · exact .pure _ _
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (Nat.le_add_right _ 1)

private theorem rc_adaptiveHybridSim (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (dVρ : Decoder eVρ) (dV₁ : Decoder eV₁) (dV₂ : Decoder eV₂)
    {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hS : AdversaryRequestCostBounded (n := 0) (sub.adaptiveNet nq₂ dV₂)
      (sub.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ)) :
    AdversaryRequestCostBounded (n := 0) (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂)
      (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      (fun κ _ => (adaptiveHybridSim mode C₀ S_D).machine κ) := by
  let aSub₁ := sub.adaptiveNet nq₁ dV₁
  let aOut₁ := adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁
  obtain ⟨b, hb, hsends⟩ := hS
  obtain ⟨c, d, hcd⟩ := hb.exists_le
  let qL (w : List Bool) := (aOut₁.query (aOut₁.queryDecoder.decode w)).length
  have h1 := aOut₁.queryDecoder.computableInPolyTime.polyBounded_length.comp
    (ComputableInPolyTime.snd (encPPTParam 0) encBits).polyBounded_length
  have h2 := (ComputableInPolyTime.fst (encPPTParam 0) encBits).polyBounded_length
  have hsubB (p) (sq : AdaptiveNetQ n J XQ) (w) (hle : (aSub₁.query sq).length ≤ qL w) :
      b p (aSub₁.query sq) ≤ c * (2 * (encPPTParam 0 p).length + 1 + qL w + 1) ^ d :=
    (hcd (p, aSub₁.query sq)).trans <| by
      simp only [length_encProd, encBits_apply]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  refine ⟨fun p w => c * (2 * (encPPTParam 0 p).length + 1 + qL w + 1) ^ d * 3 + (qL w + 1),
    by growth_poly [h1, h2], fun p w s => ?_⟩
  have hqL {u} (hd : aOut₁.queryDecoder.decode w = u) : qL w = (aOut₁.query u).length := by
    simp only [qL, hd]
  cases hd : aOut₁.queryDecoder.decode w with
  | party _ _ =>
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono
      ((Nat.add_le_add_right (hqL hd).ge 1).trans (Nat.le_add_left _ _))
  | net u =>
    rcases u with _ | rq
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono
        ((Nat.add_le_add_right (hqL hd).ge 1).trans (Nat.le_add_left _ _))
    · have hs := hsends p (aSub₁.query (routedToAdaptiveNetQ rq)) s.1
      rw [aSub₁.queryDecoder.decode_enc] at hs
      have hl : (aSub₁.query (routedToAdaptiveNetQ rq)).length ≤ qL w := by
        rw [hqL hd]
        exact match rq with | .inl (_, _) => Nat.le_add_right _ 3 | .inr _ => Nat.le_add_right _ 2
      exact ((isCostBounded_liftSimSubNet dVρ dV₂ s.2 hs).bind fun _ => .pure _ 0).mono
        ((Nat.add_zero _).le.trans
          ((Nat.mul_le_mul_right 3 (hsubB p _ w hl)).trans (Nat.le_add_right _ _)))
  | corrupt i =>
    rcases s with ⟨sS, C⟩
    dsimp only [adaptiveHybridSim]
    rw [adaptiveHybridSimMachine_handle_corrupt]
    split_ifs
    · exact .pure _ _
    · have hs := hsends p (aSub₁.query (.corrupt i)) sS
      rw [aSub₁.queryDecoder.decode_enc] at hs
      exact ((isCostBounded_liftSimSubNet dVρ dV₂ _ hs).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono
        (Nat.add_le_add (Nat.mul_le_mul_right 3 (hsubB p _ w (hqL hd).ge))
          ((Nat.add_zero _).le.trans (Nat.add_le_add_right (hqL hd).ge 1)))

end RequestCost

/-! ### 2. Request-cost caps and asymptotic `execCut` distributed write-once composition -/

section Compose

variable {n : ℕ} [NeZero n] {I O N B J K XQ XR FQ FR V₁ V₂ Q R : Type}
  {ρ : DistributedHybridProtocol n I O N B J K}
  {π : AdaptiveProtocol n J K XQ XR V₁} {φ : AdaptiveProtocol n J K FQ FR V₂}
  {io : WordPort I O} {raw : WordPort N B} {subIo : WordPort J K}
  {nq₁ : WordPort XQ XR} {nq₂ : WordPort FQ FR}
  {eP : ρ.PartyState ↪ List Bool} {dP : Decoder eP}
  {eV₁ : V₁ ↪ List Bool} {dV₁ : Decoder eV₁} {eV₂ : V₂ ↪ List Bool} {dV₂ : Decoder eV₂}
  {C₀ : ℕ → Finset (Fin n)} {ctrl : WordPort Q R}
  {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
  {A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
    (AdaptiveHybridView (DistributedWriteOnceView I O ρ.PartyState) V₁) Q R}
  {Z : AdaptiveEnvironment n I O Q R}
  {tSub : AdaptiveProfile n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
  {bInitP : ℕ → Fin n → ℕ} {bInitN bIn bNet qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}

/-- Absorbing `ρ.toWriteOnceAdaptiveHybrid mem` preserves `AdaptiveHasPolyRequestCost` for both
`mem = .erasing` and `mem = .nonErasing` whenever `ρ` satisfies `SubRequestCostBounded`. -/
theorem AdaptiveHasPolyRequestCost.absorbAdaptiveHybrid_toWriteOnce
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n)) (mem : PartyMemory)
    {Z₀ : AdaptiveEnvironment n I O (AdaptiveNetQ n I (N ⊕ RoutedNetQ n J XQ))
      (AdaptiveNetR O (B ⊕ RoutedNetR K XR)
        (AdaptiveHybridView (DistributedWriteOnceView I O ρ.PartyState) V₁))}
    (hZ : AdaptiveHasPolyRequestCost io.party (adaptiveOuterNetPort io.party raw subIo.party nq₁
      (distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) Z₀)
    (hsub : ρ.SubRequestCostBounded io subIo) :
    AdaptiveHasPolyRequestCost subIo.party (subIo.party.adaptiveNet nq₁ dV₁)
      (absorbAdaptiveHybrid mode C₀ (ρ.toWriteOnceAdaptiveHybrid mem) Z₀) := by
  obtain ⟨b, hb, hcost⟩ := hsub
  obtain ⟨c, d, hcd⟩ := hb.exists_le
  let sP := subIo.party (n := n)
  let iSub := WordInterface.adaptiveExec sP (sP.adaptiveNet nq₁ dV₁)
  let C := c * (2 * n + 2) * 3 ^ d + 1
  have hIn (κ i x L) (s : DistWriteOnceState n I O ρ.PartyState ρ.NetState)
      (hx : (io.query x).length ≤ L) :
      OracleComp.IsCostBounded iSub.requestCost (liftSubParty (AdvR := AdaptiveNetR K XR V₁)
        ((((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).handle (.inl (i, x))).run s))
        (C * (κ + L + 1) ^ (d + 1)) := by
    let pr := ((ρ.onInput κ i x).run ((s.inner.parties i).state, s.inner.net)) >>=
      fun (o, ps', ns') => pure (o, InitLoggedState.mk ps' (s.inner.parties i).initRecord, ns')
    have h0 : OracleComp.IsCostBounded (WordInterface.net (ownPartyPort subIo)).requestCost pr
        (b κ x) := ((hcost κ i x _ _).bind fun _ => .pure _ 0).mono (Nat.add_zero _).le
    have h1 : OracleComp.IsCostBounded (WordInterface.net sP).requestCost (liftOwnParty i pr)
        (b κ x * (2 * n + 2)) :=
      (h0.mul_of_le (cost' := Sum.elim (fun _ => 0) fun sx => (subIo.query sx).length + (2 * n + 2))
        (Sum.rec (fun _ => Nat.zero_le _) fun sx => show (subIo.query sx).length + (2 * n + 2) ≤
          ((subIo.query sx).length + 1) * (2 * n + 2) by nlinarith)).interpret fun
        | .inl _ => .query _
        | .inr sx => (OracleComp.IsCostBounded.query _).mono (by
            have hi := (length_encFinEnum_lt i).trans_eq (Nat.card_fin n)
            change (encProd (encFinEnum (Fin n)) subIo.query (i, sx)).length + 1 ≤ _
            simp only [length_encProd, Sum.elim_inr]
            omega)
    have hle : b κ x * (2 * n + 2) ≤ C * (κ + L + 1) ^ (d + 1) :=
      (Nat.mul_le_mul_right _ (hcd (κ, x))).trans <| by
        rw [Nat.mul_right_comm]
        refine poly_scale_le ?_ (Nat.succ_pos _)
        enc_len
    refine (OracleComp.IsCostBounded.interpret (cost := (WordInterface.net sP).requestCost)
      (by rintro (_ | ⟨_, _⟩) <;> exact .query _) ?_).mono hle
    exact ((isCostBounded_recordOracleCoinsFrom []
      ((h1.bind fun _ => .pure _ 0).mono (Nat.add_zero _).le)).bind fun _ => .pure _ 0).mono
      (Nat.add_zero _).le
  have hqL (i : Fin n) (x : I) : (io.query x).length ≤ ((io.party (n := n)).query (i, x)).length :=
    (Nat.le_add_left _ _).trans_eq List.length_append.symm
  refine hasPolyRequestCost_link C (d + 1) hZ fun κ q s => ?_
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (_ | rq)) <;>
    dsimp only [absorbAdaptiveMachine, StateT.run]
  · split_ifs <;> (try exact .pure _ _)
    exact ((hIn κ i x _ s.inner (hqL i x)).bind fun _ => .pure _ 0).mono (Nat.add_zero _).le
  · exact .pure _ _
  · split_ifs <;> (try exact .pure _ _)
    exact ((hIn κ i x _ s.inner ((hqL i x).trans (Nat.le_succ _))).bind fun _ => .pure _ 0).mono
      (Nat.add_zero _).le
  · cases mode <;> split_ifs <;> (try exact .pure _ _) <;>
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono
        ((Nat.add_zero _).le.trans (le_poly_succ _ d κ _))
  · dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
      AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toMachine,
      DistributedHybridProtocol.withInitRecord, StateT.run]
    simp only [bind_assoc, pure_bind, liftSubParty_bind, liftSubParty_sample, liftSubParty_pure]
    exact ((ProbOracleComp.isCostBounded_sample (fun t => (iSub.request t).length + 1) _).bind
      fun _ => .pure _ 0).mono (Nat.zero_le _)
  · refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono
      (le_trans (Nat.add_le_add_right ?_ 1) (le_poly_succ _ d κ _))
    exact match rq with | .inl (_, _) => Nat.le_add_right _ 3 | .inr _ => Nat.le_add_right _ 2

/-- Discharge `AdaptiveExecCap` on `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π` for both
`mem = .erasing` and `mem = .nonErasing` from request-cost bounds on `ρ`, `A`, and `Z`. -/
theorem adaptiveExecCap_compose_toWriteOnce_of_requestCost
    (mode : CorruptionMode) (mem : PartyMemory) (dV₁ : Decoder eV₁)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁) :
    let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let oN₁ := adaptiveOuterNetPort io.party raw subIo.party nq₁ dVρ dV₁
    A.IsPPT oN₁ ctrl → ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))) →
    AdversaryRequestCostBounded (n := 0) oN₁ ctrl (fun κ _ => A.machine κ) →
    AdaptiveHasPolyRequestCost io.party ctrl Z →
    AdaptiveExecCap mode io.party (raw.sum (subIo.party.sum nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) ctrl (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)
      A Z := fun hA hAinit hArc hZ =>
  let hZA := rc_absorbAdv hZ hArc
  ⟨adaptiveAdversaryCap_of_requestCost hA hZ,
    adaptiveProtocolCap_composeAdaptive mode (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem)
      (.of_erasing hπ.1)
      (adaptiveParentCap_of_requestCost mode hAinit _ dV₁ (WordPort.computable_partyIndex io)
        (hρ.toWriteOnceAdaptiveHybrid mem) hZA)
      (adaptiveProtocolCap_of_requestCost mode dV₁ hAinit (WordPort.computable_partyIndex subIo)
        hπ (by simpa only [absorbAdaptiveAdversary_dummy] using
          hZA.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub))⟩

/-- The five reachable reply cuts for single-session `composeAdaptive` of
`ρ.toWriteOnceAdaptiveHybrid mem` at initial schedule `C₀` and outer dummy-port tester `Z`. -/
abbrev DistWriteOnceComposeCuts (mode : CorruptionMode) (mem : PartyMemory)
    (C₀ : ℕ → Finset (Fin n)) (ρ : DistributedHybridProtocol n I O N B J K)
    (π : AdaptiveProtocol n J K XQ XR V₁) (φ : AdaptiveProtocol n J K FQ FR V₂)
    (io : WordPort I O) (raw : WordPort N B) (subIo : WordPort J K)
    (nq₁ : WordPort XQ XR) (nq₂ : WordPort FQ FR)
    {eP : ρ.PartyState ↪ List Bool} (dP : Decoder eP) (dV₁ : Decoder eV₁) (dV₂ : Decoder eV₂)
    (S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁))
    (Z₀ : AdaptiveEnvironment n I O (AdaptiveNetQ n I (N ⊕ RoutedNetQ n J XQ))
      (AdaptiveNetR O (B ⊕ RoutedNetR K XR)
        (AdaptiveHybridView (DistributedWriteOnceView I O ρ.PartyState) V₁))) : Prop :=
  let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
  AdaptiveParentCap mode C₀ ρWO io.party raw subIo.party nq₁ dVρ dV₁ Z₀ ∧
  AdaptiveProtocolCap mode subIo.party nq₁ dV₁ π (adaptiveDummyAdversary C₀ XQ XR)
    (absorbAdaptiveHybrid mode C₀ ρWO Z₀) ∧
  AdaptiveAdversaryCap io.party (adaptiveOuterNetPort io.party raw subIo.party nq₂ dVρ dV₂)
    (adaptiveOuterNetPort io.party raw subIo.party nq₁ dVρ dV₁)
    (adaptiveHybridSim mode C₀ S_D) Z₀ ∧
  AdaptiveParentCap mode C₀ ρWO io.party raw subIo.party nq₂ dVρ dV₂
    (absorbAdaptiveAdversary (adaptiveHybridSim mode C₀ S_D) Z₀) ∧
  AdaptiveProtocolCap mode subIo.party nq₂ dV₂ φ (adaptiveDummyAdversary C₀ FQ FR)
    (absorbAdaptiveHybrid mode C₀ ρWO (absorbAdaptiveAdversary (adaptiveHybridSim mode C₀ S_D) Z₀))

private theorem distWO_cuts_of_erasing (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : (ρ.toWriteOnceAdaptiveHybrid .erasing).IsReachableReplyBounded io.party raw subIo.party
      (encDistributedWriteOnceView I O ρ.PartyState io.query io.reply eP))
    (hπR : π.IsReachableReplyBounded subIo.party nq₁ eV₁)
    (hφR : φ.IsReachableReplyBounded subIo.party nq₂ eV₂)
    (hSR : S_D.IsReachableReplyBounded (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁)) (Z₀ : _) :
    DistWriteOnceComposeCuts mode .erasing C₀ ρ π φ io raw subIo nq₁ nq₂ dP dV₁ dV₂ S_D Z₀ :=
  let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  ⟨hρR.replyCapOn_absorb dVρ nq₁ dV₁ rfl mode C₀ Z₀, hπR.replyCapOn_router dV₁ hπE mode C₀ _,
   ((hSR.adaptiveHybridSim mode C₀ io.party raw dVρ).liftRight _).replyCapOn Z₀ ∅,
   hρR.replyCapOn_absorb dVρ nq₂ dV₂ rfl mode C₀ _, hφR.replyCapOn_router dV₂ hφE mode C₀ _⟩

private theorem distWO_cuts_of_requestCost (mode : CorruptionMode) (mem : PartyMemory)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSrc : AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ)) {Z₀ : _}
    (hZrc : AdaptiveHasPolyRequestCost io.party (adaptiveOuterNetPort io.party raw subIo.party nq₁
      (distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) Z₀) :
    DistWriteOnceComposeCuts mode mem C₀ ρ π φ io raw subIo nq₁ nq₂ dP dV₁ dV₂ S_D Z₀ := by
  let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  have hρE := hρ.toWriteOnceAdaptiveHybrid mem
  have hZ₁ := hZrc.absorbAdaptiveHybrid_toWriteOnce mode C₀ mem hsub
  have hZS := rc_absorbAdv hZrc (rc_adaptiveHybridSim mode C₀ dVρ dV₁ dV₂ hSrc)
  have hZ₂ := hZS.absorbAdaptiveHybrid_toWriteOnce mode C₀ mem hsub
  exact ⟨adaptiveParentCap_of_requestCost mode hC₀ dVρ dV₁ (WordPort.computable_partyIndex io) hρE
      hZrc,
    adaptiveProtocolCap_of_requestCost mode dV₁ hC₀ (WordPort.computable_partyIndex subIo) hπ
      (by rwa [absorbAdaptiveAdversary_dummy]),
    adaptiveAdversaryCap_of_requestCost (hS.adaptiveHybridSim mode hC₀ io.party raw dVρ) hZrc,
    adaptiveParentCap_of_requestCost mode hC₀ dVρ dV₂ (WordPort.computable_partyIndex io) hρE hZS,
    adaptiveProtocolCap_of_requestCost mode dV₂ hC₀ (WordPort.computable_partyIndex subIo) hφ
      (by rwa [absorbAdaptiveAdversary_dummy])⟩

private theorem distWO_idealCap_compSim (mode : CorruptionMode) (mem : PartyMemory)
    (hφ_view : φ.ViewStableOnCorrupt)
    (capA : AdaptiveAdversaryCap io.party (adaptiveOuterNetPort io.party raw subIo.party nq₁
      (distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) ctrl A Z)
    (hc : DistWriteOnceComposeCuts mode mem A.initial ρ π φ io raw subIo nq₁ nq₂ dP dV₁ dV₂ S_D
      (absorbAdaptiveAdversary A Z)) :
    AdaptiveExecCap mode io.party (raw.sum (subIo.party.sum nq₂))
      (adaptiveHybridViewDecoder
        (distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₂)
      ctrl (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
      (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A) Z := by
  obtain ⟨_, _, capSim, capρ₂, capφ₂⟩ := hc
  refine ⟨adaptiveAdversaryCap_compAdaptiveSim capA capSim, ?_⟩
  dsimp only [AdaptiveProtocolCap]
  rw [absorbAdaptiveAdversary_compAdaptiveSim]
  exact adaptiveProtocolCap_composeAdaptive mode
    (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hφ_view
    (A := adaptiveHybridSim mode A.initial S_D) capρ₂ capφ₂

/-- Execution-capped dummy-adversary composition for `ρ.toWriteOnceAdaptiveHybrid mem` (both modes)
under `CorruptSync` and `DistWriteOnceComposeCuts`, with arbitrary subroutine target `tSub`. -/
theorem distWriteOnceComposeDummy_execCut_of_cuts (mode : CorruptionMode) (mem : PartyMemory)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hSync : S_D.CorruptSync mode C₀ φ)
    (child : AdaptiveWitness mode subIo.party (subIo.party.adaptiveNet nq₁ dV₁)
      (execCut mode subIo.party nq₁ dV₁ (subIo.party.adaptiveNet nq₁ dV₁) π) tSub
      π φ (adaptiveDummyAdversary C₀ XQ XR) S_D)
    (htnet : tSub.network = subIo.party.adaptiveNet nq₂ dV₂) :
    let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let oNet₁ := adaptiveOuterNetPort io.party raw subIo.party nq₁ dVρ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let pOut := execCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) oNet₁ (composeAdaptive ρWO π)
    (∀ Z₀, pOut.Tests io.party oNet₁ (adaptiveDummyAdversary C₀ _ _) Z₀ →
      DistWriteOnceComposeCuts mode mem C₀ ρ π φ io raw subIo nq₁ nq₂ dP dV₁ dV₂ S_D Z₀) →
    AdaptiveWitness mode io.party oNet₁ pOut
      (execCut mode io.party (raw.sum (subIo.party.sum nq₂))
        (adaptiveHybridViewDecoder dVρ dV₂) oNet₁ (composeAdaptive ρWO φ))
      (composeAdaptive ρWO π) (composeAdaptive ρWO φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) := by
  intro dVρ _ _ _ hcuts
  have hρv := ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem
  refine ⟨⟨(htnet ▸ child.eligible.1).adaptiveHybridSim mode hC₀ io.party raw dVρ, hC₀⟩,
    fun Z₀ hz => ?_, fun Z₀ hz => ?_⟩
  · obtain ⟨_, _, capSim, capρ₂, capφ₂⟩ := hcuts Z₀ hz
    exact ⟨hz.1, capSim, adaptiveProtocolCap_composeAdaptive mode hρv hφ_view
      (A := adaptiveHybridSim mode C₀ S_D) capρ₂ capφ₂⟩
  · obtain ⟨capρ₁, capπ, _, _, _⟩ := hcuts Z₀ hz
    exact close_of_eval_congr
      (fun _ _ => by rw [adaptiveExec_compose_dummy mode C₀ _ π hρv hπ_view])
      (eval_adaptiveExec_compose_sim_of_corruptSync mode C₀ _ φ hρv hφ_view S_D hSync Z₀)
      (child.close _ ⟨hz.1.absorbAdaptiveHybrid_of_erasingRouter mode hC₀ dV₁
        (WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) capρ₁,
        adaptiveAdversaryCap_dummy _ _ C₀ _, capπ⟩)

/-- `.erasing` `steadyExecCut → execCut` composition for `ρ.toWriteOnceAdaptiveHybrid .erasing` over
any control port, discharging all five reply cuts from `IsReachableReplyBounded`. -/
theorem distWriteOnceCompose_steady_execCut_of_erasing (mode : CorruptionMode)
    (ctrl : WordPort Q R) (hρ : ρ.IsWriteOncePPT io raw subIo dP)
    (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : (ρ.toWriteOnceAdaptiveHybrid .erasing).IsReachableReplyBounded io.party raw subIo.party
      (encDistributedWriteOnceView I O ρ.PartyState io.query io.reply eP))
    (hπR : π.IsReachableReplyBounded subIo.party nq₁ eV₁)
    (hφR : φ.IsReachableReplyBounded subIo.party nq₂ eV₂)
    (htnet : tSub.network = subIo.party.adaptiveNet nq₂ dV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ S₀, S₀.IsReachableReplyBounded (subIo.party.adaptiveNet nq₂ dV₂)
          (subIo.party.adaptiveNet nq₁ dV₁) ∧ S₀.CorruptSync mode C₀ φ ∧
        AdaptiveWitness mode subIo.party (subIo.party.adaptiveNet nq₁ dV₁)
          (execCut mode subIo.party nq₁ dV₁ (subIo.party.adaptiveNet nq₁ dV₁) π) tSub
          π φ (adaptiveDummyAdversary C₀ XQ XR) S₀) :
    let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let ρWO := ρ.toWriteOnceAdaptiveHybrid .erasing
    AdaptiveEmulatesOn mode io.party ctrl
      (steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁) ctrl (composeAdaptive ρWO π))
      (execCut mode io.party (raw.sum (subIo.party.sum nq₂))
        (adaptiveHybridViewDecoder dVρ dV₂) ctrl (composeAdaptive ρWO φ))
      (composeAdaptive ρWO π) (composeAdaptive ρWO φ) :=
  (adaptiveEmulatesOn_steady_execCut_iff_dummy mode _ _ _ _ _ _ _).mpr (fun C₀ hC₀ =>
    let ⟨S₀, hSR, hSync, w⟩ := hdum C₀ hC₀
    ⟨adaptiveHybridSim mode C₀ S₀, distWriteOnceComposeDummy_execCut_of_cuts mode .erasing hC₀
      (.of_erasing hπE) (.of_erasing hφE) hρ hSync w htnet fun Z₀ _ =>
        distWO_cuts_of_erasing mode C₀ hπE hφE hρR hπR hφR hSR Z₀⟩) Q R ctrl

/-- `steadyExecCut.withRequestCost → execCut.withRequestCost` composition for
`ρ.toWriteOnceAdaptiveHybrid mem` (both modes), discharging all five reply cuts automatically. -/
theorem distWriteOnceCompose_steady_execCut_of_requestCost (mode : CorruptionMode)
    (mem : PartyMemory) (ctrl : WordPort Q R)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    (htnet : tSub.network = subIo.party.adaptiveNet nq₂ dV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ S₀, AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
          (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S₀.machine κ) ∧
        S₀.CorruptSync mode C₀ φ ∧
        AdaptiveWitness mode subIo.party (subIo.party.adaptiveNet nq₁ dV₁)
          ((execCut mode subIo.party nq₁ dV₁ (subIo.party.adaptiveNet nq₁ dV₁) π).withRequestCost
            subIo.party (subIo.party.adaptiveNet nq₁ dV₁)) tSub
          π φ (adaptiveDummyAdversary C₀ XQ XR) S₀) :
    let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    AdaptiveEmulatesOn mode io.party ctrl
      ((steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁) ctrl (composeAdaptive ρWO π)).withRequestCost
        io.party ctrl)
      ((execCut mode io.party (raw.sum (subIo.party.sum nq₂))
        (adaptiveHybridViewDecoder dVρ dV₂) ctrl (composeAdaptive ρWO φ)).withRequestCost
        io.party ctrl)
      (composeAdaptive ρWO π) (composeAdaptive ρWO φ) := by
  intro dVρ _ A ⟨hA, hAi, hAst⟩
  obtain ⟨S₀, hSrc, hSync, w₀⟩ := hdum A.initial hAi
  have hS : S₀.IsPPT _ _ := htnet ▸ w₀.eligible.1
  refine ⟨compAdaptiveSim (adaptiveHybridSim mode A.initial S₀) A,
    adaptiveOneChildWitness_of_corruptSync mode
      (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) (.of_erasing hπ.1) (.of_erasing hφ.1)
      hSync w₀ ⟨SteadyAdversaryAdmissible.isPPT_compSim hAst
        (hS.adaptiveHybridSim mode hAi io.party raw dVρ), hAi⟩
      (fun _ ⟨hZ, ⟨capA, _⟩, hrc⟩ => ?_) (fun _ ⟨hZ, ⟨capA, _⟩, hrc⟩ _ => ?_)⟩
  · have hZA := rc_absorbAdv hrc hAst.requestCostBounded
    obtain ⟨capρ₁, capπ, _, _, _⟩ :=
      distWO_cuts_of_requestCost mode mem hAi hρ hsub hπ hφ hS hSrc hZA
    exact ⟨(hZ.absorbAdaptiveAdversary_of_reachable hA capA).absorbAdaptiveHybrid_of_erasingRouter
        mode hAi dV₁ (WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) capρ₁,
      ⟨adaptiveAdversaryCap_dummy _ _ A.initial _, capπ⟩,
      hZA.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub⟩
  · exact ⟨hZ, distWO_idealCap_compSim mode mem (.of_erasing hφ.1) capA
      (distWO_cuts_of_requestCost mode mem hAi hρ hsub hπ hφ hS hSrc
        (rc_absorbAdv hrc hAst.requestCostBounded)), hrc⟩

/-! ### 3. Concrete `AdaptiveProfile.execCut` composition (both `PartyMemory` modes) -/

/-- Exact factor-1 concrete `WithinAuxLen` dummy-adversary composition on `sampled` for
`ρ.toWriteOnceAdaptiveHybrid mem` (both modes), with `execCut` eligibility and tester carry. -/
theorem distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts (mode : CorruptionMode)
    (mem : PartyMemory) (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    {δ : AdaptiveEnvironment n J K (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁) → ℕ → ℕ → ℝ≥0} :
    let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let oNet₁ := adaptiveOuterNetPort io.party raw subIo.party nq₁ dVρ dV₁
    let sNet₁ := subIo.party.adaptiveNet nq₁ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let pOut := execCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) oNet₁ (composeAdaptive ρWO π)
    let tOut := execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (adaptiveHybridViewDecoder dVρ dV₂) oNet₁ (composeAdaptive ρWO φ)
    let pSub := execCut mode subIo.party nq₁ dV₁ sNet₁ π
    let S_out := adaptiveHybridSim (In := I) (Out := O) (NetQ := N) (NetR := B)
      (Viewρ := DistributedWriteOnceView I O ρ.PartyState) mode C₀ S_D
    (∀ Z₀, pOut.Tests io.party oNet₁ (adaptiveDummyAdversary C₀ _ _) Z₀ →
      DistWriteOnceComposeCuts mode mem C₀ ρ π φ io raw subIo nq₁ nq₂ dP dV₁ dV₂ S_D Z₀) →
    (∀ Z', pSub.Tests subIo.party sNet₁ (adaptiveDummyAdversary C₀ XQ XR) Z' →
      Game.IndistinguishableWithin
        (sampled (adaptiveExec mode π (adaptiveDummyAdversary C₀ XQ XR) Z'))
        (sampled (adaptiveExec mode φ S_D Z')) WithinAuxLen (δ Z')) →
    tOut.Eligible oNet₁ S_out ∧ ∀ Z₀, pOut.Tests io.party oNet₁ (adaptiveDummyAdversary C₀ _ _) Z₀ →
      tOut.Tests io.party oNet₁ S_out Z₀ ∧
      pSub.Tests subIo.party sNet₁ (adaptiveDummyAdversary C₀ XQ XR)
        (absorbAdaptiveHybrid mode C₀ ρWO Z₀) ∧
      Game.IndistinguishableWithin
        (sampled (adaptiveExec mode (composeAdaptive ρWO π) (adaptiveDummyAdversary C₀ _ _) Z₀))
        (sampled (adaptiveExec mode (composeAdaptive ρWO φ) S_out Z₀))
        WithinAuxLen (δ (absorbAdaptiveHybrid mode C₀ ρWO Z₀)) := by
  intro dVρ _ _ ρWO _ _ _ _ hcuts hchild
  have hρv := ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem
  refine ⟨⟨hS.adaptiveHybridSim mode hC₀ io.party raw dVρ, hC₀⟩, fun Z₀ hz => ?_⟩
  obtain ⟨capρ₁, capπ, capSim, capρ₂, capφ₂⟩ := hcuts Z₀ hz
  have hIn : (execCut mode subIo.party nq₁ dV₁ (subIo.party.adaptiveNet nq₁ dV₁) π).Tests _ _
      (adaptiveDummyAdversary C₀ XQ XR) (absorbAdaptiveHybrid mode C₀ ρWO Z₀) :=
    ⟨hz.1.absorbAdaptiveHybrid_of_erasingRouter mode hC₀ dV₁
      (WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) capρ₁,
      adaptiveAdversaryCap_dummy _ _ C₀ _, capπ⟩
  refine ⟨⟨hz.1, capSim, adaptiveProtocolCap_composeAdaptive mode hρv hφ_view
      (A := adaptiveHybridSim mode C₀ S_D) capρ₂ capφ₂⟩, hIn, fun κ len draw hw => ?_⟩
  have hr : sampled (adaptiveExec mode (composeAdaptive ρWO π) (adaptiveDummyAdversary C₀ _ _) Z₀)
      draw κ = sampled (adaptiveExec mode π (adaptiveDummyAdversary C₀ XQ XR) _) draw κ :=
    congrArg (PMF.bind (draw κ).eval) (funext fun _ => by
      rw [adaptiveExec_compose_dummy mode C₀ ρWO π hρv hπ_view])
  have hi : sampled (adaptiveExec mode (composeAdaptive ρWO φ) (adaptiveHybridSim mode C₀ S_D) Z₀)
      draw κ = sampled (adaptiveExec mode φ S_D _) draw κ :=
    congrArg (PMF.bind (draw κ).eval) (funext fun z =>
      eval_adaptiveExec_compose_sim_of_corruptSync mode C₀ ρWO φ hρv hφ_view S_D hSync Z₀ κ z)
  exact hr ▸ hi ▸ hchild _ hIn κ len draw hw

omit [NeZero n] in
private theorem distWO_steady_adv_eq (mode : CorruptionMode) (mem : PartyMemory)
    (hπv : π.ViewStableOnCorrupt) (hφv : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial φ) (Z₀ : AdaptiveEnvironment n I O Q R)
    (κ : ℕ) (z : List Bool) :
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    Game.advantage (adaptiveWorld mode (composeAdaptive ρWO π) A ⟨Z₀, z⟩ κ)
      (adaptiveWorld mode (composeAdaptive ρWO φ)
        (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A) ⟨Z₀, z⟩ κ) =
    Game.advantage (adaptiveWorld mode π (adaptiveDummyAdversary A.initial XQ XR)
        ⟨adaptiveInnerTester mode ρWO A Z₀, z⟩ κ)
      (adaptiveWorld mode φ S_D ⟨adaptiveInnerTester mode ρWO A Z₀, z⟩ κ) := by
  dsimp only [adaptiveWorld]
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_compAdaptiveSim]
  exact adaptiveAdvantage_compose_of_corruptSync mode A.initial _ π φ
    (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπv hφv S_D hSync _ κ z

/-- Concrete `.erasing` `steadyExecCut` + `AdaptiveEnvWithin` composition against a steady outer
adversary `A` with exact `distAbsorbBound (adaptiveAbsorbBound qZ (qA κ))`. -/
theorem distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing
    (mode : CorruptionMode) (hρ : ρ.IsWriteOncePPT io raw subIo dP)
    (hρB : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : (ρ.toWriteOnceAdaptiveHybrid .erasing).IsReachableReplyBounded io.party raw subIo.party
      (encDistributedWriteOnceView I O ρ.PartyState io.query io.reply eP))
    (hπR : π.IsReachableReplyBounded subIo.party nq₁ eV₁)
    (hφR : φ.IsReachableReplyBounded subIo.party nq₂ eV₂)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSR : S_D.IsReachableReplyBounded (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁))
    (hSync : S_D.CorruptSync mode A.initial φ) (hAB : ∀ κ, (A.machine κ).IsBounded (qA κ)) :
    let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let sNet₁ := subIo.party.adaptiveNet nq₁ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid .erasing
    let pOut := steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) ctrl (composeAdaptive ρWO π)
    let tOut := execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (adaptiveHybridViewDecoder dVρ dV₂) ctrl (composeAdaptive ρWO φ)
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    pOut.Eligible ctrl A →
    Game.IndistinguishableWithin (adaptiveWorld mode π (adaptiveDummyAdversary A.initial XQ XR))
      (adaptiveWorld mode φ S_D)
      (fun κ q t => (execCut mode subIo.party nq₁ dV₁ sNet₁ π).Tests subIo.party sNet₁
        (adaptiveDummyAdversary A.initial XQ XR) t.env ∧ AdaptiveEnvWithin κ q t) ε →
    tOut.Eligible ctrl S_out ∧
      (∀ Z₀, pOut.Tests io.party ctrl A Z₀ → tOut.Tests io.party ctrl S_out Z₀) ∧
      Game.IndistinguishableWithin (adaptiveWorld mode (composeAdaptive ρWO π) A)
        (adaptiveWorld mode (composeAdaptive ρWO φ) S_out)
        (fun κ q t => pOut.Tests io.party ctrl A t.env ∧ AdaptiveEnvWithin κ q t)
        (fun κ qZ => ε κ (DistributedHybridProtocol.distAbsorbBound
          (adaptiveAbsorbBound qZ (qA κ)) (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) := by
  intro dVρ _ ρWO _ _ _ ⟨hA, hAi, hAst⟩ hReal
  have hcuts (Z₀) := distWO_cuts_of_erasing (dP := dP) mode A.initial hπE hφE hρR hπR hφR hSR
    (absorbAdaptiveAdversary A Z₀)
  refine ⟨⟨SteadyAdversaryAdmissible.isPPT_compSim hAst
      (hS.adaptiveHybridSim mode hAi io.party raw dVρ), hAi⟩,
    fun Z₀ ⟨hZ, capA, _⟩ => ⟨hZ, distWO_idealCap_compSim mode .erasing (.of_erasing hφE) capA
      (hcuts Z₀)⟩, fun κ qZ ⟨Z₀, z⟩ ⟨⟨hZ, capA, _⟩, hq⟩ => ?_⟩
  obtain ⟨capρ₁, capπ, _, _, _⟩ := hcuts Z₀
  rw [distWO_steady_adv_eq mode .erasing (.of_erasing hπE) (.of_erasing hφE) hSync]
  exact hReal κ _ ⟨adaptiveInnerTester mode ρWO A Z₀, z⟩
    ⟨⟨(hZ.absorbAdaptiveAdversary_of_reachable hA capA).absorbAdaptiveHybrid_of_erasingRouter
        mode hAi dV₁ (WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid .erasing)
        capρ₁, adaptiveAdversaryCap_dummy _ _ A.initial _, capπ⟩,
      absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at mode A.initial .erasing (hρB κ)
        (absorbAdaptiveAdversary_isQueryBounded (hAB κ) hq)⟩

/-- Concrete `steadyExecCut.withRequestCost` + `AdaptiveEnvWithin` composition (both modes) with
exact `distAbsorbBound (adaptiveAbsorbBound qZ (qA κ))`. -/
theorem distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost
    (mode : CorruptionMode) (mem : PartyMemory)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hρB : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSrc : AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ))
    (hSync : S_D.CorruptSync mode A.initial φ) (hAB : ∀ κ, (A.machine κ).IsBounded (qA κ)) :
    let dVρ := distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let sNet₁ := subIo.party.adaptiveNet nq₁ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let pOut := (steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) ctrl (composeAdaptive ρWO π)).withRequestCost
      io.party ctrl
    let tOut := (execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (adaptiveHybridViewDecoder dVρ dV₂) ctrl (composeAdaptive ρWO φ)).withRequestCost
      io.party ctrl
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    pOut.Eligible ctrl A →
    Game.IndistinguishableWithin (adaptiveWorld mode π (adaptiveDummyAdversary A.initial XQ XR))
      (adaptiveWorld mode φ S_D)
      (fun κ q t => ((execCut mode subIo.party nq₁ dV₁ sNet₁ π).withRequestCost
        subIo.party sNet₁).Tests subIo.party sNet₁ (adaptiveDummyAdversary A.initial XQ XR) t.env ∧
        AdaptiveEnvWithin κ q t) ε →
    tOut.Eligible ctrl S_out ∧
      (∀ Z₀, pOut.Tests io.party ctrl A Z₀ → tOut.Tests io.party ctrl S_out Z₀) ∧
      Game.IndistinguishableWithin (adaptiveWorld mode (composeAdaptive ρWO π) A)
        (adaptiveWorld mode (composeAdaptive ρWO φ) S_out)
        (fun κ q t => pOut.Tests io.party ctrl A t.env ∧ AdaptiveEnvWithin κ q t)
        (fun κ qZ => ε κ (DistributedHybridProtocol.distAbsorbBound
          (adaptiveAbsorbBound qZ (qA κ)) (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) := by
  intro dVρ _ ρWO _ _ _ ⟨hA, hAi, hAst⟩ hReal
  refine ⟨⟨SteadyAdversaryAdmissible.isPPT_compSim hAst
      (hS.adaptiveHybridSim mode hAi io.party raw dVρ), hAi⟩,
    fun _ ⟨hZ, ⟨capA, _⟩, hrc⟩ => ⟨hZ, distWO_idealCap_compSim mode mem (.of_erasing hφ.1) capA
      (distWO_cuts_of_requestCost mode mem hAi hρ hsub hπ hφ hS hSrc
        (rc_absorbAdv hrc hAst.requestCostBounded)), hrc⟩,
    fun κ qZ ⟨Z₀, z⟩ ⟨⟨hZ, ⟨capA, _⟩, hrc⟩, hq⟩ => ?_⟩
  have hZA := rc_absorbAdv hrc hAst.requestCostBounded
  obtain ⟨capρ₁, capπ, _, _, _⟩ := distWO_cuts_of_requestCost mode mem hAi hρ hsub hπ hφ hS hSrc hZA
  rw [distWO_steady_adv_eq mode mem (.of_erasing hπ.1) (.of_erasing hφ.1) hSync]
  exact hReal κ _ ⟨adaptiveInnerTester mode ρWO A Z₀, z⟩
    ⟨⟨(hZ.absorbAdaptiveAdversary_of_reachable hA capA).absorbAdaptiveHybrid_of_erasingRouter
        mode hAi dV₁ (WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) capρ₁,
      ⟨adaptiveAdversaryCap_dummy _ _ A.initial _, capπ⟩,
      hZA.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub⟩,
      absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at mode A.initial mem (hρB κ)
        (absorbAdaptiveAdversary_isQueryBounded (hAB κ) hq)⟩

end Compose

end Cslib.Crypto.Protocols.UC.Computational
