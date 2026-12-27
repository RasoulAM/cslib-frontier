/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Bounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen

/-!
# State-Growth, Request-Cost, and Call-Budget Bounds for `authGMWHybridWordOfBC`

Proves the three quantitative bounds for `authGMWHybridWordOfBC n cap` and its subroutine family
`authGMWBCSubFamily n cap` (#1212), reusing `AuthGMWWordState.Bounds` directly instead of
re-proving the twenty per-branch bounds of `AuthGMWWordState.netHandleWord`:

1. **Additive encoded-state growth** (`length_authGMWBCNetHandle_le`,
   `length_authGMWBCPartyStep_le`): every party or scheduling activation grows
   `encAuthGMWBCWordState n` by at most `authGMWBCGrowthSlope n * |q| + authGMWBCGrowthConst n`,
   independent of the current state and of `PPTParam.replyBound`. Because
   `AuthGMWWordState.netHandleWord` only ever prepends to `AuthGMWWordState.HybridState.pub`, the
   `party`-table growth follows directly from `AuthGMWWordState.length_netHandleWord_le`.
2. **State- and query-independent request cost** (`isCostBounded_authGMWBCNetHandle`): because
   `authGMWBCNetHandle` calls slot `0` only on valid keys (`key.valid κ c = true`), combining
   `AuthGMWWordState.isCostBounded_netHandleWord` with `AuthGMWBCKey.index_lt_cap` bounds every
   activation's total `WordInterface.requestCost` by `authGMWBCNetCostBound n κ c` on every state
   (including off-image decoded states).
3. **Constant-in-`κ` call budgets** (`authGMWBCSubFamily_polyBounded`,
   `authGMWHybridWordOfBC_polyBounded`, `authGMWWordProtocolOfBC_polyBounded`): valid for every
   `n : ℕ` (including `n = 0`) and every `cap : ℕ → ℕ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWBCGrowthSlope`,
  `Cslib.Crypto.Protocols.UC.authGMWBCGrowthConst`: linear state-growth constants.
* `Cslib.Crypto.Protocols.UC.authGMWBCCallCostBound`,
  `Cslib.Crypto.Protocols.UC.authGMWBCNetCostBound`: per-call broadcast and per-activation request
  cost bounds.
* `Cslib.Crypto.Protocols.UC.authGMWBCHybridBudget`,
  `Cslib.Crypto.Protocols.UC.authGMWBCProtocolBudget`: constant-in-`κ` call budgets.

## Main results

* `Cslib.Crypto.Protocols.UC.length_authGMWView_record_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWNetQ_bcKey_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWBCNetHandle_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWBCPartyStep_le`: additive encoded-state growth.
* `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWBCNetHandle`: state-independent request cost.
* `Cslib.Crypto.Protocols.UC.authGMWBCSubFamily_polyBounded`,
  `Cslib.Crypto.Protocols.UC.authGMWHybridWordOfBC_polyBounded`,
  `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfBC_polyBounded`: polynomial call-budget bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability AuthGMWWordState

variable {n : ℕ}

/-! ### Query-count and polynomial call-budget bounds -/

private theorem isQueryBounded_netHandleWord (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : HybridState n) :
    OracleComp.IsQueryBounded (netHandleWord κ c C q st) (authGMWHybridBudget n) := by
  have h := (authGMWHybridWord_polyBounded n (fun _ => c) κ C).2 (.inr q) st
  rw [Polynomial.eval_C] at h
  exact h

private theorem isCostBounded_liftAuthGMWSubs_of {α : Type} {B : ℕ}
    {cost₁ : (ℕ ⊕ HetSubSessionCall (pairCount n + 1) n (AuthGMWSubIn n)) → ℕ}
    {cost₂ : (ℕ ⊕ HetSubSessionCall (pairCount n + 2) n (AuthGMWBCSubIn n)) → ℕ}
    (hcoin : ∀ k, cost₂ (.inl k) ≤ cost₁ (.inl k))
    (hsub : ∀ c, cost₂ (.inr ⟨c.session.succ, c.party, c.input⟩) ≤ cost₁ (.inr c))
    {prog : ProbOracleComp (AuthGMWSubSpec n) α} (h : prog.IsCostBounded cost₁ B) :
    (liftAuthGMWSubs prog).IsCostBounded cost₂ B :=
  h.interpret fun
    | .inl k => (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (AuthGMWBCSubSpec n)) (Sum.inl k)).mono (hcoin k)
    | .inr c => (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (AuthGMWBCSubSpec n))
        (Sum.inr ⟨c.session.succ, c.party, c.input⟩)).mono (hsub c)

private theorem isCostBounded_netHandle_of {κ c B₁ B₂ : ℕ} {C : Finset (Fin n)}
    {cost : (ℕ ⊕ HetSubSessionCall (pairCount n + 2) n (AuthGMWBCSubIn n)) → ℕ}
    (hsub : ∀ (q : AuthGMWNetQ n) (s : HybridState n),
      (liftAuthGMWSubs (netHandleWord κ c C q s)).IsCostBounded cost B₁)
    (hbc : ∀ (i : Fin n) (key : AuthGMWBCKey n), key.valid κ c = true →
      ∀ x, (x = .poll ∨ ∃ b, x = .broadcast [b]) →
        (qAuthGMWBC i (key.bcSid κ) x).IsCostBounded cost B₂)
    (q : AuthGMWBCNetQ n) (st : AuthGMWBCWordState n) :
    (authGMWBCNetHandle κ c C q st).IsCostBounded cost (B₁ + B₂) := by
  cases q with
  | step q =>
    dsimp only [authGMWBCNetHandle]
    cases hq : q.bcKey with
    | none => exact (hsub q _).bind_pure.mono (Nat.le_add_right _ _)
    | some key =>
      dsimp only
      split_ifs with hg
      · refine (hsub q _).bind fun out => ?_
        cases out.2.pub.get key with
        | none => exact .pure _ B₂
        | some b => exact (hbc key.sender key hg.2 _ (.inr ⟨b, rfl⟩)).bind_pure
      · exact .pure _ _
  | recv i key =>
    dsimp only [authGMWBCNetHandle]
    split_ifs with hg
    · refine ((hbc i key hg.2 .poll (.inl rfl)).bind_zero_right fun r => ?_).mono
        (Nat.le_add_left B₂ B₁)
      cases multiBCReadBit r <;> exact .pure _ 0
    · exact .pure _ _

/-- Per-activation call budget of `authGMWHybridWordOfBC n cap` (one extra slot-`0` call atop
`authGMWHybridBudget n`). -/
@[expose] def authGMWBCHybridBudget (n : ℕ) : ℕ := authGMWHybridBudget n + 1

/-- Per-activation call budget of `authGMWWordProtocolOfBC n cap`. -/
@[expose] def authGMWBCProtocolBudget (n : ℕ) : ℕ :=
  (authGMWBCHybridBudget n + 1) * (pairCount n + 3) + (pairCount n + 2)

/-- Every subroutine session of `authGMWBCSubFamily n cap` has constant call budget `1`. -/
theorem authGMWBCSubFamily_polyBounded (n : ℕ) (cap : ℕ → ℕ) (j : Fin (pairCount n + 2)) :
    (authGMWBCSubFamily n cap j).PolyBounded 1 :=
  Fin.cases
    ((fMultiBCWord_polyBounded n (authGMWBCCap n cap) multiBCBitMsgCap).mono fun _ => by simp)
    (authGMWSubFamilyWord_polyBounded n cap) j

/-- `authGMWHybridWordOfBC n cap` makes at most `authGMWBCHybridBudget n` oracle/coin calls per
activation (constant in `κ` and independent of `cap`, for all `n : ℕ`). -/
theorem authGMWHybridWordOfBC_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWHybridWordOfBC n cap).PolyBounded (Polynomial.C (authGMWBCHybridBudget n)) :=
  fun κ C => by
    rw [Polynomial.eval_C]
    refine ⟨.pure _ _, fun req st => ?_⟩
    rcases req with ⟨i, x⟩ | q
    · dsimp only [authGMWHybridWordOfBC, StateT.run]
      split_ifs <;> exact .pure _ _
    · exact isCostBounded_netHandle_of
        (fun q' s => isCostBounded_liftAuthGMWSubs_of (fun _ => le_rfl) (fun _ => le_rfl)
          (isQueryBounded_netHandleWord κ (cap κ) C q' s))
        (fun _ _ _ _ _ => OracleComp.IsCostBounded.query
          (spec := probOracleSpec (AuthGMWBCSubSpec n)) (Sum.inr _)) q st

/-- `authGMWWordProtocolOfBC n cap` has constant-in-`κ` polynomial call budget
`authGMWBCProtocolBudget n` (for all `n : ℕ` and all `cap : ℕ → ℕ`). -/
theorem authGMWWordProtocolOfBC_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWWordProtocolOfBC n cap).PolyBounded (Polynomial.C (authGMWBCProtocolBudget n)) := by
  refine (composeHetFamily_polyBounded (authGMWHybridWordOfBC_polyBounded n cap)
    (authGMWBCSubFamily_polyBounded n cap)).mono fun _ => ?_
  simp only [authGMWBCProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, Nat.mul_one]
  exact le_rfl

/-! ### Encoded-state growth -/

private theorem length_state (st : AuthGMWBCWordState n) :
    (encAuthGMWBCWordState n st).length =
      2 * (encFinFn n (encPartyState n) st.party).length +
        (encFinFn n (encPubState n) st.view).length + 1 := by
  enc_len [encAuthGMWBCWordState_apply, encAuthGMWBCWordStateFields]

/-- Recording one message grows a local `AuthGMWWordState.PubState` view by an amount linear in the
encoded key length. -/
theorem length_authGMWView_record_le (κ c : ℕ) (key : AuthGMWBCKey n) (b : Bool)
    (pub : PubState n) :
    (encPubState n (pub.record κ c key b)).length ≤
      (encPubState n pub).length + (8 * (encAuthGMWBCKey n key).length + 16) := by
  dsimp only [PubState.record]
  split_ifs
  · rw [show encAuthGMWBCKey n key = encAuthGMWBCKeyPayload n (authGMWBCKeyEquiv n key) from rfl]
    cases key <;> dsimp only [PubState.insert] <;>
      enc_len [encPubState_apply, encPubStateFields, encList_cons, authGMWBCKeyEquiv,
        Equiv.coe_fn_mk, encAuthGMWOpenReady]
  · exact Nat.le_add_right _ _

/-- The broadcast key of a scheduling query encodes no longer than the query itself. -/
theorem length_authGMWNetQ_bcKey_le {q : AuthGMWNetQ n} {key : AuthGMWBCKey n}
    (h : q.bcKey = some key) :
    (encAuthGMWBCKey n key).length ≤ (encAuthGMWNetQ n q).length := by
  rw [show ∀ q' : AuthGMWNetQ n,
      encAuthGMWNetQ n q' = encAuthGMWNetQPayload n (authGMWNetQEquiv n q') from fun _ => rfl,
    show encAuthGMWBCKey n key = encAuthGMWBCKeyPayload n (authGMWBCKeyEquiv n key) from rfl]
  cases q <;> cases h <;>
    enc_len [authGMWNetQEquiv, authGMWBCKeyEquiv, Equiv.coe_fn_mk, encAuthGMWOpenReady]

private theorem length_recordAt_le (κ c : ℕ) (i : Fin n) (key : AuthGMWBCKey n) (b : Bool)
    (st : AuthGMWBCWordState n) :
    (encAuthGMWBCWordState n (st.recordAt κ c i key b)).length ≤
      (encAuthGMWBCWordState n st).length + (16 * (encAuthGMWBCKey n key).length + 32) := by
  have hu := length_encFinFn_update_le (encPubState n) st.view i _
    (length_authGMWView_record_le κ c key b (st.view i))
  rw [length_state, length_state]
  dsimp only [AuthGMWBCWordState.recordAt]
  omega

private theorem exists_mem_support_lowerWith {ι α : Type} {E : ι → Type} (I : WordInterface E)
    {prog : ProbOracleComp E α} {y : α} (hy : y ∈ OracleComp.support prog) :
    ∃ L : ℕ, ∀ lim ≥ L, y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim prog) := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨0, fun lim _ => by simp [OracleComp.support, ProbOracleComp.lowerWith_pure]⟩
  | sample_bind n cont ih =>
    rw [ProbOracleComp.sample_unifFin] at hy ⊢
    obtain ⟨r, _, hr⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain ⟨L, hL⟩ := ih r hr
    refine ⟨L, fun lim hlim => ?_⟩
    rw [WordInterface.mem_lowerWith_bind_iff]
    refine ⟨r, ?_, hL lim hlim⟩
    simp [OracleComp.support, ProbOracleComp.lowerWith, ProbOracleComp.simulate,
      OracleComp.substitute_eq_interpret, OracleComp.sumHandler]
  | query_bind q cont ih =>
    obtain ⟨r, _, hr⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain ⟨L, hL⟩ := ih r hr
    refine ⟨max L (I.reply q r).length, fun lim hlim => ?_⟩
    rw [WordInterface.mem_lowerWith_bind_iff]
    refine ⟨r, ?_, hL lim (le_of_max_le_left hlim)⟩
    dsimp only [ProbOracleComp.lowerWith]
    rw [ProbOracleComp.simulate_query, WordInterface.lowerQuery]
    exact I.mem_support_decodeReply_query q r (le_of_max_le_right hlim) _

private def PubNonShrinking (st : HybridState n)
    (prog : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)) : Prop :=
  ∀ y ∈ OracleComp.support prog, (encPubState n st.pub).length ≤ (encPubState n y.2.pub).length

private theorem pns_same {st st' : HybridState n} {r : AuthGMWNetR} (h : st'.pub = st.pub) :
    PubNonShrinking st (pure (r, st')) := fun _ hy => by
  rw [OracleComp.eq_of_mem_supportWith_pure hy, h]

private theorem pns_insert {st st' : HybridState n} {r : AuthGMWNetR} (key : AuthGMWBCKey n)
    (b : Bool) (h : st'.pub = st.pub.insert key b) :
    PubNonShrinking st (pure (r, st')) := fun _ hy => by
  rw [OracleComp.eq_of_mem_supportWith_pure hy]
  dsimp only
  rw [h]
  cases key <;> dsimp only [PubState.insert] <;>
    enc_len [encPubState_apply, encPubStateFields, encList_cons]

private theorem pns_bind {α : Type} {st : HybridState n}
    {p : ProbOracleComp (AuthGMWSubSpec n) α}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hk : ∀ a, PubNonShrinking st (k a)) : PubNonShrinking st (p >>= k) := fun y hy =>
  let ⟨a, _, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  hk a y ha

private theorem pns_ite {st : HybridState n} {P : Prop} [Decidable P]
    {t e : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (ht : PubNonShrinking st t) (he : PubNonShrinking st e) :
    PubNonShrinking st (if P then t else e) := by
  split_ifs <;> assumption

private theorem pns_dite {st : HybridState n} {P : Prop} [Decidable P]
    {t : P → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    {e : ¬P → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (ht : ∀ h, PubNonShrinking st (t h)) (he : ∀ h, PubNonShrinking st (e h)) :
    PubNonShrinking st (if h : P then t h else e h) := by
  split_ifs with h
  · exact ht h
  · exact he h

local macro "pns_peel" : tactic =>
  `(tactic| repeat' (first
    | (with_reducible refine pns_ite ?_ ?_)
    | (with_reducible refine pns_dite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine pns_bind fun _ => ?_)
    | (with_reducible refine pns_same ?_); rfl
    | split))

private theorem pns_netHandleWord (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : HybridState n) : PubNonShrinking st (netHandleWord κ c C q st) := by
  cases q <;>
    dsimp only [netHandleWord, netInitZero, netStartWire, netFinishInput, netFinishAnd,
      netSacStart, netSacFinishProd, netSacCommitCoin, netSacOpenCoin, netSacOpenD, netSacOpenV,
      netSacVerify, netSyncCommitMask, netSyncChallenge, netSyncRespond, netSyncVerify,
      netFinalizeWire, netStartOpen, netSendOpen, netFinalizeOpen, HybridState.setAbortAll] <;>
    pns_peel
  all_goals first
    | exact pns_insert (.syncChallenge _) _ rfl
    | exact pns_insert (.syncResponse _) _ rfl
    | exact pns_insert (.openReady _ _ _) true rfl

private theorem length_netHandleWord_party_le [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (st : HybridState n) {y : AuthGMWNetR × HybridState n}
    (hy : y ∈ OracleComp.support (netHandleWord κ c C q st)) :
    2 * (encFinFn n (encPartyState n) y.2.party).length ≤
      2 * (encFinFn n (encPartyState n) st.party).length +
        (hybridGrowthSlope n * (encAuthGMWNetQ n q).length + hybridGrowthConst n) := by
  obtain ⟨L, hL⟩ := exists_mem_support_lowerWith (subIface n) hy
  have hlen := length_netHandleWord_le κ c L C q st y (hL L le_rfl)
  have hpub := pns_netHandleWord κ c C q st y hy
  simp only [encHybridState_apply, encHybridStateFields, length_encProd] at hlen
  change _ ≤ _ + (hybridGrowthSlope n * (encAuthGMWNetQ n q).length + hybridGrowthConst n) at hlen
  omega

private theorem support_liftAuthGMWSubs_subset {α : Type}
    (prog : ProbOracleComp (AuthGMWSubSpec n) α) :
    OracleComp.support (liftAuthGMWSubs prog) ⊆ OracleComp.support prog := fun _ hy =>
  OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog
    ((OracleComp.supportWith_interpret _ _ prog).le hy)

/-- Linear slope (in the decoded request length) of `authGMWHybridWordOfBC`'s state growth. -/
@[expose] def authGMWBCGrowthSlope (n : ℕ) : ℕ := hybridGrowthSlope n + 16

/-- Additive constant of `authGMWHybridWordOfBC`'s per-activation state growth. -/
@[expose] def authGMWBCGrowthConst (n : ℕ) : ℕ := hybridGrowthConst n + 32

private theorem length_step_q (q : AuthGMWNetQ n) :
    (encAuthGMWBCNetQ n (.step q)).length = (encAuthGMWNetQ n q).length + 1 := by
  change (encAuthGMWBCNetQPayload n (.inl q)).length = _
  enc_len

private theorem length_recv_q (i : Fin n) (key : AuthGMWBCKey n) :
    (encAuthGMWBCKey n key).length ≤ (encAuthGMWBCNetQ n (.recv i key)).length := by
  change _ ≤ (encAuthGMWBCNetQPayload n (.inr (i, key))).length
  enc_len

private theorem length_withParty_le [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWBCWordState n) (i? : Option (Fin n)) {out : AuthGMWNetR × HybridState n}
    (hout : out ∈ OracleComp.support
      (liftAuthGMWSubs (netHandleWord κ c C q (st.localState i?)))) :
    (encAuthGMWBCWordState n { st with party := out.2.party }).length ≤
      (encAuthGMWBCWordState n st).length +
        (hybridGrowthSlope n * (encAuthGMWNetQ n q).length + hybridGrowthConst n) := by
  have hp := length_netHandleWord_party_le κ c C q (st.localState i?)
    (support_liftAuthGMWSubs_subset _ hout)
  rw [length_state, length_state]
  dsimp only [AuthGMWBCWordState.localState] at hp ⊢
  omega

private theorem growth_arith {s₀ s₁ s₂ sl c₀ q₀ q₁ k : ℕ}
    (h₁ : s₁ ≤ s₀ + (sl * q₀ + c₀)) (h₂ : s₂ ≤ s₁ + (16 * k + 32))
    (hq : q₀ ≤ q₁) (hk : k ≤ q₁) : s₂ ≤ s₀ + ((sl + 16) * q₁ + (c₀ + 32)) := by
  have hm : sl * q₀ ≤ sl * q₁ := Nat.mul_le_mul_left sl hq
  rw [Nat.add_mul]
  omega

/-- One scheduling activation of `authGMWBCNetHandle` grows the encoded state by at most
`authGMWBCGrowthSlope n * |q| + authGMWBCGrowthConst n`, for every `n : ℕ` and every state `st`. -/
theorem length_authGMWBCNetHandle_le (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWBCNetQ n)
    (st : AuthGMWBCWordState n) (y : AuthGMWNetR × AuthGMWBCWordState n)
    (hy : y ∈ OracleComp.support (authGMWBCNetHandle κ c C q st)) :
    (encAuthGMWBCWordState n y.2).length ≤
      (encAuthGMWBCWordState n st).length +
        (authGMWBCGrowthSlope n * (encAuthGMWBCNetQ n q).length + authGMWBCGrowthConst n) := by
  cases n with
  | zero =>
    rw [length_state, length_state]
    simp
  | succ m =>
    cases q with
    | step q =>
      have hl : (encAuthGMWNetQ (m + 1) q).length ≤
          (encAuthGMWBCNetQ (m + 1) (.step q)).length := by
        rw [length_step_q]; exact Nat.le_succ _
      dsimp only [authGMWBCNetHandle] at hy
      cases hq : q.bcKey with
      | none =>
        rw [hq] at hy
        obtain ⟨out, hout, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact growth_arith (length_withParty_le κ c C q st q.actor? hout)
          (Nat.le_add_right _ _) hl (Nat.zero_le _)
      | some key =>
        have hk := (length_authGMWNetQ_bcKey_le hq).trans hl
        rw [hq] at hy
        dsimp only at hy
        split_ifs at hy
        · obtain ⟨out, hout, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
          have hp := length_withParty_le κ c C q st (some key.sender) hout
          cases hg : out.2.pub.get key with
          | none =>
            rw [hg] at hy
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
            exact growth_arith hp (Nat.le_add_right _ _) hl (Nat.zero_le _)
          | some b =>
            rw [hg] at hy
            obtain ⟨_, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
            exact growth_arith hp
              (length_recordAt_le κ c key.sender key b { st with party := out.2.party }) hl hk
        · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          exact Nat.le_add_right _ _
    | recv i key =>
      dsimp only [authGMWBCNetHandle] at hy
      split_ifs at hy
      · obtain ⟨r, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        cases hr : multiBCReadBit r with
        | none =>
          rw [hr] at hy
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          exact Nat.le_add_right _ _
        | some b =>
          rw [hr] at hy
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          exact growth_arith (Nat.le_add_right _ _) (length_recordAt_le κ c i key b st)
            (Nat.zero_le _) (length_recv_q i key)
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact Nat.le_add_right _ _

/-- One honest party activation grows `encAuthGMWBCWordState n` by at most
`authGMWBCGrowthSlope n * |q| + authGMWBCGrowthConst n`. -/
theorem length_authGMWBCPartyStep_le [NeZero n] (c : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (st : AuthGMWBCWordState n) :
    (encAuthGMWBCWordState n { st with
      party := Function.update st.party i ((st.party i).stepInput c i x).2 }).length ≤
      (encAuthGMWBCWordState n st).length +
        (authGMWBCGrowthSlope n * ((authGMWPartyPort n).query (i, x)).length +
          authGMWBCGrowthConst n) := by
  have hp := length_partyStep_hybrid_le c (i, x) (st.localState none)
  simp only [encHybridState_apply, encHybridStateFields, length_encProd] at hp
  have hmul : hybridGrowthSlope n * ((authGMWPartyPort n).query (i, x)).length ≤
      authGMWBCGrowthSlope n * ((authGMWPartyPort n).query (i, x)).length :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ 16)
  rw [length_state, length_state]
  dsimp only [HybridState.updParty, AuthGMWBCWordState.localState, authGMWBCGrowthConst] at hp ⊢
  omega

/-! ### State-independent request cost -/

/-- Upper bound on the `WordInterface.requestCost` of one slot-`0` call (poll or one-bit broadcast)
for any session index strictly below `authGMWBCCap n (fun _ => c) κ`. -/
@[expose] def authGMWBCCallCostBound (n κ c : ℕ) : ℕ :=
  4 * (encNat (authGMWBCCap n (fun _ => c) κ)).length + 4 * n + 18

/-- State- and query-independent upper bound on the total `WordInterface.requestCost` of one
`authGMWBCNetHandle κ c C` activation. -/
@[expose] def authGMWBCNetCostBound (n κ c : ℕ) : ℕ :=
  netCostBound n κ c + authGMWBCCallCostBound n κ c

section Cost

variable [NeZero n]

private theorem isCostBounded_qAuthGMWBC {κ c : ℕ} (i : Fin n) {key : AuthGMWBCKey n}
    (hv : key.valid κ c = true) {x : BroadcastInput (List Bool)}
    (hx : x = .poll ∨ ∃ b, x = .broadcast [b]) :
    (qAuthGMWBC i (key.bcSid κ) x).IsCostBounded
      (hetMultiPartyInterface (authGMWBCSubPartyPort n)).requestCost
      (authGMWBCCallCostBound n κ c) := by
  refine (OracleComp.IsCostBounded.query (spec := probOracleSpec (AuthGMWBCSubSpec n))
    (cost := (hetMultiPartyInterface (authGMWBCSubPartyPort n)).requestCost)
    (Sum.inr ⟨0, i, (key.bcSid κ, x)⟩)).mono ?_
  have hi : i.val < n := i.isLt
  have hs : key.sender.val < n := key.sender.isLt
  have hidx : (encNat (key.index κ)).length ≤
      (encNat (authGMWBCCap n (fun _ => c) κ)).length :=
    length_encNat_mono (Nat.le_of_lt (AuthGMWBCKey.index_lt_cap (cap := fun _ => c) hv))
  have hxl : ((broadcastInputPort Decoder.bits).query x).length ≤ 2 := by
    rcases hx with rfl | ⟨b, rfl⟩ <;> [exact Nat.zero_le _; (cases b <;> decide)]
  change (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n)
    (broadcastInputPort Decoder.bits).query) (i, (key.bcSid κ, x))).length + 1 ≤ _
  have hsid : (encMultiBCSid n (key.bcSid κ)).length =
      (encProd encNat (encFinEnum (Fin n)) (key.index κ, key.sender)).length := rfl
  rw [length_encProd, length_encProd, hsid, length_encProd]
  dsimp only [authGMWBCCallCostBound]
  generalize ((broadcastInputPort Decoder.bits).query x).length = l at hxl ⊢
  enc_len [encFinEnum_fin_apply]

/-- On every state `st` (including off-image decoded states) and every scheduling query `q`,
`authGMWBCNetHandle κ c C q st` has total request cost at most `authGMWBCNetCostBound n κ c`. -/
theorem isCostBounded_authGMWBCNetHandle (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWBCNetQ n)
    (st : AuthGMWBCWordState n) :
    (authGMWBCNetHandle κ c C q st).IsCostBounded
      (hetMultiPartyInterface (authGMWBCSubPartyPort n)).requestCost
      (authGMWBCNetCostBound n κ c) :=
  isCostBounded_netHandle_of
    (fun q' s => isCostBounded_liftAuthGMWSubs_of (fun _ => le_rfl) (fun _ => le_rfl)
      (isCostBounded_netHandleWord κ c C q' s))
    (fun i _ hv _ hx => isCostBounded_qAuthGMWBC i hv hx) q st

end Cost

end Cslib.Crypto.Protocols.UC

end
