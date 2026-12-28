/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# State Growth and Request Cost of `authGMWBCRelay` and `relayOne`

Every activation of `authGMWBCRelay n cap` (for fixed `n ≥ 1`) and of
`AuthGMWBCRelay.relayOne cap` (at `n = 1`) grows its encoded state and incurs
`WordInterface.requestCost` bounded by a fixed polynomial in `κ` and the encoded request length,
uniformly over all states (`#1212`).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.exists_relay_bounds`: polynomial state-growth and
  request-cost bounds for `authGMWBCRelay n cap`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.exists_relayOne_bounds`: polynomial state-growth and
  request-cost bounds for `relayOne cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability Turing.MultiTapeTM AuthGMWWordState

/-! ### Shared encoding-length and polynomial-bound helpers -/

private noncomputable def tagLenBound (n : ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin (pairCount n + 1) => (encFinite (Fin (pairCount n + 1)) j).length

private theorem length_tag_le {n : ℕ} (j : Fin (pairCount n + 1)) :
    (encFinite (Fin (pairCount n + 1)) j).length ≤ tagLenBound n :=
  Finset.le_sup (f := fun k : Fin (pairCount n + 1) =>
    (encFinite (Fin (pairCount n + 1)) k).length) (Finset.mem_univ j)

private noncomputable def finLenBound (n : ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin n => (encFinEnum (Fin n) j).length

private theorem length_fin_le {n : ℕ} (j : Fin n) :
    (encFinEnum (Fin n) j).length ≤ finLenBound n :=
  Finset.le_sup (f := fun k : Fin n => (encFinEnum (Fin n) k).length) (Finset.mem_univ j)

private theorem encNetQ_eq {n : ℕ} (q : AuthGMWNetQ n) :
    encAuthGMWNetQ n q = encAuthGMWNetQPayload n (authGMWNetQEquiv n q) := rfl

private theorem encKey_eq {n : ℕ} (k : AuthGMWBCKey n) :
    encAuthGMWBCKey n k = encAuthGMWBCKeyPayload n (authGMWBCKeyEquiv n k) := rfl

private theorem length_sync_le {n : ℕ} (sk : AuthGMWSyncKey n) (b : Bool) :
    (encAuthGMWNetQ n (.syncChallenge sk b)).length ≤ 2 * (encAuthGMWSyncKey n sk).length + 12 ∧
    (encAuthGMWNetQ n (.syncRespond sk b)).length ≤ 2 * (encAuthGMWSyncKey n sk).length + 12 := by
  constructor <;> rw [encNetQ_eq] <;> enc_len [authGMWNetQEquiv, Equiv.coe_fn_mk]

private theorem length_syncKey_le_bcKey {n : ℕ} (sk : AuthGMWSyncKey n) :
    (encAuthGMWSyncKey n sk).length ≤ (encAuthGMWBCKey n (.syncChallenge sk)).length ∧
    (encAuthGMWSyncKey n sk).length ≤ (encAuthGMWBCKey n (.syncResponse sk)).length := by
  constructor <;> rw [encKey_eq] <;> enc_len [authGMWBCKeyEquiv, Equiv.coe_fn_mk]

private theorem eq_of_mem_support_bind_pure {ι α S : Type} {E : ι → Type}
    {p : ProbOracleComp E α} {s s' : S}
    (h : s' ∈ OracleComp.support (p >>= fun _ => pure s)) : s' = s := by
  rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at h
  obtain ⟨_, _, h⟩ := h
  exact OracleComp.eq_of_mem_supportWith_pure h

private theorem length_startOpen_le_key {n : ℕ} (i : Fin n) (w : ℕ) (r : Fin n) :
    (encAuthGMWNetQ n (.startOpen i w r)).length ≤
      (encAuthGMWBCKey n (.openReady i w r)).length + 12 := by
  rw [encNetQ_eq, encKey_eq]
  enc_len [authGMWNetQEquiv, authGMWBCKeyEquiv, Equiv.coe_fn_mk, encAuthGMWOpenReady]

private theorem computable_key_wire {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {key : γ → AuthGMWBCKey n} (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n)) :
    ComputableInPolyTime (fun x => (key x).wire) enc encNat :=
  computable_authGMWBCKey_elim (f := fun _ k => k.wire) hkey
    (by realize_ppt [AuthGMWBCKey.wire]) (by realize_ppt [AuthGMWBCKey.wire])
    (by realize_ppt [AuthGMWBCKey.wire])

private theorem length_state {n : ℕ} {eB : MultiBCState n ↪ List Bool}
    (s : AuthGMWBCRelayState n) :
    (encRelayState n eB s).length =
      2 * (eB s.bc).length + (encFinFn n (encPubState n) s.view).length + 1 := by
  enc_len [encRelayState_apply, encRelayStateFields]

private theorem length_state1 {eB : MultiBCState 1 ↪ List Bool} (s : Relay1State) :
    (encRelay1State eB s).length = 2 * (encRelayState 1 eB s.base).length + 2 := by
  enc_len [encRelay1State_apply, encRelay1StateFields]

private theorem length_state1_upd {eB : MultiBCState 1 ↪ List Bool} {s : Relay1State}
    {b' : AuthGMWBCRelayState 1} {z' : Bool} {D : ℕ}
    (h : (encRelayState 1 eB b').length ≤ (encRelayState 1 eB s.base).length + D) :
    (encRelay1State eB ⟨b', z'⟩).length ≤ (encRelay1State eB s).length + 2 * D := by
  rw [length_state1, length_state1]
  dsimp only
  omega

private theorem length_recordView_le {n : ℕ} (κ c : ℕ) (i : Fin n) (key : AuthGMWBCKey n)
    (b : Bool) (view : Fin n → PubState n) :
    (encFinFn n (encPubState n) (Function.update view i ((view i).record κ c key b))).length ≤
      (encFinFn n (encPubState n) view).length + 2 * (8 * (encAuthGMWBCKey n key).length + 16) :=
  length_encFinFn_update_le _ view i _ (length_authGMWView_record_le κ c key b (view i))

private def ActBounded {n : ℕ} {S NQ NR : Type} (eS : S ↪ List Bool) (cost : ℕ ⊕ NQ → ℕ)
    (prog : ProbOracleComp (netSpec NQ NR) (AuthGMWBCRealR n × S)) (s : S) (B : ℕ) : Prop :=
  (∀ y ∈ OracleComp.support prog, (eS y.2).length ≤ (eS s).length + B) ∧
  prog.IsCostBounded cost B

private theorem ActBounded.mono {n : ℕ} {S NQ NR : Type} {eS : S ↪ List Bool} {cost : ℕ ⊕ NQ → ℕ}
    {prog : ProbOracleComp (netSpec NQ NR) (AuthGMWBCRealR n × S)} {s : S} {B B' : ℕ}
    (h : ActBounded eS cost prog s B) (hB : B ≤ B') : ActBounded eS cost prog s B' :=
  ⟨fun y hy => (h.1 y hy).trans (Nat.add_le_add_left hB _), h.2.mono hB⟩

private theorem actBounded_of_outer {n : ℕ} {S NQ NR : Type} {eS : S ↪ List Bool}
    {cost : ℕ ⊕ NQ → ℕ} {prog : ProbOracleComp (netSpec NQ NR) S} {s : S} {B : ℕ}
    (hg : ∀ s' ∈ OracleComp.support prog, (eS s').length ≤ (eS s).length + B)
    (hc : prog.IsCostBounded cost B) :
    ActBounded eS cost ((fun s' => ((.inr (.inl .ack) : AuthGMWBCRealR n), s')) <$> prog) s B := by
  refine ⟨fun y hy => ?_, (OracleComp.isCostBounded_map_iff _ _ _).mpr hc⟩
  obtain ⟨s', hs', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  exact hg s' hs'

private theorem actBounded_pure {n : ℕ} {S NQ NR : Type} {eS : S ↪ List Bool} {cost : ℕ ⊕ NQ → ℕ}
    (r : AuthGMWBCRealR n) {s s' : S} {B : ℕ} (h : (eS s').length ≤ (eS s).length + B) :
    ActBounded (NR := NR) eS cost (pure (r, s')) s B :=
  ⟨fun _ hy => (OracleComp.eq_of_mem_supportWith_pure hy).symm ▸ h, .pure _ _⟩

private theorem actBounded_outer_pure {n : ℕ} {S NQ NR : Type} {eS : S ↪ List Bool}
    {cost : ℕ ⊕ NQ → ℕ} {s s' : S} {B : ℕ} (h : (eS s').length ≤ (eS s).length + B) :
    ActBounded (NR := NR) eS cost
      ((fun t => ((.inr (.inl .ack) : AuthGMWBCRealR n), t)) <$> pure s') s B :=
  actBounded_of_outer (fun _ hy => (OracleComp.eq_of_mem_supportWith_pure hy).symm ▸ h) (.pure _ _)

private theorem actBounded_outer_opt {n : ℕ} {S NQ NR : Type} {eS : S ↪ List Bool}
    {cost : ℕ ⊕ NQ → ℕ} {prog : ProbOracleComp (netSpec NQ NR) (Option Bool)}
    {upd : Bool → S} {s : S} {B : ℕ}
    (hg : ∀ b, (eS (upd b)).length ≤ (eS s).length + B)
    (hc : prog.IsCostBounded cost B) :
    ActBounded eS cost
      ((fun t => ((.inr (.inl .ack) : AuthGMWBCRealR n), t)) <$>
        ((fun o => o.elim s upd) <$> prog)) s B := by
  refine actBounded_of_outer (fun _ hs' => ?_) ((OracleComp.isCostBounded_map_iff _ _ _).mpr hc)
  obtain ⟨o, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hs'
  rcases o with _ | b
  · exact Nat.le_add_right _ _
  · exact hg b

private theorem actBounded_map_keep {n : ℕ} {S NQ NR α : Type} {eS : S ↪ List Bool}
    {cost : ℕ ⊕ NQ → ℕ} {prog : ProbOracleComp (netSpec NQ NR) α} {f : α → AuthGMWBCRealR n}
    {s : S} {B : ℕ} (hc : prog.IsCostBounded cost B) :
    ActBounded eS cost ((fun a => (f a, s)) <$> prog) s B :=
  ⟨fun _ hy => let ⟨_, _, he⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    he ▸ Nat.le_add_right _ _, (OracleComp.isCostBounded_map_iff _ _ _).mpr hc⟩

variable {n : ℕ} [NeZero n]

private theorem length_outer (q : AuthGMWNetQ n) :
    ((authGMWCompNetPort n).query (.outer q)).length = (encAuthGMWNetQ n q).length + 1 := rfl

private theorem length_sub_le (j : Fin (pairCount n + 1))
    (q : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)) :
    ((authGMWCompNetPort n).query (.sub j q)).length ≤
      ((authGMWSubNetPort n j).query q).length + 2 * tagLenBound n + 2 := by
  have h : ((authGMWCompNetPort n).query (.sub j q)).length =
      (encProd (encFinite (Fin (pairCount n + 1))) encBits
        (j, (authGMWSubNetPort n j).query q)).length + 1 := rfl
  have ht := length_tag_le j
  rw [h, length_encProd]
  enc_len

private theorem length_outer_le_real (q : AuthGMWBCNetQ n) :
    (encAuthGMWBCNetQ n q).length ≤ ((authGMWBCRealNetPort n).query (.inr (.outer q))).length := by
  have h : ((authGMWBCCompNetPort n).query (.outer q)).length =
      (encAuthGMWBCNetQ n q).length + 1 := rfl
  change _ ≤ (encSum (authGMWPartyPort n).query (authGMWBCCompNetPort n).query
    (.inr (.outer q))).length
  enc_len [h]

private theorem length_sub_le_real (j : Fin (pairCount n + 2))
    (q : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j)) :
    ((authGMWBCSubNetPort n j).query q).length ≤
      ((authGMWBCRealNetPort n).query (.inr (.sub j q))).length := by
  have h : ((authGMWBCCompNetPort n).query (.sub j q)).length =
      (encProd (encFinite (Fin (pairCount n + 2))) encBits
        (j, (authGMWBCSubNetPort n j).query q)).length + 1 := rfl
  rw [length_encProd] at h
  change _ ≤ (encSum (authGMWPartyPort n).query (authGMWBCCompNetPort n).query
    (.inr (.sub j q))).length
  enc_len [h]

private noncomputable def emitGrowth (g : List Bool → ℕ) (κ : ℕ) (key : AuthGMWBCKey n) : ℕ :=
  2 * (g ((multiBCPartyPort n).query (key.sender, (key.bcSid κ, .broadcast [false]))) +
    g ((multiBCPartyPort n).query (key.sender, (key.bcSid κ, .broadcast [true])))) +
    2 * (8 * (encAuthGMWBCKey n key).length + 16)

private noncomputable def recvGrowth (g : List Bool → ℕ) (κ : ℕ) (i : Fin n)
    (key : AuthGMWBCKey n) : ℕ :=
  2 * g ((multiBCPartyPort n).query (i, (key.bcSid κ, .poll))) +
    2 * (8 * (encAuthGMWBCKey n key).length + 16)

private theorem polyBounded_call {g : List Bool → ℕ} (hg : PolyBounded List.length g) {K : Type}
    {eK : K ↪ List Bool} {i : ℕ × K → Fin n} {key : ℕ × K → AuthGMWBCKey n}
    {x : ℕ × K → Option (List Bool)}
    (hi : ComputableInPolyTime i (encProd encUnary eK) (encFinEnum (Fin n)))
    (hkey : ComputableInPolyTime key (encProd encUnary eK) (encAuthGMWBCKey n))
    (hx : ComputableInPolyTime x (encProd encUnary eK) (encSilentOption encBits)) :
    PolyBounded (fun y => (encProd encUnary eK y).length) fun y => g ((multiBCPartyPort n).query
      (i y, ((key y).bcSid y.1, (BroadcastInput.equivOption (List Bool)).symm (x y)))) :=
  hg.comp (computable_multiBCInput hi
    (computable_authGMWBCKey_bcSid (.fst _ _) hkey) hx).polyBounded_length

private theorem polyBounded_emitGrowth {g : List Bool → ℕ} (hg : PolyBounded List.length g) :
    PolyBounded (fun x : ℕ × AuthGMWBCKey n => (encProd encUnary (encAuthGMWBCKey n) x).length)
      fun x => emitGrowth g x.1 x.2 := by
  have hk := (ComputableInPolyTime.snd encUnary (encAuthGMWBCKey n)).polyBounded_length
  have hc (b : Bool) := polyBounded_call (n := n) hg (eK := encAuthGMWBCKey n)
    (i := fun x => x.2.sender) (key := fun x => x.2) (x := fun _ => some [b])
    (by realize_ppt) (.snd _ _) (.const _)
  exact ((PolyBounded.const 2).mul ((hc false).add (hc true))).add
    ((PolyBounded.const 2).mul (((PolyBounded.const 8).mul hk).add (.const 16)))

private theorem polyBounded_recvGrowth {g : List Bool → ℕ} (hg : PolyBounded List.length g) :
    PolyBounded (fun x : ℕ × (Fin n × AuthGMWBCKey n) =>
      (encProd encUnary (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n)) x).length)
      fun x => recvGrowth g x.1 x.2.1 x.2.2 := by
  have hk : ComputableInPolyTime (fun x : ℕ × (Fin n × AuthGMWBCKey n) => x.2.2)
      (encProd encUnary (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n)))
      (encAuthGMWBCKey n) := by realize_ppt
  have hc := polyBounded_call (n := n) hg
    (eK := encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n))
    (i := fun x => x.2.1) (key := fun x => x.2.2) (x := fun _ => none)
    (by realize_ppt) hk (.const _)
  exact ((PolyBounded.const 2).mul hc).add
    ((PolyBounded.const 2).mul (((PolyBounded.const 8).mul hk.polyBounded_length).add (.const 16)))

section Growth

variable {eB : MultiBCState n ↪ List Bool} {g : List Bool → ℕ}
  (hIn : ∀ i x s, (eB (MultiBCState.onInput i x s).2).length ≤
    (eB s).length + g ((multiBCPartyPort n).query (i, x)))

include hIn

private theorem length_emit_le (κ c : ℕ) (key : AuthGMWBCKey n) (b : Bool)
    (s : AuthGMWBCRelayState n) :
    (encRelayState n eB (emit κ c key b s)).length ≤
      (encRelayState n eB s).length + emitGrowth g κ key := by
  have h1 := hIn key.sender (key.bcSid κ, .broadcast [b]) s.bc
  have h2 := length_recordView_le κ c key.sender key b s.view
  rw [length_state, length_state]
  dsimp only [emit, emitGrowth]
  cases b <;> omega

private theorem length_receive_le (κ c : ℕ) (i : Fin n) (key : AuthGMWBCKey n)
    (s : AuthGMWBCRelayState n) :
    (encRelayState n eB (receive κ c i key s)).length ≤
      (encRelayState n eB s).length + recvGrowth g κ i key := by
  have h1 := hIn i (key.bcSid κ, .poll) s.bc
  rw [length_state, length_state]
  dsimp only [receive, recvGrowth]
  cases multiBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 with
  | none =>
    rw [Option.elim_none]
    omega
  | some b =>
    have h2 := length_recordView_le κ c i key b s.view
    rw [Option.elim_some]
    omega

private theorem length_relayBroadcast_le
    (hBack : ∀ bq s, (eB (MultiBCState.onBackdoor bq s).2).length ≤
      (eB s).length + g ((multiBCBackPort n).query bq))
    (C : Finset (Fin n)) (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
    (s : AuthGMWBCRelayState n) :
    (encRelayState n eB (relayBroadcast C q s).2).length ≤
      (encRelayState n eB s).length +
        2 * g (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q) := by
  dsimp only [relayBroadcast]
  rcases q with ⟨i, x⟩ | bq
  · rw [routedPure_inl]
    split_ifs
    · have h := hIn i x s.bc
      rw [length_state, length_state]
      dsimp only [Sum.elim_inl]
      omega
    · exact Nat.le_add_right _ _
  · have h := hBack bq s.bc
    rw [length_state, length_state]
    change 2 * (eB (MultiBCState.onBackdoor bq s.bc).2).length + _ + 1 ≤ _
    dsimp only [Sum.elim_inr]
    omega

end Growth

private theorem assemble_poly_bound {S NQ NR : Type} {eS : S ↪ List Bool} {cost : ℕ ⊕ NQ → ℕ}
    {handle : ℕ → Finset (Fin n) → AuthGMWBCRealQ n → S →
      ProbOracleComp (netSpec NQ NR) (AuthGMWBCRealR n × S)}
    {g : List Bool → ℕ} {Fstep : ℕ × AuthGMWBCKey n → ℕ}
    (hg : PolyBounded List.length g)
    (hF : PolyBounded (fun x => (encProd encUnary (encAuthGMWBCKey n) x).length) Fstep)
    (mult K : ℕ)
    (hinl : ∀ κ C p s, ActBounded eS cost (handle κ C (.inl p) s) s 0)
    (hstep : ∀ κ C q s, ActBounded eS cost (handle κ C (.inr (.outer (.step q))) s) s
      (K * ((encAuthGMWNetQ n q).length + 1) + q.bcKey.elim 0 fun key => Fstep (κ, key)))
    (hrecv : ∀ κ C i key s, ActBounded eS cost (handle κ C (.inr (.outer (.recv i key))) s) s
      (mult * recvGrowth g κ i key))
    (hbc : ∀ κ C q s, ActBounded eS cost (handle κ C (.inr (.sub 0 q)) s) s
      (mult * (2 * g (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q))))
    (hsub : ∀ κ C j q s, ActBounded eS cost (handle κ C (.inr (.sub j.succ q)) s) s
      (K * (((authGMWSubNetPort n j).query q).length + 1))) :
    ∃ c e : ℕ, ∀ κ C q s, ActBounded eS cost (handle κ C q s) s
      (c * (κ + ((authGMWBCRealNetPort n).query q).length + 1) ^ e) := by
  obtain ⟨c₁, e₁, h₁⟩ := exists_pow_bound_of_encProd_unary hF 4
  obtain ⟨c₂, e₂, h₂⟩ := exists_pow_bound_of_encProd_unary (polyBounded_recvGrowth (n := n) hg) 0
  obtain ⟨c₃, e₃, h₃⟩ := hg.exists_le
  let E := e₁ + e₂ + e₃ + 1
  let C₀ := c₁ + mult * c₂ + 2 * mult * c₃ + K
  refine ⟨C₀, E, fun κ C q s => ?_⟩
  generalize hm : ((authGMWBCRealNetPort n).query q).length = m
  have hpow {b : ℕ} (hb : b ≤ E) : (κ + m + 1) ^ b ≤ (κ + m + 1) ^ E :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hb
  have hX : κ + m + 1 ≤ (κ + m + 1) ^ E :=
    (pow_one (κ + m + 1)).symm.le.trans (hpow (b := 1) (by omega))
  have h₁' := Nat.mul_le_mul_left c₁ (hpow (b := e₁) (by omega))
  have h₂' := Nat.mul_le_mul_left (mult * c₂) (hpow (b := e₂) (by omega))
  have h₃' := Nat.mul_le_mul_left (2 * mult * c₃) (hpow (b := e₃) (by omega))
  have hK' : K * (m + 1) ≤ K * (κ + m + 1) ^ E := Nat.mul_le_mul_left K (by omega)
  have hsplit : C₀ * (κ + m + 1) ^ E =
      c₁ * (κ + m + 1) ^ E + mult * c₂ * (κ + m + 1) ^ E +
        2 * mult * c₃ * (κ + m + 1) ^ E + K * (κ + m + 1) ^ E := by
    dsimp only [C₀]
    ring
  rw [hsplit]
  rcases q with p | ((q | ⟨i, key⟩) | ⟨j, q⟩)
  · exact (hinl κ C p s).mono (Nat.zero_le _)
  · have hq := (length_outer_le_real (n := n) (.step q)).trans_eq hm
    have hl : (encAuthGMWBCNetQ n (.step q)).length = (encAuthGMWNetQ n q).length + 1 := rfl
    have hKq : K * ((encAuthGMWNetQ n q).length + 1) ≤ K * (m + 1) :=
      Nat.mul_le_mul_left K (by omega)
    refine (hstep κ C q s).mono ?_
    cases hkey : q.bcKey with
    | none =>
      rw [Option.elim_none]
      omega
    | some key =>
      have hk := h₁ κ key m ((length_authGMWNetQ_bcKey_le hkey).trans (by omega))
      rw [Option.elim_some]
      omega
  · have hq := (length_outer_le_real (n := n) (.recv i key)).trans_eq hm
    have hl : (encAuthGMWBCNetQ n (.recv i key)).length =
        (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n) (i, key)).length + 1 := rfl
    have hk := Nat.mul_le_mul_left mult (h₂ κ (i, key) m (by omega))
    rw [← Nat.mul_assoc] at hk
    dsimp only at hk
    exact (hrecv κ C i key s).mono (by omega)
  · have hq := (length_sub_le_real j q).trans_eq hm
    cases j using Fin.cases with
    | zero =>
      have hw : (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q).length ≤ m :=
        (by rcases q with _ | _ <;> exact Nat.le_succ _ : _ ≤ _).trans hq
      have hgw := (h₃ (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q)).trans
        (Nat.mul_le_mul_left c₃ (Nat.pow_le_pow_left (by omega : _ ≤ κ + m + 1) e₃))
      have hgm := Nat.mul_le_mul_left (2 * mult) hgw
      rw [← Nat.mul_assoc] at hgm
      refine (hbc κ C q s).mono ?_
      have : mult * (2 * g (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q)) =
          2 * mult * g (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q) := by ring
      omega
    | succ j' =>
      have hKq : K * (((authGMWSubNetPort n j').query q).length + 1) ≤ K * (m + 1) :=
        Nat.mul_le_mul_left K (Nat.add_le_add_right hq 1)
      exact (hsub κ C j' q s).mono (by omega)

/-! ### Request cost and bounds for `authGMWBCRelay` -/

private noncomputable abbrev relayCost (n : ℕ) [NeZero n] : ℕ ⊕ AuthGMWRealQ n → ℕ :=
  (WordInterface.net (authGMWRealNetPort n)).requestCost

private theorem isCostBounded_relayCall {q : AuthGMWCompNetQ n} {U : ℕ}
    (hq : ((authGMWCompNetPort n).query q).length + 2 ≤ U) :
    (relayCall q).IsCostBounded (relayCost n) U := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query
    (spec := probOracleSpec (RelaySpec n)) (cost := relayCost n) (Sum.inr (.inr q))).mono ?_)
  refine le_trans ?_ hq
  change (encSum (authGMWPartyPort n).query (authGMWCompNetPort n).query (.inr q)).length + 1 ≤ _
  enc_len

private theorem isCostBounded_outer {q : AuthGMWNetQ n} {U : ℕ}
    (hq : (encAuthGMWNetQ n q).length + 3 ≤ U) :
    (relayCall (.outer q)).IsCostBounded (relayCost n) U :=
  isCostBounded_relayCall ((congrArg (· + 2) (length_outer q)).le.trans hq)

private noncomputable def stepUnit (κ : ℕ) (key : AuthGMWBCKey n) : ℕ :=
  2 * (encAuthGMWBCKey n key).length +
    (encNat (mpGMWMulId κ key.wire (.pad 0))).length +
    (encNat (mpGMWMulId κ key.wire (.pad 1))).length +
    2 * tagLenBound n + 32

private theorem length_sub_add_le {K d : ℕ} (hK : 2 * tagLenBound n + 2 + d ≤ K)
    (j : Fin (pairCount n + 1)) (q : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)) :
    ((authGMWCompNetPort n).query (.sub j q)).length + d ≤
      K * (((authGMWSubNetPort n j).query q).length + 1) := by
  have hs := length_sub_le j q
  nlinarith

private theorem length_queryMul_le (e : Fin (pairCount n)) (mId : ℕ) :
    ((authGMWCompNetPort n).query (.sub e.succ (.inr (.queryMul mId)))).length ≤
      (encNat mId).length + 2 * tagLenBound n + 10 := by
  have hs := length_sub_le e.succ (.inr (.queryMul mId))
  have hbq : ((authGMWSubNetPort n e.succ).query (.inr (.queryMul mId))).length ≤
      (encNat mId).length + 8 := by
    change (encSum (authGMWPairPartyPort n).query encHComMulBackdoor
      (.inr (.queryMul _))).length ≤ _
    enc_len [encHComMulBackdoor_apply, encHComMulBackdoor_toSum]
  omega

private theorem isCostBounded_relayEstablish (κ : ℕ) (key : AuthGMWBCKey n) (v : PubState n) :
    (relayEstablish κ key v).IsCostBounded (relayCost n) (2 * stepUnit κ key) := by
  dsimp only [relayEstablish, stepUnit]
  cases v.get key with
  | some _ => exact .pure _ _
  | none =>
    split_ifs
    · cases key with
      | syncChallenge sk =>
        have hsk := (length_syncKey_le_bcKey sk).1
        have h1 := (length_sync_le sk false).1
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_outer (by omega))
      | syncResponse sk =>
        have hsk := (length_syncKey_le_bcKey sk).2
        have h1 := (length_sync_le sk ((v.syncChallenge.lookup sk).getD false)).1
        have h2 := (length_sync_le sk false).2
        exact ((isCostBounded_outer le_rfl).bind fun _ =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_outer le_rfl)).mono (by omega)
      | openReady i w r =>
        dsimp only
        rcases openProbe? i r with _ | ⟨e, _, rl⟩
        · exact .pure _ _
        · have h1 := length_startOpen_le_key i w r
          have hq := length_queryMul_le e (mpGMWMulId κ w (.pad rl))
          refine ((isCostBounded_outer le_rfl).bind fun _ =>
            (isCostBounded_relayCall le_rfl).bind_pure).mono ?_
          fin_cases rl <;>
            simp only [AuthGMWBCKey.wire, Fin.zero_eta, Fin.mk_one] at hq ⊢ <;> omega
    · exact .pure _ _

private theorem isCostBounded_syncPeers {C : Finset (Fin n)} {f : Fin n → AuthGMWNetQ n} {U : ℕ}
    (hf : ∀ j, (encAuthGMWNetQ n (f j)).length + 3 ≤ U) :
    (relaySyncPeers C f).IsCostBounded (relayCost n) (n * U) := by
  dsimp only [relaySyncPeers]
  refine (OracleComp.IsCostBounded.foldlM (k := U) (fun _ j => ?_) () (List.finRange n)).mono
    (by rw [List.length_finRange])
  split_ifs
  · exact (isCostBounded_outer (hf j)).bind_pure
  · exact .pure _ _

private theorem relayPrivate_bounds (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWBCRelayState n) :
    (∀ s' ∈ OracleComp.support (relayPrivate C q s), s' = s) ∧
    (relayPrivate C q s).IsCostBounded (relayCost n)
      ((n + 2) * (2 * (encAuthGMWNetQ n q).length + 2 * finLenBound n + 20)) := by
  set U := 2 * (encAuthGMWNetQ n q).length + 2 * finLenBound n + 20 with hU
  have hqU : (encAuthGMWNetQ n q).length + 3 ≤ U := by omega
  have hkeep2 {α β : Type} {p : ProbOracleComp (RelaySpec n) α}
      {k : α → ProbOracleComp (RelaySpec n) β} {s' : AuthGMWBCRelayState n}
      (hs' : s' ∈ OracleComp.support (p >>= fun a => k a >>= fun _ => pure s)) : s' = s :=
    eq_of_mem_support_bind_pure (bind_assoc p k (fun _ => pure s) ▸ hs')
  cases q with
  | syncVerify sk =>
    dsimp only [relayPrivate, privateRead?]
    split_ifs
    · exact ⟨fun _ hs' => OracleComp.eq_of_mem_supportWith_pure hs', .pure _ _⟩
    · cases (s.view sk.verifier).syncChallenge.lookup sk <;>
        cases (s.view sk.verifier).syncResponse.lookup sk
      case some.some _ z =>
        have hsk : (encAuthGMWSyncKey n sk).length ≤
            (encAuthGMWNetQ n (.syncVerify sk)).length := by
          rw [encNetQ_eq]
          enc_len [authGMWNetQEquiv, Equiv.coe_fn_mk]
        have hr := (length_sync_le sk z).2
        exact ⟨fun _ => hkeep2, ((isCostBounded_outer (U := U) (by omega)).bind fun _ =>
          (isCostBounded_outer hqU).bind_pure).mono (by nlinarith)⟩
      all_goals exact ⟨fun _ hs' => OracleComp.eq_of_mem_supportWith_pure hs', .pure _ _⟩
  | sendOpen sd w r =>
    dsimp only [relayPrivate, privateRead?]
    split_ifs
    · have hpeer (j : Fin n) : (encAuthGMWNetQ n (.startOpen j w r)).length + 3 ≤ U := by
        have hj := length_fin_le j
        rw [hU, encNetQ_eq, encNetQ_eq]
        enc_len [authGMWNetQEquiv, Equiv.coe_fn_mk]
      exact ⟨fun _ => hkeep2, ((isCostBounded_syncPeers hpeer).bind fun _ =>
        (isCostBounded_outer hqU).bind_pure).mono (by nlinarith)⟩
    · exact ⟨fun _ hs' => OracleComp.eq_of_mem_supportWith_pure hs', .pure _ _⟩
  | _ =>
    exact ⟨fun _ => eq_of_mem_support_bind_pure,
      (isCostBounded_outer hqU).bind_pure.mono (by nlinarith)⟩

omit [NeZero n] in
private theorem polyBounded_stepUnit :
    PolyBounded (fun x : ℕ × AuthGMWBCKey n => (encProd encUnary (encAuthGMWBCKey n) x).length)
      fun x => stepUnit x.1 x.2 := by
  have hk := (ComputableInPolyTime.snd encUnary (encAuthGMWBCKey n)).polyBounded_length
  have hw := computable_key_wire (ComputableInPolyTime.snd encUnary (encAuthGMWBCKey n))
  have hκ : ComputableInPolyTime (fun x : ℕ × AuthGMWBCKey n => x.1)
      (encProd encUnary (encAuthGMWBCKey n)) encUnary := by realize_ppt
  have hm0 := (computable_mid_pad hκ hw (.const (0 : Fin 2))).polyBounded_length
  have hm1 := (computable_mid_pad hκ hw (.const (1 : Fin 2))).polyBounded_length
  dsimp only [stepUnit]
  growth_poly [hk, hm0, hm1]

/-- For every fixed `n ≥ 1`, every activation of `authGMWBCRelay n cap` grows `encRelayState n eB`
and incurs `WordInterface.requestCost` at most `c * (κ + |q| + 1) ^ e`, uniformly over states. -/
theorem exists_relay_bounds {eB : MultiBCState n ↪ List Bool} (cap : ℕ → ℕ) {g : List Bool → ℕ}
    (hg : PolyBounded List.length g)
    (hIn : ∀ i x s, (eB (MultiBCState.onInput i x s).2).length ≤
      (eB s).length + g ((multiBCPartyPort n).query (i, x)))
    (hBack : ∀ bq s, (eB (MultiBCState.onBackdoor bq s).2).length ≤
      (eB s).length + g ((multiBCBackPort n).query bq)) :
    ∃ c e : ℕ, ∀ (κ : ℕ) (C : Finset (Fin n)) (q : AuthGMWBCRealQ n)
      (s : AuthGMWBCRelayState n),
      (∀ y ∈ OracleComp.support (((authGMWBCRelay n cap κ C).handle q).run s),
        (encRelayState n eB y.2).length ≤ (encRelayState n eB s).length +
          c * (κ + ((authGMWBCRealNetPort n).query q).length + 1) ^ e) ∧
      OracleComp.IsCostBounded (WordInterface.net (authGMWRealNetPort n)).requestCost
        (((authGMWBCRelay n cap κ C).handle q).run s)
        (c * (κ + ((authGMWBCRealNetPort n).query q).length + 1) ^ e) := by
  let K := (n + 2) * (2 * finLenBound n + 20) + 2 * tagLenBound n + 8
  refine assemble_poly_bound (eS := encRelayState n eB) (cost := relayCost n)
    (handle := fun κ C q s => ((authGMWBCRelay n cap κ C).handle q).run s)
    hg (((PolyBounded.const 2).mul polyBounded_stepUnit).add (polyBounded_emitGrowth hg))
    1 K (fun _ _ _ _ => actBounded_pure _ le_rfl) ?_
    (fun κ C i key s => actBounded_outer_pure (by
      rw [one_mul]
      split_ifs <;> first | exact length_receive_le hIn κ (cap κ) i key s |
        exact Nat.le_add_right _ _))
    (fun _ C q s => actBounded_pure _ ((length_relayBroadcast_le hIn hBack C q s).trans_eq
      (congrArg _ (Nat.one_mul _).symm)))
    (fun _ _ j q _ => actBounded_map_keep (isCostBounded_relayCall
      (length_sub_add_le (by omega) j q)))
  intro κ C q s
  dsimp only [authGMWBCRelay, StateT.run, relayOuter]
  cases hq : q.bcKey with
  | none =>
    obtain ⟨hkeep, hcost⟩ := relayPrivate_bounds C q s
    have h1 : 2 * (encAuthGMWNetQ n q).length + 2 * finLenBound n + 20 ≤
        (2 * finLenBound n + 20) * ((encAuthGMWNetQ n q).length + 1) := by nlinarith
    have hle := (Nat.mul_le_mul_left (n + 2) h1).trans
      ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ (by omega : _ ≤ K)))
    exact actBounded_of_outer (fun s' hs' => (hkeep s' hs').symm ▸ Nat.le_add_right _ _)
      (hcost.mono (hle.trans (Nat.le_add_right _ _)))
  | some key =>
    dsimp only [Option.elim_some]
    split_ifs
    · exact actBounded_outer_opt (fun b => (length_emit_le hIn κ (cap κ) key b s).trans
          (Nat.add_le_add_left (by omega) _))
        ((isCostBounded_relayEstablish κ key _).mono (by omega))
    · exact actBounded_outer_pure (Nat.le_add_right _ _)

/-! ### Request cost and bounds for `relayOne` (`n = 1`) -/

private noncomputable abbrev relay1Cost : ℕ ⊕ PeekQ → ℕ :=
  (WordInterface.net peekNetPort).requestCost

private theorem isCostBounded_relay1SimCall {q : AuthGMWCompNetQ 1} {U : ℕ}
    (hq : ((authGMWCompNetPort 1).query q).length + 3 ≤ U) :
    (relay1SimCall q).IsCostBounded relay1Cost U := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query
    (spec := probOracleSpec Relay1Spec) (cost := relay1Cost) (Sum.inr (.inr (.inr q)))).mono ?_)
  refine le_trans ?_ hq
  change (encSum (authGMWIdealNetPort 1).query
    (encSum (authGMWPartyPort 1).query (authGMWCompNetPort 1).query)
    (.inr (.inr q))).length + 1 ≤ _
  enc_len

private theorem isCostBounded_relay1BackCall {q : AuthGMWBackQ 1} {U : ℕ}
    (hq : ((authGMWBackPort 1).query q).length + 3 ≤ U) :
    (relay1BackCall q).IsCostBounded relay1Cost U := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query
    (spec := probOracleSpec Relay1Spec) (cost := relay1Cost) (Sum.inr (.inl (.inr q)))).mono ?_)
  refine le_trans ?_ hq
  change (encSum (encSum (authGMWPartyPort 1).query (authGMWBackPort 1).query)
    (authGMWRealNetPort 1).query (.inl (.inr q))).length + 1 ≤ _
  enc_len

private theorem isCostBounded_relay1OpenReady (i : Fin 1) (w : ℕ) (r : Fin 1) (s : Relay1State) :
    (relay1OpenReady w s).IsCostBounded relay1Cost
      (((authGMWBackPort 1).query (.queryWire w (.gate (.const false)))).length +
        ((authGMWBackPort 1).query (.queryOpen w 0)).length +
        (encAuthGMWBCKey 1 (.openReady i w r)).length + 32) := by
  dsimp only [relay1OpenReady]
  cases (s.base.view 0).get (.openReady 0 w 0) with
  | some _ => exact .pure _ _
  | none =>
    have hso : ((authGMWCompNetPort 1).query (.outer (.startOpen 0 w 0))).length + 3 ≤
        (encAuthGMWBCKey 1 (.openReady i w r)).length + 16 := by
      rw [length_outer, Subsingleton.elim i 0, Subsingleton.elim r 0]
      have := length_startOpen_le_key (0 : Fin 1) w 0
      omega
    exact ((isCostBounded_relay1BackCall le_rfl).bind fun _ =>
      (isCostBounded_relay1BackCall le_rfl).bind fun _ =>
        (isCostBounded_relay1SimCall hso).bind_pure).mono (by omega)

/-- Every activation of `relayOne cap` grows `encRelay1State eB` and incurs
`WordInterface.requestCost` over `peekNetPort` at most `c * (κ + |q| + 1) ^ e`, uniformly over all
states. -/
theorem exists_relayOne_bounds {eB : MultiBCState 1 ↪ List Bool} (cap : ℕ → ℕ) {g : List Bool → ℕ}
    (hg : PolyBounded List.length g)
    (hIn : ∀ i x s, (eB (MultiBCState.onInput i x s).2).length ≤
      (eB s).length + g ((multiBCPartyPort 1).query (i, x)))
    (hBack : ∀ bq s, (eB (MultiBCState.onBackdoor bq s).2).length ≤
      (eB s).length + g ((multiBCBackPort 1).query bq)) :
    ∃ c e : ℕ, ∀ (κ : ℕ) (C : Finset (Fin 1)) (q : AuthGMWBCRealQ 1) (s : Relay1State),
      (∀ y ∈ OracleComp.support (((relayOne cap κ C).handle q).run s),
        (encRelay1State eB y.2).length ≤ (encRelay1State eB s).length +
          c * (κ + ((authGMWBCRealNetPort 1).query q).length + 1) ^ e) ∧
      OracleComp.IsCostBounded (WordInterface.net peekNetPort).requestCost
        (((relayOne cap κ C).handle q).run s)
        (c * (κ + ((authGMWBCRealNetPort 1).query q).length + 1) ^ e) := by
  let Fstep : ℕ × AuthGMWBCKey 1 → ℕ := fun x =>
    2 * emitGrowth g x.1 x.2 +
      ((authGMWBackPort 1).query (.queryWire x.2.wire (.gate (.const false)))).length +
      ((authGMWBackPort 1).query (.queryOpen x.2.wire 0)).length +
      (encAuthGMWBCKey 1 x.2).length + 32
  have hF : PolyBounded (fun x => (encProd encUnary (encAuthGMWBCKey 1) x).length) Fstep := by
    have hk := (ComputableInPolyTime.snd encUnary (encAuthGMWBCKey 1)).polyBounded_length
    have hw := computable_key_wire (ComputableInPolyTime.snd encUnary (encAuthGMWBCKey 1))
    have hqw := (computable_authGMWBackQ_queryWire (n := 1) hw
      (.const (AuthGMWWireOp.gate (.const false) : AuthGMWWireOp 1))).polyBounded_length
    have hqo := (computable_authGMWBackQ_queryOpen (n := 1) hw
      (.const (0 : Fin 1))).polyBounded_length
    have hem := polyBounded_emitGrowth (n := 1) hg
    dsimp only [Fstep]
    growth_poly [hk, hqw, hqo, hem]
  let K := 2 * tagLenBound 1 + 8
  refine assemble_poly_bound (n := 1) (eS := encRelay1State eB) (cost := relay1Cost)
    (handle := fun κ C q s => ((relayOne cap κ C).handle q).run s)
    hg hF 2 K (fun _ _ _ _ => actBounded_pure _ le_rfl) ?_ ?_ ?_ ?_
  · intro κ C q s
    dsimp only [relayOne, StateT.run, relay1Outer]
    cases hq : q.bcKey with
    | none =>
      cases privateRead? q with
      | some _ => exact actBounded_outer_pure (Nat.le_add_right _ _)
      | none =>
        refine actBounded_of_outer (fun _ hs' => ?_) (isCostBounded_relay1SimCall ?_).bind_pure
        · rw [eq_of_mem_support_bind_pure hs', length_state1, length_state1]
          exact Nat.le_add_right _ _
        · rw [length_outer]
          dsimp only [Option.elim_none, K]
          nlinarith
    | some key =>
      dsimp only [Option.elim_some, Fstep]
      split_ifs
      · cases key with
        | syncChallenge _ | syncResponse _ => exact actBounded_outer_pure (Nat.le_add_right _ _)
        | openReady i w r =>
          dsimp only [AuthGMWBCKey.wire]
          rw [show (fun o : Option Bool => { s with base := (o.elim s.base fun b =>
                emit κ (cap κ) (.openReady i w r) b s.base) }) =
              fun o => o.elim s fun b =>
                ⟨emit κ (cap κ) (.openReady i w r) b s.base, s.zeroInit⟩ from
            funext fun o => by cases o <;> rfl]
          exact actBounded_outer_opt
            (fun b => (length_state1_upd (length_emit_le hIn κ (cap κ) _ b s.base)).trans
              (Nat.add_le_add_left (by omega) _))
            ((isCostBounded_relay1OpenReady i w r s).mono (by omega))
      · exact actBounded_outer_pure (Nat.le_add_right _ _)
  · intro κ C i key s
    refine actBounded_outer_pure ?_
    split_ifs
    · exact length_state1_upd (length_receive_le hIn κ (cap κ) i key s.base)
    · exact Nat.le_add_right _ _
  · intro _ C q s
    exact actBounded_pure _ (length_state1_upd (length_relayBroadcast_le hIn hBack C q s.base))
  · intro _ _ j q s
    exact actBounded_map_keep (isCostBounded_relay1SimCall (length_sub_add_le (by omega) j q))

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
