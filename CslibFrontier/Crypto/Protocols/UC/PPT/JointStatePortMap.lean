/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.JointStatePorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared port map for fixed-session joint-state UC relabelling

Original library infrastructure (no cited result) supplying the reply-preserving
`WordInterface.PortMap` from the homogeneous `Fin m`-session `hetMultiPartyInterface` to
`WordInterface.net (jointSubPartyPort m n subIn)` and its `WordInterface.PortMap.adapt` equation,
shared by static and adaptive `toJoint` strict-PPT and reply-bound lifts (`m, n ≥ 1`, pull-only
word-port UC model; no ITM UC equivalence is claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.toJointPortMap`.

## Main results

* `Cslib.Crypto.Protocols.UC.adapt_toJointPortMap`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

variable {m n : ℕ} [NeZero m] [NeZero n] {SubIn SubOut : Type}

/-- Port map transporting a fixed-`m` multi-session party interface to `jointSubPartyPort`. -/
@[expose] noncomputable def toJointPortMap (subIn : WordPort SubIn SubOut) : WordInterface.PortMap
    (hetMultiPartyInterface (m := m) fun _ : Fin m => WordPort.party (n := n) subIn)
    (WordInterface.net (jointSubPartyPort m n subIn)) where
  queryMap c := (c.party, ⟨c.session, c.input⟩)
  replyBack _ r := r
  channelMap _ := ()
  wordMap j w := delimit (undelimit w) ++ (delimit (encFinEnum (Fin m) j) ++ dropDelimited w)
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request c := by
    simp only [hetMultiPartyInterface, jointSubPartyPort, WordPort.party, subSessionInputPort,
      encSubSessionInput, WordInterface.net, encProd_apply, undelimit_delimit_append,
      dropDelimited_delimit_append]
    rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by
    have _ : ComputableInPolyTime (encFinEnum (Fin m)) (encFinite (Fin m)) encBits := .of_finite _
    realize_ppt
  replyMap_poly := .snd (encFinite (Fin m)) encBits

/-- Adapting a `multiPartySpec` program along `toJointPortMap` rewrites each sub-session call `c`
to `(c.party, ⟨c.session, c.input⟩)` without altering replies. -/
theorem adapt_toJointPortMap {α : Type} (subIn : WordPort SubIn SubOut)
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    (toJointPortMap (m := m) (n := n) subIn).adapt prog = OracleComp.interpret
      (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec (partySpec n
        (SubSessionInput (Fin m) SubIn) SubOut)) (.inl k)) fun c => ProbOracleComp.query (spec :=
        partySpec n (SubSessionInput (Fin m) SubIn) SubOut) (c.party, ⟨c.session, c.input⟩))
      prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => id_map _)

end Cslib.Crypto.Protocols.UC
