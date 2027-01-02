/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.MultiSessionPorts
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts

/-!
# Canonical binary word ports for fixed-session joint-state UC

Original library infrastructure (no cited definition) providing the canonical `WordPort`
abbreviations for fixed-`m`-session, fixed-`n`-party joint-state UC interfaces in this library's
pull-only word-port UC model (no ITM UC equivalence is claimed), without importing strict-PPT
composition.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jointSubPartyPort`, `Cslib.Crypto.Protocols.UC.jointSubBackPort`,
  `Cslib.Crypto.Protocols.UC.jointHybridNetPort`, `Cslib.Crypto.Protocols.UC.jointMultiNetPort`,
  `Cslib.Crypto.Protocols.UC.jointRealNetPort`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

variable {NetQ NetR SubIn SubOut BackQ BackR NQ NR : Type}

/-- Canonical party port for `F.multiSession (Fin m)` and `F.multiSessionProtocol (Fin m)`. -/
abbrev jointSubPartyPort (m n : ℕ) [NeZero m] [NeZero n] (subIn : WordPort SubIn SubOut) :
    WordPort (Fin n × SubSessionInput (Fin m) SubIn) (Option SubOut) :=
  WordPort.party (n := n) (subSessionInputPort (WordPort.finDecoder m) subIn)

/-- Canonical backdoor port for `F.multiSession (Fin m)` and `F.multiSessionProtocol (Fin m)`. -/
abbrev jointSubBackPort (m : ℕ) [NeZero m] (back : WordPort BackQ BackR) :
    WordPort (SubSessionBackdoor (Fin m) BackQ) BackR :=
  subSessionBackdoorPort (WordPort.finDecoder m) back

/-- Canonical unrouted network port for `compose ρ.toJoint (F.multiSession (Fin m)).toProtocol`. -/
abbrev jointHybridNetPort (m n : ℕ) [NeZero m] [NeZero n] (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR) : WordPort (NetQ ⊕ RoutedNetQ n
      (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) :=
  WordPort.sum raw (WordPort.sum (jointSubPartyPort m n subIn) (jointSubBackPort m back))

/-- Canonical unrouted network port for `composeMulti ρ F.toProtocol` (matching reply encoding). -/
abbrev jointMultiNetPort (m n : ℕ) [NeZero n] (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR) : WordPort
      (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ)) (NetR ⊕ RoutedNetR SubOut BackR) :=
  WordPort.multiNet m raw (WordPort.sum (WordPort.party (n := n) subIn) back)

/-- Canonical unrouted network port for `compose ρ.toJoint ρHat`. -/
abbrev jointRealNetPort (m n : ℕ) [NeZero m] [NeZero n] (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut) (subNet : WordPort NQ NR) : WordPort
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (NetR ⊕ RoutedNetR SubOut NR) :=
  WordPort.sum raw (WordPort.sum (jointSubPartyPort m n subIn) subNet)

end Cslib.Crypto.Protocols.UC
