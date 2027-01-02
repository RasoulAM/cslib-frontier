/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.TopDown.Correlation.Density
public import CslibFrontier.Computability.Communication.TopDown.Correlation.Parity

/-!
# Purely top-down average-case correlation bounds for round protocols

This barrel re-exports the two modules of the purely top-down average-case correlation development
for `KWRoundProtocol`s [Korten2026]:

* `CslibFrontier.Computability.Communication.TopDown.Correlation.Density`: constant-error
  near-agreement hardness for parity (`RoundProtocol.agreement_parity_lt_of_triangular`,
  `RoundProtocol.abs_agreement_parity_sub_half_lt_of_triangular`) and middle-layer error-tolerant
  hardness for strict majority and majority
  (`RoundProtocol.not_agree_middleLayers_strictMajority_of_triangular`,
  `RoundProtocol.agreement_strictMajority_lt_of_triangular`,
  `RoundProtocol.agreement_majority_lt_of_triangular`).
* `CslibFrontier.Computability.Communication.TopDown.Correlation.Parity`: protocol restriction
  and strict-majority combinators (`RoundProtocol.restrictBlock`, `RoundProtocol.restrictSuffix`,
  `RoundProtocol.strictMajorityProtocol`), Impagliazzo's hard-core lemma [Impagliazzo1995]
  (`exists_hardCoreMeasure_kwRoundProtocol`), and inverse-polynomial Yao XOR correlation decay
  [Yao1982] for parity (`RoundProtocol.abs_agreement_parity_sub_half_le`).

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/
