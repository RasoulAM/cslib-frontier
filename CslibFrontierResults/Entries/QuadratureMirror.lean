/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.QuadratureMirror

/-!
# Quadrature mirror filter banks
-/

register_result "quadrature-mirror-reconstruction" where
  title := "Quadrature mirror alias cancellation, exact reconstruction and shared filters"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Multirate filter banks with quadrature mirror filters",
      locator := "§4.7.6, (4.113a–c)–(4.115), (4.116a), (4.117a–d), Figs. 4.45–46, pp. 203–204" }
  ]
  theorems := [
    Cslib.DiscreteTime.dtft_qmf,
    Cslib.DiscreteTime.qmf_delay_iff,
    Cslib.DiscreteTime.qmf_odd,
    Cslib.DiscreteTime.qmf_pair,
    Cslib.DiscreteTime.qmf_analysis,
    Cslib.DiscreteTime.qmf_synthesis
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent qmf_fresh verified the statements and diagrams at \
    3772f1d161 against the third edition MIT OCW PDF. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25418#issuecomment-8271412166"
  scope := "Absolute summability of the prototype and input for the spectral formula. \
    The reconstruction criterion is necessary and sufficient on this class. Delays are \
    integral and necessarily odd. Two taps on opposite phases with product 1/4 suffice \
    for arbitrary bilateral inputs. Sharing requires summability of the displayed branch series, \
    automatic for FIR filters."
