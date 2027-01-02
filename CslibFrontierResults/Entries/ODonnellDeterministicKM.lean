/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.DeterministicLearning

/-!
# Collected results: deterministic Kushilevitz–Mansour query learning
-/

register_result "odonnell-deterministic-km-spectral-norm" where
  title := "Deterministic poly(n, L, 1/ε) query learning of bounded spectral 1-norm functions"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 6.42",
      locator := "arXiv:2105.10386v1, §6.4, printed p. 158" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.detKMTriples_polyTime,
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_detKMCode,
    Cslib.MachineLearning.UniformLearning.detKMCode_learns_spectralNorm
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.detKMCode_learns_decisionTree
  ]
  scope := "Derandomizes the polynomial-time Kushilevitz–Mansour circuit learner by supplying \
    detKMTriples n s r = A × A × A from the uniform polynomial-time AGHP small-bias sample space \
    A = poweringMasks n ((2 s + s^2) (kmPrecision s r + 1)) to querySpectrumFrom and compileVotes. \
    Certifies uniform deterministic MultiTapeTM polynomial time for triple generation \
    (detKMTriples_polyTime), uniform polynomial oracle runtime (isOraclePPTOn_detKMCode; input \
    length O(n + L + 1/ε) at s = ⌈L⌉₊, r = ⌈1/ε⌉₊) for the zero-coin deterministic oracle program \
    detKMCode, and pure-output uniform error at most ε for every f : BooleanFunction n with \
    ‖f̂‖₁ ≤ L (detKMCode_learns_spectralNorm), including decision trees of size at most s \
    (detKMCode_learns_decisionTree)."

register_result "odonnell-deterministic-km-sparse" where
  title := "Deterministic exact query learning of Fourier-sparse functions"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 6.43",
      locator := "arXiv:2105.10386v1, §6.4, printed p. 159" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.detKMCode_learns_sparse
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.detKMCode_learns_depth,
    Cslib.MachineLearning.UniformLearning.detKMCode_learns_junta
  ]
  scope := "Specializes detKMCode n s 0 to r = 0 (kmPrecision s 0 = 8 s^2) using ‖f̂‖₁ ≤ \
    √sparsity(f̂) ≤ s and Fourier granularity. Certifies uniform polynomial oracle runtime in \
    unary (n, s) for the zero-coin deterministic oracle program (isOraclePPTOn_detKMCode; hence \
    poly(n, 2^k) for s = 2^{O(k)}) and pure-output exact recovery (0 error) for every \
    f : BooleanFunction n with Fourier sparsity at most s (detKMCode_learns_sparse), including \
    depth-k decision trees (detKMCode_learns_depth) and k-juntas (detKMCode_learns_junta) at \
    s = (2^k)^2."
