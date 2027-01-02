# Roadmap for numerical linear algebra

Part of the [roadmap](../ROADMAP.md), following Golub and Van Loan's [*Matrix Computations*, fourth edition](../manual/sources/matrix-computations.md#golubvanloan2013).
The goal is to formalize the principal algorithms and their guarantees across all twelve chapters.
Section numbers identify the source material, while the order below follows proof dependencies.
The proposed milestones select representative results and do not cover every exercise or implementation variant.

## First milestone — a triangular solve (§§1.1, 2.7, 3.1)

- **Exact result completed.** [Row-oriented forward substitution](../CslibFrontier/Algorithms/LinearAlgebra/ForwardSubstitution.lean) implements Algorithm 3.1.1 over fields with decidable equality.
  For lower triangular matrices, `forwardSubstituteRows_spec` proves that the overwritten prefix solves the leading system and the suffix retains the original right-hand side.
  `forwardSubstitute_spec` gives uniqueness on success and singularity on failure. Examples cover dimensions zero through two and rejection of a zero pivot before division.
- **Work and storage.** The functional and row-major loops issue arithmetic queries. With first-product initialization, `forwardSubstituteCounted_cost` and `forwardSubstituteArray_cost` give `n(n−1)/2` multiplications, as many additions and subtractions combined, and `n` divisions.
  `forwardSubstituteArray_eq` proves the row-major array loop agrees with the exact solver on every prefix. Fixed lengths and bounded indices certify accesses. Physical buffer reuse remains open.
- **Rounding.** Fix the evaluation order, unit roundoff `u`, representable inputs and range assumptions for every intermediate.
  Derive a finite componentwise bound on `F` such that the computed solution satisfies `(L + F)x̂ = b`, preserving structural zeros.
  Recover the leading term `nu |L|` in (3.1.1) with an explicit remainder and smallness condition.
- **Machine implementation.** Give the scalar format, rounding rule, memory layout and word-size constraints, then prove that the encoded program realizes the rounded loop.
  Charge indexing, loads, stores and scalar arithmetic in the Word RAM model and derive a runtime bound separately from the flop count.

## Shared results and direct solvers

- **Kernels (§§1.1–1.6).** Generalize the dot product to matrix-vector products, rank-one updates and blocked multiplication.
  Prove equivalence over exact scalars and give separate rounding bounds for each accumulation order.
  For structured, parallel and cache-aware variants, specify the layout and cost model before bounding work, communication or memory transfers.
- **Dot-product roundoff completed in the relative-error model (§2.7.6).** [The recurrence](../CslibFrontier/Algorithms/LinearAlgebra/DotProductError.lean) satisfies (2.7.11) for `n u ≤ 0.01`. Establish local bounds and range checks separately for each concrete format.
- **Sensitivity (§§2.1–2.6).** Connect matrix norms, singular values and subspace distances to perturbation bounds.
  Use a residual and a condition estimate to bound forward error for a nonsingular solve, with an ill-conditioned example showing why residual size alone is insufficient.
- **Exact unpivoted LU (§§3.2.5, 3.2.8).** [Packed elimination](../CslibFrontier/Algorithms/LinearAlgebra/PackedLU.lean) verifies the leading-minor criterion, reconstruction and determinant, with uniqueness even for a zero final pivot. Refine the functional updates to shared storage before charging the stated cubic work.
- **Dense systems (§§3.1–3.6).** Add back substitution and use both triangular solves after pivoted LU.
  Prove the permutation and factorization invariant, characterize pivot failure, and carry growth factors into roundoff bounds before analyzing iterative refinement and parallel LU.
- **Structured systems (§§4.1–4.8).** Start with Cholesky on symmetric positive definite inputs and prove positivity of successive pivots in exact arithmetic.
  Extend to indefinite and banded systems, block tridiagonal elimination and specialized Vandermonde, Toeplitz, circulant and Poisson solvers with structure-dependent costs.
- **Orthogonal transformations (§§5.1–5.4).** Prove that Householder reflectors and Givens rotations eliminate the requested entries while preserving norms, including the zero-vector case.
  Compose them into QR and use back substitution to prove that the full-column-rank least-squares solver returns the unique minimizer.

## Spectral methods and least squares

- **Dense eigenproblems (§§7.1–7.9, 8.1–8.5, 8.7).** Reuse orthogonal transformations for Hessenberg and symmetric tridiagonal reduction.
  Prove similarity and residual bounds for QR steps, then convergence under explicit shift, separation and starting-vector hypotheses where applicable.
  Treat generalized pencils, structured eigenproblems and pseudospectral sensitivity separately.
- **Singular values (§§2.4–2.5, 8.6).** Connect the mathematical SVD to a bidiagonal reduction and a solver for the bidiagonal problem.
  Prove reconstruction and orthogonality guarantees for rectangular matrices, allowing zero and repeated singular values.
- **General least squares (§§5.5–5.6, 6.1–6.5).** Use the SVD to characterize minimum-norm solutions and distinguish exact rank from a numerical cutoff.
  Extend the optimality proofs to weighted, regularized, constrained and total least squares under their respective existence conditions, then analyze subspace estimates and factor updates.
- **Matrix functions (§§9.1–9.4).** Connect polynomial and rational approximations to matrix functions, starting with an error bound for the exponential computed by scaling and squaring.
  Make spectral domain and branch choices explicit for the sign, square root and logarithm.

## Sparse and structured computation

- **Sparse eigenproblems (§§10.1–10.6).** From matrix-vector products and orthogonalization, prove the Lanczos and Arnoldi projection identities up to breakdown.
  Use them for Ritz residuals, quadrature, partial SVD and restarted methods, tracking loss of orthogonality in finite precision.
- **Large systems (§§11.1–11.6).** Relate sparse storage to elimination fill and stationary iteration costs.
  For conjugate gradients on symmetric positive definite systems, prove energy-norm minimization and a condition-number convergence bound before extending to preconditioning, nonsymmetric Krylov methods and multigrid.
  Bound the gap between recursive and true residuals before certifying a rounded stopping test.
- **Structure and tensors (§§12.1–12.5).** Prove displacement and structured-rank identities and exploit them in linear solvers.
  Fix the index order for Kronecker products and tensor unfoldings, prove contraction algorithms agree with indexed sums, and derive approximation bounds for truncated tensor decompositions under the stated rank assumptions.

## Coverage by dependency

This initial inventory classifies individual results, not whole chapters.
“Missing” means no matching implementation was identified in the initial search.
The mathematical prerequisites can be used independently of the algorithm that consumes them.

| Chapter | Existing result or prerequisite | Open computational result |
| --- | --- | --- |
| 1 | Partial. `WordRAM.Freivalds` includes a modular matrix-vector kernel with a step bound. | Connect dense and sparse arithmetic schedules to their respective layouts and transfer costs. |
| 2 | Formalized prerequisites include Mathlib’s `Matrix.Normed` and `InnerProductSpace.SingularValues` modules. Frontier adds `SingularValueWeyl`, `EuclideanOpNorm` and `PolarDecomposition` in `Foundations/LinearAlgebra/Matrix`. | Derive finite error bounds for each reduction order used by Chapter 1. |
| 3 | Partial. `Cslib.LinearAlgebra.backSubstitute` solves the upper system recursively. The Word RAM implementation treats a finite field. [Row-oriented forward substitution](https://github.com/cslib-community/cslib-frontier/issues/25274) is verified in exact arithmetic. | Bound peak storage and prove the rounded guarantee. Use both orientations in LU. |
| 4 | Partial. `Foundations/LinearAlgebra/Matrix/LDL` gives exact symmetric factorization. `LDLCert.map_eq_of_eq` provides a unit lower factor. `Cslib.LinearAlgebra.isLUOf` checks sparse factors. | Solve from certified factors, then prove the corresponding factorization routines and costs. |
| 5 | Mathlib’s orthogonal reflections are a prerequisite. | Construct stable reflector parameters and apply the triangular solver to QR. |
| 7 | Mathlib’s Rayleigh quotient is a prerequisite. | Use Chapter 5 transformations in Hessenberg reduction and shifted QR. |
| 8 | Mathlib’s Hermitian spectral theorem is formalized. | Certify computed eigenpairs and singular triplets by residuals. |
| 6 | Chapter 8 singular values and Chapter 5 QR are prerequisites. | Derive rank-sensitive least-squares guarantees with explicit cutoffs. |
| 9 | Mathlib’s matrix exponential is a prerequisite. | Certify the approximation and repeated squaring errors separately. |
| 10 | Partial overlap with finite-field `KrylovWiedemann` on repeated matrix-vector products. | Establish real orthogonal recurrences and handle breakdown. |
| 11 | Partial. `ofSparse_sparseMul` relates sparse multiplication to the dense specification. | Combine sparse kernels with energy estimates for conjugate gradients. |
| 12 | Partial. `KroneckerRank` and `KroneckerNorm` supply rank and norm results. | Verify structured application without materializing the full product. |

Hardware-specific benchmark observations without a mathematical or operational model are outside scope.

## Triangular systems beyond the first milestone

- **Variants (§§3.1.2–3, pp. 107–108).** Compare Algorithm 3.1.2 with the existing upper solve.
  Prove the column updates in Algorithms 3.1.3–4 preserve a residual on the unsolved rows.
- **Blocking (§§3.1.4–5, pp. 108–109).** Refine (3.1.3) to (3.1.4) for multiple right-hand sides.
  Handle a short final block (P3.1.3) before specializing the level-3 fraction to equal widths.
- **Rectangular systems (§3.1.6, pp. 109–110).** With an invertible leading square block, characterize consistency by the remaining rows in the tall case and parameterize the free tail in the wide case.
- **Triangular algebra (§3.1.7 and problems, p. 110).** Reuse Mathlib block triangular products for P3.1.4.
  Construct a nonzero kernel vector when only the last pivot vanishes (P3.1.1).
  For P3.1.2 derive the finite inverse series and evaluate its Frobenius norm for the specified strictly lower matrix.
- **Products (p. 110).** Maintain intermediate tail products to solve a nonsingular shifted product of two upper triangular factors in quadratic work (P3.1.5), then extend to p factors in O(p n²) work (P3.1.6).
  For P3.1.7 solve LXK = B by left and right solves with nonsingular factors.
  State the extra hypothesis explicitly since L = 0 and B ≠ 0 preclude an unconditional solver.

## Completion criteria for each direction

Use Mathlib matrices, Euclidean spaces and singular values as the mathematical specifications.
Check the existing [field elimination](../CslibFrontier/Algorithms/LinearAlgebra/FieldElimination.lean), [Hermitian certificates](../CslibFrontier/Algorithms/LinearAlgebra/HermitianLDL.lean) and [matrix multiplication](../CslibFrontier/Algorithms/MatrixMultiplication/) APIs before adding definitions.
Keep general mathematical lemmas suitable for Mathlib and place algorithm implementations and cost proofs with their CSLib clients.

For each result, record the exact source locator, hypotheses, output relation, exceptional cases and quantitative guarantee.
Prove the guarantee for the actual algorithm, including its encoding and resource bounds, and exhibit both a successful input and a boundary case.
For iterative solvers distinguish exact termination, convergence in the limit and the cost of attaining a specified tolerance.
