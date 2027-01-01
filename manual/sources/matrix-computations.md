<a id="golubvanloan2013"></a>
## golubvanloan2013

Gene H. Golub and Charles F. Van Loan.
*Matrix Computations*, fourth edition, Johns Hopkins University Press, 2013 (bibliography key `GolubVanLoan2013`).
The [PDF](https://www.ee.iitb.ac.in/~belur/uplod/golub-van-loan-matrix-computations-2012-edition-4th.pdf) gives 2013 on the copyright page and July 2012 in the preface.
The [roadmap](../../roadmap/matrix-computations.md) follows the printed section numbers.
In §3.1.1, Algorithm 3.1.1 overwrites the right-hand side and assumes a nonsingular lower triangular matrix.
Equation (3.1.1) gives a first-order componentwise backward error bound and refers to Higham for its proof.

On printed p. 106 (PDF page 130), the authors state “this algorithm overwrites b with the solution to Lx = b. L is assumed to be nonsingular.”
The inputs are real.
Row one uses only division.
Each subsequent row takes a dot product against the solved prefix, subtracts it once and divides by the diagonal.
The text counts n² flops without fixing the association of the dot product.
For a prefix of length k > 0, initializing with the first product charges k multiplications and k − 1 additions.
Table 1.1.2 on printed p. 12 lists 2k flops for a dot product.
First-product initialization instead gives 2k − 1.
Under the definition in §1.1.15, the row subtraction adds one flop and the diagonal division adds another.
The arithmetic query model extends ArithQuery with a single division query.
Both implementations require only zero and decidable equality to build their queries.
FreeM.cost counts queries independently of oracle answers on every prefix with nonzero pivots.
The row-major refinement verifies bounded accesses without asserting physical buffer reuse or machine runtime.
An empty solve, a zero-pivot failure result and generalization to exact fields are extensions.
Neither the exact recurrence nor the count establishes the rounded guarantee.

Section 2.7.6, printed pp. 98–99, gives the standard dot product (2.7.8) and its relative-error recurrence (2.7.9).
The authors use “the convention that ε₁ = 0” because the first product is stored directly.
Lemma 2.7.1 on p. 99 bounds the deviation of a product of n perturbed unit factors by 1.01 n u for n u ≤ 0.01.
Equation (2.7.11) applies this to the sum of absolute products.
The Lean proof uses Mathlib’s exponential bound and its quadratic remainder.

Section 3.2.5, printed p. 114, Theorem 3.2.1 assumes nonsingularity of the leading blocks of sizes 1 through n−1.
It adds nonsingularity of the full matrix for uniqueness and the determinant conclusion.
Section 3.2.8, printed p. 116, Algorithm 3.2.1 divides the entries strictly below the pivot and updates the trailing matrix by an outer product.
The packed output stores the strict lower multipliers and the upper factor with its diagonal.
The last pivot may vanish because its column has no entries left to divide.
The exact field extension checks intermediate pivots and extends uniqueness and the determinant formula to a singular final pivot.
