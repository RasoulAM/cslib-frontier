# Roth (2006), Example 4.7

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 4 notes, printed pp. 145–146.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.005).

| Item · page | Status | Lean route |
|---|---|---|
| 4.7 · 145–146 | Covered | `gallagerExponent_qarySymmetric_le_uniform` proves uniform input optimal. `gallagerRateExponent_qarySymmetric_eq_linear` and `gallagerRateExponent_qarySymmetric_of_critical_le` give both rate branches in nats, including the closed crossover endpoints for each branch. `gallagerRateExponent_qarySymmetric_of_le_critical` and `gallagerRateExponent_qarySymmetric_eq_at_log_ratio` give the optimizing parameters. The binary crossover, capacity, critical rate, and zero-rate exponent are certified in `QaryGallagerExample.lean`. |

The rate and exponent are in nats per channel use. Roth uses logarithms in base q,
so both quantities are multiplied by log q. The general coding theorem is Theorem 4.22.

For the binary channel with crossover probability 0.1, Lean gives the critical
crossover 1/4 and certifies that the capacity, critical rate, and zero-rate
exponent round to 0.5310, 0.1887, and 0.3219 bits per channel use, respectively.

![Gallager exponent versus rate for a binary symmetric channel with crossover probability 0.1](roth-2006-example-4-7.svg)

The numerical figure draws the linear branch from rate zero to the critical
rate and samples the curved branch at 201 evenly spaced crossover values
from 1/4 down to 1/10. Each curved-branch sample has coordinates
`(1 − H₂(x), D₂(x ‖ 1/10))`, with binary entropy and divergence in bits.
