# Data generators

Scripts that generate checked-in Lean data modules. Lean never trusts their output:
every generated fact is re-checked in the kernel by a separate module.

## `w_laser_tables.py`

Generates
`CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/WStateLaserTables8.lean`
and `WStateLaserTables16.lean`, the value tables and laser certificates for Le Gall's recursion
on `W^{⊗16}` at `ρ = 9/4`. The modules `WStateLaserChecks` and `WStateLaserChecks16` check them
with `decide +kernel`.

The input is the certificate file of the W-rate preprint (`Singh2026WRate` in
`references.bib`). It is not bundled here:

- repository: https://github.com/DevSingh05/tensor-geometry, tag `w-rate-v1`
  (commit `7c02a2f579d5ae2a30b0827c76672a8ebe62a09c`);
- path: `papers/01-w-rate/compute/legall/cw_certificates.json`;
- sha256: `c5a93ecb79f769739e080dce1c393278b3bde3e589e2b46c957644f896c21c17`.

The script uses only the first run of that file (`q = 2`, `rho = 2.25`, mode `B`).

To regenerate, from the repository root (Python 3.10 or later, standard library only):

```sh
python3 -I scripts/generators/w_laser_tables.py path/to/cw_certificates.json
```

This overwrites both modules in place. Pass a second argument to write them to another
directory instead. With the file above, the output is byte-for-byte identical to the
checked-in modules.
