#!/usr/bin/env python3
"""Generate the Lean value tables for Le Gall's recursion on W^{⊗16}.

Writes `WStateLaserTables8.lean` and `WStateLaserTables16.lean` (namespace
`Cslib.Circuits.Arithmetic.MatrixMultiplication`) from the
mode-B witnesses (distributions of product form) for q = 2, rho = 9/4, which are the first
run of `papers/01-w-rate/compute/legall/cw_certificates.json` at tag w-rate-v1 of
https://github.com/DevSingh05/tensor-geometry. See `scripts/generators/README.md`.

The script mirrors, in exact rational arithmetic, the Lean definitions
`NodeCert.Valid`, `NodeCert.lb`, `LevelData.tbl` and `edgeCoeff`. For each
certificate it asserts the support, the positivity of the factors and the total
weight 1. The other conditions hold by construction: the marginals are computed
exactly, the certified values are rounded down (up for the coefficient of
log(999/1000)) from the lower bounds, and the edge entries are `edgeCoeff` with
the rational part rounded down. The Lean modules `WStateLaserChecks` and
`WStateLaserChecks16` decide all conditions in the kernel; nothing the script
computes is trusted by Lean.

Usage:
    python3 -I scripts/generators/w_laser_tables.py CERTIFICATES.json [OUT_DIR]

OUT_DIR defaults to the directory of the Lean modules in this repository.
"""

import ast
import json
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import comb
from pathlib import Path

getcontext().prec = 60

C = F(999, 1000)
DEN = 10**12
FACDEN = 10**8
LINE = 100
MODULE_DIR = (Path(__file__).resolve().parents[2] / 'CslibFrontier' / 'Computability' / 'Circuit'
              / 'Arithmetic' / 'MatrixMultiplication')
ZERO3 = (F(0), F(0), F(0))


def lit(s):
    return ast.literal_eval(s) if isinstance(s, str) else s


def sort3(t):
    a, b, c = t
    lo = min(a, b, c)
    hi = max(a, b, c)
    return (lo, a + b + c - lo - hi, hi)


def grid_pt(k, j):
    return F(1, 2)**k * C**j


def edge_coeff(n, k, j):
    return (F(3, 4) * (1 - F(2)**k * C**j / n), F(3, 4) * k, F(3, 4) * j)


def edge_kj(n):
    k = (n - 1).bit_length()
    j = round(math.log(n / 2**k) / math.log(0.999)) if n > 1 else 0
    return (k, max(j, 0))


def marg_kj(m):
    if m == 0:
        return (0, 0)
    k = 0
    while m * 2**k <= F(1, 2):
        k += 1
    j = round(math.log(float(m * 2**k)) / math.log(0.999))
    return (k, max(j, 0))


def add3(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def floor_d(x):
    return F(math.floor(x * DEN), DEN)


def ceil_d(x):
    return F(math.ceil(x * DEN), DEN)


def simplex(m):
    for i in range(m + 1):
        for j in range(m + 1):
            if i + j <= m:
                yield (i, j, m - i - j)


def make_cert(m, node, in_s, cv):
    """A `NodeCert` from a certificate node, with the checks of `NodeCert.Valid`."""
    supp = [tuple(s) for s in lit(node['support'])]
    assert set(supp) == {s for s in simplex(m) if in_s(*s)}, 'support mismatch'
    labels = [tuple(lab) for lab in lit(node['labels'])]
    facs = [F(x) for x in lit(node['factors'])]
    f = [[F(1)] * (m + 1) for _ in range(3)]
    for (i, x), v in zip(labels, facs, strict=True):
        f[i][x] = F(round(v * FACDEN), FACDEN)
        assert f[i][x] > 0

    def weight(i, j, k):
        return f[0][i] * f[1][j] * f[2][k] if in_s(i, j, k) else F(0)

    total = sum(weight(*s) for s in simplex(m))
    f[0] = [x / total for x in f[0]]
    assert sum(weight(*s) for s in simplex(m)) == 1
    mg = [[sum(weight(*s) for s in simplex(m) if s[ell] == b) for b in range(m + 1)]
          for ell in range(3)]
    kj = [[marg_kj(x) for x in mg[ell]] for ell in range(3)]
    ent = [F(0)] * 3
    for ell in range(3):
        for b in range(m + 1):
            x = mg[ell][b]
            k, j = kj[ell][b]
            ent[0] += -(x * (x / grid_pt(k, j) - 1))
            ent[1] += x * k
            ent[2] += -(x * j)
    lb = [ent[c] / 3 + sum(weight(*s) * cv(*s)[c] for s in simplex(m)) for c in range(3)]
    val = (floor_d(lb[0]), floor_d(lb[1]), ceil_d(lb[2]))
    return {'f': f, 'kj': kj, 'mg': mg, 'val': val}


def coeff_bits(c):
    ln2 = Decimal(2).ln()
    lnc = (Decimal(999) / Decimal(1000)).ln()

    def d(x):
        return Decimal(x.numerator) / Decimal(x.denominator)

    return (d(c[0]) + d(c[1]) * ln2 + d(c[2]) * lnc) / ln2


def compute(path):
    run = json.loads(Path(path).read_text(encoding='utf-8'))[0]
    assert run['mode'] == 'B' and run['rho'] == '2.25' and run['q'] == 2
    nodes = run['nodes']
    tables, levels = {}, {}
    for n in (2, 4, 8, 16):
        m = n // 2
        tbl, edges, certs = {}, [], {}
        for b in range(n + 1):
            kj = edge_kj(comb(n, b))
            edges.append(kj)
            if b <= n - b:
                e = edge_coeff(comb(n, b), *kj)
                tbl[(0, b, n - b)] = (floor_d(e[0]), e[1], e[2])
        if n > 2:
            prev = tables[m]

            def ptbl(t, prev=prev):
                return prev.get(sort3(t), ZERO3)

            for t in simplex(n):
                if t != sort3(t) or t[0] == 0:
                    continue

                def in_s(i, j, k, t=t):
                    return i <= t[0] and j <= t[1] and k <= t[2]

                def cv(i, j, k, t=t):
                    return add3(ptbl((i, j, k)), ptbl((t[0] - i, t[1] - j, t[2] - k)))

                c = make_cert(m, nodes[f'{m}:{t}'], in_s, cv)
                certs[t] = c
                tbl[t] = c['val']
        tables[n] = tbl
        levels[n] = {'tbl': tbl, 'edges': edges, 'certs': certs}
    t16 = tables[16]
    top = make_cert(16, nodes['8:top'], lambda i, j, k: True,
                    lambda i, j, k: t16.get(sort3((i, j, k)), ZERO3))
    lam = coeff_bits(top['val'])
    assert lam / 36 >= Decimal('0.427104'), lam
    print(f'lambda = {lam:.12f} bits, rate = {lam / 36:.12f}', file=sys.stderr)
    return levels, top


def q(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f'{x.numerator} / {x.denominator}'


def qlist(name, xs, ind='  '):
    out = [f'{ind}{name} := [']
    for i, x in enumerate(xs):
        e = ',' if i < len(xs) - 1 else ']'
        if len(ind + '  ' + q(x) + e) <= LINE:
            out.append(ind + '  ' + q(x) + e)
        else:
            x = F(x)
            out.append(ind + '  ' + f'{x.numerator} /')
            out.append(ind + '    ' + f'{x.denominator}' + e)
    return out


def kjlist(name, xs, ind='  '):
    items = [f'({k}, {j})' for k, j in xs]
    lines, cur = [], f'{ind}{name} := ['
    for i, it in enumerate(items):
        piece = it + (', ' if i < len(items) - 1 else ']')
        if len(cur) + len(piece.rstrip()) > LINE:
            lines.append(cur.rstrip())
            cur = ind + '  '
        cur += piece
    lines.append(cur.rstrip())
    return lines


def cname(n, t):
    return f'wCert{n}a{t[0]}b{t[1]}c{t[2]}'


def cert_lines(name, doc, c):
    lines = [f'/-- {doc} -/', f'@[expose] def {name} : NodeCert where']
    for ell, fn in enumerate(['f₀', 'f₁', 'f₂']):
        lines += qlist(fn, c['f'][ell])
    for ell, fn in enumerate(['kj₀', 'kj₁', 'kj₂']):
        lines += kjlist(fn, c['kj'][ell])
    for ell, fn in enumerate(['mg₀', 'mg₁', 'mg₂']):
        lines += qlist(fn, c['mg'][ell])
    v = c['val']
    lines += ['  val :=', f'    ⟨{q(v[0])},', f'      {q(v[1])},', f'      {q(v[2])}⟩']
    return lines + ['']


def level_lines(n, lv):
    lines = [f'/-- The value table of the blocks of `W^{{⊗ {n}}}`. -/',
             f'@[expose] def wLevelData{n} : LevelData where', '  vals := [']
    items = sorted(lv['tbl'].items())
    for i, (t, c) in enumerate(items):
        lines.append(f'    (({t[0]}, {t[1]}, {t[2]}),')
        lines.append(f'      ⟨{q(c[0])},')
        lines.append(f'        {q(c[1])},')
        lines.append(f'        {q(c[2])}⟩)' + (',' if i < len(items) - 1 else ']'))
    lines += kjlist('edges', lv['edges'])
    cs = sorted(lv['certs'])
    if not cs:
        lines.append('  certs := []')
    else:
        lines.append('  certs := [')
        for i, t in enumerate(cs):
            lines.append(f'    (({t[0]}, {t[1]}, {t[2]}), {cname(n, t)})'
                         + (',' if i < len(cs) - 1 else ']'))
    return lines + ['']


HEADER = '''/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserLevels

/-!
# {title}

Generated data for Le Gall's recursion on `W^{{⊗ 2m}}` at `ρ = 9 / 4`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData`). The certificates are the mode-`B`
witnesses (distributions of product form) for `q = 2`, `ρ = 9/4` in
`compute/legall/cw_certificates.json` of [Singh][Singh2026WRate] (whose Theorem 5.4 uses the
general witnesses of the same file). Every label factor is rounded to a multiple of `10⁻⁸` and
the first factor is divided by the total weight, so that the weights sum to `1` exactly. The
grid exponents `(k, j)` give grid points `2^{{-k}} (999/1000)^j` within a relative `5 · 10⁻⁴` of
each positive marginal entry (zero entries get the exponents `(0, 0)`), and the value
coefficients are rounded to multiples of `10⁻¹²` in the safe direction. The script
`scripts/generators/w_laser_tables.py` generates this file from the certificate file (see
`scripts/generators/README.md`); nothing here is trusted, and the checks are in
`CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserChecks` and
`CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserChecks16`.

## Main definitions

{defs}

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §5
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Theorem 5.4
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

'''
FOOTER = 'end Cslib.Circuits.Arithmetic.MatrixMultiplication\n'
NS = 'Cslib.Circuits.Arithmetic.MatrixMultiplication'


def render(levels, top):
    def certs(n):
        return [ln for t in sorted(levels[n]['certs'])
                for ln in cert_lines(cname(n, t),
                                     f'The laser certificate of the block `{t}` of `W^{{⊗ {n}}}`.',
                                     levels[n]['certs'][t])]

    body8 = certs(4) + certs(8)
    for n in (2, 4, 8):
        body8 += level_lines(n, levels[n])
    defs8 = (f'* `{NS}.wLevelData2`,\n  `{NS}.wLevelData4`,\n  `{NS}.wLevelData8`.')
    body16 = certs(16) + level_lines(16, levels[16])
    body16 += cert_lines('wCertTop', 'The laser certificate of `W^{⊗ 16}` itself.', top)
    defs16 = f'* `{NS}.wLevelData16`,\n  `{NS}.wCertTop`.'
    out = {}
    for name, title, defs, body in [
            ('WStateLaserTables8.lean', 'Value tables of `W^{⊗ 2}`, `W^{⊗ 4}` and `W^{⊗ 8}`',
             defs8, body8),
            ('WStateLaserTables16.lean', 'Value table of `W^{⊗ 16}`', defs16, body16)]:
        txt = HEADER.format(title=title, defs=defs) + '\n'.join(body) + '\n' + FOOTER
        assert all(len(ln) <= LINE for ln in txt.splitlines()), name
        assert len(txt.splitlines()) <= 2000, name
        out[name] = txt
    return out


def main(argv):
    if len(argv) not in (2, 3):
        print(__doc__, file=sys.stderr)
        return 2
    out_dir = Path(argv[2]) if len(argv) == 3 else MODULE_DIR
    for name, txt in render(*compute(argv[1])).items():
        (out_dir / name).write_text(txt, encoding='utf-8')
        print(f'wrote {out_dir / name}', file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
