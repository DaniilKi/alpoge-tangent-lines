"""Helpers: evaluate an expanded sympy polynomial map on all of F_p^n and bin fibre sizes."""
import numpy as np, sympy as sp, itertools

def poly_terms_modp(expr, gens, p):
    P = sp.Poly(expr, *gens)
    out = []
    for mon, co in P.terms():
        co = sp.Rational(co)
        num, den = int(co.p), int(co.q)
        assert den % p != 0, ("denominator divisible by p", p)
        out.append((mon, (num % p) * pow(den, -1, p) % p))
    return out

def eval_all(terms, grids, p):
    """grids: list of arrays (all same shape) of values mod p.  Returns array of values mod p."""
    n = len(grids)
    maxdeg = [max(m[i] for m, _ in terms) for i in range(n)]
    pw = []
    for i in range(n):
        tbl = [np.ones_like(grids[i])]
        for k in range(maxdeg[i]):
            tbl.append((tbl[-1] * grids[i]) % p)
        pw.append(tbl)
    acc = np.zeros_like(grids[0])
    for mon, co in terms:
        v = np.full_like(grids[0], co)
        for i in range(n):
            if mon[i]:
                v = (v * pw[i][mon[i]]) % p
        acc = (acc + v) % p
    return acc

def fibre_table(F, gens, p):
    """F: list of sympy expressions in gens (n vars -> n outputs).  Returns dict target->count over F_p^n."""
    n = len(gens)
    ax = np.arange(p, dtype=np.int64)
    grids = np.meshgrid(*([ax]*n), indexing="ij")
    grids = [g.reshape(-1) for g in grids]
    outs = [eval_all(poly_terms_modp(f, gens, p), grids, p) for f in F]
    key = np.zeros_like(outs[0])
    for o in outs:
        key = key * p + o
    cnt = np.bincount(key, minlength=p**n)
    return cnt   # index = encoded target (first coordinate most significant)
