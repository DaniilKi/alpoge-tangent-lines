# A tangent-line proof for Alpöge’s map

**Daniil Kiselev · Expository note**

[One-page proof (PDF)](03-Alpoge-fibres.pdf) · [Hand proof](03-Alpoge-fibres.md) · [Exact checker](check_map.py)

How can a polynomial map with constant nonzero Jacobian send three distinct inputs to the same point? One change of coordinates makes each line in Alpöge’s example tangent to a parametrized curve. Different tangents meet. An inverse cubic then counts the preimages, with a separate contribution from the plane $x=0$.

Levent Alpöge constructed the map. David Speyer gave the tangent-line interpretation. The note presents the calculation in one page, using the sign convention with determinant +2. [Original example](https://github.com/MMVFIRM/alpoge-fable-jacobian-counterexample) · [Gao’s account](https://arxiv.org/abs/2608.00222) · [Earlier fibre classification](https://github.com/shadybrook/jacobian-counterexample-audit/blob/main/paper/main.md)

```sh
python -m pip install sympy
python check_map.py
```

## Companion note

[Fibre cardinalities of Gao's Keller-type maps (PDF)](gao-fibre-cardinalities.pdf) · [Source](gao-fibre-cardinalities.md) · [Exact checks](checks/)

A companion to the note above. It gives, for Gao's higher-dimensional maps $F_4$, $F_5$, $F_7$ and one degree-13 member, an exact rule for the number of preimages of every target, the sets of fibre sizes, and the monodromy of the ten-sheeted cover of $F_5$. One part (no fibre of $F_7$ with fewer than four points at non-zero first coordinate) is reported, not re-derived. Run `python checks/run_all.py` (needs sympy, python-flint, numpy).
