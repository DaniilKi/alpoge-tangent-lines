# A tangent-line proof for Alpöge’s map

**Daniil Kiselev · Expository note**

[One-page proof (PDF)](03-Alpoge-fibres.pdf) · [Hand proof](03-Alpoge-fibres.md) · [Exact checker](check_map.py) · [More exact checks](checks/run_alpoge_note.sh) · [Lean](lean/run_alpoge_note.sh)

How can a polynomial map with constant nonzero Jacobian send three distinct inputs to the same point? One change of coordinates makes each line in Alpöge’s example tangent to a parametrized curve. Different tangents meet. An inverse cubic then counts the preimages, with a separate contribution from the plane $x=0$.

Levent Alpöge constructed the map. David Speyer gave the tangent-line interpretation. The note presents the calculation in one page, using the sign convention with determinant +2. [Original example](https://github.com/MMVFIRM/alpoge-fable-jacobian-counterexample) · [Gao’s account](https://arxiv.org/abs/2608.00222) · [Earlier fibre classification](https://github.com/shadybrook/jacobian-counterexample-audit/blob/main/paper/main.md)

```sh
python -m pip install sympy
python check_map.py
```

Revised 6 December 2026 after two internal referee rounds: the note now states which parts (the fibre classification, the image) are already in Gao and in a public audit, relates the map to Gallagher's family and to paper 05, and lists its checks. Added files for this note: `checks/c03_*.py` (`bash checks/run_alpoge_note.sh`) and `lean/Alpoge*.lean` with compiler outputs (`lean/run_alpoge_note.sh`). The Lean files cover the Jacobian determinant, the collisions, non-injectivity, the algebraic identities and the fibre count; they do not model the tangent-line geometry. Review is internal (AI agents); no outside specialist has reviewed the note.

## Companion note

[Fibre cardinalities of Gao's Keller-type maps (PDF)](gao-fibre-cardinalities.pdf) · [Source](gao-fibre-cardinalities.md) · [Exact checks](checks/) · [Lean](lean/)

A companion to the note above. It gives, for Gao's higher-dimensional maps $F_4$, $F_5$, $F_7$ and one degree-13 member, an exact rule for the number of preimages of every target, the sets of fibre sizes, and the monodromy of the ten-sheeted cover of $F_5$. One part (no fibre of $F_7$ with fewer than four points at non-zero first coordinate) is reported, not re-derived. Attribution, corrected in the revision of 6 December 2026: the interior fibre rules for $F_4$ and for $F_5$/the degree-13 member with $c 
eq 0$ are Gao's; the five-point fibre of $F_4$ is Machina Mathematica's Theorem 4.1. Added in the revision: a proof of a step that was previously assumed (new Lemma 4.2), the restated Theorem B(1), the monodromy Theorem F, independent check scripts, and Lean files. Lemma 4.2, Theorem B(1) as restated and Theorem F were refereed once by a further AI agent from the files alone; no outside specialist has reviewed them. Lean: five Lean files, each compiled alone; they cover the algebraic identities and explicit witnesses, not the maps' Jacobians, root counting or Galois theory (see `lean/`, compiler outputs in `lean/*.out`). The paper's original scripts are in `checks/orig/` (`python checks/orig/run_all.py`); the independent scripts are in `checks/` (`bash checks/run_all.sh`). They need sympy, python-flint, numpy.
