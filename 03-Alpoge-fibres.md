# A tangent-line proof for Alpöge's map

**Daniil Kiselev**

**Abstract.** One change of coordinates exhibits the tangent lines in Alpöge's example, gives its constant Jacobian, and reconstructs every point of every fibre. We use the sign convention that makes the determinant $+2$ (the published certificate and Gao's Theorem 3.3 use $-2$; the certificate's third coordinate is $-R$). The map is due to Alpöge (announced on X on 19 or 20 July 2026; the sources differ), the tangent-sweep picture to Speyer, the infinite family containing it to Gallagher, and the full fibre classification of this map already appears in Gao's paper (Theorem A.1) and in a public audit; our purpose is a short exposition with a different proof, in which the main identities and the fibre reconstruction are checked in Lean 4. We also record that the map is Gallagher's member with seed $2w-3w^2$ (up to the diagonal rescaling $\operatorname{diag}(1,2,-2)$ of the target, same source coordinates), and that after diagonal rescalings of source and target it is the $d=3$ member of the integer family of our paper 05.

## The map and its tangents

Put $t=1+xy,\ S=t^2z+y^2(3t+1)$. Work over $\mathbb C$ and set
\[
(P,Q,R)=(tS,\ y+3xS,\ x^3z+3x^2y-2x).
\]
Direct expansion gives $x^3 S-t^2R=x(t+1)$. On $x\ne0$ put $u=1/x,\ v=t/x=u+y$. Substitution yields
\[
(P,Q)=(v^2+Rv^3,\ 4v+3Rv^2)+u(v,2).
\]
At fixed $R$ the first vector has derivative $(2+3Rv)(v,2)$. The lines described by varying $u$ are therefore tangent to that parametrized curve at its regular points. The two columns of the plane Jacobian are $(v,2)$ and $(2+3Rv)(v,2)+u(1,0)$, giving determinant $-2u$. The change from $(x,y,z)$ to $(u,v,R)$ has determinant $-x$ by triangularity, so the original determinant is $2$ on a dense open set, hence everywhere. Direct substitution gives the collision
\[
F(0,1,-4)=F(-2,1,2)=F(2,-1/2,5/4)=(0,1,0).
\]
(The certificate's collision $F(0,0,-\tfrac14)=F(1,-\tfrac32,\tfrac{13}2)=F(-1,\tfrac32,\tfrac{13}2)=(-\tfrac14,0,0)$ is another one for our map as well, since the certificate's third coordinate vanishes at these points.)

## Reconstructing every fibre

At a target $(p,q,s)$, elimination gives
\[
H(v)=sv^3+2v^2-qv+2p=0,\qquad u=-H'(v)/2 .
\]
Thus each simple root gives one point with $x=1/u,\ y=v-u,\ z=(s-3x^2y+2x)/x^3$. Conversely the derivative equation recovers $Q=q$, and $H=0$ then gives $P=p$. The missing chart $x=0$ contributes exactly $(0,q,p-4q^2)$ when $s=0$. The fibre count is the number of simple roots plus one if $s=0$.

For $s=0$, the quadratic has zero or two simple roots. For $s\ne0$, the cubic has zero, one or three simple roots. An omitted target requires a triple root, say $H(v)=s(v-a)^3$. Comparing coefficients gives $a\ne0$ and
\[
(p,q,s)=(a^2/3,\ 2a,\ -2/(3a)).
\]
Each such target is indeed missed. So every fibre has $0$, $1$ or $3$ points, and the image is $\mathbb C^3$ minus the curve $\{27ps^2=4,\ 3qs=-4\}\cong\mathbb C^*$.

## Relation to the certificate, to Gao, and to paper 05

*The certificate and Gao.* With $s=xy$, $u=1+s$, the certificate of the map (see Sources) is $F_1=u^3z+y^2u(4+3s)$, $F_2=y+3xu^2z+3xy^2(4+3s)$, $F_3=2x-3x^2y-x^3z$, with determinant $-2$ (Gao's Theorem 3.3 is the same map). Then $(P,Q,R)=(F_1,F_2,-F_3)$ exactly. Gao's Theorem A.1 gives the same fibre table (size $3$ if $c_3\ne0$, $1$ if $c_3=0$ and the target is off the curve $C$, $0$ on $C$) and our omitted curve is $C$ in our sign convention; its identities $\operatorname{disc}_x(h_1)=-c_3a_2^2$ and $E\circ\sigma=v_3^2c_3$ are checked in exact arithmetic (`c03_gao_identities.py`) and in Lean (`AlpogeGao.lean`; our discriminant of $H$ is $-4c_3(p,q,-s)$).

*Gallagher's family.* Gallagher's preprint (Zenodo, 10.5281/zenodo.21479195, Section 1 formula (2), Theorem 1; he states in Section 3, after Lemma 1, that the seed $2w-3w^2$ underlies Alpöge's map) builds, from a seed $p(w)$ with $p(0)=0$, $p(1)=-c$, $\int_0^1p=0$, $cq'=wp'$, $a=-(1+\kappa)/(2+\kappa)$ with $\kappa=p'(1)/c$ and a constant $b\neq0$, the map $F_p=(\alpha/x^2,\ \beta/x,\ x\gamma)$ with $v=xy$, $t=x^2z$, $u=1+v$, $\gamma=1+av+bt$, $w=u\gamma$, $\beta=c+p(w)/\gamma$, $\alpha=u+q(w)/\gamma^2$, of Jacobian $bc$. For $p=2w-3w^2$, $c=1$ (so $q=w^2-2w^3$, $\kappa=-4$, $a=-3/2$) and $b=-1/2$ we find, in the same coordinates $(x,y,z)$,
\[
(P,Q,R)=(A,\ 2B,\ -2C),\qquad (A,B,C)=F_p ,
\]
that is $x^2P=\alpha$, $xQ=2\beta$, $R=-2x\gamma$ (Lean: `AlpogeGallagher.lean`, `P_eq`, `Q_eq`, `R_eq`; exact check `c03_gallagher_seed.py`, which also confirms $\det JF_p=bc=-\tfrac12$ and the product $1\cdot2\cdot(-2)\cdot(-\tfrac12)=2$). This identification uses Gallagher's formulas as printed; his Theorem 1 is not re-proved here. Speyer's note (the tangent sweep $T(w,\gamma)=(p(w)+\gamma,\ q(w)+\gamma w)$ with $q'/p'=w$, of Jacobian $-\gamma$, then the padded sweep of Jacobian $-\gamma^2$ and monomial and linear changes) explains the Jacobian structure of Gallagher's family (the tangent sweep and the padded sweep); it does not address polynomiality and does not name Alpöge's map, and how our sweep (direction $(v,2)$) is related to his (direction $(1,w)$) is not worked out here.

*Paper 05.* For $d=3$ the family of paper 05 (parameters $b=2$, $c=1$, $k=1$, $m=2$, $\gamma=1$) has, with $t_0=1+2XY$, $A=1+X(XZ-3Y)$, $R_0=XA$,
\[
P_0=\frac{2At_0^3-t_0-t_0^2}{2X^2},\qquad Q_0=\frac{3At_0^2-2t_0-1}{X}.
\]
**Proposition.** With $(X,Y,Z)=(x/2,\ y,\ -2z)$ one has $P_0=-2P$, $Q_0=-Q$, $R_0=-R/4$. Equivalently $F=\Delta\circ F^{(05)}_3\circ\Sigma$ with $\Sigma(x,y,z)=(x/2,y,-2z)$ and $\Delta(P_0,Q_0,R_0)=(-P_0/2,-Q_0,-4R_0)$; the determinants multiply to $(-2)\cdot1\cdot(-1)=2$.

*Proof.* Cleared of denominators these are polynomial identities (`numerator_P`, `numerator_Q`, `third_coordinate` in Lean; also `c03_equiv05_cert.py`). $\square$

So the three-point collision, the $0/1/3$ fibre table and the omitted curve are the $d=3$ case of Theorem 2 of paper 05 transported by two diagonal maps (the omitted targets $(-\tfrac1{54r^2},-\tfrac1{3r},r)$ of paper 05 go to $(a^2/3,2a,-2/(3a))$). The family itself is Gallagher's, as discussed in paper 05; we have not found the identification of this particular map with the integral normalisation stated elsewhere.

## Lean and exact checks

The following are checked in Lean 4 with Mathlib (axioms `propext`, `Classical.choice`, `Quot.sound` only, no `sorry`); each file states which numbered statement it is and what is modelled.

* `AlpogeJacobian.lean`: the Jacobian determinant of $(P,Q,R)\in\mathbb Z[x,y,z]^3$ computed from the formal partial derivatives is the constant $2$ (`det_jac`); the three collision points give $(0,1,0)$ (`collision1`-`collision3`); hence $F$ is not injective on $\mathbb Q^3$ and has no left inverse (`not_injective`).
* `AlpogeEquiv05.lean`: $x^3S-t^2R=x(t+1)$ over any commutative ring (`tangent_identity`) and the Proposition above (`numerator_P`, `numerator_Q`, `third_coordinate`, `det_bookkeeping`).
* `AlpogeGallagher.lean`: the three identities $x^2P=\alpha$, $xQ=2\beta$, $R=-2x\gamma$ with Gallagher's $\alpha,\beta,\gamma$ for the seed $2w-3w^2$, $b=-\tfrac12$ (`P_eq`, `Q_eq`, `R_eq`), and the determinant bookkeeping $1\cdot2\cdot(-2)\cdot(-\tfrac12)=2$ (`det_bookkeeping`), over any field of characteristic zero. Gallagher's formulas are taken from his text; his Theorem 1 is not formalised: the Lean statements use the polynomial forms $\beta=1+u(2-3w)$, $\alpha=u+u^2(1-2w)$ of $p(w)/\gamma$ and $q(w)/\gamma^2$ and the constants $c=1$, $a=-\tfrac32$, $b=-\tfrac12$; that these are what Gallagher's recipe gives for the seed $2w-3w^2$ is checked in `c03_gallagher_seed.py`, not in Lean; `det_bookkeeping` is arithmetic only and does not compute $\det JF_p$.
* `AlpogeGao.lean`: Gao's identities (arXiv:2608.00222 v2, Theorem A.1 and its proof) over a commutative ring, by a certificate: the graph relation $h_1(x;F(x,y,z))=0$ (`graph_relation`) follows from the tangent identity $G=x^3S-t^2R-x(t+1)=0$ with the explicit cofactor $K=-27x^3S^2R-9x^2S+xy-2$ (`graph_relation_abstract`; $K$ found with `c03_gao_cofactor.py`); $a_2^2-4(4-3v_2v_3)^3=108v_3^2c_3$ (`a2_sq`); the discriminant of $h_1$ as a cubic in $x$ is $-c_3a_2^2$ (`disc_h1`, with the standard cubic discriminant formula written out); $E(v_2v_3,v_1v_3^2)=v_3^2c_3$ (`E_identity`); in our coordinates the discriminant of $H$ is $-4c_3(p,q,-s)$ (`disc_H`); and on $(a^2/3,2a,-2/(3a))$, $a\ne0$, one has $27ps^2=4$, $3qs=-4$ and $c_3=0$ (`omitted_curve`, over a field of characteristic zero).
* `AlpogeCount.lean` (the fibre reconstruction in `namespace AlpogeFibres`, the root count in `namespace RootCount`, and the final assembly), over any field $K$ of characteristic zero ($K$ algebraically closed for the last two items): the chart identities $P=v^2+Rv^3+uv$, $Q=4v+3Rv^2+2u$ on $x\ne0$ with $v=(1+xy)/x$, $u=1/x$; the points with $x\ne0$ of the fibre over $(p,q,s)$ are exactly the points attached to simple roots of $H$ (`fibre_pos`), and the attachment is injective (`pt_injOn`); the plane $x=0$ contributes nothing if $s\ne0$ and exactly $(0,q,p-4q^2)$ if $s=0$ (`fibre_zero_of_ne`, `fibre_zero_of_eq`); a target is outside the image iff $27ps^2=4$ and $3qs=-4$ (`not_mem_image_iff`); a nonzero cubic has $0$, $1$ or $3$ simple roots and a quadratic $0$ or $2$ (`simple_card_cubic`, `simple_card_quad`, by counting multiplicities; the set of simple roots of a nonzero polynomial is finite, `simple_finite`), whence every fibre is finite (`fibre_finite`) and has exactly $0$, $1$ or $3$ points (`fibre_ncard`). Finiteness is stated separately because `Set.ncard` of an infinite set is $0$, so `fibre_ncard` alone would not exclude an infinite fibre.

Not in Lean: the tangent-line description (the parametrization by $(u,v,R)$ enters only through the chart identities), and the sign relation to the certificate (exact check `c03_equiv05_cert.py`). Exact computations with independent implementations: `check_map.py` (SymPy), `c03_flint.py` (python-flint, no SymPy: determinant, collisions, the identity above, the forms of $(P,Q)$ in $(u,v,R)$), `c03_fibres_groebner.py` (the number of points of the fibre equals $\dim_{\mathbb Q}\mathbb Q[x,y,z]/(F-w)$, since $F$ is étale, for $24$ rational targets including targets on the omitted curve, double-root targets and $s=0$).

## Status and scope

*Hand proofs.* The tangent-line computation, the root counts and the characterisation of the omitted curve are hand proofs; all of them except the tangent-line geometry are also Lean-checked as listed above. *Exact computations.* The scripts above support the statements on finitely many targets and do not prove them. *Lean.* As listed; the Lean files model the map as polynomials over $\mathbb Z$ or a field of characteristic zero and do not model the geometry of tangent lines. *Review.* The review so far is internal AI review: a hardening agent re-implemented the determinant, the collision, the chart identities and the fibre counts with independent code, and a separate referee agent re-derived the Alpöge identities, the collisions and the identification with the $d=3$ member of paper 05 with its own code and recompiled the Lean files. A second referee agent recompiled `AlpogeGallagher.lean`, `AlpogeGao.lean` and `AlpogeCount.lean`, rebuilt the Gallagher identification and Gao's identities with its own code, and compared the quotations of Gallagher, Speyer, Gao and the Isabelle entry with the sources; still internal AI review, no outside specialist. *Prior work.* The map is Alpöge's (announced on X on 19 July 2026 according to Gao and Gallagher, 20 July according to de Bondt and to the Isabelle entry below; the post itself, on x.com, could not be opened); the tangent-sweep picture is Speyer's (his note was opened); the infinite family containing the map is Gallagher's (his preprint was opened); Gao's paper gives a self-contained account and the complete fibre classification of this map (Theorem A.1), as does a public audit (Theorem 4.1), so the fibre classification here is not new and our contribution is the exposition, the Lean checks and the identification with Gallagher's $d=2$ seed and with the $d=3$ member of paper 05. The determinant, a collision and non-injectivity of the map with determinant $-2$ have also been formalised in Isabelle/HOL (Ramos, Hulak, de Queiroz, Archive of Formal Proofs, 20 July 2026; we read the entry page only, which does not display the polynomials), so the Lean items on the Jacobian and the collision are not the first formal check; the Lean statements on the fibres, the omitted curve and Gao's identities are, as far as we know, not in that entry, but we have not examined it beyond its abstract.

*AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## Sources

1. L. Alpöge, *A counterexample to the Jacobian conjecture in dimension three*, announcement on X, https://x.com/__alpoge__/status/2079028340955197566, dated 19 July 2026 in Gao's [11] and in Gallagher's reference [3], 20 July 2026 in de Bondt's reference [1] (arXiv:2610.24889); the page returned HTTP 402 and was not opened.
2. [Frozen certificate "The Alpöge-Fable map"](https://github.com/MMVFIRM/alpoge-fable-jacobian-counterexample): an independent verification package by third parties, produced with an AI system, which claims no priority for the map; states $\det J=-2$ and the collision $F(0,0,-\tfrac14)=F(1,-\tfrac32,\tfrac{13}2)=F(-1,\tfrac32,\tfrac{13}2)=(-\tfrac14,0,0)$.
3. S. Gao, *Counterexamples to the Jacobian conjecture in dimensions greater than two*, [arXiv:2608.00222](https://arxiv.org/abs/2608.00222) (v2, 4 November 2026): Theorem 3.3 (the map, determinant $-2$, generic fibre $3$), Theorem A.1 (fibres $3/1/0$, omitted curve $C$).
4. D. E. Speyer, *The geometry and structure of Gallagher's counterexamples to the Jacobian conjecture*, note, dated 23 July 2026 in Gao's [14], 3 pp., [PDF](https://sbseminar.wordpress.com/wp-content/uploads/2026/07/jacobiantangentsweep.pdf) (Gao's [14]); opened: the tangent sweep, the padded sweep, and the decomposition of Gallagher's map into five maps with Jacobians $x^3,1,\gamma,\gamma^2,C^{-3}$.
   A. Gallagher, *An infinite family of counterexamples to the Jacobian Conjecture in dimension three: every generic fiber degree $n\ge3$ occurs*, Zenodo, 20 July 2026 (v1), doi:[10.5281/zenodo.21479195](https://doi.org/10.5281/zenodo.21479195), 2 pp. (Gao's [12]); opened: Theorem 1, Proposition 1, Corollary 1 and the remark that the seed $2w-3w^2$ underlies Alpöge's map.
5. [Public fibre audit, Theorem 4.1](https://github.com/shadybrook/jacobian-counterexample-audit/blob/main/paper/main.md): fibre classification and image.
6. D. Kiselev, *An integer determinant-one family with exactly $d$ generic preimages* (paper 05, Thm. 2).
7. A. Freitas Ramos, D. Barros Hulak, R. J. G. B. de Queiroz, *Formal Verification of an Explicit Counterexample to the Jacobian Conjecture*, Archive of Formal Proofs, 20 July 2026, [entry page](https://isa-afp.org/entries/Jacobian_Counterexample.html) (abstract only; sources not opened).
