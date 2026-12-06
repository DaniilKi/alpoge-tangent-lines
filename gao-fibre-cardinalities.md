---
title: "Fibre cardinalities of Gao's Keller-type maps"
author: "Daniil Kiselev"
date: "6 December 2026"
---

## Abstract

In July 2026 Alpöge gave a polynomial map $\mathbb C^3\to\mathbb C^3$ with constant non-zero Jacobian that is not injective, and Gao later generalised the "tangent sweep" behind it to explicit maps in dimensions four and five. Gao records the generic number of preimages of four of these maps and leaves their complete fibre classification open. We settle the cardinalities of all fibres of three of them. For the degree-five map $F_4$ every fibre has $0,1,2,3$ or $5$ points, each size occurs, and the size over a point with non-zero first coordinate is the number of simple roots of an explicit quintic; for the degree-ten map $F_5$ the sizes are $0,4,7,10$ off the hyperplane $c=0$ and $1,4$ on it, with an exact rule that corrects the naive "count simple roots of the eliminant" rule; for the degree-twelve map $F_7$ the sizes at non-zero first coordinate attained are exactly $4,\dots,10,12$ among those we can prove, size $11$ never occurs, and the boundary sizes are $1,2$. We also treat a degree-13 member of the same family (sizes $0,7,8,9,10,11,13$ off the boundary and $1,3$ on it), and show that the ten-sheeted cover attached to $F_5$ has geometric monodromy $A_{10}$, arithmetic monodromy $S_{10}$ and constant field $\mathbb Q(\sqrt6)$, so that for the rational target $(1,\tfrac{23}{58},-\tfrac{17491}{9280},-\tfrac{79231}{37120})$ the density of primes $p$ for which the reduction has no $\mathbb F_p$-preimage is $16481/44800$. The maps are Gao's; the sizes, the rules and the monodromy statement are what we add. One part of the $F_7$ classification (that no complex target has fewer than four preimages at non-zero first coordinate) is only reported here, not re-derived.

## 1. Context and what is new

**The maps.** Alpöge's map $\mathbb C^3\to\mathbb C^3$ (Jacobian determinant constant, three points over $(0,1,0)$ after the sign convention of [Kiselev, Paper 03]) was explained by Speyer as a sweep of the tangent lines of a plane curve. Gao [1] replaces the plane curve by a direction field on a parametrised hypersurface and writes down five explicit Keller maps: $F_3$ in dimension three, $F_4,F_5$ in dimension four of geometric degrees $5,10$, and $F_6,F_7$ in dimension five of geometric degrees $6,12$ (geometric degree: the number of points of a generic fibre). All are étale and not proper. The three-dimensional family had earlier been given by Gallagher [2], who also analyses fibres of the three-dimensional maps.

**What the sources already say about fibres.**

* Gao [1, v2, §§7–8, 10, Appendix A] proves the generic degrees. For $F_4$ he finds the five curves of omitted targets (§7.2), for $F_5$ the unique target whose sweep fibre is one point which the twist deletes (§8), and for $F_7$ an isolated quintuple root of the eliminant (§10). The abstract states that "a complete classification of the fibers of $F_4,F_5,F_6,F_7$ remains open", and §11.1 repeats it. The arXiv listing on 6 December 2026 shows only v1 (31 July) and v2 (4 November).
* Machina Mathematica (Korea Superintelligence Labs) [3] exhibits a rational target of $F_4$ with five rational preimages, a target of $F_5$ with empty fibre, and results on $F_6$; it does not give the full set of fibre sizes of $F_4,F_5$ or $F_7$. We recompute the five-point $F_4$ fibre independently in §3.
* Alpöge's map and Gallagher's family are three-dimensional; their fibres are not the subject here (see Paper 03 [4] for Alpöge's map).

**What is added.** For $F_4,F_5,F_7$ and one degree-13 member: an exact rule that gives the cardinality of the fibre over every complex target, the complete set of cardinalities where we can prove it, existence of each cardinality, and for $F_5$ the monodromy and a Chebotarev density. We have not found these statements in the literature (searched: the local library, the arXiv listing of Gao's paper, and web search on 6 December 2026); this is a not-found statement and no priority claim.

## 2. The mechanism, and the data

All four maps have the form
$$F=\bigl(C,\ S_1/C^{\mu_1},\ \dots,\ S_n/C^{\mu_n}\bigr),\qquad C=\gamma x,$$
obtained as a composition (monomial map $\to$ polynomial stage automorphism $\to$ weighted scaling $\to$ padded sweep $\to$ monomial twist). Here $x$ is the first source coordinate, $\gamma$ the first output of the stage, $w$ the sweep parameters, and $S=X(w)+\gamma\Delta(w_1)$ the sweep with $\Delta=(1,w_1,w_1^2,\dots)$. For $F_4$ the twist exponents are $(1,2,1)$, for $F_5$ they are $(1,2,3)$ and for $F_7$ they are $(1,2,3,4)$. Write the target as $(c,v_2,\dots)$ and put $Y_i=c^{\mu_i}v_{i+1}$.

**Dictionary (Gao [1, Lemma 4.3, Prop. 4.13]).** For $c\neq0$ the fibre over $(c,v_2,\dots)$ is in bijection with the solutions $(\gamma,w)$ of $S(\gamma,w)=Y$ with $\gamma\ne0$, via $x=c/\gamma$ and the polynomial inverse of the stage. For $c=0$ the fibre consists of the points with $x=0$ and of the points with $x\neq0,\gamma=0$; the second set is analysed in a chart.

We rebuilt each map from the compact data printed in [1] (Sections 7.1, 8, 4.6/10) with exact rational arithmetic, and checked: polynomiality of every component (including at $x=0$), the Jacobian determinant ($-44/9$ for $F_4$, $160/29$ for $F_5$, $119377$ for $F_7$, matching [1] and [3]) and the component degrees of $F_4$ and $F_5$ ($4,11,12,21$ and $3,12,14,16$). The data are:

*$F_4$ ($\mathbb C^4\ni(x,y,z,t)$).* $\gamma=1+xy+x^2t$, $u_1=1+xz$, $u_2=-\tfrac79+\tfrac{22}9xy+\tfrac83xz$, $s=\gamma u_1$, $a=\gamma u_2$; $S=A(s)+aB(s)+\gamma(1,s,s^2)$ with $A=(\tfrac s3-\tfrac{4s^2}3,\ \tfrac{2s^2}3-\tfrac{8s^3}9,\ 2s+\tfrac{7s^3}9-\tfrac{2s^4}3)$, $B=(s^2-1,s^3,s^4+s^2+2)$; $F_4=(C,S_1/C,S_2/C^2,S_3/C)$.

*$F_5$ ($\mathbb C^4$).* With $v=(xy,x^2z,x^3t)$: $\gamma=1+\tfrac{20}{29}v_1$, $u_1=1-\tfrac{49}{29}v_1+8v_2$, $u_2=1-\tfrac{69}{29}v_1+9v_2+v_3+\tfrac{4197}{1682}v_1^2$, $w_1=\gamma u_1$, $w_2=\gamma^2u_2$; $S_i=X_i(w_1,w_2)+\gamma\Delta_i$ with $X_1=\tfrac1{29}(160w_1^3-60w_1^2-240w_1w_2+51w_1+60w_2)$, $X_2=\tfrac1{29}(60w_1^4-20w_1^3-120w_2^2+51w_2)$, $X_3=\tfrac1{29}(-48w_1^5+15w_1^4+240w_1^3w_2-17w_1^3-60w_1^2w_2-240w_1w_2^2+51w_1w_2+30w_2^2)$, $\Delta=(1,w_1,w_2)$; $F_5=(C,S_1/C,S_2/C^2,S_3/C^3)$.

*$F_7$ ($\mathbb C^5$).* Curve-type data of [1, Thm 4.11, $n=5$, $c=1$]: $G_2=a^2+a+tb+t^3$, $G_3=2tG_2+a+t^3+t^2b$, $G_4=3t^2G_2+b+t^4$, $X_1=-\det\partial(G_2,G_3,G_4)/\partial(t,a,b)$, $X_{i+1}=G_{i+1}+t^iX_1$, $\Delta=(1,t,t^2,t^3)$, and the weights $(1,3,4)$ on $(t,a,b)$; the stage of [1, p. 29] with $v=(xy,x^2z_1,x^3z_2,x^4z_3)$, $w_1=\gamma u_1$, $w_2=\gamma^3u_2$, $w_3=\gamma^4u_3$.

**Boundary.** In every case the chart $x=0$ is a triangular polynomial bijection onto the hyperplane $c=0$ (so it contributes exactly one point to every boundary fibre), and the chart $\gamma=0,\ x\ne0$ is computed by cancelling powers of $\gamma$ before setting $\gamma=0$ (§§3–6).

## 3. The map $F_4$

Fix a target $(c,v_2,v_3,v_4)$. If $c\neq0$ put $Y=(cv_2,c^2v_3,cv_4)$ and
$$A=4+\tfrac92Y_1,\qquad B=-6-9Y_2,\qquad D=9Y_1+\tfrac92Y_3,\qquad P(s)=s^5+s^4+As^3+Bs^2+Ds+B+6 .$$
If $c=0$ put $\Delta=(v_2+\tfrac12v_4)^2-\tfrac83v_3$.

**Theorem A.** (1) For $c\ne0$ the fibre has exactly as many points as $P$ has simple roots (roots in $\mathbb C$ of multiplicity one); equivalently $5-2\deg g+\deg\gcd(g,P'')$ with $g=\gcd(P,P')$. For $c=0$ the fibre has $3$ points if $\Delta\neq0$ and $1$ point if $\Delta=0$; over a field $k$ of characteristic zero the number of $k$-points is $1+\#\{j\in k^\times:\ j^2=\Delta\}$.

(2) The complex fibre sizes of $F_4$ are exactly $0,1,2,3,5$. For $c\neq0$, in terms of the multiplicity partition of $P$: $(1^5)\mapsto5$, $(2,1^3)\mapsto3$, $(3,1^2)\mapsto2$, $(2,2,1)\mapsto1$, $(4,1)\mapsto1$, $(3,2)\mapsto0$; the partition $(5)$ does not occur. Every other partition of $5$ is realised. The set of targets with empty fibre is $\bigsqcup_{h(\rho)=0}\{(c,Y_1/c,Y_2/c^2,Y_3/c)\colon c\neq0\}$, five curves, where $h(\rho)=3\rho^5+2\rho^4+2\rho^3-2\rho^2-\rho+8$ (irreducible over $\mathbb Q$) and $P=(s-\rho)^3(s+\frac{1+3\rho}2)^2$.

(3) The rational target $(1,-\tfrac{13}6,-\tfrac5{18},\tfrac{97}{18})$ has five distinct rational preimages.

*Proof.* The combination $S_3-2sS_2+s^2S_1$ does not involve $\gamma$ and equals $2a+2s-\tfrac29s^3-\tfrac29s^4$, which determines $a=a(s)$. The first equation gives $\gamma(s)=Y_1-X_1(s,a(s))$ and the second becomes $R(s)=0$ with $9R=P$; the third equation holds modulo $R$, and one has the polynomial identity $R'-\gamma=sR$ (all verified symbolically; this is [1, (7.3)] in the normalisation $R_4=2R$). So a root $s$ has $\gamma=R'(s)\neq0$ exactly when it is simple, and each simple root reconstructs one source point by $x=c/\gamma$, $xz=s/\gamma-1$, $xy=\tfrac9{22}(a/\gamma+\tfrac79-\tfrac83xz)$, $x^2t=\gamma-1-xy$. This gives the count for $c\ne0$.

For $c=0$: on $x=0$ the map is $(y,z,t)\mapsto(-\tfrac{26}9y-\tfrac{35}9z,\ \tfrac{37}9y^2+\tfrac{16}3yz+\tfrac{11}3z^2-\tfrac{22}9t,\ \tfrac{20}3y+\tfrac{29}3z)$ (components $v_2,v_3,v_4$; the matrix of $(y,z)\mapsto(v_2,v_4)$ has determinant $-2$), a bijection onto $\{c=0\}$. On $\gamma=0$, $x\neq0$ substitute $s=\gamma u_1$, $a=\gamma u_2$ and cancel: with $j=1/x$,
$$v_2=j\,\tfrac{u_1-3u_2+3}3,\qquad v_3=j^2\,\tfrac{u_1(2u_1+3)}3,\qquad v_4=2j(u_1+u_2).$$
Putting $h=u_1/x$ gives $L:=v_2+\tfrac12v_4=j+\tfrac43h$ and $v_3=jh+\tfrac23h^2$, hence $L^2-\tfrac83v_3=j^2$. Conversely each $j\neq0$ with $j^2=\Delta$ determines $h=\tfrac34(L-j)$, $u_1=h/j$, $u_2=v_4/(2j)-u_1$ and, through the stage, a unique source point. This proves (1).

(2) A partition of $5$ has at most $5$ simple roots, and exactly $4$ simple roots would force a fifth simple root, so $4$ is not a size. Write a monic quintic with $s^4$-coefficient $1$; membership in the family $\{P\}$ is the single relation $[s^0]P-[s^2]P=6$. For $(5)$: $P=(s+\tfrac15)^5$ violates it. For $(3,2)$: $P=(s-\rho)^3(s-\sigma)^2$ forces $\sigma=-\tfrac{1+3\rho}2$ and the relation becomes $h(\rho)=0$ (identity $[s^0]P-[s^2]P-6=-\tfrac34h(\rho)$, checked symbolically); $h$ is squarefree and irreducible over $\mathbb Q$ and $h(-\tfrac15)\neq0$, so there are five complex $\rho$ with $\rho\neq\sigma$, each giving one target curve $c\in\mathbb C^\times$ (the map $Y\mapsto(A,B,D)$ is an affine isomorphism and the multiplicity-three root determines $\rho$). For the other partitions: $s^5+s^4+6$, $s^2(s-1)(s^2+2s+6)$ and $(s+1)^3(s^2-2s-\tfrac12)$ satisfy the relation and have partitions $(1^5),(2,1^3),(3,1^2)$. For $(2,2,1)$ take $P=s^2(s-r)^2(s+1+2r)$ and for $(4,1)$ take $P=(s-r)^4(s+1+4r)$: both have $s^4$-coefficient $1$, and the relation becomes $-2r^3-r^2-6=0$, respectively $4r^5+r^4-20r^3-6r^2-6=0$; the resultants of the irreducible factors of these polynomials with the coincidence loci $r$, $3r+1$, $2r+1$, respectively $5r+1$, are non-zero, so every root $r$ gives exactly that partition. (These two partitions give size $1$ with $c\neq0$ at algebraic targets; size $1$ also occurs at rational boundary targets with $\Delta=0$.) Sizes $0,1,2,3,5$ therefore occur, and no other size.

(3) $P$ has the five rational roots $-\tfrac52,-1,-\tfrac12,1,2$ at this target; we construct the five source points by the reconstruction formulas and verify by exact substitution into the expanded $F_4$ that each maps onto the target and that they are distinct. $\blacksquare$

*Remark.* $\Delta=0$ is a rational quadric hypersurface in $\{c=0\}$; so over $\mathbb Q$ the boundary fibre has $3$ rational points exactly when $\Delta$ is a non-zero rational square and $1$ otherwise.

## 4. The map $F_5$

Let $Y^\ast=(\tfrac{23}{58},\tfrac{1709}{9280},\tfrac{1409}{37120})$ (the unique target of [1, §8] whose sweep fibre is one point). For a target with $c\neq0$ put $Y=(cv_2,c^2v_3,c^3v_4)$, $d=29(Y-Y^\ast)$ and
$$A=d_1,\quad B=d_2-\tfrac14d_1,\quad C=d_3-\tfrac14d_2-\tfrac3{20}d_1,$$
$$H=A+80t^3,\quad K=C-32t^5-At^2,\quad U=\tfrac1{120}(20t^4+At-B),\quad R=K^2-H^2U .$$
$R$ has degree $10$ with leading coefficient $-\tfrac{128}3$ for every target.

**Lemma 4.1.** With $g'=29\gamma$ and $b=w_2-\tfrac{17}{80}-\tfrac14t$, $t=w_1-\tfrac14$, the sweep equations $S=Y$ are
$$A=g'+160t^3-240bt,\qquad B=g't+60t^4-120b^2,\qquad C=g'b-240b^2t+240bt^3-48t^5,$$
with Jacobian determinant $g'^2$ in $(g',t,b)$. Substituting $b=u+t^2$, $g'=H+240tu$ they become $u^2=U$ and $Hu=K$. (Symbolic identities.)

**Theorem B.** (1) For $c\ne0$ the number of preimages is
$$N=\#\{t:\ R(t)=0,\ H(t)\neq0,\ H^2+240tK\neq0\}\ +\ 2\,\#\{t:\ H(t)=K(t)=0,\ t\,U(t)\neq0\}.$$
For $c=0$ put $m=\tfrac{51}{29}$ and $\Theta=v_2^3-3m\,v_2v_3+3m^2v_4$; the number of preimages is $1$ if $\Theta=0$ and $4$ if $\Theta\neq0$, and over a field $k$ of characteristic zero it is $1+\#\{j\in k^\times: j^3=\Theta\}$.

(2) The complex fibre sizes are exactly $0,4,7,10$ for $c\neq0$ and $1,4$ for $c=0$, so $\{0,1,4,7,10\}$ in all. Let $\mathcal C\subset\mathbb A^3_{A,B,C}$ be the image of $\{g'=0\}$, the surface parametrised by $(t,b)\mapsto(160t^3-240bt,\ 60t^4-120b^2,\ -240b^2t+240bt^3-48t^5)$. Then $N=10$ off $\mathcal C$, and on $\mathcal C$, up to the weighted scaling $(A,B,C)\mapsto(\lambda^3A,\lambda^4B,\lambda^5C)$ (which preserves $N$):

| target $(A,B,C)$ | $N$ |
|---|---:|
| $(0,0,0)$, i.e. $Y=Y^\ast$ | $0$ |
| $(0,-120,0)$ | $4$ |
| $T(z)=(80(2-3z),\ 60(1-2z^2),\ -48(1-5z+5z^2))$, $z=1$ or $p_4(z)=0$ | $4$ |
| $T(z)$, all other $z\in\mathbb C$ (including $p_3(z)=0$) | $7$ |

where $p_3=125z^3-243z^2+156z-33$, $p_4=480z^4-480z^3-429z^2+648z-194$ (both irreducible over $\mathbb Q$). In particular size $0$ occurs exactly on the curve $\{(c,Y^\ast_1/c,Y^\ast_2/c^2,Y^\ast_3/c^3)\}$, and sizes $1$ and $4$ occur on $c=0$.

(3) The naive rule "number of simple roots of $R$" is wrong in general: at a root of $p_3$ it gives $5$ while the fibre has $7$ points (a double root of $R$ with $H=K=0$ carries two points), and at $(A,B,C)=(-80,-180,-48)$ it gives $8$ while the fibre has $10$ points ($R$ has $9$ distinct roots; two points share the same $t$).

*Proof.* (1) By Lemma 4.1 the preimages correspond to the pairs $(t,u)$ with $u^2=U$, $Hu=K$ and $g'=H+240tu\neq0$. If $H(t)\ne0$ then $u=K/H$, $t$ is a root of $R$ and $g'=(H^2+240tK)/H$. If $H(t)=0$ then $K(t)=0$, $u=\pm\sqrt{U}$ and $g'=240tu$, which is non-zero for both signs exactly when $tU\neq0$. Counting distinct roots gives $N$. Boundary: on $x=0$ the map is triangular in $(y,z,t)$ ($v_2=y$, $v_3=-z-\tfrac{1437}{1682}y^2$, $v_4$ linear in $t$ with coefficient $-\tfrac{7804480}{1414562}$), one point. On $\gamma=0$, $x\neq0$ with $t=\gamma u_1$, $a=\gamma^2u_2$, $j=1/x$, $h=u_1j$, $k=u_2j^2$, cancellation gives
$$v_2=j+mh,\qquad v_3=jh+mk,\qquad v_4=-\tfrac m3h^3+v_2k,$$
whence $j^3=v_2^3-3mv_2v_3+3m^2v_4=\Theta$; each $j\neq0$ with $j^3=\Theta$ gives a unique $(h,k)$ and a unique source point.

(2) The map $(g',t,b)\mapsto(A,B,C)$ is finite ($t$ is integral by $R$, then $u,b,g'$), between smooth varieties of dimension three, hence flat, so every fibre has length $10$, the generic degree. A point with $g'\neq0$ is unramified (the Jacobian is $g'^2$) and has length one; so $N=10-$ (length contributed by points with $g'=0$), and $N=10$ off $\mathcal C$. The identity $\deg R=10$ with constant leading coefficient gives finiteness. Every point of $\mathcal C$ has a preimage with $g'=0$ and by the weighted homogeneity of the system (weights $1,2,3$ on $t,b,g'$ and $3,4,5$ on $A,B,C$) can be scaled to $t=1$ (target $T(z)$, $z=b$), or to $t=0,b=1$ (target $(0,-120,0)$), or is the origin. Along $T(z)$, $R$ is divisible by $(t-1)^3$ and $Q=-\tfrac3{128}R/(t-1)^3$ is monic of degree seven with $Q(1)=-900(z-1)^3$ and
$$\operatorname{disc}_t Q=\kappa\,(z-1)^6\,p_3(z)^2\,p_4(z)^2$$
(exact computation; $\kappa$ a non-zero rational). For $z\notin\{1\}\cup\{p_3p_4=0\}$ the polynomial $Q$ is squarefree and does not vanish at $1$, so $R$ has the pattern $(3,1^7)$; here $H(1)=240(1-z)\neq0$, any root with $H=K=0$ would be a multiple root, so $N=7$. At $z=1$, and at roots of $p_3$, $p_4$, the number $N$ is computed from the formula in (1) exactly, in $\mathbb Q$ and in the number fields $\mathbb Q[z]/(p_3)$, $\mathbb Q[z]/(p_4)$: $N=4,7,4$. At $(0,-120,0)$: $R=t^6(t^4+150)\cdot c$ and $N=4$; at the origin $R=-\tfrac{128}3t^{10}$, $H=K=0$ only at $t=0$, $tU=0$ there, so $N=0$. (3) is the same computations. $\blacksquare$

## 5. Monodromy of the ten sheets of $F_5$

Let $K=\mathbb Q(A,B,C)$ and let $R\in K[t]$ be as above (after dividing by its leading coefficient). By Lemma 4.1 the function field of the source $\mathbb A^3_{g',t,b}$ is $K(t)$ (since $u=K/H$ and $g'$ are rational in $t$), and the map has degree $10$, so $R$ is the minimal polynomial of $t$ over $K$; it remains irreducible over $\bar{\mathbb Q}(A,B,C)$ because the source is geometrically integral. Let $L$ be its splitting field, $\Gamma=\operatorname{Gal}(L/K)$ (arithmetic group) and $G=\operatorname{Gal}(L/k K)$ with $k=L\cap\bar{\mathbb Q}$ (geometric group).

**Theorem E.** (1) $\Gamma=S_{10}$, $G=A_{10}$ and $k=\mathbb Q(\sqrt6)$.

(2) Let $\mathcal T=(1,\tfrac{23}{58},-\tfrac{17491}{9280},-\tfrac{79231}{37120})$ (the target with $(A,B,C)=(0,-60,-48)$). Its sheet polynomial is $f(t)=t^{10}+75t^6-72t^5-54$, and $\operatorname{Gal}(f/\mathbb Q)=S_{10}$. For every prime $p\notin\{2,3,5,29\}$ the number of preimages of $\mathcal T$ in $\mathbb F_p^4$ under the reduction of $F_5$ equals the number of roots of $f$ in $\mathbb F_p$. Consequently the set of primes $p$ for which $\mathcal T$ has no $\mathbb F_p$-preimage has Dirichlet density $D_{10}/10!=16481/44800$, where $D_{10}=1334961$ is the number of derangements of ten letters; the density of exactly $k$ preimages is $\binom{10}{k}D_{10-k}/10!$.

*Proof.* (a) *The discriminant.* With $R_{120}=120R=120K^2-H^2(20t^4+At-B)$ (leading coefficient $-5120$, a constant) exact computation in $\mathbb Z[A,B,C]$ gives
$$\operatorname{disc}_tR_{120}=2^{77}\,3^{9}\,5^{8}\;f_5(A,B,C)^2\,f_{10}(A,B,C)^2$$
with $f_5,f_{10}\in\mathbb Z[A,B,C]$ irreducible of total degrees $5$ and $10$. The discriminant of the monic polynomial differs by the square $(-5120)^{18}$. Its square class in $\mathbb Q^\times$ is that of $2^{77}3^9=6\cdot(\text{square})$, i.e. $6$. So $\sqrt6\in L$ and $\Gamma\not\subset A_{10}$, whereas $G\subset A_{10}$ since the discriminant is a square in $\bar{\mathbb Q}[A,B,C]$.

(b) *The specialisation.* At $(A,B,C)=(0,-60,-48)$ one finds $R_{120}=-5120f(t)$; $f$ is separable ($\operatorname{disc}f=2^{21}3^{27}5^{22}$). Modulo $31$ it is irreducible (a ten-cycle) and modulo $7$ it factors as $(1,2,7)$, so the square of this Frobenius element is a $7$-cycle. The group $\operatorname{Gal}(f/\mathbb Q)\le S_{10}$ is transitive (ten-cycle). It is primitive: a block system would have blocks of size $2$ or $5$, i.e. $5$ or $2$ blocks; an element of order $7$ would act trivially on the set of blocks (neither $S_5$ nor $S_2$ has an element of order $7$) and so would preserve each block, which is absurd since it has a $7$-cycle and blocks have at most $5$ points. By Jordan's theorem a primitive group of degree $n$ containing a cycle of prime length $\ell\le n-3$ contains $A_n$; here $n=10$, $\ell=7$. The ten-cycle is odd. Hence $\operatorname{Gal}(f/\mathbb Q)=S_{10}$. The specialised group is a subgroup of $\Gamma$ (specialisation of a separable monic polynomial over a polynomial ring), so $\Gamma=S_{10}$.

(c) *Geometric and constant field.* $G$ is normal in $\Gamma=S_{10}$, transitive (geometric irreducibility of $R$) and contained in $A_{10}$ by (a); the normal subgroups of $S_{10}$ are $1,A_{10},S_{10}$, so $G=A_{10}$. Then $\operatorname{Gal}(k/\mathbb Q)=\Gamma/G=\mathbb Z/2$, and $\sqrt6\in k$, so $k=\mathbb Q(\sqrt6)$. This proves (1).

(d) *The density.* For $p\notin\{2,3,5,29\}$ the stage and its inverse have $p$-integral coefficients, Lemma 4.1 holds over $\mathbb F_p$, and $p\nmid\operatorname{disc}f$ (only $2,3,5$ divide it). Then $f$ is separable mod $p$, so every root is simple, no point has $H=K=0$ (that would give a double root), and by Theorem B(1) the number of $\mathbb F_p$-points over $\mathcal T$ is the number of $\mathbb F_p$-roots of $f$. By Chebotarev's theorem the proportion of primes at which the Frobenius class is a derangement is $D_{10}/10!$, and $D_{10}/10!=1334961/3628800=16481/44800$. $\blacksquare$

Computational support, not part of the proof: the brute-force count of $\mathbb F_p$-preimages of $\mathcal T$ over all of $\mathbb F_p^4$ equals the number of roots of $f$ for $p=7,11,13,17,19,23$; and among the 6011 good primes below $60000$ the proportion with no root mod $p$ is $2236/6011=0.372$, against $16481/44800=0.368$.

## 6. The map $F_7$

For a target $(c,p,q,r,s)$ with $c\neq0$ put $Y=(A,B,C,D)=(cp,c^2q,c^3r,c^4s)$ and
$$b(t)=D-3Bt^2+2At^3-t^4,\quad a(t)=C-2Bt+At^2-t^3-t^2b(t),\quad R_Y(t)=a^2+a+tb+t^3+At-B ,$$
a monic polynomial of degree $12$.

**Theorem C.** (1) For $c\ne0$ the fibre has as many points as $R_Y$ has simple roots, i.e. $12-2\deg g+\deg\gcd(g,R_Y'')$ with $g=\gcd(R_Y,R_Y')$. For $c=0$ the fibre has $2$ points if $p\neq0$ and $1$ point if $p=0$ (over any field of characteristic zero).

(2) Size $11$ does not occur. Each of the sizes $4,5,6,7,8,9,10,12$ occurs at some complex target with $c\ne0$.

(3) If $(cp,c^2q,c^3r,c^4s)$ is integral at a place above $2$, then the size is at least $4$.

(4) *(Reported, not re-derived.)* No complex target with $c\neq0$ has fewer than four preimages; hence the complete spectrum of $F_7$ is $\{1,2,4,5,6,7,8,9,10,12\}$, with $1,2$ on the boundary. This is the main result of an internal note by Codex agents; we re-ran its replay scripts (they pass) but have not re-derived its argument (a long case analysis of marked multiple roots, with a modular discriminant computation at $65521$ and exceptional slices), so (4) is not claimed here as proved.

*Proof of (1)–(3).* The sweep equations are triangular: $\gamma=Y_1-X_1$ and $G_{i+1}=Y_{i+1}-t^{i}Y_1$ give $b=b(t)$, $a=a(t)$, and the remaining equation is $R_Y(t)=0$; moreover $\gamma(t)\equiv R_Y'(t)$ modulo $R_Y$ and $S(\gamma,t,a(t),b(t))=Y$ holds modulo $R_Y$ (symbolic identities). So a root gives a sweep solution with $\gamma\neq0$ iff it is simple, and it lifts to one source point (the stage has the explicit polynomial inverse $v_1,v_2$ from $(u_3,u_2)$, then $v_3$ from $u_1$, then $v_4$ from $\gamma$). For $c=0$, the chart $x=0$ is triangular with diagonal $(1,61,-103,-19)$, one point. On $\gamma=0$ put $j=1/x$: the cancelled outputs are $p=j$, $q=j^2u_1$, $r=j^3(u_1^3+u_1^2+u_2)$, $s=j^4(u_1^4+u_1^3+u_3)$, so $j=p$ is forced and $u_1,u_2,u_3$ are then determined: a second point iff $p\neq0$, and it is unique. This proves (1).

(2) A multiple root of $R_Y$ has multiplicity $\ge2$, so $12-\sum m_j=11$ is impossible. For existence, for each multiplicity pattern $\mu=\{m^{k_m}\}$ with excess $d=\sum(m-1)k_m\le4$ we exhibit a prime $p$ and a target modulo $p$ at which $R_Y$ has exactly the pattern $\mu$ (all $m<p$), and prove that it lifts to characteristic zero. Write $R_Y=\prod_{m}H_m^m$ with $H_m$ squarefree monic ($m\ge1$) and coprime; the unknowns are the coefficients of the $H_m$ and the target coordinates, there are $16-d$ of them and $12$ coefficient equations; holding $4-d$ unknowns at their residues the system is square. Its Jacobian determinant is invertible modulo $p$ in each row below. By Hensel's lemma the point lifts to a zero in $\mathbb Z_p$ of a square system with invertible Jacobian, so its coordinates are algebraic over $\mathbb Q$; the lifted $R_Y$ has marked factors $H_m^m$ with the same degrees, so its excess is at least $d$; it is at most $d$ because the degree of $\gcd(R_Y,R_Y')$ can only increase under reduction. Hence the pattern is exact and the size is $12-\sum mk_m$.

| size | pattern | $p$ | $(A,B,C,D)\bmod p$ | unknowns held fixed |
|---:|---|---:|---|---|
| 10 | $(2)$ | 7 | $(0,0,2,2)$ | $H_2[0],V[0],V[1]$ |
| 9 | $(3)$ | 7 | $(0,0,2,6)$ | $H_3[0],V[0]$ |
| 8 | $(2,2)$ | 7 | $(0,1,1,5)$ | $H_2[0],H_2[1]$ |
| 7 | $(3,2)$ | 7 | $(1,4,6,3)$ | $H_3[0]$ |
| 6 | $(2,2,2)$ | 7 | $(1,2,0,4)$ | $H_2[0]$ |
| 5 | $(3,2,2)$ | 13 | $(11,11,8,8)$ | none |
| 4 | $(2,2,2,2)$ | 7 | $(6,6,1,0)$ | none |

($V=H_1$.) Size $12$ is the squarefree case (e.g. a rational target, §7). Rational witnesses: $Y=(0,0,-1,0)$ has the triple root $0$ and size $9$; $Y=(-9,0,-1,9)$ has one double root and size $10$; $Y=0$ has the quintuple root $0$ and size $7$ (as in [1, §4.6]).

(3) In characteristic two $R_Y'\equiv b(t)+A\equiv t^4+Bt^2+D+A$, which is monic of degree four (symbolic identity). If $Y$ is integral at a place above $2$, then the monic polynomial $\gcd(R_Y,R_Y')$ over $\bar{\mathbb Q}$ has integral coefficients there and its reduction divides $R_Y'$ mod $2$, so $d=\deg\gcd(R_Y,R_Y')\le4$. A multiple root has multiplicity $m\le 1+d$ and the number of multiple roots is at most $d$, so $\sum m_j\le 2d\le 8$ and the size is at least $4$. $\blacksquare$

## 7. A degree-13 member of the family

Take Gao's curve-type construction [1, Thm 4.11, $n=5$, $c=1$] with transverse coordinates $e=a+t^3+t^2b$, $l=b+t^4$ (Jacobian one in $(a,b)$), but with the free potential
$$G_2=f(t)+te+l,\qquad f(t)=t^{13}-10t^3+9t^2,\qquad G_3=2tG_2+e,\quad G_4=3t^2G_2+l,$$
$X_1=-\det\partial(G_2,G_3,G_4)/\partial(t,e,l)=8te+8l\,t-e+8t^{14}-13t^{12}-80t^4+72t^3+30t^2-18t$, $X_{i+1}=G_{i+1}+t^iX_1$. Put $t=\gamma h$, $e=\gamma^3k$, $l=\gamma^4m$ and $E_i=S_i/\gamma^i$ (polynomials, vanishing at $(\gamma,h,k,m)=(1,1,0,0)$ with $\det dE=1$). The stage is $(\gamma,h,k,m)^T=(1,1,0,0)^T+L\eta$, with $L=(dE)^{-1}$ having rows $(-446,674,-113,-114)$, $(442,-668,112,113)$, $(1,-2,1,0)$, $(2,-3,0,1)$ and $\eta=(v_1,\ v_2,\ v_3-20448532v_1^2,\ v_4+419214679911064v_1^3-20245184v_1^2+61185520v_1v_2)$, $v=(xy,x^2z_1,x^3z_2,x^4z_3)$, the four correction coefficients being the unique solution of the weight-by-weight divisibility conditions $x^{i+1}\mid E_i\circ$ stage (solved by our script). Let $\Phi_{13}=(\gamma x,E_1/x,\dots,E_4/x^4)$. To our knowledge this map does not occur in [1].

**Theorem D.** $\Phi_{13}:\mathbb C^5\to\mathbb C^5$ is a polynomial map with Jacobian determinant identically $1$. For a target $(c,p,q,r,s)$ with $c\ne0$ put $A=cp$, $B=c^2q$, $K=c^3r$, $L_0=c^4s$ and
$$R=t^{13}+u\,t^3+v\,t^2+w\,t+z,\qquad (u,v,w,z)=(3A-10,\ 9-5B,\ A+K,\ L_0-B).$$
The fibre has as many points as $R$ has simple roots. For $c=0$ it has $3$ points if $p^2+36q\neq0$ and $1$ otherwise. The complex fibre sizes are exactly $0,7,8,9,10,11,13$ for $c\neq0$ and $1,3$ for $c=0$, hence $\{0,1,3,7,8,9,10,11,13\}$. Size $0$ occurs only on the curve $(u,v,w,z)=0$, i.e. $(A,B,K,L_0)=(\tfrac{10}3,\tfrac95,-\tfrac{10}3,\tfrac95)$.

*Proof.* The determinant is that of the stage ($\det L=1$, the correction part is unipotent) times the factors in the chain $x^{10}\cdot\gamma^8\cdot\gamma^2\cdot(\gamma x)^{-10}=1$, where the sweep determinant in $(\gamma,t,e,l)$ is $\gamma$ (symbolic identity). The fibre reduction is that of §6: $e=K-2Bt+At^2$, $l=L_0-3Bt^2+2At^3$ and $R=f+te+l+At-B$, which is the displayed polynomial, with $\gamma\equiv R'$ modulo $R$ (symbolic). Now $13R-tR'=10ut^3+11vt^2+12wt+13z=:\Lambda$ is divisible by $\gcd(R,R')$, so $\deg\gcd(R,R')\le3$ unless $\Lambda=0$, i.e. $R=t^{13}$ (size $0$). So the multiplicity patterns are $(2),(3),(2,2),(4),(3,2),(2,2,2)$ with sizes $11,10,9,9,8,7$. All occur: rational witnesses $t^{13}-1$ ($13$), a double root ($11$), a triple root ($10$), two double roots ($9$) and a quadruple root ($9$) are obtained by solving linear equations in $(u,v,w,z)$; sizes $8$ and $7$ by the Hensel certificates of §6 with $(u,v,w,z)\bmod p=(2,1,10,1)$, $p=11$, pattern $(3,2)$ and $(10,1,4,5)$, $p=11$, pattern $(2,2,2)$. The boundary chart $\gamma=0$ gives $p=j-18H$, $q=jH-9H^2$, so $j^2=p^2+36q$; each $j\neq0$ gives one point. $\blacksquare$

## 8. Exact checks

All scripts are in `checks/` (published with this note). Each prints its parameters and a final `PASS`/`FAIL` and exits non-zero on failure; `run_all.py` runs the four and prints `RESULT: PASS`. They use exact rational arithmetic, number-field arithmetic, exact integer linear algebra, and modular arithmetic; no floating point.

* `check_f4.py` rebuilds $F_4$ from Gao's data; verifies degrees and Jacobian, every symbolic identity of §3, the five-point rational fibre, the multiplicity analysis, the two boundary charts; $200$ exact rational targets (sizes met: $1$ (12 targets), $2$ (58), $3$ (70), $5$ (60)) in which the gcd formula is compared with an exact factorisation count and every rational simple root is lifted to an exact preimage; and the brute-force fibre sizes of $F_4$ over all $p^4$ targets for $p=7,13$ against the sweep prediction.
* `check_f5.py`: Lemma 4.1, finiteness, the critical family and its discriminant factorisation (flint multivariate arithmetic), the counts $7,4,7,4$ in $\mathbb Q$ and in $\mathbb Q[z]/(p_3)$, $\mathbb Q[z]/(p_4)$ (own number-field gcd code), the boundary identities, $200$ exact rational targets (interior sizes met: $0$ (4 targets), $4$ (10), $7$ (50), $10$ (96); boundary: $1$ (16), $4$ (24)), an independent count by a saturated Gröbner basis at $28$ rational targets, brute force over all targets for $p=7,11,13$, the generic discriminant, the specialisation Frobenius types for primes below $200$, the derangement density and the preimage counts at $\mathcal T$ for $p\le23$.
* `check_f7.py`: polynomiality and Jacobian of $F_7$ (symbolic divisibility, determinant at random points, sweep determinant $\gamma$), the triangular reduction, six exact lifts, $200$ exact rational targets (interior sizes met $7$ (3), $9$ (3), $10$ (66), $12$ (80); boundary $1$ (15), $2$ (33)), the characteristic-two identity, the Hensel certificates of the table in §6, and brute force over all $p^5$ targets for $p=7$ ($16807$) and $p=11$ ($161051$).
* `check_deg13.py`: the stage coefficients, polynomiality, Jacobian, the fibre reduction and $\Lambda$, rational witnesses and certificates, $200$ rational targets, brute force over $p^5$ targets for $p=7,11$.

We also re-ran the eight replay scripts that accompany the internal $F_7$ note (square-divisor exclusion, special positions, triple-slice norm, discriminant reconstruction at $420$ bits, branch-order and modular spectrum computations, the quintuple census, characteristic-two bound); all pass in our environment. They concern (4) of Theorem C and are not part of what is proved above.

## Status and scope

*Hand proofs.* Theorems A, B, C(1)–(3), D and E are hand proofs resting on symbolic identities that the scripts verify exactly; the imported inputs are: Gao's construction and the dictionary [1, Lemma 4.3, Prop. 4.13] (we re-derived the fibre reductions but did not re-prove the lifting lemma), Jordan's theorem on primitive groups containing a cycle of prime length, Chebotarev's theorem, the specialisation lemma for Galois groups, Hensel's lemma and miracle flatness. *Exact computations.* The discriminant factorisations, the counts at algebraic targets, the Hensel certificates and the sample of $200$ rational targets per map are exact computations; the samples support but do not prove the classifications; the proofs are the hand arguments above. The brute-force checks over finite fields verify the lifting dictionary and the boundary formulas in characteristic $p$ for small $p$. *Not proved here.* Theorem C(4): the absence of fibres with fewer than four points for arbitrary complex targets; only targets that are $2$-integral are covered (C(3)). The classification of $F_6$ and the geometric monodromy of $F_4$ and $F_7$ are not treated. *Lean.* Nothing in this note is Lean-checked. *Review.* The review so far is internal: AI research agents (earlier derivations by OpenAI Codex agents; the present re-derivation and all checks by an Anthropic Claude agent working from Gao's paper). No outside specialist has reviewed it. *Prior work.* The maps and the dictionary are Gao's [1]; the five-point fibre of $F_4$ and the empty fibre of $F_5$ over $Y^\ast$ are due to [3] (the latter also follows from [1, §8]); we claim only what we have not found in the literature: the full rule and size sets above, the corrected counting rule for $F_5$, the degree-13 member, the monodromy and the density. Priority is not established.

*AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## References

1. S. Gao, *Counterexamples to the Jacobian conjecture in dimensions greater than two*, arXiv:[2608.00222](https://arxiv.org/abs/2608.00222) (v2, 4 November 2026), Sections 4, 7, 8, 10, 11.
2. A. Gallagher, *An infinite family of counterexamples to the Jacobian Conjecture in dimension three: every generic fibre degree $n\ge3$ occurs*, Zenodo, doi:[10.5281/zenodo.21479195](https://doi.org/10.5281/zenodo.21479195); and the explainer at [jacobianfun.org](https://jacobianfun.org/jacobian-explained).
3. Korea Superintelligence Labs (Machina Mathematica), *Exact fibers of the Keller counterexamples $F_4$, $F_5$ and $F_6$*, [ideosphere.ai/papers/keller-fibers](https://ideosphere.ai/papers/keller-fibers).
4. D. Kiselev, *A tangent-line proof for Alpöge's map* (Paper 03), this repository.
5. D. E. Speyer, *The geometry and structure of Gallagher's counterexamples to the Jacobian conjecture*, note, 23 July 2026.
6. C. Jordan, *Sur la limite de transitivité des groupes non alternés*, Bull. Soc. Math. France 1 (1873), 40–71.
