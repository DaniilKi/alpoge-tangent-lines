# A tangent-line proof for Alpöge’s map

**Daniil Kiselev**

**Abstract.** One change of coordinates exhibits the tangent lines in Alpöge’s example, gives its constant Jacobian, and reconstructs every point of every fibre. We use the sign convention that makes the determinant \(+2\). The map is due to Alpöge, the tangent-sweep explanation to Speyer. Our purpose is a short exposition.

## The map and its tangents

Put \(t=1+xy,\ S=t^2z+y^2(3t+1)\). Work over \(\mathbb C\) and set
\[
(P,Q,R)=(tS,\ y+3xS,\ x^3z+3x^2y-2x).
\]
Direct expansion gives \(x^3 S-t^2R=x(t+1)\). On \(x\ne0\) put \(u=1/x,\ v=t/x=u+y\). Substitution yields
\[
(P,Q)=(v^2+Rv^3,\ 4v+3Rv^2)+u(v,2).
\]
At fixed \(R\) the first vector has derivative \((2+3Rv)(v,2)\). The lines described by varying \(u\) are therefore tangent to that parametrized curve at its regular points. The two columns of the plane Jacobian are \((v,2)\) and \((2+3Rv)(v,2)+u(1,0)\), giving determinant \(-2u\). The change from \((x,y,z)\) to \((u,v,R)\) has determinant \(-x\) by triangularity, so the original determinant is \(2\) on a dense open set, hence everywhere. Direct substitution gives the collision
\[
F(0,1,-4)=F(-2,1,2)=F(2,-1/2,5/4)=(0,1,0).
\]

## Reconstructing every fibre

At a target \((p,q,s)\), elimination gives
\[
H(v)=sv^3+2v^2-qv+2p=0,\qquad u=-H'(v)/2 .
\]
Thus each simple root gives one point with \(x=1/u,\ y=v-u,\ z=(s-3x^2y+2x)/x^3\). Conversely the derivative equation recovers \(Q=q\), and \(H=0\) then gives \(P=p\). The missing chart \(x=0\) contributes exactly \((0,q,p-4q^2)\) when \(s=0\). The fibre count is the number of simple roots plus one if \(s=0\).

For \(s=0\), the quadratic has zero or two simple roots. For \(s\ne0\), the cubic has zero, one or three simple roots. An omitted target requires a triple root, say \(H(v)=s(v-a)^3\). Comparing coefficients gives \(a\ne0\) and
\[
(p,q,s)=(a^2/3,\ 2a,\ -2/(3a)).
\]
Each such target is indeed missed.

**Sources.** [Alpöge’s example and certificate](https://github.com/MMVFIRM/alpoge-fable-jacobian-counterexample). [Gao’s account of the construction and Speyer’s tangent interpretation](https://arxiv.org/abs/2608.00222). The [public fibre audit, Theorem 4.1](https://github.com/shadybrook/jacobian-counterexample-audit/blob/main/paper/main.md) also gives the fibre classification and image.
