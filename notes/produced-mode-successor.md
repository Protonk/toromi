# When the produced mode enters a second product

Start the unforced periodic fluid once, at $a=(\cos 2z,\cos x,\cos y)$ with viscosity one. At physical time $\tau=2^{-15}$ its signed Fourier pair at $K=(1,1,2)$ is known. Ask what this pair does to $\ell=K+(0,1,0)$. Read $Q(f)=\operatorname{Im}(\widehat f_y(\ell)-\widehat f_z(\ell))$. Both components refer to the original fixed coordinates. All norms use normalized volume. [Frozen promise](../spec/produced-mode-successor.md) · [First physical interval](three-shear-interval.md)

**Result.** Put $d=\tau^3=2^{-45}$. For every initial state $v$ in the joint record below and its unforced solution $z$ with $z(0)=v$,
\[
 Q(z(s))-e^{-9s}Q(v)\ \ge\ s\tau^2/64>0
 \qquad (0<s\le d).
\]
Throughout $[0,d]$, the terms containing at least one of $\pm K$ contribute at least $\tau^2/10$ to $Q(B(z,z))$. In particular this holds for $z(s)=u(\tau+s)$ in the original IVP. The full reference happens to vanish at $\ell$. The argument permits either sign of the actual incoming reading there. Smooth existence extends separately to absolute time $3\tau$. The estimate for participation ends at $\tau+d$. [Claims and proof levels](../CLAIMS.md#the-produced-mode-enters-a-second-product)

## Which endpoint can the verifier use?

Write $U= a+\tau J_1+\tau^2J_2/2$ and $\varepsilon=(1264/3)\tau^3$. Receive the physical time, this polynomial, and a real, mean-zero transverse field $v$ constrained by
\[
 \|v-U\|_2\le\varepsilon,\qquad |v-U|_3\le\rho,
 \qquad \sum_k2^{|k|_1}|v_k|_2\le16,\qquad
 \|v_K-U_K\|_2\le\varepsilon,\quad
 |\operatorname{Re}v_{K,3}-\tau^2/8|\le\varepsilon .
\]
Here $|\cdot|_j$ is the homogeneous Sobolev norm. The last vector norm is in $\mathbb C^3$. The first episode proves the weighted and $L^2$ bounds for the actual $u(\tau)$ and gives smooth existence through $2\tau$. For a fresh receiver the constraints define a set of fields. Exponential summability implies spatial smoothness. The vector coefficient and signed entries follow from Parseval and remain available to the receiver. [Endpoint record](../experiments/three-shear/README.md#endpoint-record)

There are 38 nonzero signed keys of $U$, all with $|k|_1\le5$. Split at $|k|_1=32$. On the inner region $|k|_2^3\le 32^3$. On the outer region the reference vanishes. For a general cutoff $N$ containing the reference, the outer $\ell^2$ norm is at most the sum over the **same signed keys** of $|k|_2^3|v_k|_2$. Each term is bounded by $2^{|k|_1}|v_k|_2\sup_{m\ge N+1}(m^3/2^m)$ because $|k|_2\le|k|_1$. The sum already counts every key with the same shell radius. For $m\ge4$, $(1+1/m)^3\le(5/4)^3<2$. Thus at $N=32$ the supremum is $33^3/2^{33}$, and
\[
 \rho=32^3\varepsilon+16\,33^3/2^{33}
     =108443/1610612736 < 1/10000 .
\]
This conversion applies to infinite arrays. The normalized coefficient extraction for the reference is proved against the Fourier integral. [Lean endpoint conversion](../formal/Toromi/EndpointConversion.lean)

To test the Sobolev ball alone, reverse $U_K=U_{-K}=\tau^2(-1,-1,1)/8$ at both keys, obtaining $W$. Its squared distance in $H^3$ is $2\cdot6^3\cdot3\tau^4/16=81\tau^4$ and $9\tau^2<\rho$. The squared $L^2$ distance is $3\tau^4/8>\varepsilon^2$. Both polynomials are real, transverse and mean-zero and have identical energy at every wavevector. The third reading at $K$ changes sign. So does their instantaneous nonlinear reading at $\ell$. This is a pair of compatible states for the coarse ball. The joint record excludes $W$. [Lean witness](../formal/Toromi/ProducedMode.lean) · [Rocq witness](../rocq/Toromi/ProducedMode.v)

## Every route into the second reading

Let $G$ keep the two rows $\pm K$ of $U$, and $H$ contain its remaining rows. $B(a,b)=-\mathbb P((a\cdot\nabla)b)$. Both orderings and the final Leray projection are included. The receiver vector $(0,1,-1)$ has dot product zero with $\ell$ so this particular reading survives the projection. The following expressions are obtained with $U(t)=a+tJ_1+t^2J_2/2$ and evaluated at $t=\tau$ in the certificate.

| Contribution | $Q(B)/t^2$ |
|---|---:|
| $B(G,H)$ | $-(1-t+t^2/4)/16$ |
| $B(H,G)$ | $(1-t+t^2/4)/4$ |
| $B(G,G)$ | $0$ |
| $B(H,H)$ | $3t/4-153t^2/128$ |

The $G,G$ sums can only land at $0,\pm 2K$. In the last row $-1/8$ from $J_1,J_1$ cancels $+1/8$ from $J_2/2,a$. Higher orders remain. At $\tau$ the full reading divided by $\tau^2$ is $25772162925/137438953472$. The tagged pair contribution is $12884508675/68719476736$; the untagged remainder is $3145575/137438953472$. Reversing $G$ gives $-25765871775/137438953472$ for the full reading divided by $\tau^2$. All ten ordered input rows landing at $\ell$ can be printed with the reproducer. The split prices specific terms in a convolution of the actual field. No modes are removed from its equation. [Exact inputs and complete defect](../experiments/produced-mode/successor.json) · [Reproducer](../experiments/produced-mode/reproduce.py)

## How far can the endpoint move?

Use $V(s)=U$ for the entire second reference. Its residual is the constant polynomial $R=-\Delta U-B(U,U)$. Its 202 nonzero signed keys include all 38 center keys and 164 additional ones. The absolute coordinate sums, weighted by $|k|_1^j$, give
\[
 \|\nabla U\|_{\infty,\mathrm{op}}\le5,\quad
 \|R\|_2\le10,\quad |U|_3\le11,\quad |U|_4\le19,\quad |R|_3\le124.
\]
Also $\|U\|_2^2\le3/2$. Each Fourier derivative has Euclidean length multiplier $|k|_2$ and each complex vector norm is bounded by the sum of absolute real and imaginary coordinates. These comparisons account for every tail of the actual solution via its error. [Finite and infinite norm comparisons](../formal/Toromi/EndpointConversion.lean)

On every smooth prefix, let $F=\|z-U\|_2^2$. Periodic integration by parts, solenoidality and the real inner product remove pressure and transport by $z$. Thus
\[
 F'/2+\|\nabla(z-U)\|_2^2 =
 -\langle z-U,((z-U)\cdot\nabla)U\rangle-\langle z-U,R\rangle.
\]
In particular $F'\le 10F+20\sqrt F$. Set $h(s)=\varepsilon+11s$, including the full incoming mismatch. For $0\le s\le2\tau$, $0<h(s)<1/5$. At $F=h^2$ one has $10h^2+20h<22h=(h^2)'$. Comparison on each prefix gives $\sqrt F\le h$. This works at zero error. For the announced interaction, $h(d)/\tau^2=1297/98304<1/75$. [Real comparison](../formal/Toromi/SuccessorBudget.lean)

## The smallest comparison needed by this receiver

Write $E=\|z-U\|_2$. For each $p+q=\ell$, transversality gives $z_p\cdot q=z_p\cdot\ell$. The norm of the resulting scalar bilinear form on an ordered pair is at most $|\ell|_2\sqrt2<9/2$. Cauchy–Schwarz on $p\mapsto\ell-p$ gives an absolutely convergent full sum. Expand about $U$ to obtain
\[
 |Q(B(z,z))-Q(B(U,U))|\le(9/2)(2\|U\|_2+E)E\le(45/4)E .
\]
The last step uses $\|U\|_2\le123/100$ and $E\le\tau^2/75$. This calculation bounds unknown interactions from every key.

The only partners of $K,-K$ at $\ell$ are $b=(0,1,0)$ and $c=(2,3,4)$, respectively. In the reference $|U_b|_2\le1/2$, $U_c=0$, and $|U_{\pm K}|_2\le\tau^2$. Each vector coefficient of the error has norm at most $E$. Expanding each ordered product in these four slots bounds the error in their sum by $9(1/2+2\tau^2+2E)E\le5E$. Both the reference total and the tagged sum are at least $(3/16-1/1000)\tau^2$. Subtracting the two error allowances gives, respectively, the pointwise bounds $\tau^2/32$ and $\tau^2/10$. The pair even decides the direction of the complete instantaneous reading in an algebraic comparison. Reverse just $\pm K$ in a copy of $z(s)$ and in the center. This preserves their $L^2$ distance. The complete flipped center has reading at most $-(3/16-1/1000)\tau^2$, so the same $45E/4$ allowance gives a flipped rate at most $-\tau^2/32$. This holds at every announced time for every incoming field. The copied snapshot is used to evaluate a vector field once. Only $z$ evolves in the proof. [Uniform sign-reversal test](../formal/Toromi/FlipDiagnostic.lean) [Full-lattice and four-term proofs](../formal/Toromi/FixedReceiver.lean) · [Finite-to-infinite comparison](../formal/Toromi/FiniteReceiver.lean)

The exact physical reading obeys $q'=-9q+Q(B(z,z))$. Multiplying by $e^{9s}$ and integrating pays for diffusion of both the inherited coefficient and the new production. Since $e^{-9s}\ge1-9s\ge1/2$, the nonlinear gain is at least $s\tau^2/64$. The explicitly attributed part of the same Duhamel integral is at least $s\tau^2/20$. The packet can give this lower bound on the difference even when it does not specify $q(0)$ exactly. [Joined receiver](../formal/Toromi/JoinedInteraction.lean)

## Existence and the state at the other end

For a fresh smooth state in the packet take its maximal strong periodic solution. On each existing prefix the $H^3$ error has upper right slope bounded by $-r+(96\cdot11+64\cdot19)r+96r^2+124$ at its actual distance $r$. The radius $b(s)=\rho+512s$ pays the starting mismatch. It stays below $1/30$ through $2\tau$ and the displayed slope at $b(s)$ is below 200. A comparison on each prefix gives $|z(s)-U|_3\le b(s)$. If the maximal time were at or before $2\tau$, the velocity norm would stay below $11+1/30$ there, contradicting the finite-maximal-time $H^3$ alternative. This proves existence on the closed interval. The strong IVP and this alternative apply at $n=3>1+3/2$ to our mean-zero transverse $H^5$ data and zero force. Normalizing Fourier coefficients multiplies the norm by a fixed constant and preserves unboundedness. Uniqueness joins $z(s)$ from $v=u(\tau)$ to the original fluid wherever the two descriptions overlap. [Strong solution hypotheses, Prop. 3.3](https://arxiv.org/pdf/1104.3832v1) · [Kernel boundary](periodic-stability-kernel.md)

There is also a shorter independent existence proof for the **joint** record. In its exponential Fourier $\ell^1$ norm, transversality moves the advective derivative to the output key, projection is contractive, and the exponential weight is submultiplicative. The heat multiplier costs $1/(2\sqrt w)$ at elapsed time $w>0$ because $2y\le1+y^2\le e^{y^2}$ for $y=|k|\sqrt w$. Integrating gives $\sqrt T$. At $T=2\tau$, the mild map on continuous paths of weighted norm at most 32 sends the ball into radius $16+32^2/128=24$ and has Lipschitz constant $64/128=1/2$. The paper fixed-point, strong continuity, smoothness and uniqueness argument of the opening episode applies to every incoming weighted datum. Thus the same endpoint $3\tau$ can also be justified directly for this narrower record. The $H^3$ argument supplies the additional error profile and continues to apply on its larger admissible ball. [Scalar restart constants](../formal/Toromi/SuccessorBudget.lean) · [Weighted mild proof](three-shear-interval.md)

The executable packet updater stores an exact rational elapsed time $a$. The opening step is $d$; later steps consume half the time remaining before $2\tau$ after receipt. At a later slot the two bounds are $\varepsilon+11a$ and $\rho+512a$. A fresh compatible field can use the rest of either affine budget because comparison starts at that bound and adds the actual elapsed time. The full horizon follows separately from the closed-interval estimate. [Partial-domain procedure](../formal/Toromi/SuccessorProcedure.lean)

At $s=d$ the continuing state is $u(\tau+d)$. It has the same center, $L^2$ radius $\varepsilon+11d$, $H^3$ radius $\rho+512d$, and the signed nonlinear gain relative to its own incoming reading. These two radii also bound the error at each later $s\le2\tau$ with $s$ in place of $d$. The absolute clock at the latter endpoint is $3/32768$, beyond the previously certified $1/16384$. The reference and its defect belong to the verifier. All phases, background waves, polarizations and both new readings come from the one specified datum and its projected equation. The proof chooses the time and where to read. It applies no forcing, reset, spatial dilation or mode deletion.

The next test is whether the signed gain can furnish an input for a specified third product. A difference from inherited heat evolution leaves room for an unknown initial value at $\ell$. Resolving a sign of the absolute coefficient, or proving an interaction that uses its variation directly, requires an additional quantitative comparison. The present certificate gives one second use of $K$ and leaves that distinction visible.
