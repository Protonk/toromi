# When the produced mode enters a second product

Start the unforced periodic fluid once, at $a=(\cos 2z,\cos x,\cos y)$ with viscosity one. At physical time $\tau=2^{-15}$ its signed Fourier pair at $K=(1,1,2)$ is known. Ask what this pair does to $\ell=K+(0,1,0)$. Read $Q(f)=\operatorname{Im}(\widehat f_y(\ell)-\widehat f_z(\ell))$. Both components refer to the original fixed coordinates. All norms use normalized volume. [Frozen promise](../spec/produced-mode-successor.md) · [First physical interval](three-shear-interval.md)

**Result.** Put $d=\tau^3=2^{-45}$. For every initial state $v$ in the joint record below and its unforced solution $z$ with $z(0)=v$,
$$
 Q(z(s))-e^{-9s}Q(v)\ \ge\ s\tau^2/64>0
 \qquad (0<s\le d).
$$
Throughout $[0,d]$, the terms containing at least one of $\pm K$ contribute at least $\tau^2/10$ to $Q(B(z,z))$. In particular this holds for $z(s)=u(\tau+s)$ in the original IVP. The full reference happens to vanish at $\ell$. The argument permits either sign of the actual incoming reading there. Smooth existence extends separately to absolute time $3\tau$. The estimate for participation ends at $\tau+d$. [Claims and proof levels](../CLAIMS.md#the-produced-mode-enters-a-second-product)

Lean constructs the maximal partial periodic solution from the six signed rows, synthesizes its real velocity and pressure, and recovers the receiver by three normalized period integrals. The final gain theorem takes only $0<s$ and $s\le d$ as hypotheses. Both provers check the finite reference, its entire residual and both orders of each tagged product. [End-to-end declarations](../formal/Toromi/DoubledShear.lean) · [Fresh-record procedure](../formal/Toromi/PeriodicIVP.lean)

## Which endpoint can the verifier use?

Write $U= a+\tau J_1+\tau^2J_2/2$ and $\varepsilon=(1264/3)\tau^3$. Receive the physical time, this polynomial, and a real, mean-zero transverse field $v$ constrained by
$$
 \|v-U\|_2\le\varepsilon,\qquad |v-U|_3\le\rho,
 \qquad \sum_k2^{|k|_1}|v_k|_2\le16,\qquad
 \|v_K-U_K\|_2\le\varepsilon,\quad
 |\operatorname{Re}v_{K,3}-\tau^2/8|\le\varepsilon .
$$
Here $|\cdot|_j$ is the homogeneous Sobolev norm. The last vector norm is in $\mathbb C^3$. The first episode proves the weighted and $L^2$ bounds for the actual $u(\tau)$ and gives smooth existence through $2\tau$. For a fresh receiver the constraints define a set of fields. Exponential summability implies spatial smoothness. The normalized average of the squared spatial error equals its full Fourier square sum. Indeed, the zero coefficient of each squared real component is the sum of its products over $p,-p$, and the two factors are conjugate. Absolute summability justifies this convolution. Bounding one term of the sum gives the full coefficient enclosure at $K$, including its signed third reading. [Endpoint record](../experiments/three-shear/README.md#endpoint-record) · [Normalized integral of the actual error](../formal/Toromi/TorusParseval.lean)

There are 38 nonzero signed keys of $U$, all with $|k|_1\le5$. Split at $|k|_1=32$. On the inner region $|k|_2^3\le 32^3$. On the outer region the reference vanishes. For a general cutoff $N$ containing the reference, the outer $\ell^2$ norm is at most the sum over the **same signed keys** of $|k|_2^3|v_k|_2$. Each term is bounded by $2^{|k|_1}|v_k|_2\sup_{m\ge N+1}(m^3/2^m)$ because $|k|_2\le|k|_1$. The sum already counts every key with the same shell radius. For $m\ge4$, $(1+1/m)^3\le(5/4)^3<2$. Thus at $N=32$ the supremum is $33^3/2^{33}$, and
$$
 \rho=32^3\varepsilon+16\,33^3/2^{33}
     =108443/1610612736 < 1/10000 .
$$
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
$$
 \|\nabla U\|_{\infty,\mathrm{op}}\le5,\quad
 \|R\|_2\le10,\quad |U|_3\le11,\quad |U|_4\le19,\quad |R|_3\le124.
$$
Also $\|U\|_2^2\le3/2$. Each Fourier derivative has Euclidean length multiplier $|k|_2$ and each complex vector norm is bounded by the sum of absolute real and imaginary coordinates. These comparisons account for every tail of the actual solution via its error. [Finite and infinite norm comparisons](../formal/Toromi/EndpointConversion.lean)

On every smooth prefix, let $F=\|z-U\|_2^2$. Periodic integration by parts, solenoidality and the real inner product remove pressure and transport by $z$. Thus
$$
 F'/2+\|\nabla(z-U)\|_2^2 =
 -\langle z-U,((z-U)\cdot\nabla)U\rangle-\langle z-U,R\rangle.
$$
In particular $F'\le 10F+20\sqrt F$. Set $h(s)=\varepsilon+11s$, including the full incoming mismatch. For $0\le s\le2\tau$, $0<h(s)<1/5$. At $F=h^2$ one has $10h^2+20h<22h=(h^2)'$. Comparison on each prefix gives $\sqrt F\le h$. This works at zero error. For the announced interaction, $h(d)/\tau^2=1297/98304<1/75$. [Real comparison](../formal/Toromi/SuccessorBudget.lean)

## The smallest comparison needed by this receiver

Write $E=\|z-U\|_2$. For each $p+q=\ell$, transversality gives $z_p\cdot q=z_p\cdot\ell$. The norm of the resulting scalar bilinear form on an ordered pair is at most $|\ell|_2\sqrt2<9/2$. Cauchy–Schwarz on $p\mapsto\ell-p$ gives an absolutely convergent full sum. Expand about $U$ to obtain
$$
 |Q(B(z,z))-Q(B(U,U))|\le(9/2)(2\|U\|_2+E)E\le(45/4)E .
$$
The last step uses $\|U\|_2\le123/100$ and $E\le\tau^2/75$. This calculation bounds unknown interactions from every key.

The only partners of $K,-K$ at $\ell$ are $b=(0,1,0)$ and $c=(2,3,4)$, respectively. In the reference $|U_b|_2\le1/2$, $U_c=0$, and $|U_{\pm K}|_2\le\tau^2$. Each vector coefficient of the error has norm at most $E$. Expanding each ordered product in these four slots bounds the error in their sum by $9(1/2+2\tau^2+2E)E\le5E$. Both the reference total and the tagged sum are at least $(3/16-1/1000)\tau^2$. Subtracting the two error allowances gives, respectively, the pointwise bounds $\tau^2/32$ and $\tau^2/10$. The pair even decides the direction of the complete instantaneous reading in an algebraic comparison. Reverse just $\pm K$ in a copy of $z(s)$ and in the center. This preserves their $L^2$ distance. The complete flipped center has reading at most $-(3/16-1/1000)\tau^2$, so the same $45E/4$ allowance gives a flipped rate at most $-\tau^2/32$. This holds at every announced time for every incoming field. The copied snapshot is used to evaluate a vector field once. Only $z$ evolves in the proof. [Uniform sign-reversal test](../formal/Toromi/FlipDiagnostic.lean) [Full-lattice and four-term proofs](../formal/Toromi/FixedReceiver.lean) · [Finite-to-infinite comparison](../formal/Toromi/FiniteReceiver.lean)

The exact physical reading obeys $q'=-9q+Q(B(z,z))$. Multiplying by $e^{9s}$ and integrating pays for diffusion of both the inherited coefficient and the new production. Since $e^{-9s}\ge1-9s\ge1/2$, the nonlinear gain is at least $s\tau^2/64$. The explicitly attributed part of the same Duhamel integral is at least $s\tau^2/20$. The packet can give this lower bound on the difference even when it does not specify $q(0)$ exactly. [Joined receiver](../formal/Toromi/JoinedInteraction.lean)

### Can the joint record also fix the absolute sign?

Add $+i(\varepsilon/2)(0,1,-1)$ at $\ell$ and its conjugate at $-\ell$ to the reference. For the other datum reverse just this added pair. Both perturbations are transverse and leave the certified first pair at $K$ untouched. Both attain the $L^2$ budget exactly. Their homogeneous $H^3$ cost is $|\ell|_2^3\varepsilon=27\varepsilon<\rho$. The reference has exponential Fourier mass at most 9. The added pair costs at most $64\varepsilon<1$, so both data satisfy the entire joint record. Their readings at receipt are $+\varepsilon$ and $-\varepsilon$.

Follow each of these two data under the unforced equation. The positive reading stays positive by the gain inequality. For the negative reading, the full nonlinear rate obeys $|Q(B(z,z))|\le1$ throughout the same short interval by the fixed-frequency difference estimate. The line $-\varepsilon+2s$ starts at the negative reading and has strictly greater slope than $-9q+Q(B(z,z))$ at any contact. Since $2d<\varepsilon$, this path stays strictly negative even at $s=d$. Thus a fresh verifier can certify the signed gain for every realization. Determining the absolute sign at the same time from this record is impossible. The original IVP has its own unique endpoint. [Two explicit witnesses and their evolved readings](../formal/Toromi/AbsoluteReading.lean)

## Existence and the state at the other end

For a fresh smooth state in the packet take its maximal strong periodic solution. On each existing prefix the $H^3$ error has upper right slope bounded by $-r+(96\cdot11+64\cdot19)r+96r^2+124$ at its actual distance $r$. The radius $b(s)=\rho+512s$ pays the starting mismatch. It stays below $1/30$ through $2\tau$ and the displayed slope at $b(s)$ is below 200. A comparison on each prefix gives $|z(s)-U|_3\le b(s)$. If the maximal time were at or before $2\tau$, the velocity norm would stay below $11+1/30$ there, contradicting the finite-maximal-time $H^3$ alternative. This proves existence on the closed interval. The strong IVP and this alternative apply at $n=3>1+3/2$ to our mean-zero transverse $H^5$ data and zero force. Normalizing Fourier coefficients multiplies the norm by a fixed constant and preserves unboundedness. Uniqueness joins $z(s)$ from $v=u(\tau)$ to the original fluid wherever the two descriptions overlap. [Strong solution hypotheses, Prop. 3.3](https://arxiv.org/pdf/1104.3832v1) · [Kernel boundary](periodic-stability-kernel.md)

The Lean proof constructs this local theory in the project's Fourier convention. For a datum of $H^3$ norm at most $B$ it uses the full Duhamel map on $T(B)=[512(1+B)]^{-2}$. Two translated differences of that same solution preserve $H^5$ regularity over the $H^3$ interval. Uniqueness identifies overlapping solutions before taking the supremum of their attained domains. A restart a uniform positive distance before a proposed bounded endpoint extends the same path past it. The proof also identifies, coefficient by coefficient, restarting from $u(\tau)$ with taking the time translate $s\mapsto u(\tau+s)$ on the whole paid interval. [Uniform local construction](local-h3.md) · [Maximal IVP and restart identity](../formal/Toromi/MaximalFourier.lean)

There is also a shorter independent existence proof for the **joint** record. In its exponential Fourier $\ell^1$ norm, transversality moves the advective derivative to the output key, projection is contractive, and the exponential weight is submultiplicative. The heat multiplier costs $1/(2\sqrt w)$ at elapsed time $w>0$ because $2y\le1+y^2\le e^{y^2}$ for $y=|k|\sqrt w$. Integrating gives $\sqrt T$. At $T=2\tau$, the mild map on continuous paths of weighted norm at most 32 sends the ball into radius $16+32^2/128=24$ and has Lipschitz constant $64/128=1/2$. The paper fixed-point, strong continuity, smoothness and uniqueness argument of the opening episode applies to every incoming weighted datum. Thus the same endpoint $3\tau$ can also be justified directly for this narrower record. The $H^3$ argument supplies the additional error profile and continues to apply on its larger admissible ball. [Scalar restart constants](../formal/Toromi/SuccessorBudget.lean) · [Weighted mild proof](three-shear-interval.md)

Lean obtains the exponential bound on the constructed strong path by capping the **norm's weight** at $2^N$. Every wavevector still participates in the equation. A first crossing of 16 from the original norm 8 would have capped norm at most $8+16^2/128=10$. A first crossing of 32 from an incoming norm at most 16 would have capped norm at most 24. Taking arbitrary finite signed patches recovers the full exponential bounds, respectively 16 through $2\tau$ from the opening and 32 through $3\tau$ from the same physical history. The first $L^2$ enclosure follows on this path by differentiating the real-time quadratic polynomial, paying its whole residual and applying a zero-safe comparison. [Capped weight proof](../formal/Toromi/OpeningWeight.lean) · [Opening error](../formal/Toromi/OpeningError.lean)

**Regularity.** The kernel proves spatial $C^\infty$ at every certified time, and the physical momentum equation with its right time derivative, pressure gradient and normalized Fourier extraction. Joint $C^\infty$ in space and time has the following paper upgrade. Give $A_m$ the norm $\sum_k(1+|k|_1)^m |u_k|_2$. The uniform exponential cap $M$ bounds its tail past $N$ by $M\sup_{n>N}(1+n)^m/2^n$, which tends to zero for every $m$. Coefficient continuity and these uniform tails give continuity in every $A_m$. The Laplacian maps $A_{m+2}$ continuously into $A_m$, and the full projected bilinear operator maps $A_{m+1}\times A_{m+1}$ continuously into $A_m$ by submultiplicativity and contraction of the projection. The coefficient equations therefore integrate to the same equation in $A_m$. The fundamental theorem of calculus gives one time derivative there. Differentiating the ordered bilinear equation inductively gives every time derivative in every $A_m$. The spatial derivative series converge uniformly for each of these paths, giving all mixed derivatives, one-sided at the closed endpoints. [Spatial smoothness](../formal/Toromi/TorusSmooth.lean) · [Physical momentum](../formal/Toromi/TorusMomentum.lean) · [Coefficient recovery](../formal/Toromi/TorusExtraction.lean)

The zero-mean pressure has the same regularity. Taking the divergence of the momentum equation and using solenoidality gives $p_k=-\sum_{i,j}(k_i k_j/|k|_2^2)\widehat{u_i u_j}(k)$ for $k\ne0$. Each multiplier has absolute value at most one. The product is continuous in every $A_m$ and its time derivatives follow by the product rule. The zero pressure coefficient stays fixed. [Pressure and its spatial gradient](../formal/Toromi/TorusPressure.lean)

The executable updater stores an exact rational elapsed time $a$. Its first step is $d$. Later steps consume half the time remaining before $2\tau$ after receipt. Compatibility at a later slot checks the two bounds $\varepsilon+11a$ and $\rho+512a$. A fresh field satisfying both can use the rest of either affine budget because comparison starts at that bound and adds the actual elapsed time. The signed gain compares two observations on one history. It travels as the interval theorem together with its incoming clock and record. The later slot alone carries the error enclosures. [Partial-domain procedure](../formal/Toromi/SuccessorProcedure.lean) · [Gain for every incoming history](../formal/Toromi/PeriodicIVP.lean)

At $s=d$ the continuing state is $u(\tau+d)$. The certified gain there is at least $2^{-81}$. The outgoing record gives the original center, $L^2$ radius $\varepsilon+11d$, $H^3$ radius $\rho+512d$, the exponential sum bound 32, and the signed nonlinear gain relative to its own incoming reading. The exponential bound and the two error estimates with $s$ in place of $d$ also hold through elapsed $2\tau$. The absolute clock there is $3/32768$, beyond the previously certified $1/16384$. All phases, background waves, polarizations and both readings come from the one specified datum and its unforced projected equation. The verifier chooses the time and where to read. [Full-field restart identity and error bounds](../formal/Toromi/DoubledShear.lean)

The next test is whether the signed gain can furnish an input for a specified third product. A third receiver needing an absolute sign at $\ell$ must receive a sharper comparison for the original $Q(u(\tau))$. A receiver using the variation directly must price its inherited heat term and every competing product. The two witnesses above distinguish these tasks.
