# What the doubled shears produce at $(2,2,2)$

On the $2\pi$-periodic torus take $a=(\cos 2z,\cos x,\cos y)$, viscosity one and zero forcing. Use $d\mu=dx/(2\pi)^3$ and the characters $e^{ik\cdot x}$. Put $n=(2,2,2)$, $c=(0,1,-1)$, $\psi=c\cos(n\cdot x)$, $\tau=2^{-15}$, $d=\tau^3$, and $T=\tau+d$. For the solution starting from $a$, define the cosine reading $P=\int u\cdot\psi\,d\mu$ and its nonlinear rate $S$. On $0\le t\le T$,

$$
 t^3/32\le S(u(t))\le 3t^3/8,\qquad
 t^4/256\le P(u(t))\le 3t^4/32 .
$$

The heat term in the equation for $P$ is $-12P$. The estimates give $12P\le36tS$, so $P$ is strictly increasing for positive times in this interval. This is a signed velocity component. The energy of its projection onto the unit real test $\psi$ is $P^2/2$, with $P^2/4$ at each signed key. The nonlinear term in its energy derivative is $PS$.

## The physical test

Reality and Fourier orthogonality give $P(v)=\operatorname{Re}(\widehat v_y(n)-\widehat v_z(n))$ and $\|\psi\|_2=1$, including both conjugate modes. Since $c\cdot n=0$ and $\Delta\psi=-12\psi$, testing the momentum equation, integrating by parts on the torus and using incompressibility gives

$$
 P'+12P=S(u),\qquad
 S(v)=\int(v\otimes v):\nabla\psi\,d\mu
     =-\int (n\cdot v)(c\cdot v)\sin(n\cdot x)\,d\mu .
$$

Pressure pairs to zero against this test. Earlier interactions still require the full Leray projection. The rank-one derivative has operator norm at most $\sqrt{24}<5$. Expansion of $u\otimes u-V\otimes V$ and spatial Cauchy–Schwarz give
$$
 |S(u)-S(V)|\le 5(2\|V\|_2+E)E,\qquad E=\|u-V\|_2 .
$$
This single scalar contraction includes all routes into $n$, including frequencies outside the reference support.

## Exact coefficients and their attribution

Write $B(v,w)=-\mathbb P[(v\cdot\nabla)w]$ and $V(t)=\sum_{i=0}^3t^iC_i$. Set $C_0=a$. Equating powers in the projected equation gives
$$
 (j+1)C_{j+1}=\Delta C_j+\sum_{p+q=j}B(C_p,C_q),\quad 0\le j\le2 .
$$
In particular $3C_3=\Delta C_2+B(a,C_2)+B(C_1,C_1)+B(C_2,a)$. The third right time derivative at the origin is $6C_3$. For this identification, local existence with the same datum in $H^9$ gives $u_t\in C H^7$. Differentiating the equation twice gives $u_{tt}\in C H^5$ and $u_{ttt}\in C H^3$ near zero. Uniqueness identifies this path with the one below. I regenerated the rational arrays by accumulating all ordered lattice products at each output before applying its pressure projection. I also computed the table below directly from the weak integrand. For one pair $p+q=n$ that contribution is $\operatorname{Im}[(n\cdot\widehat C_i(p))(c\cdot\widehat C_j(q))]$. Rows are the advector.

| $P(B(C_i,C_j))$ | $C_0$ | $C_1$ | $C_2$ | $C_3$ |
|---|---:|---:|---:|---:|
| $C_0$ | 0 | 0 | 0 | $4/27$ |
| $C_1$ | 0 | 0 | $1/16$ | $-289/432$ |
| $C_2$ | 0 | $-1/16$ | $3/16$ | $653/1728$ |
| $C_3$ | $11/216$ | $35/108$ | $-4301/3456$ | $7/4$ |

Thus $P(V)=0$ at every time (all four vector coefficients at $n$ vanish), while
$$
 S(V)=\tfrac{43}{216}t^3-\tfrac{17}{108}t^4-\tfrac{2995}{3456}t^5+\tfrac74t^6 .
$$
Of the cubic term, the routes touching $\pm\ell,\ \ell=(1,2,2)$, give $1/16+35/432=31/216$. Those touching $\pm j,\ j=(2,1,2)$, give $37/432-13/432=1/18$. The remaining ordered route values sum to $1/8-1/16-1/16=0$. The two contributing cubic input coefficients are $i(35/216,-1/108,-31/432)$ at $\ell$ and $i(-1/216,13/216,-11/432)$ at $j$. These attributions are exact for $V$. At the actual endpoint a lower bound for the complete $S$ and a lower bound for its tagged part cannot be subtracted to sign their difference. The sign of the actual complement on this interval still requires an error bound allocated to that complement or an upper bound for the tagged part. The higher powers displayed above describe the polynomial reference. The enclosure below gives $S(u)=43t^3/216+O(t^4)$ and hence $P(u)=43t^4/864+O(t^5)$ at the origin.

Define $\rho=V'-\Delta V-B(V,V)$. The nonzero signed support sizes of $C_0,\ldots,C_3$ are $6,18,38,74$. Those of the seven coefficients of $\rho$ are $0,0,0,146,250,388,556$. The sum of absolute real and imaginary coordinates is bounded in residual degrees 3 through 6 by $781,631,1064,1306$, respectively. For the four velocity arrays these sums equal $3,10,29,4171/54$. Weighting each summand by $|k|_1$ gives $4,21,163/2,4697/18$. I compared all 1,476 nonzero signed rows with the submitted certificate, checked conjugacy, transversality and zero mean, and compared the ordered table, polynomial, attribution, clock and scalar budgets. The certificate SHA-256 is `919fe13744810457113462a20828ad187a5c88a9040e71eefd30b3a9af4057cd`. [Exact inputs and claims](../experiments/cubic-continuation/cubic.json)

## From the residual to an actual solution

Since $T<1/32000$ and $\|a\|_2^2=3/2$, the preceding sums yield $\|V(t)\|_2\le5/4$, $\|\nabla V(t)\|_{\infty,\mathrm{op}}\le5$ and $\|\rho(t)\|_2\le782t^3$. The first bound uses normalized spatial $L^2$. At the spatial origin $|a|=\sqrt3$. For the strong solution the relative energy identity cancels transport of the error by the solenoidal velocity. Dropping viscous dissipation leaves
$$
 \tfrac12(E^2)'\le 5E^2+782t^3E .
$$
The comparison extends through $E=0$, for instance by differentiating $\sqrt{E^2+\epsilon^2}$ and sending $\epsilon\downarrow0$. The barrier $391t^4$ has derivative at least $5(391t^4)+782t^3$ here. It bounds the original error starting at zero and every later error starting below the barrier. The defect is charged to this comparison only. The velocity evolves with zero forcing. The paired finite clients compare the rational arrays and claims. The real-time Lean declaration connects the complete projected Fourier rate and the normalized velocity coefficient to this unforced IVP. The spatial stress integral for the present cosine test has the physical proof above. [Lean client](../clients/cubic-continuation/CubicReview.lean) · [Rocq client](../clients/cubic-continuation/CubicReview.v) · [Original flow and signed reading](../formal/Toromi/CubicFlow.lean)

We have $E\le1/10$, hence $|S(u)-S(V)|\le5083t^4$. The exact polynomial lies between $19t^3/96$ and $t^3/5$ on this interval and $5083T<1/6$. These bounds give the asserted interval for $S$. Integrating $P'+12P=S$ with $P(0)=0$ and $1/2\le e^{-12(t-r)}\le1$ gives the two bounds for $P$. Direct endpoint projection gives only $|P(u)|\le391t^4$. For $0<t\le T$, the two fields $V(t)\pm(t^4/32)\psi$ have opposite readings $\pm t^4/32$ at the same normalized $L^2$ cost $t^4/32$. Both are smooth, real, mean-zero and transverse. The new conjugate pair adds exactly $2\sqrt2\,t^4$ to their exponential Fourier mass. Every frequency in the four jets has $|k|_1\le8$, so the mass including the perturbation is at most $8+256(10t+29t^2+78t^3)+2\sqrt2\,t^4<9$. The positive choice strictly satisfies the new signed strip and the negative one satisfies the same norm constraints. The sign comes from using the error inside the equation over the preceding interval.

The original strong IVP already exists beyond $3\tau>T$, with spatially smooth fields throughout the closed interval. Independently, Morosi–Pizzocchero v1, (2.8), Definition 3.1 and Proposition 3.3, treat $s>3/2+1$, real divergence-free mean-zero data in $H^{s+2}$ and forcing continuous in $H^s$. At $s=3$ this gives a unique maximal $C H^5\cap C^1H^3$ solution, interior smoothness for positive viscosity and smooth forcing, and $H^3$ blowup at a finite maximal time in the limsup sense. Their orthonormal characters for unnormalized volume multiply our coefficients and norms by $(2\pi)^{3/2}$. Proposition 4.5 takes continuous nonnegative estimators of the $H^s$ residual $\epsilon_s$ and growth $D_s,D_{s+1}$, and initial $H^s$ error at most $\delta_s$. A continuous nonnegative radius with $R(0)\ge\delta_s$ and upper right Dini derivative $D^+R\ge-\nu R+(G_sD_s+K_sD_{s+1})R+G_sR^2+\epsilon_s$ gives existence and the $H^s$ enclosure on $[0,T_c)$. The $L^2$ estimate above uses the separately available lifespan. Spatial smoothness up to a restart follows from the exponential bound below. The equation gives right derivatives there. [Morosi–Pizzocchero, v1](https://arxiv.org/pdf/1104.3832v1) · [Toromi strong interval](../formal/Toromi/DoubledShear.lean)

## A separate price for the complement

This paper consequence applies to every compatible field with $E=\|u-V\|_2\le391t^4$ on $[0,T]$. Let $H$ delete just the conjugate pair $\pm\ell$. The contribution of all ordered routes avoiding that pair is $S(Hu)$ by bilinearity. I computed its reference both by full projected convolution of the four filtered arrays and by the physical weak integrand, obtaining

$$
 S(HV)=t^3/18-t^4/72-3119t^5/3456+4009t^6/2592\ \ge\ t^3/19.
$$

For the last inequality use $t+t^2<1/342=1/18-1/19$. Set $A=\tfrac12(\nabla\psi+\nabla\psi^\mathsf{T})$. Its eigenvalues are $0,\ \pm\sqrt6\sin(n\cdot x)$ because $c\perp n$, so $\|A\|_{\infty,\mathrm{op}}=\sqrt6$. The initial field satisfies $\|Aa\|_2^2=3$. Indeed $(n\cdot a)^2$ and $(c\cdot a)^2$ have respective averages 6 and 1 and both lack frequency $2n$. Multiplication by $\sin^2(n\cdot x)$ halves each average. This gives $(2\cdot6+12\cdot1)/8=3$.

Since $Ha=a$ and $H$ contracts $L^2$, the jet masses imply
$$
 \|AHV\|_2\le\sqrt3+(5/2)(10t+29t^2+78t^3)
       \le7/4+1/1000 .
$$
For $h=H(u-V)$ the quadratic form expands as $S(Hu)-S(HV)=2\langle AHV,h\rangle+\langle Ah,h\rangle$. Here $E\le1/100$, so the absolute discrepancy is at most $(2\|AHV\|_2+\sqrt6 E)E\le(18/5)391t^4\le1408t^4$. Consequently
$$
 S(Hu)\ge(1/19-1408/32000)t^3=(41/4750)t^3\ge t^3/128 .
$$
At $t=0$ the tube forces $u=a$ and the reading is zero. For $t>0$ it strictly exceeds $t^3/128$. This estimate uses a new allocation to the filtered stress. The checked complete-rate bound stands independently of this paper calculation. On the original interval $[\tau,T]$ the earlier Lean result also gives a contribution at least $d/256$ from the four tagged orders. Both parts are positive there. [Original tagged estimate](../formal/Toromi/ProducedPolarization.lean)

## An adversarial test of the outgoing record

The real-time implication accepts $M>0$. The executable action uses rational parameters with $0\le t\le T$ and $16\le M$. Every legal clock has an original-flow witness, and a positive step requires $t<T$. [Clock and exact durations](../formal/Toromi/CubicStep.lean) · [Uniform step and attainment](../formal/Toromi/CubicHandoff.lean)

At physical clock $t$, take any real mean-zero solenoidal $H^5$ field within $391t^4$ of $V(t)$, with $\sum_k2^{|k|_1}|\widehat u(k)|\le M$ and $t^4/256\le P\le3t^4/32$. For $M>0,\ t<T$, advance its own full IVP through $h=\min(\tau/4,T-t,1/(64M^2))$. On every existing prefix the capped exponential norm at first contact with $2M$ would cost at most $M+(2M)^2\sqrt h\le3M/2$. Capped norms are continuous in $H^3$. Removing the cap on finite frequency sets gives the full bound, which bounds $H^3$ and rules out an early maximal time, including equality at the step endpoint. This uses the heat multiplier price $1/(2\sqrt{h-r})$ inside Duhamel. [Capped norm and continuation proof](../formal/Toromi/OpeningWeight.lean)

On this fresh interval the error barrier starts at the actual clock $t$. For $L(r)=r^4/256$ and $U(r)=3r^4/32$ one has $L'+12L\le r^3/32$ and $U'+12U\ge3r^3/8$. The scalar equation preserves both bounds from their incoming values. The verifier uses the clock to evaluate the reference and schedule its next observation. The IVP receives the whole fluid state. At $t+h$ the full state therefore meets the same conditions with mass ceiling $2M$. Starting from the original state at $\tau/2$ with $M=16$, the three elapsed times are $\tau/4,\tau/4,d$ and the outgoing ceilings are $32,64,128$. The three-receipt theorem quantifies over every first-packet field. For the actual shear, the separate same-history identity follows from strong uniqueness and the fresh lifespan supplied at each receipt. For arbitrarily large starting $M$ the rule promises a local step. Its step lengths have total at most $1/(48M^2)$ if continued indefinitely with this doubling rule.

The older matched witnesses evolve from distinct initial data and give incompatible complete rates for their older incoming descriptions. Even the pair fixing the whole coefficient at $\ell$ is excluded here. At receipt its vertical coefficient differs from $V(\tau)$ by $(31/432-1/192)d=115d/1728>391\tau^4$. The new proof pays for uncertainty in all competing routes. The allowance $5083t^4$ competes with a signal of order $t^3$, whereas diffusion consumes at most $36t$ of the full signed rate as a fraction. The final step $d$ reaches the inherited end clock with strict slack in the estimates. [Older witness fields and their evolution](signed-observable.md)

Every receiver in this tube retains $\operatorname{Re}\widehat u_y(1,0,0)>2/5$, since the reference value is $1/2-t/2+t^2/8+17t^3/24$. A frequency-doubled copy $2w(2x)$, including translations, is supported on $2\mathbb Z^3$. Its distance from the receiver exceeds $2/5$ in normalized $L^2$ by that single coefficient. The order-one background supplies the working partner at $(1,0,0)$. The new reading is at most $3T^4/32$, and the entire coefficient at $n$ has norm at most $391T^4$ because $\widehat V(n)=0$. The step propagates production at one frequency on one time interval. A smaller-scale construction still needs a reference and estimates that account for the surviving background, phase, polarization, amplitude and time.

The independent review used Toromi base `a3f1e79123d7b6c4f2a1713da32c9b886cccc829` and the frozen certificate at `78b9c1086f77dea6f99133442007f37d942042eb`. The public gate separately replays the proof assistants and the damaged inputs. [Review inputs and replay](../experiments/cubic-continuation/README.md)
