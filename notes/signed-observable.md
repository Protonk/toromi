# A lower bound for signed Fourier work

The complete third rate on the original history is resolved by the later [cubic observable calculation](cubic-observable.md). The record comparisons below retain their original quantifiers.

Take the unique strong unforced solution on the normalized $2\pi$-periodic torus, with viscosity one. For $\ell=(1,2,2)$ set $\phi=(0,-1,1)\sin(\ell\cdot x)$. What sign does $\langle u,\phi\rangle$ have at the first handoff? The quadratic opening approximation gives exactly zero there. Its nonlinear term answers the question.

## A signed estimate on an existing interval

Let $u$ be a strong solution on $[t_0,t_0+s]$ with enough regularity to test its equation. Let $\phi$ be a smooth real divergence-free Laplace eigenfunction with $-\Delta\phi=\lambda\phi$, and use the spatial average as inner product. Write $Q(v)=\langle v,\phi\rangle$ and $F(v)=Q(-\mathbb P((v\cdot\nabla)v))$. Suppose a divergence-free reference $V(r)$ has $\|V(r)\|_2\le B(r)$, $\|u(t_0+r)-V(r)\|_2\le E(r)$ for every $0\le r\le s$. Write $C=\|\nabla\phi\|_{\infty,\mathrm{op}}$, or take any upper bound. If the lower integrand is integrable, then

$$
 Q(u(t_0+s))-e^{-\lambda s}Q(u(t_0))\ \ge\
 \int_0^s e^{-\lambda(s-r)}\left\{F(V(r))-C[2B(r)+E(r)]E(r)\right\}\,dr .
$$

Indeed, periodic integration by parts gives $\langle\nabla p,\phi\rangle=-\langle p,\operatorname{div}\phi\rangle=0$. The projector is self-adjoint and fixes $\phi$. The diffusion pairs to $-\lambda Q(u)$, and incompressibility gives
$$
 F(v)=\left\langle \sum_{i,j}v_i v_j\partial_i\phi_j\right\rangle.
$$
With $e=u-V$, the difference of the two tensor products is $e\otimes V+V\otimes e+e\otimes e$. The operator norm bounds each contraction pointwise. Spatial Cauchy–Schwarz gives $|F(u)-F(V)|\le C(2\|V\|_2+\|e\|_2)\|e\|_2$. Multiply $q'+\lambda q=F(u)$ by the positive integrating factor and integrate. The computed $F(V)$ keeps its sign. Taking its absolute value at this step would remove the lower bound on the main contribution.

For $\phi=\operatorname{Re}(w e^{ik\cdot x})$, real velocities and the two conjugate Fourier partners give $Q(v)=\operatorname{Re}(\overline w\cdot\widehat v(k))$. Here $w=(0,i,-i)$, $\lambda=9$, $Q(v)=\operatorname{Im}(\widehat v_y(\ell)-\widehat v_z(\ell))$, and $\|\phi\|_2=1$. The gradient is the rank-one map $h\mapsto(0,-1,1)(\ell\cdot h)\cos(\ell\cdot x)$, of norm at most $3\sqrt2<9/2$. The weak integrand is $(u_x+2u_y+2u_z)(u_z-u_y)\cos(\ell\cdot x)$. Expanding this product into its absolutely summable series gives the complete ordered Fourier sum after testing the Leray projection. Pressure still acts on the full velocity field. The observable is a signed velocity quadrature.

In Lean the single-wave theorem takes any transverse $w$, output $k$, and a time strictly in the maximal strong IVP's domain. Its price is any $C\ge |k|\|w\|_2$. For a finite eigenfunction $\phi=\sum_i\operatorname{Re}(w_i e^{ik_i\cdot x})$ the kernel checks a common heat factor when every $|k_i|^2=\lambda$. It adds the signed work, requires the lower integrand for each wave to be interval-integrable, and uses the sum of the individual gradient prices. Every observed value and both norm enclosures in this formulation are normalized spatial integrals. For the specified sine, the kernel also checks the weak integral, right-time equation, and rank-one gradient price. The sharper bound with the operator norm of an arbitrary test's **combined** gradient follows from the physical argument above. The usual reduction from an abstract smooth torus eigenfunction to a finite Fourier presentation follows on paper by Fourier testing the eigenvalue equation. [Fourier theorem](../formal/Toromi/SignedObservable.lean) · [Normalized pairing and weak work](../formal/Toromi/ObservablePairing.lean) · [Spatial theorems](../formal/Toromi/NativeObservable.lean)

### How to supply the interval and enclosure

Morosi and Pizzocchero, Definition 4.4 and Proposition 4.5, take $n>d/2+1$. For the present mean-zero problem use $n=3$, data in $H^5_{\Sigma0}$, and an approximation in $C H^5_{\Sigma0}\cap C^1 H^3_{\Sigma0}$. Use continuous nonnegative bounds on $H^3,H^4$ growth and the $H^3$ residual, and an initial $H^3$ error bound $\delta$. A nonnegative continuous control $\mathcal R$ whose upper right Dini derivative satisfies their control inequality and with $\mathcal R(0)\ge\delta$ gives existence and the $H^3$ distance estimate on their control interval $t<T_c$. In the differential case one requires
$$
 \mathcal R'\ge-\nu\mathcal R+(G_3D_3+K_3D_4)\mathcal R+G_3\mathcal R^2+\eta .
$$
Their orthonormal characters in unnormalized volume multiply both our coefficients and our homogeneous norms by $(2\pi)^{3/2}$. Divide a source-normalized radius by that factor to obtain our $H^3$ radius. The mean-zero spectral gap then bounds our $L^2$ error. Our normalized nonlinear constants and the already proved IVP give another route to such a packet. Either route leaves the approximation available for signed evaluation. In the example below the already established relative-energy $L^2$ radius is sharper. [Morosi–Pizzocchero, v1, §§3–5](https://arxiv.org/pdf/1104.3832v1) · [Toromi constants and normalization](continuation-estimate.md)

## What the opening history supplies

Let $a=(\cos 2z,\cos x,\cos y)$, $D=J_1$, $H=J_2/2$, $U(t)=a+tD+t^2H$, $\tau=2^{-15}$ and $d=\tau^3$. Each table entry is the signed work of a full ordered product, after pressure projection at $\ell$. Rows are the advector.

| $Q(B(\mathrm{row},\mathrm{column}))$ | $a$ | $D$ | $H$ |
|---|---:|---:|---:|
| $a$ | 0 | 0 | $1/4$ |
| $D$ | 0 | $-1/8$ | 0 |
| $H$ | $1/16$ | $9/16$ | $-147/128$ |

All three **vector** coefficients at $\ell$ vanish in $a,D,H$. Collecting the table gives the identity for every real $t$
$$
 F(U(t))=\tfrac3{16}t^2+\tfrac9{16}t^3-\tfrac{147}{128}t^4 .
$$
On $[0,\tau]$, $9/16-147t/128\ge0$. The complete signed quadratic term is $3/16$. The tagged and untagged routes into this coefficient are available from the published pair calculation. The two tagged orders contribute $1/4-1/16=3/16$. The three untagged terms contribute $0-1/8+1/8=0$. [Opening arrays](../formal/Toromi/ObservableRows.lean) · [Full route table](../experiments/produced-mode/README.md)

The initial squared norm is $3/2$. The absolute-coordinate sums of $D,H$ are $10,29$. The $|k|_1$-weighted sums are $21,163/2$. All active frequencies are nonzero, hence the latter majorize the former. Either pair proves $\|U(t)\|_2\le123/100+21t+(163/2)t^2<5/4$. The published bound on the same solution and the same prefixes is $E(t)\le(1264/3)t^3\le1/6$. The quoted test price gives $(9/2)(2\cdot5/4+1/6)=12$, so the nonlinear discrepancy is at most $5056t^3$. Thus
$$
 F(u(t))\ge(3/16-5056t)t^2,\qquad 3/16-5056\tau=17/512>1/32.
$$
The original reading is zero. Since $e^{-9(t-r)}\ge1-9\tau\ge1/2$ for $0\le r\le t\le\tau$, the integrating factor gives
$$
 Q(u(t))\ge \tfrac12\int_0^t r^2/32\,dr=t^3/192.
$$
This proves strict positivity at every positive opening time. In particular it gives a baseline during the first interval, before the certified participation of the $K=(1,1,2)$ pair during the second. [Original-solution proof](../formal/Toromi/OpeningObservable.lean)

## Two matched comparisons

* **Same instantaneous query, different retained information.** In the coarse $H^3$ ball about $U_\tau$, the center and its $K$-pair reversal have identical modewise energies. Their complete $F$ readings satisfy respectively $F(U_\tau)\ge(3/16-1/1000)\tau^2$ and $F(\mathrm{flip}\,U_\tau)\le-(3/16-1/1000)\tau^2$. The joint packet excludes this reversal by its tighter $L^2$ bound. Flipping snapshots along the actual short trajectory also reverses the rate with checked margins $\pm\tau^2/32$. A flipped snapshot serves as an algebraic comparison. [Finite rates](../formal/Toromi/ProducedMode.lean) · [Snapshot comparison](../formal/Toromi/DoubledShear.lean)
* **Same original solution, same opening error, two deductions.** Direct Cauchy–Schwarz gives $-E(t)\le Q(u(t))\le E(t)$, because $Q(U(t))=0$ and $\|\phi\|_2=1$. At receipt the older packet has two realizations attaining $\pm(1264/3)d$, with opposite signs persisting at elapsed $d$. Retaining the time dependence and applying the same error estimate to $F(u)-F(U)$ before integration gives $Q(u(t))\ge t^3/192$. Its integrated discrepancy is at most $1264t^4$. This latter deduction uses the original datum and every opening prefix. [Opposed old realizations](../formal/Toromi/AbsoluteReading.lean) · [Opening comparison](../formal/Toromi/OpeningObservable.lean)

A fresh receiver may now keep the old joint record **and** $Q(v)\ge d/192$. The actual $u(\tau)$ realizes that condition. For every realization the published uniform gain gives
$$
 Q(u_v(s))\ge e^{-9s}d/192+s\tau^2/64,\qquad 0\le s\le d .
$$
For the original history $u_v(s)=u(\tau+s)$ by uniqueness and the existing full-field handoff. The old packet still has its two incompatible absolute answers. The strong clock through $3\tau$, the interaction window $d$, the constant reference on that window, and its complete 202-mode residual all retain their published roles. Spatial smoothness and the pointwise right-time equation are kernel results. Joint smoothness of all mixed derivatives on the closed original episode has a paper proof. [Refined realization and uniform theorem](../formal/Toromi/OpeningObservable.lean) · [Same-solution handoff](../formal/Toromi/DoubledShear.lean)

## The third product needs a different component

The frozen candidate asks for the positive **instantaneous nonlinear rate** $S(v)=\operatorname{Re}(\widehat{B(v,v)}_y(n)-\widehat{B(v,v)}_z(n))$ at elapsed time $d$, $n=(2,2,2)=\ell+(1,0,0)$. The test $(0,1,-1)$ is transverse to $n$. The reference partner at $(1,0,0)$ is $A e_y$, $A=(1-\tau/2)^2/2$. At receipt the two orders with $z=\widehat v(\ell)$ read $2A Q(v)$ and $A\operatorname{Im}z_x$. Since $z_x+2z_y+2z_z=0$, their sum is $-4A\operatorname{Im}z_z$. The counterpropagating partner at $(3,4,4)$ is absent in the two witness polynomials. The fluid can generate that partner at later times.

Put $\gamma=d/192$ and let $b=60d$ or $-60d$. In two copies of $U_\tau$, add $z=i(-2(y+b),y,b)$ at $\ell$, $y=b+\gamma$, and add the conjugate at $-\ell$. Both satisfy the complete refined packet and both have **exactly** $Q=\gamma$. The four pre-existing routes into $n$ contribute $3\tau^4/16$, the two new routes contribute $-4Ab$. The reproducer lists all six, including the zero route.

| $\operatorname{Im} z_z/d$ | $Q/d$ | Full $S/d$ at receipt | Full $S/d$ through $s=d$ |
|---:|---:|---:|---:|
| $60$ | $1/192$ | $-64422540303/536870912$ | $\le-41$ |
| $-60$ | $1/192$ | $64422546447/536870912$ | $\ge41$ |

For the last column, evolve each witness from its own datum $W$ by the same unforced IVP. Its refined record supplies the required lifespan. Use $W$ as a stationary reference for this comparison. The exact full field satisfies $\|\mathcal N(W)\|_2\le4$, $\|\nabla W\|_{\infty,\mathrm{op}}\le5$ and $\|W\|_2^2\le3/2$. The squared error $Y=\|u_W-W\|_2^2$ starts at zero and obeys $Y'\le10Y+8\sqrt Y$. The positive comparison $L(s)=d+5s\le6d<1/5$ has $10L^2+8L<10L=(L^2)'$. Right-derivative comparison gives $\sqrt Y\le6d$ throughout. Applying the single-mode estimate with $|n|\|(0,1,-1)\|=\sqrt{24}<5$ costs at most $5(2\cdot5/4+6d)6d\le78d$. Each starting magnitude exceeds $119d$. This controls all newly generated routes on the entire interval. [Witnesses, membership and evolution](../formal/Toromi/ThirdInput.lean) · [Exact reproduction](../experiments/signed-observable/reproduce.py)

Thus the refined record authorizes the positive absolute reading at $\ell$ even at the output time. Its realizations require incompatible answers to the specified third query at the same time. For the original solution we can ask the opening equation for the particular component that the two ordered products use.

## What enters the third product on the original flow

Write $Z(v)=-\operatorname{Im}\widehat v_z(\ell)$. Take the transverse test amplitude $w=-iP_\ell e_z=i(2,4,-5)/9$. Its quadrature on every transverse velocity is exactly $Z$, and $|\ell|\|w\|_2=\sqrt5$. The complete opening products give the following second reading of the same arrays.

| $Z(B(\mathrm{row},\mathrm{column}))$ | $a$ | $D$ | $H$ |
|---|---:|---:|---:|
| $a$ | 0 | 0 | $5/24$ |
| $D$ | 0 | $-1/72$ | $-25/72$ |
| $H$ | $1/48$ | $31/144$ | $-91/1152$ |

Their sum with the time weights is $31t^2/144-19t^3/144-91t^4/1152\ge3t^2/16$ on $[0,\tau]$. The same error price and integrating factor therefore prove $Z(u(t))\ge t^3/192$. The actual endpoint can pass on a further entry $Z(v)\ge d/192$ alongside $Q(v)\ge d/192$. This supplies exactly the polarization used against the reference partner $Ae_y$. [Finite rows in Lean](../formal/Toromi/ObservableRows.lean) · [Finite rows in Rocq](../rocq/Toromi/ObservableRows.v) · [Opening and later polarization](../formal/Toromi/ProducedPolarization.lean)

For each realization of these entries, the published second-interval estimate gives $\|u_v(s)-U_\tau\|_2\le\delta=\tau^2/75$ for $0\le s\le d$. With $\|U_\tau\|_2\le123/100$, the discrepancy of the $Z$ nonlinear reading costs at most $(45/4)\delta$. The reference rate is at least $3\tau^2/16$. Subtraction leaves at least $\tau^2/32$. The heat factor preserves at least half the initial lower bound, so $Z(u_v(s))\ge d/384$ throughout.

Now take **all four ordered routes** into $n$ that touch either member of $\pm\ell$. At the reference, the partner at $n-\ell$ is $Ae_y$, and the coefficients at $\ell,-\ell,n+\ell$ vanish. Each actual coefficient differs from its reference value by at most $\delta$. Replacing the partner by $Ae_y$ in the two orders with $+\ell$ costs at most $2\cdot5\delta^2$. Bounding the two orders with $-\ell$ costs another $2\cdot5\delta^2$. The factor $5$ bounds $|n|\|(0,1,-1)\|_2$. Thus the signed contribution of the four actual terms obeys
$$
 S_{\pm\ell}(u_v(s))\ge4A\,Z(u_v(s))-20\delta^2
 \ge 4A\,d/384-20\delta^2\ge d/256 .
$$
Lean partitions the absolutely convergent full rate as $S=S_{\pm\ell}+S_{\rm other}$ and proves this bound for every realization. By the full-field handoff it applies to the original $u(\tau+s)$ for **every** $0\le s\le d$. To prove the frozen positive full-rate query it suffices, for example, to establish $S_{\rm other}(u(\tau+d))>-d/256$. The present certificate gives the signed contribution of the produced pair throughout the stated window. [Partition, uniform estimate and original trajectory](../formal/Toromi/ProducedPolarization.lean)

There is a small further test of what the other routes can change. Hold the **entire** coefficient at $\ell$ fixed at $i(2\gamma,0,-\gamma)$, $\gamma=d/192$, in two copies of $U_\tau$. At $j=(2,1,2)=n-(0,1,0)$ add $i(x,-2x,0)$, with $x=100d$ or $-100d$. Add the conjugates at both negative keys. The two fields have $Q=Z=\gamma$. The exact reproducer checks transversality, the $L^2$ radius, the exponential bound, $\|W\|_2^2\le3/2$, $\|\nabla W\|_{\infty,\mathrm{op}}\le5$ and $\|\mathcal N(W)\|_2\le4$ using the full arrays. The joint-record conversion gives membership. The full initial rates divided by $d$ are $-13742043521493/137438953472$ and $13744908318507/137438953472$. The stationary-reference argument above applies to each compatible solution and costs at most $78d$ through $d$, leaving opposite signs with magnitudes greater than $21d$. This additional pair has exact external arithmetic and a paper evolution proof. The earlier pair with the $41d$ margins has a Lean evolution proof. This record left the comparison with the competing routes open, including the one through $j$. The [cubic analysis](cubic-observable.md) obtains the complete rate on the original trajectory with a tighter reference enclosure. [Reproducer](../experiments/signed-observable/reproduce.py) · [Claim ledger](../CLAIMS.md#signed-work-on-the-original-opening-history)
