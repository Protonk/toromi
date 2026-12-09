# Physical time, unresolved feedback and stretching

## What changes under normalization?

At base point $(t_0,x_0)$ and length $\ell>0$ put $t=t_0+\ell^2 s$, $x=x_0+\ell y$, $U=\ell u(t,x)$ and $\Pi=\ell^2p(t,x)$. Then $U_s=\ell^3 u_t$, $\partial_{y_j}U=\ell^2\partial_{x_j}u$, $\Delta_y U=\ell^3\Delta_xu$, $(U\cdot\nabla_y)U=\ell^3(u\cdot\nabla_x)u$ and $\nabla_y\Pi=\ell^3\nabla_xp$. Divergence acquires a factor $\ell^2$. The viscosity remains the same. These are smooth chain rules on the cover or on the transformed domain. Original periods $2\pi e_j$ become $(2\pi/\ell)e_j$. Normalized means agree on corresponding period cells by change of variables. A local chart only covers the rescaled image of its original spatial patch. [Affine derivatives, momentum and transformed periods](../formal/Toromi/Scaling.lean)

A normalized duration $d$ covers $\ell^2d$ physical time. With $\ell_n=2^{-n}$ and $d_n=1$, the first $N$ stages cover $(4/3)(1-4^{-N})$, with total $4/3$. Rocq checks every finite prefix, Lean checks the infinite sum. This record needs its physical base time, length and normalized duration. No extra fluid clock was introduced. At a finite accumulation time, continuation requires an admissible limiting state or a separate extension estimate. A singularity claim requires loss in the chosen physical class. [Rocq clock](../rocq/Toromi/Handoff.v) · [Lean clock](../formal/Toromi/Handoff.lean)

## What does a cutoff do to momentum?

Write $A(a,b)=\mathbb P((a\cdot\nabla)b)$ with the positive sign. The fixed cutoff $P_K$ commutes with $\partial_t$ for smooth $u$, and with $\Delta$ since both are multipliers. Adding and subtracting $P_K A(v,v)$ for $v=P_Ku$ gives
\[
 v_t=\nu\Delta v-P_K A(v,v)-P_K[A(u,u)-A(v,v)].
\]
Both collision examples have $v(0)=0$. Their computed low acceleration is entirely the last term. A change of coordinates pulls every term back; a change of approximation incurs a measured mismatch and residual; changing the actual velocity gives a new IVP. The two-stage comparison makes the second operation available without enacting the third. A dynamics using only $-P_K A(v,v)$ would need an estimate of the omitted term to certify the original IVP. [Algebraic identity](../formal/Toromi/Scaling.lean) · [Collision experiment](../AUTONOMOUS-CONTINUATION.md)

For a construction by limits, one possible sufficient route on a fixed interval is strong convergence in $C_tH^3$ with common smooth initial datum, convergence of residuals to zero in $L^1_t H^1$, and uniform higher regularity to recover the intended solution class. The bilinear map $H^3\times H^3\to H^2$ is continuous by Sobolev multiplication. Distributional passage then identifies the quadratic term, and the periodic zero-mean pressure is recovered from $-\Delta p=\partial_i\partial_j(u_i u_j)$. Solenoidality and mean pass by continuity. Uniform bounds at all required orders and the strong-solution continuation criterion are needed to claim smoothness at an accumulation time. If using weak suitable solutions instead, the local energy inequality and its pressure flux must pass as well. A weak velocity limit can carry a quadratic stress defect. A refinement proof needs uniform control on the claimed physical scale and either uniqueness in the chosen limiting class or a Cauchy estimate comparing arbitrary refinements. For accumulating error bounds $e_{j+1}\le L_je_j+b_j$, stage $i$'s charge is multiplied by $\prod_{i<j<N}L_j$ at stage $N$.

## Can geometry reduce the price?

For a smooth real periodic field, curl the unforced equation to get $\omega_t+(u\cdot\nabla)\omega=(\omega\cdot\nabla)u+\nu\Delta\omega$. The transport pairing integrates to zero, pressure is curl-free and integration by parts has no boundary term. The skew part of $\nabla u$ gives zero in a quadratic form, so with normalized volume
\[
 \tfrac12\frac d{dt}\|\omega\|_2^2+\nu\|\nabla\omega\|_2^2
 =V(u):=\langle\omega\cdot S\omega\rangle,\qquad S=(\nabla u+\nabla u^\top)/2.
\]
The candidate certificate adds a structural assertion: $u$ is independent of $z$ and $u_3=0$. All compatible smooth states have $\omega=(0,0,\omega_3)$ and zero third strain column. Thus $V=0$ identically. Smooth uniqueness preserves independence of $z$ by translation. Reflection of $z$ and the third velocity leaves the initial field invariant and preserves the equation, hence $u_3$ remains zero. Equivalently its advection–diffusion equation has zero datum. The PDE itself propagates this tag. Mean-zero vorticity and Poincaré now give $\|\omega(t)\|_2^2\le e^{-2\nu t}\|\omega(0)\|_2^2$ on the smooth lifespan. For $u=(a\sin y,0,0)$ this is equality. At $a\ne0$ the generic bound $\langle\|S\|_{\rm op}|\omega|^2\rangle$ is strictly positive, since the pointwise product is $|a\cos y|^3/2$. The gain is uniform on the promised planar class and exact on a nonzero family. [Kernel-checked tensor contraction](../formal/Toromi/Handoff.lean)

Could one keep just the number $V=0$ instead? Here is an exact counterexample. At viscosity one compare $u=(\cos z,\cos x,\cos y)$ with $w=(\sqrt3\cos y,0,0)$. Both have all occupied frequencies at length one, all squared homogeneous Sobolev norms $3/2$, and $V(0)=0$. The planar shear has $V(t)=0$ for all time. For the cyclic shear use $V(u)=\langle-\Delta u,B(u,u)\rangle$ with Toromi's negative projected advection. This follows by pairing the velocity equation with $-\Delta u$ and comparing the curl energy identity, using $\|\omega\|_2=\|\nabla u\|_2$. With $j=\Delta u+B(u,u)$,
\[
 V'(0)=\langle-\Delta j,B(u,u)\rangle+
 \langle-\Delta u,B(j,u)+B(u,j)\rangle
 =3/2-3/4=3/4.
\]
Both kernels check those two complete finite pairings. The derivative is along the actual smooth solution by the product rule and differentiability into sufficiently high Sobolev spaces. Stretching becomes strictly positive for sufficiently short positive time. The cyclic shear still obeys the earlier prohibition on diagonal modes. This witness refutes propagation from total Sobolev magnitudes and the single instantaneous stretching value; the full per-wavevector spectra of these two particular data differ. [Exact witness](../formal/Toromi/Collision.lean) · [Independent Rocq calculation](../rocq/Toromi/Collision.v)

The next geometric obligation is an upper bound, uniform over an incoming ball, for the evolution of the stretching correlation or for a stronger high-vorticity coherence condition on a physical interval. The displayed derivative identifies the ordered correlations a proposed updater must bound. The planar invariant class supplies them for its own histories. A source of such control for genuinely three-dimensional incoming states remains open.
