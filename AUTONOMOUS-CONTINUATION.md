# Who can authorize another interval?

After a change of scale, a discarded description, or an approaching singularity, what authorizes the next act to belong to the same autonomous evolution?

On this branch the full state is the velocity of a smooth, unforced, mean-zero incompressible solution on the fixed periodic cube. The question for geometric flow is which hypotheses can prove continuation, compatibility and independence of choices. Two experiments separate what the receiver needs to predict from what it needs to continue. [Conventions](spec/conventions.md) · [What the geometric hypotheses buy](notes/flow-landmarks.md)

## Two inputs and one receiver

Use normalized measure, the characters $e^{ik\cdot x}$ and viscosity $\nu>0$. Keep the low velocity $P u$ at $|k|\le1$ and the entire function $k\mapsto|\widehat u(k)|^2$. Put $A=x+y$, $H=2x+y$, $J=3x+y$.

First try $(\sigma\cos A,-\sigma\cos A,\cos H)$. All input frequencies are outside the ball. The horizontal direction $(1,-1)$ kills $A$ and differentiates $H$ at unit speed. Thus the entire negative advection is vertical, with amplitude
\[
\sigma\cos A\sin H=\tfrac\sigma2 [\sin(3x+2y)+\sin x].
\]
Every generated key is horizontal, so the vertical vector at each is already transverse. The horizontal self-interaction vanishes. The pressure has zero gradient, and in the mean-zero gauge it is zero. Viscosity multiplies each initial coefficient by $-\nu|k|^2$, producing no low velocity. Translating $x$ by $\pi$ exchanges these data. A receiver attached to fixed coordinates reads opposite low accelerations.

Now use $(\cos H,-2\cos H,\cos J+\sigma\cos A)$. The horizontal direction $(1,-2)$ kills $H$, advances $J$ at speed one and reverses $A$ at speed one. The whole negative advection is
\[
 e_3\cos H(\sin J-\sigma\sin A)
 =\tfrac12 e_3[\sin(5x+2y)-\sigma\sin(3x+2y)+(1+\sigma)\sin x].
\]
Pressure again vanishes. Adding the diagonal viscous multipliers gives the full initial NS vector field in both examples. Each displayed sine of amplitude $a$ contributes $-ia/2$ at its positive key and $ia/2$ at its negative. Each kernel sums every ordered convolution pair, compares the **whole** raw and projected arrays with these sines and adds the full Laplacian for arbitrary rational viscosity. Lean also integrates the viscous polynomial plus the physical directional derivative against every Fourier character. The real spatial calculation applies to arbitrary real viscosity. Only the announced observation applies the cutoff. [Lean Fourier proof](formal/Toromi/Collision.lean) · [Rocq Fourier proof](rocq/Toromi/Collision.v) · [Real derivatives and product identities](formal/Toromi/CollisionBridge.lean)

In both families the two full records agree at every lattice key, including the zeros outside the input support. The mean and divergence vanish, and conjugate pairing gives real trigonometric polynomials. For the three-wave family the two low accelerations are $0$ and $e_3\sin x$. Within either specified two-element family one sign bit determines the amplitude. In the three-wave case it tells whether the two interactions add.

For the passage to solutions, local smooth periodic well-posedness gives a unique classical solution from each datum on a positive common interval. These examples also have a global reduction. Write the horizontal field $d C(t)\cos(h\cdot x)$ with $d\cdot h=0$. Its amplitude is $C(0)e^{-\nu|h|^2t}$. The vertical velocity solves a linear two-dimensional advection–diffusion equation with that prescribed smooth divergence-free drift. On any finite time slab all spatial derivatives of the drift are bounded. Differentiation through integer order $m$, integration by parts and the commutator product rule bound the derivative of the squared $H^m$ norm by a finite slab constant times that norm. Fourier Galerkin limits or linear parabolic existence give a smooth scalar on that slab. Lifting gives a solution with constant pressure on the three-torus. Smooth uniqueness identifies it with the original IVP. [Tao, periodic smooth formulation and local well-posedness](https://terrytao.wordpress.com/2018/09/16/254a-notes-1-local-well-posedness-of-the-navier-stokes-equations/)

Since $P$ is a bounded finite Fourier projection and the solution is differentiable into $L^2$ at zero, $Pv(t)/t\to a e_3\sin x$ in normalized $L^2$. Squaring the norm and including the kinetic factor $1/2$ yields
\[
\lim_{t\downarrow0} E_{\rm low}^+(t)/t^2=1/4,\qquad
\lim_{t\downarrow0} E_{\rm low}^-(t)/t^2=0.
\]
The positive gap separates the low energies at **every sufficiently small positive time**. Translations preserve this quantity. No reduced action can reproduce this observation throughout a common initial interval. Full smooth uniqueness holds in the example, and the global reduction supplies a regular control. [Conditional norm-limit theorem](formal/Toromi/CollisionBridge.lean) · [Claim ledger](CLAIMS.md#autonomous-continuation)

## What a record can do

For an already defined action $F_t$, give the receiver only an attained value $r=R(x)$. A map on these values exists with $G_tR=RF_t$ exactly when $Rx=Ry$ implies $RF_t x=RF_t y$ at every permitted time. Necessity follows by applying the same map to equal records. For sufficiency take the common value on the fiber. Surjectivity onto the attained values transports the identity and composition laws and makes the updater unique there. Lean uses choice to select a representative in this existence proof. Rocq proves unique existence of each output constructively and derives functional action laws given a section. No witness of forgotten history is a receiver input. These are algebraic actions. Any claim of joint continuity on a topological quotient also requires continuity of the descended map, for example a quotient map on the time–state product. [Lean](formal/Toromi/Continuation.lean) · [Rocq](rocq/Toromi/Continuation.v)

For a partial transition, record an undefined time as an absent optional value. Equality of the mapped options requires equal domains and equal observed outcomes wherever defined. On a partial semiflow the composition law applies to these options by binding two steps. A different promise suffices here. A realized certificate $c$ specifies a duration $d(c)>0$ and a successor $S(c)$. **Every** compatible state must have an actual path throughout that common interval and must reach a state compatible with $S(c)$ at its end. Its maximal domain may vary. This specification neither requires a fixed number of bits nor infers an updater from the existence of an action for each hidden state. The concrete shear updater uses rational arithmetic. Fix the datum and its unique smooth IVP path $u$. At each physical time in the common interval, both sound enclosures contain $u(t)$. Thus the same path realizes both certificates throughout the overlap, independently of their centers and approximation rules. [Record-only implementation](formal/Toromi/HeatHandoff.lean)

## Change the approximation at a price

Set $\nu=1$. Let $F_j(y)=(\cos jy,0,\sin jy)$. Use the homogeneous $H^3$ norm with unit Fourier character norms. The reference $v=F_1+F_2/8$ is constant in time, with nonzero unforced residual $-\Delta v$. At $t_1=1/2048$ drop $F_2/8$ **from the reference**, giving $w=F_1$. Its cost in $H^3$ is exactly one. The actual fluid carries everything it had at $t_1$.

| Stage | Radius at elapsed time $s$ | Certified elapsed time | Bound at the switch or endpoint |
|---|---|---|---|
| Start within $1/4$ of $v$ | $1/4+512s$ | $0\le s\le1/1024$ | $1/2$ at the interior switch |
| Continue around $w$ | $3/2+1024s$ | $0\le s\le1/1024$ | $5/2$ at physical time $3/2048$ |

There are two ways to verify this same handoff. In the transverse two-harmonic class, encode a field $aF_1+bF_2$ by $z=a+8bi$. Its $H^3$ norm equals $|z|$. The actual flow multiplies the two amplitudes by $e^{-t}$ and $e^{-4t}$. The nonlinear term is identically zero, since the field depends only on $y$ and its $y$ velocity vanishes. The pressure is constant. The kernel checks the time and second spatial derivatives, the heat composition law, contraction and the enclosure for **every** compatible $z$. Both $v$ and $v+F_1/8$ realize the opening certificate. Their future velocities differ. The old radius plus the cost gives the new radius without learning which velocity was present. The procedure can repeat the second step with new integer radius increments and an explicit positive physical duration. [Heat solution and executable update](formal/Toromi/HeatHandoff.lean)

For arbitrary compatible smooth three-dimensional velocities, the same numbers work by a periodic $H^3$ comparison and a lifespan criterion. The proof includes the constants, the zero-error case and the passage through both closed endpoints. A zero-centered certificate also covers both three-wave histories for $0\le t\le1/12288$. [Estimates, quantifiers and proof boundary](notes/continuation-estimate.md)

## What passes to the next stage

The next stage receives a center, a radius and the rule for changing the center. The verifier adds the returned durations to recover absolute physical time. The autonomous heat map uses elapsed time. Its claim is existence and proximity for the continuing unforced IVP. The experiment uses no fluid act to choose the approximation. Phases, polarizations, wavelengths and amplitudes of the displayed test data were set at initialization. The switch time is the verifier's choice. All other Fourier coefficients compatible with the full-state ball are allowed. The only deletion is in the reference, with its charge above. There is no forcing, resetting, rescaling of the actual field, or assertion that the flow produces a desired successor configuration.

Can a smaller, dynamically propagated certificate improve that bound uniformly for genuinely three-dimensional compatible fields? Planar data give a first rigorous gain, and a specific term reappears on leaving that invariant class. [Clock, geometry and limiting obligations](notes/continuation-obligations.md)
