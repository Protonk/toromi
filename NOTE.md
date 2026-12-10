# Unforced NS: a two-sided certificate for a lifetime observable

**Research note for independent attack.** The arguments below are proposed paper proofs, not claims about declarations already in Toromi. No Lean or Rocq replay was performed for this note. The accompanying program checks a small finite client. The question of whether the observable ever vanishes is not settled here.

## 1. The question and the class

Use Toromi’s probability-normalized torus of side $2\pi$, viscosity one, zero force. Data are real, mean-zero, solenoidal $H^5$ fields. On its maximal interval $[0,T_a)$ let $u$ be the unique strong solution from $a$. Use $C H^5\cap C^1 H^3$ on compact attained intervals. Write

$$
B(u,v)=-\Pi[(u\cdot\nabla)v],\qquad
W_j(v)=\sum_{k\ne0}|k|^j |\widehat v(k)|_2.
$$

The sum counts signed keys and uses Euclidean lengths and complex vector norms. $W_0$ is the Wiener norm, not the spatial $L^\infty$ norm. Define

$$
 I_a(t)=\int_0^t W_0(u)^2\,ds,\qquad
 G(a)=\lim_{t\uparrow T_a}\exp[-I_a(t)].
$$

This limit exists by monotonicity, including at infinity. It is a number in $[0,1]$, not a probability. A definition in a formal system should use an infimum over **attained** times of the finite exponential, not a totalized trajectory beyond its lifespan or a real integral taking a default value when the improper integral diverges.

**Proposed conclusions.** $G>0$ exactly on the global strong data. The same scalar obeys a restart identity, a uniform Lipschitz estimate and a two-sided residual estimate independent of the horizon. There are finite rational verifiers for arbitrarily accurate enclosures of it. The equality $G=0$ is a separate question. Neither finite precision nor failure to obtain a positive lower bound decides it.

## 2. Why the zero set is the breakdown set

The following inputs must hold on existing strong prefixes; none assumes global regularity. The relevant Toromi sources are listed at the end.

* The energy identity gives $\int_0^t\|u\|_{\dot H^1}^2\le\|a\|_2^2/2$.
* A uniform bound on $I_a$ over existing prefixes excludes a finite maximal endpoint. One route is $(\|u\|_{\dot H^3}^2)'\le64 W_0(u)^2\|u\|_{\dot H^3}^2$ and the $H^3$ continuation alternative.
* For mean-zero solenoidal fields, $W_0(w)^2\le W_{-1}(w) W_1(w)$. The projected bilinear symbol satisfies
  $$W_{-1}(B(f,g)+B(g,f))\le W_0(f)W_0(g).$$
  To see the constant, pair the two orders at output $k$ and use transversality to replace the differentiated frequency by $k$. With $e=k/|k|$, write the input vectors as parallel scalars and transverse vectors. After projection and division by $|k|$, the pair has norm at most $|f_\parallel||g_\perp|+|g_\parallel||f_\perp|\le|f||g|$. Sum over the two independent signed input keys. Setting $g=f$ gives the factor $1/2$ for the self term.

Thus $X=W_{-1}(u)$ satisfies $X'+W_1(u)\le W_0(u)^2/2\le XW_1(u)/2$ a.e. If at some attained time $X<1$, it stays below one, and the future integrated $W_0^2$ is bounded by $2X$ at entry. This proves globality from that time. Conversely, on a global solution the energy bound gives times tending to infinity at which $\|u\|_{\dot H^1}$ tends to zero. Cauchy–Schwarz gives $X\le\sqrt Z\|u\|_{\dot H^1}$, where $Z=\sum_{k\ne0}|k|^{-4}\le52$ on the full lattice (at max-radius $r$ there are $24r^2+2$ keys and $\sum r^{-2}\le2$). No sublattice assumption is required. A global solution therefore has finite total $I_a$. This proves

$$G(a)>0\quad\Longleftrightarrow\quad T_a=\infty.$$

The same computation bounds the physical time needed to enter $X<1$ or break down: while $X\ge1$, enstrophy is at least $1/52$. Thus no solution can spend more than $26\|a\|_2^2$ in that region. A convenient strict horizon is $1+26\|a\|_2^2$. This is not a bound on the computational work required to reach it.

Uniqueness and the maximal restart law give $G(a)=e^{-I_a(t)}G(u(t))$ at every attained time. For integer $N\ge1$ the periodic rescaling $a_N(x)=N a(Nx)$ has the same $G$: the corresponding evolution is $Nu(Nx,N^2t)$, with $W_0$ multiplied by $N$, and physical time divided by $N^2$. Either a global trajectory rescales globally or its diverging prefix action forces $G(a_N)=0$ by uniqueness on the rescaled prefixes. $W_{-1}$ is unchanged by this operation. This does not say the physical field has reproduced a scaled copy of itself.

## 3. The estimate to attack first

Let $V$ be a continuous piecewise $C^1$ path of admissible trigonometric polynomials on $[0,H]$, $H>0$. It need not be an exact solution. Put

$$
 \rho=V'-\Delta V-B(V,V),\quad r=W_{-1}(\rho),\quad
 p(t)=\exp\left(-\int_0^t W_0(V)^2\,ds\right),\quad
 C=3W_{-1}(a-V(0))+3\int_0^H p(s)r(s)\,ds.
$$

The proposed estimate is

$$\boxed{|G(a)-p(H)G(V(H))|\le C.}\tag{1}$$

There is **no assumption that the exact flow from $a$ reaches $H$**. This distinction is essential. For the proof only, extend $V$ after $H$ by the maximal exact trajectory from $V(H)$; set the defect to zero on that extension. Its limiting weight is $p(H)G(V(H))$. All comparisons below use only the common attained interval. The argument also applies to an exact comparison trajectory starting at zero elapsed time, giving the Lipschitz case without requiring a polynomial.

Let $q=e^{-I_a}$, $A=W_0(V)$, $U=W_0(u)$, $x=W_{-1}(u-V)$, $y=W_0(u-V)$, $z=W_1(u-V)$. On each compact common prefix,

$$
 x'+z\le Ay+\tfrac12y^2+r,\qquad y^2\le xz,\qquad |U-A|\le y.
$$

To justify the first inequality, subtract the equations, pair both cross orders before estimating, and apply the norm inequality to each coefficient. For $H^5$ paths the time derivative is continuous in $H^3$ on each smooth piece, hence in $W_{-1}$ by Cauchy–Schwarz. The sums of the absolute coefficient derivatives with weight $|k|^{-1}$ are integrable there. The weighted sum of coefficient norms is absolutely continuous, and the inequality passes through finite sums to the limit. At zero coefficients use the a.e. norm inequality, never division by zero. The same reasoning applies to $D=|p-q|$:

$$
 D'\le -U^2 D+p|U^2-A^2|\le p(2Ay+y^2).
$$

The first line uses $(p-q)'=-U^2(p-q)+p(U^2-A^2)$. This placement of the two weights matters. For $x\le1/3$ the potential $D+3px$ obeys

$$
\begin{aligned}
 (D+3px)'&\le p[-3z+5Ay+\tfrac52 y^2-3A^2x+3r]\\
 &\le p[-z/12+3r].
\end{aligned}
$$

Indeed $5Ay\le 3A^2 x+25z/12$ by the square inequality and $\tfrac52y^2\le5z/6$. This does not assume $x>0$.

**Stop comparing fields, not the equation.** If $x(0)\ge1/3$, (1) is trivial. Otherwise integrate until first contact with $1/3$. At contact $D+3px=D+p\ge\max(p,q)$. Both weights are nonincreasing, so the absolute difference of their eventual limits is bounded by this same number. If contact never occurs, take the limit along the common lifespan. At a finite earlier endpoint its trajectory's weight tends to zero by Section 2; the other eventual weight is at most its weight there. If both lifespans are infinite, both limits are reached along the common interval. These cases include contact approached only at the endpoint. Thus (1) follows without continuing a solution through a singular time.

The proof with two exact trajectories gives

$$\boxed{|G(a)-G(b)|\le3 W_{-1}(a-b).}\tag{2}$$

In particular $G(0)=1$. Replacing the unknown terminal value in (1) gives the entirely finite bounds

$$
 \boxed{\max(0,p(H)(1-3W_{-1}(V(H)))-C)\le G(a)\le\min(1,p(H)+C).}\tag{3}
$$

The lower bound can be improved using any independently certified terminal class. An upper bound is useful even when it gives no positive lower bound. It is not a tube estimate on the state and cannot authorize a signed velocity query by itself.

## 4. Handoffs and finite completeness

A segment has a multiplier $p_i$ and an error price $C_i$. Substitute one terminal estimate into the preceding one: the pair composes as

$$(p_1,C_1)\circ(p_2,C_2)=(p_1p_2,C_1+p_1 C_2).$$

If one reference's end is not the next reference's start, add $3W_{-1}$ of the discrepancy to the **second** local charge before multiplying by the first weight. Do not charge the same discrepancy twice. This is a rule for certificates of $G$; there is no reset of the velocity. The terminal class or field must still be identified. A pair of numbers alone does not reconstruct a state.

Take rational horizons, finitely many Fourier rows, rational real and imaginary coordinates, and paths piecewise polynomial over rational subintervals. Preserve conjugacy, zero mean and transversality exactly. Evaluate the full ordered convolution including outputs outside the support of $V$. Square roots, the integral and the exponential can be enclosed to arbitrary precision by outward rational bounds, for example by subdivision with polynomial derivative bounds and range-reduced Taylor series. A finite transcript includes these bounds; a floating-point integral is not a certificate.

**Why the intervals can be made arbitrarily short.** On a fixed attained compact prefix, approximate the exact solution in $C H^5\cap C^1 H^3$ by such paths. First project onto a finite symmetric cube; the tails converge uniformly on compact time images of $u$ and $u_t$ in the respective norms. On the finite set approximate coefficient derivatives uniformly by rational polynomials, integrate with approximate rational initial values, and project onto the rational transverse planes, keeping reality. This gives convergence of $W_0$, of the initial mismatch, and of the residual in $L^1 W_{-1}$: the Laplacian costs $W_1$, and the nonlinear term uses the paired bound above. Hence $p(H)$ tends to the exact prefix weight and $C$ tends to zero.

On a global trajectory choose an attained rational endpoint with $W_{-1}$ arbitrarily small (Section 2 and continuity). On a finite maximal trajectory choose an attained rational endpoint where the exact prefix weight is arbitrarily small. In the first case the two ends of (3) meet because the terminal penalty and price go to zero. In the second, the upper end alone goes to zero. Thus for an input given by effective $W_{-1}$ approximations, promised to belong to the state class, dovetail the rational trials and interval precisions until a strict width target is met. Every positive accuracy request terminates under the proof above. This is an existence and computability argument, not a reasonable runtime claim. It neither promises to recognize zero in finite time nor assumes every datum is computable.

## 5. Where a problem-wide result would live

Let $K_R$ be the closed ball of admissible data with $\|a\|_{\dot H^5}\le R$ for a positive integer $R$. By Cauchy–Schwarz the $W_{-1}$ tail outside $|k|_\infty\le N$ is at most

$$
 R\Big(\sum_{j>N}26j^{-10}\Big)^{1/2}\le R\sqrt{26/9}\;N^{-9/2}.
$$

A diagonal subsequence and the finite partial norm bounds keep the limit in $K_R$. This is compactness in $W_{-1}$, not in strong $H^5$. The closed ball has effective finite nets: project to a cube, contract the finite-dimensional ellipsoid slightly toward zero, then round on a rational mesh in its transverse subspace with the known norm slack. The mesh size can be chosen from the finite weights and dimension. Include conjugates and avoid a floating-point boundary decision. Together with (2) and Section 4 this gives a candidate algorithm to enclose

$$m_R=\min_{a\in K_R}G(a)$$

to any prescribed positive accuracy. Alternatively, verify the lower bound by a finite cover and the upper by one client. The direct tail estimate also prices measurement: if two members of this ball agree on the cube, their values of $G$ differ by at most $6R\sqrt{26/9}\,N^{-9/2}$.

Here is a precise target entirely in finite reference paths. Quantify over continuous rational paths of the type above; the terminal state need not be small. Put

$$U(V)=p_V(H)+3\int_0^H p_V(s)W_{-1}(\rho_V(s))\,ds.$$

Then the proposed equivalence is

$$
\begin{aligned}
 &\text{Some smooth admissible periodic datum has finite maximal time}\\
 &\quad\Longleftrightarrow\quad
 \exists R\in\mathbb N_{>0}\;\forall j\ge1\;\exists V_j,H_j:\quad
 \|V_j(0)\|_{\dot H^5}\le R,\qquad U(V_j)<2^{-j} .
\end{aligned}
$$

For the forward direction take $R$ strictly larger than the norm of the singular datum and approximate arbitrarily expensive attained prefixes as in Section 4. One may impose $H_j<1+26R^2$ by Section 2. In the reverse direction, (3) with zero initial mismatch makes $G(V_j(0))$ tend to zero. Compactness and (2) yield a single $H^5$ datum with $G=0$. To pass to **smooth** data restart strictly inside the maximal interval, using positive-time spatial smoothing and uniqueness. This last bridge must be proved or imported explicitly, not silently folded into the compactness argument. For a formulation avoiding it, keep the $H^5$ conclusion or impose compact analytic data and separately justify coverage. A complete formal identification with a classical problem statement also needs the pressure, time regularity and normalization bridges.

The strict comparison $U(V_j)<2^{-j}$ can be witnessed by a finite rational upper estimate. This conclusion does not require the successive finite paths to be nested, or to solve the equation exactly. They must pay the full discounted residual and use one fixed initial bound. The result gives **existence**, not a computable selector of the limiting datum. Arbitrarily many small signed successes without these hypotheses are not evidence for the quantified claim.

The two research directions become: prove $m_R>0$ for every $R$, or find one $R$ and a construction of the displayed paths for every $j$. Neither direction is completed by this reduction. No finite list of successful trials proves the latter. In particular, an all-time regular shear $a=A e_y\cos x$ has $G(a)=e^{-A^2/2}$: arbitrarily small positive answers are easy without a common initial bound.

## 6. A client the estimate did not start with

Use $a=(C\cos z,A\cos x,B\cos y)$ and $V(t)=\phi(t)a$ with $\phi(t)=(1-t/N)^N$ for $0\le t\le N$, $N$ a positive integer. All input keys have length one. Thus $\Delta a=-a$ and

$$
\rho=(\phi'+\phi)a-\phi^2 B(a,a).
$$

Put $s=|A|+|B|+|C|$, $c=|AB|+|BC|+|CA|$. The three mixed products occupy disjoint diagonal frequencies of length $\sqrt2$, are transverse there, and have combined $W_{-1}$ mass $c/\sqrt2$. They are disjoint from the six signed axes. The program reconstructs the ordered products rather than dropping them. With $b=N/(2N+1)$, elementary integration gives

$$\int\phi^2=b,\quad\int|\phi'+\phi|=1/(N+1),\quad p(N)=e^{-s^2 b}.$$

Since $V(N)=0$, the terminal value is exactly one. Dropping the favorable discount on the defect gives the test

$$|G(a)-e^{-s^2 b}|\le 3\left(s/(N+1)+bc/\sqrt2\right).$$

For $(A,B,C)=(2,1/100,1/100)$ and $N=256$, this yields $G(a)>3/50$, although $W_{-1}(a)=2.02$ exceeds the sufficient strict threshold $2$ from the self estimate. By (2) this also covers all admissible data strictly within $1/50$ of this centre in $W_{-1}$. This is a calibration of the proposed estimate, not a claim that this family was previously inaccessible by other methods. The same crude certificate with $(1,1,1)$ yields only $[0,1]$; it has not classified that solution.

A higher-value adversarial example for a future implementation is a **cut and rejoin**. For a pure heat shear of amplitude $A$, the exact weight through $t$ is $p=\exp[-A^2(1-e^{-2t})/2]$. At the join replace the reference by zero. Ignoring the jump would falsely give $G(a)=p$ instead of $e^{-A^2/2}$. Charge the jump by (2). This is a test of the meaning of a handoff, not just a parser test.

## 7. Relation to earlier work and points of attack

These sources are starting points, not priority claims. External papers do not supply this specific certificate estimate by citation alone.

* [Toromi: conventions](https://github.com/Protonk/toromi/blob/4dd3032e86ac94af25427ceb5c076e896ba0a676/spec/conventions.md), [global control notes](https://github.com/Protonk/toromi/blob/4dd3032e86ac94af25427ceb5c076e896ba0a676/experiments/global-control/README.md), [existing integrated difference comparison](https://github.com/Protonk/toromi/blob/4dd3032e86ac94af25427ceb5c076e896ba0a676/formal/Toromi/GlobalControlRelative.lean), [maximal flow and the project’s question](https://github.com/Protonk/toromi/blob/4dd3032e86ac94af25427ceb5c076e896ba0a676/PLAN.md). The existing relative application uses the doubled shear. Generalizing the endpoints and admitting arbitrary defects is work to do.
* [Morosi–Pizzocchero, approximate solutions on tori](https://arxiv.org/abs/1104.3832), especially Propositions 3.3 and 4.5; [Ambrose–Lopes Filho–Nussenzveig Lopes on periodic Wiener solutions](https://arxiv.org/abs/2205.12383). Check normalization, data classes and the smoothing argument independently.
* [Chernyshenko–Constantin–Robinson–Titi](https://arxiv.org/abs/math/0607181), [Robinson–Sadowski](https://arxiv.org/abs/math/0701268), [Marín-Rubio–Robinson–Sadowski](https://doi.org/10.1016/j.jmaa.2012.10.064), and [Tao’s quantitative compactness formulation](https://arxiv.org/abs/0710.1604). Do not claim to originate finite verification, compactness or uniform-boundedness reformulations. Compare also [Silva on families of periodic flows](https://arxiv.org/abs/2609.16157).
* [Meng–Zhou–Liu, Zubov–Koopman operators](https://arxiv.org/abs/2311.15119), Sections III–IV. The exponential of a negative accumulated cost and multiplicative evolution have precedents in domain-of-attraction theory. Here the issue is an unbounded PDE generator, partial maximal flow and a residual bound through **either** possible first endpoint. No finite-dimensional result is imported as the argument.

Primary attack surfaces: the symmetrized symbol for complex rows; absolute continuity versus the available right-derivative interface; the moment $x=1/3$; the shorter of the two lifespans; completeness under approximation of the full residual; compactness and the smoothing step. A loss of a factor two, an unjustified use of a trajectory beyond its maximal endpoint or a hidden regularity oracle would be material. No general computability or zero-decision theorem should be advertised before those interfaces are specified.
