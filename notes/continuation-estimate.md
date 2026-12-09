# A paid change of Fourier approximation

Work with smooth real mean-zero solenoidal data on the normalized $2\pi$ torus. Write $A(a,b)=\mathbb P((a\cdot\nabla)b)$ and $\Lambda=(-\Delta)^{1/2}$. Toromi's signed operator in code is $B=-A$. Define
\[
 |u|_s^2=\sum_{k\ne0}|k|^{2s}|u_k|^2,\qquad
 \mathcal E(v)=v_t-\nu\Delta v+A(v,v).
\]
The source uses characters $(2\pi)^{-3/2}e^{ikx}$ in unnormalized volume. Its Fourier coefficients and Sobolev norms are $(2\pi)^{3/2}$ times ours. We use its comparison and continuation argument with constants derived below. In its notation take $n=3>1+3/2$, data in $H^5_{\Sigma0}$, approximation in $C H^5_{\Sigma0}\cap C^1 H^3_{\Sigma0}$, and continuous, nonnegative growth and residual estimators. Our actual data and references are smooth. The bounds depend only on the indicated lower norms. [Morosi–Pizzocchero, §§3–5, Proposition 4.5, v1](https://arxiv.org/pdf/1104.3832v1)

## Two constants in this normalization

At lattice radius $m=|k|_\infty\ge1$ there are $(2m+1)^3-(2m-1)^3=24m^2+2$ keys. Thus $\sum_{k\ne0} |k|_\infty^{-4}\le26\sum_{m\ge1}m^{-2}\le52$ by telescoping after the first term. Multiplication by $w_k=|k|_\infty^{-2}$ maps $\ell^2$ to $\ell^1$ with norm at most $8$. Set $w_0=0$. For $p,q\ne0$, $k=p+q$ the two normalized kernels are
\[
 M_K=\frac{|k|^3}{|p|^3|q|^3}\le4(w_p+w_q),\qquad
 M_G=\frac{\big||k|^3-|q|^3\big|}{|p|^3|q|^2}\le6(w_p+w_q).
\]
The first follows by cubing the triangle inequality. For the second factor the difference of cubes, use $\big||k|-|q|\big|\le |p|$ and bound the quadratic factor by $6(|p|^2+|q|^2)$. For nonnegative arrays, holding $q$ fixed and applying Cauchy–Schwarz gives $\sum_p a_p c_{p+q}\le\|a\|_2\|c\|_2$. Apply this to each of the two weighted summands. The trilinear forms with kernel $M_K,M_G$ are bounded by $64,96$ respectively times $\|a\|_2\|b\|_2\|c\|_2$. In Lean the inputs are arbitrary finite subsets of the **actual integer lattice**, supported away from zero, with an output patch containing every ordered sum. The proof computes shell cardinality, uses Euclidean length and obtains constants independent of the containing cube. Exhaustion and monotone convergence give the same bounds for nonnegative $\ell^2$ arrays. [Kernel proof of the finite constants](../formal/Toromi/Sobolev.lean)

For the first NS estimate take input magnitudes $a_p=|p|^3|u_p|$, $b_q=|q|^4|v_q|$ and an $\ell^2$ dual test at the output. The bilinear dot contributes at most $|q||u_p|$, and orthogonal pressure projection is contractive. This gives $|A(u,v)|_3\le64|u|_3|v|_4$ by duality. For the second, pair $\Lambda^3 A(u,v)$ with $\Lambda^3 v$. Drop the pressure against the transverse test and subtract $(u\cdot\nabla)\Lambda^3 v$, whose real pairing with $\Lambda^3 v$ vanishes by periodic integration of a divergence. The commutator supplies the signed multiplier $|k|^3-|q|^3$. Now take $b_q=|q|^3|v_q|$ and $c_k=|k|^3|v_k|$. This yields
\[
 |\langle A(u,v),v\rangle_3|\le96 |u|_3 |v|_3^2.
\]
Lean checks both ordered work bounds for complex vector coefficients, the orthogonality of the explicit pressure subtraction, and the finite Kato pairing by swapping the two test wavevectors. On the entire lattice it proves absolute summability and both bounds for ordered work under square summability of the displayed weighted input and dual arrays. [Vector pairing and cancellation](../formal/Toromi/SobolevPairing.lean) · [Full series](../formal/Toromi/SobolevSeries.lean)

For the physical derivative these proofs first apply to polynomials. For smooth fields Fourier partial sums converge in all the Sobolev norms used and their derivatives and products converge. For the indicated $H^5$ class one may approximate in $H^5$, use the product bound and pass in the $H^3$ pairing. Real-valuedness and divergence-free inputs are used for the transport cancellation.

## From the residual to a lifespan

On the common interval of a reference and the maximal strong solution put $e=u-v$, $E=|e|_3$. Its equation includes $-\mathcal E(v)$. The viscous term in half the squared norm derivative is $-\nu |e|_4^2\le-\nu E^2$ because the shortest nonzero wave has length one. Apply the two estimates to the three ordered error terms and Cauchy–Schwarz to the residual. If $E>0$ this gives
\[
 D^+ E\le -\nu E+(96D_3+64D_4)E+96E^2+\eta.
\]
At $E=0$, the equation gives $e'=-\mathcal E(v)$ at that instant, so the upper right derivative of the norm is at most $\eta$. The earlier three-shear relative-energy estimate is in $L^2$. It bounds a receiver on a supplied smooth lifespan. Extending the solution here uses $H^3$. Here $D_j\ge |v|_j$ and $\eta\ge|\mathcal E(v)|_3$. For $r(0)\ge E(0)$ and $r'$ above the right-hand side evaluated at $r$, scalar comparison bounds $E\le r$. The polynomial in $r$ is locally Lipschitz. Strict affine supersolutions as used below also follow directly by a first-contact comparison for right slopes, proved in Lean. No argument divides by zero.

A bounded error on an existing interval alone would leave its lifespan open. The periodic local strong IVP has the continuation alternative that finite maximal time forces unbounded $H^3$ norm, by Morosi–Pizzocchero Proposition 3.3. The $H^3$ bound controls the velocity gradient and is above the local well-posedness threshold. Thus $|u|_3\le D_3+r$ extends the strong solution past any proposed finite maximal endpoint at which these bounds stay finite. Smooth initial data retain higher regularity on compact subintervals by the higher-order energy estimates. With these bounded affine radii the argument includes each displayed **closed** endpoint, even though Proposition 4.5 is stated on a half-open control interval. Shifting time applies the same theorem to the actual $u(t_1)$. Local uniqueness joins the solutions. [Source, Propositions 3.3 and 4.5](https://arxiv.org/pdf/1104.3832v1) · [Scalar comparison and recentering](../formal/Toromi/Handoff.lean)

## Two explicit controls

Set $\nu=1$. For $F_j=(\cos jy,0,\sin jy)$ the two conjugate coefficients have vector norm squared $1/2$ apiece. Orthogonality gives $|aF_1+bF_2|_s^2=a^2+2^{2s}b^2$. There is no advection for any field of this form. For the constant centers $v=F_1+F_2/8$ and $w=F_1$ the residuals are $F_1+F_2/2$ and $F_1$. The following are squared norm values computed from the full arrays.

| Reference | $\lVert\cdot\rVert_3^2$ | $\lVert\cdot\rVert_4^2$ | $\lVert\mathcal E\rVert_3^2$ | Usable bounds $(D_3,D_4,\eta)$ |
|---|---:|---:|---:|---|
| $v$ | 2 | 5 | 17 | $(2,3,5)$ |
| $w$ | 1 | 1 | 1 | $(1,1,1)$ |

For **all** smooth initial data within $1/4$ of $v$ in $H^3$, use $r_1(s)=1/4+512s$ for $0\le s\le1/1024$. Here $r_1\le3/4$ and the scalar right-hand side is strictly below 512. At the interior time $t_1=1/2048$, $r_1=1/2$. Since $|v-w|_3=1$, the new initial error is at most $3/2$. Use $r_2(s)=3/2+1024s$ for $0\le s\le1/1024$. Here $r_2\le5/2$, and even discarding $-r_2$ gives an upper bound $160(5/2)+96(5/2)^2+1=1001<1024$. This reaches physical time $3/2048$, beyond the first certificate. The new bound is uniform over the whole incoming ball. It also covers smooth data that have no shear symmetry. The triangle charge is sharp for an unrestricted ball, along the line of the removed harmonic. [Finite center checks](../formal/Toromi/Collision.lean) · [Rational inequalities in Rocq](../rocq/Toromi/Handoff.v) · [Real inequalities in Lean](../formal/Toromi/Handoff.lean)

For the three-wave collision use the center zero. Both signs have squared $H^3$ norm $(5\cdot5^3+10^3+2^3)/2=1633/2<32^2$. The full spectrum determines this norm. With $r=32+393216t$, $0\le t\le1/12288$ gives $32\le r\le64$ and $-r+96r^2<393216$. This certifies existence and an $H^3$ bound for **every** compatible smooth datum with that norm bound. It authorizes the same action for histories whose future low energies differ. The zero reference solves the equation exactly and its initial error covers both nonzero data.

For the unrestricted two-center $H^3$ handoff the steps above form a paper proof. The libraries check the finite Kato pairing and full ordered Fourier series bounds, real scalar comparison, recentering cost, Fourier arrays and rational budgets. The two-harmonic update also has a direct Lean proof for the actual heat multipliers. The subsequent produced-mode episode constructs the maximal strong periodic IVP at viscosity one, derives the Sobolev norm slope including at zero error, and applies the bounded-norm restart criterion with its own reference and budgets. [Strong analytic bridge](periodic-stability-kernel.md) · [Actual successor](../formal/Toromi/DoubledShear.lean) · [Claim ledger](../CLAIMS.md#autonomous-continuation)
