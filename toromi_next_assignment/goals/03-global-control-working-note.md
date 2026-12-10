# Is the doubled shear a global control?

**Status.** Paper argument for independent review, not part of Toromi's kernel replay. The companion `toromi_global_control.py` checks only finite sums and scalar margins with integer and rational arithmetic. No general regularity claim is made. There are two separate targets: A (the actual datum) and B (the restart neighborhood). Audit A first. B can fail without affecting A.

## Statements to test

Use the unforced incompressible Navier–Stokes equation on the $2\pi$ torus, viscosity one, measure $dx/(2\pi)^3$, complex coefficients in the $e^{ik\cdot x}$ convention, Euclidean vector and Frobenius matrix norms. All fields are real, mean-zero, solenoidal. Use the periodic strong IVP and the bounded-$\dot H^3$ continuation criterion already available in Toromi. Let $|v|_s^2=\sum_{k\ne0}|k|^{2s}|\hat v(k)|^2$, where $|k|$ is Euclidean. Write $\mathcal A(v)=\sum_k2^{|k|_1}|\hat v(k)|$ and $W_j(v)=\sum_{k\ne0}|k|^j|\hat v(k)|$. These are different Fourier norms. Set $a=(\cos 2z,\cos x,\cos y)$ and $u(0)=a$.

**A.** The maximal strong solution from $a$ exists for every positive time. Its enstrophy satisfies $|u(t)|_1^2\le3e^{-t/100}$. In particular, the short-time signed effects of the paper occur on a globally regular trajectory.

**B.** Set $\tau=2^{-15}$, $T=\tau+\tau^3$. For any $0\le b\le T$, take a legal fresh $H^5$ field $v$ with

$$\mathcal A(v)\le128,\qquad \|v-V(b)\|_2\le391b^4,$$

where $V$ is the published cubic. Here and below $\|\cdot\|_2$ without a Sobolev subscript denotes normalized spatial $L^2$. The fresh solution from $v$ is also global. No signed band and no half-period symmetry are assumed for $v$. This covers the numerical ceilings 16, 32, 64, 128 of the published schedule, **not** an unrestricted mass parameter. It gives no perpetual preservation of the cubic approximation, signs, or analytic weight. The two fresh witnesses in §5 have opposite next rates and both lie in this class.

## A1. A symmetry and an explicit lattice constant

The datum is invariant under translation by $\pi$ in $z$. Translation equivariance and local uniqueness preserve this symmetry on every existing interval. The velocity, gradient, and strain are therefore supported on $\Lambda=\mathbb Z^2\times2\mathbb Z$. This is a property of the identical unforced solution; no filtering is performed. Write

$$Z=\sum_{k\in\Lambda\setminus\{0\}} |k|^{-4}.$$

On the box $|k|_\infty\le48$, round each summand upwards to a multiple of $10^{-10}$. The sum of the resulting integer numerators is $85\,034\,866\,276$ on 461,040 signed keys. The companion checks it both by direct enumeration and by sign and interchange symmetries. The cube of radius $r$ contains $(2r+1)^2(2\lfloor r/2\rfloor+1)$ keys including zero. Subtracting consecutive counts, the shell has $8r^2$ keys for odd $r$ and $16r^2+2$ for even $r$. Its contribution for $r>48$ is at most $17/r^2$. Therefore

$$Z\le\frac{85\,034\,866\,276}{10^{10}}+\frac{17}{48}<\frac{89}{10}<9.$$

For later use, $Z_4=\sum_{k\in\Lambda\setminus\{0\}}(|k|^4+4|k|^2)^{-1}<5$. Subtract from $89/10$ just the discounts on the four, four and six keys at squared lengths $1,2,4$ respectively: $16/5+2/3+3/16$. The resulting upper bound is $1163/240<5$.

## A2. The sharp factor that matters here

For a mean-zero matrix field $G$ supported on $\Lambda$,

$$\|G\|_{L^4}^2\le\sqrt Z\,\|\nabla G\|_{L^2}^2.$$

Here is a proof with no embedding constant left unspecified. For each output key $k$, bound the coefficient of $|G|^2$ by $\sum_{p+q=k} |\hat G(p)|\,|\hat G(q)|$, omitting zero inputs. Cauchy–Schwarz gives its square at most

$$\left(\sum_{p+q=k}\frac{1}{|p|^2|q|^2}\right)\left(\sum_{p+q=k}|p|^2 |\hat G(p)|^2 |q|^2 |\hat G(q)|^2\right).$$

The first factor is at most $Z$, by Cauchy–Schwarz and the injection $p\mapsto k-p$. Sum the second factor over all outputs (including zero) and use Parseval. One may first prove this for polynomials and pass by $H^1$ approximation. There is **no** inference that taking the pointwise modulus preserves mean zero.

Let $D=\tfrac12(\nabla u+\nabla u^\top)$, $\omega=\operatorname{curl}u$, $X=|u|_1$, $R=|u|_2$. The vorticity equation, periodic integration, and the Betchov identity give

$$\tfrac12(X^2)' + R^2=\int\omega^\top D\omega\,d\mu=-\tfrac43\int\operatorname{tr}(D^3)\,d\mu.$$

For the periodic identity write $\nabla u=D+\Omega$ with $\Omega$ skew and $\Omega^2=(\omega\otimes\omega-|\omega|^2I)/4$. Thus $\operatorname{tr}((\nabla u)^3)=\operatorname{tr}D^3+(3/4)\omega^\top D\omega$. Since $\nabla u$ has trace zero, its cubic trace is three times its determinant. The determinant integrates to zero: it is $\operatorname{div}(u_1(\nabla u_2\times\nabla u_3))$. This proves the needed identity on this torus, independently of whole-space conventions.

For a real symmetric trace-free $3\times3$ matrix, $|\operatorname{tr}D^3|\le |D|^3/\sqrt6$. One purely algebraic proof is to pair $D$ with $D^2-(\operatorname{tr}D^2)I/3$. The squared norm of the latter is $|D|^4/6$ because $\operatorname{tr}D^4=(\operatorname{tr}D^2)^2/2$. These identities can also be checked directly in five independent entries. See Miller (2019), eq. (4.35) and Prop. 4.8, for the strain identity and sharp determinant bound.

By transversality and Parseval, $\|D\|_2=X/\sqrt2$ and $\|\nabla D\|_2=R/\sqrt2$. The matrix has zero mean. Using Hölder and the lattice estimate,

$$\left|\int\omega^\top D\omega\,d\mu\right|\le\frac4{3\sqrt6}\|D\|_2\|D\|_{L^4}^2\le\frac{\sqrt Z}{3\sqrt3}X R^2.$$

Consequently $\tfrac12(X^2)'\le-(1-\sqrt{Z/27}\,X)R^2$. The datum has $X(0)^2=(4+1+1)/2=3$. In particular $\sqrt{Z/27}X(0)=\sqrt Z/3<199/200$. By continuity and the strict room at the initial value, $X$ cannot increase above $\sqrt3$ (one can first work up to any intermediate threshold strictly below $\sqrt{27/Z}$). Since $R^2\ge X^2$, $X(t)^2\le3e^{-t/100}$ on every existing prefix.

This part works more generally for smooth data on any preserved frequency sublattice with $Z_\Lambda |u(0)|_1^2<27\nu^2$ at viscosity $\nu>0$. Failure of the inequality is not a prediction of growth.

## A3. An integrated budget and the continuation step

The strict constant alone suffices for A. A better integral price is useful for B. Set $\theta=199/200$ and $c=\theta/\sqrt3$. On every existing prefix, divide the last inequality by $1-cX>0$ and integrate. The primitive in $X^2$ is continuously differentiable even at zero:

$$\int_0^t R^2\,ds\le \int_0^{\sqrt3}\frac{r\,dr}{1-cr}=\frac3{\theta^2}[-\log(1-\theta)-\theta]<15.$$

Here $\log200<11/2$ by a finite positive Taylor sum. Energy gives $\int_0^t X^2\,ds\le\|a\|_2^2/2=3/4$. Cauchy–Schwarz with $Z_4$ yields

$$W_0(u)^2\le Z_4(R^2+4X^2),\qquad \int_0^t W_0(u)^2\,ds<5(15+3)=90.$$

**Bridge to the existing continuation criterion.** For any strong field $f$ on the torus, $N(f)=-\Pi\operatorname{div}(f\otimes f)$ satisfies $|N(f)|_2\le8 W_0(f)|f|_3$. Indeed, use the contraction of the projection, $|k|^3\le4(|p|^3+|q|^3)$ for $p+q=k$, and discrete Young convolution on each of the two terms. Pair with $f$ at Sobolev order 3, moving one derivative onto $f$:

$$\tfrac12(|f|_3^2)' + |f|_4^2\le 8W_0(f)|f|_3|f|_4\le \tfrac12 |f|_4^2+32 W_0(f)^2|f|_3^2.$$

Gronwall on each existing prefix now bounds $|u|_3$ uniformly. A finite maximal endpoint contradicts the periodic strong-solution continuation alternative. This completes A. One can also use periodic $H^1$ local theory directly for A; the displayed route uses the $H^3$ criterion already in Toromi and will apply unchanged in B.

## B1. Compare with the trajectory, not a reset cubic

For a legal fresh field $v$ as in B, let $f(s)$ be its own maximal solution, $g(s)=u(b+s)$ the already-global reference, and $w=f-g$. At receipt, $\|w(0)\|_2\le782 b^4$ by two applications of the published cubic enclosure. Also $\mathcal A(w(0))\le128+16=144$ because $b\le T<2\tau$. Neither bound is a claim that every fresh field is the original endpoint.

For $|k|_\infty\le64$, the full lattice shell at $r\ge1$ has $24r^2+2\le26r^2$ keys, so Cauchy–Schwarz costs at most $\sqrt{26\cdot64}<41$ in the low-frequency $W_{-1}$ sum. Outside the box the exponential weight is at least $2^{65}$. Thus

$$x(0):=W_{-1}(w(0))\le41\cdot782/32000^4+144\cdot2^{-65}<2^{-44}.$$

## B2. Why the pressure projection matters to this comparison

Set $x=W_{-1}(w)$, $y=W_0(w)$, $z=W_1(w)$, $A=W_0(g)$. Work on existing compact prefixes. For $k\ne0$ let $r=k/|k|$. Two complex vector inputs $a',b'$ satisfy

$$\left|\Pi_k\big[(r\cdot a')b'+(r\cdot b')a'\big]\right|\le |a'||b'|.$$

Indeed the triangle bound is $|a'_\parallel||b'_\perp|+|b'_\parallel||a'_\perp|$, at most $|a'||b'|$ by the two-dimensional Cauchy–Schwarz inequality. The real direction $r$ works with complex vectors; the convection dot is bilinear. On the summation fiber transversality replaces the derivative frequency by $k$. Pair the two orders of the cross interaction *before* taking norms. The self-interaction is half its own symmetrization. This gives

$$x'+z\le Ay+\tfrac12y^2,\qquad y^2\le xz.$$

This can be read as an integrated inequality. For each nonzero frequency, the coefficient equation gives $(|w_k|)' + |k|^2 |w_k|\le |\widehat{N(f)-N(g)}(k)|$ almost everywhere, including the zero-value case by absolute continuity. Sum after division by $|k|$. On compact strong prefixes $H^5$ gives finite $W_1$, $C^1H^3$ gives summability of the weighted time derivatives by Cauchy–Schwarz, and the convolution estimates give absolute summability. Equivalently integrate finite partial sums first and pass by monotone convergence on the nonnegative terms.

As long as $x\le1/10$, use $Ay\le(9/10)z+(5/18)A^2x$ to get

$$x'+z/20\le (5/18)A^2x.$$

Multiply by the integrating factor. A3 bounds $\int A^2$ by 90 even after the time shift. Hence on any such prefix

$$x(s)+\tfrac1{20}\int_0^s z\,dr\le e^{25}x(0)<3^{25}2^{-44}<1/20.$$

The integrated term is legitimate because the factor is nonincreasing. Continuity prevents a first exit at $1/10$. Thus $\sup x<1/20$ and $\int z<1$ uniformly on the lifespan, giving $\int y^2\le\sup x\int z<1/20$. In particular $\int W_0(f)^2\le 2\int A^2+2\int y^2<181$ on every prefix. Apply the same $H^3$ estimate in A3 and the same continuation alternative. This proves B without imposing any frequency parity on the fresh field.

## C. A separate obstruction to a fixed-partner relay

This is independent of A and B. Allow any smooth unforced solution at viscosity one on an existing interval $[b,b+h]$. Let $J$ be a conjugation-closed finite set of $r$ signed keys of lengths at most $L$, $w=P_J f$, $v=f-w$, and $Q_K$ the orthogonal Fourier projection to $K\le |k|<2K$, with $K>2L$. This decomposition is used only to report contributions. The equation evolves the full field. Write $E_b=\|f(b)\|_2^2$ (twice kinetic energy in the paper's convention). Define the vector of directly attributed velocity increments by

$$D_J=\int_0^h e^{(h-s)\Delta} Q_K [B(w,v)+B(v,w)](b+s)\,ds.$$

The two-low-input term cannot reach the shell. This expression counts every ordered interaction touching $J$ exactly once. The symmetrized projection estimate in B2 bounds the instantaneous shell norm of the mixed source by

$$2K\|\hat w\|_{\ell^1}\|\hat v\|_{\ell^2}\le 2K\sqrt{r}\|w\|_2\|v\|_2\le K\sqrt{r}E_b.$$

Here one uses Young's convolution inequality, orthogonality of the split, and energy decay. The heat operator on that shell costs at most $e^{-K^2(h-s)}$. Thus

$$\|D_J\|_2\le\frac{\sqrt r E_b}{K}(1-e^{-K^2h}),\qquad K\|D_J\|_2^2\le\frac{r E_b^2}{K}.$$

In particular the fixed pair $J=\{\pm e_1\}$ can set a sign but cannot **directly** supply a fixed positive amount of this critical shell measure at arbitrarily high frequencies under a uniform energy bound. A fixed low component may still organize the phases of other interactions. A finite number of measurements may describe contributions from many modes. Neither possibility is excluded.

For one concrete design test, write $Q_K f(b+h)=e^{h\Delta}Q_K f(b)+D_J+D_{\rm rest}$, defining the last term by the full remaining convolution. Choose $K$ as a dyadic scale. To certify $\sqrt K\|Q_K f(b+h)\|_2\ge\eta$ with incoming heat term bounded in those units by $\eta/4$ and $\sqrt{r/K}E_b\le\eta/4$, one necessarily needs $\sqrt K\|D_{\rm rest}\|_2\ge\eta/2$. A sufficient *signed* test uses a unit real solenoidal test supported on the shell, a positive lower bound on its pairing with $D_{\rm rest}$, and absolute bounds on the two other contributions. A velocity shell norm is not an additive partition of kinetic energy among the contributions. If this shell lower bound held with fixed $\eta>0$ for a single solution on unbounded scales at times bounded above, then $|f|_1^2\ge\eta^2 K$ at those times. This is a proposed sufficient diagnostic, not a necessary characterization of breakdown.

## What to review first

1. Rebuild the lattice upper bound independently, including the normalization, $k_z$ parity, and the tail. Check the two Frobenius factors and strain cubic factor. A crude extra factor anywhere can lose the strict margin.
2. For B inspect the symmetrized projector bound, the $1/2$ on the self term, and the passage through zero Fourier coefficients. Recheck that the comparison uses the actual time translate of the global solution. This estimate is not an application of small-data theory to the full datum.
3. Confirm the repository's exact hypothesis on a finite maximal endpoint and the uniform $H^3$ bound. Treat A and B as independent review items. Neither prolongs the observable bounds beyond their published window.

## Sources and relation to the paper

- [Toromi, paper source at 56d3d9b](https://github.com/Protonk/toromi/blob/56d3d9b/paper/signed-fourier-observable.rst), §§1–7; [restart and original-flow statements](https://github.com/Protonk/toromi/blob/56d3d9b/formal/Toromi/NextHandoff.lean); [replay record](https://github.com/Protonk/toromi/blob/56d3d9b/experiments/next-observable/proof-report.txt). The cubic error and exponential mass at receipt are inputs; A does not depend on either of the signed readings.
- E. Miller, [A regularity criterion for the Navier–Stokes equation involving only the middle eigenvalue of the strain tensor](https://arxiv.org/abs/1710.05569), (4.35) and Proposition 4.8. The paper works on $\mathbb R^3$; the periodic identity is derived above.
- T. Tao, [A quantitative formulation of the global regularity problem for the periodic Navier–Stokes equation](https://arxiv.org/abs/0710.1604), Proposition 2.2, for the independent periodic $H^1$ local-theory route. No numerical constants are imported from a different period convention.
- D. M. Ambrose, M. C. Lopes Filho and H. J. Nussenzveig Lopes, [Existence and analyticity of the Lei–Lin solution of the Navier–Stokes equations on the torus](https://arxiv.org/abs/2205.12383), for the periodic Wiener-space setting. The relative estimate and constants above are derived directly.
