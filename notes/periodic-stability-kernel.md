# From a strong Fourier equation to a continuation bound

Use physical time, the periodic cube of side $2\pi$, normalized Haar measure, and the characters $e^{ik\cdot x}$. Write $A_s f=(|k|_2^s\widehat f(k))_k$. Its lattice Hilbert norm is the normalized homogeneous Sobolev norm. Reality, zero mean and transversality hold at each time. The argument allows a right derivative at the incoming endpoint.

## The equation that supplies the slope

Let $u,v\in C_t\dot H^5\cap C_t^1\dot H^3$ on an existing solution prefix. Let $u$ solve unforced NS, and let $v$ have residual $r=v'-\nu\Delta v-B(v,v)$, with $B(v,w)=-\mathbb P((v\cdot\nabla)w)$. Put $e=u-v$ and $E=\|A_3e\|_2$. Subtraction gives

$$
 (A_3e)'=\nu A_3\Delta e+A_3B(v,e)+A_3B(e,v)+A_3B(e,e)-A_3r .
$$

In Lean the path variables are $A_3u,A_3v\in\ell^2(\mathbb Z^3,\mathbb C^3)$. `StrongPairAt` asks for their right Hilbert derivatives, the admissible $H^5$ reference and difference arrays, and the unforced and residual equations at each key. `StrongPairAt.errorEquation` derives the displayed subtraction. For the physical interpretation, $A_3$ is continuous linear on mean-zero $\dot H^3$, so it carries the strong time derivative to the Hilbert derivative. Periodic integration by parts gives $ik_j$ for a spatial derivative. The Fourier series of an $H^5$ velocity and its first derivatives converge absolutely and uniformly by Cauchy–Schwarz and $\sum_{k\ne0}|k|^{-s}<\infty$ for $s>3$. Their product gives the full convolution. The gradient of the periodic pressure is parallel to $k$ at each nonzero key, and its zero Fourier coefficient vanishes. These facts identify the physical equation with the coefficient equations used in Lean. The general physical-space identification is a paper step. [Strong Fourier formulation](../formal/Toromi/StrongFourier.lean) · [Conventions](../spec/conventions.md)

The kernel proves convergence of each full vector convolution from one square-summable input and one square-summable derivative. For $p+q=k$, Cauchy–Schwarz bounds the sum of $\|a_p\||q|\|b_q\|$ because $p\mapsto k-p$ is a bijection. To prove the product belongs to $\dot H^3$, test it against its own projected coefficients on an arbitrary finite output patch. A uniform bound for the sums of squares over every such patch gives square summability over all keys. This proof uses the established product constant 64. [Fixed-key convergence and square summability](../formal/Toromi/StrongFourier.lean)

For the energy pairing the receiver at $k$ is transverse, giving $\langle e_k,P_kz\rangle=\langle e_k,z\rangle$. Each ordered pair contributes the real part of $-i(q\cdot a_p)\langle e_{p+q},b_q\rangle$, weighted by $|p+q|^6$. Absolute convergence justifies collecting these terms by output key. In the transport case subtract the commutator to leave the weight $|p+q|^3|q|^3$. Reality of the advector and $p\cdot a_p=0$ make this signed work antisymmetric under $(p,q)\mapsto(-p,p+q)$. Its series cancels. The three bounds on the work are $96\|v\|_3\|e\|_3^2$ for $B(v,e)$, $64\|e\|_3^2\|v\|_4$ for $B(e,v)$, and $96\|e\|_3^3$ for $B(e,e)$. The Laplacian contributes $-\nu\|e\|_4^2\le-\nu E^2$ since every nonzero frequency has length at least one. Cauchy–Schwarz bounds the residual work by $E\|r\|_3$. [Full work series](../formal/Toromi/PeriodicWork.lean) · [Projected pairing and dissipation](../formal/Toromi/PeriodicStability.lean)

For $E>0$, differentiating the Hilbert norm divides the work by $E$. At $E=0$, mean zero identifies $e=0$ at every key. The entire vector derivative is then $-A_3r$. The norm of the right difference quotient converges to $\|r\|_3$. Consequently, given $D_j\ge\|v\|_j$ and $\eta\ge\|r\|_3$, every real $z$ strictly above

$$
 -\nu E+(96D_3+64D_4)E+96E^2+\eta
$$

eventually bounds all the right slopes. `strong_norm_slope` proves this for the strong coefficient equations, including their starting time. [Slope and zero-error derivative](../formal/Toromi/PeriodicStability.lean) · [Application to the two Fourier equations](../formal/Toromi/StrongFourier.lean)

## Earning the closed endpoint

At viscosity one, let $r_*(t)=r_0+c(t-a)$ be a strict scalar supersolution with $c\ge0$, and start with $E(a)\le r_0$. On every closed interval $[a,t]$ inside the existing maximal interval, comparison gives $E(t)\le r_*(t)$. If a finite maximal time $T_*\le T$ occurred, every preceding $t$ would satisfy $\|u(t)\|_3\le D_3+r_0+c(T-a)$. The bounded-$H^3$ alternative rules this out. Thus the prefix covers the closed time $T$, including the case in which the requested and proposed maximal endpoints coincide. If the maximal interval is infinite, comparison applies directly to $[a,T]$. `strong_prefix` and `strong_certified_interval` check the two implications. The finite-time alternative is an explicit premise of the latter. [Prefix comparison and endpoint exclusion](../formal/Toromi/StrongFourier.lean)

For real, solenoidal, mean-zero $H^5$ data on this torus, $\nu=1$ and zero forcing, Morosi–Pizzocchero Proposition 3.3(i,iii), with $n=3>1+3/2$, supplies a unique maximal solution in the stated class and unbounded $H^3$ norm at a finite maximal time. Their norm is $(2\pi)^{3/2}$ times ours, which preserves boundedness. Proposition 3.3(ii) supplies interior smoothness. For smooth incoming data, higher-order local theory at the initial time agrees with the strong solution by uniqueness. These existence and continuation statements are invoked on paper. The kernels contain no axiom asserting them. The estimates on the returned strong solution use Toromi’s constants. [Morosi–Pizzocchero, v1, Definition 3.1 and Proposition 3.3](https://arxiv.org/pdf/1104.3832v1)

A restart whose incoming value equals the old solution at the same physical time agrees on the overlap. On each common compact prefix bound the reference in $H^3,H^4$ and the continuous $H^3$ difference by $M$. With residual zero, the right slope is bounded by $(96D_3+64D_4+96M)E$. Grönwall from zero gives $E=0$ throughout that prefix. `strong_restart_unique` checks this consequence for the full Fourier fields. Extending the same unique solution then uses its maximal domain above. [Checked uniqueness on overlaps](../formal/Toromi/StrongFourier.lean)

The remaining kernel existence obligation is to construct the local periodic strong IVP for arbitrary admissible $H^5$ inputs and prove that a finite maximal time forces an unbounded normalized $H^3$ norm, or to prove a uniform positive restart time for solutions bounded there. The episode’s signed receiver additionally uses its own $L^2$ enclosure and ordered Fourier comparison.
