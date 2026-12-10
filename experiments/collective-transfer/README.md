# A fixed pair and a receiving shell

Two fields retain the same low-frequency pair and develop opposite signed velocities at a higher key. Reversing one of the other input pairs selects the sign in this trial. We bound the fixed pair’s direct contribution on any attained strong interval, then account for the complete receiving shell on the two new trajectories. Both miss the amplitude fixed before the calculation.

All norms use the probability measure on the original $2\pi$-periodic torus. Write $E_b=\|u(b)\|_2^2$, twice the kinetic energy. Viscosity is one.

## Direct attribution on an existing interval

Fix a finite set $J=-J$ of $r$ **signed** keys of length at most $L$. Set $w=P_Ju$, $v=u-w$ and $Q=Q_K$, the orthogonal projection to $K\le |k|<2K$, where $K>2L$. The terms in
$$
 Q u(b+h)=e^{h\Delta}Q u(b)+D_J+D_{\rm rest}
$$
come from one solution. Integrate $Q[B(w,v)+B(v,w)]$ and $QB(v,v)$, respectively, against the shell heat multiplier over the same physical interval. The low-low product vanishes there by the triangle inequality.

For each output, combine the two orders before taking norms. Against a transverse unit vector their projected sum has absolute value at most $|k|\,|w_p|\,|v_{k-p}|$. Decomposing along the real unit vector $k/|k|$ reduces this to the two-dimensional Cauchy inequality for $(|w_\parallel|,|w_\perp|)$ and $(|v_\perp|,|v_\parallel|)$. Duality gives the vector inequality for complex Fourier coefficients. The high input ranges over the entire complement at each time. Translation of its coefficient sequence costs nothing in the discrete $\ell^2$ norm. Young's inequality gives
$$
 \|Q[B(w,v)+B(v,w)]\|_2\le 2K\sqrt r\,\|w\|_2\|v\|_2.
$$
The time-dependent product gives the tighter price when the separate norms are known. Orthogonality, $2ab\le a^2+b^2$, full-field energy decay and the shell heat multiplier give
$$
 \|D_J\|_2\le\frac{\sqrt r E_b}{K}(1-e^{-K^2h}),
 \qquad K\|D_J\|_2^2\le\frac{r E_b^2}{K}.
$$
For a viscosity $\nu>0$ the integral factor is $(1-e^{-\nu K^2h})/(\nu K^2)$. The verified theorem uses viscosity one. The vector identity allows cancellation. It supplies no additive energy partition and puts no bound on an indirect effect of a background on the subsequent high-high interaction. The $r/K$ estimate presumes control of the number of retained keys and of $E_b$.

At the boundary $K=2L$, a low-low route reaching the shell has two parallel inputs of length $L$. Their advective product vanishes by transversality. Lean checks this borderline cancellation in `CollectiveShell.no_two_low_closed`. The full split is stated with the sufficient strict inequality. With $L=K=1$, take $w=e_y\cos x+e_z\cos y$. At $(1,1,0)$ its low-low coefficient is $-ie_z/4$. That output lies in the proposed shell.

## A matched three-dimensional trial

The [design](design.md) was committed at `478cd09` before the outcomes were calculated. On the same torus it fixes $K=2,H=4$, the receiving shell $4\le|k|<8$, $η=1/64$, $h=2^{-18}$, $J=\{\pm e_1\}$, $d=(1,-1,-1)$, $k_*=(4,2,2)$, and the unit test $\phi=\sqrt{2/3}\,d\sin(k_*\cdot x)$. The two initial states are
$$
 a_\sigma=e_y\cos x + e_z\cos(q\cdot x)+\sigma e_y\cos(r\cdot x),
 \qquad q=(2,2,0),\ r=(2,0,2),\ \sigma\in\{+1,-1\}.
$$
These are two new IVPs. Each retains the axial background, and its three independent wavevectors span three dimensions. The incoming states have identical spectra, squared $L^2$ size $3/2$, dissipation $17/2$, and analytic mass at most 34. In the existing analytic-mass restart estimate, $34+68^2\sqrt h=34+68^2/512<68$ pays for both strong paths and the outgoing mass ceiling. There is no incoming mismatch and the initial receiving shell is empty.

Let $j=\Delta a_\sigma+B(a_\sigma,a_\sigma)$. Contraction at $k_*=q+r$ gives the two unprojected ordered products $-i\sigma e_y/2$ and $-i\sigma e_z/2$. Their projected sum is $i\sigma d/3$, as can also be seen by pairing against $d\perp k_*$. The sole receiving modes of $j$ are this mode and its conjugate, entirely from $B(v_0,v_0)$. Hence $\|Qj\|_2=\sqrt{2/3}$ and $\langle\phi,Qj\rangle=-\sigma\sqrt{2/3}$. The squared shell energy has zero instantaneous derivative at receipt.

At the axial background alone, $v=0$ and the differential of the quadratic remaining work vanishes. Retaining the $q$ cosine changes the comparison. Its differential applied to an arbitrary real solenoidal complement perturbation $e$ is
$$
 \sqrt{2/3}\,(-1,-2,-2)\cdot\operatorname{Re}(\widehat e(k_*-q)+\widehat e(k_*+q)).
$$
Both ordered slots contribute. In these two data $k_*-q=r$, the $k_*+q=(6,4,2)$ coefficient vanishes, and the $r$ cosine has zero self-work on this output. This explains why its one reversed pair selects the sign here. For a fresh complement, the second coefficient and the quadratic remainder have to be priced.

The stationary comparison $a_\sigma$ has complete defect $-j$. The moving comparison $V(s)=a_\sigma+s j$ has zero constant defect and nonzero layers $R_1=-(\Delta j+B(a_\sigma,j)+B(j,a_\sigma))$, $R_2=-B(j,j)$. Using every ordered row and all outputs gives

| Array | Signed keys | Squared normalized $L^2$ size |
|---|---:|---:|
| $j$ | 12 | $397/6<9^2$ |
| $R_1$ | 28 | $53541841/10098<73^2$ |
| $R_2$ | 34 | $14038310482/4528953<56^2$ |

The Fourier gradient majorants of the seed and slope are 9 and 89. The stationary relative-energy comparison admits the barrier $10s$, since $9(10s)+9\le10$ throughout the window. The moving comparison has gradient price at most $9+89s<10$ and residual price at most $73s+56s^2\le74s$. The barrier $38s^2$ satisfies $10(38s^2)+74s\le76s$ with zero incoming error. Consequently
$$
 \|u_\sigma(s)-a_\sigma-sj\|_2\le38s^2,\qquad
 |\|Q u_\sigma(s)\|_2-\sqrt{2/3}\,s|\le38s^2.
$$
The same $38s^2$ encloses the signed output about $-\sigma\sqrt{2/3}\,s$, by pairing against the unit spatial test. At $h$ the signs differ. The complete critical shell norm obeys
$$
 2\|Q u_\sigma(h)\|_2\le 2(h+38h^2)=131091/17179869184 < 1/64 .
$$

### Where the velocity comes from

Write each row in critical units $\sqrt H=2$ times its velocity.

| Quantity at $h$ | Enclosure in critical units |
|---|---|
| Inherited shell heat | Exactly 0 |
| Direct mixed increment | $2\|D_J\|_2\le 195h^2$ |
| Signed remaining increment | $2\langle\phi,D_{\rm rest}\rangle=-2\sigma\sqrt{2/3}(1-e^{-24h})/24\;\pm71h^2$ |
| Complete shell | $2\|Q u_\sigma(h)\|_2=2\sqrt{2/3}\,h\;\pm76h^2$ |

For the direct price write $w_s=P_Ju(s)$, $v_s=u(s)-w_s$. Orthogonal restriction preserves the error price $e=10s$ in both slots. The initial mixed block is zero. Bilinearity of the mixed sum and the sharper two-norm estimate above give
$$
 \|Q[B(w_s,v_s)+B(v_s,w_s)]\|_2
 \le8\sqrt2\,e(1+e+1/\sqrt2)\le195s.
$$
Here $\|v_0\|_2=1$, $\|w_0\|_2=1/\sqrt2$. Integrating gives the second row. For the third row the normalized sinusoid acts as one complex quadrature with norm $\sqrt2$. The transverse symmetric discrepancy for $B(v_s,v_s)$ costs at most
$$
 (|k_*|\sqrt2/2)(2+10s)10s\le71s.
$$
The leading signed rate is constant in this stationary comparison and the tested coefficient has heat exponent 24. Integrating the main term exactly and the absolute error against a multiplier of size at most one gives the displayed signed enclosure. Its sign at $h$ is strict in both cases. One may also use the vector partition to bound $\big|\|D_{\rm rest}\|_2-\sqrt{2/3}\,h\big|\le(38+195/2)h^2$.

The threshold fails because the measured initial rate has order one and $h$ is short. Here $hK^2=1/65536$, $hH^2=1/16384$; even perfect phase alignment at that measured rate misses the frozen target. The coefficient error is smaller than the signed main term by a relative factor at most $38h/\sqrt{2/3}$. An independent comparison already excludes success for **every** state of squared energy at most $3/2$ with this same shell initially empty, provided its strong path exists through $h$. A single Fourier source has magnitude at most $|k|\|u\|_2^2$ by transversality, projection contraction and Cauchy–Schwarz. There are at most $15^3$ keys with $|k|<8$. The integrated critical bound is therefore at most $24\sqrt{3375}\,h<1416h<1/64$. Pairing the two orders of the self-interaction improves the per-mode constant to $|k|/2$. Lean's `CollectiveTrial.uniform_refusal` uses this to bound the critical output by $708h$ throughout the window. The energy argument leaves both phases possible.

The published original shear calibrates the same experiment. Its shell above 4 is initially empty, and the published cubic bounds give $2\|Q u(h)\|_2\le2((13/4)h+27h^4)<1/64$. The independent energy argument also applies. On the two new histories the $K=2$ incoming shell has norm 1. An incoming family can require normalized squared energy at most $3/2$, retained low pair, empty $H=4$ shell, $K=2$ shell size 1 and analytic mass at most 34. It contains both signs. A returned record requiring critical $H=4$ shell norm at least $1/64$ has failed on both. No second application keeping those fields is authorized by this design.

The supplied snapshot at $(8,4,4)$ is a separate instantaneous test. The native calculation reproduces the direct raw sine work $5/2$, complementary work $+4$ or $-4$, and full work $13/2$ or $-3/2$, with mixed shell squared source size $4151/408$. Raw work uses the unnormalized direction $d$. For both snapshots and the interval trial, an independent pressure-free weak contraction checks the signed complex coefficient against native projected advection. The script also checks the constants in the estimates. Run `python3 experiments/collective-transfer/reproduce.py` from the repository root.

The Lean results `CollectiveShell.account` and `CollectiveShell.direct_on_flow` prove the partition and direct obstruction on every attained strong prefix. For the two tested histories, `CollectiveTrial.life_mass`, `motion`, `shell_output`, and `threshold_refused` give the lifespan, moving enclosure, whole-shell amplitude and refusal. The signed and attributed rows above are `CollectiveTrial.inherited`, `direct_increment`, `rest_increment`, `signed_output`, `opposite`, and `complete`. The native probe checks the supplied larger snapshot separately.
