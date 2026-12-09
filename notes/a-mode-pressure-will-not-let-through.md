# A Mode Pressure Will Not Let Through

Start with three shears, $a=(\cos z,\cos x,\cos y)$. Each one transports the next. The three positive input frequencies add to $K=(1,1,1)$. The initial velocity and its first derivative both vanish at that key. After two differentiations, which way would you expect its new velocity to point?

Use $e^{ik\cdot x}$, volume averages, and $B(v,w)=-P((v\cdot\nabla)w)$. Write $d=J_1=\nu\Delta a+B(a,a)$ and $j=J_2=\nu\Delta d+B(d,a)+B(a,d)$. The nonlinear part of $d$ is $(\cos y\sin z,\cos z\sin x,\cos x\sin y)$. Each component is independent of its own coordinate, so this first projection fixes it. At $K$ the two **ordered** outer products each supply $(-1,-1,-1)/8$ before their projection. Their sum is nonzero. It points exactly along $K$. Pressure subtracts that entire vector.

There is a reason this answer persists beyond a Taylor calculation. The cyclic rotation $R(x,y,z)=(z,x,y)$ obeys $a(Rx)=Ra(x)$. Rotation commutes with the Laplacian, advection and the Leray projection. The rotated smooth solution starts from the same data, so smooth uniqueness gives $u(Rx,t)=Ru(x,t)$ throughout its smooth lifespan. Changing variables in the Fourier integral gives $\widehat u(Rk)=R\widehat u(k)$. At any $k=n(1,1,1)$, $n\ne0$, the three complex components must be equal. Transversality makes their sum zero. All three vanish. Other keys already have nonzero nonlinear interactions at the first differentiation. The symmetry gives no global lifespan estimate.

Now replace only the first shear by $\cos 2z$. At $K=(1,1,2)$ each ordered product supplies $(-1/4,-1/4,-1/8)$. Their sum $r=(-1/2,-1/2,-1/4)$ has $K\cdot r=-3/2$ and $|K|^2=6$. Subtracting $K(K\cdot r)/6$ leaves $(-1/4,-1/4,1/4)$. Doubling the frequency breaks the symmetry that forbids the selected output.

| Quantity at the positive key $(1,1,2)$ | Three components |
|---|---|
| Complex Fourier coefficient of the second derivative $J_2$ | $(-1/4,-1/4,1/4)$ |
| Complex Fourier coefficient multiplying $t^2$ | $(-1/8,-1/8,1/8)$ |
| Real cosine amplitude multiplying $t^2$, combining both signed keys | $(-1/4,-1/4,1/4)$ |

The real cosine amplitude of $J_2$ itself is $(-1/2,-1/2,1/2)$.

For a positive integer $m$, the first nonlinear term is $(m\cos y\sin mz,\cos mz\sin x,\cos x\sin y)$. The portion of the two raw outer products using all three axes is
$$
(2m\cos x\sin y\sin mz,\;2m\sin x\cos y\sin mz,\;2\sin x\sin y\cos mz).
$$
At $k_m=(1,1,m)$, a positive cosine contributes $1/2$ and a positive sine contributes $-i/2$. The raw vector is therefore $(-m,-m,-1)/4$. The term $\nu\Delta d$ keeps its old keys. Outer interactions involving $\nu\Delta a$ use at most two axes. These facts remove every viscosity term from this particular reading. Subtracting the longitudinal part yields
$$
\widehat J_2(k_m)=\frac{m^2-1}{4(m^2+2)}(-m,-m,2).
$$

For $m=2$, a smooth solution allows two time differentiations of its Fourier integral and of the projected equation. Thus its receiver $L(u)=\operatorname{Re}\widehat u_3(1,1,2)$ has $L(0)=L'(0)=0$ and $L''(0)=1/4$. Taylor's formula gives $L(u(t))=t^2/8+O(t^3)$ and strict positivity for some short interval. To put a time on that conclusion, set $\nu=1$ and take $U=a+td+t^2j/2$. Its complete residual gives $\|\partial_tU-\mathcal N_1(U)\|_2\le632t^2$ for $0\le t\le1$. A weighted Fourier contraction constructs the actual smooth solution through $1/16384$. On that existence interval the energy comparison gives $\|u-U\|_2\le(632/3)e^{107t}t^3$. The receiver has norm at most one. Consequently
$$
\boxed{\displaystyle L(u(t))\ge t^2/16>0\quad (0<t\le1/32768).}
$$
The continuing velocity is $u(1/32768)$. Its positive off-axis coefficient rules out a restart as three pure axial shears. With the background retained, that same pair contributes a signed nonlinear gain at $(1,2,2)$ over a further physical interval. [Complete interval proof](three-shear-interval.md) · [Exact certificate and endpoint record](../experiments/three-shear/README.md) · [Independent review](three-shear-review.md) · [Second interaction](produced-mode-successor.md)
