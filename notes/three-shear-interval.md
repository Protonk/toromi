# An explicit unforced interval

On the $2\pi$-periodic three-torus, take normalized Haar measure, viscosity one, zero force and $a=(\cos 2z,\cos x,\cos y)$. We prove smooth existence through $T_{\rm loc}=1/16384$ and the receiver inequality in the note. The weighted fixed-point argument below is the original paper proof. A subsequent Lean proof constructs the strong solution in $\dot H^3$, proves its exponential bound, and derives the opening receiver inequality for normalized integrals of its velocity. [Episode](a-mode-pressure-will-not-let-through.md) · [Joined kernel proof](../formal/Toromi/DoubledShear.lean) · [Claim ledger](../CLAIMS.md)

## Smooth existence with a specified clock

For complex Fourier vectors use their Euclidean norm and $w_k=2^{|k|_1}$. The real, mean-zero, transverse arrays form a closed real subspace of the Banach space $X$ with $\|v\|_X=\sum_k w_k|v_k|_2$. Reality means conjugate coefficients at opposite keys. The input has three conjugate pairs of amplitude $1/2$ and $\|a\|_X=4+2+2=8$.

Write $S(s)_k=e^{-|k|_2^2s}$. The mild equation is
$$
 u(t)=S(t)a+\int_0^t S(t-s)B(u(s),u(s))\,ds.
$$
For $p+q=k$, transversality gives $u_p\cdot q=u_p\cdot k$. The bilinear dot is bounded by $|u_p|_2|k|_2$ and the real orthogonal projection $P_k$ is contractive on complex Euclidean vectors. Since $w_{p+q}\le w_pw_q$ and $x e^{-s x^2}\le1/\sqrt{s}$ for $s>0,x\ge0$, the bilinear integral has norm at most $2\sqrt{T}\,\|u\|_{C_TX}\|v\|_{C_TX}$. The scalar multiplier bound follows from $y\le e^{y^2}$ at $y=x\sqrt{s}$. At $k=0$ the dot with $k$ is zero. Conjugation, paired keys and $P_k$ preserve reality and transversality. The heat multiplier is strongly continuous by dominated convergence. For continuity, cut off its final time segment of length $\delta$, bounded by $2\sqrt\delta\,\|u\|\|v\|$, and apply dominated convergence on the remaining segment.

Use the closed radius-16 ball in $C([0,T_{\rm loc}],X)$. At $\sqrt{T_{\rm loc}}=1/128$ the map has norm at most $8+2(1/128)16^2=12$ and difference Lipschitz constant at most $2(1/128)(16+16)=1/2$. Banach's fixed-point theorem supplies a solution on the **closed** interval with $\|u(t)\|_X\le16$.

Every power of $|k|$ is bounded by a constant times $w_k$. The solution is therefore continuous into every unweighted spatial $C^j$. The individual mild coefficients obey their ODEs, since their convolution sums are continuous. Spatial derivatives of the RHS series converge uniformly at every finite order, using the weight, submultiplicativity and the bounded coefficient path. Termwise time integration gives $u\in C^1_t C^j_x$ for each $j$. Differentiating the bilinear equation repeatedly gives all time derivatives, one-sided at the endpoints. Equivalently one may successively decrease the exponential weight to absorb any prescribed finite number of derivatives. The longitudinal part recovers periodic pressure by solving its scalar Poisson equation with zero mean. For two smooth solutions from the same data, the periodic difference energy identity below with zero residual and bounded reference gradient gives equality on every common interval. This identifies the fixed point with the smooth unforced IVP.

Smoothness on the compact spatial domain justifies taking the time derivative under the normalized Fourier integral. Differentiating $\nu\Delta u+B(u,u)$ gives $\nu\Delta u_t+B(u_t,u)+B(u,u_t)$. At zero these are precisely the two full finite jets. The same rotation-and-uniqueness argument applies on each smooth interval of the equal-frequency IVP. The weighted contraction also provides its short smooth existence, since its initial norm is 6.

## Defect of the quadratic polynomial

Put $d=J_1,h=J_2/2$. For $U=a+td+t^2h$, the coefficients of $\rho=U_t-\Delta U-B(U,U)$ are
$$
\begin{aligned}
\rho_0&=d-\Delta a-B(a,a)=0,\\
\rho_1&=2h-\Delta d-B(d,a)-B(a,d)=0,\\
\rho_2&=-\Delta h-B(a,h)-B(d,d)-B(h,a),\\
\rho_3&=-B(d,h)-B(h,d),\\
\rho_4&=-B(h,h).
\end{aligned}
$$
These are identities of complete coefficient arrays. There are 74, 134 and 202 signed nonzero modes at degrees 2, 3 and 4. For example $\rho_{4,(3,2,2)}=i(-1/1088,5/1088,-7/2176)$, where $U$ vanishes identically. The time coefficients of $U$ are real, solenoidal and mean-zero. These properties follow from the multipliers and projection and are checked for the three tables.

For a vector coefficient write $M(v)=\sum_j(|\Re v_j|+|\Im v_j|)$. The gradient of a single mode obeys the spatial operator norm bound $|k|_2|v_k|_2\le |k|_1M(v_k)$. The sum of these bounds over $a,d,h$ is $4+21+163/2=213/2$. The normalized $L^2$ norm of one mode is $|v_k|_2\le M(v_k)$. Summing $M$ over the three nonzero residual layers gives
$$
 4171/18+73149551/406980+5613937831/25520040
   =30438321217/48204520<632 .
$$
Since $t^j\le t^2$ for $j\ge2$ on $[0,1]$, we can take $g=107$ for $\|\nabla U\|_{\infty,\rm op}$ and $rt^2=632t^2$ for $\|\rho\|_2$. Both use all signed coefficients. The unforced solution always obeys the homogeneous dynamics.

## From the defect to the receiver

Let $e=u-U$. Subtraction gives $e_t=\Delta e+B(u,e)+B(e,U)-\rho$. With the real normalized inner product, transversality removes the testing projection, transport by $u$ integrates to zero, and periodic integration by parts gives
$$
 \tfrac12(\|e\|_2^2)' + \|\nabla e\|_2^2
 =-\langle e,(e\cdot\nabla)U\rangle-\langle e,\rho\rangle .
$$
Thus $E=\|e\|_2^2$ begins at zero and satisfies $E'\le2gE+2rt^2\sqrt E$. For $\epsilon>0$ take $y_\epsilon=\sqrt{E+\epsilon^2}$. It obeys $y_\epsilon'\le g y_\epsilon+rt^2$, including every zero of $E$. Integrating with the factor $e^{-gt}$ and taking $\epsilon\downarrow0$ gives $\|e(t)\|_2\le e^{gt} rt^3/3$. Lean checks this real-variable implication from the squared-error hypotheses. Rocq independently transfers the resulting cubic bound to a receiver at any constructive real time in the certified interval. Cauchy–Schwarz against the unit-modulus Fourier character gives $|L(e)|\le\|e\|_2$.

Set $\tau=1/32768$. It satisfies $2\tau=T_{\rm loc}$, $2g\tau\le1$, $32r\tau\le3$, and $\tau\le1$. For $0\le x\le1/2$, $e^{-x}\ge1-x\ge1/2$, so $e^{gt}\le2$ here. The error is at most $(1264/3)t^3\le t^2/16$ throughout $[0,\tau]$. Since $L(U(t))=t^2/8$, the actual receiver is at least $t^2/16>0$ for every positive real time in this interval.

Morosi and Pizzocchero, §4 and Proposition 4.5, obtain a lifespan and error enclosure together from differential inequalities in $H^n$, $n>d/2+1$. Their characters include $(2\pi)^{-d/2}$. All constants above were derived for Toromi's amplitude convention and normalized measure. [Primary source, v1, 19 April 2011](https://arxiv.org/pdf/1104.3832v1)
