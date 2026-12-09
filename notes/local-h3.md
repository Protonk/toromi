# What survives a restart at bounded H³ norm

Consider the unforced, viscosity-one equation on the periodic cube of side $2\pi$. Put $A_su=(|k|_2^s\widehat u(k))_k$ with normalized spatial measure. A restart keeps the signed coefficients of the actual incoming field. Its duration can depend only on $B\ge\|A_3u(0)\|_2$, even when the argument uses higher derivatives to identify the equation.

On the real closed subspace of mean-zero, conjugate-symmetric, transverse Fourier arrays, denote heat evolution by $S(t)$. For the ordered nonlinearity $B(a,b)=-\mathbb P((a\cdot\nabla)b)$, the normalized estimates give
$\|B(a,b)\|_{\dot H^2}\le64\|a\|_{\dot H^3}\|b\|_{\dot H^3}$ and $\|S(t)f\|_{\dot H^3}\le(2\sqrt t)^{-1}\|f\|_{\dot H^2}$ for $t>0$. The singularity integrates in physical time. Write $Q(v,w)(t)=\int_0^tS(t-s)B(v(s),w(s))\,ds$. On $X=C([0,T],\dot H^3)$ its norm is at most $c=64\sqrt T$. For $T=[512(1+B)]^{-2}$, $u=S(\cdot)a+Q(u,u)$ has a unique solution in the closed ball of radius $R=2(1+B)$, with $2cR\le1/2$. No truncation occurs in $Q$. [Spatial product](../formal/Toromi/H3Product.lean) · [Heat](../formal/Toromi/H3Heat.lean) · [Continuous time integral](../formal/Toromi/TimeDuhamel.lean) · [Local mild solution](../formal/Toromi/MildRestart.lean)

## The higher derivatives use the same physical interval

Fix one coordinate $j$. A translation $T_h$ multiplies the coefficient at $k$ by $e^{ihk_j}$. The factors at $p$ and $k-p$ multiply to the factor at $k$ even before pressure projection. Heat, projection and the time integral commute with the simultaneous translation of both inputs. Put $w=T_hu-u$ and $z=T_hw-w$, using ordinary differences with no division at $h=0$. Subtraction of the mild equation gives

$$
\begin{aligned}
 w &= S(\cdot)(T_h-I)a+Q(w,T_hu)+Q(u,w),\\
 z &= S(\cdot)(T_h-I)^2a+Q(z,T_h^2u)+Q(u,z)+2Q(w,T_hw).
\end{aligned}
$$

Translation preserves the path ball. The two terms linear in $w$ in the first line cost at most $\|w\|_X/2$, and likewise for $z$ in the second line. The inequality $|e^{ihk_j}-1|\le |h||k|_2$ therefore yields

$$
\|w\|_X\le |h|A,\qquad
\|z\|_X\le h^2 C,\qquad
 A=2\|a\|_{\dot H^4},\quad C=2\|a\|_{\dot H^5}+4cA^2 .
$$

For each finite Fourier patch and each time, divide the second difference by $h^2$ and let nonzero $h\to0$. Its multiplier converges to $-k_j^2$. Each patch has squared norm bounded by $C^2$, uniformly in $j$ and time. Since $|k|_2^4\le3\sum_{j=1}^3 k_j^4$, every patch of $A_5u(t)$ has squared norm at most $9C^2$. Taking the supremum over finite patches proves $\|u(t)\|_{\dot H^5}\le3C$ throughout $[0,T]$. The higher initial norm affects this bound. The time $T$ still uses only $B$. Lean proves the exact difference identities, the uniform estimates, the multiplier limit and this implication for the concrete mild solution. [Fourier translation and H⁵ persistence](../formal/Toromi/H5Translation.lean)

## Which solution continues

H³ continuity and a uniform H⁵ bound imply H⁴ continuity by Cauchy–Schwarz. The full ordered product is continuous in H³ along this path. At each time $t<T$ the heat difference quotient on the current H⁵ datum converges in H³ to $\Delta u(t)$. The averaged heat integral over $[t,t+h]$ tends in H³ to $B(u(t),u(t))$. Hence the right H³ derivative is the unforced vector field. Lean proves this mild-to-strong identification and constructs an unforced strong path for every admissible H⁵ datum on $[0,T)$. [Strong time equation and uniform restart](../formal/Toromi/MildStrongTime.lean)

If a supposedly maximal solution on $[a,T_*)$ remained bounded in H³ by $B$, restart at $t_0=\max(a,T_*-T/2)$ using its value $u(t_0)$. Then $t_0+T>T_*$. Uniqueness on the common interval identifies the restarted path with $u$ up to $T_*$, so their union extends the same solution. The signed output of the branch requires a separate comparison with the finite reference. This restart theorem supplies its physical domain. The classical periodic strong-solution alternative used for comparison is stated by Morosi–Pizzocchero at $n>1+3/2$. [Strong uniqueness and restart](../formal/Toromi/StrongRestart.lean) · [Morosi–Pizzocchero, v1, Definition 3.1 and Proposition 3.3](https://arxiv.org/pdf/1104.3832v1)

## The analytic norm at handoff

Write $W(u)=\sum_k2^{|k|_1}|\widehat u_k|_2$. At any existing physical time $a$, cap the weight at $2^N$ and start with $W(u(a))\le A$. Until a capped sum reaches $R$, Duhamel's formula bounds it by $A+R^2\sqrt{s}$ at elapsed time $s$. The cap is submultiplicative, transversality moves the derivative to the output frequency, and heat contributes $1/(2\sqrt{s})$ before integration. At $s\le2\tau=1/16384$ the original six-mode input gives $8+16^2/128=10<16$. Every incoming field with $W\le16$ gives $16+32^2/128=24<32$. Continuity excludes the first contact in either case. Each finite Fourier patch eventually sees its full weights, and the resulting bound $\|u\|_{\dot H^3}\le4W(u)$ rules out a finite early maximal endpoint. Thus every joint-record recipient retains $W\le32$ through elapsed $2\tau$. Applying the same estimate at $a=\tau$ on the original trajectory gives $W\le32$ through absolute time $3\tau$. Run `lake build Toromi.OpeningWeight` from `formal/` to check `original_interval`, `incoming_interval`, and `original_through_three`. [Capped Fourier sums](../formal/Toromi/OpeningWeightBase.lean) · [Duhamel from the given physical time](../formal/Toromi/OpeningWeightFlow.lean) · [Interval theorems](../formal/Toromi/OpeningWeight.lean)
