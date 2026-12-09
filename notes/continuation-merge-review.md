# What has to come back at the switch?

Reviewed `explore/autonomous-continuation` at `2672ac97581d022c9f3e958771a3ce0d5c950462` against `main` at `8e55f70041c8e97f4d2c3aa5fee806dacaca0cc9`, its merge base. The two candidate commits introduce the collision, the paid change of approximation and their audit. The experiments below live on `review/signed-handoff`. Its proof revision is `14812e4d501e08bc6779179aea3633ebdde27e55`.

**Merge recommendation.** The candidate supports the claims at the levels stated in its ledger. One wording correction is worth making. The three-wave low energies have distinct nonnegative leading coefficients, $1/4$ and $0$. The candidate's reading guide calls them “opposite low energies.” The proof and the charter give the correct values. The review branch corrects the guide. [Claim ledger](../CLAIMS.md#autonomous-continuation) · [Reading guide](flow-landmarks.md#the-received-record)

## 1. A ball with a named center

The verifier starts with a labelled velocity $v$ and a bound on the distance of the actual velocity from $v$. It advances physical time, chooses a second labelled velocity $w$, and promises that **every** compatible solution exists and lies within the announced distance of $w$. Another verifier can use that promise without learning the exact velocity. The input to the fluid's next act is the full $u(t_1)$. The input to the verifier is a center, radius and physical clock. [Candidate construction](../AUTONOMOUS-CONTINUATION.md#change-the-approximation-at-a-price)

Write $F_j=(\cos jy,0,\sin jy)$, $v=F_1+F_2/8$, $w=F_1$. In normalized $H^3$, $\|aF_1+bF_2\|_3^2=a^2+64b^2$. Each conjugate pair has total squared coefficient norm one at unit amplitude. The old and new centers are exactly one unit apart. The two kernels compute that unit from the removed mode. Given just the current ball of radius $r\ge0$ about $v$, the exact test for an offered radius $s$ about $w$ is

$$
   B(v,r)\subseteq B(w,s)\quad\Longleftrightarrow\quad r+1\le s .
$$

The triangle inequality proves sufficiency. The smooth legal field $v+r(v-w)$ is at distances $r$ and $r+1$, so necessity already holds on the two-harmonic line through the centers. At the candidate switch $r=1/2$. The original clients test the squared headroom and its sign. Both review clients prove their test equivalent to $s\ge3/2$ for **every** rational offer. A signed headroom matters when squaring, since $s=-1/2$ would pass the square alone. This extremizer uses only the received ball. There is also a reachable counterexample to offering the unpaid $1/2$. Start at $v$ itself. At $t_1$ its discarded amplitude in $H^3$ coordinates is $e^{-1/512}\ge1-1/512>1/2$. [Lean sharpness theorem](../formal/Toromi/ShearBall.lean) · [Lean client](../clients/continuation/ContinueReview.lean) · [Rocq client](../clients/continuation/ContinueReview.v)

Zero error is informative because the distance compares two fields in the same coordinates. In homogeneous $H^3$, equality of nonzero Fourier modes first gives equality up to a constant. Both means are fixed to zero here. The opening center realizes its certificate, and the zero velocity lies outside the opening $1/4$-ball. The branch's separate zero-centered ball of radius 32 really does contain both nonzero collision histories. In the abstract interface `realized` excludes empty inputs, `positive` excludes a stopped clock, and `through` supplies existence throughout the step. `endpoint` quantifies over the same incoming state. Joining the intervals in `two_steps` uses the composition law of the underlying path. A chosen representative in the ball would establish none of these uniform conclusions. [Continuation interface](../formal/Toromi/Continuation.lean)

For exact prediction from an attained record $O$, the smaller test is $O(x)=O(y)\Rightarrow Q(F(x))=Q(F(y))$ for all legal $x,y$ and the stated next operation $F$. Agreement defines the answer on that fiber. The candidate's descent theorem starts with a supplied action on states. Any decoder must give the same answer on it. Here $O$ includes the receiver's fixed coordinates and promised family as prior information. Both signs are legal under that promise. An enclosure chooses a common action for the fiber even when individual answers differ.

### Two routes and one relative sign

For the candidate's three-wave input put $A=x+y,\ H=2x+y,\ J=3x+y$. The low velocity is initially zero because the cutoff misses all three keys. The complete negative advection has vertical polarization and horizontal wavevectors, so the pressure projection preserves it. The $\sin x$ amplitude receives $1/2$ from $J-H=x$ and $\sigma/2$ from $H-A=x$. The recorded unit magnitudes agree. The leading low energy squares the sum of the signed units, giving $(1+1)^2=4$ or $(1-1)^2=0$ before normalization. For the minus datum the low velocity and its first derivative both vanish at zero. The corresponding energy limit $E_{\rm low}(t)/t^2\to0$ gives no assertion of perpetual absence. In the equal-frequency three-shear example on `main`, pressure removes the nonzero longitudinal vector $(-1,-1,-1)/4$. [Full collision in Lean](../formal/Toromi/Collision.lean) · [Rocq](../rocq/Toromi/Collision.v) · [Pressure control](a-mode-pressure-will-not-let-through.md)

Following that zero one derivative further gives a stronger review finding. In $P\partial_t^2v^\sigma(0)$ the three low sine amplitudes are $-\nu(1+\sigma)/2$ from diffusing the low output, $-5\nu(1+\sigma)/2$ from diffusing the horizontal input, and $-\nu(10+2\sigma)/2$ from diffusing the two vertical inputs. Advecting the newly generated sines by the horizontal wave gives no low key. Thus the sum is $-\nu(8+4\sigma)$. Both clients check the whole low second derivative at $\nu=1$ after forming the full jets. Each full initial field has its own unique smooth solution, with a heat-decaying horizontal shear and a transported, diffused vertical component. The smooth periodic data and the equation give $C^1_tH^m$ on a common initial interval for each required finite $m$. Differentiating the diffusion and the two ordered advection terms once more gives $C^2_tL^2$, and the finite projection commutes with these derivatives. Taylor expansion gives $Pv^-(t)=-2\nu t^2\sin x\,e_3+o(t^2)$ in $L^2$, hence **$E_{\rm low}^-(t)/t^4\to\nu^2$**. Both histories produce positive low energy at short positive times, at different orders. [Lean reviewer](../clients/continuation/ContinueReview.lean) · [Rocq reviewer](../clients/continuation/ContinueReview.v)

The comparison survives a change of origin. Give the $A,H,J$ cosines unit phasors $a,h,j$, respectively, with their stated polarizations. Product to sum gives the low complex coefficient $e_3(j\bar h+h\bar a)/(4i)$ at $+(1,0,0)$. The two signed keys and the kinetic factor $1/2$ give the leading low energy

$$
 \frac{|j\bar h+h\bar a|^2}{16}=\frac{1+\operatorname{Re}(ja\bar h^2)}8 .
$$

Lean checks the unit-phasor identity. Its entrance from the Fourier product and the local smooth solution for general phases is a paper calculation. Translation multiplies both summands by the same character because $J-H=H-A$, preserving their relative phase. The candidate pair sets $j=h=1,\ a=\pm1$. One relative bit repairs the leading energy reading on this pair. The entire signed low coefficient would also require its coordinate phase. The two-wave control illustrates this with two actual translates. [Phasor test](../clients/continuation/ContinueReview.lean) · [Spatial and limit bridges](../formal/Toromi/CollisionBridge.lean)

A point carrying zero cannot detect a reversal. A segment with the labelled unit $F_1$ can: translating $y$ by $\pi$ takes $F_1$ to $-F_1$ and fixes $F_2$. Distances to a co-translated center agree. Distances of $F_1,-F_1$ to a receiver still holding $F_1$ are 0 and 2. For a triangle of labelled unit phases set $P_{AB}=g_B\bar g_A$. Direct transport $P_{AC}=g_C\bar g_A$ equals $P_{BC}P_{AB}$ because $|g_B|=1$. The destructive three-wave input obeys this identity even as its two consistently registered contributions add to zero. It identifies the first missing operation in the magnitude record, namely adding the **signed** contributions at the low key.

Allowing zero comparison maps would make all the local equations $0=0\cdot0$ hold while destroying every signed unit. Unit modulus and a nonzero labelled reference exclude this escape. As a separate diagnostic, assign $-1$ independently to every edge of $ABC$. The direct edge reverses the sign, and the path through $B$ preserves it. On the signed unit the readings differ, on its square both give 1, and on zero both give 0. Give the edges of the adjacent triangle $ACD$ the same assignments. Each triangular circuit reverses the sign. The four-edge outer boundary preserves it. A receiver at $C$ still detects the disagreement. Such edge choices cannot arise from consistent vertex labels. The actual heat map satisfies its composition law. Likewise $(\sum d_j)^2=0$ for defects $1,-1$, whereas $\sum d_j^2=2$. For fluid energy the interference term in the squared **sum** is precisely the observable. Squaring the two inputs separately erases it.

## 2. One scalar through two full-state comparisons

The candidate proves separate affine radius bounds. There is a single scalar update that preserves its whole-field promises, the overlap, and both original time windows. It still needs the analytic estimate that produces a radius. Let $E=\|u-v\|_3$ before the switch and $E=\|u-w\|_3$ afterward. For viscosity one the candidate bounds the upper right slope of $E$, respectively, by

$$
 f_v(E)=96E^2+383E+5,\qquad f_w(E)=96E^2+159E+1 .
$$

The time-independent references have unforced residuals $F_1+F_2/2$ and $F_1$. The two growth polynomials pay for these residuals and the projected nonlinear work. Set the offset $h_v=2,\ h_w=1$. More generally, carrying a bound on $E+h$ when replacing the reference at a fixed instant is valid for every state exactly when $h_v-h_w\ge\|v-w\|_3$. The triangle inequality suffices, and the state $u=v$ forces this condition. At the switch $E_w+1\le E_v+2$ for the same field, by the unit-cost comparison. Retain the center label and a rational lower bound $c$ on $1/(E+h)$. After elapsed physical time $s$, use

$$
 c(s)=c-80s,\qquad E(s)\le q(s)-h,\qquad q(s)=1/c(s).
$$

A fresh record from a nonnegative radius $r$ initializes $c=1/(r+h)$, with the center as an explicit realization. More generally require $0<c\le1/h$ for a nonempty ball with that label. A positive duration $d$ is affordable if $c-80d\ge4/13$. Thus $1\le q\le13/4$. At the two centers the differences $80q^2-f_v(q-2)$ and $80q^2-f_w(q-1)$ are $377+q-16q^2$ and $62+33q-16q^2$. Both are strictly positive on that interval by $16q^2\le52q$. Since $q'=80q^2$, first-contact comparison gives the stated bound, including when the initial error is zero. This only differentiates the **proposed** barrier. The offset drops by exactly the recentering charge, so the receiver can carry the same $c(s)$ across the switch. The second elapsed time is subtracted from that value. [Real comparison and composition](../formal/Toromi/HandoffBudget.lean) · [Rational inequalities](../rocq/Toromi/HandoffBudget.v)

| History and receiver | Physical time | Certified $H^3$ radius | Candidate radius |
|---|---:|---:|---:|
| Opening, still using $v$ | $1/2048$ | $218/467$ | $1/2$ |
| Same state, now using $w$ | $1/2048$ | $685/467$ | $3/2$ |
| Opening, if the first reference is used for its full original interval | $1/1024$ | $154/211$ | $3/4$ |
| Same initial datum through both steps, using $w$ | $3/2048$ | **$775/377$** | $5/2$ |
| Fresh second receiver given only $B(w,3/2)$ at the switch | $3/2048$ | **$217/103$** | $5/2$ |

The opening uses $c=4/9$. At the switch it has $467/1152$ left. A fresh receiver with only the published radius initializes $c=2/5$. Claiming $467/1152$ from that record would quietly restore forgotten history. `profiles` verifies improvement over both affine radii at **every real time** in their original windows. `two_handoffs` and `fresh` check the two quantifier domains separately. These can replace the two scalar budget calculations and their use of affine comparison for this experiment. The original short affine proofs remain sound.

**Where the analysis enters.** The full-state application uses smooth, real, mean-zero solenoidal data, normalized periodic $H^3$, and a maximal strong solution in $C H^5\cap C^1 H^3$. Pairing the error with itself in homogeneous $H^3$ gives viscous work $-\|u-v\|_4^2$ at viscosity one. Periodic transport cancellation and the two work estimates $K_3=64,G_3=96$ supply the slopes, including the residual bound at zero error. Apply comparison on each already-existing prefix. A uniform bound on the reference plus error precludes a finite maximal endpoint there by the bounded-$H^3$ continuation criterion. Smooth uniqueness identifies the restarted path with the original one. This last passage is a paper proof in both revisions. The real scalar Lean theorem has explicit continuity, initial-value and right-slope hypotheses. Rocq checks rational statements. A lower bound from one signed receiver would suffice to certify its sign via $Q(U)-\eta>0$. It supplies no such $H^3$ premise. [Candidate estimate and normalization](continuation-estimate.md) · [Morosi–Pizzocchero, Propositions 3.3 and 4.5](https://arxiv.org/pdf/1104.3832v1)

### Where an even smaller proof stops

On the *separate* two-harmonic family the coordinate $z=a+8bi$ represents the complete velocity and $|z|$ is exactly its $H^3$ norm. Write $D_tz=\lambda_1\operatorname{Re}z+i\lambda_2\operatorname{Im}z$, $\lambda_1=e^{-t}$, $\lambda_2=e^{-4t}$. For $t\ge0$, $0<\lambda_2\le\lambda_1\le1$. The identity $D_tz=\lambda_2 z+(\lambda_1-\lambda_2)\operatorname{Re}z$ gives $|D_tz-D_tv|\le\lambda_1|z-v|$ by the triangle inequality. Comparing transported centers directly gives

$$
 |D_t(1+i)-1|\le1-\lambda_1+\lambda_2\le1,\qquad |D_t1-1|=1-\lambda_1 .
$$

Thus $B(1+i,1/4)$ goes into $B(1,5/4)$ at the original switch. **Every** state in that new ball remains in it for another $1/1024$, since $\lambda_1(5/4)+1-\lambda_1\le5/4$. Lean checks the record-only updater on arbitrary radii, its refinement of `HeatHandoff.advance_sound`, and both stages using $D_sD_t=D_{t+s}$. The $5/4$ estimate uses the opening $1/4$-ball transported to the switch. Starting separately from the $1/2$ snapshot about $v$ would require $3/2$. The same explicit solution exists for all $t\ge0$ in this family. Repeating the constant second duration covers unbounded physical time. This uses one datum throughout. The returned ball contains both the zero velocity and the negative fundamental amplitude $-1/4$, so it cannot certify a positive fundamental reading for every fresh state. In the unrestricted test the scalar $c-80s$ eventually runs out of room. [Invariant ball and comparison with the candidate](../formal/Toromi/ShearBall.lean) · [Unforced wave equation](../formal/Toromi/HeatHandoff.lean)

The unit mismatch was chosen in physical Fourier coordinates. For an arbitrary amplitude, $\|bF_2\|_3=8|b|$. Scaling amplitudes in this shear family by $\lambda$ scales distances and radii by $|\lambda|$. Restoring viscosity replaces $e^{-j^2t}$ by $e^{-\nu j^2t}$. Both handoffs use the original torus, labels and laboratory time. A spatial rescaling by $\ell$ would instead give period $2\pi/\ell$ and physical duration $\ell^2\Delta s$.

Here is a smooth obstruction to extending the heat shortcut to the advertised full ball. Add $p=(0,0,\cos x/8)$ to $v$. Its squared $H^3$ size is $1/128<1/16$. At $k=(1,1,0)$ both the initial coefficient and its heat derivative vanish. Negative advection has vertical component $(\cos y+\cos(2y)/8)\sin x/8$. This is transverse at every generated key. The full unforced vertical coefficient at $(1,1,0)$ is **$-i/32$**. Both kernels check the admissibility, size, viscous zero and projected output. This defeats the heat evolution law for compatible full states. Whether a bound as small as $5/4$ holds by other means is a separate question. [Lean witness](../clients/continuation/ContinueReview.lean) · [Rocq witness](../clients/continuation/ContinueReview.v)

## 3. Merge consequence and remaining obligation

The verifier changes a reference and its account of error. Deleting the same harmonic from the actual velocity would start a different IVP. A fixed low projection of the continuing solution carries the feedback $-P_K[A(u,u)-A(P_Ku,P_Ku)]$ with $A$ positive projected advection. At the collision it supplies the entire initial low derivative. A consistent relabelling transforms the field, receiver and reference together. None of the displayed handoffs changes the equation, the pressure convention, the domain or the actual field. [Feedback identity and physical clock](continuation-obligations.md)

The geometric-flow contribution is a question about preservation of control through a change of description. Perelman's surgery cuts necks and attaches caps on an evolving geometric time slice. His cutoff and larger controlled scale make the preservation requirement concrete. Here the analytic control is on the fixed physical $H^3$ scale during a change of Fourier approximation. Existence through a fluid singularity, identification of a nonlinear weak limit, and independence of different refinements would each need further hypotheses. Smooth uniqueness on the two certified intervals suffices for this merge. The test of retained data against every legal history comes from Landfall's frozen theorem at `0ae637a90ae33828bc557e74b4085e2343cd1427`. [Perelman's opening construction](https://arxiv.org/pdf/math/0303109v1) · [Landfall decoder](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/formal/Arithmetic/Continuation/CompleteRecord.lean)

**Next proof obligation.** On an arbitrary existing smooth periodic prefix, derive the required right-slope inequality for $\|u-v\|_3$ from the checked signed Fourier work series, including $u=v$, and connect its boundedness to the maximal strong IVP in the kernel. This would discharge the premises common to both whole-field verifiers. A further stage that asks for a particular mode or polarization must establish that condition uniformly over the returned ball. [Open questions](../OPEN-QUESTIONS.md) · [Review claims](../CLAIMS.md#review-of-the-continuation-handoff)

### Reproduce the review

From the local Toromi repository containing the review branch, the following checks the two immutable proof trees in separate directories.

```sh
repo=$(git rev-parse --show-toplevel)
audit_dir=$(mktemp -d)
for revision in 2672ac97581d022c9f3e958771a3ce0d5c950462 14812e4d501e08bc6779179aea3633ebdde27e55
do
  git clone --quiet --no-local "$repo" "$audit_dir/$revision" || exit 1
  git -C "$audit_dir/$revision" switch --detach "$revision" || exit 1
  (cd "$audit_dir/$revision" && ./scripts/check.sh) || exit 1
done
```

The candidate and final review runs each used a fresh local clone without Landfall. Both used private copies of the pinned third-party package cache and compiled Toromi from source. The toolchains were Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Rocq core 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2. The checker writes `lean-assumptions.txt`, `rocq-assumptions.txt`, export replay logs and each corrupt fixture's diagnostics under the report directory it prints. [Public checker](../scripts/check.sh) · [Candidate audit](continuation-audit.md)

| Proof tree | Lean declarations audited | Lean modules | Rocq declarations printed closed under the global context |
|---|---:|---:|---:|
| Candidate `2672ac9` | 1,068 | 28 | 107 |
| Review `14812e4` | 1,116 | 30 | 114 |

The reported Lean dependencies of `HandoffBudget.two_handoffs`, `fresh`, `ShearBall.two_handoffs`, `snapshot` and both new collision checks are `propext`, `Classical.choice` and `Quot.sound`. The audit visits every locally defined declaration, including private helpers. These are kernel proof reports on the types in the ledger. In particular, the real scalar comparison still takes a right-slope premise. [Lean inventory](../formal/Audit.lean) · [Rocq inventory](../rocq/Audit.v)

Both public checks exited zero. `leanchecker` replayed the library and three reviewer clients. `rocq check` reported predicative Set, disabled rewrite rules, and empty lists for axioms, unsafe fixpoints, type-in-type and assumed positivity. Both provers rejected all nine corrupted certificates at both revisions. Copies of the full reports in the local review worktree are `.build/reports-review-2672ac9/` and `.build/reports-review-14812e4/`. The review run's Lean and Rocq assumption reports have SHA-256 digests `92c24051f1705f008b711f1b0f6bc97d9d89b509222f256bdbf9c5d4f4f3d86a` and `7a79ac1daf7c518b07fd6f1cb0f5911b1d228c526bb6af53576892267c4f8ee8`, respectively.
