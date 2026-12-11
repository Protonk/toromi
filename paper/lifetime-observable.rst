A two-sided certificate for a Navier–Stokes lifetime observable
===============================================================

:Author: Adam (`adam@adampunk.com <mailto:adam@adampunk.com>`_)

   YOU ARE IN A MAZE OF TWISTY LITTLE PASSAGES, ALL ALIKE.

   YOU ARE IN A MAZE OF TWISTY LITTLE PASSAGES, ALL DIFFERENT.

   \— William Crowther and Don Woods, *ADVENT* (1977)

   This is part of a maze of twisty little passages, all alike.

   \— *Zork I* (1980)

For the unforced periodic Navier–Stokes equation, we assign each initial
velocity a number *G* between zero and one. Its positivity is equivalent
to global strong existence. A finite Fourier path gives upper and lower
bounds for *G*, including when the exact solution might cease to exist
before the path ends. The price depends on the initial discrepancy and
the path's full residual in a weak Wiener norm. We prove the comparison
on the maximal flow and exhibit a polynomial path giving a positive
answer on an open set of three-dimensional data. We also show how to enclose
the observable to any positive accuracy and characterize finite breakdown
by upper bounds from rational paths with a common initial norm budget.

1. A quantity defined on attained times
---------------------------------------

Use viscosity one on the torus of side :math:`2\pi` with measure :math:`dx/(2\pi)^3`. A datum
*a* is real, solenoidal, mean zero and in :math:`H^5`. Write *u* for its maximal
strong velocity, with elapsed times :math:`0\le t<T_a`. Fourier vectors use
the Euclidean norm and the sum includes both signed members of each
conjugate pair. With :math:`\Pi` the Leray projection, put

.. math::

   B(f,g)=-\Pi[(f\cdot\nabla)g],\quad u'=\Delta u+B(u,u),\quad W_j(f)=\sum_{k\ne0}|k|^j|\widehat f(k)|.

Define the action of an attained prefix and its terminal observable by

.. math::

   I_a(t)=\int_0^t W_0(u(s))^2\,ds,\qquad G(a)=\inf_{0\leq t<T_a}\exp[-I_a(t)].

The weight starts at one and decreases on attained intervals. A small upper
bound on *G* records a large accumulated action. A positive lower bound
certifies globality.

2. When the terminal weight is positive
---------------------------------------

**Theorem 1.** The strong solution from *a* is global exactly when *G(a)*
is positive. If its maximal endpoint is finite, that endpoint is at most
:math:`(2519/1200)\lVert a\rVert_2^2`. At every attained time *b* the full-state restart satisfies

.. math::

   G(a)=\exp[-I_a(b)]\,G(u(b)).

On an attained prefix the squared :math:`H^3` norm satisfies
:math:`E(t)\le E(0)\exp(64I_a(t))`. Bounded action keeps
this norm bounded and excludes finite breakdown. The weight therefore
tends to zero at a finite maximal endpoint.

To obtain the converse, retain the heat dissipation in the coefficient
norm inequality. Let :math:`X=W_{-1}(u)`, :math:`Y=W_0(u)`, :math:`Z=W_1(u)`. Cauchy–Schwarz
gives :math:`Y^2\le XZ`. The projected cross term, summed over both orders, obeys

.. math::

   W_{-1}(B(f,g)+B(g,f))\leq W_0(f)W_0(g).

At output *k*, transversality lets one use *k* for the differentiated
frequency. Resolve the two input vectors into parts parallel and
perpendicular to *k*. Projection leaves at most the sum of the two
products of a parallel magnitude with the other perpendicular magnitude.
Cauchy–Schwarz bounds it by the product of the vector norms. Setting
the two inputs equal gives the factor one half in the self estimate

.. math::

   X(t)+\int_b^t Z\leq X(b)+\frac{1}{2}\int_b^t Y^2.

Suppose an attained clock *b* has :math:`x=X(b)<2`. Until first contact
with 2, the two inequalities give :math:`X(t)\le x`, which excludes contact.
Then :math:`Y^2\le xZ` and absorption bounds the remaining action on every
attained prefix by :math:`2x^2/(2-x)`. The resulting positive lower
bound on *G* gives global existence. At :math:`x<1` the simpler bound
:math:`2x` suffices.

Put :math:`L=2519/150`. Rounding up :math:`|k|^{-4}` on the signed cube
of max-radius 60 and summing the outer shell bound :math:`26/j^2` gives
:math:`\sum_{k\ne0}|k|^{-4}\le L`. Cauchy–Schwarz and the energy law
then give :math:`\int_0^h X^2\le (L/2)\lVert a\rVert_2^2` on every
attained interval. A global solution therefore reaches :math:`X<1`.
If the endpoint is finite, :math:`X\ge 2` at every attained time,
so :math:`4h\le(L/2)\lVert a\rVert_2^2`. Taking the supremum gives Theorem 1.
Uniqueness identifies the maximal flow after *b* with the flow starting at
*u(b)*. Splitting the action there proves the restart formula.

Integer rescaling preserves G. For :math:`a_N(x)=Na(Nx)`, a positive
integer N moves key k to Nk and multiplies its coefficient by N, preserving
:math:`W_{-1}`. On the rescaled exact prefix, elapsed time is divided by
:math:`N^2` and squared Wiener mass is multiplied by :math:`N^2`. Thus both
the action and its terminal weight agree.

3. Compare one finite reference with an unknown lifetime
---------------------------------------------------------

Let *V* be an admissible reference on [0,H], continuous in :math:`H^3`, with
:math:`H^5` values. Its signed Fourier rows satisfy the equation with an added
defect :math:`\rho`. A continuous nonnegative *r* bounds every finite partial sum
of :math:`W_{-1}(\rho)`. A differentiable trigonometric polynomial can supply these
hypotheses directly. At corners, apply the estimate on each piece.

.. math::

   \rho=V'-\Delta V-B(V,V),\qquad p(t)=\exp\left[-\int_0^t W_0(V(s))^2\,ds\right].

**Theorem 2.** For every admissible initial state *a* and every horizon
:math:`H\ge 0` satisfying the reference hypotheses,

.. math::

   |G(a)-p(H)G(V(H))|\leq C,\quad C=3W_{-1}(a-V(0))+3\int_0^H p(s)r(s)\,ds.

The exact solution can have a shorter lifespan than the reference.
Here is the comparison on the common attained interval. Put
:math:`q=\exp(-I_a)`, :math:`A=W_0(V)`, :math:`U=W_0(u)`, and write x, y, z for the
:math:`W_{-1}`, :math:`W_0` and :math:`W_1` masses of :math:`u-V`. The Fourier inequality on each
subinterval [s,t] reads

.. math::

   x(t)+\int_s^t z\leq x(s)+\int_s^t(Ay+y^2/2+r),\quad y^2\leq xz,\quad |U-A|\leq y.

The price includes outputs absent from *V*. Integrable dissipation lets
finite row inequalities pass to the limit, including at zeros of a coefficient. For :math:`D=\lvert p-q\rvert`, the right derivative satisfies

.. math::

   D'_+\leq -U^2D+p|U^2-A^2|\leq p(2Ay+y^2).

Multiplying the field error by the **reference** weight puts its cross
term and the scalar discrepancy on the same scale. While :math:`x\le 1/3`,
their sum D + 3px has upper right growth bounded by

.. math::

   p[-3z+5Ay+5y^2/2-3A^2x+3r]\leq p[-z/12+3r].

The square inequality gives :math:`5Ay\le 3A^2x+25z/12`, including at x = 0.
In Lean the subinterval estimate supplies a differentiable upper support
for x at each clock. This proves the integrated bound without assuming
that the infinite sum of coefficient norms has a classical derivative.

4. Paying for a stop or a join
------------------------------

If the initial mismatch is at least 1/3, the initial price already
covers the whole unit interval. Otherwise compare until x first reaches
1/3. At contact the potential becomes :math:`\lvert p-q\rvert+p` and covers both
current weights. Monotonicity then bounds their eventual difference.
No information about subsequent field error is needed.

For two exact flows from initial data *a* and *v* with no contact, suppose their eventual weights
differ. The larger is positive, so its solution exists at every time
at which the smaller weight approaches its infimum. Passing along those
times closes the estimate. This argument gives the exact-flow comparison
and its zero-data value,

.. math::

   |G(a)-G(v)|\leq 3 W_{-1}(a-v),\qquad G(0)=1.

For a finite reference with an attained endpoint H, apply this Lipschitz
bound to u(H) and V(H) and use the exact restart. If H is unattained,
the exact weight approaches zero before H. The reference weight through H
is bounded by its value at every one of those earlier times. These two
cases give Theorem 2. In particular a reference and its price give the
finite-data enclosure

.. math::

   \max(0,p(H)[1-3W_{-1}(V(H))]-C)\leq G(a)\leq\min(1,p(H)+C).

A segment with multiplier *p* and price *C* carries an initial bound
from an identified terminal state. If a second segment with multiplier
*q* and price *D* starts at that state, their combined multiplier is *pq*
and their combined price is *C + pD*. Replacing the terminal field with a
different next input adds three times their :math:`W_{-1}` distance to *D* before
multiplication by *p*. The reference changes at the join. The physical
velocity continues under the same unforced equation.

**Worked join.** For the unit shear in the second component at frequency
(1,0,0), transport vanishes and its amplitude at time *t* is :math:`\exp(-t)`.
Thus :math:`G=\exp(-1/2)`. At the clock log 2 the amplitude is 1/2 and the
prefix weight is :math:`\exp(-3/8)`. Continue the comparison from the zero field.
An unpriced join would give :math:`G=\exp(-3/8)`, strictly above the exact
answer. The jump has inverse-length mass 1/2 and the rule charges
:math:`(3/2)\exp(-3/8)`. In this example a legitimate charge gives a wide
enclosure, while discarding it gives a precise false equality.

5. A three-dimensional calibration
-----------------------------------

For the two values of *d* below, take :math:`a_d=(d\cos z,2\cos x,d\cos y)`.
The shear :math:`b=(0,2\cos x,0)` has :math:`G(b)=e^{-2}`. Four unit-frequency
rows of magnitude :math:`d/2` give :math:`W_{-1}(a_d-b)=2d`, so the
Lipschitz law gives :math:`\lvert G(a_d)-e^{-2}\rvert\leq 6d`.

Now set :math:`N=256` and :math:`V=\phi a_d` with :math:`\phi(t)=(1-t/N)^N`
on [0,N]. Since :math:`\Delta a_d=-a_d`, the full residual is
:math:`\rho=(\phi'+\phi)a_d-\phi^2 B(a_d,a_d)`.
Put :math:`s=2+2d` and :math:`c=4d+d^2`. Transport contributes
:math:`2d\cos x\sin y` in the third component. Its four signed keys have zero
third coordinate, so projection retains that component. The other products
occupy the other two coordinate planes. The twelve rows of :math:`B(a_d,a_d)`
have length :math:`\sqrt{2}` and total inverse-length mass :math:`c/\sqrt{2}`.

The taper has :math:`W_0(V)=s\phi` and ends at zero. Integrating :math:`\phi^2`
and :math:`\lvert\phi'+\phi\rvert` gives :math:`J=N/(2N+1)` and 1/(N+1).
Dropping the discount in the price gives the second enclosure,

.. math::

   \left\lvert G(a_d)-e^{-s^2J}\right\rvert\leq 3\left(\frac{s}{N+1}+\frac{Jc}{\sqrt{2}}\right).

The endpoints below are rounded outwards.

=====  ======================  ======================
*d*    Exact shear comparison  Interacting taper
=====  ======================  ======================
1/100  [0.075335, 0.195336]    [0.064491, 0.196551]
1/44   [0, 0.271699]           [0.003292, 0.244611]
=====  ======================  ======================

At 1/100 the shear comparison is tighter. Either lower bound exceeds 3/50,
so every admissible datum at :math:`W_{-1}` distance strictly below 1/50 from
:math:`a_{1/100}` is global. Its initial mass exceeds :math:`101/50-1/50=2`.
At 1/44, :math:`e^{-2}<6/44` makes the shear lower bound zero after clipping.
The taper still certifies globality. For three unit amplitudes it gives [0,1].

6. Finite paths can attain arbitrary accuracy
----------------------------------------------

The regularity class matters for completeness. An exact prefix can have
infinitely many Fourier rows and its endpoint value of G is generally
unknown. Nevertheless, for each admissible input and each :math:`\varepsilon>0` there
is a positive rational horizon and a finite rational time-polynomial
reference whose two-sided enclosure has width less than :math:`\varepsilon`.

On a compact attained interval first project the exact trajectory to a
finite symmetric cube. The full :math:`W_0` and :math:`W_1` tails of the velocity and
the :math:`W_{-1}` tail of its Fourier derivative become uniformly small. One way to
see the uniformity is to increase the cube: the partial row masses
increase to a continuous total on a compact time interval. For the
derivative, the Laplacian costs :math:`W_1`, and the difference of the nonlinear
terms is bounded by the paired symbol estimate of Section 2.

On this finite set approximate the real and imaginary parts of the
derivatives uniformly by rational polynomials. Integrate these in time
and approximate each initial coefficient by a rational. At each key
apply the rational transverse projection, average with the conjugate
partner and set the origin to zero. This fixed linear correction preserves
the approximation of the derivative as well as of the velocity. The
resulting path approaches the true action, has arbitrarily small total
price, and can start with :math:`H^5` norm at most :math:`\varepsilon` above that of the input.

A global trajectory has an attained rational clock with :math:`W_{-1}` as small as desired. The terminal penalty
in the lower estimate then becomes small. At a finite maximal endpoint
the attained prefix weights tend to zero, so the upper estimate alone
becomes small. The search uses the same trial class in both cases.

For the arithmetic, a finite trial exposes the entire defect on the input
keys and their pairwise sums. A rational clock gives a signed table of
Gaussian rational vectors. Outward bounds on square roots, the exponential
and time integrals give rational endpoints. A client for an infinite input
supplies rational tables approximating one promised admissible :math:`H^5` state.
At query n the :math:`W_{-1}` error is at most 1/(n + 1). For a requested width :math:`\varepsilon`,
choose that error below :math:`\varepsilon/12`, enclose the sample to width less than :math:`\varepsilon/2`,
then widen both ends by three times its error and intersect with [0,1].
This encloses G(a) to width less than :math:`\varepsilon`.

To enclose the sample, enumerate finite row lists, positive rational
horizons and arithmetic precisions. Every polynomial trial has a code.
The acceptance test compares two rationals. One of the two prefix
arguments above supplies a trial with room to spare, so the search stops.
This gives a precision algorithm for a named input. Recognizing G = 0
from its successive intervals is a separate question.

7. What measurements on a bounded ball can decide
--------------------------------------------------

Fix an :math:`H^5` norm radius :math:`R\ge 0`. A finite observation measures all signed
keys in the cube of max-radius N. The uniform cost of its missing rows matters
when the data or the reference will change. For an admissible field in
the ball, its inverse-length mass outside the cube is bounded by

.. math::

   R\sqrt{\frac{26}{9N^9}},\qquad N\geq1.

Indeed the shell of max-radius *j* has :math:`24j^2+2` keys. Cauchy–Schwarz
pairs the :math:`H^5` rows with the inverse sixth powers of their lengths. The
sum of squares of those weights in one shell is at most :math:`26j^{-10}`.
Telescoping over shells gives :math:`26/(9N^9)` for the full tail. This estimate
also prices imperfect measurements. Sum :math:`W_{-1}` of the measured discrepancy,
add the two tail budgets, and multiply by three to bound the discrepancy
of the two lifetime observables. In particular, if the tables agree on
the cube, their observables differ by at most :math:`6R\sqrt{26/(9N^9)}`.

Write K(R) for the ball, including reality, transversality and zero mean.
Coordinate limits preserve these linear constraints. They also preserve
the upper bound :math:`R^2` on every finite partial :math:`H^5` energy, so the limit has
a summable :math:`H^5` energy. Each coordinate lies in a compact
finite-dimensional ball. The product compactness theorem now gives
compactness of K(R) in coefficientwise convergence. The uniform tail
estimate upgrades that convergence to continuity of G on the ball.

Write :math:`m(R)=\min_{K(R)}G`. A global shear
:math:`b_A=(0,A\cos x,0)` has amplitude :math:`Ae^{-t}`, hence
:math:`G(b_A)=e^{-A^2/2}` and :math:`\lVert b_A\rVert_{\dot H^5}=\lvert A\rvert/\sqrt{2}`.
Taking :math:`A=\sqrt{2}\,R` gives :math:`0\le m(R)\le e^{-R^2}` for every
:math:`R\ge0`. Thus :math:`m(R)\to0` as :math:`R\to\infty` already follows from
global solutions. At any fixed finite radius, :math:`m(R)=0` is equivalent to
breakdown for a datum in that ball. Compactness supplies the minimizer. Independent
trials with upper bounds tending to zero suffice when they share that radius.
If the smooth mean-zero blow-up claimed by
`Alpöge and Buckmaster (2026) <https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf>`_
for the unforced viscosity-one equation on the unit torus holds, their
rescaled datum :math:`a(x)=(2\pi)^{-1}u_0(x/(2\pi))` has :math:`G(a)=0`
and hence :math:`m(R)=0` for every :math:`R\ge\lVert a\rVert_{\dot H^5}`.


For a finite net, truncate each real and
imaginary coordinate towards zero on a mesh of spacing 1/M. Project onto
the transverse plane and average the conjugate partners. Each repaired
row has norm bounded by the original row norm, so boundary points stay
inside the :math:`H^5` ball. A complete mesh word gives a rational table, and its
squared :math:`H^5` norm is exactly rational. Enumerating all accepted words covers
the ball with inverse-Wiener error at most

.. math::

   (2N+1)^3(3/M)+2R\sqrt{26/(9N^9)}.

For integer R and positive integer K, choose N = 1 + 8RK and
:math:`M=1+6K(2N+1)^3`. The displayed error is at most 1/K.
Enclose each accepted centre to width :math:`\varepsilon/2`. Take the least lower endpoint
and subtract 3/K, then take the least upper endpoint. The minimum lies
between these rationals. Choosing :math:`3/K\le\varepsilon/2` meets the requested width.
Even small positive radii can require large grids.

8. A question entirely in finite reference paths
-------------------------------------------------

For a finite rational polynomial path V, starting at its own initial
field, define the upper cost

.. math::

   U(V,H)=p(H)+3\int_0^H p(t) W_{-1}(V'-\Delta V-B(V,V))\,dt.

**Theorem 3.** Some smooth admissible periodic datum has a finite maximal
strong lifetime if and only if there is a positive integer R with the
following property. For every positive integer j, there are a finite
rational polynomial path V and a rational horizon H such that

.. math::

   0<H<1+(2519/1200)R^2,\qquad \|V(0)\|_{\dot H^5}\leq R,\qquad U(V,H)<2^{-j}.

In the forward direction choose R strictly above the initial :math:`H^5` and :math:`L^2`
norms, leaving room to approximate the initial field. The vanishing
prefix weight gives an attained rational clock. Section 6 supplies a
finite path at that clock with multiplier close to the prefix weight
and arbitrarily small integrated defect. The finite endpoint bound implies the stated common ceiling
for the trial horizons.

In the reverse direction each trial certifies an upper bound on G at its
own starting state. The shared radius and the attained minimum from
Section 7 yield an :math:`H^5` datum with G = 0. One more step makes the datum
smooth. On a short attained interval, apply the Fourier heat formula to
row masses weighted by :math:`\exp(t\min(\lVert k\rVert,L)/2)`. The cap is finite, and the
increase of the weight between two clocks is paid by half the heat
dissipation. The ordered nonlinear sum then has an integrable
inverse-square-root time bound. A short-time bound independent of L
survives removal of the cap and gives every polynomial moment.
Restarting before a chosen positive clock proves spatial smoothness of
each synthesized component there. The exact restart identity carries
G = 0 to that smooth time slice.

Constructing such trials or proving positivity at every radius would
decide the alternative within this framework.

Checking the statements
-----------------------

In the **formal** package, the periodic strong flow supplies the right
:math:`H^3` derivative and Fourier equation on attained prefixes. The following
declarations are in Toromi.Lifetime unless qualified otherwise.

* **Lifetime and entry.** `observable_pos_iff_global`_, `strict_entry_tail`_,
  `global_of_strict_entry`_ and `finite_endpoint_lattice`_ give Theorem 1
  and its entry test. The physical-time restart is `observable_restart`_.
* **Reference and endpoint.** In LifetimeComparisonLaw,
  `observable_residual`_ and `observable_lipschitz`_ are the two native
  comparison theorems. LifetimeComparisonEnclosure gives
  `observable_enclosure`_. The client LifetimeReview spells out the
  derivative, partial-row and horizon premises and returns both bounds.
* **Worked examples.** `Certificate.cut_rejoin`_ compares the free join
  with its priced version. `Certificate.centre_comparison`_ and
  `Certificate.second_comparison`_ give the two rows of §5. The centre uses
  `Certificate.centre_masses`_,
  `Certificate.centre_actual`_, `Certificate.centre_ball_global`_ and
  `Certificate.centre_ball_above_two`_. The equal-amplitude checks are `Certificate.equal_shear_rows`_ and
  `Certificate.equal_shear_clipped`_.
* **Bounded data.** `finite_tail`_ and `measured_distance`_ price
  unseen frequencies. `minimum_attained`_ and `minimum_zero_iff`_
  identify a minimizing state and its lifetime. `Certificate.shear_observable`_,
  `Certificate.shear_size`_, `ballMinimum_shear_bound`_ and `ballMinimum_tendsto_zero`_
  give the large-radius limit. `Mesh.net_cover`_ prices
  the rational mesh on the closed ball. `ballMinimumEvaluator`_
  encloses the minimum at any positive rational precision.
* **Reduction.** `finite_completeness`_ supplies a rational polynomial
  trial at arbitrary positive accuracy. `Name.enclose_spec`_ proves
  termination and containment for an effective input. `smooth_at`_ supplies positive-time
  smoothness. `smooth_breakdown_iff_bounded_trials`_ states Theorem 3.
  `Scaling.observable_state`_ gives periodic rescaling invariance.
* **Independent use.** A separate Lake package proves an exact value for
  a unit cosine shear in the third component at frequency (3,4,0).
  Its action through time t is :math:`(1-\exp(-50t))/50`, hence
  :math:`G=\exp(-1/50)`. Its exported conclusion is
  `LifetimeClient.observable_exact`_.

Related work
------------

`Lei and Lin (2011) <https://arxiv.org/abs/1203.2699>`_ prove global
existence on :math:`\mathbb R^3` for divergence-free data whose inverse-frequency
Fourier norm is strictly below the viscosity. Section 2 uses the periodic
norm and the paired projected symbol. The exponential of accumulated
cost has the form of the complement of the bounded function in
`Zubov’s attraction theory <https://books.google.com/books/about/Methods_of_A_M_Lyapunov_and_Their_Applic.html?id=yOpq0QEACAAJ>`_. `Meng, Zhou and Liu (2025) <https://doi.org/10.1109/TAC.2025.3560653>`_
give the corresponding weighted evolution for ordinary differential equations.

`Chernyshenko, Constantin, Robinson and Titi (2007) <https://arxiv.org/abs/math/0607181>`_
certify a strong solution through a prescribed time from an approximate
trajectory and its defect. `Robinson and Sadowski (2008) <https://arxiv.org/abs/math/0701268>`_
give a finite-cover verification procedure that terminates under regularity.
`Morosi and Pizzocchero (2012) <https://arxiv.org/abs/1104.3832>`_ bound
lifespan and state error for approximate torus flows.
`Tao (2007) <https://arxiv.org/abs/0710.1604>`_ uses compactness to relate
qualitative periodic regularity to quantitative bounds. Here a finite
reference bounds a terminal scalar on both sides, even when the exact
flow ends before the reference.

The `Toromi repository <https://github.com/Protonk/toromi>`_ supplies the source, external
clients and replay instructions. The paper is licensed under CC BY 4.0 and the proofs and code under MIT.

.. _observable_pos_iff_global: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeGlobal.lean#L9
.. _strict_entry_tail: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeThreshold.lean#L53
.. _global_of_strict_entry: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeThreshold.lean#L86
.. _finite_endpoint_lattice: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeEndpoint.lean#L31
.. _observable_restart: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeRestart.lean#L46
.. _observable_residual: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeComparisonLaw.lean#L65
.. _observable_lipschitz: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeComparisonLaw.lean#L50
.. _observable_enclosure: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeComparisonEnclosure.lean#L26
.. _Certificate.cut_rejoin: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateCut.lean#L81
.. _Certificate.centre_comparison: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeTaperComparison.lean#L122
.. _Certificate.second_comparison: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeTaperComparison.lean#L143
.. _Certificate.centre_masses: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateCalibration.lean#L35
.. _Certificate.centre_actual: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateActual.lean#L33
.. _Certificate.centre_ball_global: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateActual.lean#L43
.. _Certificate.centre_ball_above_two: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateCalibration.lean#L52
.. _Certificate.equal_shear_rows: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateEqual.lean#L7
.. _Certificate.equal_shear_clipped: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateEqual.lean#L57
.. _finite_tail: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeMeasurement.lean#L46
.. _measured_distance: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeMeasurement.lean#L70
.. _minimum_attained: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCompact.lean#L92
.. _minimum_zero_iff: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeMinimum.lean#L19
.. _Certificate.shear_observable: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeCertificateCut.lean#L47
.. _Certificate.shear_size: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeShearMinimum.lean#L9
.. _ballMinimum_shear_bound: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeShearMinimum.lean#L34
.. _ballMinimum_tendsto_zero: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeShearMinimum.lean#L44
.. _Mesh.net_cover: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeNet.lean#L61
.. _ballMinimumEvaluator: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeBallSearch.lean#L9
.. _finite_completeness: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeComparisonCompleteness.lean#L100
.. _Name.enclose_spec: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeSearchComplete.lean#L101
.. _smooth_at: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeSmoothing.lean#L73
.. _smooth_breakdown_iff_bounded_trials: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeSmoothReduction.lean#L16
.. _Scaling.observable_state: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/formal/Toromi/LifetimeScalingFlow.lean#L91
.. _LifetimeClient.observable_exact: https://github.com/Protonk/toromi/blob/80ff3595386c07f5843c90a889949fb300b58d67/clients/lifetime/lean/ObliqueShear.lean#L177
