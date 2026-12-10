A two-sided certificate for a Navier–Stokes lifetime observable
===============================================================

.. footer::

   Toromi  ·  A lifetime observable     |     ###Page###

.. class:: byline

Toromi contributors  ·  December 2026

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

Use viscosity one on the torus of side 2π with measure dx/(2π)³. A datum
*a* is real, solenoidal, mean zero and in H⁵. Write *u* for its maximal
strong velocity, with elapsed times 0 ≤ *t* < Tₐ. Fourier vectors use
the Euclidean norm and the sum includes both signed members of each
conjugate pair. With Π the Leray projection, put

.. math::

   B(f,g)=-\Pi[(f\cdot\nabla)g],\quad u'=\Delta u+B(u,u),\quad W_j(f)=\sum_{k\ne0}|k|^j|\widehat f(k)|.

Define the action of an attained prefix and its terminal observable by

.. math::

   I_a(t)=\int_0^t W_0(u(s))^2\,ds,\qquad G(a)=\inf_{0\leq t<T_a}\exp[-I_a(t)].

Each term in the infimum comes from a finite interval on which the solution
exists. The weight starts at one and decreases. A small upper bound on *G*
records a large accumulated action. A positive lower bound certifies
globality. These readings have different mathematical uses.

.. raw:: pdf

   PageBreak

2. When the terminal weight is positive
---------------------------------------

**Theorem 1.** The strong solution from *a* is global exactly when *G(a)*
is positive. If its maximal endpoint is finite, that endpoint is at most
26‖a‖₂². At every attained time *b* the full-state restart satisfies

.. math::

   G(a)=\exp[-I_a(b)]\,G(u(b)).

For the forward continuation estimate, the H³ energy inequality bounds
the growth of its square by 64 times the instantaneous Wiener mass
squared times the H³ energy. A uniform bound on the action over attained
prefixes therefore excludes finite-time H³ breakdown. In particular the
weight tends to zero at a finite maximal endpoint.

To obtain the converse, retain the heat dissipation in the coefficient
norm inequality. Let X = W₋₁(u), Y = W₀(u), Z = W₁(u). Cauchy–Schwarz
gives Y² ≤ XZ. The projected cross term, summed over both orders, obeys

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

After an entry X(b) < 1, the estimate and first contact keep X below one
and bound the remaining action by 2X(b). Such an entry exists on every
global solution. Indeed, X ≤ √52 ‖u‖Ḣ¹ by the full-lattice inverse-fourth
sum, and the energy law bounds the time integral of ‖u‖Ḣ¹² by ‖a‖₂²/2.
Any attained interval [0,h] with hε² > 26‖a‖₂² contains a time with
X < ε. Taking ε = 1 proves the assertion and bounds the finite endpoint.
Uniqueness identifies the maximal flow after *b* with the flow starting at
*u(b)*. Splitting the action there proves the restart formula.

Integer periodic rescaling also preserves G. For a positive integer N set
the rescaled field to x ↦ N a(Nx). Each occupied signed key k moves to Nk, its coefficient
gains a factor N and its W₋₁ contribution stays fixed. A prefix of elapsed
time H becomes a prefix of time H/N². The squared Wiener mass and time
change by reciprocal factors. The formal comparison proves the equality
for the maximal observable through these rescaled exact prefixes.

.. raw:: pdf

   PageBreak

3. Compare one finite reference with an unknown lifetime
---------------------------------------------------------

Let *V* be an admissible reference on [0,H], continuous in H³, with
H⁵ values. Its signed Fourier rows satisfy the equation with an added
defect ρ. A continuous nonnegative *r* bounds every finite partial sum
of W₋₁(ρ). A differentiable trigonometric polynomial can supply these
hypotheses directly. At corners, apply the estimate on each piece.

.. math::

   \rho=V'-\Delta V-B(V,V),\qquad p(t)=\exp\left[-\int_0^t W_0(V(s))^2\,ds\right].

**Theorem 2.** For every admissible initial state *a* and every horizon
H ≥ 0 satisfying the reference hypotheses,

.. math::

   |G(a)-p(H)G(V(H))|\leq C,\quad C=3W_{-1}(a-V(0))+3\int_0^H p(s)r(s)\,ds.

The exact solution can have a shorter lifespan than the reference.
Here is the comparison on the common attained interval. Put
q = exp(−Iₐ), A = W₀(V), U = W₀(u), and write x, y, z for the
W₋₁, W₀ and W₁ masses of u − V. The Fourier inequality on each
subinterval [s,t] reads

.. math::

   x(t)+\int_s^t z\leq x(s)+\int_s^t(Ay+y^2/2+r),\quad y^2\leq xz,\quad |U-A|\leq y.

The full convolution enters the price even at keys absent from *V*.
Finite sums of the row inequalities pass to the limit against the
integrable dissipation. This also handles a coefficient passing through
zero. For D = abs(p − q), the right derivative satisfies

.. math::

   D'_+\leq -U^2D+p|U^2-A^2|\leq p(2Ay+y^2).

Multiplying the field error by the **reference** weight puts its cross
term and the scalar discrepancy on the same scale. While x ≤ 1/3,
their sum D + 3px has upper right growth bounded by

.. math::

   p[-3z+5Ay+5y^2/2-3A^2x+3r]\leq p[-z/12+3r].

The square inequality gives 5Ay ≤ 3A²x + 25z/12, including at x = 0.
In Lean the subinterval estimate supplies a differentiable upper support
for x at each clock. This proves the integrated bound without assuming
that the infinite sum of coefficient norms has a classical derivative.

.. raw:: pdf

   PageBreak

4. Paying for a stop or a join
------------------------------

If the initial mismatch is at least 1/3, the initial price already
covers the whole unit interval. Otherwise compare until x first reaches
1/3. At contact the potential becomes abs(p − q) + p and covers both
current weights. Monotonicity then bounds their eventual difference.
No information about subsequent field error is needed.

For two exact flows with no contact, suppose their eventual weights
differ. The larger is positive, so its solution exists at every time
at which the smaller weight approaches its infimum. Passing along those
times closes the estimate. This argument gives the exact-flow comparison
and its zero-data value,

.. math::

   |G(a)-G(b)|\leq 3 W_{-1}(a-b),\qquad G(0)=1.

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
different next input adds three times their W₋₁ distance to *D* before
multiplication by *p*. The reference changes at the join. The physical
velocity continues under the same unforced equation.

**Worked join.** For the unit shear in the second component at frequency
(1,0,0), transport vanishes and its amplitude at time *t* is exp(−t).
Thus G = exp(−1/2). At the clock log 2 the amplitude is 1/2 and the
prefix weight is exp(−3/8). Continue the comparison from the zero field.
An unpriced join would give G = exp(−3/8), strictly above the exact
answer. The jump has inverse-length mass 1/2 and the rule charges
(3/2) exp(−3/8). In this example a legitimate charge gives a wide
enclosure, while discarding it gives a precise false equality.

.. raw:: pdf

   PageBreak

5. A three-dimensional calibration
-----------------------------------

Consider a = (C cos z, A cos x, B cos y), with A = 2 and B = C = 1/100.
Take N = 256, φ(t) = (1 − t/N)ᴺ, and V(t) = φ(t)a on [0,N]. The six
signed input modes have unit length, hence Δa = −a and

.. math::

   \rho=(\phi'+\phi)a-\phi^2 B(a,a).

Put s = 101/50 and c = 401/10000, the sums of the absolute amplitudes
and of their pair products respectively. The ordered convolution produces
twelve diagonal output rows of length √2. For example, A cos x in the
second component transports B cos y in the third, contributing AB cos x
sin y in the third component of B(a,a). Its four signed keys have zero
third coordinate and retain that component after projection. The other
two products occupy the other two coordinate planes. The inverse-length
mass of the nonlinear table is at most c/√2.

With b = N/(2N+1), the integrals of φ² and abs(φ′ + φ) are b and 1/(N+1).
The terminal field is zero. Dropping the discount in the residual
integral gives the two inputs for a lower certificate,

.. math::

   p(N)\geq e^{-s^2 b},\qquad C_{\rm seg}\leq 3\left(\frac{s}{N+1}+\frac{bc}{\sqrt{2}}\right).

For the exponential lower bound the kernel uses
(1 − s²b/128)¹²⁸ ≥ 127/1000. Combining it with √2 ≥ 7/5 gives
**G(a) > 3/50**. A second application of the exact-flow comparison proves
globality for every admissible field within the open W₋₁ ball of radius
1/50 about this centre. The six input rows have inverse-length mass
2.02. The residual calculation obtains its positive answer using their
arrangement and the decay of the chosen reference.

The rational arithmetic replay also takes the three amplitudes equal to
one. The same coarse pricing returns [0,1], leaving the lifetime open
for this particular test. Every input state has a well-defined value
of G even when the selected reference yields a wide interval.


.. raw:: pdf

   PageBreak

6. Finite paths can attain arbitrary accuracy
----------------------------------------------

The regularity class matters for completeness. An exact prefix can have
infinitely many Fourier rows and its endpoint value of G is generally
unknown. Nevertheless, for each admissible input and each ε > 0 there
is a positive rational horizon and a finite rational time-polynomial
reference whose two-sided enclosure has width less than ε.

On a compact attained interval first project the exact trajectory to a
finite symmetric cube. The full W₀ and W₁ tails of the velocity and
the W₋₁ tail of its Fourier derivative become uniformly small. One way to
see the uniformity is to increase the cube: the partial row masses
increase to a continuous total on a compact time interval. For the
derivative, the Laplacian costs W₁, and the difference of the nonlinear
terms is bounded by the paired symbol estimate of Section 2.

On this finite set approximate the real and imaginary parts of the
derivatives uniformly by rational polynomials. Integrate these in time
and approximate each initial coefficient by a rational. At each key
apply the rational transverse projection, average with the conjugate
partner and set the origin to zero. This fixed linear correction preserves
the approximation of the derivative as well as of the velocity. The
resulting path approaches the true action, has arbitrarily small total
price, and can start with H⁵ norm at most ε above that of the input.

There are two ways for the interval to close. A global trajectory has an
attained rational clock with W₋₁ as small as desired. The terminal penalty
in the lower estimate then becomes small. At a finite maximal endpoint
the attained prefix weights tend to zero, so the upper estimate alone
becomes small. Both arguments work with the same finite trial class.
Neither asks the verifier to decide in advance which case it faces.

For the arithmetic, a finite trial exposes the entire defect on the input
keys and their pairwise sums. A rational clock gives a signed table of
Gaussian rational vectors. Outward bounds on square roots, the exponential
and time integrals give rational endpoints. A client for an infinite input
supplies rational tables approximating one promised admissible H⁵ state.
At query n the W₋₁ error is at most 1/(n + 1). For a requested width ε,
choose that error below ε/12, enclose the sample to width less than ε/2,
then widen both ends by three times its error and intersect with [0,1].
The resulting interval contains G(a) and has width less than ε.

To enclose the sample, enumerate finite row lists, positive rational
horizons and arithmetic precisions. Every polynomial trial has a code.
The acceptance test compares two rationals. One of the two prefix
arguments above supplies a trial with room to spare, so the search stops.
This gives a precision algorithm for a named input. Recognizing G = 0
from its successive intervals is a separate question.

.. raw:: pdf

   PageBreak

7. What measurements on a bounded ball can decide
--------------------------------------------------

Fix an H⁵ norm radius R ≥ 0. A finite observation measures all signed
keys in the cube of max-radius N. The uniform cost of its missing rows matters
when the data or the reference will change. For an admissible field in
the ball, its inverse-length mass outside the cube is bounded by

.. math::

   R\sqrt{\frac{26}{9N^9}},\qquad N\geq1.

Indeed the shell of max-radius *j* has 24j² + 2 keys. Cauchy–Schwarz
pairs the H⁵ rows with the inverse sixth powers of their lengths. The
sum of squares of those weights in one shell is at most 26j⁻¹⁰.
Telescoping over shells gives 26/(9N⁹) for the full tail. This estimate
also prices imperfect measurements. Sum W₋₁ of the measured discrepancy,
add the two tail budgets, and multiply by three to bound the discrepancy
of the two lifetime observables. In particular, if the tables agree on
the cube, their observables differ by at most 6R√(26/(9N⁹)).

Write K(R) for the ball, including reality, transversality and zero mean.
Coordinate limits preserve these linear constraints. They also preserve
the upper bound R² on every finite partial H⁵ energy, so the limit has
a summable H⁵ energy. Each coordinate lies in a compact
finite-dimensional ball. The product compactness theorem now gives
compactness of K(R) in coefficientwise convergence. The uniform tail
estimate upgrades that convergence to continuity of G on the ball.

Consequently, the minimum of G is attained. Write it as m(R). If a sequence
of independent trials has a common initial H⁵ bound R and establishes
upper bounds on G tending to zero, one datum in that same ball has
finite maximal lifetime. The sequence need not supply a single coherent
velocity history. The minimizer and the common bound supply the link.
Conversely, a zero minimum is realized by a state which breaks down.
The existence of a radius with zero minimum remains open.


A finite net can be written down explicitly. Truncate each real and
imaginary coordinate towards zero on a mesh of spacing 1/M. Project onto
the transverse plane and average the conjugate partners. Each repaired
row has norm bounded by the original row norm, so boundary points stay
inside the H⁵ ball. A complete mesh word gives a rational table, and its
squared H⁵ norm is exactly rational. Enumerating all accepted words covers
the ball with inverse-Wiener error at most

.. math::

   (2N+1)^3(3/M)+2R\sqrt{26/(9N^9)}.

For integer R and positive integer K, choose N = 1 + 8RK and
M = 1 + 6K(2N + 1)³. The displayed error is at most 1/K.
Enclose each accepted centre to width ε/2. Take the least lower endpoint
and subtract 3/K, then take the least upper endpoint. The minimum lies
between these rationals. Choosing 3/K ≤ ε/2 meets the requested width.
The number of mesh words makes even small positive-radius computations
expensive.

.. raw:: pdf

   PageBreak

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

   0<H<1+26R^2,\qquad \|V(0)\|_{\dot H^5}\leq R,\qquad U(V,H)<2^{-j}.

In the forward direction choose R strictly above the initial H⁵ and L²
norms, leaving room to approximate the initial field. The vanishing
prefix weight gives an attained rational clock. Section 6 supplies a
finite path at that clock with multiplier close to the prefix weight
and arbitrarily small integrated defect. The finite endpoint bound gives
the common physical-time ceiling.

In the reverse direction each trial certifies an upper bound on G at its
own starting state. The shared radius and the attained minimum from
Section 7 yield an H⁵ datum with G = 0. One more step makes the datum
smooth. On a short attained interval, apply the Fourier heat formula to
row masses weighted by exp(t min(‖k‖, L)/2). The cap is finite, and the
increase of the weight between two clocks is paid by half the heat
dissipation. The ordered nonlinear sum then has an integrable
inverse-square-root time bound. A short-time bound independent of L
survives removal of the cap and gives every polynomial moment.
Restarting before a chosen positive clock proves spatial smoothness of
each synthesized component there. The exact restart identity carries
G = 0 to that smooth time slice.

This equivalence presents a mathematical target. Its right-hand side
requires a common radius and trials for every integer j. The existence
of such a family, and the positivity of the minimum for every fixed
radius, are opposing open possibilities.

.. raw:: pdf

   PageBreak

Checking the statements
-----------------------

The Lean package is named **toromi** and lives in the repository's
**formal** directory. The conventions throughout are those of its periodic
strong IVP. Its law supplies the right H³ derivative and the Fourier
equation on attained prefixes.

The following identifiers are relative to the namespace Toromi.Lifetime.
They give a route from each paper claim to its hypotheses and proof.

* **Lifetime and entry.** In LifetimeGlobal, ``observable_pos_iff_global``
  and ``finite_endpoint_bound`` give Theorem 1. The physical-time restart
  in LifetimeRestart is ``observable_restart``.
* **Reference and endpoint.** In LifetimeComparisonLaw,
  ``observable_residual`` and ``observable_lipschitz`` are the two native
  comparison theorems. LifetimeComparisonEnclosure gives
  ``observable_enclosure``. The client LifetimeReview spells out the
  derivative, partial-row and horizon premises and returns both bounds.
* **Worked examples.** ``Certificate.cut_rejoin`` compares the free join
  with its priced version on the actual heat shear. The conclusions for
  the three-dimensional datum are ``Certificate.centre_actual`` and
  ``Certificate.centre_ball_global``. The equal-amplitude row count and
  clipped interval are ``Certificate.equal_shear_rows`` and
  ``Certificate.equal_shear_clipped``.
* **Bounded data.** ``finite_tail`` and ``measured_distance`` price
  unseen frequencies. ``minimum_attained`` and ``minimum_zero_iff``
  identify a minimizing state and its lifetime. ``Mesh.net_cover`` prices
  the rational mesh on the closed ball. ``ballMinimumEvaluator``
  encloses the minimum at any positive rational precision.
* **Reduction.** ``finite_completeness`` supplies a rational polynomial
  trial at arbitrary positive accuracy. ``Name.enclose_spec`` proves
  termination and containment for an effective input. ``smooth_at`` supplies positive-time
  smoothness. ``smooth_breakdown_iff_small_trials`` states Theorem 3.
  ``Scaling.observable_state`` gives periodic rescaling invariance.
* **Independent use.** A separate Lake package proves an exact value for
  a unit cosine shear in the third component at frequency (3,4,0).
  Its action through time t is (1 − exp(−50t))/50, hence
  G = exp(−1/50). Its exported conclusion is
  ``LifetimeClient.observable_exact``.

Morosi and Pizzocchero bound the lifespan and the state error from an
approximate torus flow. Here the error being priced is a terminal scalar.
There are precedents for exponential accumulated costs in
domain-of-attraction analysis and for using compactness to formulate
periodic regularity questions quantitatively.
`Morosi and Pizzocchero (2012) <https://arxiv.org/abs/1104.3832>`_,
`Meng, Zhou and Liu (2024) <https://arxiv.org/abs/2311.15119>`_ and
`Tao (2007) <https://arxiv.org/abs/0710.1604>`_.

Source, public declarations, external client and reproduction instructions
are available in the `Toromi repository <https://github.com/Protonk/toromi>`_.
The original paper is licensed under CC BY 4.0 and the original code
and formal proofs under MIT.
