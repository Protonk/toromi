# Rational lifetime enclosures

Run `python3 -B clients/lifetime/replay.py` from the repository root. The expected outward endpoints are in `clients/lifetime/expected.txt`.

The input is a finite polynomial in local physical time. Each coefficient is a dictionary of signed Fourier keys with rational complex triples. Every coefficient must satisfy reality, transversality and zero mean. The observable queried is the attained-time infimum of the exponential of minus the integrated squared Wiener mass. The path supplies the verifier's reference; the NS state evolves unforced. All timing, phases and amplitudes in the reference are specified by the client.

For each polynomial degree the calculator differentiates in time, subtracts the Laplacian and subtracts the projected convolution across every ordered pair with that total degree. It keeps the off-support outputs and uses probability-normalized Fourier coefficients. On a mesh cell [a,b], a coefficient of degree i contributes at most (b^i−a^i) times its Wiener norm to the variation from a. The resulting bounds give lower and upper Riemann sums for action, and the upper discounted price uses the weight at the left edge. Integer square root bounds each Euclidean norm. Alternating Taylor sums on [0,1], with outward-rounded repeated squaring, bound each exponential. A composition uses an upper multiplier for the price and charges each exposed mismatch at its own join. Refining the mesh and increasing the square-root precision makes the cell bounds converge for any fixed polynomial.

The three-shear test uses the elementary taper integral in NOTE.md §6 to avoid expanding a degree-256 polynomial. It rebuilds the nonlinear field through the full ordered convolution, then sums its inverse-length mass. The checked residual comparison implies the printed intervals. For the positive centre the same lower bound, reduced by three times the initial discrepancy, covers every admissible datum within 1/50 in the inverse-length norm. The replay compares the exact amplitude-two heat shear with the degree-256 taper at d = 1/100 and d = 1/44. Only the taper has a positive lower endpoint in the second case. The equal-unit-amplitude taper returns the full unit interval.

The heat-shear test cuts at log 2, where its amplitude has fallen from 1 to 1/2, and replaces the reference by zero. The program checks that the free-join interval excludes the analytic answer and the charged interval contains it. The external two-piece example has a sine quadrature at frequency two and a perpendicular cosine shear at frequency one. Its two distinct decay rates produce a mixed full residual. The second reference also changes the sine coefficient at its join. Physical velocity undergoes no intervention.

The Python replay checks finite rational arithmetic. Lean checks the full comparison on the native maximal flow, the taper integrals, the worked globality bound, and the Fourier-table facts. A claim about a specific solution additionally needs the analytic comparison for its reference with the computed initial and integrated defect bounds.

Run `python3 -B clients/lifetime/independent.py` for a second implementation of the three-shear calculation. It constructs the four rows for each cyclic product from the signed sine/cosine formula and encloses the exponential between two binomial powers. The Rocq client imports the finite library and reconstructs the two client inputs, all nonlinear shells, and their rational masses.

`LifetimeCertificateActual.centre_actual` and `centre_ball_global` discharge the native residual comparison for the explicit three-shear taper. They certify the strict 3/50 floor and the open 1/50 ball respectively. The independent actual terminal certificate `LifetimeCertificateClient.signed_actual` proves [4/5,1] for the two-frequency input, using its four rational rows and the small-entry theorem. Lean checks both columns of the six-decimal comparison table for d = 1/100 and d = 1/44. The two-frequency Python replay uses a finer enclosure than its Lean terminal certificate. [Comparison theorems](../../formal/Toromi/LifetimeTaperComparison.lean)

`piece(poly, duration, cells, bits)` accepts a nonempty coefficient list, strictly positive integer or Fraction duration, and positive integer precision and cell count. Each field is keyed by three machine-independent Python integers and contains complex triples with integer or Fraction coordinates. A key of zero is rejected, even with a zero row. Explicit zero rows at nonzero keys and missing zero conjugates make identical sums. The empty field represents zero. A zero polynomial segment returns multiplier one and price zero. Endpoint fields and adjacent piece residuals refer to local physical elapsed time.

`compose` and `enclosure` operate on trusted segment bounds returned by `piece`, or supplied by an independent analytic certificate such as the heat shear or taper. A hand-authored segment tuple is an input hypothesis. A nonnegative rational initial mismatch allowance is likewise supplied by the caller and must actually bound the inverse-length discrepancy from the datum. Replaying the client checks malformed inputs, zero paths, the strict error from omitting the heat-shear jump, and all printed endpoints against the saved transcript. Run in normal Python mode to execute the arithmetic assertions.

The two Python producers compare all twelve signed complex rows of the §5 interaction in the paper, including their vector components. The Rocq client independently reconstructs the rational tables and their mass, support and shell counts with its own sparse convolution. Its segment theorem uses Q arithmetic. The native-flow shear test in Lean uses the full vector field for a unit cosine and zero defect, computes the lifetime exactly, then tests the missing and charged join at log 2.

## One thread

[Figure 1](https://protonk.github.io/toromi/) follows one vertical line through the unforced solution. Set v(z) = (sin z, cos z, 0), A = 27/20 and B = 9/5. At viscosity one on the torus of side 2π the velocity is

    u(t,z) = A exp(−t) v(z) + B exp(−4t) v(2z + 7/10).

The amplitudes, polarizations and phases belong to the initial datum. The field is horizontal and depends only on height. All ordered transport terms vanish and the pressure can be zero. Diffusion gives the two decay rates. The full equation has zero residual.

Mark (0,0,z) at time zero. Height stays fixed, so integration gives the horizontal displacement

    A (1 − exp(−t)) v(z) + (B/4) (1 − exp(−4t)) v(2z + 7/10).

The [renderer](../../site/thread.js) displays a lift of one period centred at z = 1.03, with 384 equal intervals of initial height. It draws the same thread at 384 equally spaced times including 0 and 17/25. Each original interval gets equal ink at each reading. The cut, exposure, projection and viewing angle belong to the drawing. The line is passive and the velocity evolves without intervention.

The positive Fourier vector for a unit wave of phase θ is exp(iθ)(−i,1,0)/2. Its negative partner is the conjugate. Thus W₀ = √2 (A exp(−t) + B exp(−4t)). Integrating its square from T to infinity gives

    R(T) = A² exp(−2T) + (4AB/5) exp(−5T) + (B²/4) exp(−8T).

In [Thread.lean](../../clients/lifetime/Thread.lean), `OneThread.equation` checks every signed frequency. `shutter` uses the zero-defect case of the comparison theorem. `weight_exact` gives exp(R(T) − R(0)) and `after_shutter` gives exp(−R(T)). Their product is the lifetime observable for the initial field. At T = 17/25 the factors round to 0.01759 and 0.58499. The exact product is exp(−9153/2000).

From the repository root, check this client against the local library.

```sh
cd formal
lake build Toromi.LifetimeComparisonDensity Toromi.LifetimeComparisonEnclosure
lake env lean -DwarningAsError=true ../clients/lifetime/Thread.lean
```

## Search from an effective input

`search.enclose_until(name, width)` takes a positive rational width. For each nonnegative integer j the caller supplies an admissible finite rational Fourier table `name(j)` lying within 2⁻ʲ in W₋₁ of one fixed, promised admissible H⁵ datum. This distance is information supplied by the caller. The trial pays for it as well as for the measured mismatch to its reference.

The search enumerates positive rational horizons and finite rational time polynomials. Projection and averaging restore transversality and reality, with the zero row omitted. All admissible polynomial tables occur in this enumeration. Choose a single input sample within one twelfth of the requested width. Keep that finite set of rows fixed while a diagonal enumeration revisits each trial with progressively finer time cells and radical bounds, then widen the accepted interval by the sample’s Lipschitz cost on each side and intersect it with [0,1]. Its stopping condition is a strict interval width. Lean implements an independent fair search with inverse-integer input tolerances, bounded quadrature and a proved stopping criterion. The Python enumeration uses dyadic input tolerances. Its enumeration is unsuitable for practical numerical searches.

`search.enclose_minimum(radius, width)` enumerates a finite signed-coordinate mesh on the stated closed H⁵ ball. It projects and averages rows, then tests the H⁵ squared bound in rational arithmetic. Each emitted centre belongs to the ball. The integer cube and mesh sizes are those of `Lifetime.Mesh.mesh_accuracy`. A lower estimate pays for the unseen distance to a centre and an upper estimate uses an actual centre. Even a first grid of positive radius can be too large to enumerate. `python3 -B clients/lifetime/search_review.py` exercises a changing name for the zero datum, the zero-radius ball and a nontrivial row projection.
