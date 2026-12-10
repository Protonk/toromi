# Global regularity controls for the doubled shear

We use the unforced equation at viscosity one on the `2π` torus with probability Haar measure. Write `Hj` for the homogeneous Sobolev norm of order j and `Wj` for the sum of Euclidean Fourier amplitudes weighted by `|k|^j`. The mean-zero, real, transverse fields belong to Toromi's strong IVP. The exponential mass uses `2^|k|₁`.

**A.** The maximal solution from `a=(cos 2z,cos x,cos y)` exists globally and its squared H1 norm is at most `3 exp(−t/100)`.

**B.** At each absolute clock `0≤b≤T=τ+τ³`, `τ=2⁻¹⁵`, every admissible fresh H5 field with exponential mass at most 128 and normalized spatial L2 distance at most `391b⁴` from the published cubic has a global maximal solution. Its later signs, analytic mass and distance to that cubic are separate questions.

## From the invariant lattice to enstrophy

Translation by π in z has Fourier multiplier `(−1)^kz`. It commutes with the heat operator and with the projected convolution because the multipliers of the two inputs multiply to the output multiplier. It fixes all six signed input rows. Strong uniqueness on the common attained domain therefore fixes the full translated field. Derivatives, strain, and Fourier truncations inherit its support `Λ=ℤ²×2ℤ`. The fluid continues to evolve by the unmodified equation.

Write `Z=Σ' |k|⁻⁴` on Λ, omitting zero. A single axis contributes the polynomial whose coefficient of degree j counts signed coordinates with square j. Multiplying the three counting polynomials gives 461,040 nonzero keys in the physical cube of radius 48. Upward rounding each term in units of `10⁻¹⁰` gives numerator 85,034,866,276. The shell at max radius r has 8r² keys for odd r and 16r²+2 for even r, by subtraction of consecutive box counts. For r>48 its cost is at most `17/r² ≤ 17/(r−1)−17/r`. Hence `Z<89/10`. For `Z₄=Σ' (|k|⁴+4|k|²)⁻¹`, the differences on squared lengths 1, 2, 4 already give `Z₄ < 89/10−16/5−2/3−3/16=1163/240<5`. The origin contributes zero to both sums.

Take a mean-zero real matrix trigonometric polynomial G on Λ. A Fourier coefficient of its squared Frobenius norm is bounded by `Σₚ |Gₚ||Gₖ₋ₚ|`. Use Cauchy–Schwarz with multipliers `|p|⁻¹|k−p|⁻¹` and their reciprocals, omitting the zero inputs. The squared sum of those multipliers is at most Z by another Cauchy–Schwarz and the injection `p↦k−p`. Sum over **all** outputs k. Parseval gives `‖G‖₄²≤√Z ‖∇G‖₂²`. This extends by H1 approximation since the polynomial differences are Cauchy in L4. A single real cosine already has a nonzero constant in its square. The argument includes it.

Let D be the symmetric velocity gradient, ω the curl, X the H1 norm, and R the H2 norm. With `∇u=D+Ω` and `Ω²=(ω⊗ω−|ω|²I)/4`, cyclic trace gives `tr((∇u)³)=tr(D³)+(3/4)ω·Dω`. Trace-free matrices have `tr(M³)=3det M`. The integral of the determinant vanishes by the periodic divergence theorem applied to `u₁(∇u₂×∇u₃)`. Pairing the vorticity equation with ω thus gives

```
(X²)'/2 + R² = ∫ ω·Dω = −(4/3) ∫ tr(D³).
```

For symmetric trace-free D, pair it with `D²−I tr(D²)/3`. The latter has squared Frobenius norm `|D|⁴/6` by expansion in the five independent entries. Consequently `|tr(D³)|≤|D|³/√6`. At each nonzero frequency transversality gives `|Dₖ|²=|k|²|uₖ|²/2`, from the squared norm of `(ik⊗uₖ+iuₖ⊗k)/2`. A further derivative multiplies this identity by `|k|²`. Hölder, followed by the matrix L4 estimate, yields

```
(X²)'/2 ≤ −(1−√(Z/27) X)R².
```

These identities hold for the H5 fields of the strong IVP by truncation in H5. The Hilbert H3 right derivative supplies the enstrophy derivative. The total initial squared amplitude is `3/2`, and `X(0)²=(4+1+1)/2=3`. At a first contact with `X²=3 exp(−t/100)`, the derivative is strictly below the barrier slope since `√(Z/9)<199/200` and `R²≥X²`. This comparison uses only an existing prefix and also covers vanishing enstrophy.

## Continuation on existing prefixes

Set `θ=199/200` and `c=θ/√3`. Integration after division by `1−cX` gives `∫R² ≤ 3[−log(1−θ)−θ]/θ² <15`. The primitive as a function of `X²` has derivative `1/[2(1−c√s)]`, continuous at s=0. The exponential series through degree ten gives `exp(11/2)>200`. Energy gives `∫X²≤3/4`. Cauchy–Schwarz with the shifted weight yields `W0²≤Z₄(R²+4X²)`, hence `∫W0²<90` on every existing prefix.

For any such state, the Leray projector contracts. In the quadratic term, use the output derivative and `|p+q|³≤4(|p|³+|q|³)`. Each convolution is bounded from ℓ1 × ℓ2 to ℓ2, giving `H2(N)≤8 W0 H3(u)`. Pair in H3, shift one derivative to u and use Young to obtain `(H3²)'≤64 W0² H3²`. The right-hand side is integrable on compact attained prefixes. The resulting bound `H3(t)²≤H3(0)² exp(64∫W0²)` is uniform up to any finite maximal endpoint. Toromi's maximal alternative requires arbitrarily large H3 norms in every terminal interval, a contradiction. This proves A.

The same enstrophy argument at viscosity ν applies on a preserved sublattice with `ZΛ H1(0)²<27ν²`. Periodic H1 local theory alone also continues A once H1 is bounded. Its local lifespan cannot by itself certify that initial bound, nor does it produce the integrated Wiener budget used next. The ordinary full lattice already contributes `6+12/4+8/9=89/9>9` at max radius one. Direct use of the symmetric Wiener estimate on this datum also misses its smallness threshold, since `W−1(a)=5/2>2`. Neither failed test predicts enstrophy growth.

## A fresh flow with odd frequencies allowed

Let `f(0)=v`, `g(s)=u(b+s)`, `w=f−g`. At receipt two cubic bounds give `‖w(0)‖₂≤782b⁴`; the sum of exponential masses is at most `128+16=144`. The full-lattice shell at radius r has `24r²+2` signed keys. Up to radius 64, Cauchy–Schwarz in the inverse-length norm costs at most `√(26·64)<41`. Outside, the exponential weight is at least `2⁶⁵`. Therefore `x(0)=W−1(w(0))≤41·782/32000⁴+144/2⁶⁵<2⁻⁴⁴`. All these prices hold at b=T. At b=0 the zero-radius enclosure forces the fresh datum to equal a.

For a real unit direction e and complex vectors A,B, decompose into parallel and transverse components. The projected symmetrized symbol has norm at most `|A∥||B⊥|+|B∥||A⊥|≤|A||B|`. Transversality replaces the derivative frequency by the output frequency. Both orders of the mixed term form one such symbol. The self term is half of the full symmetrized ordered sum. With `y=W0(w), z=W1(w), U=W0(g)`, this proves the integrated form of `x′+z≤Uy+y²/2`. For each coefficient, use the differential inequality for its norm almost everywhere. At zeros it follows at differentiability points or by regularizing the norm. Integrate finite patches before summing. The monotone convergence of the positive majorants and dissipation suffices. On compact attained intervals continuity in H3 controls W1 by Cauchy–Schwarz with the summable full-lattice inverse fourth power. The corresponding norm changes show x is continuous. These operations require no time-uniform analytic radius.

Cauchy–Schwarz gives `y²≤xz`. While `x≤1/10`, Young gives `Uy≤9z/10+(5/18)U²x` and `x′+z/20≤(5/18)U²x`. The integrating factor is positive and nonincreasing. At every such endpoint it follows that `x(s)+∫z/20≤exp(25)2⁻⁴⁴<1/20`, using the reference's uniform A budget on `[b,b+s]`. Continuity excludes first exit at 1/10, so `∫z<1`, `∫y²<1/20` and `∫W0(f)²≤2∫U²+2∫y²<181`. The same H3 continuation criterion proves B. Only receipt uses the cubic.

The symmetrized constant is sharp already at `p=e₃, q=e₁−e₃, k=e₁`, with transverse inputs e₁, e₂. The projected output is e₂. At positive b one can add `b⁴e₁ cos z` to u(b). The two new signed odd rows are transverse. Their mass costs `2b⁴` and their spatial L2 norm costs `b⁴/√2`; the existing tightened tube for u(b) costs `27b⁴`. This fresh field lies inside B and breaks the half-period. The two opposed-rate witnesses also satisfy its hypotheses by `NextWitness.tight_inputs`. Global regularity holds with either next rate.

## Provenance and boundaries

The supplied scripts in `toromi_next_assignment/sample-code/` are preserved. Both ran successfully; the local `reproduce.py` imports Toromi's actual shear generator, constructs signed multiplicities independently by polynomial convolution, and checks budgets with rational arithmetic. The reduced-lattice infinite tail, finite strain algebra, endpoint comparison and continuation use distinct arguments described above. For the scope of each compiled declaration, see the release's check report.

Miller's eq. (4.35) and Proposition 4.8 use whole-space strain integrals. The periodic determinant divergence above supplies the required boundary argument and normalized measure. Tao's Proposition 2.2(i–ii) provides an independent H1 continuation route on the unit-period torus. We import no numerical radius or viscosity factor from it. Ambrose, Lopes Filho and Nussenzveig Lopes use periodic Wiener norms on `[0,2π]³` in §2, Definition 1 and Theorem 1, with a smallness condition on the initial datum. The relative large-reference argument here derives its numerical constants from the equation. [Miller](https://arxiv.org/pdf/1710.05569) · [Tao](https://arxiv.org/pdf/0710.1604) · [Ambrose, Lopes Filho and Nussenzveig Lopes](https://arxiv.org/pdf/2205.12383)
