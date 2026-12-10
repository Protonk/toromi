# Goal A/B — make the present example a demanding negative control

Read the complete working argument in `03-global-control-working-note.md`, sections A and B. Both statements below are targets for verification, not assumed facts.

## A. The actual doubled-shear history

At viscosity one, show or refute global regularity of the maximal strong solution from a=(cos 2z,cos x,cos y), with normalized homogeneous H¹ seminorm squared at most 3 exp(−t/100). The conjectured proof uses the symmetry z↦z+π and an explicit constant on Λ=ℤ²×2ℤ.

Audit these in this order:

1. Translation equivariance and strong uniqueness really preserve the half-period on every existing prefix, including across a restart. Prove the Fourier-support consequence; do not assume it for arbitrary nearby data. Check that differentiation, the strain tensor, and all needed approximations keep this support. The invariant lattice is not an externally imposed projection.
2. Independently bound Z=Σ_{k∈Λ\{0}}|k|⁻⁴ < 89/10 and the shifted constant Z₄<5. The supplied checker uses the cube of radius 48, upward rational rounding and a parity-dependent shell count. Try a second enumeration or another rigorous tail bound. Prove the shell formula for every radius, the treatment of zero, and the strict rational inequalities. The checker supplies finite evidence only.
3. Derive the L⁴ matrix-field inequality by convolution and Parseval, including output zero and both signed keys. Test the proof against scalar and matrix polynomials. Do not silently assume that a pointwise norm has mean zero. Derive or independently check the periodic Betchov identity, the trace-free matrix inequality and the two factors of √2 between velocity derivatives and strain norms. Keep the numerical constant exactly where it matters.
4. Prove the resulting scalar inequality on existing strong prefixes, then its strict first-exit argument and enstrophy decay. Check the initial value |a|₁²=3 and the strict gap 1−√(Z/9)>1/200. The estimate must not assume global existence. Use the existing H³ continuation criterion with the integrated W₀ budget, or independently justify the periodic H¹ route and its hypotheses. Handle time zero, zero norm and the finite maximal endpoint. Use the paper's regularity class and explicitly identify any remaining paper step.

If this argument works, extract the sufficient condition Z_Λ |u(0)|₁² < 27ν² on a preserved frequency sublattice. Check the ordinary lattice and any reduced symmetry class independently; failure of this sufficient condition is not a lower bound on stretching. Investigate whether a simpler, established regularity estimate proves the same result for this datum. If it does, retain the simpler result and explain what the explicit lattice argument buys, rather than presenting the long proof as necessary.

## B. A neighborhood that does not inherit the symmetry

Conditional on a proved A (or another independently justified global reference), take a fresh field v at absolute reference clock b∈[0,T], T=τ+τ³ and τ=2⁻¹⁵. Assume the current admissibility class, exponential Fourier mass at most 128, and ||v−V(b)||₂ ≤ 391b⁴. Do not add the signed bands or the half-period symmetry. The target is global regularity for **every** such fresh field, including the opposed-rate witnesses.

Compare its own flow f(s) against the actual reference trajectory g(s)=u(b+s). The cubic is useful at receipt, not as an unpriced approximation for all later time. Work through the perturbation estimate for w=f−g in the note. In particular:

- Check the receipt L² and analytic mass bounds and the low/high split bounding W₋₁(w(0)). Reconstruct the strict 2⁻⁴⁴ margin. Check the class at b=0 and at T, not merely the preferred datum.
- Prove the symmetrized projected interaction estimate for complex Fourier vectors. The convection dot is bilinear; the norm is Hermitian. Inspect the coefficient 1/2 on the self term and test sharpness or convenient weakening on finite examples. Summation and differentiation must be justified at coefficient zeros and through the infinite tail.
- Use the reference's integrated W₀² bound (not the cubic's finite-window gradient bound) in the perturbation bootstrap. Verify x=W₋₁(w), y=W₀(w), z=W₁(w), y²≤xz and the exact absorption/Young constants. Close the bootstrap independently of the desired lifespan. Convert the resulting integrated W₀(f)² bound into a uniform H³ bound on existing prefixes and contradict a finite maximal endpoint using the correct class.

Give a separate verdict on B. It might require smaller mass, smaller error, stronger initial regularity or a different reference; if so, report the strongest proved version and how it relates to the published restart packets. Do not impose A's support assumption as a convenient repair without identifying the lost uniformity.

## Controls and bridge

Use the globally regular heat/passive-scalar phase pair already in the project as a separate control. If A and B close, they show that phase-sensitive transfers and finite-step continuation can occur on globally regular three-dimensional flows. They do not say those transfers are irrelevant to concentration. They say that the existing successes alone do not force it.

Connect the estimate explicitly to strain/enstrophy arguments and Wiener-space perturbation estimates. The supplied note identifies Miller's strain identity, Tao's periodic local theory and Ambrose–Lopes Filho–Nussenzveig Lopes on the periodic Lei–Lin setting. Verify the cited statements and their actual normalizations; derive the constants used here. Retain classical analysis rather than introducing a replacement dynamics.

Deliver a short theorem with operative hypotheses, its proof and independent attack, exact arithmetic provenance, and a scope statement. If any essential step remains open, supply the exact conditional theorem and mark the missing step. Do not claim new global control on the basis of the sample checker alone.
