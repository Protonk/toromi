# Goal C/D — a background that directs rather than supplies

## C. Review the obstruction before looking for a construction

Section C of `03-global-control-working-note.md` is independent of both global-control candidates. It applies on any established smooth prefix of an unforced solution. Use that statement, not a stronger verbal paraphrase.

For a fixed conjugation-closed finite set J of r signed low-frequency keys of length at most L, set w=P_J f, v=f−w. For the receiving shell A_K={k:K≤|k|<2K}, K>2L, let Q_K project to A_K. Define D_J as the heat-integrated mixed source Q_K[B(w,v)+B(v,w)] on an actual interval [b,b+h]. Every route touching J is counted once; the two-low contribution cannot reach the shell. The remaining contribution D_rest comes from B(v,v). No projection changes the physical evolution.

In viscosity-one conventions, the proposed bound is

    ||D_J||₂ ≤ (√r E_b/K)(1−exp(−K²h)),  E_b=||f(b)||₂²,
    K||D_J||₂² ≤ r E_b²/K.

Prove this with the paired-order projection inequality, discrete Young, orthogonality, energy decay and the heat multiplier. Check K>2L, the strict upper shell edge, signed cardinality and the factors of K and 2. Try a finite example where the low-low term can reach a proposed shell if the scale hypothesis is removed. Restore positive viscosity and the corresponding heat-integral factor if generalizing. Do not import a shell estimate from the wrong volume normalization.

Ask what the estimate does NOT imply: it concerns a direct Duhamel contribution, not all effects of a background on the evolution of other modes. It does not exclude an indirect role in phase alignment; nor does it give an additive energy partition. If J grows with K, the r/K factor changes. Derive the strongest useful bound in terms of the actual low and complement energy if the total-energy estimate is too coarse. Keep the strongest proved bound and its intended query separate from more ambitious conjectures.

## D. A scale-changing test with the same background

The motivating fixed-scale example uses the retained e₁ partner to go from n=(2,2,2) to m=n+e₁. Repeating that axial addition is not yet a transfer across dyadic scales; it can build arbitrarily high Fourier keys with arbitrarily tiny amplitudes. The next test should require a definite amount, not just a new nonzero reading.

Freeze a concrete target before optimizing its proof. Choose an incoming scale K, receiving scale 2K (or another explicit fixed ratio), a real solenoidal unit test supported in the receiving shell, a target η>0 in critically weighted units, and a positive physical duration. The choice of η is part of the specification; do not shrink it arbitrarily after each failed trial. If K is modest and the fixed-J bound is not yet small, price the exact direct part separately or choose a scale where the bound is informative. Keep the entire current low-frequency background in the reference. The prior even-lattice gap only obstructs dropping that background; adding it removes that particular obstruction, not every error cost.

For a receiving shell at scale H (H=2K in the proposed doubling test), report all three terms in the exact Duhamel account:

    Q_H f(b+h) = exp(hΔ)Q_H f(b) + D_J + D_rest.

Write them in units √H times their normalized L² size. Record the inherited heat term, direct mixed term, signed pairing of the remaining collective term, and complete output. For example, an inherited bound ≤η/4, a direct bound ≤η/4, and a signed lower bound ≥3η/2 for the remaining term against a unit test suffice for √H||Q_H f(b+h)||₂≥η. If only the total shell norm is known to exceed η, the first two upper bounds imply a necessary remaining norm ≥η/2, not its sign. Avoid subtracting lower bounds. Track the sign of the actual energy flux separately if the claim concerns energy rather than velocity.

Explore in stages:

1. **Finite algebra.** Use the existing exact Fourier core or an independent sparse calculation to find competing routes and candidate phases/polarizations. The included `shell_route_probe.py` is a miniature example, not a suggested singular datum. Try sign reversal of one contributing conjugate pair, and compare complete rate against attributed rate. Keep all ordered products and final projection. Identify a compact signed contraction capturing the collective part. Ask whether the differential of that contraction at the reference background selects another useful linear measurement, as in the eleven-page paper. If not, identify the first missing comparison.
2. **Actual interval.** Construct a finite reference with all the necessary low modes and active high modes; price the full residual, including every off-support output. Derive full-field and output-specific error bounds. Test a moving reference against a stationary reference rather than assuming the old tiny observation window is intrinsic. Carry actual mismatch, lifespan, signed rate and inherited heat. Explore at least one genuinely three-dimensional configuration; if the present globally regular control (if proved) cannot supply the target, use it to calibrate the test, then choose a different initial datum explicitly. That is a new IVP, not a continuation of the old one.
3. **Handoff.** State the record as a family C(K,θ) of admissible full fields with a positive duration h(K,θ). Attempt a statement uniform over its realizations: each actual trajectory from such a state exists through h and lands in C(2K,G(θ)), with the announced shell lower bound. Prove nonemptiness and actual membership of the initial history. If the best result is history-specific, record precisely what would need to be passed on. Test a second application only if the outgoing condition is the needed incoming one; do not reseed the background or select a favourable field from the new ball.
4. **Scale and cost.** Compare hK², amplitude, uncertainty relative to the signed main term, dissipation, the number of active comparisons and the new mass ceiling. If the error update is e_next≤Ae+b, track accumulated amplification. If using scale-normalized variables, derive the pullback and the physical period, time and measure; do not silently return to the original torus. Test whether the growing mass cap is a verifier cost or describes actual behavior. A failed estimate is not proof of failed alignment.

## The eventual quantifier, not an immediate demand

A successful finite scale step is useful. A singularity construction would need one smooth admissible datum whose *same* unforced solution realizes unbounded scales in bounded physical time and demonstrably loses the required regularity. For fixed η>0, √H||Q_H f||₂≥η implies |f|₁²≥η²H, so this particular family of shell lower bounds on one history would suffice to witness unbounded H¹. Do not claim it is a necessary characterization of all breakdown. The converse is false as a general inference from a large H¹ norm to a fixed shell threshold.

Use this criterion as a stress test of the proposed mechanism, not as a mandate to build every scale now. In particular the existing geometric mass-doubling budget gives at most 1/(48M²) total future scheduled time; a finite sum of observation times is not a regularity failure. If the control team proves global regularity for a chosen family, an indefinitely realized nonvanishing shell threshold in bounded time for that same family would contradict it. Explain which proposed feature cannot persist.

## Deliverable

Return a single matched comparison: one fixed legal initial configuration or incoming family, one receiving shell, one time window, the complete native PDE accounting and the exact arithmetic or certified estimates that support it. Include a small adversarial collision or a failed margin when possible. Identify whether the main issue is amplitude, polarization, destructive interference, diffusion, interval length, or a missing estimate. A failed scale experiment that excludes an attractive shortcut is a legitimate success of this assignment.
