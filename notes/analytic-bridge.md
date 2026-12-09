# From a list to a solution

1. **Arithmetic.** Read each rational complex coefficient exactly. Extend the finite input by zero, differentiate, convolve every ordered pair and apply the Leray projection. Equality of arrays is equality at every integer key.
2. **One instant.** Synthesize the polynomial with exp(ik·x). Finite sums may be differentiated term by term. Multiplication adds keys. Incompressibility removes the longitudinal part of the acceleration by a periodic pressure. The phase-pair derivation specializes this argument to real trigonometric polynomials with constant spatial pressure.
3. **An interval.** To follow a trial path v(t), display R = ∂ₜv − N₁(v), its initial mismatch, the norm and the stability estimate on a specified physical interval. An enclosure has to include newly generated modes and its tail. An initial derivative alone gives no quantitative interval.
4. **One continuing solution.** At every handoff the endpoint belongs to the same initial-value problem. If stages accumulate, specify their physical times, uniform estimates, convergence topology and survival of the stage inequalities. Data chosen separately for each depth require an additional compatibility proof.

## Which steps are available now?

| Level | Evidence for the phase pair |
|---|---|
| Finite coefficients | Both kernels check the two complete inputs and outputs, all-key spectrum equality, the selected rates and the general polynomial energy cancellation. |
| Synthesis and projection | Lean synthesizes the signed complex polynomial, extracts every component at every integer key with normalized integrals, and compares the full calculated acceleration with the real spatial RHS on the periodic cover. |
| Actual initial derivative | Lean derives the right time derivatives of a triangular history from the y and z momentum equations at zero, the initial data, and differentiable periodic pressure slices. It computes the normalized integrals of the physical RHS, squared velocity, squared gradient and u·RHS. The paper argument constructs this history and identifies it with the smooth IVP by uniqueness. |
| Evolution over an interval | The heat/passive-scalar estimates give global smoothness of this control on paper. The kernel libraries do not enclose a positive-time evolution. |
| A concentrating succession | Open. There is no concentration stage in the control family. |

In the third row, the polynomial interpretation provides the spatial Fourier coefficient of ∂ₜu at zero. To identify it with the right derivative of the time-dependent Fourier reading, use smoothness on the compact torus. The difference quotient converges uniformly to ∂ₜu there by the fundamental theorem of calculus and joint continuity. Multiplication by a unit-modulus character and normalized integration preserve that limit. The same argument applies to |u|²/2, and ordinary differentiation gives c ċ/2 for c²/4. This short time-differentiation step and the smooth IVP existence and uniqueness used here are paper arguments. [Kernel statements](../CLAIMS.md) · [Pressure and regularity review](review.md)

## First quantitative interval obligation

For a future machine, provide a physical time T>0 and a bound strong enough to keep its selected stage conditions true for the actual solution on [0,T]. For example, the tangent trial v(t)=u₀+tA, A=N₁(u₀), has v(0)=u₀. Write B(f,g)=P((f·∇)g). Its exact unforced residual is

    R(t) = t[−ΔA+B(u₀,A)+B(A,u₀)] + t² B(A,A).

In any chosen Sobolev norm, the triangle inequality bounds the residual by |t| times the norm of the bracket plus t² times ‖B(A,A)‖. For polynomial data all coefficients in these two constants are finite convolutions. To obtain an enclosure one must evaluate bounds in the chosen norm, prove the nonlinear stability estimate, and show the error is smaller than the margin in the proposed observation over the stated time. The first episode needs only the instant t=0. No residual is inserted as a physical force.

## The three-shear interval

Both kernels check complete finite arrays, the all-frequency family identity, cyclic equivariance and the diagonal obstruction. Both also verify the residual sums, rational time budget and rational receiver implication. Lean checks an all-real-time Grönwall comparison from the squared-error differential inequality, the real heat multiplier bound, and the final receiver comparison. Rocq independently checks the transfer of the cubic budget to the receiver for arbitrary constructive real time and observed value. The existence of the smooth fixed point, termwise time differentiation, rotation persistence by smooth uniqueness, the bounds identifying the rational sums with physical norms, and the periodic energy identity for the actual error are proved on paper. Together these yield the explicit receiver interval for **one** unforced solution. A full kernel proof still needs a smooth mild solution in the weighted Fourier space and its identification with the projected PDE. The first missing step is the weighted Duhamel mapping and contraction theorem. Successive autonomous concentration remains open. [Detailed proof](three-shear-interval.md) · [Comparison of statements](../CLAIMS.md) · [What the endpoint carries](../experiments/three-shear/README.md)

## Continuation from a changed center

The new collision pairs compare a complete projected Fourier polynomial with spatial trigonometric derivatives. Their energy-ratio limits along the two actual IVPs additionally use smooth existence and differentiation through the finite low projection. The general two-stage example uses an $H^3$ relative estimate and a separate maximal-lifespan alternative. For a transverse heat shear, the solution and certificate can be evaluated directly. [Unforced examples](../AUTONOMOUS-CONTINUATION.md) · [Quantified bridge](continuation-estimate.md) · [Claim and assumption table](../CLAIMS.md#autonomous-continuation)


## From the same endpoint to a second ordered interaction

For $u(0)=(\cos 2z,\cos x,\cos y)$, the opening smooth construction supplies the actual $u(\tau)$ and its sharp joint record. Both kernels check an opposite-sign field in the coarse Sobolev ball, the complete constant-center residual and both orders of the selected interaction. Lean proves the full-lattice receiver bounds, transfers the weighted Fourier budget to $H^3$ and compares errors along strong Fourier trajectories. The physical proof uses local strong existence, its continuation alternative and overlap uniqueness. The gain through $\tau+\tau^3$ and the $H^3$ lifespan through $3\tau$ have different endpoints. [Joined argument](produced-mode-successor.md) · [Assumptions and declarations](../CLAIMS.md#the-produced-mode-enters-a-second-product)
