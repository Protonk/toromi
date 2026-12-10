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
| Evolution over an interval | The heat/passive-scalar estimates give global smoothness of this control on paper. The original phase-pair check concerns its initial instant. |
| A concentrating succession | Open. There is no concentration stage in the control family. |

In the third row, the polynomial interpretation provides the spatial Fourier coefficient of ∂ₜu at zero. To identify it with the right derivative of the time-dependent Fourier reading, use smoothness on the compact torus. The difference quotient converges uniformly to ∂ₜu there by the fundamental theorem of calculus and joint continuity. Multiplication by a unit-modulus character and normalized integration preserve that limit. The same argument applies to |u|²/2, and ordinary differentiation gives c ċ/2 for c²/4. This short time-differentiation step and the smooth IVP existence and uniqueness used here are paper arguments. [Kernel statements](../CLAIMS.md) · [Pressure and regularity review](review.md)

## First quantitative interval obligation

For a future machine, provide a physical time T>0 and a bound strong enough to keep its selected stage conditions true for the actual solution on [0,T]. For example, the tangent trial v(t)=u₀+tA, A=N₁(u₀), has v(0)=u₀. Write B(f,g)=P((f·∇)g). Its exact unforced residual is

    R(t) = t[−ΔA+B(u₀,A)+B(A,u₀)] + t² B(A,A).

In any chosen Sobolev norm, the triangle inequality bounds the residual by |t| times the norm of the bracket plus t² times ‖B(A,A)‖. For polynomial data all coefficients in these two constants are finite convolutions. To obtain an enclosure one must evaluate bounds in the chosen norm, prove the nonlinear stability estimate, and show the error is smaller than the margin in the proposed observation over the stated time. The first episode needs only the instant t=0. No residual is inserted as a physical force.

## The three-shear interval

Both kernels check complete finite arrays, the all-frequency family identity, cyclic equivariance and the diagonal obstruction. Both also verify the residual sums, rational time budget and rational receiver implication. Lean checks an all-real-time Grönwall comparison from the squared-error differential inequality, the real heat multiplier bound, and the final receiver comparison. Rocq independently checks the transfer of the cubic budget to the receiver for arbitrary constructive real time and observed value. The original quantitative solution proof uses the weighted mild map on paper. The joined branch constructs the partial strong IVP in Lean, proves the original weighted bound on its own prefixes, and obtains the cubic mismatch for the real-time quadratic polynomial. The equal-frequency symmetry argument still uses the separate physical rotation proof. Successive concentration remains open. [Detailed proof](three-shear-interval.md) · [Comparison of statements](../CLAIMS.md) · [What the endpoint carries](../experiments/three-shear/README.md)

## Continuation from a changed center

The new collision pairs compare a complete projected Fourier polynomial with spatial trigonometric derivatives. Their energy-ratio limits along the two actual IVPs additionally use smooth existence and differentiation through the finite low projection. The general two-stage example uses an $H^3$ relative estimate and a separate maximal-lifespan alternative. For a transverse heat shear, the solution and certificate can be evaluated directly. [Unforced examples](../AUTONOMOUS-CONTINUATION.md) · [Quantified bridge](continuation-estimate.md) · [Claim and assumption table](../CLAIMS.md#autonomous-continuation)


## From the same endpoint to a second ordered interaction

For $u(0)=(\cos 2z,\cos x,\cos y)$, both kernels check the coarse-ball counterexample, both orders of the selected interaction and all 202 constant-reference defect rows. Lean constructs the maximal partial IVP, proves the joint record at $\tau$, and recovers the real unforced spatial equation and the normalized integrals for its actual velocity. The physical gain through $\tau+\tau^3$ is unconditional in Lean. The sign reversal of the generated conjugate pair is a test on a copy of the instantaneous state. Its opposite nonlinear rate holds at every certified interaction time. A separate Sobolev argument extends the same strong solution through $3\tau$. The all-orders joint time-and-space smoothness upgrade is a paper step. [Joined theorem](../formal/Toromi/DoubledShear.lean) · [Comparison and proof levels](produced-mode-successor.md) · [Public claims](../CLAIMS.md#the-produced-mode-enters-a-second-product)

## A signed spatial observable from an established enclosure

Test the same solution against a real divergence-free Laplace eigenfunction. Periodic integration by parts gives a scalar forced heat equation for the reading, with the signed quadratic work of the actual velocity on its right. A reference and an upper bound on the spatial error price the discrepancy in that work. For the sine at $(1,2,2)$ this gives $Q(u(t))\ge t^3/192$ throughout the original opening interval. The full projected equation also supplies a second polarization at that frequency. Its ordered contribution to the proposed third rate at $(2,2,2)$ is positive on the same continuing solution. The cubic-history estimate below prices the complete rate. [Spatial formulation and bounds](signed-observable.md) · [Checked interval and enclosure interface](../formal/Toromi/NativeObservable.lean) · [Third-product partition](../formal/Toromi/ProducedPolarization.lean)

## Full work and a reusable absolute reading

The same existence interval supports a cubic reference with complete defect at most $782t^3$. Its four rows all vanish at $n=(2,2,2)$. Direct extraction only bounds the magnitude of the error there. Inserting the reference in the **equation** gives a signed cubic term $43t^3/216$ with an error of order $t^4$. Integration against the heat kernel gives $P(u)\ge t^4/256$. For a fresh state the shifted comparison starts with its received error and signed band. An analytic mass bound pays for existence through its prescribed step. The new approximation changes the description of the same opening solution. The original $3\tau$ existence result remains the separate lifespan statement. [Analytical argument and source normalization](cubic-observable.md) · [Actual IVP](../formal/Toromi/CubicFlow.lean) · [Uniform restart](../formal/Toromi/CubicHandoff.lean)
