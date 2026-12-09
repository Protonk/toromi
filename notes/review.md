# Second review of the phase pair

I derived the velocity derivative in physical coordinates before comparing the two coefficient implementations. I used the periodic pressure equation, the sine quadrature at the new mode, and a mode where the Leray projection is active to challenge the interpretation.

## Signs and normalization

The positive coefficient of sin θ is 1/(2i). At k = (1,1,0), the ordered pair with advector 4eᵧ and transported coefficient −iσe_z/2 contributes −2σe_z. Multiplying its real part by two gives −4σ in the cosine amplitude. Diffusion adds −2. At k = (2,1,0), the same advector transports e_z/2 and contributes −2i e_z. This gives +4 in sine amplitude, with zero initial energy rate there.

Physically, −8 cos x ∂ᵧb produces −4σ times each of cos(x+y) and cos(x−y), and +4 times each of sin(2x+y) and sin y. This accounts for the **second** new conjugate pair at ±(1,−1,0), in addition to ±(2,1,0). The horizontal derivative is −8 cos x. Every initial or generated signed mode in these formulas occurs in both full-output checks.

The ±(1,1,0) pair starts with energy 1/4. Its viscous energy rate is −1. Its nonlinear transfer is −2σ. Their sum gives the measured rates 1 and −3. At a single signed key these rates would be 1/2 and −3/2. Both reported rates concern the paired real cosine quadrature. At this instant the sine quadrature and all other components at that key vanish. The sum of the rates over the entire signed spectrum is −67/2.

## Pressure and real synthesis

Here (u·∇)u points vertically and has no z variation. Consequently every occupied output coefficient is already transverse. Replacing the Leray projection everywhere by the identity would pass the phase calculation. Independent tests of a general projector should include a longitudinal input and a mixed input. For example P_(1,1,0)(1,0,0) = (1/2,−1/2,0). The imaginary advector u_(0,1,0) = i eₓ with transported u_(1,0,0) = e_z gives +e_z before projection for that ordered pair. Conjugating the advector reverses this answer. Both `Toromi.Client.Review.projection_trial` in Rocq and `Toromi.Client.projection_trial` in Lean now exercise these two cases.

In Lean, `Toromi.Interpretation.input_synthesis` sums the six actual signed input coefficients as complex exponentials, in all three components. `Toromi.Interpretation.rhs_synthesis` sums the computed unforced output at every spatial point and identifies it with the spatial derivatives in `shear_laplacian` and `vertical_rhs`. In particular the convention for i and the synthesized choice of sine are tested independently of the scalar arithmetic checks.

The independent inverse check `Toromi.Interpretation.fourierCoeff_synth` recovers every signed coefficient by three integrals with the negative exponent and one factor 1/(2π) per coordinate. It includes duplicate list keys and unattained keys. In `Toromi.Interpretation.acceleration_amplitudes` the normalized integral of the vertical physical RHS gives −6 or 2 after cosine extraction, and 4 after sine extraction at the new wavevector. For a smooth solution, differentiation under the finite-volume integral identifies these instantaneous quantities with time derivatives of Fourier amplitudes. This last exchange of derivative and integral is on paper.

The normalized mean at wavevector zero also checks the energy totals directly. `Toromi.Interpretation.gradient_synthesis` identifies the two nonzero Fourier differentiated columns with the real spatial derivatives. `Toromi.Interpretation.physical_totals` integrates their squares, giving 65/2 from the x derivative and 1 from the y derivative. In the same theorem the kinetic energy is 33/2 and the inner product with the physical acceleration is −67/2.

The time-derivative result `Toromi.Interpretation.triangular_initial_acceleration` quantifies over time histories a(t,x), b(t,x,y) and pressure p(x,y,z) at time zero. It assumes the two momentum equations with their respective pressure derivatives and periodic differentiable pressure slices. Rolle's theorem eliminates each pressure derivative on a slice where the velocity and its time derivative have no dependence on that coordinate. The theorem proves right time derivatives on [0,∞) at zero. The global existence and smooth uniqueness arguments below supply the interpretation for the initial-value problem.

## The regularity control

For smooth periodic a₀,b₀ and ν > 0 take the periodic heat evolution of a₀. Each x derivative of a remains bounded on every finite interval by the heat kernel's L¹ mass one. For multi-indices α with |α| ≤ m, apply ∂ᵅ to the scalar equation. The leading transport term integrates to zero because a is independent of y. Its commutator terms have the form

    (∂ˣʲa) ∂ₓ^(α₁−j) ∂ᵧ^(α₂+1)b,   1 ≤ j ≤ α₁.

The b derivative in each term has order at most m. On the periodic square, integration by parts, Cauchy–Schwarz and summation give

    d/dt ‖b‖²_Hᵐ + 2ν ‖∇b‖²_Hᵐ
      ≤ Cₘ (∑_{j=1}^m ‖∂ₓʲa‖∞) ‖b‖²_Hᵐ.

For m = 0 the sum is empty. Projecting the scalar equation orthogonally onto Fourier boxes preserves the estimate, since the projection is self-adjoint and commutes with each derivative. The resulting linear finite systems exist on every finite interval. Grönwall gives uniform bounds in every Hᵐ, and the equation bounds the time derivatives in Hᵐ⁻² for m ≥ 2. Compact Sobolev embedding and Arzelà–Ascoli give a subsequence convergent in every finite Sobolev norm on each bounded time interval, taking two or more spare spatial derivatives. This gives a solution of the scalar equation. Its time derivatives of all orders follow from the equation. The L² identity applied to a difference gives uniqueness. The Fourier boxes in this proof are approximations with a convergence argument.

The resulting triple with constant pressure solves all three unforced equations. To test whether a different smooth solution could leave the triangular class, subtract the equations and test the difference w against itself. The remaining transport contribution is bounded by ‖∇u‖∞‖w‖²₂. Grönwall forces w = 0 on every common interval of smooth existence with the same initial data. This constructs a global smooth extension for the original smooth initial-value problem. This argument is on paper.

## Which record is observed?

The two arithmetic clients compare the actual sparse spectra and quantify over *every* integer key for equality of energy. In particular, rows outside the displayed support read zero. The printed sparse lists have the same order on this pair. The state is the full velocity. The sign promise restricts the set of states to two, and the retained sign determines the selected initial energy rate. At positive time, the location, phase and velocity must be obtained from the evolving field. An arbitrary number of later queries about one flow requires an evolution and estimates for that flow.

The JSON translator emits integer and reduced rational literals. I checked the order of its three tables and eight scalar claims against the constructors in both clients. Each hand-written acceptance predicate compares the signed input with the promised state, computes the spectrum and complete right-hand side from that input, then computes each claimed scalar. Changing a phase while retaining the observed spectrum, or deleting a conjugate pair while retaining a plausible selected rate, leaves these tests able to reject the candidate.

I independently replayed the two analytic modules with Lean 4.33.1's `leanchecker`. The reports for `fourierCoeff_synth`, `triangular_initial_acceleration`, `acceleration_amplitudes` and `physical_totals` each list exactly `propext`, `Classical.choice` and `Quot.sound`. The public replay command selects the Toromi module prefix, including the staged clients on its search path. For the two arithmetic implementations compare the types and assumptions in the separate reports. The Rocq client rechecks the rational claims. The continuous-space and time interpretations above use Lean and the stated paper arguments.

A quantitative bridge beyond this instant would have to bound the size of the time remainder for a specified interval, including its complementary Fourier tail. One continuing concentration construction would also have to keep the same initial-value problem through all stages and control their accumulation time. Global smoothness of this triangular control supplies a solution to compare with. The quantitative stage enclosure and the mechanism for transfer to smaller scales remain open.

## Pressure test for the successor experiment

For positive integer m,n,ℓ and the cyclic initial shear u = (cos(ℓz), cos(mx), cos(ny)), differentiate the unforced vector field once to obtain the second time derivative of velocity. At k = (m,n,ℓ) both u and its first derivative vanish. The mixed-frequency terms of the raw second time derivative are
2nℓ cos(mx) sin(ny) sin(ℓz), 2mℓ sin(mx) cos(ny) sin(ℓz), and 2mn sin(mx) sin(ny) cos(ℓz) in the three components. At the positive signed key the coefficient is −(nℓ,mℓ,mn)/4. Equal frequencies make this vector longitudinal and the entire mixed mode vanishes after projection. With m = n = 1 and ℓ = 2, the projected coefficient at (1,1,2) is (−1/4,−1/4,1/4). This hand calculation supplies a prediction and a cancellation control for the proposed next experiment. I independently tested the desk result with rational central differences of the quadratic vector field, using [N(u+v)−N(u−v)]/2 = DN(u)v at v=N(u). The full right-hand side gives zero for ℓ=1 and the displayed vector for ℓ=2. A kernel check of the second time derivative remains open.
