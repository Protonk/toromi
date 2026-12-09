# The first calculation by hand

Put a = 8 cos x and b = σ sin y + cos(x+y). The three components are independent of z, and ∂ᵧa = 0. Thus div u = 0 and (u·∇)u = (0,0,a bᵧ) is itself solenoidal. The pressure solves Δp = 0 on the torus and has zero gradient. Every input term has zero average and is smooth.

At t = 0, aₜ = −8 cos x. For the vertical component, expand bₜ = Δb − a bᵧ by the product-to-sum formulas to get

    bₜ = (4−σ) sin y + (−2−4σ) cos(x+y)
         −4σ cos(x−y) + 4 sin(2x+y).

At each sign of (1,0,0), (0,1,0), (1,1,0) the individual energies are 8, 1/8, 1/8 respectively, and zero at every other key. Orthogonality gives E = (64+1+1)/4 = 33/2 and D = (64+1+2)/2 = 67/2. The cosine amplitudes initially equal one. Their derivatives are 2 and −6, so their energy derivatives are 1 and −3. Pairing the whole acceleration with u gives −67/2 for each sign. The coefficient of sin(2x+y) grows initially at 4 from zero, although its *energy* derivative at time zero is zero.

These are two distinct velocities. The full initial energy spectrum does not determine the initial energy transfer into this selected mode. On the stated pair the sign of the sin y amplitude determines the answer. The complete initial field still specifies the equation.

## Why this is a global smooth control

For smooth periodic a(x,0) and b(x,y,0) the triangular ansatz gives aₜ=νaₓₓ and bₜ+a bᵧ=νΔb. Pressure can be spatially constant. The heat flow bounds every derivative of a on [0,T] for arbitrary finite T. For b, differentiate the scalar equation up to order m, multiply by the same derivative, and integrate. The top transport term integrates to zero in y. In every commutator at least one x derivative falls on a, leaving at most m derivatives on b. Hence

    d/dt ‖b‖²_Hᵐ + 2ν ‖∇b‖²_Hᵐ ≤ Cₘ ‖a‖_Wᵐ,∞ ‖b‖²_Hᵐ.

For the box projection Π_M onto |k|∞≤M, solve ∂ₜb_M+Π_M(a∂ᵧb_M)=νΔb_M with b_M(0)=Π_M b₀. Π_M commutes with derivatives and is self-adjoint, so the same estimates hold uniformly in M. Measured in the original scalar equation, the residual is (I−Π_M)(a∂ᵧb_M). For each pair of nonnegative integers $r,s$, its $H^r$ norm is bounded by $(1+M^2)^{-s/2}\lVert a\,\partial_y b_M\rVert_{H^{r+s}}$, uniformly on $[0,T]$ by the higher-order bounds and smoothness of a. The initial tail satisfies the same estimate with b₀ in place of a∂ᵧb_M.

Grönwall, compactness using spare derivatives, and the scalar equation give a smooth solution on each finite interval. Scalar uniqueness makes these solutions compatible. Smooth Navier–Stokes uniqueness identifies the constructed velocity with the solution for these initial data. For the opening shear a(x,t)=8 exp(−t) cos x. The reviewer details the estimates, compactness and uniqueness steps of this paper argument. [Review](review.md)
