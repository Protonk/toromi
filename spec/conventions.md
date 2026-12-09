# The unforced periodic problem

Space is the flat torus T³ = (ℝ/2πℤ)³. Time is physical time, ν = 1 in the episode and the force is identically zero. Initial velocity is smooth, real, solenoidal and mean-zero. Pressure is periodic and may be fixed to have zero spatial mean. The equations are

    ∂ₜu + (u·∇)u = −∇p + νΔu,       div u = 0.

Use ⟨g⟩ = (2π)⁻³ ∫_[0,2π]³ g dx, û(k) = ⟨u exp(−ik·x)⟩ and u(x) = ∑ₖ û(k) exp(ik·x), k ∈ ℤ³. A finite list represents a trigonometric polynomial. Unlisted coefficients are zero. Reality means û(−k) = conj(û(k)), solenoidality means k·û(k) = 0, and zero mean means û(0) = 0.

Differentiation in xⱼ multiplies by ikⱼ. The advective product uses the complex **bilinear** dot. For k ≠ 0 set Pₖv = v − k(k·v)/|k|² and set P₀v = v. At every k the unforced vector field is

    Nν(u)ₖ = −ν|k|² û(k) − i Pₖ ∑_{p+q=k} (û(p)·q) û(q).

The candidate output keys include the original keys and every ordered pair sum. Only exact zeros may be dropped in a full result. A Galerkin restriction is an explicit subsequent operation.

Energy at a single signed wavevector is ½ ∑ⱼ |ûⱼ(k)|², with |w|² = conj(w)w. E = ½⟨|u|²⟩ is the sum over all signed keys. Dissipation D = ⟨|∇u|²⟩ sums |k|² ∑ⱼ |ûⱼ(k)|². For real fields the ±k pair of a scalar cosine with amplitude c contributes c²/4. Its derivative is c ċ/2. A signed-k energy, a paired energy, and the derivative of a single real quadrature have different definitions. At positive k the cosine and sine amplitudes are 2 Re û(k) and −2 Im û(k).

The construction question asks for a single admissible periodic datum whose smooth evolution loses regularity at a finite time. The whole-space question requires its own data, decay and estimates.
