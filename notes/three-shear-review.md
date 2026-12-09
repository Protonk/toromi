# Independent review of the three shears

I used the Cartesian momentum equation for the mixed coefficient and a separate rational convolution for the whole polynomial. In the convolution I accumulated all ordered products at their output key before projecting. I computed all nine ordered products of the doubled-shear time coefficients a second way, projecting each summand before accumulation. The two orders agree coefficient by coefficient.

## What reaches the selected wavevector?

Let the initial velocity be (cos(ℓz), cos x, cos y) with ℓ = 1 or 2 and set K = (1,1,ℓ). The nonlinear part of the first derivative is

    (ℓ cos y sin(ℓz), cos(ℓz) sin x, cos x sin y).

Its divergence vanishes. The initial and first-derivative arrays both vanish at K. For the second derivative use Δa − P[(u₀·∇)a + (a·∇)u₀], with a the full first derivative. The Laplacian and all contributions from the linear part of a have zero coefficient at K. The remaining terms involving all three coordinates, before projection, are

    (2ℓ cos x sin y sin(ℓz), 2ℓ sin x cos y sin(ℓz), 2 sin x sin y cos(ℓz)).

At a positive frequency cos contributes 1/2 and sin contributes −i/2. Each of the two ordered terms supplies half the following raw vector. For ℓ = 2 its value is (−1/2,−1/2,−1/4). Dotting with K gives −3/2 and |K|² = 6. Subtracting K times −1/4 gives (−1/4,−1/4,1/4) in the actual **second time derivative**. The coefficient b of t² is half of this. The receiver reads Re û_z(K), so the polynomial reading is t²/8. Doubling this reading would measure a cosine amplitude.

I also tried reversing the sign in the entire nonlinear vector field. The mixed term at K contains two nested advections, so changing both signs leaves the selected second derivative unchanged. The first jet exposes this error. At (0,1,2) it has horizontal coefficient −i/2 from 2 cos y sin(2z). The complete jet check and the phase-pair control retain this distinction. Conjugating the advecting coefficient in the outer bilinear term would instead reverse its purely imaginary first-jet input and cancel the two mixed contributions.

For ℓ = 1 the raw vector (−1/4,−1/4,−1/4) is parallel to K. Smooth uniqueness gives a stronger control: rotating all three axes and velocity components cyclically preserves these data and the equation. Its solution has a cyclically fixed coefficient at (1,1,1). Transversality forces the three equal components to vanish. This argument applies on every smooth interval for those data.

## Full support and residual

I obtained b = [Δa + B(u₀,a) + B(a,u₀)]/2, where B is negative projected advection. For v = u₀ + ta + t²b, the residual is ∂ₜv − Δv − B(v,v). Its first two coefficients vanish. Coefficients 2 through 4 are respectively −Δb − B(a,a) − B(u₀,b) − B(b,u₀), −B(a,b) − B(b,a), and −B(b,b). I checked conjugate symmetry, transverse coefficients and zero mean in all eight arrays, counting the two zero residuals.

| ℓ | Signed support counts for u₀, a, b | Signed support counts for residual degrees 0–4 |
|---|---|---|
| 1 | 6, 18, 30 | 0, 0, 66, 126, 150 |
| 2 | 6, 18, 38 | 0, 0, 74, 134, 202 |

I compared every signed coefficient of both input/first-/second-derivative triples and of the five doubled-shear residual layers with `experiments/three-shear/interval.json`, 526 nonzero rows in total. I separately compared the ordered raw terms, full second derivative, quadratic and cosine claims, and all rational constants. Comparing the parsed certificate with commit `638f0f8` reproduced every earlier field and all 526 rows. The only additions are `cubic_error_factor = 1264/3` and `receiver_lower_factor = 1/16`. The updated file has SHA-256 `b4502503b7328a20881e95838bc8ed5b9a3ec91791c44b4a1ae611d274e9e883`. The ℓ = 1 residual counts in the table are additional reviewer computations.

For ℓ = 2 the sums of |k|₁ times the componentwise absolute real and imaginary parts of the velocity coefficients are 4, 21 and 163/2. Thus G = 107 bounds ‖∇v‖∞ in operator norm for 0 ≤ t ≤ 1. The unweighted sums of the residual coefficients in degrees 2 through 4 are 4171/18, 73149551/406980 and 5613937831/25520040. Their sum is 30438321217/48204520 < 632. The triangle inequality bounds the normalized spatial L² residual by 632t² throughout that interval. These sums include both signed partners and modes outside the initial support. For example the degree-four residual at (3,2,2) is i(−1/1088,5/1088,−7/2176). Deleting both partners preserves conjugate symmetry while falsifying the residual.

I checked the negative fixtures against the statements of the two positive clients. Omitting the last pressure projection or one ordered product changes the certified second derivative. Using the second derivative as the quadratic coefficient doubles the receiver. Deleting the displayed residual pair breaks full-array equality. Weakening the valid residual majorant tests the proof's ability to separate the signed signal from its error. The regression script submits each modified input to the same Lean and Rocq clients that accept the original certificate.

## Existence and error

For local existence I checked A = Σₖ 2^|k|₁ |û(k)|₂, where the Euclidean magnitude is taken on ℂ³. The three conjugate pairs contribute 4+2+2=8 for ℓ = 2. Orthogonal Leray projection has operator norm at most one in this vector norm. In the heat-evolved bilinear term one may replace q by k=p+q when contracting with the transverse advecting coefficient. The weight is submultiplicative and the multiplier |k|₂exp(−s|k|₂²) is at most 1/√s. Integration gives bilinear norm at most 2√T in C([0,T],A). With T = 1/16384 the radius-16 ball maps to radius at most 8+16²/64 = 12 and the Lipschitz constant is at most 32/64 = 1/2. Lean checks the heat multiplier and these numeric bounds in `Toromi.ShearStability.heat_multiplier` and `lifespan_budget`.

Reality, zero mean and transversality define a closed subspace preserved by this map. Strong continuity of the heat multiplier and domination by the integrable time kernel give continuity of its Duhamel term, including at zero. The positive exponential weight controls every unweighted spatial derivative by a bounded multiplier. Each Fourier coefficient satisfies the differential equation by its integral formula. Uniformly convergent derivative series then justify the physical equation and its time derivatives up to the initial instant. Periodic pressure is recovered, up to its constant, by the complementary projection. An L² difference estimate against the smooth solution gives uniqueness on common smooth intervals.

With w = u−v, integration against w on normalized Haar measure cancels pressure and transport by u. Diffusion contributes −‖∇w‖₂². The remaining terms are −⟨w,(w·∇)v⟩ and −⟨w,R⟩. For E = ‖w‖₂² this proves E′ ≤ 2GE + 2(632t²)√E. The separate existence step matters here. A small L² error alone supplies no smooth lifespan.

Morosi and Pizzocchero use d ≥ 2, n > d/2+1, ν ≥ 0, divergence-free mean-zero data in Hⁿ⁺² and continuous Hⁿ forcing on the torus. Their approximate velocity belongs to CₜHⁿ⁺² ∩ C¹ₜHⁿ. Their Proposition 4.5 bounds the error and ensures existence on a control interval given initial-error, residual and Sobolev growth bounds and a nonnegative scalar supersolution. Toromi derives its L² estimate directly and establishes smooth existence by the weighted contraction above. The paper serves as a comparison of methods. [Morosi and Pizzocchero, arXiv:1104.3832v1, §4](https://arxiv.org/pdf/1104.3832v1)

The Lean theorem `Toromi.ShearStability.cubic_error` starts with the squared-error differential inequality on the open interval, continuity through the endpoints and zero initial error. It differentiates exp(−Gt)√(E+ε²)−rt³/3, then lets ε decrease to zero. It gives ‖w(t)‖₂ ≤ exp(Gt)rt³/3 even when the error vanishes again. `coefficient_error_budget` and `receiver_lower` supply the numeric comparison and the transfer to the signed reading. I independently replayed `Toromi.ShearStability` with Lean 4.33.1. Its six public results report exactly `propext`, `Classical.choice` and `Quot.sound`. The derivation of the differential inequality for the fluid and the local existence argument are paper proofs.

## Receiver and handoff

At τ = 1/32768 the solution is interior to its certified existence interval. On 0 ≤ t ≤ τ, exp(107t) ≤ 2 follows from exp(−x) ≥ 1−x. Consequently the norm error divided by t² for positive t is at most 1264/(3·32768) = 79/6144 < 1/64. Cauchy–Schwarz for normalized Haar gives |Re ŵ_z(K)| ≤ ‖w‖₂. Thus the signed coefficient is at least t²/16 throughout the observation interval, with strict positivity at positive time. At zero the coefficient and the lower bound both vanish.

I compared the real scalar statements in `Toromi.ShearStability.receiver_from_cubic` and `Toromi.Receiver.receiver_real`. Both take arbitrary real time t in [0,τ] and an arbitrary signed observation y satisfying t²/8 − (1264/3)t³ ≤ y. Both conclude t²/16 ≤ y. The exact slack in the quadratic factor at τ is 1/8 − 79/6144 − 1/16 = 305/6144. Rocq's `Toromi.Client.ShearReview.real_receiver_from_certificate` instantiates the statement over its constructive Cauchy reals using the checked certificate fields. `Toromi.Receiver.positive_reading` gives 0 < y when 0 < t. I rebuilt the Rocq library dependencies and positive client in a temporary directory. All three Rocq declarations printed `Closed under the global context`, and `rocq check` replayed the compiled modules with zero axioms. The fluid energy estimate supplies the one-sided premise on paper.

I also tested how much weakening would erase positivity even from the full L² ball. For real solenoidal fields the exact norm of this receiver is 1/√6. The conjugate pair contributes twice the squared magnitude of one Fourier coefficient, and |P_K e_z|₂ = 1/√3. The least perturbation cancelling the reading at τ has norm √6·τ²/8. Indeed one can delete the pair with values (−1,−1,1)τ²/8 at ±K. In the weakened fixture r = 32768 gives rτ/3 = 1/3 > √6/8. Even the ball in the real mean-zero solenoidal subspace then contains a zero-reading field. This test concerns the information supplied by the enlarged enclosure of the same unforced flow.

The endpoint bound τ²/16 is 2⁻³⁴ in the signed Fourier coefficient. The rational upper bound (1264/3)τ³ on the norm error is 79/(3·2⁴¹).

The doubled-shear data have period π in z. Translation symmetry persists by uniqueness, so their z frequencies stay even while the mixed output uses all three axes.

The handoff consists of the same smooth velocity u(τ) lying in the proved L² ball about v(τ) and satisfying this signed inequality. Replacing u(τ) by the polynomial center would require a stability argument for a second initial state. The enclosure controls all modes together. To obtain another stage one still needs an actual evolution from this endpoint and a quantitative test of the successor's phase, polarization, location, amplitude, scale and timing. No such repeated concentration follows from a positive reading at one frequency.
