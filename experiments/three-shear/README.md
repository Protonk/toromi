# Three shears in physical time

Run `python3 experiments/three-shear/reproduce.py` for an independent rational reconstruction and `./scripts/check.sh` for both proof clients. To present another complete candidate use `./scripts/check.sh --shear-certificate PATH`. [Mathematical note](../../notes/a-mode-pressure-will-not-let-through.md) · [Ledger](../../CLAIMS.md)

## Reading the certificate

`toromi.three-shear.v1` uses the founding format for a signed Fourier row, `[[kx,ky,kz],[vx.re,vx.im],[vy.re,vy.im],[vz.re,vz.im]]`. Integers label keys, reduced rational strings label scalars. Each sparse table lists every nonzero key exactly once in increasing lexicographic order. All other keys have value zero. A vector-valued observation uses the final three entries of a row. The receiver takes the real third component at the **positive** key.

The two data blocks give the six input rows and complete first and second derivatives at viscosity one. The raw ordered witnesses correspond to $(J_1,a)$ and $(a,J_1)$. `derivative`, `quadratic` and `cosine_quadratic` respectively read the complex second time derivative, the complex coefficient multiplying $t^2$, and the real cosine amplitude multiplying $t^2$. The five residual tables are ordered by the power of physical time. The gradient and residual sums are the absolute coordinate bounds defined in the interval proof. The final two scalars give the cubic error factor and the claimed quadratic receiver floor. Both clients check that multiplying the cubic factor by τ spends at most the difference between the polynomial reading and that floor. The prover translator emits literals, and the fixed clients independently recompute the complete tables and inequalities. [Certificate](interval.json) · [Lean client](../../clients/three-shear/ShearReview.lean) · [Rocq client](../../clients/three-shear/ShearReview.v)

## Intervention ledger

| Event | What supplies it |
|---|---|
| Phase, location, polarization, three frequencies and amplitudes at time zero | Specified once in each initial velocity. The control and the doubled case are two IVPs. |
| First and second derivatives, modes outside the axial support | Viscosity and every ordered advection product of the preceding state. Pressure uses the full Leray projection. |
| Quadratic truncation in physical time | A verifier constructs a reference path. Its initial mismatch is zero and its complete defect is enclosed. The actual equation evolves without forcing. |
| Selecting the key, reading its third component and stopping at τ | Observations and proof choices. Every other mode contributes to the reference and error estimates. |
| Resets, filtering of interactions, spatial cutoffs, injected modes, scale or time adjustments | None occur in the evolution. The fault fixtures alter a submitted certificate solely to challenge its checkers. |

## Endpoint record

The full continuing state is the smooth velocity $u(\tau)$ of the original IVP. At $\tau=1/32768$ the reference is $U(\tau)=a+\tau J_1+(\tau^2/2)J_2$ with its explicit mode tables. The normalized $L^2$ ball has radius at most $(1264/3)\tau^3$. The receiver lies in $[\tau^2/8-(1264/3)\tau^3,\tau^2/8+(1264/3)\tau^3]$, in particular it is at least $1/17179869184$. The weighted Fourier norm of the actual state is at most 16, and the same solution exists through $2\tau$. The $L^2$ enclosure describes aggregate error, including the Fourier tail.

Does this output meet a next-stage input condition without deleting modes, resetting phases, changing background, or supplying a force? For the exact input template of three axial shears the answer is **no**. Every such sum has zero coefficient at $(1,1,2)$, whereas this state has a strictly positive reading there. For a receiver that tolerates the background, the joint endpoint also supplies the full $K$ vector within the same $L^2$ radius and the derived $\dot H^3$ radius $108443/1610612736$. The support conversion, signed first reading and physical time travel together. This record now authorizes an ordered interaction at $(1,2,2)$ through $\tau+\tau^3$. [Second episode](../../notes/produced-mode-successor.md) · [Kernel conversion](../../formal/Toromi/EndpointConversion.lean) · [Original stability and lifespan](../../notes/three-shear-interval.md)

Lean derives the opening weighted and $L^2$ bounds for the solution from these six signed rows. Restarting from its actual value at $\tau$ reproduces the full original velocity at every paid time through $3\tau$. At elapsed time $s\le 2\tau$ the distance to the same reference is bounded by $(1264/3)\tau^3+11s$ in $L^2$ and by $108443/1610612736+512s$ in $\dot H^3$. The outgoing exponential sum is at most 32. [Opening comparison](../../formal/Toromi/OpeningError.lean) · [Exponential bound and handoff](../../formal/Toromi/DoubledShear.lean)
