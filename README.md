# Toromi

Toromi studies the unforced three-dimensional incompressible Navier–Stokes equations. We start on the flat torus of side 2π, at viscosity one, with a smooth, real, divergence-free, mean-zero velocity. Can one such datum give a smooth solution that loses regularity in finite time? The whole-space construction question has its own hypotheses. [Conventions and equation](spec/conventions.md) · [Research plan](PLAN.md)

> A finite machine may reveal an obstruction, certify an interaction, or supply part of a construction. It becomes a Navier–Stokes result only through a proved connection to the unforced equation.

## Try the first episode

Write down (0, 8 cos x, sin y + cos(x+y)). Change the sign of sin y. Every Fourier wavevector keeps its energy. Predict whether energy in the vertical cos(x+y) term initially rises or falls. The two initial rates have opposite signs.

| Initial sin y amplitude | E | Dissipation | cos(x+y) amplitude rate | Its energy rate | sin(2x+y) amplitude rate |
|---:|---:|---:|---:|---:|---:|
| −1 | 33/2 | 67/2 | 2 | 1 | 4 |
| +1 | 33/2 | 67/2 | −6 | −3 | 4 |

The full initial energy spectrum does not determine the initial energy transfer into this selected mode. Diffusion costs that component one energy unit per unit time. Advection supplies +2 or −2. The total energy rate is −67/2 in both fields. A single sign bit answers the selected query on this two-element family. Both data evolve smoothly for all positive time by a heat and passive-scalar argument. This is a permanent negative control for proposed singularity criteria. [Hand calculation](notes/problem.md) · [Certificate and intervention ledger](experiments/phase-pair/README.md) · [Second review](notes/review.md)

## Reproduce

Use Python 3, Git, Lean 4.33.1 through Elan/Lake, Rocq core 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2. The first full run fetches the checked-in mathlib revision and its pinned dependencies into this checkout, then downloads the mathlib proof objects needed by the imports. A populated checkout can run offline.

```sh
python3 experiments/phase-pair/reproduce.py
./scripts/check.sh
```

The public check builds the importable libraries, compiles the two clients against the literal inputs, inspects assumptions, replays the exports, and challenges both checkers with four corrupted certificates. It prints the report directory under `.build/`. Any failed step returns a nonzero status. [Verification and assumptions](notes/verification.md) · [Public claims and hypotheses](CLAIMS.md)

The analytic bridge currently includes Lean proofs of Fourier synthesis, coefficient recovery by volume integration and the initial triangular momentum calculation. The global continuation of this triangular solution is a paper proof. A construction for concentration still needs a quantitative interval estimate and compatible successive stages of one unforced solution. [Analytic bridge](notes/analytic-bridge.md) · [Frozen sources](sources/README.md)
