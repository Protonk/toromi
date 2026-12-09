# Toromi

Toromi studies the unforced three-dimensional incompressible Navier–Stokes equations. We start on the flat torus of side 2π, at viscosity one, with a smooth, real, divergence-free, mean-zero velocity. Can one such datum give a smooth solution that loses regularity in finite time? The whole-space construction question has its own hypotheses. [Open questions](OPEN-QUESTIONS.md) · [Conventions and equation](spec/conventions.md) · [Research plan](PLAN.md)

> A finite machine may reveal an obstruction, certify an interaction, or supply part of a construction. It becomes a Navier–Stokes result only through a proved connection to the unforced equation.

## Try the first episode

Write down (0, 8 cos x, sin y + cos(x+y)). Change the sign of sin y. Every Fourier wavevector keeps its energy. Predict whether energy in the vertical cos(x+y) term initially rises or falls. The two initial rates have opposite signs.

| Initial sin y amplitude | E | Dissipation | cos(x+y) amplitude rate | Its energy rate | sin(2x+y) amplitude rate |
|---:|---:|---:|---:|---:|---:|
| −1 | 33/2 | 67/2 | 2 | 1 | 4 |
| +1 | 33/2 | 67/2 | −6 | −3 | 4 |

The full initial energy spectrum does not determine the initial energy transfer into this selected mode. Diffusion costs that component one energy unit per unit time. Advection supplies +2 or −2. The total energy rate is −67/2 in both fields. A single sign bit answers the selected query on this two-element family. Both data evolve smoothly for all positive time by a heat and passive-scalar argument. This is a permanent negative control for proposed singularity criteria. [Hand calculation](notes/problem.md) · [Certificate and intervention ledger](experiments/phase-pair/README.md) · [Second review](notes/review.md)

## A Mode Pressure Will Not Let Through

Start instead with three cyclic shears. The equal-frequency velocity keeps every nonzero diagonal Fourier coefficient zero throughout its smooth lifespan. Doubling one frequency breaks that symmetry. For the unforced solution from (cos 2z, cos x, cos y), the initially absent real third-component reading at (1,1,2) is at least **t²/16 for 0 < t ≤ 1/32768**. Both kernels check the complete jets and quadratic residual. An explicit paper proof constructs the smooth solution and derives its energy inequality. Lean also checks the real scalar comparison from that inequality. [Opening example](notes/a-mode-pressure-will-not-let-through.md) · [Interval proof](notes/three-shear-interval.md) · [Actual endpoint](experiments/three-shear/README.md)

## Who can authorize another interval?

Two smooth unforced velocities agree on the entire energy spectrum and on all velocity frequencies of length at most one. Their low energies separate at positive times. A single $H^3$ certificate nevertheless gives both an existence interval. In a second experiment the verifier drops a harmonic from its approximation, pays its exact cost, and continues the same fluid through physical time $3/2048$. [Branch charter and calculations](AUTONOMOUS-CONTINUATION.md) · [Proof and constants](notes/continuation-estimate.md) · [Open questions](OPEN-QUESTIONS.md)

## A produced mode enters the next interaction

Follow the doubled three-shear solution to $\tau=1/32768$. Its new Fourier pair at $(1,1,2)$ now interacts with the background. At $(1,2,2)$ read the imaginary part of the second component minus the third. For every $0<s\le\tau^3$, this reading exceeds its inherited heat evolution by at least $s\tau^2/64$. Both orders of the product containing the first pair are counted. A fresh receiver can certify this from the joint endpoint record. The independent Sobolev estimate extends smooth existence to $3\tau$. [Second interaction and proof levels](notes/produced-mode-successor.md) · [Reproduction and audit](experiments/produced-mode/README.md)

## Reproduce

Use Python 3, Git, Lean 4.33.1 through Elan/Lake, Rocq core 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2. The first full run fetches the checked-in mathlib revision and its pinned dependencies into this checkout, then downloads the mathlib proof objects needed by the imports. A populated checkout can run offline.

```sh
python3 experiments/phase-pair/reproduce.py
python3 experiments/three-shear/reproduce.py
python3 experiments/continuation/reproduce.py
python3 experiments/produced-mode/reproduce.py --routes
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

The public check builds the importable libraries, compiles each episode in both provers, inspects assumptions, replays the exports, and challenges both checkers with fifteen corrupted certificates. It prints the report directory under `.build/`. Any failed step returns a nonzero status. [Continuation audit](notes/continuation-audit.md) · [Three-shear audit](notes/interval-audit.md) · [Founding verification](notes/verification.md) · [Public claims and hypotheses](CLAIMS.md)

The analytic bridge currently includes Lean proofs of Fourier synthesis, coefficient recovery by volume integration and the initial triangular momentum calculation. The global continuation of this triangular solution is a paper proof. The three-shear receiver has a quantitative interval. A third interaction would need a receiver condition that the newly enclosed state satisfies. [Analytic bridge](notes/analytic-bridge.md) · [Frozen sources](sources/README.md)
