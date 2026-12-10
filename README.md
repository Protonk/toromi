# Toromi

Toromi studies the unforced three-dimensional incompressible Navier–Stokes equations. We start on the flat torus of side 2π, at viscosity one, with a smooth, real, divergence-free, mean-zero velocity. Can one such datum give a smooth solution that loses regularity in finite time? The whole-space construction question has its own hypotheses. [Open questions](OPEN-QUESTIONS.md) · [Conventions and equation](spec/conventions.md) · [Research plan](PLAN.md)

The working paper follows two signed Fourier readings on the same unforced solution. At $(2,2,2)$, the cubic velocity coefficient vanishes while its nonlinear work certifies a positive velocity reading. At $(3,2,2)$, two fresh fields passing the first record give opposite rate signs. A scalar comparison selected by the new stress recovers its sign on the original flow. Two short worked examples connect the endpoint and restart claims. [Two signed Fourier observables in periodic Navier–Stokes (PDF)](paper/signed-fourier-observable.pdf) · [Editable source and typesetting command](paper/signed-fourier-observable.rst)

> A finite machine may reveal an obstruction, certify an interaction, or supply part of a construction. It becomes a Navier–Stokes result only through a proved connection to the unforced equation.

## Try the first episode

Write down (0, 8 cos x, sin y + cos(x+y)). Change the sign of sin y. Every Fourier wavevector keeps its energy. Predict whether energy in the vertical cos(x+y) term initially rises or falls. The two initial rates have opposite signs.

| Initial sin y amplitude | E | Dissipation | cos(x+y) amplitude rate | Its energy rate | sin(2x+y) amplitude rate |
|---:|---:|---:|---:|---:|---:|
| −1 | 33/2 | 67/2 | 2 | 1 | 4 |
| +1 | 33/2 | 67/2 | −6 | −3 | 4 |

The full initial energy spectrum does not determine the initial energy transfer into this selected mode. Diffusion costs that component one energy unit per unit time. Advection supplies +2 or −2. The total energy rate is −67/2 in both fields. A single sign bit answers the selected query on this two-element family. Both data evolve smoothly for all positive time by a heat and passive-scalar argument. This is a permanent negative control for proposed singularity criteria. [Hand calculation](notes/problem.md) · [Certificate and intervention ledger](experiments/phase-pair/README.md) · [Second review](notes/review.md)

## A Mode Pressure Will Not Let Through

Start instead with three cyclic shears. The equal-frequency velocity keeps every nonzero diagonal Fourier coefficient zero throughout its smooth lifespan. Doubling one frequency breaks that symmetry. For the unforced solution from (cos 2z, cos x, cos y), the initially absent real third-component reading at (1,1,2) is at least **t²/16 for 0 < t ≤ 1/32768**. Both kernels check the complete jets and quadratic residual. Lean now constructs the strong unforced solution, derives the opening energy inequality and checks this reading as a normalized Fourier integral. The original weighted-space existence proof remains available on paper. [Opening example](notes/a-mode-pressure-will-not-let-through.md) · [Interval proof](notes/three-shear-interval.md) · [Actual endpoint](experiments/three-shear/README.md)

## Who can authorize another interval?

Two smooth unforced velocities agree on the entire energy spectrum and on all velocity frequencies of length at most one. Their low energies separate at positive times. A single $H^3$ certificate nevertheless gives both an existence interval. In a second experiment the verifier drops a harmonic from its approximation, pays its exact cost, and continues the same fluid through physical time $3/2048$. [Branch charter and calculations](AUTONOMOUS-CONTINUATION.md) · [Proof and constants](notes/continuation-estimate.md) · [Open questions](OPEN-QUESTIONS.md)

## A produced mode enters the next interaction

Follow the doubled three-shear solution to $\tau=1/32768$. Its new Fourier pair at $(1,1,2)$ now interacts with the background. At $(1,2,2)$ read the imaginary part of the second component minus the third. For every $0<s\le\tau^3$, this reading exceeds its inherited heat evolution by at least $s\tau^2/64$. The two orders containing the first pair contribute at least $\tau^2/10$ to the instantaneous nonlinear rate. A fresh receiver can certify the gain from the joint record, although two admissible fields keep opposite absolute signs at the new key. Lean proves the gain on the original unforced solution and verifies its strong lifespan through $3\tau$. [Second interaction and proof levels](notes/produced-mode-successor.md) · [Reproduction and audit](experiments/produced-mode/README.md)

## A signed reading from the opening history

For the same velocity and the same reading at $(1,2,2)$, the opening history already gives $Q(u(t))\ge t^3/192$ for $0\le t\le\tau$. Its reference has zero reading at every one of these times. Testing the **equation** against $(0,-1,1)\sin(x+2y+2z)$ lets the signed reference nonlinearity and the existing error enclosure certify the sign. A fresh receiver who receives this baseline obtains a positive absolute reading on the second interval. Two states satisfying that record still give opposite complete nonlinear rates at $(2,2,2)$, even at elapsed time $d=\tau^3$. [Spatial estimate, comparison and counterexample](notes/signed-observable.md) · [Formal claims](CLAIMS.md#signed-work-on-the-original-opening-history)

The original history also certifies the vertical quadrature $-\operatorname{Im}\widehat u_z(1,2,2)$. Carrying this second signed value lets a receiver prove that all four ordered terms touching the produced pair contribute, in sum, at least $d/256$ to the third rate throughout the window. This packet leaves the competing input at $(2,1,2)$ uncertain. [Actual third-product contribution](notes/signed-observable.md#what-enters-the-third-product-on-the-original-flow)

## The complete third rate and a reusable interval

At $n=(2,2,2)$ read $P=\operatorname{Re}(\widehat u_y-\widehat u_z)$ and $S=P(B(u,u))$. On the original unforced solution, $S\ge t^3/32$ and $P\ge t^4/256$ through $T=\tau+\tau^3$. The reference velocity vanishes at $n$ throughout. The error enclosure leaves complete nonlinear work at least $r^3/32$ at every earlier time $r$. Integrating that work from the initial zero reading gives the velocity bound. A fresh receiver can reuse the same reference, error enclosure and signed band three times from $\tau/2$ through $T$. An attempted scale doubling loses the working partner at $(1,0,0)$ and costs more than $2/5$ in normalized $L^2$. [Analytical proof and independent review](notes/cubic-observable.md) · [Certificate and replay](experiments/cubic-continuation/README.md) · [What remains open](OPEN-QUESTIONS.md)

## The next reading at $(3,2,2)$

Write $Y=\operatorname{Im}(\hat u_z-\hat u_y)$ at $m=(3,2,2)$ and $F=Y(B(u,u))$. Through the same $T$, the original shear satisfies $F(u(t))\ge t^4/20$ and $Y(u(t))\ge t^5/200$. Flipping just $\pm(2,2,2)$ in each snapshot gives $F(Ju(t))\le-t^4/1024$. The fresh rate bound requires a tighter incoming tube and a one-sided linear comparison. A fresh absolute velocity bound also needs the incoming velocity reading. [Two witnesses, physical tests and reproduction](experiments/next-observable/README.md) · [Formal claims](CLAIMS.md#the-next-sine-reading)

## The doubled shear is a global control

For the same datum $a=(\cos 2z,\cos x,\cos y)$, the strong solution exists for all positive time. Its half-period in $z$ reduces the lattice sum in a strain estimate enough to give $\|u(t)\|_{\dot H^1}^2\le 3e^{-t/100}$. Every admissible fresh $H^5$ state with summable exponential mass at most 128 and $L^2$ distance at most $391b^4$ from the cubic at a clock $0\le b\le T$ also generates a global solution. This includes the two states with opposite next-rate signs. The signed estimates above retain their stated time windows. [Global control and its two proofs](experiments/global-control/README.md) · [Independent checks](experiments/control-transfer-review.md)

## A sign and a shell amplitude answer different questions

Two new three-dimensional data start with identical energy spectra and an empty receiving shell $4\le |k|<8$. Reversing one input cosine reverses the signed output at $(4,2,2)$ by time $h=2^{-18}$. Both miss the preassigned target $2\|Q_4u(h)\|_2\ge 1/64$. In fact, every strong path starting with that shell empty and squared $L^2$ norm at most $3/2$ satisfies $2\|Q_4u(t)\|_2\le708h<1/64$ throughout the window. A separate estimate bounds how much any fixed finite set of low modes contributes directly to a distant shell. [Frozen design](experiments/collective-transfer/design.md) · [Full shell and signed work](experiments/collective-transfer/README.md) · [Control and transfer report](experiments/control-transfer-report.md)

## Reproduce

Use Python 3, Git, Lean 4.33.1 through Elan/Lake, Rocq core 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2. The first full run fetches the checked-in mathlib revision and its pinned dependencies into this checkout, then downloads the mathlib proof objects needed by the imports. A populated checkout can run offline.

```sh
python3 experiments/phase-pair/reproduce.py
python3 experiments/three-shear/reproduce.py
python3 experiments/continuation/reproduce.py
python3 experiments/produced-mode/reproduce.py --routes
python3 experiments/signed-observable/reproduce.py
python3 experiments/cubic-continuation/reproduce.py --routes
python3 experiments/next-observable/reproduce.py
python3 experiments/global-control/reproduce.py
python3 experiments/global-control/independent.py
python3 experiments/collective-transfer/reproduce.py
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

The public check builds the importable libraries, compiles the Lean and Rocq clients listed in the claim ledger, inspects assumptions, replays the exports, and challenges both checkers with nineteen standard corrupted certificates. A Lean client also checks the full-lattice, parity, low-mode and shell-threshold boundary examples. A separate external submission tests exact translation of a small signed rational and its rejection by both full-row clients. It prints the report directory under `.build/`. Any failed step returns a nonzero status. [Second-interaction audit](experiments/produced-mode/README.md#revisions-and-proof-reports) · [Continuation audit](notes/continuation-audit.md) · [Three-shear audit](notes/interval-audit.md) · [Founding verification](notes/verification.md) · [Public claims and hypotheses](CLAIMS.md)

The analytic bridge includes the local strong periodic IVP, Fourier synthesis and normalized extraction, and the pointwise momentum equation with recovered pressure. The first phase-pair control has a separate global heat and passive-scalar proof on paper. [Analytic bridge](notes/analytic-bridge.md) · [Frozen sources](sources/README.md)
