# Toromi

Toromi is a paper and a proof library about the unforced three-dimensional Navier–Stokes equation on the periodic torus. The paper asks what a finite Fourier calculation can establish about the lifetime of a solution. The library lets another project check the answer, supply a different comparison field, or prove a theorem about its own initial data.

[Read the paper (PDF)](paper/lifetime-observable.pdf) · [Use the library](LIBRARY.md) · [One thread](https://protonk.github.io/toromi/)

## The paper

*A two-sided certificate for a Navier–Stokes lifetime observable* assigns each admissible initial velocity a number G between zero and one. It is positive exactly when the strong solution exists for all time. A finite reference path gives lower and upper bounds on G, even if the exact solution ends before the reference does. The paper also identifies the family of bounded rational trials that would witness finite-time breakdown.

Two calculations show how to use the estimate. For a heat shear, cutting the reference and replacing its remaining velocity by zero gives a wrong answer unless the join pays for the missing amplitude. For three interacting shears, the paper prices two comparisons on the same data. The exact shear gives the tighter interval in the first example. In the second, the polynomial reference certifies globality where the shear comparison allows zero. Section 7 uses global shears to show why a test for breakdown must keep the initial norm radius fixed. [Paper](paper/lifetime-observable.pdf) · [Editable manuscript](paper/lifetime-observable.rst) · [Claims and hypotheses](CLAIMS.md)

## The library

The Lean package exports the periodic strong flow, its Fourier equation, the lifetime comparison, and rational interval evaluators. A downstream theorem can start with any real, divergence-free, mean-zero H⁵ velocity. A separate Lake project uses the library to compute G = exp(−1/50) for a shear at frequency (3, 4, 0).

To build that example, copy its directory outside this checkout and run `lake update` and `lake build` there. The package pins Toromi and the toolchain. A second client turns a finite measurement and a bound on unseen frequencies into a global-existence certificate. Rocq clients check finite Fourier tables and rational certificate algebra. Python producers supply exact arithmetic examples. [Library guide](LIBRARY.md) · [Standalone Lean project](clients/lifetime/lean) · [Measurement client](clients/lifetime/release) · [Rocq client](clients/lifetime/LifetimeReview.v) · [Arithmetic examples](experiments/lifetime/README.md)

## Earlier results

- **What a sign can tell you.** On the flow from (cos 2z, cos x, cos y), a cubic approximation has zero velocity reading at (2, 2, 2). Its nonlinear work certifies a positive reading for the actual flow. At (3, 2, 2), two fields satisfying the same incoming record give opposite signs for the next rate. [Signed-observable paper (PDF)](paper/signed-fourier-observable.pdf) · [Cubic reference](experiments/cubic-continuation/README.md) · [Next reading](experiments/next-observable/README.md)
- **What energy misses.** Two initial fields have identical energy at every Fourier wavevector. Changing the sign of one sine term changes the energy rate of a selected mode from +1 to −3. Both fields evolve globally. [Phase-pair calculation](experiments/phase-pair/README.md)
- **What persists in time.** The doubled shear has a global strong solution. On two other data with equal energy spectra, the same short-time shell bound accommodates opposite signs of a selected output. [Global control](experiments/global-control/README.md) · [Shell experiment](experiments/collective-transfer/README.md)

The repository fixes viscosity at one and uses probability-normalized volume on the torus of side 2π. The claim ledger records the initial states, time domains, hypotheses and proof coverage. [Equation and conventions](spec/conventions.md) · [Claim ledger](CLAIMS.md) · [Research plan](PLAN.md) · [Open questions](OPEN-QUESTIONS.md)

## Reproduce

For the finite lifetime examples, run the following from the repository root with Python 3.

```sh
python3 -B clients/lifetime/replay.py
python3 -B clients/lifetime/independent.py
```

For the full replay, install Git, Lean 4.33.1 through Elan, Rocq core 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2, then run these commands from the root.

```sh
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

The check builds the libraries and their clients, audits assumptions, replays exports with both kernels, and exercises the nineteen standard corrupted certificates. It prints the directory containing its logs. Each experiment also has a smaller reproduction command. [Lifetime replay and external builds](experiments/lifetime/report.md) · [Replay levels and toolchains](LIBRARY.md#replay-levels) · [Earlier verification records](experiments/control-transfer-report.md)

Original code and proofs are available under the [MIT License](LICENSE). The original papers are available under [CC BY 4.0](paper/LICENSE.md).
