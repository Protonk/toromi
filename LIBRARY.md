# Build with Toromi

Toromi is a Lean library in the `formal` subdirectory. A Lake consumer fetches it directly from GitHub. The documented entry point for the lifetime results is `import Toromi.Lifetime`. The public declarations use the same Fourier fields, maximal flow and elapsed time as the paper.

## Start a separate project

The [standalone client](clients/lifetime/lean) contains a Lake package, a lockfile and a proof for a new oblique shear. Copy that directory to a location outside Toromi, enter it, and run the following with Git and Elan available.

```sh
lake update
lake build
```

The package pins Lean 4.33.1 and the Toromi Git revision. Lake resolves the recorded mathlib revision and its transitive requirements. The client uses ordinary Lean imports and can run from a fresh shell. Its final declaration computes the lifetime observable of the shear with wavevector (3,4,0) as exp(−1/50). [Source](clients/lifetime/lean/ObliqueShear.lean) · [Steps and package manifest](clients/lifetime/lean/README.md)

A second downstream package proves global existence from a finite measurement of a covered shear and a tail budget. At a different physical clock it uses the same library to disprove a free replacement of the reference by zero. Both projects contain their own manifests. [Measurement client and build instructions](clients/lifetime/release)

The [thread in Figure 1](https://protonk.github.io/toromi/) uses two circularly polarized waves. [Thread.lean](clients/lifetime/Thread.lean) uses the comparison theorem at every shutter time to compute the lifetime observable of the pictured flow. [Calculation and local build](experiments/lifetime/README.md#one-thread)

To use the general residual theorem in your own project, put the same Lean version in `lean-toolchain` and add a dependency to `lakefile.toml`.

```toml
[[require]]
name = "toromi"
git = "https://github.com/Protonk/toromi.git"
rev = "80ff3595386c07f5843c90a889949fb300b58d67"
subDir = "formal"
```

```lean
import Toromi.Lifetime

open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl

example (a b : State) :
    |observable a - observable b| ≤ 3 * minusOne (a.val - b.val) :=
  observable_lipschitz a b
```

An external proof may import individual modules to limit its build. The umbrella import `Toromi` supplies the repository's full public library.

For an attained clock with inverse-frequency mass below two, `global_of_strict_entry` proves global existence. `strict_entry_tail` also bounds the action on any later attained prefix. The finite endpoint estimate accepts a different lattice embedding constant through `finite_endpoint_of_negative_h1`. [Entry and action](formal/Toromi/LifetimeThreshold.lean) · [Euclidean lattice estimate](formal/Toromi/LifetimeEndpoint.lean)

The two worked comparisons are exported as `Certificate.centre_comparison` and `Certificate.second_comparison`. A client can also use `ballMinimum_shear_bound` at any nonnegative real radius. It returns both endpoints of the bound 0 ≤ m(R) ≤ exp(−R²). [Calibrations](formal/Toromi/LifetimeTaperComparison.lean) · [Shear and minimum](formal/Toromi/LifetimeShearMinimum.lean)

## Supply a reference

Represent the incoming velocity by `SuccessorProcedure.State`, which includes admissibility and H⁵ regularity. Supply a path of states, a nonnegative physical horizon, a Fourier defect, and a continuous nonnegative price. Prove H³ continuity of the path. At each clock strictly before the right endpoint supply the right derivative equation for every signed coefficient. For the price, bound the sum of inverse-length row norms on **every** finite set of keys. This includes keys absent from the reference.

Apply `Lifetime.observable_residual` to get the segment estimate. Apply `Lifetime.observable_enclosure` to eliminate the unknown terminal value, or insert an independently proved terminal bound. Use `Lifetime.Certificate.handoff` to connect different reference endpoints. The scalar data passed between segments include the multiplier and price, and the theorem names both adjacent endpoint observables. [Complete typed consumer](clients/lifetime/LifetimeReview.lean) · [Three-shear reference](formal/Toromi/LifetimeCertificatePath.lean) · [Its actual-flow conclusion](formal/Toromi/LifetimeCertificateActual.lean)

## Request a rational interval

A finite polynomial path uses signed Fourier keys and rational time coefficients. The reader repairs the raw rows by transverse projection and conjugate averaging. `TrialCode.readRat` samples the repaired field at a rational clock. `Table.multiplierEvaluator` and `Table.residualEvaluator` return rational intervals for the weight and the discounted full defect. Their `spec` theorems bound both the true value and the interval width. [Executable row example](clients/lifetime/TrialCodeReview.lean) · [Viscous shear example](clients/lifetime/EvaluatorSmoke.lean)

For an infinite input, supply a `Name a`. Its sample at n must approximate the same admissible H⁵ state in W₋₁ within 1/(n + 1). Given a positive rational width, `name.enclose` searches rational paths and returns a narrower interval containing G(a). `ballMinimumEvaluator R` gives an interval for the attained minimum on a closed ball of integer radius R. Its explicit finite grid grows rapidly. For a specific velocity, a well-chosen reference can be much cheaper than exhaustive search. [Input contract](formal/Toromi/LifetimeSearch.lean) · [Search proof](formal/Toromi/LifetimeSearchComplete.lean) · [Finite grid](formal/Toromi/LifetimeNetScale.lean)

## Replay levels

- **Lean.** From `formal`, run `lake build` to elaborate the library. The repository's public gate also runs the assumption audit over every Toromi module and replays its exports with `leanchecker`.
- **Rocq.** In the `rocq` directory, run `rocq makefile -f _CoqProject -o Makefile` and `make`, or use the public gate from the repository root. The lifetime library checks finite Fourier row tables and rational segment algebra. Its reviewer imports the library under the logical root `Toromi`. [Rocq modules](rocq/_CoqProject) · [External-facing finite client](clients/lifetime/LifetimeReview.v)
- **Exact arithmetic.** From the repository root, run `python3 -B clients/lifetime/replay.py` and `python3 -B clients/lifetime/independent.py`. The general Python evaluator encloses finite reference paths using rational arithmetic. For a new path, its mathematical certificate lives in Lean once the reference and prices have been supplied to the residual theorem. [Representations and examples](experiments/lifetime/README.md)
- **Full replay.** Install the pinned Lean, Rocq, Stdlib and OCaml versions listed in the [reproduction instructions](README.md#reproduce). Run `ulimit -Sn 16384` and then `LEAN_NUM_THREADS=2 ./scripts/check.sh`. The runner prints its evidence directory on startup. [Published public replay and downstream build logs](experiments/lifetime/report.md)
- **Paper.** Install Pandoc, XeLaTeX, DejaVu Sans Mono and Poppler (for `pdffonts`). Run `paper/build-lifetime.sh` from the repository root to rebuild the US Letter reading copy. If TeX cannot find the four DejaVu Sans Mono faces, set `DEJAVU_FONT_DIR` to their directory. Run `python3 scripts/paper_lock.py` to compare the manuscript, PDF, checked clients and their transitive Lean sources with the publication manifest. The public gate verifies the manifest, checks the clients and asks Lean to print the type of every declaration named in the appendix. The published PDF was rebuilt byte for byte with Pandoc 3.12.1, XeTeX 0.999998 (TeX Live 2026) and Poppler 26.10.0. The script accepts other versions. [Paper source](paper/lifetime-observable.rst)

Original software and formal proofs are available under the [MIT License](LICENSE). Original paper text and figures are available under [CC BY 4.0](paper/LICENSE.md).
