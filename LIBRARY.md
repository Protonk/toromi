# Build with Toromi

Toromi is a Lean library in the `formal` subdirectory. A Lake consumer can fetch it directly from GitHub. The public declarations use the same Fourier fields, maximal flow and elapsed time as the paper.

## Start a separate project

The [standalone client](clients/lifetime/lean) contains a Lake package, a lockfile and a proof for a new oblique shear. Copy that directory to a location outside Toromi, enter it, and run the following with Git and Elan available.

```sh
lake update
lake build
```

The package pins Lean 4.33.1 and the Toromi Git revision. Lake resolves the recorded mathlib revision and its transitive requirements. The client uses ordinary Lean imports and can run from a fresh shell. Its final declaration computes the lifetime observable of the shear with wavevector (3,4,0) as exp(−1/50). [Source](clients/lifetime/lean/ObliqueShear.lean) · [Steps and package manifest](clients/lifetime/lean/README.md)

To use the general residual theorem in your own project, put the same Lean version in `lean-toolchain` and add a dependency to `lakefile.toml`.

```toml
[[require]]
name = "toromi"
git = "https://github.com/Protonk/toromi.git"
rev = "34023e75e4699ebec78bfbd413680d3f2af381f6"
subDir = "formal"
```

```lean
import Toromi.LifetimeComparisonEnclosure

open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl

example (a b : State) :
    |observable a - observable b| ≤ 3 * minusOne (a.val - b.val) :=
  observable_lipschitz a b
```

An external proof may import individual modules to limit its build. The umbrella import `Toromi` supplies the repository's full public library.

## Supply a reference

Represent the incoming velocity by `SuccessorProcedure.State`, which includes admissibility and H⁵ regularity. Supply a path of states, a nonnegative physical horizon, a Fourier defect, and a continuous nonnegative price. Prove H³ continuity of the path. At each clock strictly before the right endpoint supply the right derivative equation for every signed coefficient. For the price, bound the sum of inverse-length row norms on **every** finite set of keys. This includes keys absent from the reference.

Apply `Lifetime.observable_residual` to get the segment estimate. Apply `Lifetime.observable_enclosure` to eliminate the unknown terminal value, or insert an independently proved terminal bound. Use `Lifetime.Certificate.handoff` to connect different reference endpoints. The scalar data passed between segments include the multiplier and price, and the theorem names both adjacent endpoint observables. [Complete typed consumer](clients/lifetime/LifetimeReview.lean) · [Three-shear reference](formal/Toromi/LifetimeCertificatePath.lean) · [Its actual-flow conclusion](formal/Toromi/LifetimeCertificateActual.lean)

## Replay levels

- **Lean.** From `formal`, run `lake build` to elaborate the library. The repository's public gate also runs the assumption audit over every Toromi module and replays its exports with `leanchecker`.
- **Rocq.** In the `rocq` directory, run `rocq makefile -f _CoqProject -o Makefile` and `make`, or use the public gate from the repository root. The lifetime library checks finite Fourier row tables and rational segment algebra. Its reviewer imports the library under the logical root `Toromi`. [Rocq modules](rocq/_CoqProject) · [External-facing finite client](clients/lifetime/LifetimeReview.v)
- **Exact arithmetic.** From the repository root, run `python3 -B clients/lifetime/replay.py` and `python3 -B clients/lifetime/independent.py`. The general Python evaluator encloses finite reference paths using rational arithmetic. For a new path, its mathematical certificate lives in Lean once the reference and prices have been supplied to the residual theorem. [Representations and examples](experiments/lifetime/README.md)
- **Full replay.** Install the pinned Lean, Rocq, Stdlib and OCaml versions listed in the [reproduction instructions](README.md#reproduce). Run `ulimit -Sn 16384` and then `LEAN_NUM_THREADS=2 ./scripts/check.sh`. The runner prints its evidence directory on startup.
- **Paper.** With rst2pdf and matplotlib installed, run `paper/build-lifetime.sh` from any directory using its path. The original PDF embeds the fonts used for the body and display equations. [Paper source](paper/lifetime-observable.rst)

Original software and formal proofs are available under the [MIT License](LICENSE). Original paper text and figures are available under [CC BY 4.0](paper/LICENSE.md).
