# Reproducing the signed receiver

From the Toromi checkout, reproduce the tables and then run the two kernels.

```sh
git switch three-shear-interval
python3 experiments/phase-pair/reproduce.py
python3 experiments/three-shear/reproduce.py
./scripts/check.sh
```

For a fresh build run the following from that same checkout. The new directory has no Landfall neighbor. All Toromi proofs and clients are built locally. An empty Lake dependency cache requires network access to the pinned upstream repositories and mathlib artifacts.

```sh
audit_dir=$(mktemp -d)
git clone --no-local --branch three-shear-interval . "$audit_dir/toromi"
(cd "$audit_dir/toromi" && ./scripts/check.sh)
```

## Editions and inputs

| Item | Verified revision or SHA-256 |
|---|---|
| Founding Toromi revision and phase-pair control | `3158242c5e55af47094ea9b7a790a38aa3db7583` |
| Three-shear proof and certificate revision | `18eded6338174d0ae2b199193d5bfca3865905c6` |
| Frozen Landfall source edition | `0ae637a90ae33828bc557e74b4085e2343cd1427` |
| Lean 4.33.1 compiler revision | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib and all eight transitive packages | `0df444a360eaa60ab8c11dca51a86af692955474` for mathlib. SHA-256 of the complete Lake manifest is `420c22845faa43fd76b0c29834afbdb9cf19ec8885ff4b48572f80b1b932366c`. |
| Rocq core, Stdlib, OCaml | 9.3.0, 9.2.0, 5.5.2. SHA-256 of the pin is `609250f8aacca1478b5c2bc14faddd6f9fc60555669d93c3a429112944800a78`. |
| Phase-pair certificate | `4d3ddcba01e2bdf05ad924d9c6b3dd5667c64b4774c9e3f6b43e799732615036` |
| Three-shear certificate, 526 signed nonzero rows | `b4502503b7328a20881e95838bc8ed5b9a3ec91791c44b4a1ae611d274e9e883` |
| Three-shear corruption instructions | `0a78d7bd39640baf90c1652efb891d692a01d5ae0c689b70788157a5585f8175` |

The interval trials used two independent checkout builds without Landfall. The first acquired the pinned upstream repositories and proof artifacts in an empty dependency directory. For the final branch replay, a fresh clone received private copy-on-write copies of only those nine third-party package directories. It compiled every Toromi module, translated the certificate afresh and ran the public checker. Both reproduction commands above work from a fresh clone with the published pins.

The working platform used arm64 macOS and Python 3.9.6. The public script verifies every dependency checkout against its manifest revision. Only literal encodings cross from Python into the provers. Each positive client derives its verdict independently. [Dependency revisions](../formal/lake-manifest.json) · [Founding audit and source history](verification.md) · [Landfall lock](../sources/landfall.lock.json)

## Proof and assumption reports

| Source revision | Lean declarations scanned | Named Lean axiom reports | Closed Rocq reports |
|---|---:|---:|---:|
| Founding phase pair | 552 in 11 modules | 51 | 41 |
| Three-shear proof and both positive clients | 770 in 18 modules | 97 | 84 |

The founding verification ran in a clean checkout at the revision above. The phase-pair clients passed and both rejected all four corrupted inputs. The triangular regularity argument and the distinction between full state and spectrum remain part of that control. [Baseline declarations](../CLAIMS.md) · [Original independent review](review.md)

Lean scans all declarations from every imported Toromi source module, including the data and positive clients. It permits only `propext`, `Classical.choice` and `Quot.sound`. The complete-jet and residual equalities, all-frequency formula, diagonal theorem, and real scalar comparison report exactly those three dependencies. The checks use ordinary proof terms and kernel reduction. The installed `leanchecker` replays the exports. [Lean assumption inventory](../formal/Audit.lean)

The named Rocq theorems report **Closed under the global context**. The `rocq check -silent -o` replay reports predicative Set, disabled rewrite rules, and empty lists for axioms, type-in-type, unsafe fixpoints and assumed positivity. The inherited inductives reported for indices not mattering are `Corelib.Init.Datatypes.eq_true`, `Stdlib.btauto.Algebra.null`, `Stdlib.Logic.EqdepFacts.eq_dep` and `Corelib.Init.Logic.eq`. This includes the constructive-real receiver transfer. [Rocq assumption inventory](../rocq/Audit.v)

Each run prints its report directory. The files `lean-assumptions.txt` and `rocq-assumptions.txt` give theorem types and transitive dependencies. `lean-replay.txt` names the modules replayed, `rocq-replay.txt` gives the kernel context, and the per-mutation logs contain the refusal proofs, replay results and failed positive goals. A successful run writes `PASS` only after the last challenge.

| New challenge, applied to a syntactically valid candidate | Mathematical reason for rejection |
|---|---|
| Omit outer pressure projection | The resulting full second derivative disagrees with the projected derivative at the mixed key. |
| Drop B(input,J₁) | The remaining ordered term supplies only half the mixed raw vector. |
| Use J₂ as the coefficient of t² | Extraction from J₂/2 gives a different complex coefficient. |
| Delete the ±(3,2,2) residual pair | The full quartic residual has a nonzero coefficient at each deleted key, outside the reference support. |
| Raise r to 32768 and increase its cubic error factor consistently | This remains a valid residual upper bound. Its error budget exceeds the receiver margin. Removing the entire mixed conjugate pair at the endpoint fits even the enlarged real, solenoidal error ball and leaves receiver zero. |

For each mutation the kernels prove a failed arithmetic obligation and then compile the original positive clients on the same mutated data. The check requires the resulting mathematical rejection in both provers. Hashes identify the evidence across checkouts. [Fault descriptions](../experiments/three-shear/corruptions.json) · [Independent coefficient and enclosure audit](three-shear-review.md)

The PDE fixed-point construction, passage from the mild solution to smooth momentum and pressure, and the PDE energy inequality are paper arguments. The real scalar implication and the complete finite arrays have separate prover statements. [Exact hypotheses and coverage](../CLAIMS.md) · [Interval proof](three-shear-interval.md)
