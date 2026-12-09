# Reproducing the autonomous-continuation branch

The proof and client revision is `4a0eb012a09b822c397eeda6dacb18db188fc7a0`, based on Toromi `main` at `8e55f70041c8e97f4d2c3aa5fee806dacaca0cc9`. From a Toromi checkout with the recorded toolchains installed, run the following.

```sh
git switch explore/autonomous-continuation
python3 experiments/continuation/reproduce.py
./scripts/check.sh
```

For an independent build use a new directory and check out the proof revision. Lake can fetch the dependencies listed in the committed manifest.

```sh
audit_dir=$(mktemp -d)
git clone --no-local . "$audit_dir/toromi"
git -C "$audit_dir/toromi" switch --detach 4a0eb012a09b822c397eeda6dacb18db188fc7a0
(cd "$audit_dir/toromi" && ./scripts/check.sh)
```

The clean-checkout test used a fresh local clone with no neighboring Landfall. On APFS it populated only `formal/.lake/packages` with private copy-on-write copies of the already pinned third-party packages and their caches. It rebuilt Toromi's own libraries and all reviewer clients in the clone. The checker verifies each dependency's Git revision and tracked tree. [Public entry point](../scripts/check.sh) · [Verification implementation](../scripts/check.py)

| Input | Edition or SHA-256 |
|---|---|
| Landfall methodological source | `0ae637a90ae33828bc557e74b4085e2343cd1427` |
| Lean | 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Complete Lake manifest | `420c22845faa43fd76b0c29834afbdb9cf19ec8885ff4b48572f80b1b932366c` |
| Rocq core, Stdlib, OCaml | 9.3.0, 9.2.0, 5.5.2 |
| Lean collision arrays and stretching witness | `5c8561671163e55055dbb4687d39956bd343170bfb21af70933e2351b3cbf836` |
| Rocq collision arrays and stretching witness | `63c2dbaae5218c9a28b7fa1ae220e41a2b0e73cfbf7f3dd2feb9ea45d3bcfda3` |
| Independent Fourier reproducer | `7bbb2d192f7aacdd3c4ed8bf283d979f5576f7f5502bf69a4e4a96e68488ee07` |
| Lean switch reviewer | `bb72ff6bee24a4f4f31bae28b7bae84413e8ba42034e26cd73379708d78e85f6` |
| Rocq switch reviewer | `942d348149c608a033e26b96b2d70012c1bcc814ac4a10bdcdd947eb19e6a8c5` |

The check prints a fresh report directory. In this edition the Lean inventory covers 1,068 declarations in 28 Toromi and reviewer modules. Its two abstract descent theorems use only `Classical.choice`. `Continuation.two_steps` and `Continuation.same_solution` have empty assumption lists. The named collision, Fourier, comparison, heat and clock results use `propext`, `Classical.choice` and `Quot.sound`. The list is checked transitively for every declaration. Evaluating the executable rational updater reports its second radius. The schedule also has an ordinary kernel proof. Rocq reports all 107 printed declarations closed under the global context. [Lean inventory](../formal/Audit.lean) · [Rocq inventory](../rocq/Audit.v)

The exported library and the three positive reviewer clients replayed with `leanchecker`. The independent `rocq check -silent -o` replay reported predicative Set, rewrite rules disabled, and empty lists for axioms, type-in-type, unsafe fixpoints and assumed positivity. Its inherited index-irrelevance entries are `Corelib.Init.Datatypes.eq_true`, `Stdlib.btauto.Algebra.null`, `Stdlib.Logic.EqdepFacts.eq_dep` and `Corelib.Init.Logic.eq`. The report files are `lean-assumptions.txt`, `rocq-assumptions.txt`, `lean-replay.txt`, `ContinueReview-lean-replay.txt` and `rocq-replay.txt`.

The fresh-checkout command exited zero and wrote `PASS` after both kernels rejected all nine inherited corruptions. The new switch reviewer separately proves rejection of the unpaid radius. The final proof and assumption logs from this run are available locally in `.build/reports-autonomous-4a0eb01/`. Running the public check creates another complete report directory.

The compact evidence for the obstruction is the signed three-wave pair in `Collision.input`, a full generated array for each sign, and the two energy limits. For the positive experiment the reviewers compute the $H^3$ charge from the removed harmonic. They accept $3/2$ and reject reuse of the incoming $1/2$. `HeatHandoff.unpaid_fails` gives a compatible actual solution outside that smaller ball. [Exact claims and hypotheses](../CLAIMS.md#autonomous-continuation) · [Proof of the unrestricted interval](continuation-estimate.md)
