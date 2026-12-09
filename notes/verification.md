# Verification of the founding episode

The independent periodic libraries and the two literal-data clients passed on the original pins on December 9, 2026. A fresh temporary clone acquired all nine Lake dependency revisions and the required mathlib proof objects from their public sources, compiled Toromi and replayed the proofs with both kernels. The reproducer also agreed with every committed JSON row. The independent reviewer derived the coefficients in physical space and checked the regularity argument and the statement boundaries. [Second review](review.md)

| Tool or package | Verified edition |
|---|---|
| Lean | 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |
| mathlib | 0df444a360eaa60ab8c11dca51a86af692955474, eight pinned transitive packages |
| Rocq core | 9.3.0 |
| Rocq Stdlib | 9.2.0 |
| OCaml | 5.5.2 |
| Python on the review machine | 3.9.6, standard library |

Run `./scripts/check.sh` at the repository root. Elan selects Lean from the local toolchain file. The check uses the committed manifest and verifies the dependency revisions. The Rocq toolchain must be on PATH. With opam, the version tuple is `ocaml-base-compiler.5.5.2,rocq-core.9.3.0,rocq-stdlib.9.2.0`. The check recognizes the matching opam installation, the matching Homebrew stable resource, or a matching installed standard-library source tree. Build products and report directories belong to the current checkout. [Lake manifest](../formal/lake-manifest.json) · [Rocq manifest](../rocq/toolchain)

To repeat the local handoff in a fresh directory, run the following from a checkout of the revision you want to verify. Git copies only committed files.

```sh
target=$(mktemp -d)
git clone --no-local . "$target/toromi"
(cd "$target/toromi" && ./scripts/check.sh)
```

## Proof and assumption reports

Each successful run prints its unique report directory. The `PASS` file is written after the final negative test. Failed runs retain their diagnostics. The directory contains the following evidence.

| Report | What to inspect |
|---|---|
| versions.txt | Tool versions and the resolved commit for every Lake dependency |
| lean-build.txt and lean-replay.txt | Library build and named Toromi modules replayed by the installed leanchecker |
| lean-assumptions.txt | Public theorem types, their transitive axiom lists and the exhaustive audit counts for library and positive-client declarations |
| rocq-assumptions.txt | Public theorem types and their Print Assumptions reports |
| rocq-replay.txt | Whole dependency context for the replayed Rocq library and clients |
| arithmetic.txt | Independent rational table for the two signs |
| *-lean.txt and *-rocq.txt | The actual compilation error when the positive theorem is presented with a corrupted certificate |
| *-assumptions.txt and *-replay.txt for each mutation | Positive evidence for the theorem that minus fails and plus still passes |

The Lean policy allows only propositional extensionality (`propext`), quotient soundness (`Quot.sound`) and classical choice (`Classical.choice`). The finite decoder equivalence reports propext and Quot.sound. The full acceleration equality, certificate theorem, polynomial energy identity and normalized real-analysis statements report all three. Ordinary `decide +kernel` and generated proof terms are replayed under those dependencies. The policy rejects a compiler-evaluation axiom and every new physical or arithmetic axiom. The audit includes private implementation declarations of each imported Toromi module. Kernel replay uses their imported Lean environments. [Audit implementation](../formal/Audit.lean) · [Lean validation reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

Rocq's named theorems print **Closed under the global context**. Its kernel replay reports `Axioms: <none>`, predicative Set, rewrite rules disabled, and no constants relying on type-in-type, unsafe fixpoints or assumed positivity. The four reported inherited inductives relying on indices not mattering are Corelib.Init.Datatypes.eq_true, Stdlib.btauto.Algebra.null, Stdlib.Logic.EqdepFacts.eq_dep and Corelib.Init.Logic.eq. The check audits these separately. Some arithmetic proofs use `vm_compute` while elaborating equality witnesses. `rocq check` replays the objects with the default kernel checking flags. [Rocq audit](../rocq/Audit.v) · [Verification entry point](../scripts/check.sh)

## Negative controls

Every mutation changes only the minus certificate. Each kernel first proves that its acceptance boolean is false and the unmodified plus boolean is true, then rejects the original positive goal on those same inputs. A missing executable, failed build, unexpected error, failed replay or unexpected assumption fails the run.

| Correction demanded by the client | Deliberate mutation |
|---|---|
| Restore the original family member | Change the phase sign at both conjugate input keys |
| Use the negative advective term | Reverse the nonlinear part of the output, keeping the diffusive part |
| Return the complete vector field | Delete the ±(2,1,0) pair from the acceleration |
| Return the energy rate in the declared convention | Replace the minus answer 1 with −1 |

The triangular family tests singularity interpretations even when all arithmetic is correct. The additional pressure and imaginary-advector trials expose two arithmetic errors which this family alone could miss. [Corruption instructions](../experiments/phase-pair/corruptions.json) · [Claim comparison](../CLAIMS.md)
