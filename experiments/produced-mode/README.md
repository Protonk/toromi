# Replaying the second interaction

Start at `e4936eb49c145be877f54c2bfd06bef914d35136`. Commit `c55f8a7` fixes the receiver, duration and margin. The public inputs use the same rational signed-row format as the prior interval. `center` is the old polynomial evaluated at the handoff, `residual` is the complete constant-path defect, and `ordered` contains the scalar readings for $(G,H),(H,G),(G,G),(H,H),(U,U)$ in order. Every absent signed key has coefficient zero. The two initial budgets refer to the actual incoming state and the published center. The clock and duration entries are in physical time. The packet also carries the signed opening interval, weighted norm cap, gain per unit time and minimum tagged rate. [Specification](../../spec/produced-mode-successor.md) · [Mathematical proof](../../notes/produced-mode-successor.md)

```sh
python3 experiments/produced-mode/reproduce.py --routes
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

An independent candidate can be submitted with `./scripts/check.sh --successor-certificate PATH` under the same resource settings. The new certificate's SHA-256 is `9739718bed9a06ca311ac5a00b108c0ad4d8c13eafb1f4d623bb9f22d9fa9742`. Both clients compute the field and obligations from the fixed specification. They reject a zero incoming error, one missing conjugate partner, a missing ordered contribution, a changed center with its old budget, a missing residual row, and a proposed interaction duration that silently spends the whole lifespan. Each rejected fixture must also compile a targeted refusal and replay it. [Certificate](successor.json) · [Fixtures](corruptions.json) · [Lean client](../../clients/produced-mode/SuccessorReview.lean) · [Rocq client](../../clients/produced-mode/SuccessorReview.v)

| Intervention ledger | Supplier |
|---|---|
| Physical clock, location, signs, polarization and amplitudes at time zero | The original doubled-shear datum, identical for both intervals. |
| First pair at $K$ and both ordered products at $\ell$ | The unforced projected vector field of the continuing velocity. |
| Holding $U(\tau)$ fixed for the second interval | The verifier. Both nonzero incoming budgets and the full residual are charged. |
| Isolating $G$, reversing its sign, or deleting a submitted row | Algebraic tests on a copy. The actual flow retains every coefficient. |
| $s$ and the reading $Q$ | The verifier's physical-time query. |

The continuing state is $u(\tau+s)$. At $s=d$ the record carries the signed nonlinear gain against its incoming reading, the fixed center and both affine error enclosures. The first two intervals overlap in the previously proved smooth lifespan. The separate Sobolev proof carries the same solution past that overlap. [Open questions](../../OPEN-QUESTIONS.md)

The independent reviewer reconstructed all ten ordered routes into the output key, including the three zero readings. The reviewer then challenged the absolute reading with two conjugate pairs of opposite sign added to the same reference. Both modified data meet the joint record and both perform the certified gain. Their absolute signs stay opposite through the terminal time. [Review witnesses](../../formal/Toromi/AbsoluteReading.lean)

## Revisions and proof reports

The receiver was fixed at `c55f8a7fe29505eee8f177161e67374e99604f9f`. The finite certificate and its first public replay are at `9753d878e00f8431808ef6a403f71251839efb29`. The strong periodic IVP and the two opposed absolute readings are at `997751d38ede8813c27086ff6e3f099a34cb1a95`. The physical gain from the original datum is at `31405a49aa386d430c48267a19c97d22de469ea5`. The audited proof revision, including the normalized spatial integral of the actual error, is `6f6e9da69296d88157f81802b14d48fbdc3165be`. [Original-datum declarations](../../formal/Toromi/DoubledShear.lean) · [Record-uniform declarations](../../formal/Toromi/PeriodicIVP.lean) · [Normalized Parseval identity](../../formal/Toromi/TorusParseval.lean)

| Replay input | Version or SHA-256 |
|---|---|
| Lean | 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Complete Lake manifest | `420c22845faa43fd76b0c29834afbdb9cf19ec8885ff4b48572f80b1b932366c` |
| Rocq core, Stdlib, OCaml | 9.3.0, 9.2.0, 5.5.2 |
| Opening phase-pair certificate | `4d3ddcba01e2bdf05ad924d9c6b3dd5667c64b4774c9e3f6b43e799732615036` |
| Three-shear interval certificate | `b4502503b7328a20881e95838bc8ed5b9a3ec91791c44b4a1ae611d274e9e883` |
| Second-interaction certificate | `9739718bed9a06ca311ac5a00b108c0ad4d8c13eafb1f4d623bb9f22d9fa9742` |
| Six new corruptions | `2a19d26ed9adac230a8057f750fc1361820cf8e47b6ab8a4a41d1c617846ffe7` |

To reproduce the proof revision in a new directory, with the pinned Lean and Rocq toolchains installed, run

```sh
git clone --branch explore/produced-mode-successor https://github.com/Protonk/toromi.git toromi-joined
cd toromi-joined
git switch --detach 6f6e9da69296d88157f81802b14d48fbdc3165be
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

The clean-checkout run on 2026-12-09 used arm64 macOS, two Lean threads and a soft file-descriptor limit of 16,384. Only the pinned third-party packages and their build caches were copied into the empty checkout. The entry point checks their Git revisions and tracked contents, builds Toromi's own modules from source, and prints the directory containing the full proof and assumption reports. The checkout had no neighboring Landfall. [Public check](../../scripts/check.sh) · [Audit implementation](../../scripts/check.py)

The inventory at the proof revision covers 2,545 declarations in 77 Lean library and client modules. The assumption lists for `DoubledShear.first_receiver`, `interval`, `receiver`, `signed_rates`, `handoff`, `spatial_error`, `momentum`, `exponential`, and `spatial_smooth` consist of `propext`, `Classical.choice`, and `Quot.sound`. The same list holds for the record-uniform `PeriodicIVP.successor` and the two admissible solutions in `opposite_absolute`. Rocq reports all 133 requested declarations closed under the global context. In this episode Rocq checks the rational data, support, sign reversal, complete residual, both ordered products, budgets and the scalar margin. The infinite-lattice norm conversion and the physical interval proof are in Lean. All mixed time-and-space derivatives are justified by a separate paper argument. [Lean inventory](../../formal/Audit.lean) · [Rocq inventory](../../rocq/Audit.v) · [Regularity argument](../../notes/produced-mode-successor.md#existence-and-the-state-at-the-other-end)

`leanchecker -v Toromi` replayed the modules in the inventory and the root import, followed by separate replays of the four positive clients. The full `rocq check -silent -o` replay reported predicative Set, disabled rewrite rules, and empty lists for axioms, type-in-type, unsafe fixpoints and assumed positivity. The four inherited index-irrelevance entries are the same as in the earlier continuation audit. Each run writes `lean-assumptions.txt`, `rocq-assumptions.txt`, `lean-replay.txt` and `rocq-replay.txt` alongside the fixture diagnostics. [Earlier audit](../../notes/continuation-audit.md)

The public check exited zero after both kernels rejected all fifteen corruptions and replayed every targeted refusal. The archived report gives the tool and dependency revisions, selected declaration assumption lists, Rocq's replay context, and the names of all rejected fixtures. [Proof and assumption report](proof-report.txt)

### Additional information from the original history

The opening prefixes of the same solution prove $Q(u(\tau))\ge\tau^3/192$. A receiver can add this one-sided entry to this episode's packet. The same opening error inside another signed equation also bounds $-\operatorname{Im}\widehat u_z(\ell)$. Carrying both comparisons lets a receiver certify a positive summed contribution from the produced Fourier pair into $(2,2,2)$. The original packet still has its two opposed realizations. [Refinement, realization and uniform conclusion](../../notes/signed-observable.md#two-matched-comparisons)
