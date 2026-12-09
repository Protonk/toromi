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
