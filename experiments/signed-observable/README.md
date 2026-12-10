# Signed work of the doubled shear

The state is the complete normalized periodic Fourier velocity of the original unforced IVP. The observer uses a fixed sine test, the published opening polynomial and its prefix $L^2$ errors. After receipt it uses the old joint packet and the one-sided lower bound $Q\ge \tau^3/192$. The evolution rule and physical clock are the same on both intervals. Duration $d=\tau^3$ is a sufficient error window. [Mathematical argument](../../notes/signed-observable.md) · [Specification recorded before testing](../../spec/signed-observable.md)

Run from the repository root.

```sh
python3 experiments/signed-observable/reproduce.py
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

The Python calculation reads the published shear construction, recomputes all nine ordered products, checks their tagged and untagged sums and lists every route into $(2,2,2)$ for both alternative data. The finite Lean and Rocq checks each reconstruct their own fields from the three original cosines. The analytical and fresh-record theorems are in Lean. The public gate replays the original referee clients and their corrupted fixtures along with the new exports. [Assumptions and replay](proof-report.txt)

| Operation | Who supplies it and what it changes |
|---|---|
| Select $\ell$, its sine polarization and the real test at $n$ | The verifier chooses fixed-coordinate linear functionals. The solution receives no input. |
| Evaluate and group ordered routes | The verifier uses the full projected bilinear field. Tagging the $K$-pair changes only how the sum is reported. |
| Read $Q$ and $Z=-\operatorname{Im}\widehat u_z(\ell)$ along the opening prefixes | The original six-mode datum and the unforced dynamics supply the phase and polarization. The enclosure and the weak equation justify both lower bounds. |
| Refine the packet at physical $\tau$ | The receiver stores a consequence proved for the existing state. Its time, velocity and background are carried by the original IVP. |
| Test the refined packet | Two new initial data for independent IVPs have exactly the same $Q=d/192$ and opposite vertical imaginary components at $\ell$. Both obey the same packet. The only added rows are the documented conjugate pair at $\pm\ell$. |
| Compare each witness trajectory to its own stationary initial polynomial | This is a proof reference for each witness. Its complete residual is $-\mathcal N(W)$, with checked squared norm at most $16$. The fluid still obeys the unforced equation. The original second-interval comparison continues to use its published 202-mode residual. |
| Keep $Z\ge d/192$ with the refined packet | The original history supplies this bound. On the same flow it prices all four ordered routes touching $\pm\ell$, including the evolving partner at $(3,4,4)$. Their sum is at least $d/256$ through elapsed $d$. |
| Change a competing pair in two test data | Both data keep the complete vector at $\ell$ fixed. An exact external calculation changes the $(2,1,2)$ pair and checks the opposite full rates. Each is a separate IVP for the paper comparison. |

This calculation left open the signed margin for the other products at the chosen physical time. The [cubic calculation](../cubic-continuation/README.md) subsequently bounded the complete rate on the original flow. [Four-route theorem](../../formal/Toromi/ProducedPolarization.lean) · [Open questions](../../OPEN-QUESTIONS.md)
