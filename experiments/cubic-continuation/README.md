# The full third rate on one unforced solution

The research base was `a3f1e79123d7b6c4f2a1713da32c9b886cccc829`. The archived full replay checked source `7a544eb329507eb44c2bbb97ad7606634c4e7a80`. The commands below run on that revision or on the current checkout. The datum, physical time and viscosity are those of the doubled shear. With $n=(2,2,2)$, let $P(v)=\operatorname{Re}(\widehat v_y(n)-\widehat v_z(n))$ and $S(v)=P(B(v,v))$. The question covers $0\le t\le T=\tau+\tau^3$, $\tau=1/32768$. [Frozen specification](../../spec/cubic-continuation.md) · [Analytical proof and independent review](../../notes/cubic-observable.md)

```sh
python3 experiments/cubic-continuation/reproduce.py --routes
shasum -a 256 experiments/cubic-continuation/cubic.json
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

The JSON SHA-256 is `919fe13744810457113462a20828ad187a5c88a9040e71eefd30b3a9af4057cd`. It contains the four complete reference arrays, the seven complete projected residual arrays, all sixteen ordered work readings, their totals by time degree, the cubic partition, the rational bounds and the physical clock. A row holds a signed wavevector and the real and imaginary rational coordinates of all three velocity components. The normalized complex coefficient uses one signed key. Real and imaginary parts are exact fractions in reduced form. Each prover compares the submitted arrays to its own Fourier convolution. The four damaged inputs test an omitted off-support pair, a conjugate sign reversal with unchanged support size, an omitted route group, and claiming the longer existence time as a rate window. The reproducer uses the shared Fourier core. [Data](cubic.json) · [Corruptions](corruptions.json) · [Reviewer clients](../../clients/cubic-continuation) · [Proof report](proof-report.txt)

Lean quantifies the ordered indices over `Fin 4`. Rocq accepts two natural numbers with explicit bounds below four. Both compare the same signed lists in the same lexicographic order after projecting all interactions. Their rational polynomial statements quantify every rational time. Lean identifies the polynomial with the complete nonlinear reading of the cubic reference at every real time. A separate discrepancy estimate transfers bounds to the strong solution. Its residual data may be materialized before proof search, and each equality to the Fourier recurrence still requires an ordinary kernel proof. Rocq also checks the scalar implication for arbitrary constructive real times and readings once the one-sided forcing budget is supplied. [Constructive-real margin](../../rocq/Toromi/Receiver.v)

The route listing independently contracts each labelled pair and compares the sums in each ordered cell with the certified matrix. A separate external-input regression submits the signed rational $-1/4194304$ in two summary positions. Both kernels check the literal, the small budget client accepts it, and the complete clients reject it against the reconstructed work. The ordinary clients also check the rational reference assembly in Rocq, apply its constructive-real implication at $T$, and pin the exact Lean observation rule at every legal clock. These checks supplement the archived replay above.

The supplied comparison script had SHA-256 `ebee22675beb8ef71116d7a3f5fd64b1bbbe1c501827565808f4d8fc6b4be0cb`. Its four reference arrays and seven residual arrays agreed coefficient by coefficient before disposal. The independent review separately reconstructed the pressure projection, weak-form contraction and scalar inequalities. Neither script is a dependency of either proof assistant.

## What is passed

At physical time $t$ the receiver has the four fixed tables and a public clock and mass ceiling $(t,M)$. The exact state is a real, mean-zero, transverse $H^5$ field. The record bounds its exponentially weighted mass, its normalized distance to $V_3(t)$ and the absolute velocity reading $P$. The reference plus one error allowance suffices for the complete rate. The two-sided $P$ bound lets the receiver propagate the lower and upper bounds on the signed reading and bound diffusion on the next interval. The signed *sum* on the reference includes all competing products. [Uniform theorem](../../formal/Toromi/CubicHandoff.lean)

| Act | Supplier, effect and price |
|---|---|
| Choose a cubic reference and a cosine test | The verifier evaluates the equation on the original six-mode polynomial. The prescribed datum supplies all initial phases, amplitudes, polarizations and locations. |
| Take a derivative or form an ordered product | Both kernels retain every generated frequency and the Leray projection. Tagging changes which part of a sum is reported. Removing a pair occurs only in the independent diagnostic calculation. |
| Use $V_3$ on the opening history | Its initial mismatch is zero. Its full residual has four nonzero layers and costs at most $782t^3$ in normalized $L^2$. The fluid is unforced. |
| Restart a verifier at time $a$ | The incoming unknown field can be $391a^4$ from the same reference. The shifted error comparison pays this initial mismatch. Strong uniqueness identifies the true restart with the original field on their common domain. |
| Update $(t,M)$ | The verifier chooses $h=\min(\tau/4,T-t,1/(64M^2))$ before seeing the state. The new clock is $t+h$ and the upper bound on the analytic mass doubles. No modes, scales or phases are reset. |
| Compare with a scale-two profile | The candidate profile loses $(1,0,0)$ entirely. Recentring on it costs more than $2/5$ in normalized $L^2$. The actual state keeps the partner and its full background. |

Starting at $(\tau/2,16)$ the next three durations are $\tau/4,\tau/4,\tau^3$. They prove reuse through the specified physical end. The question left by the scale test is how to carry the old background and fund the next partners as scale changes. [Executable clock](../../formal/Toromi/CubicStep.lean) · [Scale separation](../../formal/Toromi/CubicScale.lean)

At $T$ the unused rate margin in $5/32-5083T$ is $39728442405/35184372088832$. This particular discrepancy estimate reaches equality at $t=5/162656$, about $0.73\%$ beyond $T$. Diffusion consumes at most the fraction $36T<1/900$ of the signed production on the proved window. Extending the calculation would require pricing the reference, its error and the competing routes on the longer interval. The bounds give no time at which the actual alignment fails.
