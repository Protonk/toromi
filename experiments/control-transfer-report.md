# Global control and a scale-doubling trial

The doubled shear and every field in its published mass-and-closeness class generate global strong solutions. The shear also has an explicit enstrophy decay rate. In a separate trial, two new three-dimensional solutions give opposite signed velocities in the receiving shell. Neither can supply the critical amplitude fixed before the trial. Lean proves these statements for the actual unforced equation on the normalized $2\pi$-periodic torus at viscosity one. [Control proofs](global-control/README.md) · [Transfer proofs](collective-transfer/README.md)

The starting revision was **56d3d9bf392a6c838a4255b86a9803b6134ca749**. The trial design was frozen at **478cd0900700bb5371c85d6769215f190ad39e03**. The complete source submitted to the public check was **4aef6612f65216f963214f853477b2830890386d**. Three helpers used separate local Lean build directories. The owner authorized direct publication on main. The signed-observable paper pins its own proof revision. [Trial specification](collective-transfer/design.md) · [Eleven-page paper](../paper/signed-fourier-observable.pdf)

## A. The original shear

**Proved in Lean.** For the real, mean-zero, solenoidal datum $a=(\cos 2z,\cos x,\cos y)$, the maximal strong solution $u$ satisfies at every $t\ge0$

$$
 \|u(t)\|_{\dot H^1}^2\le3e^{-t/100}, \qquad
 \int_0^t W_0(u(s))^2\,ds<90 .
$$

Here $W_j(f)=\sum_{k\ne0}|k|^j|\widehat f(k)|$. Uniqueness preserves the half-period in $z$ on each attained interval. For its frequency lattice $\Lambda=\mathbb Z^2\times 2\mathbb Z$, the strain estimate gives

$$
 \frac12\frac{d}{dt}\|u\|_{\dot H^1}^2
 \le-\bigl(1-\sqrt{Z_\Lambda/27}\,\|u\|_{\dot H^1}\bigr)\|u\|_{\dot H^2}^2 .
$$

The proof includes the zeroth output of the squared strain density, the two factors from symmetrizing the velocity gradient, and the vanishing spatial mean of $\det(\nabla u)$. The latter holds because the wavevectors in each resonant triple are linearly dependent. Initially the squared $\dot H^1$ norm is 3. Summing the finite lattice part and bounding the infinite tail give $Z_\Lambda=\sum_{k\in\Lambda\setminus\{0\}}|k|^{-4}<89/10$, enough for strict decay. The integrated estimate bounds $\dot H^3$ up to any proposed finite maximal endpoint. [Enstrophy and continuation](../formal/Toromi/GlobalControlEnstrophy.lean) · [Lattice bound](../formal/Toromi/GlobalControlLattice.lean)

The resulting sufficient threshold on a preserved frequency sublattice at viscosity $\nu$ is $Z_\Lambda\|u(0)\|_{\dot H^1}^2<27\nu^2$. This general form follows from the differential inequality with viscosity restored. The end-to-end Lean specialization fixes $\nu=1$ and the vertical half-period. The ordinary lattice already contributes $89/9$ at max radius one, too large for these data. A second proof compares against the three heat shears and reaches the small-data region by $\log2$. It gives global existence for every admissible $H^5$ state with $W_{-1}(v-a)\le1/100$. [Independent calculations and heat barrier](control-transfer-review.md) · [Heat-basin theorem](../formal/Toromi/GlobalControlGlobal.lean)

## B. Fresh fields

**Proved in Lean.** Fix $0\le b\le T=\tau+\tau^3$, $\tau=2^{-15}$. Receive any admissible $H^5$ field $v$ whose exponential Fourier mass $\sum_k2^{|k|_1}|\widehat v(k)|$ converges and is at most 128, with normalized $\|v-V(b)\|_2\le391b^4$. Write $f$ for its own maximal flow and $w(s)=f(s)-u(b+s)$. Then $f$ is global, and for every elapsed $t\ge0$

$$
 W_{-1}(w(t))+\frac1{20}\int_0^t W_1(w(s))\,ds<\frac1{20}, \qquad
 \int_0^t W_0(f(s))^2\,ds<181 .
$$

The cubic prices the incoming error. The actual time-translated solution supplies the later comparison. Splitting the lattice at max radius 64 gives $W_{-1}(w(0))<2^{-44}$. The integrated nonlinear estimate handles coefficients crossing zero and uses the original budget of 90. At $b=0$ the tube has zero radius. At $b=T$ both receipt and continuation still apply. A legal field with an odd vertical mode passes a positive-time receipt. Both published witnesses with opposite next-rate signs satisfy these hypotheses. Their signed conclusions retain their original physical windows. [Uniform comparison](../formal/Toromi/GlobalControlEnstrophy.lean) · [Boundary examples](../clients/control-transfer/ControlRefusals.lean)

## C. Direct low-frequency contribution

**Proved in Lean.** Let $J=-J$ have $r$ signed keys of length at most $L$ and let $Q_K$ select $K\le |k|<2K$. For the shell account with $K>2L$, split the actual velocity at each time into $w=P_Ju$ and $v=u-w$. The two mixed orders together cost at most $2K\sqrt r\,\|w\|_2\|v\|_2$. Over an attained interval $[b,b+h]$ put $E_b=\|u(b)\|_2^2$. Integration against shell heat gives

$$
 \|D_J\|_2\le\frac{\sqrt r\,E_b}{K}(1-e^{-K^2h}), \qquad K\|D_J\|_2^2\le rE_b^2/K .
$$

The complementary term includes the subsequent evolution of all remaining modes. The bound prices direct velocity attribution. Combining the two orders improves the constant. At the boundary $K=2L$, a separate Lean theorem proves low-low cancellation by transversality. Dropping separation altogether fails. With $L=K=1$, $e_y\cos x+e_z\cos y$ has low-low coefficient $-i e_z/4$ at $(1,1,0)$ inside the proposed shell. [Duhamel partition and boundary lemma](../formal/Toromi/CollectiveDuhamel.lean) · [Direct and integrated estimates](collective-transfer/README.md)

## D. The frozen scale test

**Opposite velocity signs proved. The proposed amplitude is ruled out.** Retain $e_y\cos x$ and add $e_z\cos(q\cdot x)+\sigma e_y\cos(r\cdot x)$ with $q=(2,2,0)$, $r=(2,0,2)$, $\sigma=\pm1$. Both new histories have incoming scale-two shell norm 1, squared $L^2$ norm $3/2$, initial squared $\dot H^1$ norm $17/2$, empty shell $4\le|k|<8$ and zero initial mismatch. The physical window is $h=2^{-18}$ and the critical target is $\eta=1/64$. The analytic ceiling grows from 34 to 68. Test at $k=q+r$ with the real unit sine $\phi=\sqrt{2/3}(1,-1,-1)\sin(k\cdot x)$. [Frozen inputs](collective-transfer/design.md)

| Velocity contribution at $h$ | Result in critical units (twice the velocity) |
|---|---|
| Inherited heat | $0$ |
| Direct mixed increment | Norm at most $195h^2$ |
| Complementary increment | Signed pairing within $71h^2$ of $-2\sigma\sqrt{2/3}(1-e^{-24h})/24$ |
| Complete shell | Norm within $76h^2$ of $2\sqrt{2/3}\,h$ |

The moving reference has normalized $L^2$ error at most $38s^2$. The stationary reference gives $10s$ on the same interval. The moving bound resolves both signs. The complete shell satisfies $2\|Q_4u(h)\|_2\le131091/17179869184<1/64$. Independently of phases, every attained flow with this shell initially empty and squared $L^2$ norm at most $3/2$ has critical amplitude at most $708h<1/64$ throughout the window. Both endpoints fall outside the receiving class, so this trial ends at its first proposed receipt. [Signed estimates and residuals](collective-transfer/README.md) · [Uniform obstruction](../formal/Toromi/CollectiveUniform.lean)

## Cross-checks and release decision

The analytic comparison starts from Miller’s whole-space strain identity (4.35) and Proposition 4.8. Toromi establishes the determinant cancellation on its own periodic domain. Tao’s Proposition 2.2 gives periodic local $H^1$ theory on the unit cell. Ambrose, Lopes Filho and Nussenzveig Lopes give a periodic small-data Wiener theorem (§2, Definition 1 and Theorem 1). The numerical receipt, heat barrier and continuation estimates here use Toromi’s normalized Fourier convention. [Miller, v4](https://arxiv.org/pdf/1710.05569v4) · [Tao, v5](https://arxiv.org/pdf/0710.1604v5) · [Ambrose, Lopes Filho and Nussenzveig Lopes, v1](https://arxiv.org/pdf/2205.12383v1)

Both supplied Python programs reproduced their archived numerical output. The independent control calculation uses signed octant multiplicities at radius 50, rounding in units $2^{-34}$ and a separately bounded infinite tail. It gives $Z<8.763$ and $Z_4<4.709$. The Lean proof uses radius 48, counts 461,040 nonzero signed keys and bounds the remaining fourth-power sum by $17/48$. The native Fourier calculation also reconstructed every ordered product of the supplied snapshot. Its raw signed work at $(8,4,4)$ is $13/2$ or $-3/2$, including direct work $5/2$ in both. These are instantaneous values for an unnormalized test. The trial above prices a unit physical observable over positive time using a full residual. [Independent review and boundary attacks](control-transfer-review.md) · [Supplied programs](../toromi_next_assignment/sample-code/README.md)

From the repository root, the arithmetic and full proof checks use

```sh
python3 experiments/global-control/reproduce.py
python3 experiments/global-control/independent.py
python3 experiments/collective-transfer/reproduce.py
python3 experiments/next-observable/reproduce.py
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

## Public kernel replay

The documented command passed on **4aef6612f65216f963214f853477b2830890386d** using the populated dependency cache. The version check ran at 19:45:12 UTC on 10 December 2026 and the final PASS was recorded at 21:31:59 UTC. Following a server restart during the library replay, the original checker continued in the same process and wrote the final PASS line and marker to its original report directory. The intervening narrative revision **e07149c15d4c60a540ff52086baee424341e9e04** changes four Markdown documents. [Checked source](https://github.com/Protonk/toromi/tree/4aef6612f65216f963214f853477b2830890386d) · [Narrative revision](https://github.com/Protonk/toromi/tree/e07149c15d4c60a540ff52086baee424341e9e04)

Lean 4.33.1 audited **4,704 declarations in 187 project and client modules** and replayed the exported library and six review clients. The two quantitative all-time theorems depend on `propext`, `Classical.choice` and `Quot.sound`. Rocq 9.3.0 with Stdlib 9.2.0 and OCaml 5.5.2 replayed its exports and clients, and all **163** requested Rocq assumption reports were closed. Both provers rejected all **19** corrupted certificates. The external signed-rational submission and JSON array checks also passed. Four further Lean examples check the wrong lattice, low-low leakage, odd vertical modes at receipt, and failure of the receiving threshold.

The archive contains all 147 report files produced by the command, its complete console log, the separately reproduced transcript of the two supplied programs, the checked source and invocation, and a SHA-256 manifest. Archive SHA-256 is `5b2aabae2640aeb249941ea466293e6afdf47ecd4fe9ff8b9584dc3143688295`. The two independent typesettings of the eleven-page paper produced identical PDF bytes, SHA-256 `def3ec9bedfa58f9f216504dae2b2370df84657d4b92fcc911b42da6c85c9895`. [Download complete replay evidence](control-transfer-replay.zip)

## Decision

The public ledger records A through D. The eleven-page signed-observable paper keeps its original scope and its two worked examples. Lean now covers each argument the previous version assigned to the text alone, including normalized stress and pressure pairing, the one-call schedule and both witnesses under the stated shifted cubic. The mathematical conclusions stand. Rocq checks the submitted cubic arrays and its constructive-real conditional margin. [Revised paper and theorem map](../paper/signed-fourier-observable.rst) · [Claims](../CLAIMS.md)

Retire scale two to four with this energy, empty shell, threshold and duration. A future trial should first pass a full-shell energy and heat bound, then price the inherited, direct and complementary parts before attempting a restart. The global controls remain available for testing signed observables. Whether a different design returns a sufficiently large and reusable shell on one trajectory remains open. [Next decision](../PLAN.md) · [Open questions](../OPEN-QUESTIONS.md)
