# What produces the next stage?

The construction target is one unforced periodic solution. At each proposed concentrating stage, identify what supplies the successor's phase, polarization, location, amplitude and physical time. An obstruction is a reason to revise the construction.

## Lifetime observable and reusable library

The lead paper treats the attained-time weight, its zero set, and the bound obtained from a finite approximate flow. Preserve the equation, the complete residual, and the distinction between a proven positive lower endpoint and an interval reaching zero. Publish the paper beside the importable Lean library, its standalone Lake client, and the precise finite scope of Rocq. [Manuscript](paper/lifetime-observable.rst) · [Build with Toromi](LIBRARY.md)

The common research target is the minimum of the observable on closed H⁵ balls. A uniform positive lower bound on each fixed ball would exclude finite maximal lifetimes. A fixed ball with arbitrarily small certified upper bounds would supply one datum with a finite maximal lifetime. Respect the quantifier over *all* requested accuracies when reporting numerical trials. [Checked minimum](formal/Toromi/LifetimeMinimum.lean) · [Finite trials](formal/Toromi/LifetimeReduction.lean)

## Public paper on the doubled shear

The working paper follows the same doubled-shear trajectory from $(2,2,2)$ to $(3,2,2)$ in one manuscript. Assume a reader familiar with Fourier series and the equation. Supply the definitions, normalization and estimates used in this episode directly in the paper, so it can be read independently of Landfall. Keep the connection from the finite calculation to the physical solution in the main argument. [Two signed Fourier observables in periodic Navier–Stokes (PDF)](paper/signed-fourier-observable.pdf)

1. **Start with the claim.** Give the datum $u(0)=(\cos 2z,\cos x,\cos y)$, the unit real cosine test and its normalized Fourier reading $P$. State $P(u(t))\ge t^4/256$ through the explicit horizon and show that the cubic reference has $P(V(t))=0$.
2. **Account for the sign.** Give the cubic recurrence, the complete signed work with leading coefficient $43/216$, and the full residual estimate. Identify the strong IVP and its lifespan. Put $\|u-V\|_2\le391t^4$, the $5083t^4$ work-discrepancy bound and $P'+12P=S(u)$ together. Integrate in physical time from the known initial reading.
3. **Work two short examples where the questions arise.** After the sign proof, let $w_\lambda=V(b)+\lambda\psi$ for the unit test $\psi$. Compute its distance and reading to exhibit every sign admitted by a single snapshot. At the handoff, take $v=V(\tau)-(\tau^4/32)\psi$. Show that mass, closeness and the upper velocity bound hold. Use the independent mass and error estimates on its own unforced trajectory. Compare the negative incoming heat term with the integrated positive work over $s=\tau^3$ to show why the lower signed input matters even at the outgoing endpoint.
4. **State exactly what returns.** Define the record once and give the uniform implication for every compatible full field. Print the three clocks, durations and growing mass ceilings. Explain the restart identity from uniqueness and the absolute time used to evaluate $V$. Compare the three receipts with one long call from $(\tau/2,16)$, which reaches $T$ with ceiling 32. Use the retained $(1,0,0)$ coefficient to introduce the new frequency.
5. **Follow the same background to the next reading.** Exhibit two compatible fresh trajectories with opposite rate signs. Linearize the full stress at the initial shear, price the projected test on the same cubic, and propagate the needed scalar comparison on the absolute clock. Close with what is known at this frequency and what a change of spatial scale would still require.

Use a technical appendix for the sixteen ordered products, residual supports and ceilings, detailed estimates, a table identifying the results checked by each kernel, the pinned source revision and the reproduction command. Keep the full-state trajectory $u(t)$, the computed reference $V(t)$, and each fresh initial field $v$ distinguishable at every comparison. [Analytical argument](notes/cubic-observable.md) · [Certificate and reproduction](experiments/cubic-continuation/README.md) · [Proof coverage](CLAIMS.md#full-third-work-and-fixed-scale-continuation)

## After the three-shear interval

The rank-three input has now produced a signed off-axis coefficient over a specified interval. Pressure exactly cancels the corresponding reading in the cyclically symmetric control. At the endpoint the three-axial-shear input template is already incompatible with the actual field. [Interval result](notes/a-mode-pressure-will-not-let-through.md) · [Endpoint record and intervention ledger](experiments/three-shear/README.md)

The mixed mode now participates in the signed nonlinear production at $(1,2,2)$ during $0<s\le\tau^3$ after the handoff. Its background, including unobserved modes, is paid for by the joint enclosure. The opening history supplies the incoming signed value. The cubic reference bounds the complete rate at $(2,2,2)$ and supports three fixed-scale steps. The retained background and both signed examples now serve as controls for a change of spatial scale. [Second interaction](notes/produced-mode-successor.md) · [Open questions](OPEN-QUESTIONS.md)

## What would justify another scale trial?

The doubled shear and the fresh states passing its mass-and-closeness record are global controls. They can calibrate a sign test on a known solution. The first trial with two input frequencies near scale two reaches opposite signed velocities at scale four. Even the maximum full-shell output allowed by its energy and elapsed time is below its frozen critical target. This ends that trial at the first receipt. [Regularity controls](experiments/global-control/README.md) · [Full-shell trial](experiments/collective-transfer/README.md)

A subsequent proposal should first clear the full-shell energy and heat bound at a specified energy, scale, time and critical amplitude. If it does, identify which complementary interactions could supply that amplitude after subtracting inherited heat and bounding both orders involving the fixed low modes. Keep the original torus, retain the background and fix the target before calculating the outcome. An attained output must satisfy the next incoming conditions on that same trajectory before a second application is justified. [Return report and decision](experiments/control-transfer-report.md)

## What counts as continuation

- For interval evidence, write the approximate path, its full residual ∂ₜv−N₁(v), its initial mismatch, a tail norm and a stability bound for a specified positive length of physical time.
- If a future seed is preloaded in u₀, compute both its linear damping exp(−|k|²t) and its intervening nonlinear coupling. If a construction invokes a clock, identify the fluid degrees of freedom encoding its reading. Appending an independent variable s with s′=1 supplies a clock only in an enlarged model.
- Log every injection, reset, phase choice, cutoff, discarded interaction and time or scale change. A proof's adaptive choice of what to measure acts on the verifier. A change of the velocity equation is an intervention.
- A family satisfying ∀n ∃u₀⁽ⁿ⁾ at depth n leaves ∃u₀ ∀n open. Name the topology for any limit of the data, prove uniform regularity up to the stated times, and prove persistence of the stage conditions under passage to the limit. Match successive intervals to the same initial-value problem.
- Record any successor-existence hypothesis beside the theorem that uses it. To conclude finite-time loss of regularity, prove accumulation in physical time and a breakdown criterion for that same solution.

The autonomous-continuation branch develops the obstruction and the paid two-stage change of approximation. [Branch charter](AUTONOMOUS-CONTINUATION.md) · [Unresolved estimates](OPEN-QUESTIONS.md)
