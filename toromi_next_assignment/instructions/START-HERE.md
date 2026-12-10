# Assignment: can the next act supply enough of itself?

## Starting point

Work in the local Toromi checkout (`Protonk/toromi`). Read `AGENTS.md`, the README, `spec/conventions.md`, `CLAIMS.md`, `OPEN-QUESTIONS.md`, and the eleven-page working paper, *Two signed Fourier observables in periodic Navier–Stokes*. The motivating revision is [`56d3d9b`](https://github.com/Protonk/toromi/tree/56d3d9b); record the actual local and public baseline and account for any subsequent changes. Do not reset or overwrite newer work. Use a clean research worktree or branch. Do not modify the paper or publish new conclusions until independently reviewed.

The current examples trace one exact unforced periodic flow from a = (cos 2z, cos x, cos y). They certify signed nonlinear readings at successive modes, exhibit pairs with identical energy spectra and incompatible next answers, and show how a reference plus a whole-field error bound and an additional signed comparison can propagate the useful conclusion. The latest result at m = (3,2,2) is a positive complete nonlinear rate and a positive signed velocity reading on an explicit opening interval. A fresh restart can propagate heat-relative gain without being given the absolute incoming sign; propagating the absolute bound has the additional incoming hypothesis. These distinctions must survive this assignment.

The next question is not another positive Fourier coefficient. A fixed background can determine **which way** a product goes without being able to supply **how much** is needed at increasingly small scales. We want a mathematical account of both, in the established language of the unforced equation.

## Organize two independent lines of work

Use two teams if local agent capacity permits; otherwise take the roles sequentially. No fixed subagent count is required. Keep separate evidence directories and first-pass arguments. Do not wait for a large formalization before testing the underlying mathematics.

**Control team.** Attack the two proposed global-regularity results in `../goals/03-global-control-working-note.md`. Start with the half-period invariant datum (A); separately test its small, not necessarily symmetric, restart neighborhood (B). Follow `../goals/01-global-control.md`. Recompute all numerical bounds, prove the infinite estimates, and locate the relevant continuation theorem. A failure in B must not invalidate A by association. A valid but nonsharp regularity criterion is a useful design constraint, not a characterization of all solutions.

**Construction team.** Independently review the fixed-background shell bound (C) in the same note, then take up `../goals/02-collective-transfer.md`. Try to build or reject one genuine scale-changing step with all contributions paid. Start with exact, small finite Fourier experiments; move to an actual unforced trajectory only with an explicit residual, enclosure and lifespan. The supplied shell probe is an instrument check, not a prescribed construction. Do not wait for the control result to begin analyzing the shell bound: it does not depend on A or B.

Have each team send its strongest claim and smallest refusal to the other before settling on formal interfaces. In particular, if the global control closes, use it to distinguish a design that merely reproduces the published regular cascade from one with a new quantitative obligation. If it fails, preserve the precise reason rather than taking the failure as evidence for blowup.

## Nonnegotiable mathematical discipline

- One equation, one evolving full state, one physical clock per claimed trajectory. No deletion of modes from the fluid, re-injection, retiming, phase reset, or prescribed source. Filters and flips may act on comparison copies; a changed initial datum is a different IVP.
- Match all measures and norms. Toromi uses the 2π torus with normalized Haar measure, viscosity one in the examples, Euclidean frequency length for Sobolev and heat weights, and an ℓ¹ frequency length for the analytic weight. Restore viscosity explicitly if it varies. Do not silently use whole-space scaling for a fixed torus.
- State what information is received and what can be concluded for **every** admissible realization; distinguish this from additional facts about one history. Prove nonemptiness and same-solution restart where needed. The verifier's new choice is not a control signal to the fluid.
- Keep signed amplitudes, their complete nonlinear rates, kinetic-energy transfer and heat-relative increments distinct. If a route is attributed, include both orderings, both conjugate keys and every competing route. An estimate allowing either sign has not made an incorrect prediction.
- Keep proof levels explicit: checked finite arithmetic, paper estimate, conditional kernel theorem, end-to-end kernel theorem, numerical exploration, conjecture. An exact finite sum is not an infinite bound until the tail is paid. No new axioms or admissions to close an obligation.
- Preserve the analytical bridge. Derive the relevant identities in native PDE terms (stress, strain, dissipation, relative energy, Duhamel, shell projection) and compare their exact predictions with those of the small finite calculation. Use existing estimates where they apply. A new record should earn its place by answering a question the old record could not settle, or by reducing the price of an already valid conclusion.

## Order of investment and release gate

1. Read the supplied working note and independently reproduce the arithmetic. Run both sample scripts from the extracted `sample-code/` directory; record their provenance and limitations. Verify candidate identities in the actual Toromi convention rather than importing the scripts as trusted code.
2. First return small paper proofs or explicit counterexamples. Recompute decisive quantities independently of the supplied code. If a bound fails, distinguish an inadequate estimate, insufficient retained information, and a false dynamical claim.
3. Formalize the smallest reusable ingredients once their utility is clear. Reuse the existing Fourier core, projection, local IVP, relative-energy and restart interfaces. Separate the finite certificates from functional analysis; do not open a wholesale refactor. Match the Lean and Rocq proof levels honestly.
4. Have an independent reviewer reconstruct the core estimates and try to violate the boundary hypotheses. Preserve the existing positive examples and nineteen corruption fixtures (or the current expanded gate). Add targeted negative clients for any new assertion. Use isolated builds; do not substitute a cached result for a newly checked source revision.
5. Run the full documented gate on the finished candidate. At the motivating revision the reproduction includes `python3 experiments/next-observable/reproduce.py`, `ulimit -Sn 16384`, and `LEAN_NUM_THREADS=2 ./scripts/check.sh`; follow current repository instructions. Record actual commands, versions, assumption reports and the checked revision. Report failures and resource limits, not just declaration counts.

The acceptance criterion is **a defensible regularity control or a precise obstruction to it, a defensible fixed-background estimate or its precise repair, and one substantive scale-changing design test**. The last can fail if the failure says something concrete about amplitude, phase, scale, error, diffusion or timing. Do not require the agents to find a singularity, and do not promote a successful finite step into an infinite construction.

Leave `main` intact while reviewing. Publish a research branch and evidence package if your local authorization permits, but leave merge and changes to the public paper for a separate decision. Return using `../goals/REPORT-TEMPLATE.md`, then stop. No further automatic chain of mode computations.
