# Open questions

## What do the other routes contribute at the third frequency?

The original doubled-shear history supplies $Q(u(t))\ge t^3/192$ through $\tau$. Adding $Q(v)\ge\tau^3/192$ to the joint record lets a fresh receiver certify a positive absolute reading at $\ell=(1,2,2)$ through elapsed $d=\tau^3$. The old joint record still has two realizations with opposite absolute signs at $d$. [Opening and refined packet](notes/signed-observable.md#what-the-opening-history-supplies) · [Old counterexamples](formal/Toromi/AbsoluteReading.lean)

The original history also supplies $-\operatorname{Im}\widehat u_z(\ell)\ge d/192$ at receipt. For every state carrying this bound and the refined packet, the four ordered products touching $\pm\ell$ contribute at least $d/256$ to the complete real nonlinear reading $S$ at $n=(2,2,2)$ throughout $0\le s\le d$. The changing background and conjugate partner are priced. Can the original opening history give a signed lower bound for the **remaining routes** at $t=\tau+d$? A bound strictly above $-d/256$ would suffice. Two solutions with the same $Q$ already give opposite complete rates in Lean. A further exact-arithmetic pair keeps the entire $\ell$ coefficient fixed and changes a competing input at $(2,1,2)$. [Specified test](spec/signed-observable.md) · [Polarization, other routes and evidence levels](notes/signed-observable.md#what-enters-the-third-product-on-the-original-flow)

## Which regularity statement remains on paper?

Lean now constructs the local strong periodic IVP, glues its unique overlaps, controls the full opening error, and recovers the actual velocity and pressure in fixed coordinates. The positive gain theorem for the three normalized period integrals has only its two physical-time inequalities as hypotheses. Spatial smoothness follows in Lean from the exponential Fourier bound. The remaining regularity upgrade is joint smoothness of all mixed space-time derivatives on the closed episode, with one-sided derivatives at its endpoints. The paper proof differentiates the full bilinear equation in successively higher weighted sequence norms. [Joined theorem](formal/Toromi/DoubledShear.lean) · [Regularity argument](notes/produced-mode-successor.md#existence-and-the-state-at-the-other-end)

## Can an incoming certificate propagate a stretching bound?

A planar shear and a cyclic shear have identical total homogeneous Sobolev norms and zero initial integrated stretching. For the cyclic shear the stretching derivative is $3/4$. For the planar shear it stays zero. Which retained geometric information bounds the two ordered correlations at *later times*, uniformly over nonplanar compatible fields? The three-wave collision also leaves the full low velocity and modewise spectrum insufficient for exact updating. Neither obstruction excludes a sound enclosure. [Exact counterexamples and the next estimate](notes/continuation-obligations.md)

## Can the signed interaction be followed for a longer time?

The constant center gives smooth existence through $3\tau$ but a signed second interaction only through $\tau+\tau^3$. Would an affine center pay for a longer signed interval once its initial mismatch, complete residual, both orders and all competing inputs are charged? The pair-flipped reference changes the sign and fits the coarse Sobolev ball. The published $L^2$ enclosure excludes that witness. [Budgets and sign test](notes/produced-mode-successor.md)

## Can one periodic initial field supply successive smaller scales?

Even if each proposed finite sequence works for some initial field, the construction needs one field whose evolution realizes every stage. What compatibility and uniform estimates would preserve the stage conditions for that same solution? A finite-time breakdown claim would also require the physical times to accumulate at a finite time and a proof that the solution loses regularity there. [Continuation obligations](PLAN.md#what-counts-as-continuation) · [Periodic target](spec/conventions.md)
