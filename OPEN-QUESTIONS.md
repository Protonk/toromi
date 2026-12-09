# Open questions

## What would certify another genuinely three-dimensional interval?

A paid change of approximation already covers arbitrary smooth data in an $H^3$ ball on paper. The two-harmonic heat family also has a directly checked updater. To close the general kernel bridge, start with a smooth periodic unforced solution and a reference in $C H^5\cap C^1 H^3$. Derive the upper right slope of their Fourier $H^3$ distance, including zero error, using $K_3=64,G_3=96$. Then implement the bounded-$H^3$ continuation alternative for the maximal strong IVP. An $L^2$ enclosure at the earlier three-shear endpoint still needs a justified conversion to the next certificate's $H^3$ input. [Norms and hypotheses](notes/continuation-estimate.md)

## Can an incoming certificate propagate a stretching bound?

A planar shear and a cyclic shear have identical total homogeneous Sobolev norms and zero initial integrated stretching. For the cyclic shear the stretching derivative is $3/4$; for the planar shear it stays zero. Which retained geometric information bounds the two ordered correlations at *later times*, uniformly over nonplanar compatible fields? The three-wave collision also leaves the full low velocity and modewise spectrum insufficient for exact updating. Neither obstruction excludes a sound enclosure. [Exact counterexamples and the next estimate](notes/continuation-obligations.md)

## Can the three-shear endpoint drive a second interaction?

Take the unforced solution from $(\cos 2z,\cos x,\cos y)$ on the $2\pi$-periodic torus at viscosity one. At $\tau=1/32768$, the real part of its third Fourier component at $(1,1,2)$ is at least $\tau^2/16$. Every sum of three pure axial shears has zero coefficient there. This rules out using $u(\tau)$ as another exact three-axial-shear input. [Interval result](notes/a-mode-pressure-will-not-let-through.md)

Can a proposed next interaction tolerate the other modes present at $\tau$? Specify what it requires of phase, polarization, location, amplitude and timing. The test is whether the actual endpoint meets those conditions and whether the unforced equation then produces the proposed output with all modes retained. An incompatibility would rule out that particular successor. [Endpoint and intervention ledger](experiments/three-shear/README.md)

## What would the next input condition require us to measure?

The certificate places $u(\tau)$ within $(1264/3)\tau^3$ of the explicit quadratic polynomial $U(\tau)$ in normalized $L^2$. It also bounds the weighted Fourier norm by 16. On the proved smooth interval, the $L^2$ enclosure and the known coefficient of $U$ suffice for the signed receiver. Would these bounds settle the next input condition, or could two fields satisfying all the recorded bounds give different answers? In the latter case, which additional coefficient or tail estimate would distinguish them? [Endpoint enclosure](experiments/three-shear/README.md#endpoint-record) · [Independent review](notes/three-shear-review.md)

## Which steps of the interval proof still need a kernel proof?

Smooth existence and the receiver inequality on the stated interval have a paper proof. Both kernels check the finite residual and the scalar receiver margin. The first formalization obligation is the weighted Fourier Duhamel estimate that makes the mild evolution map a contraction through $T_{\rm loc}=1/16384$. The remaining steps include identifying the fixed point with the smooth unforced solution and deriving the periodic energy inequality for $u-U$ used by the scalar comparison. [Interval proof](notes/three-shear-interval.md) · [Claim ledger](CLAIMS.md#three-shears-in-physical-time)

## Can one periodic initial field supply successive smaller scales?

Even if each proposed finite sequence works for some initial field, the construction needs one field whose evolution realizes every stage. What compatibility and uniform estimates would preserve the stage conditions for that same solution? A finite-time breakdown claim would also require the physical times to accumulate at a finite time and a proof that the solution loses regularity there. [Continuation obligations](PLAN.md#what-counts-as-continuation) · [Periodic target](spec/conventions.md)
