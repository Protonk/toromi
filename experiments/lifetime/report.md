# Replaying the lifetime paper and using its library

The public check passed at **adba768656a849233f3140cf3d1441f10a53069d** with a clean Git working tree. The public reading edition **10278d2c4645ba4ba985f1b34ad782360960d6c9** adds the Alpöge–Buckmaster citation and its conditional consequence in §7. Both editions cite the Lean declarations at **3dc6fdec9b4dc2f20a2e6c9981a84e0ad0ad1974**. Their 189 formal, client and package inputs are byte-identical. The final PDF’s generated 27-name Lean client was rechecked and printed the same types as the full replay. The subsequent report commit adds this record and its logs. The command ran locally on arm64 macOS. GitHub hosts the source and the byte-identical PDF. Its API listed zero Actions workflows, check runs and commit statuses for the checked revision when queried. [Paper](../../paper/lifetime-observable.pdf) · [Library guide](../../LIBRARY.md) · [Complete evidence](replay.zip)

## What the check established

Run the public check from the repository root.

```sh
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

Lean 4.33.1 built the library and reference clients. The audit checked their declarations for unsafe definitions and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` replayed the exported proofs. Rocq 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2 checked the finite tables, certificate algebra and refusal clients. The PDE flow, lifetime comparison, strict-entry result and finite-trial equivalence are Lean results. The gate rejected all nineteen standard corruptions with their expected diagnostics. Its external cubic regression also checked the altered signed summary and the JSON array requirement.

The print manifest binds **193 files**. Lean printed the full types of the **27** declarations linked in the appendix. Each of those 27 PDF links was matched to the declaration’s source line. The seven-page, US Letter PDF was rebuilt byte for byte with Pandoc 3.12.1 and XeTeX 0.999998 from TeX Live 2026. Embedded fonts were inspected with Poppler 26.10.0. The PDF has SHA-256 `e214974ed3defdd9f0e552727da289176d005b51334fb21e5014c695b504f776`. [Publication manifest](../../paper/lifetime-lock.json)

An earlier local run on `d741038` built the previous edition and passed both assumption audits. It was stopped during export replay when the sharper entry and endpoint results changed the source. The corresponding files in the archive are marked as superseded.

## External Lake clients

| Package | Fetched Toromi revision | What was built |
| --- | --- | --- |
| [Oblique shear](../../clients/lifetime/lean) | `2dcc61e` | All Toromi modules needed by the client compiled from source with a separate build directory and pinned third-party artifacts. Its conclusion is G = exp(−1/50) at wavevector (3,4,0). |
| [Finite measurement](../../clients/lifetime/release) | `c125801` | A separate project used a finite signed table, two tail budgets and an explicitly priced comparison. The final ordinary Lake build passed with private compiled dependencies. The archive retains its first interrupted build and the resumed build. |
| Public entry point | `3dc6fde` | A separate Git-pinned package imported `Toromi.Lifetime`. Its consumer used the Lipschitz law, named-input and closed-ball evaluators, the new endpoint constant and the calibrated ball. The build used a private copy of compiled dependencies. Its Lake files and consumer source are in the archive. |

The two standalone examples retain the Git pins on which they were tested. The guide pins the release with the sharp endpoint and entry theorem.

## Which numbers are certified

At an attained clock with inverse-frequency mass x < 2, the remaining action on each later attained prefix is at most 2x²/(2−x). The Euclidean lattice certificate sums 1,771,560 nonzero signed frequencies in the radius-60 cube with rounding in units of 10⁻¹⁰. The independently reconstructed integer numerator is 163597642490. Together with the complementary shell estimate it gives 2519/150. A finite endpoint is at most 2519/1200 times the squared initial L² norm. The bounded rational trials use the same coefficient in their horizon.

The interacting-shear centre has inverse-frequency mass 101/50 and nonlinear mass (401/10000)/√2. Lean proves G > 3/50 and globality on the open ball of radius 1/50. Every state there starts above mass two. The rational arithmetic replay returns [0.064491, 0.196551] for the centre and [0, 1] for equal unit shears. These values concern the chosen taper and price. The lower bound 127/1000 for its multiplier and the rational bound √2 ≥ 7/5 alone give a centre floor of 18623767/307629000 (about 0.060540). The Lean example further rounds one price term to 9/625, which still clears 3/50.

The November 20 Alpöge–Buckmaster preprint claims smooth mean-zero breakdown on the unforced, viscosity-one unit torus. Its Theorem 1.1 and §6 use a period-one datum. With period rescaled to 2π, its asserted finite endpoint would give G = 0 and m(R) = 0 on every H⁵ ball containing the rescaled datum. The archive includes a Lean client deriving this conditional from Toromi’s existing declarations. The preprint’s profile and certificate are external to this replay. [Authors’ preprint](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

Fable’s review prompted the strict-entry and lattice refinements. We also ran a separate dealiased Galerkin calculation. With Fourier cutoff 7, time step 0.02 and terminal clock 10, the computed prefix weights were 0.127981784 for the centre and 0.001516518 for equal shears. The archive contains the code, mesh refinements and heat-shear control. These are floating-point observations on finite trajectories. The certified ball and the equal-shear interval above come from the rational and kernel checks. Fable’s separate script was unavailable here. The archived numerical code is our independent reconstruction.
