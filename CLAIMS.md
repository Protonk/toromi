# Claims and evidence

The quantifiers and inputs in the two columns below are part of each claim. `formal/Audit.lean` and `rocq/Audit.v` print the exact types and assumption reports. Each declaration below is relative to the namespace or logical root `Toromi`. The last table records the steps still on paper or open. [Lean audit](formal/Audit.lean) · [Rocq audit](rocq/Audit.v)

## Finite records and fields

| Statement and operative hypotheses | Lean | Rocq | Evidence |
|---|---|---|---|
| At a record r and query q, lookup returns a iff r is attained and every legal producer needs a. An unattained record has its own verdict. Legal states are a finite list. The observation and answer have decidable equality. | Records.lookup_iff, Records.unattained_iff | Records.lookup_iff, Records.unattained_iff | Both kernels |
| A decoder given only (record,query) exists exactly when every two legal producers of the same record agree on every query. | Records.decoder_iff_same_answers | Records.decoder_iff_same_answers | Both kernels |
| For a deterministic step closed on its legal list, updateTest succeeds iff equal observations imply equal retained values after the step. Choose the retained value to be the next observation, one answer, or the full state. | Records.update_iff, Client.update_trial | Records.update_iff, Client.Review.update_trial | Both kernels. The flip control distinguishes next observation from next state |
| For all lattice keys, Leray produces a transverse vector, fixes a transverse vector, is idempotent and additive, and contributes zero pressure work against a transverse receiver. P₀=I by definition. | leray_transverse, leray_fixes, leray_idempotent, leray_linear, pressure_work | Algebra, same five names | Both kernels |
| Conjugately paired inputs give conjugately paired projected or advective terms after key reversal. Grouping and projecting commute at every key. | paired_leray, paired_advect, coeff_project | Algebra.paired_leray, Algebra.paired_advect, Admissible.coeff_project | Both kernels |
| Consolidation preserves every coefficient for arbitrary lists, including duplicates. Concatenation sums coefficients and the viscous multiplier is −ν times the squared length of k. | coeff_compact, coeff_add, coeff_laplacian | Energy, same three names | Both kernels |
| The full RHS has conjugate symmetry when mirroring the input rows permutes their multiset. It is transverse if each input coefficient is transverse and has zero mean if each input row is transverse. No mean-zero hypothesis is needed for the derivative's zero mode. | rhs_real, rhs_transverse, rhs_mean_zero | Admissible, same three names | Both kernels |
| For transverse input rows the bilinear zero-frequency nonlinear work vanishes. For a real polynomial this is the Hermitian energy rate. For every rational ν the full instantaneous rate is −νD. | nonlinear_work_zero, energyRate_eq_meanWork, nonlinear_energy_cancel, energy_identity | Energy, same four names | Both kernels. The physical target uses ν>0 |
| A finite list passing the reality and solenoidality tests satisfies the energy identity when consolidated. The full RHS of that consolidated input passes reality, transversality and zero-mean checks. This covers duplicate keys with mutually cancelling longitudinal parts. | real_iff, solenoidal_iff, compact_solenoidal, checked_energy_identity, checked_rhs | Admissible, same five names | Both kernels |
| At k=(1,1,0), P applied to eₓ gives (1/2,−1/2,0). An imaginary advector gives a positive real vertical interaction in the separate bilinear-dot test. | Client.projection_trial | Client.Review.projection_trial | Both kernels. This exercises pressure outside the triangular family. |

Lean uses `Rat` (ℚ) and Rocq uses canonical rationals `Qc`. Lean uses a `DecidableEq` instance and Rocq takes the equality decisions as explicit parameters. Both quantify over every member of the supplied legal list, every represented query and every signed lattice key in the all-key statements. The finite proofs require no hypothesis about the existence of a fluid solution.

## Phase-pair claims

The family is exactly σ∈{−1,+1} with the three displayed trigonometric terms, ν=1, the 2π-period convention and volume-normalized averages. In both implementations `false` selects minus and `true` selects plus. Modes away from the listed rows are zero.

| Statement | Lean | Rocq | Evidence |
|---|---|---|---|
| Real, transverse, mean-zero inputs with E=33/2, D=67/2, c=1 and initial new sine amplitude zero. | PhasePair.initial | PhasePair.initial | Both kernels, exact coefficients. Smoothness follows from trigonometric synthesis. |
| The signed energy tables coincide, and the energies agree for **every** k∈ℤ³, including unlisted keys. | PhasePair.spectrum_eq, PhasePair.energyAt_eq | PhasePair.spectrum_eq, PhasePair.energyAt_eq | Both kernels |
| The unforced RHS equals the entire specified ten-row array. The generated sine at (2,1,0) has amplitude derivative 4 and the new cosine at (1,−1,0) has amplitude derivative −4σ. | PhasePair.rhs_eq, PhasePair.rates | PhasePair.rhs_eq, PhasePair.rates | Both kernels |
| Selected cosine amplitude rates (minus,plus) are (2,−6). The paired cosine energy rates are (1,−3), with viscous part −1 and nonlinear parts (2,−2). The total rate is −67/2 in both runs. | PhasePair.rates, PhasePair.split_rate | PhasePair.rates, PhasePair.split_rate | Both kernels on coefficients. The normalized physical integrals are also checked in Lean. |
| A decoder of the spectrum alone for this selected rate is impossible. | PhasePair.no_spectrum_decoder, PhasePair.no_pointwise_decoder | PhasePair.no_spectrum_decoder, PhasePair.no_extensional_decoder | Refuted sufficiency, by both kernels. The sparse ordered record is identical. For a function-valued spectrum Rocq explicitly assumes the reader respects pointwise equality. Lean derives the same substitution by function extensionality. |
| On the promised pair, one sign bit resolves the selected rate, zero additional bits cannot, and an unattained observation is detected. | PhasePair.sign_bit, Client.lookup_trial, PhasePair.no_spectrum_decoder | PhasePair.sign_bit, Client.Review.lookup_trial, PhasePair.no_spectrum_decoder | Both kernels. There is no continuation claim for a larger family. |
| Both literal certificate states pass. Each of the four specified corruptions of minus fails while plus passes. | Client.certificate_ok, Client.corrupted_minus on each fixture | Client.Review.certificate_ok, Client.Rejection.corrupted_minus on each fixture | Both kernels on freshly translated literals, with independent public predicates. The Python rational result is an additional exact computation. |

## Analytic interpretation, continuations and external claims

Lean's names below lie under `Toromi.Interpretation`. The Rocq library in this edition covers finite rational arithmetic and the record logic.

| Claim and hypotheses | Lean declaration | Rocq declaration | Evidence |
|---|---|---|---|
| The two input lists synthesize component by component to the stated smooth real trigonometric velocities, and the complete outputs synthesize to their physical spatial RHS for ν=1. | input_synthesis, shear_laplacian, vertical_rhs, gradient_synthesis, rhs_synthesis | — | Lean kernel |
| For **any finite list**, any component and signed integer key, the three normalized integrals of the synthesis against exp(−ik·x) recover the embedded rational coefficient. | fourierCoeff_synth | — | Lean kernel |
| For differentiable y and z periodic pressure slices and a triangular history satisfying the two initial momentum equations with the given initial functions, the right time derivatives are −8 cos x and the displayed vertical output. | triangular_initial_acceleration | — | Conditional theorem, Lean kernel. The pressure terms are explicit in the hypotheses. |
| Integrating the actual vertical Δb−a bᵧ yields the computed RHS coefficient at every key and gives cosine rates 2/−6 and new sine rate 4. The physical kinetic, gradient and instantaneous work integrals are 33/2, 67/2 and −67/2. | vertical_acceleration_coefficient, acceleration_amplitudes, physical_totals | — | Lean kernel |
| For a smooth periodic evolution, differentiating its Fourier reading or energy at zero gives the corresponding integral of the derivative. The selected cosine energy has derivative c ċ/2. | — | — | Paper, by uniform convergence of the right difference quotient on the compact domain and the chain rule |
| For smooth periodic triangular data and ν>0 there is one global smooth triangular solution, unique among smooth solutions on each common interval. Constant pressure is admissible. | — | — | Paper, by heat flow, scalar estimates, approximation and uniqueness. Phase-sensitive transfer as a sufficient singularity criterion is refuted by these regular data. |
| The mixed second derivative for the cyclic unequal-frequency shears survives projection, while the equal-frequency control cancels. | — | — | Desk derivation and exact rational cross-check in the second review. Proposed next kernel experiment |
| A single smooth mean-zero periodic datum for the unforced target loses regularity in finite time. | — | — | Principal construction question. Toromi has no example or obstruction settling it. The whole-space problem is separate. |
| The Alpöge–Buckmaster preprint claims unforced breakdown. Its formal profile implication and the computation needed to supply its numerical hypothesis have separate verification requirements. | — | — | External claim at the recorded revision. Its verification dependencies are listed in the source register. |

There are no numerical time-integration claims in this edition. [Full analytic boundary](notes/analytic-bridge.md) · [Regularity and successor calculation](notes/review.md) · [External source status](sources/README.md)
