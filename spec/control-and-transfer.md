# Regularity control and one transfer across scales

The common starting revision is `56d3d9bf392a6c838a4255b86a9803b6134ca749`, verified on local and GitHub main. Use the existing normalized torus, viscosity one, and the strong unforced initial-value problem. The following are the four questions fixed before reviewing the candidate proofs.

| Goal | Claim or test | What earns the conclusion |
|---|---|---|
| A | Does the doubled shear exist globally with squared homogeneous enstrophy at most $3e^{-t/100}$? | Prove half-period invariance, the strict strain estimate on its Fourier lattice, and continuation on the existing maximal flow. Price the infinite tail. |
| B | Is every admissible fresh field with convergent exponential Fourier mass at most 128 and distance at most $391b^4$ from the cubic, $0\le b\le T$, global? | Compare its own solution with the time translate of the actual shear. Supply absolute convergence, the perturbation bootstrap and the continuation criterion. Include fields without the half-period symmetry. |
| C | How large a shell velocity increment can the two ordered interactions touching a fixed finite low set supply? | Keep the entire heat-integrated mixed vector, the signed cardinality, physical duration, energy cost and the upper and lower shell edges. |
| D | Can the frozen three-wave configurations reach critically weighted shell amplitude $1/64$ from scale 2 to scale 4 by $2^{-18}$? | Give the full inherited, direct, complementary and total account on each field's own unforced interval. A proved upper bound below the target decides the test. |

The supplied folder preserves the original working note, programs and expected outputs. Both programs reproduce those outputs at the common baseline. A finite enumeration and a snapshot calculation have their stated finite meanings. The reviewed derivations, corrected hypotheses, public Lean statements and independent reproductions belong with the corresponding experiments. [Supplied material](../toromi_next_assignment/README.md) · [Frozen shell design](../experiments/collective-transfer/design.md)

The existing manuscript assigns three arguments to paper in its coverage table. The corresponding Lean deliverables are the normalized physical stress pairings for the two tests, the shifted-cubic proof on the witness IVPs, and the single call from the first clock to the terminal clock with mass ceiling 32.
