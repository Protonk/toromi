# Finite states and finite Fourier fields

## Questions and transitions

A finite list enumerates the legal full states. An observation is a function on those states, and a query specifies an answer function. The decoder receives the observation and the query. For a given record, filter the public list and evaluate that query on the survivors. The result is `unattained` for an empty fiber, `value a` if every survivor answers a, and `ambiguous` if two survivors disagree. The criterion and the finite lookup work with arbitrary answer types with decidable equality. Queries may be chosen after the record was retained.

For a deterministic machine, the full-state transition maps the legal list into itself. On a retained record r, test agreement of the function s ↦ retain(step(s)) on all producers of r. Taking retain to be the observation tests updating the observation. Taking it to be the identity tests recovery of the entire next state. A single scalar query tests a weaker promise. The two-state flip in the reviewer has an autonomously updatable constant observation and two different next full states. [Lean](../formal/Toromi/Records.lean) · [Rocq](../rocq/Toromi/Records.v)

## Polynomial operations

A mode is an integer triple with a three-component vector over ℚ+iℚ. The interpretation of a list adds every contribution at each key. Thus concatenation adds fields, even if the lists overlap. `diff` multiplies each coefficient by ikⱼ. `laplacian` includes its explicit viscosity multiplier. `convolution` enumerates the Cartesian product of the two input lists. Its caller supplies the bilinear coefficient operation. The parameter `advect` includes −i, so `nonlinear` is already the **negative** projected advective term. Projection is linear at each key. Applying it before summation gives the same longitudinal subtraction as applying it to the accumulated coefficient. The zero-key projection is the identity.

`rhsRaw` adds diffusion to every projected interaction. `rhs` consolidates equal keys and removes exact zero vectors. To make an inspectable table, visit each key and its negative in order of first appearance. `coeff_compact` proves that this serialization preserves every coefficient. `galerkin` restricts the output to a caller-supplied set of keys. The phase pair's two new conjugate pairs test the distinction.

The finite energy proof can be read one triad at a time. In the zero coefficient of the product, p+q+r=0. Holding the advector at p fixed, exchange q and r. The remaining vector contraction is symmetric and the two multipliers sum to û(p)·(q+r)=−û(p)·p=0. At the receiving key, solenoidality kills the pressure work. Conjugate symmetry identifies the resulting bilinear zero coefficient with Hermitian energy work. The viscous term contributes −νD. The core proves this for inputs whose individual rows are transverse. A separate theorem takes the two executable legality checks and applies the identity to the consolidated polynomial, including lists with duplicate keys. [Lean energy law](../formal/Toromi/Energy.lean) · [Rocq energy law](../rocq/Toromi/Energy.v)

## Certificate version 1

The JSON object has `format` equal to `toromi.phase-pair.v1` and a `states` array in order −1, +1. Each state has its integer `sign`, three tables and eight scalar claims. Every rational is a string in reduced form with positive denominator. Examples include `"0"`, `"-3"` and `"1/2"`. An integer key is a JSON array of three JSON integers. Field and acceleration rows have the form

```json
[[0, 1, 0], ["0", "0"], ["0", "0"], ["0", "1/2"]]
```

This row is the positive y wave of the minus datum. Components are ordered x,y,z and each pair is real part, imaginary part. The `field` and `rhs` lists explicitly contain both signs. The `spectrum` rows contain a key and its rational single-key energy. Coefficient lookups extend an omitted key by zero. The certificate uses unique rows in the library's stated order and compares the complete tables, including lengths.

The scalars `energy`, `dissipation`, `cosine`, `cosine_rate`, `selected_rate`, `new_sine`, `new_sine_rate` and `total_rate` refer respectively to E, D, the selected vertical cosine amplitude, its rate, its energy rate, the vertical sine at (2,1,0), that sine's rate and the total energy rate. Both examiners independently fix the viscosity, signs, named keys, original data and equations. The kernels certify the emitted literals. The short JSON-to-literal translation is inspectable by running the translator, and the mutation tests exercise that correspondence. Each prover independently computes its answer from the data. [Exact input](../experiments/phase-pair/pair.json) · [Lean predicate](../clients/phase-pair/Certificate.lean) · [Rocq predicate](../clients/phase-pair/Certificate.v)
