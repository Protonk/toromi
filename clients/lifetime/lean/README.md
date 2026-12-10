# An external Lean client for the lifetime observable

This package imports `Toromi.LifetimeGlobal` from the public Git dependency in its Lake manifest. Its dependency lives in the `formal` subdirectory at revision `2dcc61e69c692baa6534aa0bf616aac50f04ec4c`. The toolchain file selects Lean 4.33.1.

With elan installed, copy this directory anywhere and run the following from the copy. The first command fetches the pinned sources and Mathlib's precompiled dependencies.

```sh
lake update
lake build
```

The client supplies both signed modes of the unit-amplitude velocity field e₃ cos(3x+4y). Their lengths are 5, their coefficient norms are 1/2, and the full quadratic Fourier convolution vanishes. `inverse_mass` computes the inverse-length Wiener norm as 1/5. Applying the imported small-entry theorem gives the lower bound exp(−2/5) and global existence.

The stronger theorem `LifetimeClient.observable_exact` gives exp(−1/50). The client proves the explicit heat path solves the full unforced equation, identifies it with the maximal Fourier history by strong uniqueness, and computes the action (1−exp(−50t))/50 at every nonnegative time. It then evaluates the infimum over attained prefix weights. Signed keys, physical time, viscosity and the normalization agree with the library conventions.
