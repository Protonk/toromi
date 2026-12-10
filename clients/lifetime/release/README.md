# A release client for finite measurements and charged joins

This standalone Lake package depends on the public Git revision
`c1258018e114ac07fa47d59177960b0be97b69b0` of Toromi, with its Lean
package in `formal`. Copy this directory to a new location. With elan
installed, run the following in the copy. The first command fetches
Mathlib's precompiled dependencies. The manifest pins their revisions.

```sh
lake exe cache get
lake build
```

`MeasuredShear.global_from_readings` accepts any admissible velocity, a
positive integer covering degree, a measured Fourier cube and the two
H⁵ tail budgets. The reference is the heat shear of amplitude and
frequency both equal to the covering degree. If the measured discrepancy
plus the two tail budgets is less than exp(−1/2)/3, the theorem certifies
global existence of the measured velocity.

`MeasuredShear.free_join_rejected` tests the degree-two reference at
physical time log(2)/4. Its prefix weight is exp(−3/8), its lifetime
observable is exp(−1/2), and the zero field has value one. Lean proves
that substituting zero at that time with a free join gives a false
equality.
