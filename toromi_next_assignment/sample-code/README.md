# Running the supplied probes

From this directory, with Python 3:

```sh
python3 toromi_global_control.py
python3 shell_route_probe.py
```

`expected-output.txt` records an actual run of both programs during preparation of this packet. Neither requires Toromi, external packages, or network access. Neither modifies any repository.

## Global control probe

The original checker accompanies the working note in `../goals/03-global-control-working-note.md`. It enumerates the finite half-period lattice box in two ways and checks the strict rational scalar margins. The analytical shell tail, strain identity, bootstrap, and continuation argument remain mathematical obligations. Do not cite this program's output as kernel verification of a PDE theorem.

## Shell-route probe

This is a separate exact-arithmetic snapshot experiment designed for this handoff. It uses real rational Fourier coefficients with conjugate symmetry, so the instantaneous projected advection has purely imaginary coefficients. It stores the real vector R(k) with B_hat(k)=-i R(k). This is only a convenience for this experiment, not a general representation of a time-dependent field.

The two fields share a background at ±(1,0,0), an input pair at ±(7,4,4), and the entire modewise energy spectrum. The sign of one of the two other pairs changes. The shell is 8≤|k|<16. At (8,4,4), the raw signed receiver -Im((1,-1,-1)·B_hat) reads 5/2 from the direct background part in both snapshots, while the complementary interaction reads +4 or −4. Consequently the full rates have opposite signs. This receiver is not normalized to unit norm; the numerical readings are not the critical shell threshold in Goal D.

The script forms every ordered product before selecting a shell, projects the output, checks the exact low-low/mixed/complement decomposition, and checks the squared instantaneous mixed-source bound. It is an illustrative finite test of the partition, not a proof of the infinite Young inequality or of the integrated Duhamel bound. It does not advance either fluid, check a residual, or claim a persistent rate. It is intentionally independent of Toromi's shared Fourier core; reproduce any useful result using the actual kernel conventions before making it a public client.

The next experiment is not obliged to use these particular keys or amplitudes. It should earn its own target and compare the signed collective contribution, direct contribution and inherited heat on the same actual trajectory.
