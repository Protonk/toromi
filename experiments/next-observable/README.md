# From the cosine at (2,2,2) to the sine at (3,2,2)

Start from the unforced shear $a=(\cos 2z,\cos x,\cos y)$ on the $2\pi$ torus, with normalized volume and viscosity one. Use the same cubic $V$ and reference clock as the cosine calculation. Write $n=(2,2,2)$, $m=n+e_1$, $p=m+e_1$, $c=(0,1,-1)$, $\tau=2^{-15}$, $d=\tau^3$ and $T=\tau+d$. The two physical tests are $\psi_n=c\cos(n\cdot x)$ and $\chi=c\sin(m\cdot x)$. For $N(v)=-\Pi[(v\cdot\nabla)v]$, let $P=\langle\psi_n,v\rangle$, $S=\langle\psi_n,N(v)\rangle$, $Y=\langle\chi,v\rangle$ and $F=\langle\chi,N(v)\rangle$. Then $Y=\operatorname{Im}(\hat v_z(m)-\hat v_y(m))$ and $Y'+17Y=F$. [Paper, §§5–7 and Appendix B](../../paper/signed-fourier-observable.pdf)

## What two new starts establish

At clock $\tau$ and mass ceiling 16, take $v_\pm=V(\tau)+\tau^4(\psi_n/32\pm\psi_p/8)$. Both satisfy the incoming cosine record, have mass below 9, identical spectra and the same full coefficient at $n$. They have the same $P,S,Y$ and the same normalized distance $\sqrt{17}\,\tau^4/32$ from $V(\tau)$. For their own actual solutions, $\pm F(u_\pm(s))\ge\tau^4/16$ and $\pm Y(u_\pm(s))\ge s\tau^4/32$ for $0\le s\le d$. At receipt $Y=0$, so the nonlinear rate equals the full time derivative of the reading. At later times the derivative includes the heat term. The pair at $p$ enters only the two initial witnesses. [Receipt and signs](../../formal/Toromi/NextWitness.lean) · [Spectral obstruction](../../formal/Toromi/NextWitnessSpectrum.lean) · [Persistence](../../formal/Toromi/NextWitnessWindow.lean)

## What a new recipient uses

Let $A_\chi=\operatorname{sym}\nabla\chi$, $w=\Pi(2A_\chi a)$ and $L(v)=\langle w,v\rangle=DF(a)[v]$. The reference is zero on the six conjugate pairs of $w$. It still has the large partner at $e_1$.

At an absolute clock $b$, add $\|v-V(b)\|_2\le27b^4$ and $L(v)\ge(1151/16128)b^4-642b^5$ to the old record. On the old mass and horizon conditions the new receipt returns both conditions at $r=b+s$. It gives $F(u_v(s))\ge r^4/20$ and $Y(u_v(s))-e^{-17s}Y(v)\ge (r^5-b^5)/200$. With $Y(v)\ge b^5/200$ the stronger bound $Y(u_v(s))\ge r^5/200$ follows by scalar comparison. An optional upper comparison with $Jw$, where $J$ flips just $\pm n$, gives $F(Ju_v(s))\le-r^4/1024$. The original shear supplies both comparisons from zero. The check on $J$ evaluates the same quadratic map on a changed snapshot. The clocks schedule observations on unforced solutions. [Differential](../../formal/Toromi/NextDifferential.lean) · [Signed propagation](../../formal/Toromi/NextTestFlow.lean) · [Public results](../../formal/Toromi/NextHandoff.lean)

## Reproduction and coverage

Run at the repository root.

```sh
python3 experiments/next-observable/reproduce.py
ulimit -Sn 16384
LEAN_NUM_THREADS=2 ./scripts/check.sh
```

The native calculation builds all cubic jets and residuals through degree six. It computes the complete projected convolution and independently contracts the weak stress on the receiving Fourier fibre. It checks the projected derivative against the three projected coordinate directions at each output key, the two signed residual tables, both spectra, and the rational prices for the shifted-cubic witness proof. It also computes all three residual layers of the affine comparison used in Lean. The public check stores the output in `next-observable-arithmetic.txt`.

Lean checks the new finite identities, the old-record obstruction, persistence on the two witness flows, and both original-history and conditional fresh conclusions. For each witness Lean checks the shifted cubic used in the manuscript, its full residual and its normalized spatial error. The independently priced affine curve with slope $V'(\tau)$ yields the same signed inequalities. Rocq coverage remains the paired cubic certificate and constructive-real margin at $n$. [Shifted-cubic proof](../../formal/Toromi/ShiftedWitness.lean) · [Spatial estimates](../../formal/Toromi/ShiftedWitnessSpatial.lean) · [Claim ledger](../../CLAIMS.md) · [Exact reproducer](reproduce.py) · [Original affine replay](proof-report.txt) · [Public replay including the shifted cubic](../control-transfer-report.md#public-kernel-replay)
