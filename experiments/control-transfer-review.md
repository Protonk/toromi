# Independent checks of the control and transfer experiments

The two goals use the same unforced equation, normalized spatial measure, and viscosity one. The mathematical checks below start from the datum or from the frozen trial in `collective-transfer/design.md`. The control and construction workers each reviewed the independent argument touching their own line.

## The enstrophy threshold and its boundary

An independent enumeration used radius 50 and rounding unit 2⁻³⁴. For 0 ≤ x,y ≤ 50 and z = 0,2,…,50, omit the origin, set q=x²+y²+z² and add ⌈2³⁴/q²⌉ with multiplicity 2 to the power of the number of nonzero coordinates. The resulting numerator is 146161421612 on 520250 signed keys. At odd radius j the shell has 8j² keys. At the next even radius it has 16(j+1)²+2. The two contributions together cost at most 25/j² for j≥51. The monotone integral test over odd j bounds their tail by 25/51²+25/(2·51). Thus Z≤97886880236803/11171209936896<8.763. Subtracting only 16/5+2/3+3/16 at q=1,2,4 gives Z₄<4.709.

The initial H¹ square is 3. The two Frobenius factors give (4/(3√6))·(1/√2)·(1/2)=1/(3√3) for vortex stretching. The strict gap (199/200)²−89/90 is 409/360000. The full unit-radius ordinary-lattice shell already contributes 6+12/4+8/9=89/9, which exceeds 9. The half-period thus matters to this specific enstrophy argument. The zero output of the squared-strain Fourier convolution matters too. A single nonzero real conjugate pair has a positive mean squared modulus.

An actual fresh state can lose that symmetry at receipt. At clock τ take v=V(τ)+τ⁴ eₓ cos z. Its normalized L² mismatch is τ⁴/√2 and its odd vertical key is nonzero. The published positive witness has mass at most 16, and removing its four-mode offset costs at most 68τ⁴ in the exponential weight. Thus v has mass at most 16+70τ⁴<128. At b=0 the zero-radius spatial enclosure gives exactly a. The A proof remains applicable to the original trajectory through every attained clock and restart. Transferring its parity to all fresh states would fail on this finite polynomial.

For B, the original low/high receipt gives W₋₁(v−u(b))≤41·782/32000⁴+144/2⁶⁵, about 0.538·2⁻⁴⁴. The Gronwall comparison with the **actual shifted trajectory** has amplification bounded by 3²⁵, with 3²⁵/2⁴⁴=847288609443/17592186044416<1/20. For k=e₁, p=e₂, q=e₁−e₂, the transverse inputs e₁ at p and e_z at q attain equality in the symmetrized projected symbol. A better uniform constant there would require more information. A Fourier coefficient crossing zero can invalidate classical differentiation of its modulus. Integrate the coefficientwise inequality on a finite patch and pass by monotone convergence. On compact strong prefixes H³ controls W₁ by Cauchy–Schwarz with the ordinary-lattice fourth-power sum, so the required Wiener norms are continuous. Gronwall can be applied directly to x+(1/20)∫z. The control worker confirmed that their argument uses this integrated interpretation.

## A second control using the three heat shears

There is a shorter route to globality for the two families that does not need the strain identity. It also yields an explicit prospective whole-field error in W₋₁. It uses a new comparison function, with its entire residual priced, and gives its own clock and error. The original enstrophy decay 3 exp(−t/100) still uses the strain argument.

Let f be the fresh unforced solution and take G(s)=exp(sΔ)a. Put r=exp(−s). The two unit-frequency shears have amplitude r and the vertical shear has amplitude r⁴. Their Wiener mass is A=2r+r⁴. In (G·∇)G the three products have disjoint families (±1,±1,0), (±1,0,±2), (0,±1,±2), with all four choices in each. They are transverse to their output frequency. The four individual magnitudes in each family are respectively r²/4, r⁵/4, and r⁵/2. Consequently the complete defect has W₋₁ cost F=r²/√2+3r⁵/√5.

For x=W₋₁(f−G), y=W₀(f−G), z=W₁(f−G), the integrated Fourier inequality gives x′+z≤Ay+y²/2+F, y²≤xz. For every B state including b=T, the mass of v−a is at most 136. Its L² norm is at most 391b⁴+(13/4)b by `NextEstimates.displacement`. The same radius-64 split gives x(0)≤41[391/32000⁴+13/(4·32000)]+136/2⁶⁵<1/100. This also handles a itself. It uses the cubic only at the incoming clock.

On 0≤s≤log 2 choose β=1/100+(21/20)(1−r²)+(2/5)(1−r)² and p=1−β/2−1/100>0. Here β′=(13/10)r²+(4/5)r. While x≤β, Young gives x′+z/100≤A²x/(4p)+F. To verify strict comparison, put Fᵤ=(71/100)r²+(27/20)r⁵ and P=4p(β′−Fᵤ)−A²β. In the basis binom(10,j)Xʲ(1−X)¹⁰⁻ʲ, X=2r−1, the coefficients in ascending order are

    206869/2560000, 327441/3200000, 933871/7200000, 2460611/15360000,
    1810519/9600000, 557573/2688000, 873361/4200000, 292243/1600000,
    1573/12000, 7189/100000, 169/2500.

They sum with the Bernstein weights to P. Their minimum is 169/2500. Integrating the scalar comparison up to a first contact gives x≤β throughout every attained prefix up to log 2. The positive z/100 remainder gives finite ∫z there. Because y²≤xz, this bounds ∫W₀(f)², so the H³ continuation estimate also excludes a finite endpoint before or at log 2. At that time W₋₁(f)≤359/400+1+1/32=1543/800<2. For the full field from this clock the self-interaction alone gives X′+(1−X/2)Z≤0 in the same integrated sense. First exit, Y²≤XZ, and H³ continuation give global existence. The strict bound also survives a small positive increase of the assumed heat-comparison receipt. The control worker reconstructed the residual independently and confirmed the pre-log-2 continuation obligation.

The cap β is a checked error against G for each actual trajectory. The original cubic supplies its signed conclusions on its own window. Lean now checks the finite products and scalar bracket in `GlobalControlHeatTest`, the integrated differential inequality in `GlobalControlTime`, the attained intervals in `GlobalControlWindow`, and H³ continuation in `GlobalControlTransport`. The two intervals cost 218 and 124 in integrated W₀². `GlobalControl.heat_basin_global` covers every legal field with W₋₁(v−a)≤1/100. Its specializations `original_global`, `fresh_global` and `both_witnesses_global` need no extra analytical premise. The radius-50 enumeration above has a second executable in `global-control/independent.py`.

## The fixed low pair and the frozen receiver

For the fixed-J estimate the two-order symbol, finite convolution and orthogonality give a shell source bounded by 2H√r ‖w‖₂‖v‖₂. At viscosity ν the heat integral costs (1−exp(−νH²h))/(νH²); the source bound thus gives √r E_b(1−exp(−νH²h))/(νH). The strict separation matters to identifying everything touching J as mixed. Two low modes e_y cos x and e_z cos y at unit frequency produce coefficient −i e_z/4 at (1,1,0). A receiving shell [1,2) would count it while both mixed and complementary terms vanish. The fixed-J estimate makes no statement about the indirect changes of other modes or the sign of an energy partition.

For the fixed-design data aσ the Leray projection of e_y+e_z at k=(4,2,2) is −(2/3)d, d=(1,−1,−1). The two ordered high-high contributions give iσd/3 at k and its conjugate at −k. Thus the shell has squared initial rate 2/3 and its pairing with the real unit sine test is −σ√(2/3). Mixed modes with the axial partner initially have squared frequency at most 13, below the receiving squared threshold 16. Their integrated contribution at a positive time needs a price. The remaining signed pairing is distinct from kinetic-energy flux. Affine error prices of order 38s² can resolve this sign where the stationary 10s price cannot. These data involve two separate unforced solutions.

There is also an independent bound on the **complete actual** shell. For every attained smooth trajectory with E₀≤3/2 and empty initial receiving shell, Cauchy–Schwarz and projection contraction imply ‖B(f,f)_k‖≤|k|‖f‖₂²≤12 when 4≤|k|<8. The shell fits in the cube [−7,7]³. The full heat formula, even discarding all heat decay, gives

    2‖Q₄ f(h)‖₂ ≤ 24√3375 h < 1416/262144 < 1/64.

This works for every such fresh state whose own interval is attained, without constraining phases, a Taylor jet, or a choice of history. It also works with a nonempty inherited component by adding its critical norm. Both trial seeds are covered. The sharper moving-reference error prices the attribution of the sign. The universal budget already excludes the frozen output amount. The construction worker reproduced this independent bound. A second step with the same η cannot be inferred from either trial.

## Scope after the checks

The strain argument gives a quantitative enstrophy claim for A and compares B with the translated true trajectory. The distinct heat comparison enters a conventional small-data region for the entire fresh family, with a different type of error and without requiring its symmetry. Its global conclusion now reaches the maximal Fourier flow through both of the full-field Wiener and H³ bridges. C concerns a directly attributed velocity increment. D certifies a sign-sensitive finite transfer and a refusal of the specified amplitude on the chosen schedule. The amount a different larger-amplitude or longer scheduled experiment could attain remains open.
