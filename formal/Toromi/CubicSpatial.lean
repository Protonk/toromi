import Toromi.ObservablePairing
import Toromi.NextReceiverDerivative
import Toromi.TorusPressure

namespace Toromi.CubicSpatial
open Sobolev PeriodicStability SuccessorProcedure TorusSeries ObservablePairing
open ThirdInput SignedObservable FixedReceiver
noncomputable section

private theorem absolute (v : State) : Summable (profile 0 v.val) :=
  (OpeningWeight.sobolev_fourier 0 v.val v.property.1.1
    (lower_order v.property.1.1 (by decide) v.property.2)).1

private theorem converges (u v : State) (k : Lattice) : Summable (advectTerm u.val v.val k) :=
  convolution_converges (lower_order u.property.1.1 (by decide) u.property.2)
    (lower_order v.property.1.1 (by decide) v.property.2) k

private theorem transverse_n : inner ℂ direction (freq n) = 0 := by
  norm_num [direction,n,freq,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Matrix.cons_val_two]

/-- The two real unit tests, evaluated using the normalized torus mean. -/
theorem cosine_reading (v : State) :
    mean (fun x => (velocity v.val 1 x-velocity v.val 2 x)*(Real.cos (angle n x) : ℂ)) =
      ((v.val n 1)-(v.val n 2)).re := by
  rw [←CubicReference.direction_read,←spatial_pair n direction v.val v.property.1.2.1 (absolute v)]
  apply congrArg mean
  funext x
  have rexp : (character n x).re = Real.cos (angle n x) := by
    rw [character,mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_re _
  simp [Fin.sum_univ_three,direction,waveTest,rexp,Matrix.cons_val_two,sub_eq_add_neg,add_mul]

theorem sine_reading (v : State) :
    mean (fun x => (velocity v.val 1 x-velocity v.val 2 x)*(Real.sin (angle NextReceiver.m x) : ℂ)) =
      NextReceiver.Y (v.val NextReceiver.m) := by
  change _ = quadrature NextReceiver.test _
  rw [←spatial_pair _ _ v.val v.property.1.2.1 (absolute v)]
  apply congrArg mean
  funext x
  have im : (character NextReceiver.m x).im = Real.sin (angle NextReceiver.m x) := by
    rw [character,mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_im _
  simp [Fin.sum_univ_three,NextReceiver.test,FixedReceiver.test,waveTest,Complex.mul_re,im,
    Matrix.cons_val_two,sub_eq_add_neg,add_mul]

/-- Both ordered slots are explicit. The pairing uses normalized spatial volume
and the complete pressure-projected bilinear field of the two H⁵ states. -/
theorem cosine_stress (u v : State) :
    mean (fun x => (2*velocity u.val 0 x+2*velocity u.val 1 x+2*velocity u.val 2 x)*
      (velocity v.val 1 x-velocity v.val 2 x)*(-(Real.sin (angle n x) : ℂ))) =
    quadrature direction (bilinear u.val v.val n) := by
  have eq := stress_pair n Complex.I ![2,2,2] ![0,1,-1] u.val v.val u.property.1.2.1
    v.property.1.2.1 (absolute u) (absolute v)
  norm_num [negative_sine_wave,Fin.sum_univ_three,Matrix.cons_val_two] at eq
  rw [projected_work n direction transverse_n _ _ u.property.1.2.2 (converges u v n)]
  convert eq using 2
  · funext x
    push_cast
    ring
  · apply tsum_congr
    intro p
    simp [work,n,direction,freq,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,
      Matrix.cons_val_two,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    ring

/-- For the sine test the spatial derivative is a cosine, with the opposite
quadrature at m. Specializing the two slots to v gives its full work F(v). -/
theorem sine_stress (u v : State) :
    mean (fun x => (3*velocity u.val 0 x+2*velocity u.val 1 x+2*velocity u.val 2 x)*
      (velocity v.val 1 x-velocity v.val 2 x)*(Real.cos (angle NextReceiver.m x) : ℂ)) =
    NextReceiver.Y (bilinear u.val v.val NextReceiver.m) := by
  have eq := stress_pair NextReceiver.m 1 ![3,2,2] ![0,1,-1] u.val v.val u.property.1.2.1
    v.property.1.2.1 (absolute u) (absolute v)
  norm_num [cosine_wave,Fin.sum_univ_three,Matrix.cons_val_two] at eq
  change _ = quadrature NextReceiver.test _
  rw [projected_work _ _ NextReceiver.perpendicular _ _ u.property.1.2.2 (converges u v _)]
  convert eq using 2
  · funext x
    push_cast
    ring
  · apply tsum_congr
    intro p
    simp [work,NextReceiver.m,NextReceiver.test,FixedReceiver.test,freq,PiLp.inner_apply,
      RCLike.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    ring

/-- The physical polarization at the original background includes the derivative
in each ordered slot. Its sum is the linear functional used at the next receiver. -/
theorem sine_linear (v : State) :
    let a := CubicReference.ref 0
    let testWork (u w : Coeffs) := mean (fun x =>
      (3*velocity u 0 x+2*velocity u 1 x+2*velocity u 2 x)*
      (velocity w 1 x-velocity w 2 x)*(Real.cos (angle NextReceiver.m x) : ℂ))
    testWork a v.val + testWork v.val a = NextReceiver.linear v.val := by
  let a : State := ⟨CubicReference.ref 0,CubicReference.reference_admissible 0,CubicReference.reference_regular 5 0⟩
  exact congrArg₂ (·+·) (sine_stress a v) (sine_stress v a)

/-- The pressure gradient integrates to zero against every real transverse plane
wave Re(w exp(ik·x)), including either signed test of the paper. -/
theorem pressure_pairing (v : State) (k : Lattice) (w : CVec) (perp : inner ℂ w (freq k)=0) :
    mean (fun x => ∑ j, dx j (series (TorusPressure.pressure v.val)) x * waveTest k (w j) x) = 0 := by
  let p := TorusPressure.pressure v.val
  let g (q : Lattice) : CVec := (Complex.I*p q) • freq q
  have coord (q : Lattice) (j : Fin 3) : g q j = symbol j q*p q := by
    change (Complex.I*p q)*freq q j = _
    have coordq : freq q j = (vector q j : ℝ) := by fin_cases j <;> simp [freq,vector]
    rw [coordq,symbol]; ring
  have realg (q : Lattice) : g (-q) = conjVec (g q) := by
    ext j
    change g (-q) j = star (g q j)
    rw [coord,coord]
    simp only [p,TorusPressure.pressure_neg v.property.1 v.property.2,star_mul,symbol]
    have neg : vector (-q) j = -vector q j := by fin_cases j <;> simp [vector]
    rw [neg]
    simp
    ring
  have summ : Summable (profile 0 g) := by
    have len (q : Lattice) : ‖freq q‖ = length q := by
      simp [length,freq,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Complex.norm_intCast]
    apply (TorusPressure.summable_pressure_one v.property.1 v.property.2).congr
    intro q
    simp [profile,g,norm_smul,len,p,mul_comm]
  have synth (j : Fin 3) (x : Point) : dx j (series p) x = velocity g j x := by
    change dx j (series (TorusPressure.pressure v.val)) x = series (fun q => g q j) x
    rw [TorusPressure.physical_gradient v.property.1 v.property.2]
    simp_rw [coord]
    rfl
  change mean (fun x => ∑ j, dx j (series p) x * waveTest k (w j) x) = 0
  simp_rw [synth]
  rw [spatial_pair k w g realg summ]
  change (inner ℂ w ((Complex.I*p k) • freq k)).re = _
  simp [inner_smul_right,perp]

end
end Toromi.CubicSpatial
