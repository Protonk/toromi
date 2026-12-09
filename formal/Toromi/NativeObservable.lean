import Toromi.OpeningObservable
import Toromi.ObservablePairing

namespace Toromi.NativeObservable
open Sobolev PeriodicStability TorusSeries TorusParseval FixedReceiver SuccessorProcedure Set MeasureTheory
open ObservablePairing SignedObservable OpeningObservable
noncomputable section

def Q (a : Coeffs) := mean (fun x => ∑ j, velocity a j x * waveTest key (test j) x)
def F (a : Coeffs) := mean (fun x => (velocity a 0 x+2*velocity a 1 x+2*velocity a 2 x)*
  (velocity a 2 x-velocity a 1 x)*(Real.cos (angle key x):ℂ))
def norm2 (a : Coeffs) := Real.sqrt (spatialSquare (velocity a))
def error2 (a b : Coeffs) := Real.sqrt (spatialSquare (fun j x => velocity a j x-velocity b j x))

private theorem absolute0 (v : State) : Summable (profile 0 v.val) :=
  (OpeningWeight.sobolev_fourier 0 v.val v.property.1.1 (lower_order v.property.1.1 (by decide) v.property.2)).1

theorem reading_eq (v : State) : Q v.val = read (v.val key) :=
  (spatial_pair key test v.val v.property.1.2.1 (absolute0 v)).trans (read_inner _)

theorem force_eq (v : State) : F v.val = read (bilinear v.val v.val key) :=
  weak_work v.val v.property.1 (absolute0 v) (convolution_converges
    (lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2)
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2) key)

theorem norms (a b : State) : norm2 b.val = l2 b.val ∧ error2 a.val b.val = l2 (a.val-b.val) := by
  constructor
  · rw [norm2,parseval _ b.property.1.2.1 (absolute0 b)]
    exact Real.sqrt_sq (show 0 ≤ l2 _ from Real.sqrt_nonneg _)
  · rw [error2,difference _ _ (SuccessorStrong.admissible_sub a.property.1 b.property.1).2.1
      (absolute0 a) (absolute0 b)]
    exact Real.sqrt_sq (show 0 ≤ l2 _ from Real.sqrt_nonneg _)

/-- Without using the equation, the real conjugate pair gives the unit operator
norm for the fixed reading. The two old signed witnesses attain this bound. -/
theorem direct (e : Coeffs) (sym : ∀ p, e (-p) = conjVec (e p)) (hs : squareSummable e) :
    |read (e key)| ≤ l2 e := by
  have conjNorm (z : CVec) : ‖conjVec z‖^2 = ‖z‖^2 := by
    simp [EuclideanSpace.norm_sq_eq,conjVec]
  have cost := hs.sum_le_tsum {key,-key} (fun k _ => sq_nonneg ‖e k‖)
  have ne : key ≠ -key := by decide
  simp only [Finset.sum_insert (by simpa using ne : key ∉ ({-key}:Finset Lattice)),
    Finset.sum_singleton,sym key,conjNorm] at cost
  have total : l2 e ^ 2 = ∑' k, ‖e k‖^2 := Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))
  have tn : ‖test‖^2 = 2 := by norm_num [test,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  have point : |read (e key)| ≤ ‖test‖*‖e key‖ := by
    rw [←read_inner]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)
  have square := pow_le_pow_left₀ (abs_nonneg _) point 2
  rw [mul_pow,tn] at square
  have bound : |read (e key)|^2 ≤ l2 e^2 := by rw [total]; linarith only [square,cost]
  exact (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ l2 e from Real.sqrt_nonneg _)).mp bound

theorem endpoint_enclosure (a b : State) : |Q a.val-Q b.val| ≤ error2 a.val b.val := by
  have sub := SuccessorStrong.regular_sub (lower_order a.property.1.1 (by decide : 0 ≤ 5) a.property.2)
    (lower_order b.property.1.1 (by decide : 0 ≤ 5) b.property.2)
  have sq : squareSummable (a.val-b.val) := by
    simpa only [squareSummable,regular,profile,pow_zero,one_mul] using sub
  have diff := direct _ (SuccessorStrong.admissible_sub a.property.1 b.property.1).2.1 sq
  rw [reading_eq,reading_eq,(norms a b).2]
  simpa only [←fixed_read,Pi.sub_apply,map_sub] using diff

theorem equation (v : State) {t : ℝ} (t0 : 0 ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    HasDerivWithinAt (fun x => Q (PeriodicIVP.flow.value v x).val)
      (-9*Q (PeriodicIVP.flow.value v t).val+F (PeriodicIVP.flow.value v t).val) (Ici t) t := by
  have d := (quadrature test).hasFDerivAt.comp_hasDerivWithinAt t
    (OpeningWeight.coefficient_right PeriodicIVP.flow v key t0 live)
  change HasDerivWithinAt (fun x => quadrature test ((PeriodicIVP.flow.value v x).val key))
    (quadrature test (vectorField 1 (PeriodicIVP.flow.value v t).val key)) (Ici t) t at d
  simp only [vectorField,one_smul,PeriodicStability.laplacian,map_add,map_smul,smul_eq_mul,fixed_geometry.1,
    fixed_read] at d
  norm_num at d
  simpa only [reading_eq,force_eq,neg_mul] using d

/-- Native form for the specified sine test. All three spatial quantities are
normalized torus integrals. Each reference value is admissible and H⁵, with
no obligation that the reference solve a second equation. -/
theorem lower (v : State) {start T : ℝ} (h0 : 0 ≤ start) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (start+T)) (V : ℝ → State) (B E : ℝ → ℝ)
    (size : ∀ r ∈ Icc 0 T, norm2 (V r).val ≤ B r)
    (close : ∀ r ∈ Icc 0 T, error2 (PeriodicIVP.flow.value v (start+r)).val (V r).val ≤ E r)
    (integrable : IntervalIntegrable (fun r => Real.exp (-9*(T-r))*
      (F (V r).val-(9/2)*(2*B r+E r)*E r)) volume 0 T) :
    (∫ r in (0:ℝ)..T, Real.exp (-9*(T-r))*(F (V r).val-(9/2)*(2*B r+E r)*E r)) ≤
      Q (PeriodicIVP.flow.value v (start+T)).val - Real.exp (-9*T)*Q (PeriodicIVP.flow.value v start).val := by
  have clock (x : ℝ) : -x*length key^2 = -9*x := by rw [fixed_geometry.1]; ring
  have eq (r : ℝ) : quadrature test (bilinear (V r).val (V r).val key) = F (V r).val :=
    (fixed_read _).trans (force_eq _).symm
  have h := reference_lower v key test fixed_geometry.2.1 fixed_geometry.2.2 h0 hT live
    (fun x => (V x).val) B E (fun r _ => (V r).property)
    (fun r hr => (norms (V r) (V r)).1 ▸ size r hr)
    (fun r hr => (norms _ _).2 ▸ close r hr)
    (by simpa only [clock,eq] using integrable)
  simpa only [clock,eq,fixed_read,reading_eq] using h

/-- Applying the opening and handoff results to the spatial pairing of the same velocity. -/
theorem original_opening {t : ℝ} (time : t ∈ Icc 0 SuccessorBudget.tau) :
    t^3/192 ≤ Q (DoubledShear.u t).val := by
  simpa only [reading_eq,DoubledShear.observed,DoubledShear.coefficient_eq,FixedReceiver.read] using opening time

theorem original_gain {s : ℝ} (pos : 0 < s) (within : s ≤ SuccessorBudget.duration) :
    s*SuccessorBudget.tau^2/64 ≤ Q (DoubledShear.u (SuccessorBudget.tau+s)).val -
      Real.exp (-9*s)*Q (DoubledShear.u SuccessorBudget.tau).val := by
  simpa only [reading_eq,DoubledShear.observed,DoubledShear.coefficient_eq,FixedReceiver.read] using
    (DoubledShear.receiver pos within).2

/-- The actual pointwise gradient of the real sine test has a rank-one
Fréchet derivative with a bound in Euclidean operator norm. -/
def polarization : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0,-1,1]
def phi (x : EuclideanSpace ℝ (Fin 3)) := Real.sin (inner ℝ (vector key) x) • polarization

theorem geometry (x : EuclideanSpace ℝ (Fin 3)) : ‖fderiv ℝ phi x‖ ≤ 3*Real.sqrt 2 ∧
    3*Real.sqrt 2 < 9/2 := by
  have h := ((innerSL ℝ (vector key)).hasFDerivAt (x := x)).sin.smul_const polarization
  have pn : ‖polarization‖ = Real.sqrt 2 := by
    norm_num [polarization,EuclideanSpace.norm_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  constructor
  · change ‖fderiv ℝ (fun y => Real.sin ((innerSL ℝ (vector key)) y) • polarization) x‖ ≤ _
    rw [h.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    simp only [ContinuousLinearMap.smulRight_apply,smul_apply,innerSL_apply_apply,
      smul_eq_mul,norm_smul,norm_mul,pn]
    have dot := norm_inner_le_norm (𝕜 := ℝ) (vector key) y
    have len : ‖vector key‖ = 3 := fixed_geometry.1
    rw [len] at dot
    have cosle : ‖Real.cos (inner ℝ (vector key) x)‖ ≤ 1 := abs_le.mpr
      ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    calc _ ≤ (1*(3*‖y‖))*Real.sqrt 2 := by gcongr
         _ = _ := by ring
  · nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

private theorem phase_deriv (x : Point) (j : Fin 3) :
    HasDerivAt (fun t => angle key (line x j t)) (vector key j) 0 := by
  have shift (t : ℝ) : angle key (line x j t) = angle key x + vector key j*t := by
    simp [angle,line,mul_add,Finset.sum_add_distrib,mul_ite]
  simp_rw [shift]
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul (vector key j)).const_add (angle key x))

private theorem sin_partial (c : ℂ) (j : Fin 3) (x : Point) :
    dx j (fun p => c*(Real.sin (angle key p):ℂ)) x =
      (c*(vector key j:ℂ))*(Real.cos (angle key x):ℂ) := by
  have d := (((phase_deriv x j).sin).ofReal_comp.const_mul c).deriv
  have atZero : line x j 0 = x := by ext i; simp [line]
  simp only [atZero,Complex.ofReal_mul] at d
  exact d.trans (by ring)

private theorem cos_partial (c : ℂ) (j : Fin 3) (x : Point) :
    dx j (fun p => c*(Real.cos (angle key p):ℂ)) x =
      -(c*(vector key j:ℂ))*(Real.sin (angle key x):ℂ) := by
  have d := (((phase_deriv x j).cos).ofReal_comp.const_mul c).deriv
  have atZero : line x j 0 = x := by ext i; simp [line]
  simp only [atZero,Complex.ofReal_mul,Complex.ofReal_neg] at d
  exact d.trans (by ring)

def phiComponent (j : Fin 3) (p : Point) := (polarization j:ℂ)*(Real.sin (angle key p):ℂ)

theorem same_test (j : Fin 3) (x : Point) : phiComponent j x = waveTest key (test j) x := by
  obtain ⟨a,b,c⟩ := sine_test x
  fin_cases j <;> simp [phiComponent,polarization,a,b,c,Matrix.cons_val_two]

theorem test_equations (x : Point) (j : Fin 3) :
    (∑ i, dx i (phiComponent i) x) = 0 ∧
    (∑ i, dx i (dx i (phiComponent j)) x) = -9 * phiComponent j x := by
  have first (i j : Fin 3) : dx i (phiComponent j) =
      fun p => ((polarization j:ℂ)*(vector key i:ℂ))*(Real.cos (angle key p):ℂ) :=
    funext (sin_partial _ i)
  constructor
  · simp [first,polarization,vector,key,Fin.sum_univ_three,Matrix.cons_val_two]
  · simp_rw [first,cos_partial]
    norm_num [Fin.sum_univ_three,key,vector,Matrix.cons_val_two,phiComponent]
    ring

/-- A finite real test in one Laplace eigenspace. All observations and both
enclosures use normalized spatial integration. Each projected reference
coefficient retains its sign. Summing the single-wave prices is sufficient. -/
theorem eigenfunction_lower {ι : Type*} [Fintype ι] (k : ι → Lattice) (w : ι → CVec)
    {eigenvalue : ℝ} (shell : ∀ i, length (k i)^2 = eigenvalue)
    (transverse : ∀ i, inner ℂ (w i) (freq (k i)) = 0)
    (C : ι → ℝ) (price : ∀ i, length (k i)*‖w i‖ ≤ C i)
    (v : State) {start T : ℝ} (h0 : 0 ≤ start) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (start+T)) (V : ℝ → State) (B E : ℝ → ℝ)
    (size : ∀ r ∈ Icc 0 T, norm2 (V r).val ≤ B r)
    (close : ∀ r ∈ Icc 0 T, error2 (PeriodicIVP.flow.value v (start+r)).val (V r).val ≤ E r)
    (integrable : ∀ i, IntervalIntegrable (fun r => Real.exp (-(T-r)*eigenvalue)*
      (quadrature (w i) (bilinear (V r).val (V r).val (k i))-C i*(2*B r+E r)*E r)) volume 0 T) :
    let observed (a : State) := ∑ i, mean (fun x => ∑ j, velocity a.val j x * waveTest (k i) (w i j) x)
    (∫ r in (0:ℝ)..T, Real.exp (-(T-r)*eigenvalue)*((∑ i, quadrature (w i) (bilinear (V r).val (V r).val (k i)))-
        (∑ i, C i)*(2*B r+E r)*E r)) ≤
      observed (PeriodicIVP.flow.value v (start+T)) - Real.exp (-T*eigenvalue)*observed (PeriodicIVP.flow.value v start) := by
  classical
  let f i (r : ℝ) := Real.exp (-(T-r)*eigenvalue)*
    (quadrature (w i) (bilinear (V r).val (V r).val (k i))-C i*(2*B r+E r)*E r)
  have bound i := reference_lower v (k i) (w i) (transverse i) (price i) h0 hT live
    (fun r => (V r).val) B E (fun r _ => (V r).property)
    (fun r hr => (norms (V r) (V r)).1 ▸ size r hr)
    (fun r hr => (norms _ _).2 ▸ close r hr)
    (by simpa only [shell] using integrable i)
  have point (a : State) i := spatial_pair (k i) (w i) a.val a.property.1.2.1 (absolute0 a)
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  simp only [shell] at le
  change (∑ i, ∫ r in (0:ℝ)..T, f i r) ≤ _ at le
  rw [←intervalIntegral.integral_finsetSum (fun i _ => integrable i : ∀ i ∈ Finset.univ,
    IntervalIntegrable (f i) volume 0 T)] at le
  simpa only [f,point,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul] using le

end
end Toromi.NativeObservable
