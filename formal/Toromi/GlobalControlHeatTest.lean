import Toromi.GlobalControlReceipt
import Toromi.NextDisplacement
import Toromi.NextWitness

namespace Toromi.GlobalControl.HeatTest
open Sobolev PeriodicStability EndpointConversion FixedReceiver SuccessorProcedure
open CubicReference Real Set Finset
noncomputable section

/-- The heat evolution of the initial three shears has two decay factors. -/
def slow : Poly := CubicData.C0.filter (fun m => m.k.z == 0)
def fast : Poly := CubicData.C0.filter (fun m => m.k.z != 0)
def slowProduct := Sparse.B slow slow
def mixedProduct := Sparse.merge (Sparse.B fast slow) (Sparse.B slow fast)
def heat (r : ℝ) : Coeffs := r • coefficients slow + r^4 • coefficients fast

private theorem slow_legal : PeriodicStability.admissible (coefficients slow) :=
  FiniteEvolution.admissible _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem fast_legal : PeriodicStability.admissible (coefficients fast) :=
  FiniteEvolution.admissible _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem heat_initial : heat 1 = coefficients CubicData.C0 := by
  rw [heat,one_pow,one_smul,one_smul,←OpeningPolynomial.coeff_merge]
  congr 1

theorem rows :
    Sparse.B fast fast = [] ∧
    (∀ k ∈ slowProduct.map Mode.k, k.sq = 2) ∧ ProducedMode.majorant 0 slowProduct = 1 ∧
    (∀ k ∈ mixedProduct.map Mode.k, k.sq = 5) ∧ ProducedMode.majorant 0 mixedProduct = 3 ∧
    (∀ k ∈ slow.map Mode.k, k.sq = 1) ∧ ProducedMode.majorant 0 slow = 2 ∧
    (∀ k ∈ fast.map Mode.k, k.sq = 4) ∧ ProducedMode.majorant 0 fast = 1 := by
  decide +kernel

private theorem length_of_mem {p : Poly} {m : ℚ} (support : ∀ k ∈ p.map Mode.k, k.sq = m)
    {k : Lattice} (mem : wave k ∈ p.map Mode.k) : length k = sqrt (m : ℝ) := by
  rw [←support _ mem,←frequency_sq,sqrt_sq (show 0 ≤ length k from norm_nonneg _)]

theorem is_heat {s : ℝ} (k : Lattice) :
    heat (exp (-s)) k = exp (-(length k)^2*s) • coefficients CubicData.C0 k := by
  have eq := congrFun heat_initial.symm k
  simp only [heat,Pi.add_apply,Pi.smul_apply,one_pow,one_smul] at eq ⊢
  rw [eq,smul_add]
  congr 1
  · by_cases h : wave k ∈ slow.map Mode.k
    · rw [length_of_mem rows.2.2.2.2.2.1 h]; norm_num
    · rw [coefficients_zero _ _ (coeff_outside _ _ h),smul_zero,smul_zero]
  · by_cases h : wave k ∈ fast.map Mode.k
    · rw [length_of_mem rows.2.2.2.2.2.2.2.1 h,←Real.exp_nat_mul]
      norm_num
    · rw [coefficients_zero _ _ (coeff_outside _ _ h),smul_zero,smul_zero]

private def pack (p : Poly) (ok : admissible (coefficients p)) : MildState.State :=
  MildState.packed _ (finite_square_summable 3 p) ok

theorem nonlinear (r : ℝ) (k : Lattice) : bilinear (heat r) (heat r) k =
    r^2 • coefficients slowProduct k + r^5 • coefficients mixedProduct k := by
  let H := pack slow slow_legal
  let V := pack fast fast_legal
  have hh : MildState.raw H = coefficients slow := OpeningPolynomial.raw_table slow slow_legal
  have hv : MildState.raw V = coefficients fast := OpeningPolynomial.raw_table fast fast_legal
  have eq : MildState.raw (r • H + r^4 • V) = heat r := by
    simp only [OpeningPolynomial.raw_sum,OpeningPolynomial.raw_scale,hh,hv,heat]
  have self : bilinear (coefficients fast) (coefficients fast) k = 0 := by
    rw [←FiniteEvolution.bilinear,rows.1]; exact coefficients_zero _ _ rfl
  rw [←eq,←OpeningPolynomial.decode_product]
  simp only [MildState.bounded_product.add_left,MildState.bounded_product.add_right,
    MildState.bounded_product.smul_left,MildState.bounded_product.smul_right,map_add,map_smul,
    OpeningPolynomial.decode_product,hh,hv,FiniteEvolution.bilinear,mixedProduct,slowProduct,
    OpeningPolynomial.coeff_merge,Pi.add_apply,self,smul_zero,add_zero]
  module

private theorem mass (p : Poly) : Summable (fun k => ‖coefficients p k‖) ∧
    (∑' k, ‖coefficients p k‖) ≤ (ProducedMode.majorant 0 p : ℝ) := by
  have eq : profile 0 (coefficients p) = fun k => ‖coefficients p k‖ := by funext k; simp [profile]
  simpa only [eq] using fourier_majorant 0 p

private theorem cost {p : Poly} {m : ℚ} (support : ∀ k ∈ p.map Mode.k, k.sq = m) :
    Summable (negativeRow (coefficients p)) ∧
    (∑' k, negativeRow (coefficients p) k) ≤ (sqrt (m:ℝ))⁻¹*(ProducedMode.majorant 0 p : ℝ) := by
  have eq : negativeRow (coefficients p) = fun k => (sqrt (m:ℝ))⁻¹*‖coefficients p k‖ := by
    funext k
    by_cases h : wave k ∈ p.map Mode.k
    · simp only [negativeRow,length_of_mem support h]
    · simp only [negativeRow,coefficients_zero _ _ (coeff_outside _ _ h),norm_zero,mul_zero]
  rw [eq,tsum_mul_left]
  exact ⟨(mass p).1.mul_left _,mul_le_mul_of_nonneg_left (mass p).2 (by positivity)⟩

private theorem add_price {u v : Coeffs} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : Lattice → ℝ) (hm : ∀ k, 0 ≤ m k)
    (hu : Summable (fun k => m k*‖u k‖)) (hv : Summable (fun k => m k*‖v k‖)) :
    (∑' k, m k*‖a • u k+b • v k‖) ≤ a*(∑' k, m k*‖u k‖)+b*(∑' k, m k*‖v k‖) := by
  have su := (hu.mul_left a).add (hv.mul_left b)
  have row (k : Lattice) : m k * ‖a • u k + b • v k‖ ≤ a*(m k*‖u k‖)+b*(m k*‖v k‖) := by
    apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (hm k)).trans_eq
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]; ring
  have sg := Summable.of_nonneg_of_le (fun k => mul_nonneg (hm k) (norm_nonneg _)) row su
  simpa only [(hu.mul_left a).tsum_add (hv.mul_left b),tsum_mul_left] using sg.tsum_le_tsum row su

def amplitude (r : ℝ) := 2*r+r^4
def defect (r : ℝ) := r^2/Real.sqrt 2+3*r^5/Real.sqrt 5

theorem heat_mass {r : ℝ} (hr : 0 ≤ r) : (∑' k, ‖heat r k‖) ≤ amplitude r := by
  obtain ⟨_,_,_,_,_,_,ms,_,mf⟩ := rows
  have h := add_price (u := coefficients slow) (v := coefficients fast) hr (pow_nonneg hr 4)
    (fun _ => 1) (fun _ => by norm_num) (by simpa only [one_mul] using (mass slow).1)
    (by simpa only [one_mul] using (mass fast).1)
  simp only [one_mul] at h
  have a := mul_le_mul_of_nonneg_left (mass slow).2 hr
  have b := mul_le_mul_of_nonneg_left (mass fast).2 (pow_nonneg hr 4)
  rw [ms] at a; rw [mf] at b
  apply h.trans; unfold amplitude
  push_cast at a b; linarith only [a,b]

theorem heat_inverse {r : ℝ} (hr : 0 ≤ r) :
    (∑' k, negativeRow (heat r) k) ≤ 2*r+r^4/2 := by
  obtain ⟨_,_,_,_,_,ss,sm,fs,fm⟩ := rows
  have h := add_price (u := coefficients slow) (v := coefficients fast)
    hr (pow_nonneg hr 4) (fun k => (length k)⁻¹) (fun _ => inv_nonneg.mpr (norm_nonneg _))
    (cost ss).1 (cost fs).1
  change _ ≤ r*(∑' k, negativeRow (coefficients slow) k)+r^4*(∑' k, negativeRow (coefficients fast) k) at h
  have u := (cost ss).2; have v := (cost fs).2
  rw [sm] at u; rw [fm] at v
  apply h.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left u hr) (mul_le_mul_of_nonneg_left v (pow_nonneg hr 4))).trans_eq
  have sq4 : sqrt (4:ℝ) = 2 := by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ)≤2)]
  norm_num [sq4]; ring

/-- The complete inverse-length residual of the three heat shears, including every output. -/
theorem residual_bound {r : ℝ} (hr : 0 ≤ r) :
    (∑' k, negativeRow (bilinear (heat r) (heat r)) k) ≤ defect r := by
  obtain ⟨_,ss,sm,ms,mm,_⟩ := rows
  have h := add_price (u := coefficients slowProduct) (v := coefficients mixedProduct)
    (pow_nonneg hr 2) (pow_nonneg hr 5) (fun k => (length k)⁻¹) (fun _ => inv_nonneg.mpr (norm_nonneg _))
    (cost ss).1 (cost ms).1
  change _ ≤ r^2*(∑' k, negativeRow (coefficients slowProduct) k)+r^5*(∑' k, negativeRow (coefficients mixedProduct) k) at h
  simp only [negativeRow,nonlinear]
  apply h.trans
  have u := (cost ss).2; have v := (cost ms).2
  rw [sm] at u; rw [mm] at v
  apply (add_le_add (mul_le_mul_of_nonneg_left u (pow_nonneg hr 2)) (mul_le_mul_of_nonneg_left v (pow_nonneg hr 5))).trans_eq
  norm_num [defect,div_eq_mul_inv]; ring

def barrier (r : ℝ) := 1/100 + (21/20)*(1-r^2)+(2/5)*(1-r)^2
def speed (r : ℝ) := (13/10)*r^2+(4/5)*r
def split (r : ℝ) := 1-barrier r/2-1/100
def defectUpper (r : ℝ) := (71/100)*r^2+(27/20)*r^5

theorem barrier_derivative (s : ℝ) : HasDerivAt (fun t => barrier (exp (-t))) (speed (exp (-s))) s := by
  unfold barrier speed
  convert! ((((hasDerivAt_const s (1:ℝ)).sub ((((hasDerivAt_id s).neg.exp).pow 2))).const_mul (21/20)).const_add (1/100)).add
    (((((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).neg.exp)).pow 2)).const_mul (2/5)) using 1
  simp only [Pi.neg_apply,Pi.sub_apply,id_eq]
  ring

theorem price_defect {r : ℝ} (hr : 0 ≤ r) : defect r ≤ defectUpper r := by
  have one : (1:ℝ)/sqrt 2 ≤ 71/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have three : (3:ℝ)/sqrt 5 ≤ 27/20 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
  unfold defect defectUpper
  convert! add_le_add (mul_le_mul_of_nonneg_right one (pow_nonneg hr 2))
    (mul_le_mul_of_nonneg_right three (pow_nonneg hr 5)) using 1
  ring

/-- A single positive polynomial identity on the closed heat-time interval. -/
theorem strict_margin {r : ℝ} (hr : r ∈ Set.Icc (1/2) 1) :
    169/2500 ≤ 4*split r*(speed r-defectUpper r)-(amplitude r)^2*barrier r := by
  let x := 2*r-1
  let y := 1-x
  have hx : 0 ≤ x := by dsimp [x]; linarith only [hr.1]
  have hy : 0 ≤ y := by dsimp [y,x]; linarith only [hr.2]
  have id : 4*split r*(speed r-defectUpper r)-(amplitude r)^2*barrier r = 169/2500 +
      (33813/2560000)*y^10+(111121/320000)*x*y^9+(447151/160000)*x^2*y^8+
      (56891/5120)*x^3*y^7+(8130913/320000)*x^4*y^6+(5637963/160000)*x^5*y^5+
      (589441/20000)*x^6*y^4+(552249/40000)*x^7*y^3+(11427/4000)*x^8*y^2+(429/10000)*x^9*y := by
    dsimp [x,y,split,amplitude,speed,barrier,defectUpper]; ring
  rw [id]; linarith [show 0 ≤ (33813/2560000)*y^10 by positivity,
    show 0 ≤ (111121/320000)*x*y^9 by positivity, show 0 ≤ (447151/160000)*x^2*y^8 by positivity,
    show 0 ≤ (56891/5120)*x^3*y^7 by positivity, show 0 ≤ (8130913/320000)*x^4*y^6 by positivity,
    show 0 ≤ (5637963/160000)*x^5*y^5 by positivity, show 0 ≤ (589441/20000)*x^6*y^4 by positivity,
    show 0 ≤ (552249/40000)*x^7*y^3 by positivity, show 0 ≤ (11427/4000)*x^8*y^2 by positivity,
    show 0 ≤ (429/10000)*x^9*y by positivity]

theorem supersolution {r : ℝ} (hr : r ∈ Set.Icc (1/2) 1) :
    0 < split r ∧ (amplitude r)^2*barrier r/(4*split r) + defect r < speed r := by
  have r0 : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/2).trans hr.1
  have d : (1-r)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (by linarith only [hr.2]) (by linarith only [hr.1]) _
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr.1 2
  have pos : 0 < split r := by dsimp [split,barrier]; nlinarith only [d,e]
  refine ⟨pos, ?_⟩
  rw [←lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  have gap := strict_margin hr
  have rem := mul_le_mul_of_nonneg_left (price_defect r0) (show 0 ≤ 4*split r by positivity)
  nlinarith only [gap,rem]

theorem handoff : barrier 1 = 1/100 ∧ barrier (1/2) = 359/400 ∧
    barrier (1/2)+2*(1/2)+(1/2)^4/2 = 1543/800 ∧ (1543/800 : ℝ) < 2 := by
  norm_num [barrier]

/-- Every field in the fresh cubic tube can start the independent heat
comparison against the initial three shears, at its own elapsed time zero. -/
theorem receipt (v : State) {b : ℝ} (clock : b ∈ Set.Icc 0 endTime)
    (analytic : Summable (EndpointConversion.weighted v.val))
    (vMass : (∑' k, EndpointConversion.weighted v.val k) ≤ 128)
    (tube : l2 (v.val-ref b) ≤ 391*b^4) :
    Summable (negativeRow (v.val-heat 1)) ∧ (∑' k, negativeRow (v.val-heat 1) k) < barrier 1 := by
  rw [heat_initial,handoff.1]
  let a := coefficients CubicData.C0
  let w := v.val-a
  have reg0 (u : Coeffs) (h : regular 0 u) : squareSummable (u-ref b) := by
    simpa only [regular,profile,pow_zero,one_mul,squareSummable] using SuccessorStrong.regular_sub h (reference_regular 0 b)
  have av := NextWitness.weighted_table CubicData.C0
  have m : (∑' k, EndpointConversion.weighted a k) ≤ 8 :=
    av.2.trans (by exact_mod_cast (show NextWitness.tableWeight CubicData.C0 ≤ 8 by decide +kernel))
  have displacement := NextEstimates.displacement clock
  have reverse : l2 (a-ref b) = l2 (ref b-a) := by
    unfold l2
    exact congrArg totalSize (funext (fun k => norm_sub_rev (a k) (ref b k)))
  let C : ℝ := 41*(391*(1/32000)^4+(13/4)*(1/32000)) + 136/2^65
  have all (S : Finset Lattice) : (∑ k ∈ S, negativeRow w k) ≤ C := by
    let A := S ∩ cube 64
    let B := S \ cube 64
    have sub : A ⊆ cube 64 := inter_subset_right
    have dis (k : Lattice) (hk : k ∈ B) : k ∉ cube 64 := (mem_sdiff.mp hk).2
    have low := (diff_low v.val a (ref b) A).trans
      (add_le_add (low_price A sub _ (reg0 _ (lower_order v.property.1.1 (by decide) v.property.2)))
        (low_price A sub _ (reg0 _ (finite_square_summable 0 CubicData.C0))))
    have hi (k : Lattice) : negativeRow w k ≤ negativeRow v.val k + negativeRow a k := by
      simp only [negativeRow,w,Pi.sub_apply,←mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (inv_nonneg.mpr (norm_nonneg _))
    have high := ((sum_le_sum (fun k (_ : k ∈ B) => hi k)).trans_eq (sum_add_distrib ..)).trans
      (add_le_add (tail_price B dis _ analytic) (tail_price B dis _ av.1))
    have time := clock.2.trans (end_small.trans (by norm_num : (1:ℝ)/32760 ≤ 1/32000))
    have time4 := pow_le_pow_left₀ clock.1 time 4
    rw [reverse] at low
    change l2 (ref b-a) ≤ _ at displacement
    change (∑ k ∈ A, negativeRow w k) ≤ _ at low
    have split : (∑ k ∈ S, negativeRow w k) = (∑ k ∈ A, negativeRow w k)+(∑ k ∈ B, negativeRow w k) :=
      (sum_inter_add_sum_sdiff S (cube 64) _).symm
    change _ ≤ _ + (∑' k, EndpointConversion.weighted a k)/2^65 at high
    rw [split]
    dsimp only [C]; linarith only [low,high,tube,displacement,time,time4,vMass,m]
  have nn (k : Lattice) : 0 ≤ negativeRow w k := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  exact ⟨summable_of_sum_le nn all,(Real.tsum_le_of_sum_le nn all).trans_lt (by norm_num [C])⟩

end
end Toromi.GlobalControl.HeatTest
