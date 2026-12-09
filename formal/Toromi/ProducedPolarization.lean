import Toromi.ThirdInput

namespace Toromi.ProducedPolarization
open Sobolev FixedReceiver PeriodicStability SuccessorBudget SuccessorProcedure Set
open OpeningObservable OpeningPolynomial EndpointConversion SignedObservable DoubledShear JoinedInteraction
open ThirdInput (n direction rateAt)
noncomputable section

/-- −i times the Leray projection of e_z at ℓ. -/
def testZ : CVec := WithLp.toLp 2 ![(⟨0,2/9⟩ : ℂ),⟨0,4/9⟩,⟨0,-5/9⟩]

theorem vertical_read (z : CVec) (div : inner ℂ (freq key) z = 0) :
    quadrature testZ z = -(z 2).im := by
  have h := congrArg Complex.im div
  simp [freq,key,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,Complex.mul_im] at h
  change (inner ℂ testZ z).re = _
  simp [testZ,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,Complex.mul_re,Matrix.cons_val_two]
  linarith only [h]

theorem test_price : inner ℂ testZ (freq key) = 0 ∧ length key*‖testZ‖ ≤ 9/2 := by
  constructor
  · apply Complex.ext <;> norm_num [testZ,key,freq,PiLp.inner_apply,RCLike.inner_apply,
      Fin.sum_univ_three,Matrix.cons_val_two,Complex.mul_re,Complex.mul_im]
  · rw [fixed_geometry.1]
    have sz : ‖testZ‖^2 = 5/9 := by
      norm_num [testZ,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two,Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sz,norm_nonneg testZ]

private theorem finite_vertical (p : Poly) : quadrature testZ (coefficients p key) =
    (ObservableRows.vertical (coeff p ProducedMode.outputKey) : ℝ) := by
  change (inner ℂ testZ (coefficients p key)).re = _
  simp [testZ,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,Complex.mul_re,Matrix.cons_val_two,
    coefficients,key,wave,ProducedMode.outputKey,ObservableRows.vertical,Interpretation.component,Interpretation.embed]
  ring

theorem reference_vertical (t : ℝ) : quadrature testZ (bilinear (ref t) (ref t) key) =
    31/144*t^2-19/144*t^3-91/1152*t^4 := by
  have one (x y : Poly) : quadrature testZ (coefficients (Sparse.B x y) key) =
      (ObservableRows.verticalB x y : ℝ) := by rw [finite_vertical,ObservableRows.verticalB_spec]
  obtain ⟨aa,aj,ah,ja,jj,jh,ha,hj,hh⟩ := ObservableRows.vertical_rows
  rw [expanded]
  change quadrature testZ (_ + _ + _ + _ + _) = _
  simp only [map_add,map_smul,smul_eq_mul,one]
  simp only [show A = ObservableRows.a from rfl,show D = ObservableRows.j from rfl,
    show H = ObservableRows.h from rfl,aa,aj,ah,ja,jj,jh,ha,hj,hh]
  push_cast
  ring

theorem vertical_main {t : ℝ} (ht : t ∈ Icc 0 tau) :
    3/16*t^2 ≤ quadrature testZ (bilinear (ref t) (ref t) key) := by
  rw [reference_vertical]
  have t2 := pow_le_pow_left₀ ht.1 ht.2 2
  have small := ht.2
  norm_num [tau] at small t2
  have c : 0 ≤ (31/144-3/16)-(19/144)*t-(91/1152)*t^2 := by linarith
  nlinarith only [mul_nonneg c (sq_nonneg t)]

theorem opening_vertical {t : ℝ} (ht : t ∈ Icc 0 tau) : t^3/192 ≤ -((u t).val key 2).im := by
  have integration := integrate_opening testZ ht (fun r hr => opening_rate_of_signed_work testZ
    test_price.1 test_price.2 ⟨hr.1,hr.2.trans ht.2⟩ (vertical_main ⟨hr.1,hr.2.trans ht.2⟩))
  rwa [vertical_read _ ((u t).property.1.2.2 key)] at integration

/-- This additional scalar at ℓ is obtained by separately testing the equation. -/
structure Polarized (v : Field) : Prop extends Refined v where
  vertical : duration/192 ≤ -(v key 2).im

theorem original_packet : Polarized (u tau).val :=
  ⟨original_refined,opening_vertical ⟨by norm_num [tau],le_rfl⟩⟩

private theorem near (v : State) (p : Incoming tau v.val) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    distance2 (PeriodicIVP.flow.value v s).val ≤ tau^2/75 := by
  have lifetime := (SameSolution.record_uniform PeriodicIVP.flow v p).1
  have time := hs.2.trans (show duration ≤ 2*tau by norm_num [duration,tau])
  have live : before (PeriodicIVP.flow.limit v) s := fun m h => time.trans_lt (lifetime m h)
  have dist := prefix2 (SameSolution.laws PeriodicIVP.flow) v (a := 0) le_rfl hs.1 (by simpa using time)
    live (by simpa [l2Radius] using p.l2Bound)
  exact dist.trans (l2_margin (by simpa using hs.2))

private theorem center_ref : ref tau = JoinedInteraction.center := OpeningPolynomial.at_tau

private theorem force_vertical (v : State) (close : distance2 v.val ≤ tau^2/75) :
    tau^2/32 ≤ quadrature testZ (bilinear v.val v.val key) := by
  have q := vertical_main (t := tau) ⟨by norm_num [tau],le_rfl⟩
  rw [center_ref] at q
  have price := discrepancy key testZ test_price.1 test_price.2 v.property.1 FiniteEvolution.reference_admissible
    v.property.2 (finite_square_summable 5 ProducedMode.reference)
  change |_ - _| ≤ (9/2)*(2*l2 JoinedInteraction.center+distance2 v.val)*distance2 v.val at price
  have mag := EndpointConversion.reference_l2
  change l2 JoinedInteraction.center ≤ 123/100 at mag
  have small : distance2 v.val ≤ 1/100 := close.trans (by norm_num [tau])
  have factor : (9/2)*(2*l2 JoinedInteraction.center+distance2 v.val) ≤ 45/4 := by linarith only [mag,small]
  have c := price.trans ((mul_le_mul_of_nonneg_right factor (show 0 ≤ distance2 v.val from Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left close (by norm_num)))
  change 3/16*tau^2 ≤ quadrature testZ (bilinear (coefficients ProducedMode.reference)
    (coefficients ProducedMode.reference) key) at q
  linarith only [(abs_le.mp c).1,q,sq_nonneg tau]

theorem persists (v : State) (p : Polarized v.val) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    duration/384 ≤ -((PeriodicIVP.flow.value v s).val key 2).im := by
  let M := PeriodicIVP.flow
  have life := (SameSolution.record_uniform M v p.toIncoming).1
  have room := hs.2.trans (show duration ≤ 2*tau by norm_num [duration,tau])
  have h := duhamel_lower v key testZ (start := 0) (T := s) (by norm_num) hs.1
    (fun m hm => (show 0+s ≤ 2*tau by simpa using room).trans_lt (life m hm))
    (fun _ => 0) (by simp) (fun r hr => by
      simp only [zero_add]
      exact (by positivity : 0 ≤ tau^2/32).trans (force_vertical _ (near v p.toIncoming ⟨hr.1,hr.2.trans hs.2⟩)))
  simp only [zero_add,PeriodicIVP.flow.initial,fixed_geometry.1,mul_zero,intervalIntegral.integral_zero,
    vertical_read _ (v.property.1.2.2 key),vertical_read _ ((PeriodicIVP.flow.value v s).property.1.2.2 key)] at h
  have half : 1/2 ≤ Real.exp (-s*3^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have h := hs.2
    norm_num [duration,tau] at h
    linarith
  have pay := mul_le_mul half p.vertical (by norm_num [duration,tau]) (Real.exp_pos _).le
  calc duration/384 = (1/2:ℝ)*(duration/192) := by ring
       _ ≤ _ := pay
       _ ≤ _ := sub_nonneg.mp h

def touched : Finset Lattice := {key,n-key,-key,n+key}
def tagged (v : Field) := work n (v key) (v (n-key)) direction + work n (v (n-key)) (v key) direction +
  (work n (v (-key)) (v (n+key)) direction + work n (v (n+key)) (v (-key)) direction)
def others (v : Field) := ∑' p, if p ∈ touched then 0 else work n (v p) (v (n-p)) direction

private theorem testN : inner ℂ direction (freq n) = 0 ∧ length n*‖direction‖ ≤ 5 :=
  ThirdInput.direction_geometry

theorem partition (v : State) : rateAt v.val = tagged v.val + others v.val := by
  let g (p : Lattice) := work n (v.val p) (v.val (n-p)) direction
  have total := (mode_absolute n direction testN.2 v.val v.val
    (by simpa [squareSummable,regular,profile] using lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2)
    (by simpa [squareSummable,regular,profile] using lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2)).1.of_abs
  have sel : Summable (fun p => if p ∈ touched then g p else 0) :=
    summable_of_ne_finset_zero (s := touched) (fun p hp => if_neg hp)
  have zero p (hp : p ∉ touched) : (if p ∈ touched then g p else 0) = 0 := if_neg hp
  have tag : (∑' p, if p ∈ touched then g p else 0) = tagged v.val := by
    rw [tsum_eq_sum zero,Finset.sum_congr rfl (fun p hp => if_pos hp)]
    simp [touched,g,tagged,ThirdInput.n,key,Finset.sum_insert,Prod.ext_iff,add_assoc]
  have split (p) : (if p ∈ touched then 0 else g p) = g p - (if p ∈ touched then g p else 0) := by
    by_cases mem : p ∈ touched <;> simp [mem]
  change quadrature direction (bilinear v.val v.val n) = tagged v.val + ∑' p, if p ∈ touched then 0 else g p
  rw [projected_work _ _ testN.1 _ _ v.property.1.2.2 (convolution_converges
    (lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2)
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2) n)]
  simp_rw [split]
  have sub : (∑' p, (g p - (if p ∈ touched then g p else 0))) =
      (∑' p, g p) - (∑' p, if p ∈ touched then g p else 0) := total.tsum_sub sel
  rw [sub,tag]
  change (∑' p, g p) = _
  abel

private def amplitude := (1-tau/2)^2/2
private def axis : CVec := WithLp.toLp 2 ![0,(amplitude:ℂ),0]

private theorem center_rows : JoinedInteraction.center (n-key) = axis ∧ JoinedInteraction.center key = 0 ∧
    JoinedInteraction.center (-key) = 0 ∧ JoinedInteraction.center (n+key) = 0 := by
  have atKey : JoinedInteraction.center key = 0 := center_ref ▸ reference_blind tau
  refine ⟨?_,atKey,?_,coefficients_zero _ _ ObservableRows.third_reference.2.2⟩
  · change packed (coeff ProducedMode.reference ⟨1,0,0⟩) = _
    rw [ObservableRows.third_reference.2.1]
    ext j; fin_cases j <;> apply Complex.ext <;> norm_num [packed,axis,amplitude,ThreeShear.realVec,Interpretation.embed,
      Interpretation.component,tau,ProducedMode.tau]
  · have sym : JoinedInteraction.center (-key) = conjVec (JoinedInteraction.center key) :=
      FiniteEvolution.reference_admissible.2.1 key
    rw [sym,atKey]; ext j; simp [conjVec]

theorem tagged_lower (v : State) (close : distance2 v.val ≤ tau^2/75)
    (vertical : duration/384 ≤ -(v.val key 2).im) : duration/256 ≤ tagged v.val := by
  let δ := tau^2/75
  let W x y := work n x y direction
  have e := SuccessorStrong.regular_sub (lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2)
    (finite_square_summable 0 ProducedMode.reference)
  have summ : squareSummable (v.val-JoinedInteraction.center) := by
    simpa only [regular,profile,pow_zero,one_mul,squareSummable,JoinedInteraction.center] using e
  have near k : ‖v.val k-JoinedInteraction.center k‖ ≤ δ := (coefficient_le _ summ k).trans close
  have z : ‖v.val key‖ ≤ δ := by simpa only [center_rows.2.1,sub_zero] using near key
  have neg : ‖v.val (-key)‖ ≤ δ := by simpa only [center_rows.2.2.1,sub_zero] using near (-key)
  have far : ‖v.val (n+key)‖ ≤ δ := by simpa only [center_rows.2.2.2,sub_zero] using near (n+key)
  have partner : ‖v.val (n-key)-axis‖ ≤ δ := by simpa only [center_rows.1] using near (n-key)
  have term_bound {x y : CVec} (xx : ‖x‖ ≤ δ) (yy : ‖y‖ ≤ δ) : |W x y| ≤ 5*δ^2 := by
    have d0 : 0 ≤ δ := by dsimp [δ]; positivity
    calc _ ≤ length n*‖x‖*‖y‖*‖direction‖ := work_bound ..
         _ = (length n*‖direction‖)*(‖x‖*‖y‖) := by ring
         _ ≤ 5*(δ*δ) := mul_le_mul testN.2 (mul_le_mul xx yy (norm_nonneg _) d0)
             (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
         _ = _ := by ring
  have right (x y b : CVec) : W x y - W x b = W x (y-b) := by simp [W,work,inner_sub_right,mul_sub]; ring
  have left (x y b : CVec) : W y x - W b x = W (y-b) x := by simp [W,work,inner_sub_right,sub_mul]; ring
  have old := (ThirdInput.tagged_background amplitude (v.val key) (v.property.1.2.2 key)).2.2
  change W (v.val key) axis + W axis (v.val key) = _ at old
  have sign := mul_le_mul_of_nonneg_left vertical (by norm_num [amplitude,tau] : 0 ≤ 4*amplitude)
  have floor : duration/256 ≤ (4*amplitude)*(duration/384)-20*δ^2 := by norm_num [duration,tau,amplitude,δ]
  change duration/256 ≤ W (v.val key) (v.val (n-key)) + W (v.val (n-key)) (v.val key) +
    (W (v.val (-key)) (v.val (n+key)) + W (v.val (n+key)) (v.val (-key)))
  linarith only [floor,sign,old,right (v.val key) (v.val (n-key)) axis,left (v.val key) (v.val (n-key)) axis,
    (abs_le.mp (term_bound z partner)).1,(abs_le.mp (term_bound partner z)).1,
    (abs_le.mp (term_bound neg far)).1,(abs_le.mp (term_bound far neg)).1]

theorem fresh_tagged (v : State) (p : Polarized v.val) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    duration/256 ≤ tagged (PeriodicIVP.flow.value v s).val :=
  tagged_lower _ (near v p.toIncoming hs) (persists v p hs)

/-- All routes touching ±ℓ contribute positively on the original trajectory.
The complete third reading also contains the explicitly complementary sum. -/
theorem original_tagged {s : ℝ} (hs : s ∈ Icc 0 duration) :
    duration/256 ≤ tagged (u (tau+s)).val ∧ rateAt (u (tau+s)).val = tagged (u (tau+s)).val + others (u (tau+s)).val := by
  have same := (handoff (s := s) ⟨hs.1,hs.2.trans (by norm_num [duration,tau])⟩).1
  exact ⟨same ▸ fresh_tagged (u tau) original_packet hs,partition _⟩

end
end Toromi.ProducedPolarization
