import Toromi.OpeningObservable

namespace Toromi.ThirdInput
open Sobolev PeriodicStability FixedReceiver SuccessorBudget SuccessorProcedure Set Filter
open JoinedInteraction EndpointConversion OpeningObservable ObservableRows SignedObservable PeriodicL2
noncomputable section

def n : Lattice := (2,2,2)
def direction : CVec := WithLp.toLp 2 ![0,1,-1]
def rateAt (v : Field) := quadrature direction (bilinear v v n)

/-- Two orders in the actual convolution, for every transverse complex amplitude
at ℓ and every real y-polarized background amplitude at (1,0,0). -/
theorem tagged_background (A : ℝ) (z : CVec) (div : inner ℂ (freq key) z = 0) :
    let b : CVec := WithLp.toLp 2 ![0,(A:ℂ),0]
    work n z b direction = A*(z 0).im ∧
    work n b z direction = 2*A*read z ∧
    work n z b direction + work n b z direction = -4*A*(z 2).im := by
  have iz := congrArg Complex.im div
  simp [freq,key,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,Complex.mul_im] at iz
  have eq := congrArg (fun r : ℝ => A*r) iz
  simp [work,n,direction,freq,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,
    FixedReceiver.read,Complex.mul_re,Complex.mul_im,Matrix.cons_val_two]
  constructor
  · linarith only [eq]
  constructor
  · ring
  · linarith only [eq]

private theorem legal (b : Bool) : admissible (coefficients (candidate b)) := FiniteEvolution.admissible (candidate b)
  (witness_bounds b).1 (witness_bounds b).2.1 (witness_bounds b).2.2.1

def state (b : Bool) : State := ⟨coefficients (candidate b),legal b,finite_square_summable 5 _⟩

private theorem perturbed (b : Bool) : (state b).val = coefficients (pair b)+JoinedInteraction.center := by
  funext k
  change packed (coeff (Sparse.merge _ _) (wave k)) = _
  rw [Sparse.at_merge,packed_add]
  rfl

private theorem norm_table (p : Poly) : l2 (coefficients p)^2 = (Collision.hsq 0 p : ℝ) := by
  have eq : profile 0 (coefficients p) = fun k => ‖coefficients p k‖ := by funext k; simp [profile]
  simpa only [eq,l2] using finite_norm_sq 0 p

private theorem distance (b : Bool) : distance2 (state b).val ≤ epsilon := by
  have cost := (witness_bounds b).2.2.2.1
  have c := (Rat.cast_le (K := ℝ)).mpr cost
  rw [←norm_table] at c
  change l2 ((state b).val-JoinedInteraction.center) ≤ _
  rw [perturbed,add_sub_cancel_right]
  push_cast at c
  have eq : (ProducedMode.epsilon:ℝ) = epsilon := by norm_num [ProducedMode.epsilon,ProducedMode.tau,epsilon,tau]
  rw [eq] at c
  nlinarith only [c,show 0 ≤ epsilon by norm_num [epsilon,tau]]

private def tableWeight (p : Poly) := ∑ k ∈ (p.map Mode.k).toFinset,
  (2:ℚ)^ThreeShear.length₁ k * ThreeShear.mass (coeff p k)

private theorem weighted_table (p : Poly) :
    Summable (EndpointConversion.weighted (coefficients p)) ∧
    (∑' k, EndpointConversion.weighted (coefficients p) k) ≤ (tableWeight p : ℝ) := by
  let S := (p.map Mode.k).toFinset
  let eqv : Wave ≃ Lattice := ⟨seat,wave,fun _ => rfl,fun _ => rfl⟩
  let W k := EndpointConversion.weighted (coefficients p) (eqv k)
  have off (k : Wave) (hk : k ∉ S) : W k = 0 := by
    have zero := coeff_outside p k (fun h => hk (List.mem_toFinset.mpr h))
    change 2^l1Length (seat k)*‖coefficients p (seat k)‖ = 0
    rw [coefficients_zero p (seat k) zero,norm_zero,mul_zero]
  have h : HasSum W (∑ k ∈ S,W k) := hasSum_sum_of_ne_finset_zero (s := S) off
  have bound (k : Wave) : W k ≤ ((2:ℚ)^ThreeShear.length₁ k * ThreeShear.mass (coeff p k) : ℝ) := by
    change (2:ℝ)^ThreeShear.length₁ k*‖packed (coeff p k)‖ ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_left (packed_mass _) (by positivity)
  refine ⟨eqv.summable_iff.mp h.summable,?_⟩
  rw [←eqv.tsum_eq,show (∑' k, EndpointConversion.weighted (coefficients p) (eqv k)) = ∑ k ∈ S,W k from h.tsum_eq]
  exact (Finset.sum_le_sum (fun k _ => bound k)).trans_eq (by simp [tableWeight,S])

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem receives (b : Bool) : Refined (state b).val := by
  have mass : tableWeight (candidate b) ≤ 16 := by cases b <;> decide +kernel
  have bound := weighted_table (candidate b)
  refine ⟨receive _ (legal b) bound.1 (bound.2.trans (by exact_mod_cast mass)) (distance b),?_⟩
  change tau^3/192 ≤ read (coefficients (candidate b) key)
  rw [finite_read,(third_routes b).2.2.2.2]
  norm_num [ObservableRows.baseline,ObservableRows.d,ProducedMode.tau,tau]

private theorem read_third (p : Poly) : quadrature direction (coefficients p n) =
    (thirdRead (coeff p third) : ℝ) := by
  change (inner ℂ direction (coefficients p n)).re = _
  simp [direction,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,coefficients,
    n,third,thirdRead,wave,Interpretation.component,Interpretation.embed,sub_eq_add_neg]

theorem receipt_rates :
    rateAt (state true).val ≤ -119*duration ∧ 119*duration ≤ rateAt (state false).val := by
  have link b : rateAt (state b).val = (thirdB (candidate b) (candidate b) : ℝ) := by
    change quadrature direction (bilinear (coefficients _) (coefficients _) n) = _
    rw [← FiniteEvolution.bilinear,read_third,thirdB_spec]
  have q : thirdB (candidate true) (candidate true) ≤ -119*ObservableRows.d ∧
      119*ObservableRows.d ≤ thirdB (candidate false) (candidate false) := by
    have dp : 0 < ObservableRows.d := by decide +kernel
    have up := (div_eq_iff dp.ne').mp third_opposed.1
    have dn := (div_eq_iff dp.ne').mp third_opposed.2
    rw [up,dn]
    constructor <;> linarith
  rw [link,link]
  have eq : (ObservableRows.d : ℝ) = duration := by norm_num [ObservableRows.d,ProducedMode.tau,duration,tau]
  have p := (Rat.cast_le (K := ℝ)).mpr q.1
  have m := (Rat.cast_le (K := ℝ)).mpr q.2
  push_cast at p m
  simpa only [eq] using And.intro p m

private theorem mass_bound (b : Bool) : l2 (state b).val ≤ 5/4 := by
  have rat := (Rat.cast_le (K := ℝ)).mpr (witness_bounds b).2.2.2.2.1
  rw [←norm_table] at rat
  change l2 (coefficients (candidate b)) ≤ _
  norm_num at rat
  nlinarith only [rat]

private def residual3 (b : Bool) := pack 3 (coefficients (ProducedMode.constantResidual (candidate b))) (finite_square_summable 3 _)

private def constantPair {v : State} {t : ℝ} (b : Bool)
    (s : SuccessorStrong.ExactAt (fun r => (PeriodicIVP.flow.value v r).val)
      (fun r => hilbert3 (PeriodicIVP.flow.value v r)) t) :
    StrongPairAt (fun r => hilbert3 (PeriodicIVP.flow.value v r)) (fun _ => hilbert3 (state b)) t 1 where
  ref := (state b).val
  err := (PeriodicIVP.flow.value v t).val-(state b).val
  ref_admissible := legal b
  err_admissible := SuccessorStrong.admissible_sub s.legal (legal b)
  ref5 := (state b).property.2
  err5 := SuccessorStrong.regular_sub s.spatial (state b).property.2
  exact_mode k := by rw [add_sub_cancel]; exact s.mode k
  reference_mode _ := rfl
  du := s.du
  dv := 0
  residual := residual3 b
  du_right := s.right
  dv_right := (hasDerivAt_const t _).hasDerivWithinAt
  exact_equation k := by rw [add_sub_cancel]; exact s.equation k
  reference_equation k := by
    change 0 = PeriodicStability.weighted 3 (vectorField 1 (coefficients (candidate b))) k +
      PeriodicStability.weighted 3 (coefficients (ProducedMode.constantResidual (candidate b))) k
    simp [PeriodicStability.weighted,FiniteEvolution.residual]

private theorem defect_bound (b : Bool) : ‖unweight (residual3 b)‖ ≤ 4 := by
  let R := ProducedMode.constantResidual (candidate b)
  have zero : coeff R Wave.origin = Vec.zero := by cases b <;> decide +kernel
  have eq := unweight_norm (a := coefficients R) (E := residual3 b) (coefficients_zero _ _ zero) (fun _ => rfl)
  change ‖unweight (residual3 b)‖ = l2 (coefficients R) at eq
  rw [eq]
  have h := (Rat.cast_le (K := ℝ)).mpr (witness_bounds b).2.2.2.2.2.2
  change (Collision.hsq 0 R : ℝ) ≤ (16:ℚ) at h
  rw [←norm_table] at h
  norm_num at h
  nlinarith only [h]

/-- Compare each auxiliary IVP with its own stationary datum, for which the complete
defect has norm at most four. The positive offset avoids division at zero error. -/
theorem motion (b : Bool) {T : ℝ} (ht : T ∈ Icc 0 duration) :
    l2 ((PeriodicIVP.flow.value (state b) T).val-(state b).val) ≤ 6*duration := by
  let M := PeriodicIVP.flow
  let W := state b
  let Y (t : ℝ) := unweight (hilbert3 (M.value W t)-hilbert3 W)
  let E (t : ℝ) := ‖Y t‖^2
  let L (t : ℝ) := duration+5*t
  have paid := (PeriodicIVP.successor (receives b).toIncoming).1
  have life {t : ℝ} (ht' : t ≤ T) : before (M.limit W) t := fun m hm =>
    (ht'.trans (ht.2.trans (show duration ≤ 2*tau by norm_num [duration,tau]))).trans_lt (paid m hm)
  have cont : ContinuousOn E (Icc 0 T) :=
    (unweight.continuous.comp_continuousOn ((M.continuous3 W T ht.1 (life le_rfl)).sub continuousOn_const)).norm.pow 2
  have energy (x : ℝ) (hx : x ∈ Ico 0 T) : ∃ f, HasDerivWithinAt E f (Ioi x) x ∧
      f ≤ 10*‖Y x‖^2 + 8*‖Y x‖ := by
    let p := constantPair b (M.equation W x hx.1 (life hx.2.le))
    have g := fourier_majorant 1 (candidate b)
    have cost := (Rat.cast_le (K := ℝ)).mpr (witness_bounds b).2.2.2.2.2.1
    simpa only [E,Y,M,show (2:ℝ)*5 = 10 by norm_num,show (2:ℝ)*4 = 8 by norm_num] using
      strong_energy_at_bound p g.1 (g.2.trans (by exact_mod_cast cost : _ ≤ (5:ℝ))) (defect_bound b)
  choose f hd hb using energy
  let df (x : ℝ) := if h : x ∈ Ico 0 T then f x h else 0
  have dp : 0 < duration := by norm_num [duration,tau]
  have compare : E T ≤ (L T)^2 := by
    apply image_le_of_liminf_slope_right_lt_deriv_boundary (f' := df) (B := fun x => (L x)^2)
      (B' := fun x => 10*L x) cont _ _ _ _ (show T ∈ Icc 0 T from ⟨ht.1,le_rfl⟩)
    · intro x hx z hz
      have lim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp (hd x hx)
      exact (lim.eventually_lt_const (by simpa only [df,dif_pos hx] using hz)).frequently
    · simpa [E,Y,M.initial,L] using sq_nonneg duration
    · intro x
      have linear : HasDerivAt L 5 x := by
        simpa [L] using (((hasDerivAt_id x).const_mul 5).const_add duration)
      have scaled : (2:ℝ)*(L x)*5 = 10*L x := by ring
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,scaled] using linear.fun_pow 2
    · intro x hx contact
      have pos : 0 < L x := by dsimp [L]; linarith [hx.1]
      have eq : ‖Y x‖ = L x := (sq_eq_sq₀ (norm_nonneg _) pos.le).mp contact
      have small : L x < 1/5 := by
        have h := hx.2.le.trans ht.2
        have bound : 6*duration < 1/5 := by norm_num [duration,tau]
        dsimp [L]; linarith
      have h := hb x hx
      rw [eq] at h
      simpa only [df,dif_pos hx] using h.trans_lt
        (by nlinarith only [mul_pos (sub_pos.mpr small) pos] : 10*L x^2+8*L x < 10*L x)
  have sz := unweight_norm (a := (M.value W T).val-W.val) (E := hilbert3 (M.value W T)-hilbert3 W)
    (by simp [(M.value W T).property.1.1,W.property.1.1]) (fun k => by
      change PeriodicStability.weighted 3 _ k - PeriodicStability.weighted 3 _ k = _
      simp [PeriodicStability.weighted,smul_sub])
  change ‖Y T‖ = l2 _ at sz
  rw [←sz]
  have p : 0 ≤ L T := by dsimp [L]; linarith [ht.1]
  have le := (sq_le_sq₀ (norm_nonneg _) p).mp compare
  dsimp only [L] at le
  linarith only [le,ht.2]

theorem direction_geometry : inner ℂ direction (freq n) = 0 ∧ length n*‖direction‖ ≤ 5 := by
  constructor
  · norm_num [direction,n,freq,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Matrix.cons_val_two]
  · have l : length n ≤ 7/2 := by
      simp [n,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
      apply Real.sqrt_le_iff.mpr; norm_num
    have w : ‖direction‖ ≤ 10/7 := by
      simp [direction,EuclideanSpace.norm_eq,Fin.sum_univ_three]
      apply Real.sqrt_le_iff.mpr; norm_num
    nlinarith only [mul_le_mul l w (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 7/2)]

theorem opposed {s : ℝ} (hs : s ∈ Icc 0 duration) :
    rateAt (PeriodicIVP.flow.value (state true) s).val ≤ -41*duration ∧
    41*duration ≤ rateAt (PeriodicIVP.flow.value (state false) s).val := by
  have close (b : Bool) : |rateAt (PeriodicIVP.flow.value (state b) s).val-rateAt (state b).val| ≤ 78*duration := by
    let x := PeriodicIVP.flow.value (state b) s
    let E := l2 (x.val-(state b).val)
    have h := discrepancy n direction direction_geometry.1 direction_geometry.2 x.property.1 (legal b) x.property.2 (state b).property.2
    change |_ - _| ≤ 5*(2*l2 (state b).val+E)*E at h
    have e : E ≤ 6*duration := motion b hs
    have small : 6*duration ≤ 1/10 := by norm_num [duration,tau]
    have cost : 5*(2*l2 (state b).val+E) ≤ 13 := by linarith only [mass_bound b,e,small]
    exact h.trans ((mul_le_mul_of_nonneg_right cost (Real.sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left e (by norm_num)).trans_eq (by ring)))
  constructor
  · linarith only [(abs_le.mp (close true)).2,receipt_rates.1]
  · linarith only [(abs_le.mp (close false)).1,receipt_rates.2]

/-- The positive absolute receiver at the end of the window is compatible with
either strict sign of the next full rate at exactly that same physical instant. -/
theorem incompatible_at_end :
    ∃ x y : State, Refined x.val ∧ Refined y.val ∧
      0 < read ((PeriodicIVP.flow.value x duration).val key) ∧
      0 < read ((PeriodicIVP.flow.value y duration).val key) ∧
      rateAt (PeriodicIVP.flow.value x duration).val < 0 ∧
      0 < rateAt (PeriodicIVP.flow.value y duration).val := by
  have dp : 0 < duration := by norm_num [duration,tau]
  have s : duration ∈ Icc 0 duration := ⟨dp.le,le_rfl⟩
  have positive (b : Bool) : 0 < read ((PeriodicIVP.flow.value (state b) duration).val key) := by
    have inherited := fresh (receives b) s
    have first : 0 < Real.exp (-9*duration)*(tau^3/192) :=
      mul_pos (Real.exp_pos _) (by norm_num [tau])
    have second : 0 < duration*tau^2/64 := by norm_num [duration,tau]
    exact (add_pos first second).trans_le inherited
  exact ⟨state true,state false,receives _,receives _,positive _,positive _,
    (opposed s).1.trans_lt (by linarith),(show 0 < 41*duration by positivity).trans_le (opposed s).2⟩

end
end Toromi.ThirdInput
