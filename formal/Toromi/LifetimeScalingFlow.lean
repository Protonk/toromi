import Toromi.LifetimeScalingEquation
import Toromi.LifetimeComparisonEnclosure
import Toromi.LifetimeGlobal

namespace Toromi.Lifetime.Scaling
open Sobolev GlobalControl PeriodicStability SuccessorProcedure Set
noncomputable section

theorem size_rows {N : ℕ} (h : 0 < N) (s : ℕ) (a : Coeffs) :
    sizeAt s (rows N a) = ((N:ℝ)^s*N)*sizeAt s a := by
  unfold sizeAt totalSize
  rw [←sum_rows h (f := fun k => profile s (rows N a) k ^ 2) (fun k hk => by simp [profile,rows_outside a hk])]
  have eq (k : Lattice) : profile s (rows N a) (key N k)^2 =
      ((N:ℝ)^s*N)^2 * profile s a k^2 := by
    rw [profile_key h]; exact mul_pow _ _ _
  simp_rw [eq]
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

private theorem dist_state {N : ℕ} (h : 0 < N) (a b : State) :
    dist (hilbert3 (state h a)) (hilbert3 (state h b)) =
      ((N:ℝ)^3*N)*dist (hilbert3 a) (hilbert3 b) := by
  have ds (u v : State) : dist (hilbert3 u) (hilbert3 v) = sizeAt 3 (u.val-v.val) := by
    rw [dist_eq_norm]
    apply weighted_norm
    intro k
    change length k^3 • u.val k - length k^3 • v.val k = length k^3 • (u.val k-v.val k)
    rw [smul_sub]
  rw [ds,ds]
  change sizeAt 3 (rows N a.val-rows N b.val) = _
  rw [←rows_sub h,size_rows h]

private theorem continuous_scaled {N : ℕ} (h : 0 < N) (v : ℝ → State) {S : Set ℝ}
    (cv : ContinuousOn (fun s => hilbert3 (v s)) S) :
    ContinuousOn (fun s => hilbert3 (state h (v s))) S := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε ep
  have cp : 0 < (N:ℝ)^3*N := by positivity
  obtain ⟨d,dp,close⟩ := Metric.continuousWithinAt_iff.mp (cv t ht) (ε / ((N:ℝ)^3*N)) (div_pos ep cp)
  refine ⟨d,dp,fun s hs near => ?_⟩
  rw [dist_state,mul_comm]
  exact (lt_div_iff₀ cp).mp (close hs near)

/-- A scaled native exact prefix supplies a zero-defect comparison through its
rescaled horizon. Only the original prefix needs to be attained. -/
theorem scaled_prefix {N : ℕ} (h : 0 < N) (a : State) {H : ℝ}
    (hH : H ∈ (flowPrefix a).attained) :
    observable (state h a) = Real.exp (-flowAction a H) *
      observable (state h (PeriodicIVP.flow.value a H)) := by
  let c : ℝ := (N:ℝ)^2
  have cp : 0 < c := by dsimp [c]; positivity
  let u := PeriodicIVP.flow.value a
  let v := fun s : ℝ => state h (u (c*s))
  have end_time : c*(H/c) = H := by field_simp
  have maps : MapsTo (fun s : ℝ => c*s) (Icc 0 (H/c)) (Icc 0 H) := by
    intro s hs
    exact ⟨mul_nonneg cp.le hs.1,(mul_le_mul_of_nonneg_left hs.2 cp.le).trans_eq end_time⟩
  have cv := (continuous_scaled h u (PeriodicIVP.flow.continuous3 a H hH.1 hH.2)).comp
    (continuous_const.mul continuous_id).continuousOn maps
  have dv (t : ℝ) (ht : t ∈ Ico 0 (H/c)) (k : Lattice) :
      HasDerivWithinAt (fun s => (v s).val k) (vectorField 1 (v t).val k + 0) (Ici t) t := by
    change HasDerivWithinAt (fun s => rows N (u (c*s)).val k) (vectorField 1 (rows N (u (c*t)).val) k + 0) _ _
    by_cases hk : k ∈ range (key N)
    · obtain ⟨p,rfl⟩ := hk
      simp only [rows_key h,vectorField_key h,add_zero]
      have live : before (PeriodicIVP.flow.limit a) (c*t) :=
        fun m hm => (mul_lt_mul_of_pos_left ht.2 cp).trans_eq end_time |>.trans (hH.2 m hm)
      have orig := OpeningWeight.coefficient_right PeriodicIVP.flow a p (mul_nonneg cp.le ht.1) live
      have tm : HasDerivWithinAt (fun s : ℝ => c*s) c (Ici t) t := by
        simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt (s := Ici t)
      have d := orig.scomp t tm (fun s hs => mul_le_mul_of_nonneg_left hs cp.le)
      have scaled := d.const_smul (N:ℝ)
      have factor : (N:ℝ)^3 = N*c := by dsimp [c]; ring
      rw [factor,mul_smul]
      exact scaled
    · simp only [rows_outside _ hk,vectorField_outside _ hk,add_zero]
      exact (hasDerivAt_const t (0:CVec)).hasDerivWithinAt
  have seg := observable_residual (state h a) v (fun _ _ => 0) (fun _ => 0)
    (div_nonneg hH.1 cp.le) cv continuousOn_const (fun _ _ => le_rfl) dv (fun _ _ _ => by simp [negativeRow])
  have start : v 0 = state h a := by simp [v,u,PeriodicIVP.flow.initial]
  have finish : v (H/c) = state h (u H) := by simp [v,end_time]
  have pay : pathWeight (fun s => wiener (v s).val) (H/c) = Real.exp (-flowAction a H) := by
    unfold pathWeight flowAction flowDensity
    congr 2
    exact (action_rows h (fun s => (u s).val) (H/c)).trans (by rw [←show c=(N:ℝ)^2 from rfl,end_time])
  simpa only [start,finish,pay,sub_self,minusOne,negativeRow,Pi.zero_apply,norm_zero,mul_zero,
    tsum_zero,intervalIntegral.integral_zero,zero_add,abs_nonpos_iff,sub_eq_zero] using seg

/-- The lifetime observable of the actual viscosity-one periodic equation is
invariant under every positive integer covering with critical amplitude. -/
theorem observable_state {N : ℕ} (h : 0 < N) (a : State) :
    observable (state h a) = observable a := by
  have upper : observable (state h a) ≤ observable a := by
    apply lower_bound
    intro t ht
    rw [scaled_prefix h a ht]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (G_le_one _)
  apply le_antisymm upper
  cases life : PeriodicIVP.flow.limit a with
  | some m => rw [zero_of_breakdown a life]; exact G_nonneg _
  | none =>
    by_contra! lt
    let e := (observable a-observable (state h a))/3
    have ep : 0 < e := div_pos (sub_pos.mpr lt) (by norm_num)
    let T := 1+26*(FixedReceiver.l2 a.val)^2/e^2
    have th : 0 ≤ T := by dsimp [T]; positivity
    have time : 26*(FixedReceiver.l2 a.val)^2 < T*e^2 := by
      dsimp [T]; rw [add_mul,div_mul_cancel₀ _ (sq_pos_of_pos ep).ne']; linarith [sq_pos_of_pos ep]
    obtain ⟨t,ht,small⟩ := entry_on_prefix a ep th (by simp [before,life]) time
    have live : t ∈ (flowPrefix a).attained := ⟨ht.1,by simp [before,life]⟩
    let p := Real.exp (-flowAction a t)
    have pn : 0 ≤ p := (Real.exp_pos _).le
    have p1 : p ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have pos := (flowPrefix a).mono (flowPrefix a).zero_mem live ht.1
      change flowAction a 0 ≤ flowAction a t at pos
      have z : flowAction a 0 = 0 := (flowPrefix a).action_zero
      rw [z] at pos
      exact neg_nonpos.mpr pos
    let b := PeriodicIVP.flow.value a t
    have floor := terminal_floor (state h b)
    change 1-3*minusOne (rows N b.val) ≤ observable (state h b) at floor
    rw [minusOne_rows h] at floor
    have cap : observable b ≤ 1 := G_le_one _
    have term : p*(observable b-observable (state h b)) ≤ 3*minusOne b.val :=
      (mul_le_mul_of_nonneg_left (by linarith : observable b-observable (state h b) ≤ 3*minusOne b.val) pn).trans
        (mul_le_of_le_one_left (mul_nonneg (by norm_num) (minusOne_nonneg _)) p1)
    have old : observable a = p*observable b := observable_restart a live
    have scaled : observable (state h a) = p*observable (state h b) := scaled_prefix h a live
    change minusOne b.val < (observable a-observable (state h a))/3 at small
    rw [mul_sub,←old,←scaled] at term
    linarith

end
end Toromi.Lifetime.Scaling
