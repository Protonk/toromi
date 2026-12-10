import Toromi.GlobalControlWindow

namespace Toromi.GlobalControl
open Set Real MeasureTheory Sobolev PeriodicStability EndpointConversion SuccessorProcedure
noncomputable section

private theorem zero_summable (a : State) : Summable (fun k => ‖a.val k‖) := by
  have h := (OpeningWeight.sobolev_fourier 0 _ a.property.1.1 (lower_order a.property.1.1 (by decide) a.property.2)).1
  have eq : profile 0 a.val = fun k => ‖a.val k‖ := by funext k; simp [profile]
  simpa only [eq] using h

private theorem inverse_summable (a : State) : Summable (negativeRow a.val) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) _ (zero_summable a)
  intro k
  by_cases h : k = 0
  · subst k; simp [a.property.1.1]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (frequency_gap h)) (norm_nonneg (a.val k))).trans_eq (one_mul _)

private theorem tri {f e : Coeffs} {m : Lattice → ℝ} (pos : ∀ k, 0 ≤ m k)
    (hf : Summable (fun k => m k*‖f k‖)) (he : Summable (fun k => m k*‖e k‖)) :
    (∑' k, m k*‖f k‖) ≤ (∑' k, m k*‖(f-e) k‖) + ∑' k, m k*‖e k‖ := by
  have row (k : Lattice) : m k*‖(f-e) k‖ ≤ m k*‖f k‖+m k*‖e k‖ := by
    rw [←mul_add]; exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (pos k)
  have s := Summable.of_nonneg_of_le (fun k => mul_nonneg (pos k) (norm_nonneg _)) row (hf.add he)
  rw [←s.tsum_add he]
  apply hf.tsum_le_tsum _ (s.add he)
  intro k
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos k)
  simpa only [Pi.sub_apply,sub_add_cancel] using norm_add_le (f k-e k) (e k)

theorem full_triangle (f e : State) : wiener f.val ≤ wiener (f.val-e.val)+wiener e.val := by
  simpa only [one_mul,wiener] using tri (f := f.val) (e := e.val) (m := fun _ => 1) (fun _ => by norm_num)
    (by simpa only [one_mul] using zero_summable f) (by simpa only [one_mul] using zero_summable e)

private theorem inverse_triangle (f e : State) : minusOne f.val ≤ minusOne (f.val-e.val)+minusOne e.val :=
  tri (fun k => inv_nonneg.mpr (norm_nonneg (vector k))) (inverse_summable f) (inverse_summable e)

private theorem x_nonnegative (f : Coeffs) : 0 ≤ minusOne f :=
  tsum_nonneg (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))

private theorem z_nonnegative (f : Coeffs) : 0 ≤ plusOne f :=
  tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))

private theorem before_of_le {v : State} {s t : ℝ} (h : s ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    before (PeriodicIVP.flow.limit v) s := fun m hm => h.trans_lt (live m hm)

private theorem first_paid (v : State) {T : ℝ} (hT : T ∈ Icc 0 (log 2)) (live : before (PeriodicIVP.flow.limit v) T)
    (init : minusOne (v.val-HeatTest.heat 1) ≤ 1/100) :
    (∫ s in 0..T, (wiener (PeriodicIVP.flow.value v s).val)^2) ≤ 218 := by
  let f (s : ℝ) := PeriodicIVP.flow.value v s
  let e (s : ℝ) := heatErrorState v s
  have whole := (self_masses v (b := 0) (T := T) le_rfl hT.1 (by simpa only [zero_add] using live)).2.1
  simp only [zero_add] at whole
  have cz := (heat_masses v hT.1 live).2.2
  apply HeatTest.heat_budget (x := fun s => minusOne (e s).val) (y := fun s => wiener (e s).val)
    (z := fun s => plusOne (e s).val) hT whole cz
    (fun _ _ => x_nonnegative _) (fun _ _ => z_nonnegative _) (fun _ _ => tsum_nonneg (fun _ => norm_nonneg _))
    (fun s _ => wiener_interpolation (e s))
  · intro s _
    have restore : (f s).val-(e s).val = HeatTest.heat (exp (-s)) := sub_sub_cancel _ _
    have r := full_triangle (f s) (e s)
    rw [restore] at r
    exact r.trans (add_le_add (HeatTest.heat_mass (exp_pos _).le) le_rfl)
  · intro s hs
    exact heat_window v ⟨hs.1,hs.2.trans hT.2⟩ (before_of_le hs.2 live) init

private theorem small_at_handoff (v : State) (live : before (PeriodicIVP.flow.limit v) (log 2))
    (init : minusOne (v.val-HeatTest.heat 1) ≤ 1/100) :
    minusOne (PeriodicIVP.flow.value v (log 2)).val ≤ 1543/800 := by
  let t := log 2
  have pos : 0 ≤ t := log_nonneg (by norm_num)
  have result := heat_window v (T := t) ⟨pos,le_rfl⟩ live init
  have nn := positive_integral (s := t) (T := t) ⟨pos,le_rfl⟩ (fun s _ => z_nonnegative (heatError v s))
  have r : exp (-t) = 1/2 := by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  rw [r,HeatTest.handoff.2.1] at result
  let e := heatErrorState v t
  have cap : minusOne e.val ≤ 359/400 := by
    change minusOne (heatError v t) ≤ _
    linarith only [result,nn]
  have sum := inverse_triangle (PeriodicIVP.flow.value v t) e
  have restore : (PeriodicIVP.flow.value v t).val-e.val = HeatTest.heat (exp (-t)) := sub_sub_cancel _ _
  rw [restore,r] at sum
  have center : minusOne (HeatTest.heat (1/2)) ≤ 2*(1/2)+(1/2)^4/2 := HeatTest.heat_inverse (by norm_num)
  change minusOne (PeriodicIVP.flow.value v t).val ≤ 1543/800
  linarith only [sum,center,cap]

private theorem last_paid (v : State) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (live : before (PeriodicIVP.flow.limit v) (b+T))
    (init : minusOne (PeriodicIVP.flow.value v b).val ≤ 1543/800) :
    (∫ s in 0..T, (wiener (PeriodicIVP.flow.value v (b+s)).val)^2) ≤ 124 := by
  let f (s : ℝ) := PeriodicIVP.flow.value v (b+s)
  have c := self_masses v hb hT live
  apply HeatTest.later_budget (X := fun s => minusOne (f s).val) (Z := fun s => plusOne (f s).val) hT c.2.1 c.2.2
    (fun _ _ => x_nonnegative _) (fun _ _ => z_nonnegative _) (fun s _ => wiener_interpolation (f s))
  intro s hs
  exact self_window v hb hs.1 (before_of_le (add_le_add (le_refl b) hs.2) live) init

/-- A whole-field inverse-length Wiener neighborhood of the initial shears lies
in the global regularity basin at viscosity one. No symmetry of v is required. -/
theorem heat_basin_global (v : State) (init : minusOne (v.val-HeatTest.heat 1) ≤ 1/100) :
    PeriodicIVP.flow.limit v = none := by
  apply global_of_wiener v (B := 342)
  intro t t0 live
  by_cases h : t ≤ log 2
  · exact (first_paid v ⟨t0,h⟩ live init).trans (by norm_num)
  let b := log 2
  have hb : 0 ≤ b := log_nonneg (by norm_num)
  have bt : b ≤ t := le_of_lt (lt_of_not_ge h)
  have early := before_of_le bt live
  have first := first_paid v ⟨hb,le_rfl⟩ early init
  have late := last_paid v (b := b) (T := t-b) hb (sub_nonneg.mpr bt)
    (by simpa only [add_sub_cancel] using live) (small_at_handoff v early init)
  let W (s : ℝ) := (wiener (PeriodicIVP.flow.value v s).val)^2
  have change_clock : (∫ s in 0..t-b, W (b+s)) = ∫ s in b..t, W s := by
    rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]
  change (∫ s in 0..t-b, W (b+s)) ≤ 124 at late
  rw [change_clock] at late
  have whole := (self_masses v (b := 0) (T := t) le_rfl t0 (by simpa only [zero_add] using live)).2.1
  simp only [zero_add] at whole
  have cW : ContinuousOn W (Icc 0 t) := whole.pow 2
  have eq := intervalIntegral.integral_add_adjacent_intervals
    ((cW.mono (Icc_subset_Icc_right bt)).intervalIntegrable_of_Icc (μ := volume) hb)
    ((cW.mono (Icc_subset_Icc_left hb)).intervalIntegrable_of_Icc bt)
  change (∫ s in 0..b, W s) ≤ 218 at first
  change (∫ s in 0..t, W s) ≤ 342
  linarith only [eq,first,late]

/-- Global regularity of the same original maximal flow. -/
theorem original_global : PeriodicIVP.flow.limit SameSolution.original = none := by
  apply heat_basin_global
  change minusOne (coefficients CubicData.C0-HeatTest.heat 1) ≤ _
  rw [HeatTest.heat_initial,sub_self]
  simp [minusOne,negativeRow]

/-- Every admissible fresh realization of the unsigned mass and cubic tube
receives its own global trajectory at every legal opening clock. -/
theorem fresh_global (v : State) {b : ℝ} (clock : b ∈ Icc 0 CubicReference.endTime)
    (analytic : Summable (EndpointConversion.weighted v.val))
    (mass : (∑' k, EndpointConversion.weighted v.val k) ≤ 128)
    (tube : FixedReceiver.l2 (v.val-CubicReference.ref b) ≤ 391*b^4) :
    PeriodicIVP.flow.limit v = none := by
  apply heat_basin_global
  simpa only [minusOne,HeatTest.handoff.1] using (HeatTest.receipt v clock analytic mass tube).2.le

theorem both_witnesses_global (sign : Bool) : PeriodicIVP.flow.limit (NextWitness.state sign) = none := by
  have p := NextWitness.receives sign
  apply fresh_global _ (b := SuccessorBudget.tau) ⟨by norm_num [SuccessorBudget.tau],by norm_num [CubicReference.endTime,
    SuccessorBudget.tau,SuccessorBudget.duration]⟩ p.summable (p.analytic.trans (by norm_num)) p.close

end
end Toromi.GlobalControl
