import Toromi.GlobalControlWindowData
import Toromi.GlobalControlContinuity

namespace Toromi.GlobalControl
open Sobolev PeriodicStability SuccessorProcedure HeatTest Set Finset Real MeasureTheory
noncomputable section

theorem wiener_interpolation (v : State) :
    (wiener v.val)^2 ≤ minusOne v.val*plusOne v.val := by
  let x := negativeRow v.val
  let z := profile 1 v.val
  have sums := summable_masses v.property.1.1 (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)
  have xn (k : Lattice) : 0 ≤ x k := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  have zn (k : Lattice) : 0 ≤ z k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have identity (k : Lattice) : sqrt (x k)*sqrt (z k) = ‖v.val k‖ := by
    by_cases hk : k = 0
    · simp [hk,x,z,negativeRow,profile,v.property.1.1]
    have nonzero := (zero_lt_one.trans_le (frequency_gap hk)).ne'
    rw [←sqrt_mul (xn k)]
    have prod : x k*z k = ‖v.val k‖^2 := by
      dsimp [x,z,negativeRow,profile]; rw [pow_one]; field_simp
    rw [prod,sqrt_sq (norm_nonneg _)]
  have pay (S : Finset Lattice) : (∑ k ∈ S, ‖v.val k‖) ≤ sqrt (minusOne v.val)*sqrt (plusOne v.val) := by
    have b := sum_sqrt_mul_sqrt_le S xn zn
    simp only [identity] at b
    exact b.trans (mul_le_mul (sqrt_le_sqrt (sums.1.sum_le_tsum S (fun _ _ => xn _)))
      (sqrt_le_sqrt (sums.2.2.sum_le_tsum S (fun _ _ => zn _))) (sqrt_nonneg _) (sqrt_nonneg _))
  have h : wiener v.val ≤ sqrt (minusOne v.val)*sqrt (plusOne v.val) := Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) pay
  have positive : 0 ≤ wiener v.val := tsum_nonneg (fun _ => norm_nonneg _)
  have X : 0 ≤ minusOne v.val := tsum_nonneg xn
  have Z : 0 ≤ plusOne v.val := tsum_nonneg zn
  apply (pow_le_pow_left₀ positive h 2).trans_eq
  rw [mul_pow,sq_sqrt X,sq_sqrt Z]

theorem coefficient_path {T : ℝ} (w : ℝ → State) (c : ContinuousOn (fun s => hilbert3 (w s)) (Icc 0 T)) (k : Lattice) :
    ContinuousOn (fun s => (w s).val k) (Icc 0 T) := by
  let eval := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
  apply (eval.continuous.comp_continuousOn c).congr
  intro s _
  exact (PeriodicL2.unweight_modes (w s).property.1.1 (fun _ => rfl) k).symm

theorem heat_masses (v : State) {T : ℝ} (hT : 0 ≤ T) (live : before (PeriodicIVP.flow.limit v) T) :
    ContinuousOn (fun s => minusOne (heatError v s)) (Icc 0 T) ∧
    ContinuousOn (fun s => wiener (heatError v s)) (Icc 0 T) ∧
    ContinuousOn (fun s => plusOne (heatError v s)) (Icc 0 T) :=
  path_masses (heat_error_continuous v hT live) (fun t _ => (heatErrorState v t).property.1.1) (fun _ _ _ => rfl)

theorem self_hilbert (v : State) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (b+T)) :
    ContinuousOn (fun s => hilbert3 (PeriodicIVP.flow.value v (b+s))) (Icc 0 T) :=
  OpeningWeight.shifted_continuous hb (PeriodicIVP.flow.continuous3 v (b+T) (add_nonneg hb hT) live)

theorem self_masses (v : State) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (b+T)) :
    let u := fun s => (PeriodicIVP.flow.value v (b+s)).val
    ContinuousOn (fun s => minusOne (u s)) (Icc 0 T) ∧ ContinuousOn (fun s => wiener (u s)) (Icc 0 T) ∧
      ContinuousOn (fun s => plusOne (u s)) (Icc 0 T) :=
  path_masses (self_hilbert v hb hT live) (fun t _ => (PeriodicIVP.flow.value v (b+t)).property.1.1) (fun _ _ _ => rfl)

theorem heat_integrated (v : State) {T : ℝ} (hT : 0 ≤ T) (live : before (PeriodicIVP.flow.limit v) T) :
    let w := heatError v
    minusOne (w T)+(∫ s in (0:ℝ)..T, plusOne (w s)) ≤ minusOne (w 0)+
      ∫ s in (0:ℝ)..T, amplitude (exp (-s))*wiener (w s)+(wiener (w s))^2/2+defect (exp (-s)) := by
  intro w
  let u := PeriodicIVP.flow.value v
  let N (s : ℝ) := bilinear (u s).val (u s).val
  have m := heat_masses v hT live
  have cc := coefficient_path (heatErrorState v) (heat_error_continuous v hT live)
  have sums (s : ℝ) := summable_masses (heatErrorState v s).property.1.1
    (lower_order (heatErrorState v s).property.1.1 (by decide : 3 ≤ 5) (heatErrorState v s).property.2)
  have ca : ContinuousOn (fun s => amplitude (exp (-s))*wiener (w s)+(wiener (w s))^2/2+defect (exp (-s))) (Icc 0 T) := by
    have cy : ContinuousOn (fun s => wiener (w s)) (Icc 0 T) := m.2.1
    have c1 : Continuous (fun s : ℝ => amplitude (exp (-s))) := by unfold amplitude; fun_prop
    have c2 : Continuous (fun s : ℝ => defect (exp (-s))) := by unfold HeatTest.defect; fun_prop
    exact ((c1.continuousOn.mul cy).add ((cy.pow 2).div_const 2)).add c2.continuousOn
  exact integrated_wiener (w := w) (force := N) hT cc ca (fun s _ => (sums s).1) (fun s _ => (sums s).2.2) m.2.2
    (fun s hs => heat_error_derivative v hs.1 (fun n hn => hs.2.trans (live n hn))) (fun s _ => heat_source_price v s)

theorem self_integrated (v : State) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (b+T)) :
    let u := fun s => (PeriodicIVP.flow.value v (b+s)).val
    minusOne (u T)+(∫ s in (0:ℝ)..T, plusOne (u s)) ≤ minusOne (u 0)+∫ s in (0:ℝ)..T, (wiener (u s))^2/2 := by
  intro u
  let f (s : ℝ) := PeriodicIVP.flow.value v (b+s)
  have cc := coefficient_path f (self_hilbert v hb hT live)
  have m := self_masses v hb hT live
  have sums (s : ℝ) := summable_masses (f s).property.1.1 (lower_order (f s).property.1.1 (by decide : 3 ≤ 5) (f s).property.2)
  apply integrated_wiener (w := u) (force := fun s => bilinear (u s) (u s)) hT cc ((m.2.1.pow 2).div_const 2)
    (fun s _ => (sums s).1) (fun s _ => (sums s).2.2) m.2.2
  · intro s hs k
    have d := OpeningWeight.coefficient_right PeriodicIVP.flow v k (add_nonneg hb hs.1)
      (fun n hn => by linarith only [hs.2,live n hn])
    have clock : HasDerivWithinAt (fun t : ℝ => b+t) 1 (Ici s) s := ((hasDerivAt_id s).const_add b).hasDerivWithinAt
    have der := d.scomp s clock (fun t ht => show b+s ≤ b+t from add_le_add le_rfl ht)
    simpa only [Function.comp_def,one_smul,vectorField,PeriodicStability.laplacian] using der
  · intro s _ S
    have law := wiener_self (f s)
    exact (law.1.sum_le_tsum S (fun k _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).trans law.2

/-- On every attained prefix up to the heat handoff, starting from the priced incoming mismatch. -/
theorem heat_window (v : State) {T : ℝ} (hT : T ∈ Icc 0 (log 2)) (live : before (PeriodicIVP.flow.limit v) T)
    (init : minusOne (v.val-heat 1) ≤ 1/100) :
    minusOne (heatError v T)+(1/100)*(∫ s in (0:ℝ)..T, plusOne (heatError v s)) ≤ barrier (exp (-T)) := by
  have cm := heat_masses v hT.1 live
  apply heat_prefix hT cm.2.1 cm.2.2 (fun s _ => tsum_nonneg (fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
    (fun s _ => wiener_interpolation (heatErrorState v s))
  · change minusOne (heatError v 0) ≤ 1/100
    simpa only [heatError,PeriodicIVP.flow.initial,heatState,neg_zero,exp_zero] using init
  · exact fun s hs => heat_integrated v hs.1 (fun n hn => hs.2.trans_lt (live n hn))

/-- The same unforced state at a paid physical clock supplies the start of every later attained prefix. -/
theorem self_window (v : State) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (b+T)) (init : minusOne (PeriodicIVP.flow.value v b).val ≤ 1543/800) :
    minusOne (PeriodicIVP.flow.value v (b+T)).val+(1/32)*(∫ s in (0:ℝ)..T, plusOne (PeriodicIVP.flow.value v (b+s)).val) ≤ 31/16 := by
  have cm := self_masses v hb hT live
  apply after_handoff hT cm.2.1 cm.2.2 (fun s _ => tsum_nonneg (fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
    (fun s _ => wiener_interpolation (PeriodicIVP.flow.value v (b+s)))
  · simpa only [add_zero] using init
  · exact fun s hs => self_integrated v hb hs.1 (fun n hn => (add_le_add le_rfl hs.2).trans_lt (live n hn))

end
end Toromi.GlobalControl
