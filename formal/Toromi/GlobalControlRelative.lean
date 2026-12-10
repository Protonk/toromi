import Toromi.GlobalControlPerturbation
import Toromi.GlobalControlFlow
import Toromi.GlobalControlGlobal

namespace Toromi.GlobalControl
open Sobolev PeriodicStability SuccessorProcedure SameSolution Set Finset Real MeasureTheory
noncomputable section

/-- Fresh elapsed state minus the actual original solution at its absolute
reference clock b+s. Every coefficient evolves by its own full unforced IVP. -/
def relativeState (v : State) (b s : ℝ) : State :=
  let f := PeriodicIVP.flow.value v s
  let g := DoubledShear.u (b+s)
  ⟨f.val-g.val,SuccessorStrong.admissible_sub f.property.1 g.property.1,
    SuccessorStrong.regular_sub f.property.2 g.property.2⟩

private theorem relative_hilbert (v : State) {b T : ℝ} (hb : 0≤b) (hT : 0≤T)
    (flive : before (PeriodicIVP.flow.limit v) T) (glive : before (PeriodicIVP.flow.limit original) (b+T)) :
    ContinuousOn (fun s => hilbert3 (relativeState v b s)) (Icc 0 T) := by
  apply ((PeriodicIVP.flow.continuous3 v T hT flive).sub (self_hilbert original hb hT glive)).congr
  intro s _
  apply lp.ext
  funext k
  change length k^3 • ((PeriodicIVP.flow.value v s).val k-(DoubledShear.u (b+s)).val k) =
    length k^3 • (PeriodicIVP.flow.value v s).val k - length k^3 • (DoubledShear.u (b+s)).val k
  rw [smul_sub]

private theorem relative_integrated (v : State) {b T : ℝ} (hb : 0≤b) (hT : 0≤T)
    (flive : before (PeriodicIVP.flow.limit v) T) (glive : before (PeriodicIVP.flow.limit original) (b+T)) :
    let w (s : ℝ) := (relativeState v b s).val
    minusOne (w T)+(∫ s in 0..T,plusOne (w s)) ≤ minusOne (w 0)+
      ∫ s in 0..T,wiener (DoubledShear.u (b+s)).val*wiener (w s)+wiener (w s)^2/2 := by
  intro w
  let f := PeriodicIVP.flow.value v
  let g (s : ℝ) := DoubledShear.u (b+s)
  let force (s : ℝ) (k : Lattice) := bilinear (f s).val (f s).val k-bilinear (g s).val (g s).val k
  have cc := relative_hilbert v hb hT flive glive
  have h := path_masses cc (fun t _ => (relativeState v b t).property.1.1) (fun _ _ _ => rfl)
  have cA := (self_masses original hb hT glive).2.1
  have sums (s : ℝ) := summable_masses (relativeState v b s).property.1.1
    (lower_order (relativeState v b s).property.1.1 (by decide : 3≤5) (relativeState v b s).property.2)
  apply integrated_wiener (w := w) (force := force) hT (coefficient_path _ cc)
    ((cA.mul h.2.1).add ((h.2.1.pow 2).div_const 2)) (fun s _ => (sums s).1) (fun s _ => (sums s).2.2) h.2.2
  · intro s hs k
    have df := OpeningWeight.coefficient_right PeriodicIVP.flow v k hs.1 (fun n hn => hs.2.trans (flive n hn))
    have db := OpeningWeight.coefficient_right PeriodicIVP.flow original k (add_nonneg hb hs.1)
      (fun n hn => by linarith only [hs.2,glive n hn])
    have clock : HasDerivWithinAt (fun t : ℝ => b+t) 1 (Ici s) s := ((hasDerivAt_id s).const_add b).hasDerivWithinAt
    have dg := db.scomp s clock (fun t ht => show b+s ≤ b+t from add_le_add le_rfl ht)
    convert! df.sub dg using 1
    simp only [w,relativeState,force,f,g,DoubledShear.u,Pi.sub_apply,one_smul,
      vectorField,PeriodicStability.laplacian,smul_sub]
    abel
  · intro s _ S
    have pair := wiener_difference (f s) (g s)
    exact (pair.1.sum_le_tsum S (fun k _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).trans pair.2

/-- A paid global reference Wiener budget controls every fresh realization on
its own attained prefixes. It supplies a much smaller discrepancy estimate
than globality of the fresh IVP alone. -/
theorem fresh_relative (v : State) {b : ℝ} (clock : b ∈ Icc 0 CubicReference.endTime)
    (analytic : Summable (EndpointConversion.weighted v.val))
    (mass : (∑' k, EndpointConversion.weighted v.val k) ≤ 128)
    (tube : FixedReceiver.l2 (v.val-CubicReference.ref b) ≤ 391*b^4)
    (global : PeriodicIVP.flow.limit original = none)
    (price : ∀ t,0≤t → (∫ s in 0..t,wiener (DoubledShear.u s).val^2) ≤ 90)
    {T : ℝ} (hT : 0≤T) (flive : before (PeriodicIVP.flow.limit v) T) :
    minusOne (relativeState v b T).val + (1/20)*(∫ s in 0..T,plusOne (relativeState v b s).val) < 1/20 ∧
    (∫ s in 0..T,wiener (PeriodicIVP.flow.value v s).val^2) < 181 := by
  let w (s : ℝ) := (relativeState v b s).val
  let f := PeriodicIVP.flow.value v
  let g (s : ℝ) := DoubledShear.u (b+s)
  let A (s : ℝ) := wiener (g s).val
  let y (s : ℝ) := wiener (w s)
  have life (t : ℝ) : before (PeriodicIVP.flow.limit original) t := by simp [before,global]
  have cc := relative_hilbert v clock.1 hT flive (life _)
  have h := path_masses cc (fun t _ => (relativeState v b t).property.1.1) (fun _ _ _ => rfl)
  have aC : ContinuousOn A (Icc 0 T) := (self_masses original clock.1 hT (life _)).2.1
  have direct (t : ℝ) (ht : 0≤t) : ContinuousOn (fun s => wiener (DoubledShear.u s).val) (Icc 0 t) := by
    simpa only [zero_add,DoubledShear.u] using (self_masses original (b := 0) le_rfl ht (life _)).2.1
  have budget (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ s in 0..t,A s^2) ≤ 90 := by
    change (∫ s in 0..t, (fun r => wiener (DoubledShear.u r).val^2) (b+s)) ≤ 90
    rw [intervalIntegral.integral_comp_add_left (fun r => wiener (DoubledShear.u r).val^2) b,add_zero]
    have nz := add_nonneg clock.1 ht.1
    apply le_trans _ (price (b+t) nz)
    exact intervalIntegral.integral_mono_interval clock.1 (le_add_of_nonneg_right ht.1) le_rfl
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (((direct _ nz).pow 2).intervalIntegrable_of_Icc nz)
  have init := (receipt v clock analytic mass tube).2.le
  have initial : minusOne (w 0) ≤ 1/2^44 := by
    simpa only [w,relativeState,PeriodicIVP.flow.initial,add_zero,minusOne] using init
  have paid := perturbation_prefix (x := fun s => minusOne (w s)) (y := y) (z := fun s => plusOne (w s)) (A := A)
    hT h.2.1 h.2.2 aC (fun s _ => tsum_nonneg (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)))
    (fun s _ => tsum_nonneg (fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
    (fun s _ => wiener_interpolation (relativeState v b s)) initial budget
    (fun s hs => relative_integrated v clock.1 hs.1 (fun n hn => hs.2.trans_lt (flive n hn)) (life _))
  refine ⟨paid.1,?_⟩
  have fc : ContinuousOn (fun s => wiener (f s).val) (Icc 0 T) := by
    simpa only [zero_add,f] using (self_masses v (b := 0) le_rfl hT (by simpa only [zero_add] using flive)).2.1
  have bound (s : ℝ) : wiener (f s).val^2 ≤ 2*A s^2+2*y s^2 := by
    have tri : wiener (f s).val ≤ y s + A s := full_triangle (f s) (g s)
    have sq := pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) tri 2
    change wiener (f s).val^2 ≤ (y s+A s)^2 at sq
    nlinarith only [sq,sq_nonneg (A s-y s)]
  have cr : ContinuousOn (fun s => 2*A s^2+2*y s^2) (Icc 0 T) :=
    ((aC.pow 2).const_mul 2).add ((h.2.1.pow 2).const_mul 2)
  have cmp := intervalIntegral.integral_mono_on (μ := volume) hT ((fc.pow 2).intervalIntegrable_of_Icc hT)
    (cr.intervalIntegrable_of_Icc hT) (fun s _ => bound s)
  change (∫ s in 0..T,wiener (f s).val^2) ≤ ∫ s in 0..T,2*A s^2+2*y s^2 at cmp
  rw [intervalIntegral.integral_add (f := fun s => 2*A s^2) (g := fun s => 2*y s^2) (((aC.pow 2).const_mul 2).intervalIntegrable_of_Icc hT)
    (((h.2.1.pow 2).const_mul 2).intervalIntegrable_of_Icc hT),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at cmp
  change (∫ s in 0..T,wiener (f s).val^2) < 181
  linarith only [paid.2,cmp,budget T ⟨hT,le_rfl⟩]

/-- With the original strain inequality supplied, the sharp perturbation
budget and the fresh continuation follow by comparison to the original
trajectory alone. Both constants are uniform over the fresh IVPs. -/
theorem fresh_relative_of_strain (hyp : StrainEstimate) (v : State) {b : ℝ} (clock : b ∈ Icc 0 CubicReference.endTime)
    (analytic : Summable (EndpointConversion.weighted v.val)) (mass : (∑' k, EndpointConversion.weighted v.val k) ≤ 128)
    (tube : FixedReceiver.l2 (v.val-CubicReference.ref b) ≤ 391*b^4) :
    PeriodicIVP.flow.limit v = none ∧ ∀ T,0≤T →
      minusOne (relativeState v b T).val + (1/20)*(∫ s in 0..T,plusOne (relativeState v b s).val) < 1/20 ∧
      (∫ s in 0..T,wiener (PeriodicIVP.flow.value v s).val^2) < 181 := by
  have og := original_of_strain hyp
  have paid {T : ℝ} (ht : 0≤T) (live : before (PeriodicIVP.flow.limit v) T) :=
    fresh_relative v clock analytic mass tube og.1 (fun t ht => (og.2 t ht).2.le) ht live
  have g := global_of_wiener v (fun _ ht live => (paid ht live).2.le)
  exact ⟨g,fun T ht => paid ht (by simp [before,g])⟩

end
end Toromi.GlobalControl
