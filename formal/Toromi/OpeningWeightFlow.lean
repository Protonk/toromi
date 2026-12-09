import Toromi.OpeningWeightBase
import Toromi.MildEquation

namespace Toromi.OpeningWeight
open Sobolev PeriodicStability SuccessorProcedure Set Real MeasureTheory
open scoped Topology
noncomputable section

private def lift (v : State) : MildState.State :=
  MildState.packed v.val (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2) v.property.1

private theorem raw_lift (v : State) : MildState.raw (lift v) = v.val := by
  funext k
  exact PeriodicL2.unweight_modes v.property.1.1
    (show ∀ k, hilbert3 v k = weighted 3 v.val k from fun _ => rfl) k

private def forceAt (k : Lattice) (v : MildState.State) := (length k^3)⁻¹ • MildEquation.force k v

private theorem force_eq (k : Lattice) (v : MildState.State) :
    forceAt k v = bilinear (MildState.raw v) (MildState.raw v) k := by
  rw [forceAt,MildEquation.force_mode]
  by_cases hk : k = 0
  · subst k
    have hz := (MildState.product_admissible (MildState.raw_admissible v) (MildState.raw_admissible v)
      (MildState.raw_converges v v)).1
    simp [hz,weighted]
  · have pos := (zero_lt_one.trans_le (frequency_gap hk)).ne'
    simp [weighted,smul_smul,pos]

private theorem earlier {l : Option ℝ} {a b : ℝ} (hb : before l b) (h : a ≤ b) : before l a :=
  fun n hn => h.trans_lt (hb n hn)

theorem shifted_continuous {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} {a T : ℝ} (ha : 0 ≤ a)
    (hc : ContinuousOn f (Icc 0 (a+T))) : ContinuousOn (fun s => f (a+s)) (Icc 0 T) :=
  hc.comp (continuous_const.add continuous_id).continuousOn
    (fun _ hs => ⟨add_nonneg ha hs.1,add_le_add le_rfl hs.2⟩)

theorem capped_path (M : SameSolution.MaximalIVP) (v : State) (N : ℕ) {T : ℝ} (t0 : 0 ≤ T)
    (life : before (M.limit v) T) : ContinuousOn (fun s => amount N (M.value v s).val) (Icc 0 T) := by
  have hc := (amount_continuous N).comp_continuousOn (M.continuous3 v T t0 life)
  apply hc.congr
  intro t _
  have f : (fun k => PeriodicL2.unweight (hilbert3 (M.value v t)) k) = (M.value v t).val :=
    funext (PeriodicL2.unweight_modes (M.value v t).property.1.1 (fun _ => rfl))
  exact congrArg (amount N) f.symm

theorem force_continuous (M : SameSolution.MaximalIVP) (v : State) (k : Lattice)
    {T : ℝ} (t0 : 0 ≤ T) (life : before (M.limit v) T) :
    ContinuousOn (fun s => bilinear (M.value v s).val (M.value v s).val k) (Icc 0 T) := by
  have hl : ContinuousOn (fun s => lift (M.value v s)) (Icc 0 T) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (M.continuous3 v T t0 life)
  have hf : Continuous (forceAt k) := (continuous_const (y := (length k^3)⁻¹)).smul (MildEquation.continuous_force k)
  apply (hf.comp_continuousOn hl).congr
  intro s _
  simp only [Function.comp_apply,force_eq,raw_lift]

private def mode (k : Lattice) : Hilbert →L[ℝ] CVec :=
  (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight

private theorem mode_at (v : State) (k : Lattice) : mode k (hilbert3 v) = v.val k :=
  PeriodicL2.unweight_modes v.property.1.1 (fun _ => rfl) k

theorem coefficient_right (M : SameSolution.MaximalIVP) (v : State) (k : Lattice)
    {s : ℝ} (s0 : 0 ≤ s) (life : before (M.limit v) s) :
    HasDerivWithinAt (fun x => (M.value v x).val k) (vectorField 1 (M.value v s).val k) (Ici s) s := by
  have d := M.equation v s s0 life
  have diff := (mode k).hasFDerivAt.comp_hasDerivWithinAt s d.right
  change HasDerivWithinAt (fun x => mode k (hilbert3 (M.value v x))) (mode k d.du) (Ici s) s at diff
  have b0 := (MildState.product_admissible (M.value v s).property.1 (M.value v s).property.1
    (convolution_converges (lower_order d.legal.1 (by decide : 0 ≤ 5) d.spatial)
      (lower_order d.legal.1 (by decide : 1 ≤ 5) d.spatial))).1
  have v0 : vectorField 1 (M.value v s).val 0 = 0 := by
    simp [vectorField,PeriodicStability.laplacian,(M.value v s).property.1.1,b0]
  have eval : mode k d.du = vectorField 1 (M.value v s).val k :=
    PeriodicL2.unweight_modes v0 d.equation k
  simpa only [mode_at,eval] using diff

/-- Variation of constants from any existing physical time of the same maximal trajectory. -/
theorem duhamel_from (M : SameSolution.MaximalIVP) (v : State) (k : Lattice) {start T : ℝ}
    (ha : 0 ≤ start) (t0 : 0 ≤ T) (life : before (M.limit v) (start+T)) :
    (M.value v (start+T)).val k = exp (-T*length k^2) • (M.value v start).val k +
      ∫ s in (0:ℝ)..T, exp (-(T-s)*length k^2) • bilinear (M.value v (start+s)).val (M.value v (start+s)).val k := by
  let a := length k^2
  let y (s : ℝ) := (M.value v (start+s)).val k
  let b (s : ℝ) := bilinear (M.value v (start+s)).val (M.value v (start+s)).val k
  have cy : ContinuousOn y (Icc 0 T) := by
    have c := (mode k).continuous.comp_continuousOn (M.continuous3 v (start+T) (add_nonneg ha t0) life)
    simpa only [Function.comp_def,mode_at,y] using shifted_continuous ha c
  have cb : ContinuousOn b (Icc 0 T) := shifted_continuous ha (force_continuous M v k (add_nonneg ha t0) life)
  have m : Continuous (fun s : ℝ => exp (s*a)) := continuous_exp.comp (continuous_id.mul continuous_const)
  have hder (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivWithinAt (fun x => exp (x*a) • y x)
      (exp (s*a) • b s) (Ioi s) s := by
    have dshift : HasDerivWithinAt (fun x : ℝ => start+x) 1 (Ioi s) s :=
      ((hasDerivAt_id s).const_add start).hasDerivWithinAt
    have dy := coefficient_right M v k (add_nonneg ha hs.1.le) (earlier life (add_le_add le_rfl hs.2.le))
    have yd := dy.scomp s dshift (fun x hx => show start+s ≤ start+x from add_le_add le_rfl (le_of_lt hx))
    have yd' : HasDerivWithinAt y ((-a) • y s+b s) (Ioi s) s := by
      simpa only [y,a,b,Function.comp_def,vectorField,one_smul,PeriodicStability.laplacian] using yd
    have md : HasDerivAt (fun x : ℝ => exp (x*a)) (exp (s*a)*a) s := by
      simpa using ((hasDerivAt_id s).mul_const a).exp
    have product := md.hasDerivWithinAt.smul yd'
    have cancel : exp (s*a) • ((-a) • y s+b s) + (exp (s*a)*a) • y s = exp (s*a) • b s := by
      rw [smul_add,smul_smul,mul_neg,neg_smul]; abel
    rw [cancel] at product
    exact product
  have formula := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun s => exp (s*a) • y s) (f' := fun s => exp (s*a) • b s) t0 (m.continuousOn.smul cy)
    hder ((m.continuousOn.smul cb).intervalIntegrable_of_Icc t0)
  have initial : y 0 = (M.value v start).val k := by simp [y]
  simp only [zero_mul,exp_zero,one_smul,initial] at formula
  have collect : exp (T*a) • y T = (M.value v start).val k + ∫ s in (0:ℝ)..T, exp (s*a) • b s := by rw [formula]; abel
  calc y T = exp (-T*a) • (exp (T*a) • y T) := by rw [smul_smul,←Real.exp_add]; simp
       _ = exp (-T*a) • (M.value v start).val k + exp (-T*a) • ∫ s in (0:ℝ)..T, exp (s*a) • b s := by rw [collect,smul_add]
       _ = _ := by
          rw [←intervalIntegral.integral_smul]
          congr 1
          apply intervalIntegral.integral_congr
          intro s _
          change exp (-T*a) • (exp (s*a) • b s) = exp (-(T-s)*a) • b s
          rw [smul_smul,←exp_add, show -T*a+s*a=-(T-s)*a by ring]

/-- The initial-time specialization uses the prescribed initial state. -/
theorem duhamel (M : SameSolution.MaximalIVP) (v : State) (k : Lattice) {T : ℝ}
    (t0 : 0 ≤ T) (life : before (M.limit v) T) :
    (M.value v T).val k = exp (-T*length k^2) • v.val k +
      ∫ s in (0:ℝ)..T, exp (-(T-s)*length k^2) • bilinear (M.value v s).val (M.value v s).val k := by
  simpa only [zero_add,M.initial] using duhamel_from M v k (start := 0) le_rfl t0 (by simpa using life)

end
end Toromi.OpeningWeight
