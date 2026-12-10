import Toromi.LifetimeGlobal

namespace LifetimeClient
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.EndpointConversion
open Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Set
noncomputable section

/-- The real field e₃ cos(3x+4y) on the probability-normalized torus. -/
def velocity := ThreeShear.realVec 0 0 (1/2)
def rows : Poly := [⟨⟨-3,-4,0⟩,velocity⟩,⟨⟨3,4,0⟩,velocity⟩]

theorem zero_nonlinearity : Sparse.B rows rows = [] := by decide +kernel

def datum : State := ⟨coefficients rows,FiniteEvolution.admissible rows
  (by decide +kernel) (by decide +kernel) (by decide +kernel),finite_square_summable 5 rows⟩

private def lo : Lattice := seat ⟨-3,-4,0⟩
private def hi : Lattice := seat ⟨3,4,0⟩

private theorem distinct : lo ≠ hi := by decide +kernel
private theorem lo_len : length lo = 5 := by
  norm_num [lo,seat,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
private theorem hi_len : length hi = 5 := by
  norm_num [hi,seat,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
private theorem half : ‖packed velocity‖ = 1/2 := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/2)).mpr
  norm_num [packed,velocity,ThreeShear.realVec,Interpretation.component,Interpretation.embed,
    Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply,show (2 : Fin 3) ≠ 0 by decide]

private theorem modes (k : Lattice) :
    datum.val k = (if k = lo then packed velocity else 0) + (if k = hi then packed velocity else 0) := by
  change coefficients rows k = _
  simp only [rows,coefficients_cons,show coefficients [] k = 0 from coefficients_zero _ _ rfl,add_zero]
  change (if k = lo then packed velocity + (if k = hi then packed velocity else 0) else (if k = hi then packed velocity else 0)) = _
  split_ifs <;> simp

theorem inverse_mass : minusOne datum.val = 1/5 := by
  have eq (k : Lattice) : negativeRow datum.val k =
      (if k = lo then (1/10:ℝ) else 0) + (if k = hi then (1/10:ℝ) else 0) := by
    rw [negativeRow,modes]
    by_cases a : k = lo
    · subst k; norm_num [distinct,lo_len,half]
    by_cases b : k = hi
    · subst k; norm_num [distinct.symm,hi_len,half]
    simp [a,b]
  unfold minusOne
  simp_rw [eq]
  rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {lo}) (by simp))
    (summable_of_ne_finset_zero (s := {hi}) (by simp))]
  norm_num [tsum_ite_eq']

/-- A concrete bound for this oblique datum, obtained by importing the native
lifetime law and paying the two signed frequencies in its library norm. -/
theorem oblique_lower : Real.exp (-(2/5:ℝ)) ≤ observable datum := by
  have h := lower_of_small_entry datum (b := 0) (flowPrefix datum).zero_mem
    (by rw [PeriodicIVP.flow.initial,inverse_mass]; norm_num)
  convert h using 1
  norm_num [flowAction,PeriodicIVP.flow.initial,inverse_mass]

theorem global : PeriodicIVP.flow.limit datum = none :=
  (observable_pos_iff_global datum).mp ((Real.exp_pos _).trans_le oblique_lower)

private def decay (t : ℝ) := Real.exp (-25*t)
private def ref (t : ℝ) : Coeffs := decay t • datum.val
private def H (j : ℕ) (t : ℝ) : Hilbert := decay t • OpeningPolynomial.row j rows
private theorem Hmode (j : ℕ) (t : ℝ) (k : Lattice) : H j t k = weighted j (ref t) k := by
  change decay t • (length k ^ j • datum.val k) = length k ^ j • (decay t • datum.val k)
  exact smul_comm _ _ _
private theorem legal (t : ℝ) : admissible (ref t) :=
  MildState.even_weight (fun _ => decay t) (fun _ => rfl) datum.property.1
private theorem reg (t : ℝ) : regular 5 (ref t) := by
  have h := (lp.memℓp (H 5 t)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Hmode,norm_weighted,regular] using h

private theorem nonlinear (t : ℝ) (k : Lattice) : bilinear (ref t) (ref t) k = 0 := by
  let A := MildState.packed _ (finite_square_summable 3 rows) datum.property.1
  have a : MildState.raw A = datum.val := OpeningPolynomial.raw_table _ _
  have r : MildState.raw (decay t • A) = ref t := by rw [OpeningPolynomial.raw_scale,a]; rfl
  rw [←r,←OpeningPolynomial.decode_product,MildState.bounded_product.smul_left,
    MildState.bounded_product.smul_right,map_smul,map_smul,OpeningPolynomial.decode_product,a]
  change _ • _ • bilinear (coefficients rows) (coefficients rows) k = 0
  rw [←FiniteEvolution.bilinear,zero_nonlinearity,coefficients_zero _ _ rfl,smul_zero,smul_zero]

private theorem field (t : ℝ) (k : Lattice) : vectorField 1 (ref t) k = (-25:ℝ) • ref t k := by
  rw [vectorField,one_smul,nonlinear,add_zero]
  by_cases a : k = lo
  · subst k; norm_num [PeriodicStability.laplacian,lo_len]
  by_cases b : k = hi
  · subst k; norm_num [PeriodicStability.laplacian,hi_len]
  simp [PeriodicStability.laplacian,ref,Pi.smul_apply,modes k,a,b]

private theorem dH (t : ℝ) : HasDerivAt (H 3) ((-25:ℝ) • H 3 t) t := by
  have d : HasDerivAt decay (decay t * (-25)) t := by
    unfold decay
    simpa using (((hasDerivAt_id t).const_mul (-25)).exp)
  unfold H
  simpa only [smul_smul,mul_comm] using d.smul_const (OpeningPolynomial.row 3 rows)

private def pair (t : ℝ) (ht : 0 ≤ t) :
    StrongPairAt (fun r => hilbert3 (PeriodicIVP.flow.value datum r)) (H 3) t 1 :=
  let d := PeriodicIVP.flow.equation datum t ht (by simp [before,global])
  { ref := ref t
    err := (PeriodicIVP.flow.value datum t).val - ref t
    ref_admissible := legal _
    err_admissible := SuccessorStrong.admissible_sub d.legal (legal _)
    ref5 := reg _
    err5 := SuccessorStrong.regular_sub d.spatial (reg _)
    exact_mode := fun k => by rw [add_sub_cancel]; exact d.mode k
    reference_mode := Hmode 3 t
    du := d.du
    dv := (-25:ℝ) • H 3 t
    residual := 0
    du_right := d.right
    dv_right := (dH t).hasDerivWithinAt
    exact_equation := fun k => by rw [add_sub_cancel]; exact d.equation k
    reference_equation := fun k => by
      change (-25:ℝ) • H 3 t k = weighted 3 (vectorField 1 (ref t)) k + 0
      rw [add_zero,Hmode,PeriodicStability.weighted,PeriodicStability.weighted,field]; exact smul_comm _ _ _ }

theorem exact_flow {T : ℝ} (ht : 0 ≤ T) : (PeriodicIVP.flow.value datum T).val = ref T := by
  let U := fun r => hilbert3 (PeriodicIVP.flow.value datum r)
  have cont := ((PeriodicIVP.flow.continuous3 datum T ht (by simp [before,global])).sub
    (continuous_iff_continuousAt.mpr fun t => (dH t).continuousAt).continuousOn).norm
  obtain ⟨M,hm⟩ := isCompact_Icc.bddAbove_image cont
  have init : U 0 = H 3 0 := by simp [U,H,decay,PeriodicIVP.flow.initial]; rfl
  have h := strong_restart_unique cont init (fun r hr => hm (mem_image_of_mem _ ⟨hr.1,hr.2.le⟩))
    (fun r hr => pair r hr.1) (D3 := ‖OpeningPolynomial.row 3 rows‖) (D4 := ‖OpeningPolynomial.row 4 rows‖)
    (fun r hr => by
      have bound (j : ℕ) : sizeAt j (ref r) ≤ ‖OpeningPolynomial.row j rows‖ := by
        rw [←weighted_norm _ (Hmode j r),H,norm_smul,Real.norm_eq_abs,decay,abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hr.1]))
      exact ⟨bound 3,bound 4,rfl⟩) T ⟨ht,le_rfl⟩
  change U T = H 3 T at h
  funext k
  exact ((PeriodicL2.unweight_modes (PeriodicIVP.flow.value datum T).property.1.1
    (E := U T) (fun _ => rfl) k).symm.trans (by rw [h]; exact PeriodicL2.unweight_modes (legal T).1 (Hmode 3 T) k))

private theorem initial_wiener : wiener datum.val = 1 := by
  have eq (k : Lattice) : ‖datum.val k‖ =
      (if k = lo then (1/2:ℝ) else 0) + (if k = hi then (1/2:ℝ) else 0) := by
    rw [modes]
    by_cases a : k = lo
    · subst k; simp [distinct,half]
    by_cases b : k = hi
    · subst k; simp [distinct.symm,half]
    simp [a,b]
  unfold wiener
  simp_rw [eq]
  rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {lo}) (by simp))
    (summable_of_ne_finset_zero (s := {hi}) (by simp))]
  norm_num [tsum_ite_eq']

theorem density {t : ℝ} (ht : 0 ≤ t) : flowDensity datum t = Real.exp (-50*t) := by
  rw [flowDensity,exact_flow ht,wiener]
  simp only [ref,Pi.smul_apply,norm_smul,Real.norm_eq_abs,decay,abs_of_pos (Real.exp_pos _),
    tsum_mul_left,show (∑' k, ‖datum.val k‖) = 1 from initial_wiener,mul_one,pow_two,←Real.exp_add]
  congr 1
  ring

theorem action {t : ℝ} (ht : 0 ≤ t) : flowAction datum t = (1-Real.exp (-50*t))/50 := by
  let F (s : ℝ) := (1-Real.exp (-50*s))/50
  have d (s : ℝ) : HasDerivAt F (Real.exp (-50*s)) s := by
    unfold F
    convert! (((((hasDerivAt_id s).const_mul (-50)).exp).const_sub 1).div_const 50) using 1
    simp only [id_eq]; ring
  unfold flowAction
  rw [show (∫ s in 0..t, flowDensity datum s) = ∫ s in 0..t, Real.exp (-50*s) by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le ht]; exact fun s hs => density hs.1]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (a := 0) (b := t)
    (fun s _ => d s) ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  simpa [F] using e

/-- The infimum over attained physical times of the actual maximal solution. -/
theorem observable_exact : observable datum = Real.exp (-(1/50:ℝ)) := by
  apply le_antisymm
  · have z : Filter.Tendsto (fun t : ℝ => Real.exp (-50*t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp ((Filter.tendsto_const_mul_atBot_of_neg (by norm_num : (-50:ℝ)<0)).mpr Filter.tendsto_id)
    have h := Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x := (1:ℝ))).sub z).div_const 50).neg
    simp only [sub_zero] at h
    apply ge_of_tendsto h
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
    change observable datum ≤ Real.exp (-((1-Real.exp (-50*t))/50))
    rw [←action ht]
    exact G_le_prefix _ ⟨ht,by simp [before,global]⟩
  · apply lower_bound (flowPrefix datum)
    intro t ht
    change Real.exp _ ≤ Real.exp (-flowAction datum t)
    rw [action ht.1]
    apply Real.exp_le_exp.mpr
    linarith [Real.exp_pos (-50*t)]

end
end LifetimeClient
