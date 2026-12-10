import Toromi.GlobalControlFlow
import Toromi.StrainField

namespace Toromi.GlobalControl.Stretch
open Sobolev PeriodicStability SuccessorProcedure TorusSeries SignedObservable Finset Set
open scoped InnerProductSpace
noncomputable section

def alignment (k p : Lattice) := inner ℝ (vector k) (vector p)
def entry (a : State) (x : Lattice × Lattice) := work x.2 (a.val x.1) (a.val x.2) (a.val (x.1+x.2))
def production (a : State) (x : Lattice × Lattice) := alignment (x.1+x.2) x.1 * entry a x
private def carry (a : State) (x : Lattice × Lattice) := alignment (x.1+x.2) x.2 * entry a x
private def whole (a : State) (x : Lattice × Lattice) := length (x.1+x.2)^2 * entry a x

theorem all_profiles (v : State) (n : ℕ) (hn : n+2 ≤ 5) : Summable (profile n v.val) :=
  (OpeningWeight.sobolev_fourier n v.val v.property.1.1 (lower_order v.property.1.1 hn v.property.2)).1

private theorem vector_plus (k p : Lattice) : vector (k+p) = vector k + vector p := by
  ext i; fin_cases i <;> simp [vector]

theorem production_sum (v : State) : Summable (production v) := by
  let a := v.val
  let W := ∑' k, profile 1 a k
  have sf := all_profiles v 1 (by decide)
  have positive (p : Lattice) : 0 ≤ profile 1 a p := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have normed := sf.norm
  have prod : Summable (fun x : Lattice × Lattice => profile 1 a x.1 * profile 1 a x.2) :=
    summable_mul_of_summable_norm normed normed
  apply Summable.of_norm_bounded (prod.mul_right W)
  intro x
  obtain ⟨p,q⟩ := x
  let k := p+q
  have dot : |alignment k p| ≤ length k*length p := abs_real_inner_le_norm _ _
  have ew := work_bound q (a p) (a q) (a k)
  have v0 : profile 1 a k ≤ W := sf.le_tsum k (fun j _ => positive j)
  have d := mul_le_mul dot ew (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖alignment k p*work q (a p) (a q) (a k)‖ ≤ profile 1 a p*profile 1 a q*W
  rw [Real.norm_eq_abs,abs_mul]
  apply d.trans
  have e : length k*length p*(length q*‖a p‖*‖a q‖*‖a k‖) = profile 1 a p*profile 1 a q*profile 1 a k := by
    simp only [profile,pow_one]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left v0 (mul_nonneg (positive _) (positive _))

private theorem whole_sum (v : State) : Summable (whole v) := by
  have s := (product_work v.val v.val v.val v.property.1.1 v.property.1.1
    (lower_order v.property.1.1 (by decide) v.property.2)
    (lower_order v.property.1.1 (by decide) v.property.2)
    (lower_order v.property.1.1 (by decide) v.property.2)).1.norm
  apply Summable.of_norm_bounded s
  rintro ⟨p,q⟩
  have h : length (p+q)^2 ≤ length (p+q)^6 := by
    by_cases hz : p+q = 0
    · simp [hz,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    · exact pow_le_pow_right₀ (frequency_gap hz) (by decide)
  simp only [whole,entry,term,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (show 0 ≤ length (p+q) from norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem sum_stretch (a : State) : (∑' x, whole a x) = ∑' x, production a x := by
  have split (x : Lattice × Lattice) : whole a x = production a x + carry a x := by
    obtain ⟨p,q⟩ := x
    have a1 : alignment (p+q) p + alignment (p+q) q = length (p+q)^2 := by
      rw [alignment,alignment,←inner_add_right,←vector_plus,real_inner_self_eq_norm_sq]
      rfl
    simp only [whole,production,carry,←add_mul,a1]
  have sc : Summable (carry a) := ((whole_sum a).sub (production_sum a)).congr (fun x => by rw [split,add_sub_cancel_left])
  have zero : (∑' x, carry a x) = 0 := by
    have anti (x) : carry a (reversePair x) = -carry a x := by
      obtain ⟨p,q⟩ := x
      simp only [carry,entry,reversePair,Equiv.coe_fn_mk,neg_add_cancel_left,work_swap a.val a.val a.property.1]
      rw [alignment,alignment,real_inner_comm (vector q) (vector (p+q)),mul_neg]
    have e := reversePair.tsum_eq (carry a)
    simp_rw [anti,tsum_neg] at e; linarith
  rw [show whole a = fun x => production a x + carry a x from funext split,(production_sum a).tsum_add sc,zero,add_zero]

private theorem read_mode (a : State) (k : Lattice) :
    (inner ℂ (a.val k) (bilinear a.val a.val k)).re =
      ∑' p, work (k-p) (a.val p) (a.val (k-p)) (a.val k) := by
  have conv := convolution_converges (lower_order a.property.1.1 (by decide : 0 ≤ 5) a.property.2)
    (lower_order a.property.1.1 (by decide : 1 ≤ 5) a.property.2) k
  have ht : inner ℂ (a.val k) (freq k) = 0 := by rw [←inner_conj_symm,a.property.1.2.2]; simp
  have i := (innerSL ℂ (a.val k)).map_tsum conv
  have si := (innerSL ℂ (a.val k)).summable conv
  simp only [innerSL_apply_apply] at i si
  rw [bilinear,pressure_pair _ _ _ ht,i,Complex.re_tsum si]
  exact tsum_congr (fun p => by simp only [advectTerm,inner_smul_right,work])

/-- The complete nonlinear enstrophy work after the transport-odd strand cancels. -/
theorem projected_stretch (a : State) :
    (∑' k, length k^2*(inner ℂ (a.val k) (bilinear a.val a.val k)).re) = ∑' x, production a x := by
  have e : ∀ k, length k^2*(inner ℂ (a.val k) (bilinear a.val a.val k)).re =
      ∑' p, whole a (TorusSeries.routes (k,p)) := by
    intro k
    rw [read_mode,←tsum_mul_left]
    apply tsum_congr
    intro p
    simp [whole,entry,TorusSeries.routes]
  have abs := TorusSeries.routes.summable_iff.mpr (whole_sum a)
  simp_rw [e]
  exact abs.tsum_prod.symm.trans ((TorusSeries.routes.tsum_eq (whole a)).trans (sum_stretch a))

private theorem lower_modes (X : Hilbert) (a : Coeffs) (h : ∀ k, X k = weighted 3 a k) (k : Lattice) :
    lowerOperator 2 X k = (length k) • a k := by
  change (length k^2)⁻¹ • X k = _
  rw [h,weighted,smul_smul]
  congr 1
  by_cases hz : length k = 0
  · simp [hz]
  · field_simp

theorem enstrophy_fourier (a : State) {s : ℝ} (hs : 0 ≤ s) (live : before (PeriodicIVP.flow.limit a) s) :
    ∃ d, HasDerivWithinAt (fun t => sizeAt 1 (PeriodicIVP.flow.value a t).val^2) d (Ici s) s ∧
      d/2 = -(sizeAt 2 (PeriodicIVP.flow.value a s).val)^2 + ∑' x, production (PeriodicIVP.flow.value a s) x := by
  let f := PeriodicIVP.flow.value a s
  let d := PeriodicIVP.flow.equation a s hs live
  let X := lowerOperator 2 (hilbert3 f)
  let Y := lowerOperator 2 d.du
  have xm (k : Lattice) : X k = length k • f.val k := lower_modes _ _ d.mode k
  have ym (k : Lattice) : Y k = length k • vectorField 1 f.val k := lower_modes _ _ d.equation k
  have one (k : Lattice) : (inner ℂ (X k) (Y k)).re = -(profile 2 f.val k)^2 +
      length k^2*(inner ℂ (f.val k) (bilinear f.val f.val k)).re := by
    rw [xm,ym]
    change (inner ℂ ((length k:ℂ) • f.val k) ((length k:ℂ) • vectorField 1 f.val k)).re = _
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,vectorField,one_smul,inner_add_right,Complex.add_re]
    have heat : (inner ℂ (f.val k) (PeriodicStability.laplacian f.val k)).re = -(length k)^2*‖f.val k‖^2 := by
      change (inner ℂ (f.val k) (((-(length k)^2 : ℝ) : ℂ) • f.val k)).re = _
      rw [inner_smul_right,Complex.re_ofReal_mul]
      exact congrArg ((-(length k)^2)*·) (inner_self_eq_norm_sq (𝕜 := ℂ) (f.val k))
    rw [heat]; dsimp only [profile]; ring
  have all : Summable (fun k => (inner ℂ (X k) (Y k)).re) := Complex.reCLM.summable (lp.summable_inner X Y)
  have diss := lower_order f.property.1.1 (by decide : 2 ≤ 5) f.property.2
  have adv : Summable (fun k => length k^2*(inner ℂ (f.val k) (bilinear f.val f.val k)).re) :=
    (all.add diss).congr (fun k => by rw [one]; ring)
  let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
  have right := ((lowerOperator 2).hasFDerivAt.comp_hasDerivWithinAt s d.right).norm_sq
  refine ⟨2*(inner ℂ X Y).re,?_,?_⟩
  · have e : (fun t => sizeAt 1 (PeriodicIVP.flow.value a t).val^2) =
        (fun t => ‖lowerOperator 2 (hilbert3 (PeriodicIVP.flow.value a t))‖^2) := by
      funext t
      exact congrArg (·^2) (lower_operator_norm (PeriodicIVP.flow.value a t) (s := 1) (by decide)).symm
    rw [e]
    exact right
  · rw [mul_div_cancel_left₀ _ (by norm_num)]
    change (∑' k, inner ℂ (X k) (Y k)).re = _
    rw [Complex.re_tsum (lp.summable_inner X Y)]
    simp_rw [one]
    rw [diss.neg.tsum_add adv,tsum_neg,projected_stretch]
    change _ = -(Real.sqrt (∑' k,profile 2 f.val k^2))^2 + _
    rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]

end
end Toromi.GlobalControl.Stretch
