import Toromi.StrongFourier
import Mathlib.Analysis.Normed.Lp.lpHolder

namespace Toromi.PeriodicL2
open Sobolev PeriodicStability Complex Set Filter
open scoped InnerProductSpace Topology
noncomputable section

private def factor (k : Lattice) : ℝ := (length k ^ 3)⁻¹

private theorem factor_bound (k : Lattice) : ‖factor k‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,factor,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  · have h : 1 ≤ length k ^ 3 := one_le_pow₀ (frequency_gap hk)
    have nn : 0 ≤ length k := norm_nonneg _
    rw [factor,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg nn 3))]
    exact inv_le_one_of_one_le₀ h

/-- Recover the unweighted Fourier coefficients on the mean-zero subspace. -/
def unweight : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => factor k • ContinuousLinearMap.id ℝ CVec) zero_le_one
    (fun k => (norm_smul_le ..).trans
      (mul_le_one₀ (factor_bound k) (norm_nonneg _) ContinuousLinearMap.norm_id_le))

theorem unweight_apply (E : Hilbert) (k : Lattice) : unweight E k = factor k • E k := rfl

private theorem undo {k : Lattice} (hk : k ≠ 0) (a : Coeffs) :
    factor k • weighted 3 a k = a k := by
  have ne := (zero_lt_one.trans_le (frequency_gap hk)).ne'
  simp [factor,weighted,smul_smul,ne]

theorem unweight_nonzero {k : Lattice} (hk : k ≠ 0) {a : Coeffs} {E : Hilbert}
    (hm : E k = weighted 3 a k) : unweight E k = a k := by
  rw [unweight_apply,hm,undo hk]

theorem unweight_modes {a : Coeffs} {E : Hilbert} (a0 : a 0 = 0)
    (hm : ∀ k, E k = weighted 3 a k) (k : Lattice) : unweight E k = a k := by
  rw [unweight_apply,hm]
  by_cases hk : k=0
  · simp [hk,weighted,a0]
  · exact undo hk a

theorem unweight_norm {a : Coeffs} {E : Hilbert} (a0 : a 0 = 0)
    (hm : ∀ k, E k = weighted 3 a k) : ‖unweight E‖ = totalSize (fun k => ‖a k‖) := by
  have m (k : Lattice) : unweight E k = weighted 0 a k := by simp [unweight_modes a0 hm,weighted]
  rw [weighted_norm (unweight E) m,sizeAt]
  exact congrArg totalSize (funext (fun k => by simp [profile]))

def entry (a b e : Coeffs) (x : Lattice × Lattice) := work x.2 (a x.1) (b x.2) (e (x.1+x.2))

private theorem entry_summable (a b e : Coeffs) (a0 : a 0 = 0) (b0 : b 0 = 0) (e0 : e 0 = 0)
    (ha : regular 3 a) (hb : regular 4 b) (he : regular 0 e) : Summable (entry a b e) := by
  have h := (product_series a b e a0 b0 ha hb (by simpa [regular,profile] using he)).1
  apply Summable.of_norm_bounded h
  rintro ⟨p,q⟩
  by_cases hk : p+q=0
  · simp [entry,productWork,hk,e0,work]
  · simp only [entry,productWork,Real.norm_eq_abs, abs_mul]
    have nn : 0 ≤ length (p+q) := norm_nonneg _
    rw [abs_of_nonneg (pow_nonneg nn 3)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (frequency_gap hk))

theorem transport_zero (a e : Coeffs) (ha : admissible a) : (∑' x, entry a e e x) = 0 := by
  have h := reversePair.tsum_eq (entry a e e)
  have anti (x : Lattice × Lattice) : entry a e e (reversePair x) = -entry a e e x := by
    obtain ⟨p,q⟩ := x
    simpa only [entry,reversePair,Equiv.coe_fn_mk,neg_add_cancel_left] using work_swap a e ha p q
  simp_rw [anti,tsum_neg] at h
  linarith

private def indices : (Lattice × Lattice) ≃ (Lattice × Lattice) where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem work_pair (a b e : Coeffs) (E B : Hilbert) (ea : admissible e)
    (hm : ∀ k, E k = weighted 3 e k) (bm : ∀ k, B k = weighted 3 (bilinear a b) k)
    (one : converges a b) (all : Summable (entry a b e)) :
    (inner ℂ (unweight E) (unweight B)).re = ∑' x, entry a b e x := by
  have abs := indices.summable_iff.mpr all
  have slice (k : Lattice) : (inner ℂ (unweight E k) (unweight B k)).re =
      ∑' p, entry a b e (p,k-p) := by
    rw [unweight_modes ea.1 hm]
    by_cases hk : k=0
    · subst k
      simp [entry,ea.1,work]
    · rw [unweight_apply,bm,undo hk]
      have et : inner ℂ (e k) (freq k) = 0 := by rw [← inner_conj_symm,ea.2.2]; simp
      have inn := (innerSL ℂ (e k)).map_tsum (one k)
      have summ := (innerSL ℂ (e k)).summable (one k)
      simp only [innerSL_apply_apply] at inn summ
      rw [bilinear,pressure_pair _ _ _ et,inn,Complex.re_tsum summ]
      apply tsum_congr
      intro p
      simp only [entry,advectTerm,inner_smul_right,work,add_sub_cancel]
  change (∑' k, inner ℂ (unweight E k) (unweight B k)).re = _
  rw [Complex.re_tsum (lp.summable_inner ..)]
  simp_rw [slice]
  exact abs.tsum_prod.symm.trans (indices.tsum_eq _)

/-- Kinetic work of the entire pressure-projected self-advection vanishes. -/
theorem self_advection {a : Coeffs} (legal : admissible a) (reg : regular 5 a)
    {E B : Hilbert} (hm : ∀ k, E k = weighted 3 a k) (bm : ∀ k, B k = weighted 3 (bilinear a a) k) :
    (inner ℂ (unweight E) (unweight B)).re = 0 := by
  have a0 := lower_order legal.1 (by decide : 0 ≤ 5) reg
  have a1 := lower_order legal.1 (by decide : 1 ≤ 5) reg
  have a3 := lower_order legal.1 (by decide : 3 ≤ 5) reg
  have a4 := lower_order legal.1 (by decide : 4 ≤ 5) reg
  exact (work_pair a a a E B legal hm bm (convolution_converges a0 a1)
    (entry_summable a a a legal.1 legal.1 legal.1 a3 a4 a0)).trans (transport_zero a a legal)

/-- For each transported frequency q, translation of the advector index p preserves
the entire squared error. The gradient majorant has exactly one factor |q|. -/
theorem gradient_work (e v : Coeffs) (E : Hilbert) (mode : ∀ k, E k = e k)
    (grad : Summable (profile 1 v)) :
    |∑' x, entry e v e x| ≤ (∑' q, profile 1 v q)*‖E‖^2 := by
  let g := profile 1 v
  have g0 (q : Lattice) : 0 ≤ g q := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have es : Summable (fun p => ‖e p‖^2) := by
    simpa [mode] using ((lp.memℓp E).summable (by norm_num : 0 < (2 : ENNReal).toReal))
  have en : (∑' p, ‖e p‖^2) = ‖E‖^2 := by
    simpa [mode] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) E).symm
  let f := fun x : Lattice × Lattice => |entry e v e (x.2,x.1)|
  have fs (q : Lattice) : Summable (fun p => f (q,p)) ∧ (∑' p, f (q,p)) ≤ g q * ‖E‖^2 := by
    let shift := Equiv.addRight q
    have trans : Summable (fun p => ‖e (p+q)‖^2) := shift.summable_iff.mpr es
    have tot : (∑' p, ‖e (p+q)‖^2) = ‖E‖^2 := (shift.tsum_eq _).trans en
    have maj := (es.add trans).mul_left (g q / 2)
    have pt (p : Lattice) : f (q,p) ≤ (g q / 2)*(‖e p‖^2+‖e (p+q)‖^2) := by
      have h := work_bound q (e p) (v q) (e (p+q))
      have nn := mul_nonneg (sq_nonneg (‖e p‖-‖e (p+q)‖)) (g0 q)
      unfold g profile at nn ⊢
      rw [pow_one] at nn ⊢
      exact h.trans (by nlinarith only [nn])
    have lower := Summable.of_nonneg_of_le (fun p => abs_nonneg _) pt maj
    refine ⟨lower,(lower.tsum_le_tsum pt maj).trans ?_⟩
    rw [tsum_mul_left,es.tsum_add trans,tot,en]
    linarith
  have gsum := grad.mul_right (‖E‖^2)
  have major := Summable.of_nonneg_of_le (fun q => tsum_nonneg (fun p => abs_nonneg _))
    (fun q => (fs q).2) gsum
  have sf : Summable f := (summable_prod_of_nonneg (fun x => abs_nonneg _)).mpr ⟨fun q => (fs q).1,major⟩
  let swap := Equiv.prodComm Lattice Lattice
  have eq (x : Lattice × Lattice) : f (swap x) = |entry e v e x| := by cases x; rfl
  have habs : Summable (fun x => ‖entry e v e x‖) := by
    exact (swap.summable_iff.mpr sf).congr (fun x => (eq x).trans (Real.norm_eq_abs _).symm)
  calc _ ≤ ∑' x, |entry e v e x| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs
       _ = ∑' x, f x := (tsum_congr (fun x => (eq x).symm)).trans (swap.tsum_eq f)
       _ = _ := sf.tsum_prod
       _ ≤ ∑' q, g q*‖E‖^2 := major.tsum_le_tsum (fun q => (fs q).2) gsum
       _ = _ := tsum_mul_right

theorem error_work_bound {v e : Coeffs} {E D R : Hilbert} {G F : ℝ} (eqn : ErrorEquation v e E D R 1)
    (sum : Summable (profile 1 v)) (g : (∑' q, profile 1 v q) ≤ G) (res : ‖unweight R‖ ≤ F) :
    (inner ℂ (unweight E) (unweight D)).re ≤ G * ‖unweight E‖^2 + F*‖unweight E‖ := by
  have ea := eqn.error_admissible
  have va := eqn.reference_admissible
  have e0 := lower_order ea.1 (by decide : 0 ≤ 3) eqn.error3
  have em := unweight_modes ea.1 eqn.error_mode
  have read (a b : Coeffs) (a0 : a 0 = 0) (b0 : b 0 = 0)
      (a3 : regular 3 a) (b4 : regular 4 b) (cv : converges a b)
      (B : Hilbert) (hm : ∀ k, B k = weighted 3 (bilinear a b) k) :=
    work_pair a b e E B ea eqn.error_mode hm cv (entry_summable a b e a0 b0 ea.1 a3 b4 e0)
  have ve := (read v e va.1 ea.1 eqn.reference3 eqn.error4 eqn.ve_converges eqn.ve eqn.ve_mode).trans
    (transport_zero v e va)
  have ee := (read e e ea.1 ea.1 eqn.error3 eqn.error4 eqn.ee_converges eqn.ee eqn.ee_mode).trans
    (transport_zero e e ea)
  have ev := read e v ea.1 va.1 eqn.error3 eqn.reference4 eqn.ev_converges eqn.ev eqn.ev_mode
  have bound := ((le_abs_self _).trans (gradient_work e v (unweight E) em sum)).trans
    (mul_le_mul_of_nonneg_right g (sq_nonneg _))
  have lap := diffusion_work (unweight E) (unweight eqn.lap) ((em 0).trans ea.1) (fun k => by
    rw [unweight_apply,eqn.lap_mode,unweight_apply,smul_comm])
  have residue := (neg_le_abs (inner ℂ (unweight E) (unweight R)).re).trans
    (((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left res (norm_nonneg _)))
  rw [eqn.equation,one_smul]
  simp only [map_sub,map_add,inner_sub_right,inner_add_right,Complex.add_re,Complex.sub_re,ve,ee,ev]
  linarith [sq_nonneg ‖unweight E‖]

theorem error_work {v e : Coeffs} {E D R : Hilbert} (eqn : ErrorEquation v e E D R 1)
    (sum : Summable (profile 1 v)) (g : (∑' q, profile 1 v q) ≤ 5) (res : ‖unweight R‖ ≤ 10) :
    (inner ℂ (unweight E) (unweight D)).re ≤ 5 * ‖unweight E‖^2 + 10*‖unweight E‖ :=
  error_work_bound eqn sum g res

/-- The squared physical L² error law follows from the unforced strong mode equation.
The stated residual is the actual reference residual at this time. -/
theorem strong_energy_at_bound {U V : ℝ → Hilbert} {x G F : ℝ} (s : StrongPairAt U V x 1)
    (sum : Summable (profile 1 s.ref)) (g : (∑' q, profile 1 s.ref q) ≤ G)
    (res : ‖unweight s.residual‖ ≤ F) :
    ∃ D, HasDerivWithinAt (fun y => ‖unweight (U y - V y)‖^2) D (Ioi x) x ∧
      D ≤ 2*G*‖unweight (U x - V x)‖^2 + 2*F*‖unweight (U x - V x)‖ := by
  let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
  have hd := s.du_right.fun_sub s.dv_right
  have weightedDeriv := unweight.hasFDerivAt.comp_hasDerivWithinAt x hd
  have squared := weightedDeriv.norm_sq
  refine ⟨_,squared.Ioi_of_Ici,?_⟩
  change 2*(inner ℂ (unweight (U x - V x)) (unweight (s.du-s.dv))).re ≤ _
  linarith [error_work_bound s.errorEquation sum g res]

theorem strong_energy_at {U V : ℝ → Hilbert} {x : ℝ} (s : StrongPairAt U V x 1)
    (sum : Summable (profile 1 s.ref)) (g : (∑' q, profile 1 s.ref q) ≤ 5)
    (res : ‖unweight s.residual‖ ≤ 10) :
    ∃ D, HasDerivWithinAt (fun y => ‖unweight (U y - V y)‖^2) D (Ioi x) x ∧
      D ≤ 10*‖unweight (U x - V x)‖^2 + 20*‖unweight (U x - V x)‖ := by
  simpa only [show 2*(5:ℝ)=10 by norm_num,show 2*(10:ℝ)=20 by norm_num] using
    strong_energy_at_bound s sum g res

end
end Toromi.PeriodicL2
