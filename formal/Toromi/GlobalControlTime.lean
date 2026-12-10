import Toromi.GlobalControlReceipt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Toromi.GlobalControl
open Sobolev PeriodicStability Finset Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def minusOne (w : Coeffs) := ∑' k, negativeRow w k
def plusOne (w : Coeffs) := ∑' k, profile 1 w k

/-- At a zero of a complex vector its right norm derivative is the norm of
the force. At all other values the real inner product charges the dissipation. -/
private theorem norm_slope {f : ℝ → CVec} {d : CVec} {s rate : ℝ}
    (hd : HasDerivWithinAt f ((-rate) • f s + d) (Ici s) s) :
    ∃ h, HasDerivWithinAt (fun t => ‖f t‖) h (Ici s) s ∧ h ≤ -rate*‖f s‖ + ‖d‖ := by
  by_cases z : f s = 0
  · have diff : HasDerivWithinAt f d (Ioi s) s := by simpa only [z,smul_zero,zero_add] using hd.Ioi_of_Ici
    have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp diff
    refine ⟨‖d‖,HasDerivWithinAt.Ici_of_Ioi ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mpr ?_),by simp [z]⟩
    apply lim.norm.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : s < x)
    simp [slope_def_module,z,norm_smul,abs_of_pos (sub_pos.mpr hx)]
  · let : InnerProductSpace ℝ CVec := InnerProductSpace.rclikeToReal ℂ CVec
    have pos := norm_pos_iff.mpr z
    let v := (-rate) • f s+d
    let h := (inner ℂ (f s) v).re / ‖f s‖
    have deriv := hd.norm_sq.sqrt (pow_ne_zero 2 pos.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at deriv
    refine ⟨h,?_,?_⟩
    · convert deriv using 1
      change (inner ℂ (f s) v).re / ‖f s‖ = 2*(inner ℂ (f s) v).re/(2*‖f s‖)
      ring
    · change (inner ℂ (f s) (((-rate:ℝ):ℂ) • f s+d)).re / ‖f s‖ ≤ _
      rw [div_le_iff₀ pos,inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
      have self : (inner ℂ (f s) (f s)).re = ‖f s‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (f s)
      rw [self]
      linarith only [(Complex.re_le_norm (inner ℂ (f s) d)).trans (norm_inner_le_norm _ _)]

private theorem row_slope {w force : ℝ → Coeffs} {s : ℝ} (k : Lattice)
    (d : HasDerivWithinAt (fun t => w t k) (-(length k)^2 • w s k + force s k) (Ici s) s) :
    ∃ h, HasDerivWithinAt (fun t => negativeRow (w t) k) h (Ici s) s ∧
      h + profile 1 (w s) k ≤ negativeRow (force s) k := by
  obtain ⟨d',der,bd⟩ := norm_slope d
  refine ⟨_,der.const_mul (length k)⁻¹,?_⟩
  have b := mul_le_mul_of_nonneg_left bd (show 0 ≤ (length k)⁻¹ from inv_nonneg.mpr (norm_nonneg _))
  change (length k)⁻¹*d' + length k^1*‖w s k‖ ≤ (length k)⁻¹*‖force s k‖
  by_cases z : length k=0
  · simp [z]
  · have cancel : (length k)⁻¹ * (-(length k)^2*‖w s k‖) = -length k * ‖w s k‖ := by field_simp
    rw [mul_add,cancel] at b
    rw [pow_one]
    linarith only [b]

/-- Integrate an upper bound for a right derivative, including the incoming clock. -/
theorem integrate_upper {f g : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (law : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧ d ≤ g t) :
    f b ≤ f a + ∫ t in a..b, g t := by
  let G := IccExtend ab (fun r : Icc a b => g r)
  have cg' : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have agree (r : ℝ) (hr : r ∈ Icc a b) : G r = g r := IccExtend_of_mem ab _ hr
  let upper (t : ℝ) := f a + ∫ s in a..t, G s
  have slope (t : ℝ) : HasDerivAt upper (G t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (cg'.intervalIntegrable a t)
       cg'.stronglyMeasurable.stronglyMeasurableAtFilter cg'.continuousAt).const_add (f a)
  choose d hd bd using law
  let D (s : ℝ) := if hs : s ∈ Ico a b then d s hs else 0
  have h := image_le_of_deriv_right_le_deriv_boundary (f' := D) (B := upper) (B' := G) cf
    (fun t ht => by simpa only [D,dif_pos ht] using hd t ht) (by simp [upper])
    (continuous_iff_continuousAt.mpr (fun r => (slope r).continuousAt)).continuousOn
    (fun t _ => (slope t).hasDerivWithinAt)
    (fun t ht => by rw [agree t ⟨ht.1,ht.2.le⟩]; simpa only [D,dif_pos ht] using bd t ht) ⟨ab,le_rfl⟩
  have eq : (∫ t in a..b, G t) = ∫ t in a..b, g t := intervalIntegral.integral_congr (by
    rw [uIcc_of_le ab]; exact agree)
  change f b ≤ f a + ∫ t in a..b, G t at h
  rwa [eq] at h

/-- Sum the genuine coefficient norm laws on a finite set, retaining its
dissipation, before taking any infinite sum or time limit. -/
private theorem patch {w force : ℝ → Coeffs} {A : ℝ → ℝ} {a b : ℝ} (S : Finset Lattice) (ab : a ≤ b)
    (cw : ∀ k, ContinuousOn (fun t => w t k) (Icc a b)) (ca : ContinuousOn A (Icc a b))
    (law : ∀ t ∈ Ico a b, ∀ k, HasDerivWithinAt (fun s => w s k)
      (-(length k)^2 • w t k+force t k) (Ici t) t)
    (source : ∀ t ∈ Ico a b, (∑ k ∈ S, negativeRow (force t) k) ≤ A t) :
    (∑ k ∈ S, negativeRow (w b) k) + (∫ t in a..b, ∑ k ∈ S, profile 1 (w t) k) ≤
      (∑ k ∈ S, negativeRow (w a) k) + ∫ t in a..b, A t := by
  let x (s : ℝ) := ∑ k ∈ S, negativeRow (w s) k
  let z (s : ℝ) := ∑ k ∈ S, profile 1 (w s) k
  have cx : ContinuousOn x (Icc a b) := continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (cw k).norm)
  have cz : ContinuousOn z (Icc a b) := continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (cw k).norm)
  have h := integrate_upper (f := x) (g := fun t => A t-z t) ab cx (ca.sub cz) (by
    intro t ht
    choose d der bound using fun k => row_slope k (law t ht k)
    refine ⟨_,HasDerivWithinAt.fun_sum (fun k _ => der k),?_⟩
    have bd := (Finset.sum_le_sum (fun k (_ : k ∈ S) => bound k)).trans (source t ht)
    dsimp only [z]
    rw [Finset.sum_add_distrib] at bd
    linarith)
  rw [intervalIntegral.integral_sub (ca.intervalIntegrable_of_Icc ab) (cz.intervalIntegrable_of_Icc ab)] at h
  change x b + (∫ s in a..b, z s) ≤ x a + _
  linarith only [h]

/-- Pass the finite inequalities to the full lattice and interval by dominated
convergence against the actual integrable W₁ dissipation. -/
theorem integrated_wiener {w force : ℝ → Coeffs} {A : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cw : ∀ k, ContinuousOn (fun t => w t k) (Icc a b)) (ca : ContinuousOn A (Icc a b))
    (xsum : ∀ t ∈ Icc a b, Summable (negativeRow (w t)))
    (zsum : ∀ t ∈ Icc a b, Summable (profile 1 (w t))) (cz : ContinuousOn (fun t => plusOne (w t)) (Icc a b))
    (law : ∀ t ∈ Ico a b, ∀ k, HasDerivWithinAt (fun s => w s k)
      (-(length k)^2 • w t k+force t k) (Ici t) t)
    (source : ∀ t ∈ Ico a b, ∀ S : Finset Lattice, (∑ k ∈ S, negativeRow (force t) k) ≤ A t) :
    minusOne (w b) + (∫ t in a..b, plusOne (w t)) ≤ minusOne (w a) + ∫ t in a..b, A t := by
  let μ := volume.restrict (Ioc a b)
  have memb : ∀ᵐ t ∂μ, t ∈ Icc a b := (ae_restrict_mem measurableSet_Ioc).mono (fun t h => ⟨h.1.le,h.2⟩)
  let Z (k : Lattice) (t : ℝ) := profile 1 (w t) k
  have cont (k) : ContinuousOn (Z k) (Icc a b) := continuousOn_const.mul (cw k).norm
  have int (k) : Integrable (Z k) μ := ((cont k).intervalIntegrable_of_Icc ab).1
  have nn (k : Lattice) (t : ℝ) : 0 ≤ Z k t := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have sZ := hasSum_integral_of_dominated_convergence (μ := μ) (F := Z) Z
    (fun k => (int k).1) (fun k => ae_of_all μ (fun t => by rw [Real.norm_of_nonneg (nn k t)]))
    (memb.mono zsum) (cz.intervalIntegrable_of_Icc ab).1 (memb.mono (fun t h => (zsum t h).hasSum))
  have I (k : Lattice) : (∫ t in a..b, Z k t) = ∫ t, Z k t ∂μ := intervalIntegral.integral_of_le ab
  have Zlim : HasSum (fun k => ∫ t in a..b, Z k t) (∫ t in a..b, plusOne (w t)) := by
    simp_rw [I]
    rw [intervalIntegral.integral_of_le ab]
    exact sZ
  have bd (S : Finset Lattice) := patch S ab cw ca law (fun t ht => source t ht S)
  have each (S : Finset Lattice) : (∑ k ∈ S, (negativeRow (w b) k + ∫ t in a..b, Z k t)) ≤
      minusOne (w a) + ∫ t in a..b, A t := by
    rw [Finset.sum_add_distrib,←intervalIntegral.integral_finsetSum (fun k _ => (cont k).intervalIntegrable_of_Icc ab)]
    exact (bd S).trans (add_le_add_left ((xsum a ⟨le_rfl,ab⟩).sum_le_tsum S
      (fun k _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) _)
  exact le_of_tendsto ((xsum b ⟨ab,le_rfl⟩).hasSum.add Zlim) (Eventually.of_forall each)

end
end Toromi.GlobalControl
