import Toromi.H3Heat
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Toromi.HeatGenerator
open Sobolev PeriodicStability LocalH3 Filter Set Real
open scoped Topology
noncomputable section

/-- Uniform contractivity upgrades strong heat continuity to joint continuity in
the physical time and the input Hilbert vector, including lag zero. -/
theorem joint : Continuous (fun p : ℝ × Hilbert => heatMap p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  have van : Tendsto (fun p : ℝ × Hilbert => heatMap p.1 (p.2-x)) (𝓝 (t,x)) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun p : ℝ × Hilbert => ‖p.2-x‖)
    · exact fun p => ((heatMap p.1).le_of_opNorm_le (heatMap_bound p.1) _).trans_eq (one_mul _)
    · simpa using ((continuous_snd.sub (continuous_const (y := x))).norm).tendsto (t,x)
  have fixed := (heatMap_continuous x).continuousAt.comp (f := Prod.fst) (continuousAt_fst (p := (t,x)))
  change Tendsto _ _ (𝓝 _) at fixed ⊢
  simpa only [Function.comp_def,map_sub,sub_add_cancel,zero_add] using van.add fixed

/-- Right generator of heat on its actual Fourier domain. The sole spatial
hypothesis says the modewise Laplacian is an element of the same Hilbert space. -/
theorem right (A D : Hilbert) (mode : ∀ k, D k = (-(length k)^2 : ℝ) • A k) :
    Tendsto (fun h : ℝ => h⁻¹ • (heatMap h A - A)) (𝓝[>] 0) (𝓝 D) := by
  let f (h : ℝ) := h⁻¹ • (heatMap h A - A) - D
  let c (h : ℝ) (k : Lattice) := h⁻¹*(Real.exp (-h*length k^2)-1)+length k^2
  have per {h : ℝ} (hp : 0 < h) (k : Lattice) : f h k = c h k • A k := by
    change h⁻¹ • ((heatMap h A) k - A k) - D k = _
    rw [heatMap_apply,heatFactor,max_eq_left hp.le,mode]
    dsimp only [c]
    simp only [add_smul,mul_smul,sub_smul,one_smul,smul_sub,neg_smul,sub_neg_eq_add]
  have size {h : ℝ} (hp : 0 < h) (k : Lattice) : ‖c h k‖ ≤ length k^2 := by
    have lower := Real.add_one_le_exp (-h*length k^2)
    have upper := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (sq_nonneg _) :
      -h*length k^2 ≤ 0)
    have e0 : 0 ≤ c h k := by
      dsimp [c]
      rw [←div_eq_inv_mul,div_add',le_div_iff₀] <;> try positivity
      nlinarith
    rw [Real.norm_eq_abs,abs_of_nonneg e0]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (sub_nonpos.mpr upper))
  have each (k : Lattice) : Tendsto (fun h => ‖f h k‖^2) (𝓝[>] 0) (𝓝 0) := by
    have d : HasDerivAt (fun h : ℝ => Real.exp (-h*length k^2)) (-(length k)^2) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).neg.mul_const (length k^2)).exp
    have lim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (lt_irrefl (0:ℝ))).mp
      (d.hasDerivWithinAt (s := Ioi 0))
    have cs : Tendsto (fun h => c h k) (𝓝[>] 0) (𝓝 0) := by
      have l := lim.add (tendsto_const_nhds (x := length k^2))
      rw [show -(length k)^2+length k^2 = 0 by ring] at l
      simpa only [c,slope_def_module,sub_zero,neg_zero,zero_mul,Real.exp_zero,smul_eq_mul] using l
    have conv := (cs.smul (tendsto_const_nhds (x := A k))).norm.pow 2
    apply (show Tendsto (fun h => ‖c h k • A k‖^2) (𝓝[>] 0) (𝓝 0) from by simpa using conv).congr'
    filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    rw [per hp]
  have sumD : Summable (fun k => ‖D k‖^2) := by
    simpa using (lp.memℓp D).summable (by norm_num : 0 < (2:ENNReal).toReal)
  have dom : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, ‖‖f h k‖^2‖ ≤ ‖D k‖^2 := by
    filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h) k
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),per hp,mode,norm_smul,norm_smul,norm_neg]
    have val : ‖length k^2‖ = length k^2 := abs_of_nonneg (sq_nonneg _)
    rw [val]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (size hp k) (norm_nonneg _)) 2
  have ss := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) sumD each dom
  have n (h : ℝ) : ‖f h‖^2 = ∑' k, ‖f h k‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (f h)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [←n,tsum_zero,Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp ss

end
end Toromi.HeatGenerator
