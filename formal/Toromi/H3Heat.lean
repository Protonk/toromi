import Toromi.StrongFourier
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Group.Tannery

namespace Toromi.LocalH3
open Sobolev PeriodicStability Filter Set
open scoped Topology
noncomputable section

def heatFactor (t : ℝ) (k : Lattice) := Real.exp (-max t 0 * length k^2)

private theorem heat01 (t : ℝ) (k : Lattice) :
    0 ≤ heatFactor t k ∧ heatFactor t k ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) (sq_nonneg _))⟩

def heatMap (t : ℝ) : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => heatFactor t k • ContinuousLinearMap.id ℝ CVec) zero_le_one
    (fun k => (norm_smul_le ..).trans (mul_le_one₀
      (by rw [Real.norm_eq_abs, abs_of_nonneg (heat01 t k).1]; exact (heat01 t k).2)
      (norm_nonneg _) ContinuousLinearMap.norm_id_le))

theorem heatMap_apply (t : ℝ) (E : Hilbert) (k : Lattice) : heatMap t E k = heatFactor t k • E k := rfl
theorem heatMap_bound (t : ℝ) : ‖heatMap t‖ ≤ 1 := lp.norm_mapCLM_le ..

theorem heatMap_zero (E : Hilbert) : heatMap 0 E = E := by
  apply lp.ext
  funext k
  simp [heatMap_apply,heatFactor]

theorem heatMap_continuous (E : Hilbert) : Continuous (fun t : ℝ => heatMap t E) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let f (s : ℝ) (k : Lattice) := (heatFactor s k - heatFactor t k)^2 * ‖E k‖^2
  have hs : Summable (fun k => ‖E k‖^2) := by
    simpa using (lp.memℓp E).summable (by norm_num : 0 < (2:ENNReal).toReal)
  have each (k) : Tendsto (fun s => f s k) (𝓝 t) (𝓝 0) := by
    have h : Continuous (fun s => f s k) := by dsimp [f,heatFactor]; fun_prop
    simpa [f] using h.tendsto t
  have dom (s : ℝ) (k : Lattice) : ‖f s k‖ ≤ ‖E k‖^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f s k from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    have ⟨s0,s1⟩ := heat01 s k
    have ⟨t0,t1⟩ := heat01 t k
    nlinarith [mul_nonneg (show 0 ≤ 1-(heatFactor s k-heatFactor t k) by linarith)
      (show 0 ≤ 1+(heatFactor s k-heatFactor t k) by linarith)]
  have conv := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hs each (Eventually.of_forall dom)
  have sq (s : ℝ) : ‖heatMap s E - heatMap t E‖^2 = ∑' k, f s k := by
    have hn : ‖heatMap s E - heatMap t E‖^2 = ∑' k, ‖(heatMap s E-heatMap t E) k‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (heatMap s E-heatMap t E)
    rw [hn]
    apply tsum_congr
    intro k
    change ‖heatFactor s k • E k - heatFactor t k • E k‖^2 = _
    rw [←sub_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have limit := (Real.continuous_sqrt.tendsto _).comp conv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [tsum_zero, Real.sqrt_zero,Function.comp_def, ←sq,Real.sqrt_sq (norm_nonneg _)] using limit

/-- One spatial derivative from the heat kernel at viscosity one. -/
theorem heat_derivative {t x : ℝ} (ht : 0 < t) :
    x * Real.exp (-t*x^2) ≤ 1/(2*Real.sqrt t) := by
  have hs := Real.sq_sqrt ht.le
  have y : 2*(Real.sqrt t*x) ≤ Real.exp (t*x^2) := by
    have a := Real.add_one_le_exp (t*x^2)
    nlinarith [sq_nonneg (Real.sqrt t*x-1),
      congrArg (fun z : ℝ => z*x^2) hs]
  rw [neg_mul,Real.exp_neg]
  apply (le_div_iff₀ (by positivity)).mpr
  calc x * (Real.exp (t*x^2))⁻¹ * (2*Real.sqrt t) =
        (2*(Real.sqrt t*x))/Real.exp (t*x^2) := by ring
       _ ≤ 1 := (div_le_one (Real.exp_pos _)).2 y

def gainFactor (t : ℝ) (k : Lattice) := if 0 < t then length k * heatFactor t k else 0
def gainBound (t : ℝ) := if 0 < t then 1/(2*Real.sqrt t) else 0

private theorem gain_est (t : ℝ) (k : Lattice) : ‖gainFactor t k‖ ≤ gainBound t := by
  by_cases ht : 0 < t
  · simpa [gainFactor,gainBound,ht,heatFactor,max_eq_left ht.le,abs_of_nonneg (norm_nonneg _),length] using
      heat_derivative (x := ‖vector k‖) ht
  · simp [gainFactor,gainBound,ht]

def gainMap (t : ℝ) : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => gainFactor t k • ContinuousLinearMap.id ℝ CVec)
    ((norm_nonneg _).trans (gain_est t 0))
    (fun k => (norm_smul_le ..).trans ((mul_le_mul (gain_est t k) ContinuousLinearMap.norm_id_le
      (norm_nonneg _) ((norm_nonneg _).trans (gain_est t k))).trans_eq (mul_one _)))

theorem gainMap_apply (t : ℝ) (E : Hilbert) (k : Lattice) : gainMap t E k = gainFactor t k • E k := rfl
theorem gainMap_bound {t : ℝ} (ht : 0 < t) : ‖gainMap t‖ ≤ 1/(2*Real.sqrt t) := by
  simpa [gainBound,ht] using (show ‖gainMap t‖ ≤ gainBound t from lp.norm_mapCLM_le ..)

theorem gainMap_continuousAt (E : Hilbert) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => gainMap s E) t := by
  let a := t/2
  have ha : 0 < a := by dsimp [a]; positivity
  have lt : a < t := by dsimp [a]; linarith
  have h : Continuous (fun s : ℝ => gainMap a (heatMap (s-a) E)) :=
    (gainMap a).continuous.comp ((heatMap_continuous E).comp (continuous_id.sub continuous_const))
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds lt] with s hsa
  change a < s at hsa
  have hs := ha.trans hsa
  apply lp.ext
  funext k
  simp only [gainMap_apply,heatMap_apply,gainFactor,if_pos ha,if_pos hs,heatFactor,
    max_eq_left ha.le,max_eq_left hs.le,max_eq_left (sub_nonneg.mpr hsa.le),smul_smul]
  congr 1
  rw [mul_assoc, ←Real.exp_add]
  ring_nf

end
end Toromi.LocalH3
