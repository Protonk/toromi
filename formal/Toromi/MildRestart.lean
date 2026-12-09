import Toromi.MildState
import Toromi.TimeDuhamel

namespace Toromi.MildRestart
open Sobolev PeriodicStability LocalH3 MildState TimeDuhamel Set Filter Real
open scoped Topology
noncomputable section

/-- Free heat evolution on the closed mean-zero real solenoidal H³ space. -/
def freeState (t : ℝ) (a : State) : State :=
  ⟨heatMap t a.val, even_weight _ (fun k => by simp [heatFactor,MildState.length_neg]) a.property⟩

def gainState (t : ℝ) (a : State) : State :=
  ⟨gainMap t a.val, even_weight _ (fun k => by simp [gainFactor,heatFactor,MildState.length_neg]) a.property⟩

private theorem joint_gain {t : ℝ} (ht : 0 < t) (x : Hilbert) :
    ContinuousAt (fun p : ℝ × Hilbert => gainMap p.1 p.2) (t,x) := by
  let C := 1/(2*sqrt (t/2))
  have ha : 0 < t/2 := by positivity
  have near : ∀ᶠ p : ℝ × Hilbert in 𝓝 (t,x), t/2 < p.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  have vanish : Tendsto (fun p : ℝ × Hilbert => gainMap p.1 (p.2-x)) (𝓝 (t,x)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun p : ℝ × Hilbert => C*‖p.2-x‖)
    · filter_upwards [near] with p hp
      apply (gainMap p.1).le_of_opNorm_le
      apply (gainMap_bound (ha.trans hp)).trans
      dsimp [C]
      gcongr
    · have h : Continuous (fun p : ℝ × Hilbert => C*‖p.2-x‖) := by fun_prop
      simpa using h.tendsto (t,x)
  have fixed := (gainMap_continuousAt x ht).comp (f := Prod.fst) (continuousAt_fst (p := (t,x)))
  change Tendsto _ _ (𝓝 _) at fixed ⊢
  simpa only [Function.comp_def,map_sub,sub_add_cancel,zero_add] using vanish.add fixed

/-- Heat-smoothing of the complete ordered projected product. -/
def kernel : Kernel State where
  eval t a b := gainState t (product a b)
  continuous_pos t ht x y := by
    apply tendsto_subtype_rng.mpr
    let g (p : ℝ × State × State) : ℝ × Hilbert := (p.1,(product p.2.1 p.2.2).val)
    have hg : Continuous g := continuous_fst.prodMk
      (continuous_subtype_val.comp (bounded_product.continuous.comp continuous_snd))
    have hj : ContinuousAt (fun p : ℝ × Hilbert => gainMap p.1 p.2) (g (t,x,y)) :=
      joint_gain ht (product x y).val
    exact hj.comp (f := g) hg.continuousAt
  bound t ht x y := by
    change ‖gainMap t (product x y).val‖ ≤ _
    apply ((gainMap t).le_of_opNorm_le (gainMap_bound ht) _).trans
    apply (mul_le_mul_of_nonneg_left (product_bound x y) (by positivity : 0 ≤ 1/(2*sqrt t))).trans_eq
    ring
  difference t _ x y := by
    apply Subtype.ext
    change gainMap t (product x x).val - gainMap t (product y y).val =
      gainMap t (product (x-y) x).val + gainMap t (product y (x-y)).val
    rw [←map_sub,←map_add]
    apply congrArg (gainMap t)
    have left : product (x-y) x = product x x - product y x := bounded_product.map_sub_left
    have right : product y (x-y) = product y x - product y y := bounded_product.map_sub_right
    rw [left,right]
    change _ = ((product x x).val-(product y x).val) + ((product y x).val-(product y y).val)
    abel

theorem kernel_mode {t : ℝ} (ht : 0 < t) (x y : State) (k : Lattice) :
    (kernel.eval t x y : Hilbert) k =
      weighted 3 (heat t (bilinear (raw x) (raw y))) k := gain_modes ht
        (bilinear_h2 (raw_admissible x).1 (raw_admissible y).1 (raw_admissible x).2.2
          (raw_regular x) (raw_regular y)).1 k

def free (a : State) (T : ℝ) : Path State T where
  toFun t := freeState (t:ℝ) a
  continuous_toFun := (Continuous.subtype_mk ((heatMap_continuous a.val).comp continuous_subtype_val) _)

theorem free_mode (a : State) (T : ℝ) (t : Icc (0:ℝ) T) (k : Lattice) :
    (free a T t : Hilbert) k = heatFactor (t:ℝ) k • (a:Hilbert) k := rfl

theorem free_bound (a : State) (T : ℝ) : ‖free a T‖ ≤ ‖a‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  exact ((heatMap (t:ℝ)).le_of_opNorm_le (heatMap_bound _) a.val).trans_eq (one_mul _)

/-- Explicit H³ mild existence and uniqueness in the Picard ball. Every field in the
path is real, mean zero and transverse. The time map contains only initial heat and the
full nonlinear Duhamel integral. The datum can be any field in the indicated ball. -/
theorem local_solution {B : ℝ} (a : State) (aB : ‖a‖ ≤ B) :
    ∃! u : Path State (time B), ‖u‖ ≤ 2*(1+B) ∧
      u = free a (time B) + integrate (time_pos ((norm_nonneg a).trans aB)).le kernel u u :=
  local_fixed_point ((norm_nonneg a).trans aB) kernel _ ((free_bound a _).trans aB)

theorem initial {B : ℝ} (a : State) (hB : 0 ≤ B) (u : Path State (time B))
    (mild : u = free a (time B) + integrate (time_pos hB).le kernel u u) :
    u ⟨0,le_rfl,(time_pos hB).le⟩ = a := by
  let start : Icc (0:ℝ) (time B) := ⟨0,le_rfl,(time_pos hB).le⟩
  have h := congrArg (fun v : Path State (time B) => v start) mild
  simp only [ContinuousMap.add_apply,physical_lag,show (start:ℝ)=0 from rfl,
    intervalIntegral.integral_same,add_zero] at h
  exact h.trans (Subtype.ext (heatMap_zero a.val))

end
end Toromi.MildRestart
