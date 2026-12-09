import Toromi.ShearStability
import Mathlib.Analysis.SpecificLimits.Basic

namespace Toromi.Handoff
open Real Set Filter
open scoped Topology
noncomputable section

/-- Error majorant for viscosity one and the normalized homogeneous H³ norm. -/
def growth (d3 d4 eta r : ℝ) := -r + (96*d3 + 64*d4)*r + 96*r^2 + eta
def firstRadius (t : ℝ) := 1/4 + 512*t
def secondRadius (t : ℝ) := 3/2 + 1024*t
def commonRadius (t : ℝ) := 32 + 393216*t

theorem first_budget {t : ℝ} (ht : t ∈ Icc 0 (1/1024)) :
    growth 2 3 5 (firstRadius t) < 512 := by
  obtain ⟨lo,hi⟩ := ht
  have a : 0 ≤ firstRadius t := by unfold firstRadius; linarith
  have b : firstRadius t ≤ 1 := by unfold firstRadius; linarith
  unfold growth
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (add_nonneg a zero_le_one)]

theorem second_budget {t : ℝ} (ht : t ∈ Icc 0 (1/1024)) :
    growth 1 1 1 (secondRadius t) < 1024 := by
  obtain ⟨lo,hi⟩ := ht
  have a : 0 ≤ secondRadius t := by unfold secondRadius; linarith
  have b : secondRadius t ≤ 5/2 := by unfold secondRadius; linarith
  unfold growth
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 5/2 + secondRadius t by linarith)]

theorem common_budget {t : ℝ} (ht : t ∈ Icc 0 (1/12288)) :
    growth 0 0 0 (commonRadius t) < 393216 := by
  obtain ⟨lo,hi⟩ := ht
  have a : 32 ≤ commonRadius t := by unfold commonRadius; linarith
  have b : commonRadius t ≤ 64 := by unfold commonRadius; linarith
  unfold growth
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 64 + commonRadius t by linarith)]

/-- The upper right Dini estimate supplies this (weaker) slope hypothesis, even at zero. -/
theorem comparison {E : ℝ → ℝ} {a b d3 d4 eta initial speed : ℝ}
    (hc : ContinuousOn E (Icc a b)) (hi : E a ≤ initial)
    (hs : ∀ x ∈ Ico a b, ∀ z > growth d3 d4 eta (E x),
      ∃ᶠ y in 𝓝[>] x, slope E x y < z)
    (hb : ∀ x ∈ Ico a b, growth d3 d4 eta (initial + speed*(x-a)) < speed) :
    ∀ t ∈ Icc a b, E t ≤ initial + speed*(t-a) := by
  apply image_le_of_liminf_slope_right_lt_deriv_boundary' (B' := fun _ => speed) hc hs
  · simpa using hi
  · fun_prop
  · intro x _
    simpa only [id_eq, Pi.add_apply, zero_add, mul_one] using ((hasDerivAt_const x initial).fun_add
      (((hasDerivAt_id x).sub_const a).const_mul speed)).hasDerivWithinAt (s := Ici x)
  · intro x hx eq
    rw [eq]
    exact hb x hx

theorem change_center {X : Type*} [PseudoMetricSpace X] {u v w : X} {r cost : ℝ}
    (prior : dist u v ≤ r) (charge : dist v w ≤ cost) : dist u w ≤ r+cost :=
  (dist_triangle u v w).trans (add_le_add prior charge)

theorem switch_values :
    firstRadius (1/2048) + 1 = secondRadius 0 ∧
    1/2048 + 1/1024 = (3/2048 : ℝ) ∧ secondRadius (1/1024) = 5/2 := by
  norm_num [firstRadius,secondRadius]

def elapsed (ell duration : ℝ) := ell^2 * duration
theorem physical_clock (start ell a b : ℝ) :
    (start+ell^2*b) - (start+ell^2*a) = elapsed ell (b-a) := by unfold elapsed; ring

theorem clock_sum : HasSum (fun n : ℕ => elapsed ((1/2)^n) 1) (4/3) := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1)
  convert h using 1
  · funext n
    simp only [elapsed, mul_one]
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  · norm_num

/-- Planar, two-component velocity has vertical vorticity and a zero third strain column. -/
theorem planar_stretching (a b c d ω : ℝ) :
    let g : Fin 3 → Fin 3 → ℝ := ![![a,b,0], ![c,d,0], ![0,0,0]]
    let ζ : Fin 3 → ℝ := ![0,0,ω]
    (∑ i, ∑ j, ζ i * ((g i j + g j i)/2) * ζ j) = 0 := by
  simp [Fin.sum_univ_succ]

end
end Toromi.Handoff
