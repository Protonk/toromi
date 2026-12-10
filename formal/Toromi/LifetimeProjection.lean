import Toromi.FiniteEvolution
import Toromi.MildState

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability Complex
open scoped InnerProductSpace
noncomputable section

def conjugate : CVec →L[ℝ] CVec where
  toFun := conjVec
  map_add' a b := by ext j; simp [conjVec]
  map_smul' r a := by ext j; simp [conjVec,Complex.real_smul]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun j => continuous_star.comp (PiLp.continuous_apply 2 _ j))

theorem conjugate_twice (v : CVec) : conjugate (conjugate v) = v := by
  ext j
  change star (star (v j)) = _
  simp

theorem conjugate_norm (v : CVec) : ‖conjugate v‖ = ‖v‖ := by
  have h : ‖conjVec v‖^2 = ‖v‖^2 := by simp [EuclideanSpace.norm_sq_eq,conjVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def projector (k : Lattice) : CVec →L[ℝ] CVec :=
  LinearMap.toContinuousLinearMap {
    toFun := projection k
    map_add' := fun a b => by simp only [projection,inner_add_right,add_div,add_smul]; abel
    map_smul' := fun r a => by
      change projection k ((r:ℂ) • a) = (r:ℂ) • projection k a
      simp only [projection,inner_smul_right,smul_sub,smul_smul,mul_div_assoc] }

private theorem transverse_neg {k : Lattice} {v : CVec} (h : inner ℂ (freq (-k)) v = 0) :
    inner ℂ (freq k) (conjugate v) = 0 := by
  have fk : freq (-k) = -freq k := by ext j; fin_cases j <;> simp [freq]
  rw [fk,inner_neg_left,neg_eq_zero] at h
  have e : inner ℂ (freq k) (conjugate v) = star (inner ℂ (freq k) v) := by
    change inner ℂ (freq k) (conjVec v) = _
    simp [PiLp.inner_apply,freq,conjVec,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]
  rw [e,h,star_zero]

/-- The rational, time-independent linear correction of a finite table. -/
def repair (a : Coeffs) (k : Lattice) : CVec :=
  if k = 0 then 0 else (1/2:ℝ) • (projector k (a k) + conjugate (projector (-k) (a (-k))))

theorem repair_legal (a : Coeffs) : admissible (repair a) := by
  refine ⟨by simp [repair],fun k => ?_,fun k => ?_⟩
  · by_cases hz : k = 0
    · subst k; simp [repair,conjVec]; rfl
    change repair a (-k) = conjugate (repair a k)
    simp only [repair,hz,neg_eq_zero,if_false,neg_neg,map_smul,map_add,conjugate_twice,add_comm]
  · by_cases hz : k = 0
    · simp [repair,hz]
    rw [repair,if_neg hz]
    change inner ℂ (freq k) (((1/2:ℝ):ℂ) • (projector k (a k) + conjugate (projector (-k) (a (-k))))) = 0
    rw [inner_smul_right,inner_add_right,show inner ℂ (freq k) (projector k (a k)) = 0 from projected_transverse ..,
      transverse_neg (v := projector (-k) (a (-k))) (projected_transverse (-k) (a (-k)))]
    simp

theorem repair_fixes (a : Coeffs) (ok : admissible a) : repair a = a := by
  funext k
  have P (l : Lattice) : projector l (a l) = a l := by
    change projection l (a l) = _; simp [projection,ok.2.2]
  by_cases hz : k = 0
  · simp [repair,hz,ok.1]
  rw [repair,if_neg hz,P,P,ok.2.1]
  change (1/2:ℝ) • (a k + conjugate (conjugate (a k))) = a k
  rw [conjugate_twice]; module

theorem repair_sub (a b : Coeffs) (k : Lattice) :
    repair (a-b) k = repair a k - repair b k := by
  by_cases h : k = 0
  · simp [h,repair]
  simp only [repair,h,if_false,Pi.sub_apply,map_sub,smul_add,smul_sub]
  abel

theorem repair_error {a b : Coeffs} (ok : admissible b) {δ : ℝ} (pos : 0 < δ)
    (h : ∀ k, ‖a k-b k‖ < δ) (k : Lattice) : ‖repair a k - b k‖ < δ := by
  rw [←congrFun (repair_fixes b ok) k,←repair_sub]
  by_cases z : k = 0
  · simpa [repair,z] using pos
  rw [repair,if_neg z,norm_smul]
  have p (l : Lattice) : ‖projector l ((a-b) l)‖ < δ := (LocalH3.projection_norm l _).trans_lt (h l)
  have n := norm_add_le (projector k ((a-b) k)) (conjugate (projector (-k) ((a-b) (-k))))
  rw [conjugate_norm] at n
  rw [show ‖(1/2:ℝ)‖ = 1/2 by norm_num]
  linarith [p k,p (-k)]

end
end Toromi.Lifetime.Approximation
