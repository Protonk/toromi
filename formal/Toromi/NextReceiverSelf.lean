import Toromi.CubicHandoff

namespace Toromi.NextReceiver
open Sobolev PeriodicStability SignedObservable ThirdInput SuccessorProcedure CubicReference
open scoped InnerProductSpace
noncomputable section

/-- Fourier coefficients of α(0,1,-1) cos(n·x). -/
def receiverCosine (α : ℝ) (p : Lattice) : CVec :=
  if p = n ∨ p = -n then (α/2) • direction else 0

theorem cosine_shift (u : Coeffs) (α : ℝ) :
    quadrature direction ((u+receiverCosine α) n) = quadrature direction (u n)+α := by
  change quadrature direction (u n + receiverCosine α n) = _
  have d : quadrature direction direction = 2 := by
    rw [direction_read]
    norm_num [direction,Matrix.cons_val_two]
  rw [map_add,receiverCosine,if_pos (Or.inl rfl),map_smul,smul_eq_mul,d]
  ring

private theorem twice_freq : freq (n+n) = freq n + freq n := by
  ext j
  fin_cases j <;> norm_num [freq,n,Matrix.cons_val_two]

private theorem opposite_freq : freq (-n) = -freq n := by
  ext j
  fin_cases j <;> norm_num [freq,n,Matrix.cons_val_two]

private theorem along (α : ℝ) (p : Lattice) :
    inner ℂ (freq (n-p)) (receiverCosine α p) = 0 := by
  have perp : inner ℂ (freq n) direction = 0 := by
    norm_num [freq,n,direction,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Matrix.cons_val_two]
  by_cases hp : p=n ∨ p= -n
  · rcases hp with rfl | rfl
    · have z : freq 0 = 0 := by ext j; fin_cases j <;> norm_num [freq,Matrix.cons_val_two]
      simp [z]
    · simp only [receiverCosine,sub_neg_eq_add,twice_freq,inner_add_left]
      have h : inner ℂ (freq n) ((α/2) • direction) = 0 := by
        rw [←innerSL_apply_apply]
        exact ((innerSL ℂ (freq n)).restrictScalars ℝ).map_smul (α/2) direction |>.trans (by simp [perp])
      simp [h]
  · simp [receiverCosine,hp]

/-- The entire nonlinear vector coefficient at n is invariant. The only
transported cosine rows on this fiber use a mean or a parallel advector. -/
theorem self_coefficient (u : Coeffs) (hu : admissible u) (α : ℝ) :
    bilinear (u+receiverCosine α) (u+receiverCosine α) n = bilinear u u n := by
  unfold bilinear
  congr 1
  apply tsum_congr
  intro p
  simp only [advectTerm,Pi.add_apply,inner_add_right,along,add_zero,smul_add]
  apply add_eq_left.mpr
  by_cases hp : n-p = n ∨ n-p = -n
  · rcases hp with h | h
    · have z : p = 0 := by calc
          p = n-(n-p) := by abel
          _ = 0 := by rw [h,sub_self]
      simp [z,hu.1]
    · have d : p = n+n := by calc
          p = n-(n-p) := by abel
          _ = n+n := by rw [h,sub_neg_eq_add]
      have par := hu.2.2 p
      rw [d,twice_freq,inner_add_left] at par
      have zero : inner ℂ (freq n) (u (n+n)) = 0 := by linear_combination (1/2:ℂ)*par
      rw [h,d,opposite_freq,inner_neg_left,zero]
      simp
  · rw [receiverCosine,if_neg hp,smul_zero]

theorem self_rate (v : State) (α : ℝ) : rateAt (v.val+receiverCosine α) = rateAt v.val :=
  congrArg (quadrature direction) (self_coefficient _ v.property.1 α)

end
end Toromi.NextReceiver
