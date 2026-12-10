import Toromi.SuccessorBudget
import Mathlib.Analysis.Calculus.MeanValue

namespace Toromi.CubicComparison
open Real Set Filter
open scoped Topology
noncomputable section

/-- A nonnegative supersolution compares directly with the squared energy. The
positive lift δ exp((g+1)s) makes the boundary inequality strict, even when the
actual error starts or returns to zero. No division by the error is used. -/
theorem squared {E F R R' : ℝ → ℝ} {T g : ℝ} (t0 : 0 ≤ T)
    (cont : ContinuousOn E (Icc 0 T)) (initial : E 0 ≤ (R 0)^2)
    (energy : ∀ s ∈ Ico 0 T, ∃ d, HasDerivWithinAt E d (Ioi s) s ∧
      d ≤ 2*g*E s + 2*F s*sqrt (E s))
    (positive : ∀ s ∈ Icc 0 T, 0 ≤ R s) (der : ∀ s, HasDerivAt R (R' s) s)
    (super : ∀ s ∈ Ico 0 T, g*R s+F s ≤ R' s) : E T ≤ (R T)^2 := by
  choose d hd balance using energy
  let slopeE (s : ℝ) := if h : s ∈ Ico 0 T then d s h else 0
  have liftBound (δ : ℝ) (δp : 0 < δ) : E T ≤ (R T + δ*exp ((g+1)*T))^2 := by
    let L (s : ℝ) := δ*exp ((g+1)*s)
    have hp (s) : 0 < L s := mul_pos δp (exp_pos _)
    have hL (s) : HasDerivAt L ((g+1)*L s) s := by
      have h := ((((hasDerivAt_id s).const_mul (g+1)).exp).const_mul δ)
      simpa only [L,id_eq,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using h
    apply image_le_of_liminf_slope_right_lt_deriv_boundary (f' := slopeE)
      (B := fun s => (R s+L s)^2) (B' := fun s => 2*(R s+L s)*(R' s+(g+1)*L s)) cont
      _ _ _ _ ⟨t0,le_rfl⟩
    · intro s hs z hz
      have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi s) (lt_irrefl s)).mp (hd s hs)
      exact (h.eventually_lt_const (by simpa only [slopeE,dif_pos hs] using hz)).frequently
    · exact initial.trans (pow_le_pow_left₀ (positive 0 ⟨le_rfl,t0⟩) (le_add_of_nonneg_right (hp 0).le) 2)
    · intro s
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using ((der s).fun_add (hL s)).fun_pow 2
    · intro s hs eq
      have val := add_pos_of_nonneg_of_pos (positive _ ⟨hs.1,hs.2.le⟩) (hp s)
      have increase : g*(R s+L s)+F s < R' s+(g+1)*L s := by linarith [super s hs,hp s]
      have est := balance s hs
      rw [eq,Real.sqrt_sq val.le] at est
      change (if h : s ∈ Ico 0 T then d s h else 0) < _
      rw [dif_pos hs]
      nlinarith only [est,mul_pos (sub_pos.mpr increase) val]
  have hl : Tendsto (fun δ : ℝ => (R T+δ*exp ((g+1)*T))^2) (𝓝[>] 0) (𝓝 ((R T)^2)) := by
    have c : Continuous (fun δ : ℝ => (R T+δ*exp ((g+1)*T))^2) := by fun_prop
    simpa only [zero_mul,add_zero] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with δ (h : 0 < δ) using liftBound δ h

/-- The sharp exponential upper bound paid from the original zero mismatch. -/
theorem exponential {E : ℝ → ℝ} {T : ℝ} (t0 : 0 ≤ T) (cont : ContinuousOn E (Icc 0 T))
    (initial : E 0 = 0) (energy : ∀ s ∈ Ico 0 T, ∃ d, HasDerivWithinAt E d (Ioi s) s ∧
      d ≤ 2*5*E s + 2*(782*s^3)*sqrt (E s)) :
    E T ≤ (exp (5*T) * (782*T^4/4))^2 := by
  let R (s : ℝ) := exp (5*s)*(782*s^4/4)
  let D (s : ℝ) := 5*R s + exp (5*s)*(782*s^3)
  have deriv (s : ℝ) : HasDerivAt R (D s) s := by
    have h := (((hasDerivAt_id s).const_mul 5).exp).fun_mul ((((hasDerivAt_id s).fun_pow 4).const_mul 782).div_const 4)
    dsimp only [D,R]
    convert! h using 1
    simp only [id_eq]
    ring_nf
  refine squared (g := 5) (F := fun s => 782*s^3) (R := R) (R' := D) t0 cont ?_ energy ?_ deriv ?_
  · simp [R,initial]
  · intro s _
    dsimp [R]
    positivity
  · intro s hs
    change 5*R s + _ ≤ 5*R s + _
    apply add_le_add le_rfl
    apply le_mul_of_one_le_left (mul_nonneg (by norm_num) (pow_nonneg hs.1 _))
    exact Real.one_le_exp (mul_nonneg (by norm_num) hs.1)

/-- Transport the same absolute-time quartic allowance through a fresh receipt. -/
theorem quartic {E : ℝ → ℝ} {t h : ℝ} (t0 : 0 ≤ t) (h0 : 0 ≤ h) (window : t+h ≤ 1/10)
    (cont : ContinuousOn E (Icc 0 h)) (initial : E 0 ≤ (391*t^4)^2)
    (energy : ∀ s ∈ Ico 0 h, ∃ d, HasDerivWithinAt E d (Ioi s) s ∧
      d ≤ 2*5*E s + 2*(782*(t+s)^3)*sqrt (E s)) : E h ≤ (391*(t+h)^4)^2 := by
  let R (s : ℝ) := 391*(t+s)^4
  let D (s : ℝ) := 1564*(t+s)^3
  have der (s) : HasDerivAt R (D s) s := by
    dsimp only [D,R]
    convert! ((((hasDerivAt_id s).const_add t).fun_pow 4).const_mul 391) using 1
    simp only [id_eq]
    ring_nf
  refine squared (g := 5) (F := fun s => 782*(t+s)^3) (R := R) (R' := D) h0 cont ?_ energy ?_ der ?_
  · simpa [R] using initial
  · intro s _
    dsimp [R]
    positivity
  · intro s hs
    have hh : 5*391*(t+s)+782 ≤ (1564:ℝ) := by linarith [hs.2]
    have le := mul_le_mul_of_nonneg_right hh (pow_nonneg (add_nonneg t0 hs.1) 3)
    dsimp [D,R]
    nlinarith only [le]

end
end Toromi.CubicComparison
