import Toromi.LifetimeMeasurement

namespace Toromi.Lifetime.Mesh
open Sobolev Finset Real
noncomputable section

/-- A finite mesh in the six real coordinates of each signed Fourier vector.
Truncation toward zero leaves enough norm budget at the boundary of a closed ball. -/
def digit (M : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊(M:ℝ)*x⌋ else -⌊(M:ℝ)*(-x)⌋

def value (M : ℕ) (x : ℝ) : ℝ := (digit M x : ℝ)/M

theorem scalar_spec {M : ℕ} (hm : 0 < M) (x : ℝ) :
    |value M x| ≤ |x| ∧ |value M x-x| ≤ 1/(M:ℝ) := by
  have mp : (0:ℝ)<M := by exact_mod_cast hm
  have pos (u : ℝ) (hu : 0 ≤ u) :
      0 ≤ (⌊(M:ℝ)*u⌋:ℝ)/M ∧ (⌊(M:ℝ)*u⌋:ℝ)/M ≤ u ∧
      u-(⌊(M:ℝ)*u⌋:ℝ)/M ≤ 1/(M:ℝ) := by
    have hh : (0:ℝ) ≤ (⌊(M:ℝ)*u⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg mp.le hu)
    refine ⟨div_nonneg hh mp.le,(div_le_iff₀ mp).mpr (by linarith [Int.floor_le ((M:ℝ)*u)]),?_⟩
    rw [sub_div' mp.ne',div_le_div_iff_of_pos_right mp]
    linarith [(Int.lt_floor_add_one ((M:ℝ)*u)).le]
  by_cases h : 0 ≤ x
  · obtain ⟨nn,bd,err⟩ := pos x h
    simp only [value,digit,if_pos h,abs_of_nonneg h,abs_of_nonneg nn,
      abs_of_nonpos (sub_nonpos.mpr bd)]
    exact ⟨bd,by linarith⟩
  · obtain ⟨nn,bd,err⟩ := pos (-x) (by linarith)
    simp only [value,digit,if_neg h,Int.cast_neg,neg_div]
    rw [abs_neg,abs_of_nonneg nn,abs_of_neg (lt_of_not_ge h),
      abs_of_nonneg (by linarith : 0 ≤ -((⌊(M:ℝ)* -x⌋:ℝ)/M)-x)]
    exact ⟨bd,by linarith⟩

def complexValue (M : ℕ) (z : ℂ) : ℂ := ⟨value M z.re,value M z.im⟩

def vectorValue (M : ℕ) (v : CVec) : CVec :=
  WithLp.toLp 2 (fun j => complexValue M (v j))

theorem vector_spec {M : ℕ} (hm : 0 < M) (v : CVec) :
    ‖vectorValue M v‖ ≤ ‖v‖ ∧ ‖vectorValue M v-v‖ ≤ 3/(M:ℝ) := by
  have sq (x : ℝ) : (value M x)^2 ≤ x^2 ∧ (value M x-x)^2 ≤ (1/(M:ℝ))^2 := by
    obtain ⟨a,b⟩ := scalar_spec hm x
    exact ⟨by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2,
      by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2⟩
  have row (z : ℂ) : ‖complexValue M z‖^2 ≤ ‖z‖^2 ∧
      ‖complexValue M z-z‖^2 ≤ 2*(1/(M:ℝ))^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,complexValue,Complex.sub_re,Complex.sub_im]
    constructor <;> nlinarith only [(sq z.re).1,(sq z.im).1,(sq z.re).2,(sq z.im).2]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact sum_le_sum (fun j _ => (row (v j)).1)
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.norm_sq_eq]
    have b := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => (row (v j)).2)
    change (∑ j, ‖complexValue M (v j)-v j‖^2) ≤ _
    simp only [sum_const,card_fin,nsmul_eq_mul] at b
    have mp : (0:ℝ)<M := by exact_mod_cast hm
    convert b.trans (show (3:ℝ)*(2*(1/(M:ℝ))^2) ≤ (3/(M:ℝ))^2 by
      field_simp; norm_num) using 1

theorem digit_bound {M R : ℕ} (hm : 0 < M) {x : ℝ} (hx : |x| ≤ R) :
    digit M x ∈ Finset.Icc (-(R*M:ℤ)) (R*M) := by
  have h := (scalar_spec hm x).1.trans hx
  rw [value,abs_div,abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ)≤M),div_le_iff₀ (by exact_mod_cast hm)] at h
  have b := abs_le.mp h
  rw [mem_Icc]
  exact ⟨by exact_mod_cast b.1,by exact_mod_cast b.2⟩

end
end Toromi.Lifetime.Mesh
