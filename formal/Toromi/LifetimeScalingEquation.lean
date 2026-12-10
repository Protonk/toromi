import Toromi.LifetimeScalingState

namespace Toromi.Lifetime.Scaling
open Sobolev GlobalControl PeriodicStability Set
open scoped InnerProductSpace
noncomputable section

private theorem project_key {N : ℕ} (h : 0 < N) (k : Lattice) (z : CVec) :
    projection (key N k) z = projection k z := by
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [projection,freq_key,length_key,Complex.ofReal_mul,Complex.ofReal_natCast,
    inner_smul_left,map_natCast,smul_smul]
  congr 2
  by_cases l : (length k : ℂ) = 0
  · simp [l]
  · field_simp

private theorem project_smul (k : Lattice) (r : ℂ) (z : CVec) :
    projection k (r • z) = r • projection k z := by
  simp only [projection,inner_smul_right,smul_sub,smul_smul,mul_div_assoc]

private theorem advect_key {N : ℕ} (h : 0 < N) (a b : Coeffs) (k p : Lattice) :
    advectTerm (rows N a) (rows N b) (key N k) (key N p) =
      (N:ℂ)^3 • advectTerm a b k p := by
  simp only [advectTerm,←key_sub,rows_key_complex h,freq_key,inner_smul_left,inner_smul_right,
    map_natCast,smul_smul]
  congr 1; ring

private theorem advect_outside {N : ℕ} (a b : Coeffs) (k p : Lattice)
    (hp : p ∉ range (key N)) :
    advectTerm (rows N a) (rows N b) k p = 0 := by
  simp [advectTerm,rows_outside a hp]

theorem bilinear_key {N : ℕ} (h : 0 < N) (a b : Coeffs) (k : Lattice) :
    bilinear (rows N a) (rows N b) (key N k) = (N:ℂ)^3 • bilinear a b k := by
  let f := advectTerm (rows N a) (rows N b) (key N k)
  have reindex := (key_injective h).tsum_eq (f := f)
    (fun p hp => by_contra fun off => hp (advect_outside a b _ p off))
  unfold bilinear
  rw [←reindex]
  dsimp only [f]
  simp_rw [advect_key h,tsum_const_smul'',project_key h,project_smul]

theorem bilinear_outside {N : ℕ} (a b : Coeffs) {k : Lattice} (hk : k ∉ range (key N)) :
    bilinear (rows N a) (rows N b) k = 0 := by
  have z (p : Lattice) : advectTerm (rows N a) (rows N b) k p = 0 := by
    by_cases hp : p ∈ range (key N)
    · obtain ⟨r,rfl⟩ := hp
      have sub : k-key N r ∉ range (key N) := by
        rintro ⟨q,hq⟩
        apply hk
        refine ⟨q-(-r),?_⟩
        rw [key_sub,key_neg,hq]; abel
      simp [advectTerm,rows_outside b sub]
    · exact advect_outside a b _ _ hp
  simp [bilinear,z,projection]

theorem vectorField_key {N : ℕ} (h : 0 < N) (a : Coeffs) (k : Lattice) :
    vectorField 1 (rows N a) (key N k) = ((N:ℝ)^3) • vectorField 1 a k := by
  have conv (z : CVec) : ((N:ℂ)^3) • z = ((N:ℝ)^3) • z := by
    ext i; simp [Complex.real_smul]
  simp only [vectorField,PeriodicStability.laplacian,rows_key h,length_key,bilinear_key h,
    conv,smul_add,smul_smul]
  congr 2; ring

theorem vectorField_outside {N : ℕ} (a : Coeffs) {k : Lattice} (hk : k ∉ range (key N)) :
    vectorField 1 (rows N a) k = 0 := by
  simp [vectorField,PeriodicStability.laplacian,rows_outside a hk,bilinear_outside _ _ hk]

end
end Toromi.Lifetime.Scaling
