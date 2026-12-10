import Toromi.LifetimeScaling

namespace Toromi.Lifetime.Scaling
open Sobolev GlobalControl PeriodicStability SuccessorProcedure Set
open scoped InnerProductSpace
noncomputable section

theorem key_neg (N : ℕ) (k : Lattice) : key N (-k) = -key N k := by
  rcases k with ⟨a,b,c⟩; simp [key]

theorem key_sub (N : ℕ) (k p : Lattice) : key N (k-p) = key N k-key N p := by
  rcases k with ⟨a,b,c⟩; rcases p with ⟨x,y,z⟩; simp [key,mul_sub]

theorem freq_key (N : ℕ) (k : Lattice) : freq (key N k) = (N:ℂ) • freq k := by
  ext i
  fin_cases i <;> simp [freq,key]

theorem rows_key_complex {N : ℕ} (h : 0 < N) (a : Coeffs) (k : Lattice) :
    rows N a (key N k) = (N : ℂ) • a k := by
  rw [rows_key h]
  ext i; simp

theorem admissible_rows {N : ℕ} (h : 0 < N) {a : Coeffs} (ha : admissible a) :
    admissible (rows N a) := by
  refine ⟨?_,?_,?_⟩
  · have hz : key N 0 = 0 := by simp [key]
    rw [←hz,rows_key h,ha.1,smul_zero]
  · intro k
    by_cases hk : k ∈ range (key N)
    · obtain ⟨p,rfl⟩ := hk
      rw [←key_neg,rows_key_complex h,rows_key_complex h,ha.2.1]
      ext i; simp [conjVec]
    · have hn : -k ∉ range (key N) := by
        rintro ⟨p,hp⟩
        exact hk ⟨-p,by rw [key_neg,hp,neg_neg]⟩
      rw [rows_outside a hk,rows_outside a hn]
      ext i; simp [conjVec]
  · intro k
    by_cases hk : k ∈ range (key N)
    · obtain ⟨p,rfl⟩ := hk
      simp [freq_key,rows_key_complex h,inner_smul_left,inner_smul_right,ha.2.2]
    · simp [rows_outside a hk]

theorem profile_key {N : ℕ} (h : 0 < N) (s : ℕ) (a : Coeffs) (k : Lattice) :
    profile s (rows N a) (key N k) = ((N:ℝ)^s*N)*profile s a k := by
  simp [profile,length_key,rows_key h,norm_smul,mul_pow]; ring

set_option maxHeartbeats 1600000 in
theorem regular_rows {N : ℕ} (h : 0 < N) {s : ℕ} {a : Coeffs} (ha : regular s a) :
    regular s (rows N a) := by
  unfold regular
  let f := fun k => profile s (rows N a) k ^ 2
  have off (k : Lattice) (hk : k ∉ range (key N)) : f k = 0 := by
    simp [f,profile,rows_outside a hk]
  apply ((key_injective h).summable_iff (f := f) off).mp
  have hs : Summable (fun k => profile s a k ^ 2) := ha
  apply (hs.mul_left (((N:ℝ)^s*N)^2)).congr
  intro k
  change _ = profile s (rows N a) (key N k)^2
  rw [profile_key h]; ring

/-- Integer covering on the native admissible H⁵ state. -/
def state {N : ℕ} (h : 0 < N) (a : State) : State :=
  ⟨rows N a.val,admissible_rows h a.property.1,regular_rows h a.property.2⟩

theorem rows_sub {N : ℕ} (h : 0 < N) (a b : Coeffs) :
    rows N (a-b) = rows N a - rows N b := by
  funext k
  by_cases hk : k ∈ range (key N)
  · obtain ⟨p,rfl⟩ := hk; simp [rows_key h,smul_sub]
  · simp [rows_outside _ hk]

theorem state_distance {N : ℕ} (h : 0 < N) (a b : State) :
    minusOne ((state h a).val-(state h b).val) = minusOne (a.val-b.val) := by
  change minusOne (rows N a.val-rows N b.val) = _
  rw [←rows_sub h,minusOne_rows h]

end
end Toromi.Lifetime.Scaling
