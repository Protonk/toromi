import Toromi.LifetimeFlow

namespace Toromi.Lifetime.Scaling
open Sobolev GlobalControl PeriodicStability Set
noncomputable section

/-- The Fourier index occupied by a mode after the integer torus covering. -/
def key (N : ℕ) (k : Lattice) : Lattice := (N*k.1,N*k.2.1,N*k.2.2)

theorem key_injective {N : ℕ} (h : 0 < N) : Function.Injective (key N) := by
  have nz : N ≠ 0 := h.ne'
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  simpa [key,nz] using eq

theorem length_key (N : ℕ) (k : Lattice) : length (key N k) = N * length k := by
  have eq : vector (key N k) = (N : ℝ) • vector k := by
    ext j
    fin_cases j <;> simp [key,vector]
  simp [length,eq,norm_smul]

/-- Fourier coefficients of the field x ↦ N a(Nx), with zero off the sublattice. -/
def rows (N : ℕ) (a : Coeffs) : Coeffs :=
  Function.extend (key N) (fun k => (N : ℝ) • a k) (fun _ => 0)

theorem rows_key {N : ℕ} (h : 0 < N) (a : Coeffs) (k : Lattice) :
    rows N a (key N k) = (N : ℝ) • a k :=
  (key_injective h).extend_apply _ _ _

theorem rows_outside {N : ℕ} (a : Coeffs) {k : Lattice} (hk : k ∉ range (key N)) :
    rows N a k = 0 := Function.extend_apply' _ _ _ hk

theorem sum_rows {N : ℕ} (h : 0 < N) {f : Lattice → ℝ}
    (zero_off : ∀ k ∉ range (key N), f k = 0) :
    ∑' k, f (key N k) = ∑' k, f k :=
  (key_injective h).tsum_eq (fun k hk => by_contra fun off => hk (zero_off k off))

theorem minusOne_rows {N : ℕ} (h : 0 < N) (a : Coeffs) :
    minusOne (rows N a) = minusOne a := by
  unfold minusOne
  rw [←sum_rows h (f := negativeRow (rows N a)) (fun k hk => by simp [negativeRow,rows_outside a hk])]
  apply tsum_congr
  intro k
  have n : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp [negativeRow,length_key,rows_key h,norm_smul,n,mul_assoc,mul_left_comm,mul_comm]

theorem wiener_rows {N : ℕ} (h : 0 < N) (a : Coeffs) :
    wiener (rows N a) = N * wiener a := by
  unfold wiener
  rw [←sum_rows h (f := fun k => ‖rows N a k‖) (fun k hk => by simp [rows_outside a hk]),
    ←tsum_mul_left]
  simp [rows_key h,norm_smul]

/-- Action along a rescaled coefficient history uses physical time N²t. -/
theorem action_rows {N : ℕ} (h : 0 < N) (u : ℝ → Coeffs) (t : ℝ) :
    (∫ s in 0..t, wiener (rows N (u ((N:ℝ)^2*s))) ^ 2) =
      ∫ s in 0..(N:ℝ)^2*t, wiener (u s)^2 := by
  simp only [wiener_rows h,mul_pow]
  rw [intervalIntegral.integral_const_mul]
  simpa using intervalIntegral.smul_integral_comp_mul_left (fun s => wiener (u s)^2)
    (a := 0) (b := t) ((N:ℝ)^2)

end
end Toromi.Lifetime.Scaling
