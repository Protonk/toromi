import Toromi.LifetimeNetBounds

namespace Toromi.Lifetime.Mesh
open Real
noncomputable section

/-- Explicit grid and cube for a requested inverse integer accuracy. -/
def cubeFor (R K : ℕ) := 1+8*R*K
def meshFor (R K : ℕ) := 1+6*K*(2*cubeFor R K+1)^3

theorem mesh_accuracy (R K : ℕ) (hk : 0 < K) :
    let N := cubeFor R K
    let M := meshFor R K
    ((2*N+1)^3:ℕ)*(3/(M:ℝ)) + sqrt (tailSquare N)*(2*R) ≤ 1/(K:ℝ) := by
  intro N M
  have hn : 1 ≤ N := by dsimp [N,cubeFor]; omega
  have nm : 0 < M := by dsimp [M,meshFor]; omega
  have kr : (0:ℝ)<K := by exact_mod_cast hk
  have nr : (1:ℝ)≤N := by exact_mod_cast hn
  have np := zero_lt_one.trans_le nr
  have mr : (0:ℝ)<M := by exact_mod_cast nm
  have tail : sqrt (tailSquare N) ≤ 2/(N:ℝ) := by
    apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    unfold tailSquare
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    have p := pow_le_pow_right₀ nr (by decide : 2≤9)
    nlinarith only [p,pow_nonneg np.le 2]
  have cap : 8*(R:ℝ)*K ≤ N := by
    exact_mod_cast (show 8*R*K ≤ N by dsimp [N,cubeFor]; omega)
  have g : (6:ℝ)*K*((2*N+1)^3:ℕ) ≤ M := by
    exact_mod_cast (show 6*K*(2*N+1)^3 ≤ M by dsimp [M,meshFor,N]; omega)
  have a : (((2*N+1)^3:ℕ):ℝ)*(3/(M:ℝ)) ≤ 1/(2*K) := by
    rw [←mul_div_assoc,div_le_div_iff₀ mr (by positivity)]
    linarith only [g]
  have b : (2/(N:ℝ))*(2*R) ≤ 1/(2*K) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ np (by positivity)]
    linarith only [cap]
  have ht := (mul_le_mul_of_nonneg_right tail (by positivity : 0 ≤ 2*(R:ℝ))).trans b
  exact (add_le_add a ht).trans_eq (show 1/(2*(K:ℝ)) + 1/(2*(K:ℝ)) = 1/(K:ℝ) by ring)

end
end Toromi.Lifetime.Mesh
