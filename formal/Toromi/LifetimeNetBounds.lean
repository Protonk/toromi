import Toromi.LifetimeNet
import Toromi.LifetimeTableSnapshot
import Toromi.LifetimeMinimum

namespace Toromi.Lifetime.Mesh
open Sobolev PeriodicStability SuccessorProcedure GlobalControl Approximation EndpointConversion Finset Real
noncomputable section

/-- Rational H⁵ energy at a rational clock, using the signed snapshot. -/
def energy5 (P : Table) (h : ℚ) : ℚ :=
  ∑ k ∈ P.keys, (wave k).sq^5 * (coeff (P.snapshot h) (wave k)).absSq

theorem energy5_exact (P : Table) (h : ℚ) : (energy5 P h:ℝ) = sizeAt 5 (P.read h)^2 := by
  have pos : 0 ≤ ∑' k, profile 5 (P.read h) k ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  change _ = (sqrt _)^2
  rw [sq_sqrt pos,tsum_eq_sum (s := P.keys) (fun k hk => by simp [profile,P.zero_off hk])]
  unfold energy5
  push_cast
  apply sum_congr rfl
  intro k _
  have hsq := coefficient_norm_sq (P.snapshot h) k
  rw [P.snapshot_coefficients] at hsq
  rw [profile,mul_pow,hsq,←frequency_sq]
  ring

def accepted (R N M : ℕ) : Finset (Code R N M) :=
  univ.filter fun c => energy5 (table c) 0 ≤ (R:ℚ)^2

theorem mem_accepted {R N M : ℕ} (c : Code R N M) :
    c ∈ accepted R N M ↔ sizeAt 5 ((table c).read 0) ≤ R := by
  simp only [accepted,mem_filter,mem_univ,true_and]
  have eq := energy5_exact (table c) 0
  norm_num only [Rat.cast_zero] at eq
  have nonneg : 0 ≤ sizeAt 5 ((table c).read 0) := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ nonneg (Nat.cast_nonneg R),←eq]
  norm_cast

/-- Local interval clients for every accepted centre give a global interval
for the attained minimum. Different centres may use different paths. -/
theorem minimum_bounds {R N M : ℕ} (hn : 0 < N) (hm : 0 < M) {l u : ℝ}
    (lower : ∀ c ∈ accepted R N M, l ≤ observable ((table c).state 0))
    (upper : ∃ c ∈ accepted R N M, observable ((table c).state 0) ≤ u) :
    ballMinimum R ∈ Set.Icc (l-3*(((2*N+1)^3:ℕ)*(3/(M:ℝ))+sqrt (tailSquare N)*(2*R))) u := by
  obtain ⟨⟨a,ar,ae⟩,bd⟩ := ballMinimum_spec (Nat.cast_nonneg R)
  obtain ⟨c,cr,dist⟩ := net_cover a ar hn hm
  have cheap := (abs_le.mp (observable_lipschitz a ((table c).state 0))).1
  change -(3*minusOne (a.val-(table c).read 0)) ≤ _ at cheap
  obtain ⟨b,br,bound⟩ := upper
  exact ⟨by linarith only [ae,cheap,dist,lower c ((mem_accepted c).mpr cr)],
    (bd ((table b).state 0) ((mem_accepted b).mp br)).trans bound⟩

end
end Toromi.Lifetime.Mesh
