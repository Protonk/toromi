import Toromi.LifetimeComparisonLaw
import Mathlib.Order.Filter.AtTopBot.Finset

namespace Toromi.Lifetime
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl Filter
open scoped Topology
noncomputable section

theorem laplacian_negative (f : Coeffs) (k : Lattice) : negativeRow (PeriodicStability.laplacian f) k = profile 1 f k := by
  by_cases h : length k = 0
  · simp [negativeRow,PeriodicStability.laplacian,profile,h]
  simp [negativeRow,PeriodicStability.laplacian,profile,norm_smul]
  field_simp

theorem negativeRow_nonneg (f : Coeffs) (k : Lattice) : 0 ≤ negativeRow f k :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)

theorem field_difference (u v : State) :
    let w := u.val-v.val
    let f := vectorField 1 u.val-vectorField 1 v.val
    Summable (negativeRow f) ∧ minusOne f ≤ plusOne w+wiener v.val*wiener w+wiener w^2/2 := by
  intro w f
  let n := fun k => bilinear u.val u.val k-bilinear v.val v.val k
  have nl := wiener_difference u v
  have wl := (summable_masses (stateDifference u v).property.1.1
    (lower_order (stateDifference u v).property.1.1 (by decide : 3≤5) (stateDifference u v).property.2)).2.2
  have row (k : Lattice) : negativeRow f k ≤ profile 1 w k + negativeRow n k := by
    rw [←laplacian_negative]
    simp only [negativeRow,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
    have eq : f k = PeriodicStability.laplacian w k+n k := by
      simp only [f,w,n,Pi.sub_apply,vectorField,PeriodicStability.laplacian,one_smul,smul_sub]
      abel
    rw [eq]
    exact norm_add_le ..
  have s := Summable.of_nonneg_of_le (negativeRow_nonneg f) row (wl.add nl.1)
  refine ⟨s,?_⟩
  have z := s.tsum_le_tsum row (wl.add nl.1)
  change Summable (profile 1 w) at wl
  have ns : Summable (negativeRow n) := nl.1
  rw [wl.tsum_add ns] at z
  change minusOne f ≤ plusOne w + ∑' k, negativeRow n k at z
  linarith only [z,nl.2]

theorem field_mass (v : State) : Summable (negativeRow (vectorField 1 v.val)) := by
  have s := summable_masses v.property.1.1 (lower_order v.property.1.1 (by decide : 3≤5) v.property.2)
  have b := wiener_self v
  apply Summable.of_nonneg_of_le (negativeRow_nonneg _) _ (s.2.2.add b.1)
  intro k
  change _ ≤ profile 1 v.val k + negativeRow _ k
  rw [← laplacian_negative]
  simp only [negativeRow,vectorField,one_smul,←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr (norm_nonneg _))

theorem uniform_partial_masses {H : ℝ} (f : ℝ → Lattice → ℝ)
    (nn : ∀ t k, 0 ≤ f t k) (cs : ∀ k, ContinuousOn (fun t => f t k) (Icc 0 H))
    (sm : ∀ t, Summable (f t)) (total : ContinuousOn (fun t => ∑' k, f t k) (Icc 0 H))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 H, (∑' k, f t k) - (∑ k ∈ cube n, f t k) < ε := by
  have mono : Monotone cube := fun i j hij k hk => (mem_cube k j).mpr (((mem_cube k i).mp hk).trans hij)
  have lim := mono.tendsto_atTop_finset (fun k => ⟨radius k,(mem_cube k _).mpr le_rfl⟩)
  let J := Icc (0:ℝ) H
  let cover (n : ℕ) : Set J := {t | (∑' k, f t k) - (∑ k ∈ cube n, f t k) < ε}
  have op (n : ℕ) : IsOpen (cover n) :=
    isOpen_lt ((continuousOn_iff_continuous_domRestrict.mp total).sub
      (continuous_finsetSum _ (fun k _ => continuousOn_iff_continuous_domRestrict.mp (cs k)))) continuous_const
  have grow : Monotone cover := by
    intro m n h t ht
    exact lt_of_le_of_lt (sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg (mono h)
      (fun k _ _ => nn t k)) _) ht
  have all : univ ⊆ ⋃ n, cover n := by
    intro t _
    have ht := (sm t).hasSum.comp lim
    have hh := ht.eventually_const_lt (show (∑' k, f t k)-ε < ∑' k, f t k by linarith)
    obtain ⟨n,hn⟩ := hh.exists
    change (∑' k, f t k)-ε < ∑ k ∈ cube n, f t k at hn
    exact mem_iUnion.mpr ⟨n,by change (∑' k, f t k)-(∑ k ∈ cube n, f t k) < ε; linarith⟩
  obtain ⟨N,hN⟩ := isCompact_univ.elim_directed_cover cover op all grow.directed_le
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  exact grow hn (hN (show (⟨t,ht⟩ : J) ∈ univ from trivial))

end
end Toromi.Lifetime
