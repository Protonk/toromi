import Toromi.LifetimeComparisonApproximation

namespace Toromi.Lifetime
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl Filter
open scoped Topology
noncomputable section

theorem negative_gap {f g : Coeffs} (sf : Summable (negativeRow f)) (sg : Summable (negativeRow g))
    (sfg : Summable (negativeRow (f-g))) : |minusOne f - minusOne g| ≤ minusOne (f-g) := by
  have bound (a b : Coeffs) (sa : Summable (negativeRow a)) (sb : Summable (negativeRow b))
      (sc : Summable (negativeRow (a-b))) : minusOne a - minusOne b ≤ minusOne (a-b) := by
    simp only [minusOne,←sa.tsum_sub sb]
    apply (sa.sub sb).tsum_le_tsum _ sc
    intro k
    change (length k)⁻¹*‖a k‖ - (length k)⁻¹*‖b k‖ ≤ _
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (norm_sub_norm_le ..) (inv_nonneg.mpr (norm_nonneg _))
  have rev : negativeRow (g-f) = negativeRow (f-g) := by
    funext k; simp only [negativeRow,Pi.sub_apply,norm_sub_rev (g k)]
  have h := bound g f sg sf (rev.symm ▸ sfg)
  change _ ≤ ∑' k, negativeRow (g-f) k at h
  rw [rev] at h
  exact abs_le.mpr ⟨by change _ ≤ ∑' k, negativeRow (f-g) k at h; dsimp [minusOne] at *; linarith,
    bound f g sf sg sfg⟩

theorem field_mass_cont {u : ℝ → State} {I : Set ℝ} (cu : ContinuousOn (fun t => hilbert3 (u t)) I) :
    ContinuousOn (fun t => minusOne (vectorField 1 (u t).val)) I := by
  intro t ht
  let w (s : ℝ) := (u s).val-(u t).val
  have cont := difference_masses (v := fun _ => u t) cu continuousOn_const
  have hW : Tendsto (fun s => wiener (w s)) (𝓝[I] t) (𝓝 0) := by
    simpa only [ContinuousWithinAt,w,sub_self,wiener,Pi.zero_apply,norm_zero,tsum_zero] using cont.2.1 t ht
  have hZ : Tendsto (fun s => plusOne (w s)) (𝓝[I] t) (𝓝 0) := by
    simpa only [ContinuousWithinAt,w,sub_self,plusOne,profile,Pi.zero_apply,norm_zero,mul_zero,tsum_zero] using cont.2.2 t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have upper := (hZ.add (hW.const_mul (wiener (u t).val))).add ((hW.pow 2).div_const 2)
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using upper)
  intro s
  rw [Real.dist_eq]
  exact (negative_gap (field_mass (u s)) (field_mass (u t)) (field_difference (u s) (u t)).1).trans
    (field_difference (u s) (u t)).2

theorem field_row_cont (a : State) {H : ℝ} (hH : 0 ≤ H) (hL : before (PeriodicIVP.flow.limit a) H) (k : Lattice) :
    ContinuousOn (fun t => vectorField 1 (PeriodicIVP.flow.value a t).val k) (Icc 0 H) := by
  have c := coefficient_path _ (PeriodicIVP.flow.continuous3 a H hH hL) k
  apply ((c.const_smul (-(length k)^2)).add (OpeningWeight.force_continuous PeriodicIVP.flow a k hH hL)).congr
  intro t _
  simp only [vectorField,one_smul,PeriodicStability.laplacian,Pi.add_apply,Pi.smul_apply]

def truncate (n : ℕ) (f : Coeffs) : Coeffs := fun k => if k ∈ cube n then f k else 0

theorem truncated_tail (m : Lattice → ℝ) (f : Coeffs) (n : ℕ)
    (sm : Summable (fun k => m k*‖f k‖)) :
    (∑' k, m k*‖f k-truncate n f k‖) =
      (∑' k, m k*‖f k‖) - ∑ k ∈ cube n, m k*‖f k‖ := by
  have eq : (fun k => m k*‖f k-truncate n f k‖) =
      fun k => if k ∈ cube n then 0 else m k*‖f k‖ := by
    funext k; by_cases h : k ∈ cube n <;> simp [truncate,h]
  rw [eq,eq_sub_iff_add_eq,add_comm]
  have e := sm.sum_add_tsum_compl (s := cube n)
  rw [tsum_subtype ((cube n : Set Lattice)ᶜ) (fun k => m k*‖f k‖)] at e
  simpa only [Set.indicator_apply,Set.mem_compl_iff,Finset.mem_coe,ite_not] using e

theorem uniform_spatial_projection (a : State) {H ε : ℝ} (hH : 0 ≤ H)
    (hL : before (PeriodicIVP.flow.limit a) H) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 H,
      let f := (PeriodicIVP.flow.value a t).val
      let F := vectorField 1 f
      wiener (f-truncate n f) < ε ∧ plusOne (f-truncate n f) < ε ∧ minusOne (F-truncate n F) < ε := by
  let u := PeriodicIVP.flow.value a
  let cu := PeriodicIVP.flow.continuous3 a H hH hL
  have cm := path_masses cu (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)
  have sums (t : ℝ) := summable_masses (u t).property.1.1
    (lower_order (u t).property.1.1 (by decide : 3≤5) (u t).property.2)
  have cw (k : Lattice) := coefficient_path _ cu k
  have lim0 := uniform_partial_masses (fun t k => ‖(u t).val k‖) (fun _ _ => norm_nonneg _)
    (fun k => (cw k).norm) (fun t => (sums t).2.1) cm.2.1 he
  have lim1 := uniform_partial_masses (fun t k => profile 1 (u t).val k)
    (fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    (fun k => continuousOn_const.mul (cw k).norm) (fun t => (sums t).2.2) cm.2.2 he
  have limF := uniform_partial_masses (fun t k => negativeRow (vectorField 1 (u t).val) k)
    (fun t => negativeRow_nonneg _) (fun k => continuousOn_const.mul (field_row_cont a hH hL k).norm)
    (fun t => field_mass (u t)) (field_mass_cont cu) he
  filter_upwards [lim0,lim1,limF] with n hn0 hn1 hnF t ht
  have e0 := truncated_tail (fun _ => 1) (u t).val n (by simpa using (sums t).2.1)
  have e1 := truncated_tail (fun k => length k^1) (u t).val n (sums t).2.2
  have eF := truncated_tail (fun k => (length k)⁻¹) (vectorField 1 (u t).val) n (field_mass _)
  simp only [one_mul] at e0
  exact ⟨e0.trans_lt (hn0 t ht),e1.trans_lt (hn1 t ht),eF.trans_lt (hnF t ht)⟩

theorem truncate_legal (n : ℕ) {f : Coeffs} (legal : admissible f) : admissible (truncate n f) := by
  let c (k : Lattice) : ℝ := if k ∈ cube n then 1 else 0
  have even (k : Lattice) : c (-k) = c k := by simp [c,mem_cube,radius]
  have eq : truncate n f = fun k => c k • f k := by
    funext k; by_cases h : k ∈ cube n <;> simp [c,truncate,h]
  rw [eq]
  exact MildState.even_weight c even legal

theorem field_legal (u : State) : admissible (vectorField 1 u.val) := by
  have lap := MildState.even_weight (fun k => -(length k)^2) (fun k => by rw [MildState.length_neg]) u.property.1
  have bil := MildState.product_admissible u.property.1 u.property.1
    (convolution_converges (lower_order u.property.1.1 (by decide : 0≤5) u.property.2)
      (lower_order u.property.1.1 (by decide : 1≤5) u.property.2))
  have neg := MildState.even_weight (fun _ => (-1:ℝ)) (fun _ => rfl) bil
  have sub := SuccessorStrong.admissible_sub lap neg
  have eq : vectorField 1 u.val = (fun k => -(length k)^2 • u.val k) -
      (fun k => (-1:ℝ) • bilinear u.val u.val k) := by
    funext k; simp [vectorField,PeriodicStability.laplacian]
  rw [eq]
  exact sub

theorem projected_rows (a : State) {H : ℝ} (hH : 0 ≤ H) (life : before (PeriodicIVP.flow.limit a) H) (n : ℕ) :
    let u := fun t => truncate n (PeriodicIVP.flow.value a t).val
    let d := fun t => truncate n (vectorField 1 (PeriodicIVP.flow.value a t).val)
    (∀ t, admissible (u t) ∧ admissible (d t)) ∧
    (∀ k, ContinuousOn (fun t => u t k) (Icc 0 H) ∧ ContinuousOn (fun t => d t k) (Icc 0 H)) ∧
    ∀ t ∈ Ico 0 H, ∀ k, HasDerivWithinAt (fun s => u s k) (d t k) (Ici t) t := by
  intro u d
  refine ⟨fun t => ⟨truncate_legal _ (PeriodicIVP.flow.value a t).property.1,truncate_legal _ (field_legal _)⟩,?_,?_⟩
  · intro k
    by_cases h : k ∈ cube n
    · simpa only [u,d,truncate,if_pos h] using
        And.intro (coefficient_path _ (PeriodicIVP.flow.continuous3 a H hH life) k) (field_row_cont a hH life k)
    · simp only [u,d,truncate,if_neg h]
      exact ⟨continuousOn_const,continuousOn_const⟩
  · intro t ht k
    by_cases h : k ∈ cube n
    · simpa only [u,d,truncate,if_pos h] using (OpeningWeight.coefficient_right PeriodicIVP.flow a k ht.1
        (fun m hm => ht.2.trans (life m hm)))
    · simp only [u,d,truncate,if_neg h]
      exact (hasDerivAt_const t (0:CVec)).hasDerivWithinAt

end
end Toromi.Lifetime
