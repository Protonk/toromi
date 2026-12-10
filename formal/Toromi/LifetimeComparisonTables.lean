import Toromi.LifetimeComparisonRounding
import Toromi.LifetimeTableState

namespace Toromi.Lifetime
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl Approximation Filter
noncomputable section

/-- Native spatial projection followed by rational polynomial approximation of
the value and its time derivative. The initial H⁵ bound survives rounding. -/
theorem uniform_table_approximation (a : State) {H ε : ℝ} (hH : 0 ≤ H)
    (life : before (PeriodicIVP.flow.limit a) H) (he : 0 < ε) :
    ∃ P : Table, sizeAt 5 (P.read 0) ≤ sizeAt 5 a.val+ε ∧ ∀ t ∈ Icc 0 H,
      let f := (PeriodicIVP.flow.value a t).val
      wiener (P.read t-f) < ε ∧ plusOne (P.read t-f) < ε ∧
      minusOne (P.derivative.read t-vectorField 1 f) < ε := by
  obtain ⟨n,hn⟩ := (uniform_spatial_projection a hH life (half_pos he)).exists
  let δ := ε/(2*(cubeCost n+1))
  have cost := cubeCost_nonneg n
  have dpos : 0 < δ := div_pos he (by linarith)
  have pay : cubeCost n*δ ≤ ε/2 := by
    have e : δ*(2*(cubeCost n+1)) = ε := div_mul_cancel₀ _ (by linarith)
    nlinarith only [e,dpos]
  let u (t : ℝ) := truncate n (PeriodicIVP.flow.value a t).val
  let d (t : ℝ) := truncate n (vectorField 1 (PeriodicIVP.flow.value a t).val)
  obtain ⟨leg,ct,der⟩ := projected_rows a hH life n
  obtain ⟨P,PS,near⟩ := table_c1 (S := cube n) (u := u) (d := d) hH dpos
    (fun t _ => (leg t).1) (fun t _ => (leg t).2)
    (fun _ _ k hk => by simp [u,d,truncate,hk]) (fun k _ => (ct k).1)
    (fun k _ => (ct k).2) (fun t ht k _ => der t ht k)
  have off {k : Lattice} (hk : k ∉ cube n) (t : ℝ) :
      P.read t k = 0 ∧ P.derivative.read t k = 0 := by
    have hk' : -k ∉ cube n := by simpa [mem_cube,radius] using hk
    have hp : k ∉ P.support := PS.symm ▸ hk
    have hm : -k ∉ P.support := PS.symm ▸ hk'
    exact ⟨P.off hp hm t,P.derivative.off hp hm t⟩
  have initial := cube_initial_bound a (P.state 0) (n := n) (δ := δ)
    (fun k => by
      change ‖P.read 0 k - truncate n a.val k‖ ≤ δ
      simpa only [u,PeriodicIVP.flow.initial] using (near 0 ⟨le_rfl,hH⟩ k).1.le)
    (fun k hk => (off hk 0).1)
  refine ⟨P,initial.trans (add_le_add le_rfl (by linarith)),?_⟩
  intro t ht f
  have sums := summable_masses (PeriodicIVP.flow.value a t).property.1.1
    (lower_order (PeriodicIVP.flow.value a t).property.1.1 (by decide : 3≤5) (PeriodicIVP.flow.value a t).property.2)
  have value (k : Lattice) : ‖P.read t k-truncate n f k‖ ≤ δ := (near t ht k).1.le
  have deriv (k : Lattice) : ‖P.derivative.read t k-truncate n (vectorField 1 f) k‖ ≤ δ := (near t ht k).2.le
  have ones := rounded_tail (fun _ => 1) (fun _ => zero_le_one)
    (fun k => by
      have hk : 0 ≤ length k := norm_nonneg _
      linarith [inv_nonneg.mpr hk,pow_nonneg hk 5])
    (by simpa using sums.2.1) value (fun k hk => (off hk t).1)
  have lens := rounded_tail (fun k => length k^1) (fun k => pow_nonneg (norm_nonneg _) _)
    (fun k => by have h := inv_nonneg.mpr (show 0 ≤ length k from norm_nonneg _); rw [pow_one]; linarith [pow_nonneg (show 0 ≤ length k from norm_nonneg _) 5])
    sums.2.2 value (fun k hk => (off hk t).1)
  have invs := rounded_tail (fun k => (length k)⁻¹) (fun _ => inv_nonneg.mpr (norm_nonneg _))
    (fun k => by linarith [show 0 ≤ length k from norm_nonneg _,pow_nonneg (show 0 ≤ length k from norm_nonneg _) 5])
    (field_mass _) deriv (fun k hk => (off hk t).2)
  simp only [one_mul] at ones
  obtain ⟨hx,hy,hz⟩ := hn t ht
  exact ⟨ones.trans_lt (by change cubeCost n*δ + wiener (f-truncate n f) < _; linarith),
    lens.trans_lt (by change cubeCost n*δ + plusOne (f-truncate n f) < _; linarith),
    invs.trans_lt (by change cubeCost n*δ + minusOne (vectorField 1 f-truncate n (vectorField 1 f)) < _; linarith)⟩

end
end Toromi.Lifetime
