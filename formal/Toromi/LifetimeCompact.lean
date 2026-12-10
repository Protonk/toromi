import Toromi.LifetimeMeasurement
import Toromi.LifetimeComparisonLaw
import Toromi.LifetimeGlobal

namespace Toromi.Lifetime
open Sobolev GlobalControl PeriodicStability SuccessorProcedure Set Filter Real Metric
open scoped Topology InnerProductSpace
noncomputable section

/-- The closed H⁵ ball as a set of Fourier tables in the product topology.
All finite partial sums are bounded, including for limits of tables. -/
def dataBall (R : ℝ) : Set Coeffs :=
  {f | admissible f ∧ ∀ S : Finset Lattice, (∑ k ∈ S, profile 5 f k^2) ≤ R^2}

def ballState {R : ℝ} (f : dataBall R) : State :=
  ⟨f.val,f.property.1,summable_of_sum_le (fun k => sq_nonneg (profile 5 f.val k)) f.property.2⟩

theorem mem_dataBall (a : State) {R : ℝ} (hR : 0 ≤ R) :
    a.val ∈ dataBall R ↔ sizeAt 5 a.val ≤ R := by
  change (_ ∧ _) ↔ sqrt (∑' k, profile 5 a.val k^2) ≤ R
  rw [Real.sqrt_le_iff]
  exact ⟨fun h => ⟨hR,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) h.2⟩,
    fun h => ⟨a.property.1,fun S => (a.property.2.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans h.2⟩⟩

theorem dataBall_compact {R : ℝ} (hR : 0 ≤ R) : IsCompact (dataBall R) := by
  have leg : IsClosed {f : Coeffs | admissible f} := by
    have cc : Continuous conjVec := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
      (continuous_pi (fun j => continuous_star.comp (PiLp.continuous_apply 2 _ j)))
    simp only [admissible,ofPred_and,ofPred_forall]
    have ev (k : Lattice) : Continuous (fun f : Coeffs => f k) := continuous_apply k
    exact (isClosed_eq (ev 0) continuous_const).inter
      ((isClosed_iInter (fun k : Lattice => isClosed_eq (ev (-k)) (cc.comp (ev k)))).inter
       (isClosed_iInter (fun k => isClosed_eq ((innerSL ℂ (freq k)).continuous.comp (ev k)) continuous_const)))
  have closed : IsClosed (dataBall R) := by
    simp only [dataBall,ofPred_and,ofPred_forall]
    refine leg.inter (isClosed_iInter fun S => isClosed_le ?_ continuous_const)
    exact continuous_finsetSum S (fun k _ => (continuous_const.mul (continuous_apply k).norm).pow 2)
  apply (isCompact_univ_pi (fun (_ : Lattice) => isCompact_closedBall (0 : CVec) R)).of_isClosed_subset closed
  intro f hf k _
  simp only [mem_closedBall,dist_zero_right]
  by_cases hk : k=0
  · simp [hk,hf.1.1,hR]
  have len := frequency_gap hk
  have row := hf.2 {k}
  simp only [Finset.sum_singleton] at row
  have cmp : ‖f k‖ ≤ profile 5 f k := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ len)
  nlinarith only [row,cmp,hR,norm_nonneg (f k)]

theorem tailSquare_tends : Tendsto (fun N : ℕ => sqrt (tailSquare N)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (26/9:ℝ)*((N:ℝ)⁻¹)^9) atTop (𝓝 ((26/9:ℝ)*0^9)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.pow 9)
  simpa [tailSquare,div_eq_mul_inv,mul_inv_rev,inv_pow,mul_assoc,mul_left_comm,mul_comm] using h.sqrt

/-- Finitely many measured coordinates suffice uniformly on each bounded ball. -/
theorem ball_observable_continuous {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun f : dataBall R => observable (ballState f)) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have decay : Tendsto (fun N : ℕ => sqrt (tailSquare N)*(6*R)) atTop (𝓝 0) := by
    simpa only [zero_mul] using tailSquare_tends.mul_const (6*R)
  obtain ⟨N,hn,hsmall⟩ := ((eventually_gt_atTop 0).and (decay.eventually_lt_const (half_pos he))).exists
  let low (g : dataBall R) := ∑ k ∈ cube N, negativeRow (g.val-f.val) k
  have lowcont : Continuous low := continuous_finsetSum _ (fun k _ =>
    continuous_const.mul (((continuous_apply k).comp continuous_subtype_val).sub continuous_const).norm)
  have hz : low f = 0 := by simp [low,negativeRow]
  have lsmall := lowcont.continuousAt (x := f) |>.eventually_lt continuousAt_const
    (show low f < ε/6 by rw [hz]; linarith)
  filter_upwards [lsmall] with g hg
  rw [Real.dist_eq]
  let a := ballState g
  let b := ballState f
  have aR := (mem_dataBall a hR).mp g.property
  have bR := (mem_dataBall b hR).mp f.property
  have md := measured_distance a b hn
  have lip := observable_lipschitz a b
  change minusOne (a.val-b.val) ≤ low g + _ at md
  nlinarith only [hg,hsmall,lip,md,mul_le_mul_of_nonneg_left (add_le_add aR bR) (sqrt_nonneg (tailSquare N))]

private theorem dataBall_zero {R : ℝ} : (0 : Coeffs) ∈ dataBall R := by
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  · intro k
    change (0 : CVec) = conjVec 0
    ext j
    simp [conjVec]
  · intro k
    exact inner_zero_right _
  · intro S
    simpa only [profile,Pi.zero_apply,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] using sq_nonneg R

theorem minimum_attained {R : ℝ} (hR : 0 ≤ R) :
    ∃ a : State, sizeAt 5 a.val ≤ R ∧ ∀ b : State, sizeAt 5 b.val ≤ R → observable a ≤ observable b := by
  let : CompactSpace (dataBall R) := isCompact_iff_compactSpace.mp (dataBall_compact hR)
  let F (f : dataBall R) : ℝ := observable (ballState f)
  have ne : (univ : Set (dataBall R)).Nonempty := ⟨⟨0,dataBall_zero⟩,trivial⟩
  have hc : ContinuousOn F univ := (ball_observable_continuous hR).continuousOn
  obtain ⟨f,_,hm⟩ := isCompact_univ.exists_isMinOn (f := F) ne hc
  refine ⟨ballState f,(mem_dataBall (ballState f) hR).mp f.property,?_⟩
  intro b hb
  let z : dataBall R := ⟨b.val,(mem_dataBall b hR).mpr hb⟩
  have low : F f ≤ F z := hm (show z ∈ univ from trivial)
  exact low

end
end Toromi.Lifetime
