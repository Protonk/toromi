import Toromi.JoinedInteraction
import Toromi.SuccessorStrong
import Toromi.PeriodicL2

namespace Toromi.PhysicalInteraction
open Sobolev PeriodicStability PeriodicL2 FixedReceiver SuccessorStrong SuccessorBudget
open Set Filter Complex
open scoped Topology InnerProductSpace
noncomputable section

private def receiver : Hilbert →L[ℝ] ℝ :=
  (Complex.reCLM.comp ((innerSL ℂ test).restrictScalars ℝ)).comp
    (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 key)

private theorem receiver_apply (E : Hilbert) : receiver E = read (E key) := read_inner _

private theorem receiver_rate {u : ℝ → Coeffs} {U : ℝ → Hilbert} {t : ℝ} (s : ExactAt u U t) :
    receiver (unweight s.du) = -9*read (u t key) + read (bilinear (u t) (u t) key) := by
  rw [receiver_apply,unweight_nonzero (show key ≠ 0 by decide) (s.equation key)]
  have eigenvalue : length key ^ 2 = 9 := by
    norm_num [key,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  have lin (z w : CVec) (a : ℝ) : FixedReceiver.read (a • z + w) =
      a * FixedReceiver.read z + FixedReceiver.read w := by
    simp [FixedReceiver.read]
    ring
  rw [vectorField,one_smul,PeriodicStability.laplacian,eigenvalue,lin]

private theorem local_right {Y : Type*} {f g : ℝ → Y} {T x : ℝ}
    (eq : EqOn f g (Icc 0 T)) (hx : x ∈ Ico 0 T) : f =ᶠ[𝓝[≥] x] g := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hy ht
  exact eq ⟨hx.1.trans hy,ht.le⟩

theorem error_size {u : Coeffs} {U : Hilbert} (zero : u 0 = 0)
    (mode : ∀ k, U k = weighted 3 u k) :
    JoinedInteraction.distance2 u = ‖unweight (U - centerH)‖ := by
  apply Eq.symm
  apply unweight_norm (a := u - SuccessorStrong.center)
  · have c0 : SuccessorStrong.center 0 = 0 := FiniteEvolution.reference_admissible.1
    simp [zero,c0]
  · intro k
    change U k-centerH k = _
    rw [mode,center_mode]
    simp [weighted,smul_sub]

/-- Local agreement identifies the two representations of the error near this physical time.
The derivative and its bound follow from the complete unforced mode equations. -/
theorem energy_at {u : ℝ → Coeffs} {U : ℝ → Hilbert} {t : ℝ} (s : ExactAt u U t)
    (align : (fun x => JoinedInteraction.distance2 (u x)^2) =ᶠ[𝓝[>] t]
      (fun x => ‖unweight (U x-centerH)‖^2)) :
    ∃ D, HasDerivWithinAt (fun x => JoinedInteraction.distance2 (u x)^2) D (Ioi t) t ∧
      D ≤ 10*JoinedInteraction.distance2 (u t)^2 + 20*JoinedInteraction.distance2 (u t) := by
  have grad : Summable (profile 1 SuccessorStrong.center) := (EndpointConversion.fourier_majorant 1 _).1
  have g : (∑' k, profile 1 SuccessorStrong.center k) ≤ 5 := by
    change (∑' k, profile 1 (EndpointConversion.coefficients ProducedMode.reference) k) ≤ 5
    simpa only [profile,pow_one] using EndpointConversion.reference_estimates.1
  have res : ‖unweight residualH‖ ≤ 10 :=
    (unweight_norm residual_zero residual_mode).trans_le EndpointConversion.residual_l2
  obtain ⟨D,hd,hD⟩ := strong_energy_at (constantStrongPair s) grad g res
  have now := error_size s.legal.1 s.mode
  exact ⟨D,hd.congr_of_eventuallyEq align (congrArg (·^2) now),by rwa [now]⟩

theorem strong_interval (u : ℝ → Coeffs) (U : ℝ → Hilbert) {T : ℝ} (window : T ≤ duration)
    (packet : JoinedInteraction.Incoming tau (u 0)) (cont : ContinuousOn U (Icc 0 T))
    (strong : ∀ t ∈ Icc 0 T, ExactAt u U t) :
    ∀ s ∈ Icc 0 T, s*tau^2/64 ≤ read (u s key) - Real.exp (-9*s)*read (u 0 key) ∧
      tau^2/10 ≤ pairReading (u s) := by
  have dist : EqOn (fun t => JoinedInteraction.distance2 (u t))
      (fun t => ‖unweight (U t - centerH)‖) (Icc 0 T) := by
    intro t ht
    exact error_size (strong t ht).legal.1 (strong t ht).mode
  have distSq : EqOn (fun t => JoinedInteraction.distance2 (u t)^2)
      (fun t => ‖unweight (U t-centerH)‖^2) (Icc 0 T) := fun t ht => congrArg (·^2) (dist ht)
  have qEq : EqOn (fun t => read (u t key)) (fun t => receiver (unweight (U t))) (Icc 0 T) := by
    intro t ht
    change FixedReceiver.read (u t key) = receiver (unweight (U t))
    rw [receiver_apply,unweight_modes (strong t ht).legal.1 (strong t ht).mode]
  apply JoinedInteraction.second_interval u window packet
  · intro t ht
    have s := strong t ht
    have a := lower_order s.legal.1 (by decide : 0 ≤ 5) s.spatial
    have eqn := (constantStrongPair s).errorEquation
    have e := lower_order eqn.error_admissible.1 (by decide : 0 ≤ 3) eqn.error3
    constructor
    · simpa [regular,profile,squareSummable] using a
    · change Summable (fun k => ‖(u t - SuccessorStrong.center) k‖^2)
      change regular 0 (u t - SuccessorStrong.center) at e
      simpa only [regular,profile,pow_zero,one_mul] using e
  · apply ContinuousOn.congr _ distSq
    exact ((unweight.continuous.comp_continuousOn (cont.sub continuousOn_const)).norm).pow 2
  · intro t ht
    exact energy_at (strong t (Ico_subset_Icc_self ht))
      ((local_right distSq ht).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
  · exact (receiver.continuous.comp_continuousOn (unweight.continuous.comp_continuousOn cont)).congr qEq
  · intro t ht
    have s := strong t (Ico_subset_Icc_self ht)
    have d := (receiver.comp unweight).hasFDerivAt.comp_hasDerivWithinAt t s.right
    change HasDerivWithinAt (fun y => receiver (unweight (U y))) (receiver (unweight s.du)) (Ici t) t at d
    rw [receiver_rate s] at d
    exact d.congr_of_eventuallyEq (local_right qEq ht) (qEq (Ico_subset_Icc_self ht))
  · intro t ht
    exact (strong t (Ico_subset_Icc_self ht)).legal.2.2
  · intro t ht
    have s := strong t (Ico_subset_Icc_self ht)
    exact convolution_converges (lower_order s.legal.1 (by decide : 0 ≤ 5) s.spatial)
      (lower_order s.legal.1 (by decide : 1 ≤ 5) s.spatial) key

end
end Toromi.PhysicalInteraction
