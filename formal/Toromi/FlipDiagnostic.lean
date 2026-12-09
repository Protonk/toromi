import Toromi.SameSolution

namespace Toromi.FlipDiagnostic
open Sobolev PeriodicStability FixedReceiver SuccessorBudget EndpointConversion
open scoped InnerProductSpace
noncomputable section

/-- Reverse exactly the two conjugate coefficients used for this diagnostic. -/
def flip (v : Field) (p : Lattice) := if p = produced ∨ p = -produced then -v p else v p

private theorem flip_norm (v : Field) (p : Lattice) : ‖flip v p‖ = ‖v p‖ := by
  unfold flip
  split <;> simp

private theorem flip_sub (u v : Field) : flip u - flip v = flip (u-v) := by
  funext p
  by_cases h : p=produced ∨ p = -produced
  · simp only [flip,h,if_true,Pi.sub_apply]
    abel
  · simp [flip,h,Pi.sub_apply]

theorem isometry (u v : Field) : l2 (flip u-flip v) = l2 (u-v) := by
  simp only [flip_sub,l2,flip_norm]

theorem admissible_flip {v : Field} (legal : admissible v) : admissible (flip v) := by
  refine ⟨by simp [flip,legal.1],?_,?_⟩
  · intro k
    have h : (-k = produced ∨ -k = -produced) ↔ (k = produced ∨ k = -produced) := by
      rw [neg_eq_iff_eq_neg,neg_inj]
      exact or_comm
    by_cases hp : k = produced ∨ k = -produced
    · simp only [flip,if_pos hp,if_pos (h.mpr hp),legal.2.1]
      ext j
      simp [conjVec]
    · simp only [flip,if_neg hp,if_neg (mt h.mp hp),legal.2.1]
  · intro k
    unfold flip
    split <;> simp [legal.2.2]

private theorem flip_coefficients (U : Poly) : flip (coefficients U) = coefficients (ProducedMode.flip U) := by
  funext p
  have eq : ProducedMode.inPair (wave p) = true ↔ p = produced ∨ p = -produced := by
    simp only [ProducedMode.inPair,decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun e => .inl (congrArg seat e)) (fun e => .inr (congrArg seat e)),
      fun h => h.elim (fun e => .inl (congrArg wave e)) (fun e => .inr (congrArg wave e))⟩
  change flip (coefficients U) p = packed (coeff (ProducedMode.flip U) (wave p))
  rw [ProducedMode.flip_coeff]
  by_cases hp : p = produced ∨ p = -produced
  · rw [if_pos (eq.mpr hp)]
    simp only [flip,if_pos hp]
    ext j
    fin_cases j <;> simp [packed,coefficients,Interpretation.embed,Interpretation.component,
      Vec.scale,Gaussian.scale,Complex.ext_iff]
  · rw [if_neg (mt eq.mp hp)]
    simp [flip,hp]
    rfl

private theorem center_rate : reading (flip JoinedInteraction.center) (flip JoinedInteraction.center) ≤
    -((3/16-1/1000)*tau^2) := by
  let W := ProducedMode.flip ProducedMode.reference
  have hc : flip JoinedInteraction.center = coefficients W := flip_coefficients _
  rw [hc]
  have hr := (List.all_eq_true.mp ProducedMode.flip_legal) W (.tail _ (.head _))
  simp only [Bool.and_eq_true_iff] at hr
  have legal := FiniteEvolution.admissible W hr.1.1 hr.1.2 hr.2
  have full := JoinedInteraction.read_bilinear (coefficients W) (coefficients W) legal.2.2
    (FiniteEvolution.ordered_sum W W key).summable
  rw [← full,← FiniteEvolution.bilinear]
  have physical (a : Poly) : FixedReceiver.read (coefficients a key) =
      (ProducedMode.read (coeff a ProducedMode.outputKey) : ℝ) := by
    simp [FixedReceiver.read,coefficients,Interpretation.component,Interpretation.embed,
      ProducedMode.read,ProducedMode.outputKey,wave,key]
  rw [physical,← ProducedMode.readB_spec]
  have c := (Rat.cast_le (K := ℝ)).2 ProducedMode.flip_rate_margin
  have clock : (ProducedMode.tau : ℝ) = tau := by norm_num [ProducedMode.tau,tau]
  push_cast at c
  rwa [clock] at c

/-- Holding every other coefficient fixed, reversing the produced pair reverses
the instantaneous direction of the full pressure-projected reading. Both evaluations
are made at one time. The comparison field supplies no subsequent state. -/
theorem opposite_rates {v : Field} (legal : admissible v) (spatial : regular 5 v)
    (close : JoinedInteraction.distance2 v ≤ tau^2/75) :
    tau^2/32 ≤ FixedReceiver.read (bilinear v v key) ∧
    FixedReceiver.read (bilinear (flip v) (flip v) key) ≤ -(tau^2/32) := by
  have flipped := admissible_flip legal
  have f5 : regular 5 (flip v) := by simpa only [regular,profile,flip_norm] using spatial
  have conv (a : Field) (leg : admissible a) (h : regular 5 a) :=
    convolution_converges (lower_order leg.1 (by decide : 0 ≤ 5) h)
      (lower_order leg.1 (by decide : 1 ≤ 5) h) key
  rw [JoinedInteraction.read_bilinear _ _ legal.2.2 (conv v legal spatial),
    JoinedInteraction.read_bilinear _ _ flipped.2.2 (conv (flip v) flipped f5)]
  have hv : squareSummable v := by
    simpa [squareSummable,regular,profile] using lower_order legal.1 (by decide : 0 ≤ 5) spatial
  have hc : squareSummable JoinedInteraction.center := reference_summable
  have he : squareSummable (v-JoinedInteraction.center) := by
    have s := SuccessorStrong.regular_sub (s := 0)
      (lower_order legal.1 (by decide : 0 ≤ 5) spatial) (finite_square_summable 0 ProducedMode.reference)
    change Summable (fun k => ‖(v-coefficients ProducedMode.reference) k‖^2)
    simpa only [regular,profile,pow_zero,one_mul] using s
  have fs (u : Field) (h : squareSummable u) : squareSummable (flip u) := by
    simpa only [squareSummable,flip_norm] using h
  have h := centered_difference (flip v) (flip JoinedInteraction.center) (fs _ hv) (fs _ hc)
    (by rw [flip_sub]; exact fs _ he)
  have same (u : Field) : l2 (flip u) = l2 u := by simp only [l2,flip_norm]
  rw [same,isometry] at h
  have ref : l2 JoinedInteraction.center ≤ 123/100 := reference_l2
  change l2 (v-JoinedInteraction.center) ≤ _ at close
  have tiny : l2 (v-JoinedInteraction.center) ≤ 1/25 := close.trans (by norm_num [tau])
  have factor : (9/2)*(2*l2 JoinedInteraction.center+l2 (v-JoinedInteraction.center)) ≤ 45/4 := by linarith
  have err := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right factor (Real.sqrt_nonneg _)))
  exact ⟨(JoinedInteraction.instant hv he close).1,by linarith only [err,center_rate,close,sq_nonneg tau]⟩

/-- At every certified physical time compare the actual state with a fresh diagnostic
copy. Both rates retain all other modes and the entire Leray projection. -/
theorem along_path (M : SameSolution.MaximalIVP) (v : SuccessorProcedure.State)
    (packet : JoinedInteraction.Incoming tau v.val) {s : ℝ} (hs : s ∈ Set.Icc 0 duration) :
    let y := (M.value v s).val
    SuccessorProcedure.before (M.limit v) s ∧
      tau^2/32 ≤ FixedReceiver.read (bilinear y y key) ∧
      FixedReceiver.read (bilinear (flip y) (flip y) key) ≤ -(tau^2/32) := by
  let P := SameSolution.laws M
  have room : 0+s ≤ 2*tau := by linarith [clock.1,clock.2.1,hs.2]
  have alive := SuccessorProcedure.through_horizon P v (a := 0) le_rfl room
    (by simpa [h3Radius] using packet.h3Bound)
  have cost := SuccessorProcedure.prefix2 P v (a := 0) le_rfl hs.1 room alive
    (by simpa [l2Radius] using packet.l2Bound)
  have close : JoinedInteraction.distance2 (M.value v s).val ≤ tau^2/75 :=
    cost.trans (l2_margin (by simpa using hs.2 : 0+s ≤ duration))
  exact ⟨alive,opposite_rates (M.value v s).property.1 (M.value v s).property.2 close⟩

end
end Toromi.FlipDiagnostic
