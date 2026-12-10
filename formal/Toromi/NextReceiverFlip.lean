import Toromi.NextReceiverBase

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SuccessorProcedure CubicReference ThirdInput
open scoped InnerProductSpace
noncomputable section

/-- A diagnostic snapshot reversing the two conjugate rows of the incoming cosine. -/
def flip (v : Coeffs) (k : Lattice) := if k = n ∨ k = -n then -v k else v k

theorem flip_norm (v : Coeffs) (k : Lattice) : ‖flip v k‖ = ‖v k‖ := by
  unfold flip
  split <;> simp

theorem flip_admissible {v : Coeffs} (legal : admissible v) : admissible (flip v) := by
  refine ⟨by simp [flip,legal.1],?_,?_⟩
  · intro k
    have h : (-k = n ∨ -k = -n) ↔ (k = n ∨ k = -n) := by
      rw [neg_eq_iff_eq_neg,neg_inj]
      exact or_comm
    by_cases hp : k = n ∨ k = -n
    · simp only [flip,if_pos hp,if_pos (h.mpr hp),legal.2.1]
      ext j
      simp [conjVec]
    · simp only [flip,if_neg hp,if_neg (mt h.mp hp),legal.2.1]
  · intro k
    unfold flip
    split <;> simp [legal.2.2]

def flipped (v : State) : State := ⟨flip v.val,flip_admissible v.property.1,
  by simpa only [regular,profile,flip_norm] using v.property.2⟩

theorem flip_distance (v : Coeffs) (t : ℝ) : l2 (flip v-ref t) = l2 (v-ref t) := by
  have hz : ref t (-n) = 0 := by
    rw [(reference_admissible t).2.1,blind]
    ext j
    simp [conjVec]
  have eq (k : Lattice) : ‖(flip v-ref t) k‖ = ‖(v-ref t) k‖ := by
    by_cases hk : k = n ∨ k = -n
    · rcases hk with rfl | rfl <;> simp [flip,blind,hz]
    · simp [flip,hk]
  simp only [l2,eq]

end
end Toromi.NextReceiver
