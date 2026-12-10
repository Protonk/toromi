import Toromi.NextDifferential
import Toromi.NextReceiverFlip

namespace Toromi.NextReceiver
open Sobolev PeriodicStability EndpointConversion ThirdInput

noncomputable section
open scoped InnerProductSpace

private theorem packed_neg (v : Vec) : packed (v.scale (-1)) = -packed v := by
  ext j
  fin_cases j <;> simp [packed, Interpretation.component,Interpretation.embed,Vec.scale,
    Gaussian.scale,Complex.ext_iff,show (2 : Fin 3) ≠ 0 by decide]

/-- Moving the conjugate-pair reversal from the field to the finite test uses
only self-adjointness of a real sign multiplier. -/
theorem signed_weak (s : Bool) (u : Coeffs) : weakPair (NextData.signedW s) u =
    weakPair NextData.w (if s then u else flip u) := by
  unfold weakPair NextData.signedW
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  have hk : (CubicData.pair CubicData.key r.k = true) ↔ seat r.k = n ∨ seat r.k = -n := by
    simp only [CubicData.pair,decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun e => .inl (congrArg seat e)) (fun e => .inr (congrArg seat e)),
      fun h => h.elim (fun e => .inl (congrArg wave e)) (fun e => .inr (congrArg wave e))⟩
  cases s
  · by_cases h : CubicData.pair CubicData.key r.k = true
    · simp [h,flip,hk.mp h,packed_neg]
    · simp [h,flip,mt hk.mpr h]
  · simp

theorem signed_linear (s : Bool) (u : Coeffs) (hu : admissible u) (su : regular 5 u) :
    linear (if s then u else flip u) = weakPair (NextData.signedW s) u := by
  rw [signed_weak]
  cases s
  · exact linear_weak (flip u) (flip_admissible hu) (by simpa only [regular,profile,flip_norm] using su)
  · exact linear_weak _ hu su

end
end Toromi.NextReceiver
