import Toromi.NextReceiverGeneral

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable Finset
open scoped InnerProductSpace
noncomputable section

section
variable (k : Lattice) (w : CVec)

private theorem summ {a b : Field} (ha : squareSummable a) (hb : squareSummable b) :
    Summable (fun p => work k (a p) (b (k-p)) w) := (mode_absolute k w (le_refl _) a b ha hb).1.of_abs

theorem symmetric_sum (perp : inner ℂ w (freq k) = 0) {a b : Field} (ha : squareSummable a) (hb : squareSummable b) :
    |modeSum k w a b + modeSum k w b a| ≤ (length k * ‖w‖)*l2 a*l2 b := by
  let term (p : Lattice) := work k (a p) (b (k-p)) w + work k (b (k-p)) (a p) w
  have swap : modeSum k w b a = ∑' p, work k (b (k-p)) (a p) w := by
    simpa [modeSum] using ((Equiv.subLeft k).tsum_eq (fun q => work k (b q) (a (k-q)) w)).symm
  have sr : Summable (fun p => work k (b (k-p)) (a p) w) := by
    simpa [Function.comp_def] using (Equiv.subLeft k).summable_iff.mpr (summ k w hb ha)
  rw [swap]
  unfold modeSum
  rw [← (summ k w ha hb).tsum_add sr]
  change |∑' p, term p| ≤ _
  have hs : Summable term := (summ k w ha hb).add sr
  apply (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs.norm).trans
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro S
  have lo := Real.sqrt_le_sqrt (ha.sum_le_tsum S (fun _ _ => sq_nonneg _))
  have tr : (∑ p ∈ S, ‖b (k-p)‖^2) = ∑ p ∈ S.image (fun q => k-q), ‖b p‖^2 := by
    rw [sum_image]
    exact fun _ _ _ _ h => sub_right_injective h
  have hi := Real.sqrt_le_sqrt (hb.sum_le_tsum (S.image (fun q => k-q)) (fun _ _ => sq_nonneg _))
  rw [← tr] at hi
  calc
    _ ≤ ∑ p ∈ S, (length k * ‖w‖)*(‖a p‖*‖b (k-p)‖) := sum_le_sum fun p _ => orthogonal_symbol _ _ _ _ perp
    _ = (length k * ‖w‖)*∑ p ∈ S, ‖a p‖*‖b (k-p)‖ := (mul_sum ..).symm
    _ ≤ (length k * ‖w‖)*(l2 a*l2 b) := mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans
      (mul_le_mul lo hi (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem mode_sub_left {a b c : Field} (ha : squareSummable a) (hb : squareSummable b)
    (hc : squareSummable c) : modeSum k w (a-b) c = modeSum k w a c - modeSum k w b c := by
  unfold modeSum
  rw [← (summ k w ha hc).tsum_sub (summ k w hb hc)]
  apply tsum_congr
  intro p
  simp only [Pi.sub_apply,work,inner_sub_right,mul_sub,sub_mul,Complex.sub_re]

theorem mode_sub_right {a b c : Field} (ha : squareSummable a) (hb : squareSummable b)
    (hc : squareSummable c) : modeSum k w a (b-c) = modeSum k w a b - modeSum k w a c := by
  unfold modeSum
  rw [← (summ k w ha hb).tsum_sub (summ k w ha hc)]
  apply tsum_congr
  intro p
  simp only [Pi.sub_apply,work,inner_sub_right,mul_sub,Complex.sub_re]

theorem square_of_regular {u : Coeffs} (hu : admissible u) (su : regular 5 u) :
    squareSummable u := by simpa [squareSummable,regular,profile] using lower_order hu.1 (by decide : 0 ≤ 5) su

theorem projected_sum (perp : inner ℂ w (freq k) = 0) {a b : Coeffs} (ha : admissible a) (hb : admissible b) (sa : regular 5 a)
    (sb : regular 5 b) : quadrature w (bilinear a b k) = modeSum k w a b :=
  projected_work k w perp a b ha.2.2 (convolution_converges (lower_order ha.1 (by decide) sa)
    (lower_order hb.1 (by decide) sb) k)


/-- Absolute change in the complete projected rate for any transverse quadrature. -/
theorem symmetric_discrepancy (perp : inner ℂ w (freq k) = 0) {u v : Coeffs}
    (hu : admissible u) (hv : admissible v) (su : regular 5 u) (sv : regular 5 v) :
    |quadrature w (bilinear u u k) - quadrature w (bilinear v v k)| ≤
      (length k * ‖w‖ / 2) * (2*l2 v + l2 (u-v)) * l2 (u-v) := by
  let e := u-v
  have sqU := square_of_regular hu su
  have sqV := square_of_regular hv sv
  have sqE := square_of_regular (SuccessorStrong.admissible_sub hu hv) (SuccessorStrong.regular_sub su sv)
  rw [projected_sum k w perp hu hu su su,projected_sum k w perp hv hv sv sv]
  have eqn : modeSum k w u u - modeSum k w v v = modeSum k w e e + (modeSum k w e v + modeSum k w v e) := by
    dsimp only [e]
    rw [mode_sub_left k w sqU sqV sqE,mode_sub_right k w sqU sqU sqV,mode_sub_right k w sqV sqU sqV,mode_sub_left k w sqU sqV sqV]
    ring
  have diag := symmetric_sum k w perp sqE sqE
  rw [←two_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at diag
  have cross := symmetric_sum k w perp sqE sqV
  rw [eqn]
  exact (abs_add_le ..).trans (by dsimp only [e] at *; linarith only [diag,cross])

end

end
end Toromi.NextReceiver
