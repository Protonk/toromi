import Toromi.NextReceiverDiscrepancy
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Toromi.CollectiveShell
open Sobolev PeriodicStability FixedReceiver SignedObservable Finset Set
open scoped InnerProductSpace
noncomputable section

/-- Finite low-frequency mask, with its two input orderings kept separate. -/
def low (J : Finset Lattice) (f : Coeffs) (k : Lattice) : CVec := if k ∈ J then f k else 0
def high (J : Finset Lattice) (f : Coeffs) (k : Lattice) : CVec := if k ∈ J then 0 else f k
def mixed (w v : Coeffs) (k : Lattice) := bilinear w v k + bilinear v w k

abbrev Block (S : Finset Lattice) := PiLp 2 (fun _ : S => CVec)
def block (S : Finset Lattice) (f : Coeffs) : Block S := WithLp.toLp 2 (fun i => f i.val)

theorem block_sq (S : Finset Lattice) (f : Coeffs) :
    ‖block S f‖^2 = ∑ k ∈ S, ‖f k‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_attach S (fun k => ‖f k‖^2)

theorem block_le (S : Finset Lattice) {f : Coeffs} (hf : squareSummable f) : ‖block S f‖ ≤ l2 f := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  change ‖block S f‖^2 ≤ (Real.sqrt (∑' k, ‖f k‖^2))^2
  rw [block_sq,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  exact hf.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem low_legal (J : Finset Lattice) (symm : ∀ k : Lattice, -k ∈ J ↔ k ∈ J)
    {f : Coeffs} (legal : admissible f) : admissible (low J f) := by
  refine ⟨by simp [low,legal.1],fun k => ?_,fun k => ?_⟩
  · by_cases hk : k ∈ J <;> simp [low,symm,hk,legal.2.1,conjVec]
    rfl
  · by_cases hk : k ∈ J <;> simp [low,hk,legal.2.2]

theorem high_legal (J : Finset Lattice) (symm : ∀ k : Lattice, -k ∈ J ↔ k ∈ J)
    {f : Coeffs} (legal : admissible f) : admissible (high J f) := by
  refine ⟨by simp [high,legal.1],fun k => ?_,fun k => ?_⟩
  · by_cases hk : k ∈ J <;> simp [high,symm,hk,legal.2.1,conjVec]
    rfl
  · by_cases hk : k ∈ J <;> simp [high,hk,legal.2.2]

theorem regular_split (J : Finset Lattice) {f : Coeffs} {s : ℕ} (h : regular s f) :
    regular s (low J f) ∧ regular s (high J f) := by
  constructor <;> apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ h
  all_goals intro k; by_cases hk : k ∈ J <;> simp [low,high,hk,profile,sq_nonneg]

theorem split_squares (J : Finset Lattice) {f : Coeffs} (hf : squareSummable f) :
    l2 (low J f)^2+l2 (high J f)^2 = l2 f^2 := by
  have reg : regular 0 f := by simpa [regular,profile,squareSummable] using hf
  have reg' := regular_split J reg
  simp only [regular,profile,pow_zero,one_mul] at reg'
  simp only [l2,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  rw [←reg'.1.tsum_add reg'.2]
  apply tsum_congr
  intro k
  by_cases hk : k ∈ J <;> simp [low,high,hk]

/-- Pointwise paired-order estimate. The translated high input depends on the low
key; moving the norm inside first would lose the factor from transversality. -/
theorem mixed_mode {J : Finset Lattice} {w v : Coeffs} (support : ∀ p ∉ J, w p = 0)
    (hw : admissible w) (hv : admissible v) (sw : regular 5 w) (sv : regular 5 v) (k : Lattice) :
    ‖mixed w v k‖ ≤ length k * (∑ p ∈ J, ‖w p‖*‖v (k-p)‖) := by
  let y := mixed w v k
  have perp : inner ℂ y (freq k) = 0 := by
    rw [←inner_conj_symm]
    simp [y,mixed,bilinear,inner_add_right,projected_transverse]
  have swap : modeSum k y v w = ∑' p, work k (v (k-p)) (w p) y := by
    simpa [modeSum] using ((Equiv.subLeft k).tsum_eq (fun p => work k (v p) (w (k-p)) y)).symm
  have sum1 : modeSum k y w v = ∑ p ∈ J, work k (w p) (v (k-p)) y :=
    tsum_eq_sum (fun p hp => by simp [support p hp,work])
  have sum2 : modeSum k y v w = ∑ p ∈ J, work k (v (k-p)) (w p) y := by
    rw [swap]; exact tsum_eq_sum (fun p hp => by simp [support p hp,work])
  have eq : ‖y‖^2 = ∑ p ∈ J, (work k (w p) (v (k-p)) y + work k (v (k-p)) (w p) y) := by
    have e : ‖y‖^2 = quadrature y y := (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    conv_lhs => rw [e]; rhs; unfold y mixed
    rw [map_add,NextReceiver.projected_sum _ _ perp hw hv sw sv,
      NextReceiver.projected_sum _ _ perp hv hw sv sw,sum1,sum2,sum_add_distrib]
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy,norm_zero]
    exact mul_nonneg (norm_nonneg _) (sum_nonneg (fun _ _ => by positivity))
  have bound := calc
    ‖y‖^2 ≤ ∑ p ∈ J, length k * ‖y‖ * (‖w p‖*‖v (k-p)‖) := by
      rw [eq]
      exact sum_le_sum (fun p _ => (le_abs_self _).trans (NextReceiver.orthogonal_symbol _ _ _ _ perp))
    _ = ‖y‖*(length k*(∑ p ∈ J, ‖w p‖*‖v (k-p)‖)) := by rw [←mul_sum]; ring
  rw [pow_two] at bound
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hy)).mp bound

/-- Discrete Young with the finite input support and the actual l² norm of the complement. -/
theorem mixed_patch {S J : Finset Lattice} {w v : Coeffs} {K : ℝ}
    (upper : ∀ k ∈ S, length k ≤ 2*K) (hK : 0 ≤ K) (support : ∀ p ∉ J, w p = 0)
    (hw : admissible w) (hv : admissible v) (sw : regular 5 w) (sv : regular 5 v) :
    ‖block S (mixed w v)‖ ≤ (2*K)*Real.sqrt J.card*l2 w*l2 v := by
  let z k := ‖mixed w v k‖
  let Y := ‖block S (mixed w v)‖
  have y0 : 0 ≤ Y := norm_nonneg _
  have ysq : Y^2 = ∑ k ∈ S, z k^2 := block_sq S _
  have ssv := NextReceiver.square_of_regular hv sv
  have ssw := NextReceiver.square_of_regular hw sw
  have translate (p : Lattice) : ∑ k ∈ S, ‖v (k-p)‖^2 ≤ ∑' k, ‖v k‖^2 := by
    have e : (∑ k ∈ S, ‖v (k-p)‖^2) = ∑ k ∈ S.image (fun k => k-p), ‖v k‖^2 :=
      (sum_image (s := S) (g := fun k : Lattice => k-p) (f := fun k => ‖v k‖^2)
        (fun _ _ _ _ h => by simpa using congrArg (·+p) h)).symm
    exact e.trans_le (ssv.sum_le_tsum _ (fun _ _ => sq_nonneg _))
  have fiber (p : Lattice) : (∑ k ∈ S, ‖v (k-p)‖*z k) ≤ l2 v*Y := by
    rw [show Y = Real.sqrt (∑ k ∈ S,z k^2) by rw [←ysq,Real.sqrt_sq y0]]
    exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (translate p)) (Real.sqrt_nonneg _))
  have lw : ∑ p ∈ J, ‖w p‖ ≤ Real.sqrt J.card*l2 w := by
    have q := Real.sum_mul_le_sqrt_mul_sqrt J (fun _ => (1:ℝ)) (fun p => ‖w p‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at q
    exact q.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ssw.sum_le_tsum J (fun _ _ => sq_nonneg _))) (Real.sqrt_nonneg _))
  have one (k : Lattice) (hk : k ∈ S) : z k ≤ (2*K)*(∑ p ∈ J, ‖w p‖*‖v (k-p)‖) :=
    (mixed_mode support hw hv sw sv k).trans (mul_le_mul_of_nonneg_right (upper k hk) (by positivity))
  have b := calc
    Y^2 = ∑ k ∈ S, z k*z k := by simp only [ysq,←pow_two]
    _ ≤ ∑ k ∈ S, (2*K)*(∑ p ∈ J, ‖w p‖*‖v (k-p)‖)*z k :=
      sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (one k hk) (norm_nonneg _))
    _ = (2*K)*(∑ p ∈ J, ‖w p‖*(∑ k ∈ S, ‖v (k-p)‖*z k)) := by
      simp only [mul_assoc,sum_mul,mul_sum]
      rw [sum_comm]
    _ ≤ (2*K)*(∑ p ∈ J, ‖w p‖*(l2 v*Y)) := by gcongr with p hp; exact fiber p
    _ ≤ ((2*K)*Real.sqrt J.card*l2 w*l2 v)*Y := by
      rw [←sum_mul]
      calc _ ≤ (2*K)*((Real.sqrt J.card*l2 w)*(l2 v*Y)) := by
                 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lw (mul_nonneg (Real.sqrt_nonneg _) y0)) (by positivity)
           _ = _ := by ring
  by_cases hY : Y = 0
  · change Y ≤ _
    rw [hY]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · rw [pow_two] at b
    exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne y0 (Ne.symm hY))).mp b

theorem source_bound (S J : Finset Lattice) (symm : ∀ k : Lattice, -k ∈ J ↔ k ∈ J)
    {K : ℝ} (hK : 0 ≤ K) (upper : ∀ k ∈ S, length k ≤ 2*K) (f : SuccessorProcedure.State) :
    ‖block S (mixed (low J f.val) (high J f.val))‖ ≤ K*Real.sqrt J.card*(l2 f.val)^2 := by
  have r := regular_split J f.property.2
  have e := split_squares J (NextReceiver.square_of_regular f.property.1 f.property.2)
  have h := mixed_patch (J := J) upper hK (fun p hp => by simp [low,hp])
    (low_legal J symm f.property.1) (high_legal J symm f.property.1) r.1 r.2
  rw [← e]
  have pos := mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg (J.card : ℝ)))
    (sq_nonneg (l2 (low J f.val)-l2 (high J f.val)))
  exact h.trans (by linarith only [pos])

end
end Toromi.CollectiveShell
