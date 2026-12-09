import Toromi.SameSolution
import Toromi.H3Product

namespace Toromi.OpeningWeight
open Sobolev PeriodicStability EndpointConversion Finset
open scoped InnerProductSpace
noncomputable section

/-- Cap the analytic Fourier weight at 2ᴺ. Every individual lattice key is eventually uncapped. -/
def cap (N : ℕ) (k : Lattice) : ℝ := 2 ^ min (l1Length k) N
def weightedRow (N : ℕ) (u : Coeffs) (k : Lattice) := cap N k * ‖u k‖
def amount (N : ℕ) (u : Coeffs) := ∑' k, weightedRow N u k

theorem cap_nonneg (N : ℕ) (k : Lattice) : 0 ≤ cap N k := by unfold cap; positivity

theorem cap_submultiplicative (N : ℕ) (p q : Lattice) : cap N (p+q) ≤ cap N p * cap N q := by
  unfold cap
  rw [←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have tri : l1Length (p+q) ≤ l1Length p+l1Length q := by
    dsimp [l1Length,wave,ThreeShear.length₁]
    have hx := Int.natAbs_add_le p.1 q.1
    have hy := Int.natAbs_add_le p.2.1 q.2.1
    have hz := Int.natAbs_add_le p.2.2 q.2.2
    omega
  omega

theorem amount_nonneg (N : ℕ) (u : Coeffs) : 0 ≤ amount N u :=
  tsum_nonneg (fun k => mul_nonneg (cap_nonneg N k) (norm_nonneg _))

private theorem radius_pos {k : Lattice} (hk : k ≠ 0) : 0 < (radius k : ℝ) := by
  have h : radius k ≠ 0 := by
    intro eq
    have mem := (mem_cube k 0).2 (Nat.le_zero.mpr eq)
    apply hk
    change k = (0,0,0)
    simpa [cube] using mem
  exact_mod_cast Nat.pos_of_ne_zero h

/-- Two extra homogeneous derivatives give absolute Fourier summability in three dimensions. -/
theorem sobolev_fourier (s : ℕ) (u : Coeffs) (mean : u 0 = 0) (h : regular (s+2) u) :
    Summable (profile s u) ∧ (∑' k, profile s u k) ≤ 8*sizeAt (s+2) u := by
  have nn k : 0 ≤ profile s u k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have point (k : Lattice) : profile s u k ≤ weight k * profile (s+2) u k := by
    by_cases z : k = 0
    · simp [z,mean,profile]
    have rp := radius_pos z
    have den := pow_le_pow_left₀ rp.le (Sobolev.radius_le k) 2
    have rat : 1 ≤ weight k * length k^2 := by
      rw [weight,one_div,←div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos rp),one_mul]
      exact den
    have p := mul_le_mul_of_nonneg_right rat (nn k)
    calc profile s u k = 1*profile s u k := (one_mul _).symm
         _ ≤ _ := p
         _ = weight k * profile (s+2) u k := by unfold profile; rw [pow_add]; ring
  have patch (S : Finset Lattice) : (∑ k ∈ S, profile s u k) ≤ 8*sizeAt (s+2) u := by
    have box : S ⊆ cube (S.sup radius) := fun k hk => (mem_cube ..).2 (Finset.le_sup hk)
    have trim := Real.sqrt_le_sqrt (h.sum_le_tsum S (fun _ _ => sq_nonneg _))
    exact (Finset.sum_le_sum (fun k _ => point k)).trans ((embed_l1 _ S box _).trans
      (mul_le_mul_of_nonneg_left trim (by norm_num)))
  exact ⟨summable_of_sum_le nn patch,Real.tsum_le_of_sum_le nn patch⟩

private theorem unweight_patch (x : Hilbert) (S : Finset Lattice) :
    (∑ k ∈ S, ‖PeriodicL2.unweight x k‖) ≤ 8*‖x‖ := by
  have point (k : Lattice) : ‖PeriodicL2.unweight x k‖ ≤ weight k * ‖x k‖ := by
    change ‖((length k^3)⁻¹ : ℝ) • x k‖ ≤ _
    have n0 : 0 ≤ length k := norm_nonneg _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg n0 3))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases zero : k = 0
    · simp [zero,weight,radius,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    have rk := radius_pos zero
    have hlen := frequency_gap zero
    have h2 := pow_le_pow_left₀ rk.le (Sobolev.radius_le k) 2
    have h3 : (radius k : ℝ)^2 ≤ length k^3 := h2.trans (by
      apply le_trans _ (le_refl _)
      nlinarith [mul_nonneg (sq_nonneg (length k)) (sub_nonneg.mpr hlen)])
    simpa [weight,one_div] using one_div_le_one_div_of_le (sq_pos_of_pos rk) h3
  have hbox : S ⊆ cube (S.sup radius) := fun k hk => (mem_cube ..).2 (Finset.le_sup hk)
  have sqs : Summable (fun k => ‖x k‖^2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2:ENNReal).toReal)
  have sqnorm : ‖x‖^2 = ∑' k, ‖x k‖^2 := by simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  have sizele : size S (fun k => ‖x k‖) ≤ ‖x‖ := by
    apply Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
    rw [sqnorm]
    exact sqs.sum_le_tsum S (fun _ _ => sq_nonneg _)
  exact (Finset.sum_le_sum (fun k _ => point k)).trans
    ((embed_l1 _ S hbox _).trans (mul_le_mul_of_nonneg_left sizele (by norm_num)))

private theorem cap_patch (N : ℕ) (x : Hilbert) (S : Finset Lattice) :
    (∑ k ∈ S, weightedRow N (fun j => PeriodicL2.unweight x j) k) ≤ (2:ℝ)^N*(8*‖x‖) := by
  have p (k : Lattice) : cap N k ≤ (2:ℝ)^N :=
    pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  calc _ ≤ ∑ k ∈ S, (2:ℝ)^N*‖PeriodicL2.unweight x k‖ :=
             Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (p k) (norm_nonneg _)
       _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (unweight_patch x S) (by positivity)

theorem cap_summable (N : ℕ) (x : Hilbert) :
    Summable (weightedRow N (fun k => PeriodicL2.unweight x k)) :=
  summable_of_sum_le (fun k => mul_nonneg (cap_nonneg N k) (norm_nonneg _)) (cap_patch N x)

theorem cap_size (N : ℕ) (x : Hilbert) :
    amount N (fun k => PeriodicL2.unweight x k) ≤ (2:ℝ)^N*(8*‖x‖) :=
  Real.tsum_le_of_sum_le (fun k => mul_nonneg (cap_nonneg N k) (norm_nonneg _)) (cap_patch N x)

theorem amount_continuous (N : ℕ) : Continuous (fun x : Hilbert => amount N (fun k => PeriodicL2.unweight x k)) := by
  let F (x : Hilbert) := amount N (fun k => PeriodicL2.unweight x k)
  have diff (x y : Hilbert) : F x - F y ≤ ((2:ℝ)^N*8)*‖x-y‖ := by
    have row (k : Lattice) : weightedRow N (fun j => PeriodicL2.unweight x j) k -
        weightedRow N (fun j => PeriodicL2.unweight y j) k ≤
        weightedRow N (fun j => PeriodicL2.unweight (x-y) j) k := by
      simp only [weightedRow,←mul_sub,map_sub]
      exact mul_le_mul_of_nonneg_left (norm_sub_norm_le ..) (cap_nonneg N k)
    change (∑' _, _) - (∑' _, _) ≤ _
    rw [←(cap_summable N x).tsum_sub (cap_summable N y)]
    exact (((cap_summable N x).sub (cap_summable N y)).tsum_le_tsum row (cap_summable N (x-y))).trans
      ((cap_size N (x-y)).trans_eq (by ring))
  have lips : LipschitzWith ⟨(2:ℝ)^N*8,by positivity⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm,abs_le]
    change -((2:ℝ)^N*8*‖x-y‖) ≤ F x-F y ∧ F x-F y ≤ _
    exact ⟨by have := diff y x; rw [norm_sub_rev] at this; linarith,diff x y⟩
  exact lips.continuous

private def route : (Lattice × Lattice) ≃ (Lattice × Lattice) where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Summing a finite selection of output fibers charges each signed ordered input at most once. -/
theorem envelope_patch (N : ℕ) (u : Coeffs) (hu : Summable (weightedRow N u))
    (S : Finset Lattice) : (∑ k ∈ S, cap N k * LocalH3.envelope u u k) ≤ (amount N u)^2 := by
  let a := weightedRow N u
  have nn (k) : 0 ≤ a k := mul_nonneg (cap_nonneg ..) (norm_nonneg _)
  have hnorm : Summable (fun k => ‖a k‖) := by simpa only [Real.norm_of_nonneg (nn _)] using hu
  let D (x : Lattice × Lattice) := a x.1 * a x.2
  let C (x : Lattice × Lattice) := D (route x)
  have ds : Summable D := summable_mul_of_summable_norm hnorm hnorm
  have cs : Summable C := route.summable_iff.mpr ds
  have f (k) : Summable (fun p => C (k,p)) := cs.prod_factor k
  have positive (k) : 0 ≤ ∑' p, C (k,p) := tsum_nonneg (fun p => mul_nonneg (nn _) (nn _))
  have bound (k : Lattice) : cap N k * LocalH3.envelope u u k ≤ ∑' p, C (k,p) := by
    have each (p : Lattice) : cap N k * (‖u p‖*‖u (k-p)‖) ≤ C (k,p) := by
      have h := cap_submultiplicative N p (k-p)
      rw [add_sub_cancel] at h
      exact (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by dsimp [C,D,route,a,weightedRow]; ring)
    have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (cap_nonneg ..)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) each (f k)
    simpa [LocalH3.envelope,tsum_mul_left] using hs.tsum_le_tsum each (f k)
  calc _ ≤ ∑ k ∈ S, ∑' p, C (k,p) := Finset.sum_le_sum (fun k _ => bound k)
       _ ≤ ∑' k, ∑' p, C (k,p) := cs.prod.sum_le_tsum S (fun k _ => positive k)
       _ = ∑' x, D x := cs.tsum_prod.symm.trans (route.tsum_eq D)
       _ = _ := by rw [pow_two]; exact (tsum_mul_tsum_of_summable_norm hnorm hnorm).symm

end
end Toromi.OpeningWeight
