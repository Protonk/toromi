import Toromi.TorusSeries
import Toromi.OpeningWeightBase

namespace Toromi.TorusPressure
open Sobolev PeriodicStability TorusSeries Complex
open scoped InnerProductSpace
noncomputable section

/-- Signed convection before the final Leray projection, on every lattice key. -/
def raw (a : Coeffs) (k : Lattice) := ∑' p, advectTerm a a k p

/-- Periodic pressure with zero Fourier coefficient at the origin. The unprojected
velocity term already carries the minus sign of advection. -/
def pressure (a : Coeffs) (k : Lattice) :=
  -I * (inner ℂ (freq k) (raw a k) / (length k : ℂ)^2)

private theorem freq_norm (k : Lattice) : ‖freq k‖ = length k := by
  simp [length,EuclideanSpace.norm_eq,vector,freq,Fin.sum_univ_three,Complex.norm_intCast]

private theorem freq_coord (k : Lattice) (j : Fin 3) : freq k j = (vector k j:ℝ) := by
  fin_cases j <;> simp [freq,vector]

private theorem freq_neg (k : Lattice) : freq (-k) = -freq k := by
  ext j
  fin_cases j <;> simp [freq]

theorem mean_zero (a : Coeffs) : pressure a 0 = 0 := by
  simp [pressure,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]

theorem split (a : Coeffs) (k : Lattice) (j : Fin 3) :
    bilinear a a k j = raw a k j - symbol j k * pressure a k := by
  change raw a k j - (inner ℂ (freq k) (raw a k) / (length k:ℂ)^2) * freq k j = _
  rw [pressure,symbol,freq_coord]
  ring_nf
  simp [sub_eq_add_neg]

private def routes : (Lattice × Lattice) ≃ (Lattice × Lattice) where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem term_norm (a : Coeffs) (k p : Lattice) :
    ‖advectTerm a a k p‖ ≤ ‖a p‖*profile 1 a (k-p) := by
  simp only [advectTerm,norm_smul,norm_mul,norm_neg,norm_I,one_mul,profile,pow_one]
  have h := norm_inner_le_norm (𝕜 := ℂ) (freq (k-p)) (a p)
  rw [freq_norm] at h
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem summable_raw {a : Coeffs} (legal : admissible a) (reg : regular 5 a) :
    Summable (fun k => ‖raw a k‖) := by
  let F (z : Lattice × Lattice) := ‖a z.1‖ * profile 1 a z.2
  have ha : Summable (fun p => ‖a p‖) := by
    have z := (OpeningWeight.sobolev_fourier 0 a legal.1 (lower_order legal.1 (by decide) reg)).1
    change Summable (fun k => length k^0 * ‖a k‖) at z
    simpa only [pow_zero,one_mul] using z
  have hd := (OpeningWeight.sobolev_fourier 1 a legal.1 (lower_order legal.1 (by decide) reg)).1
  have nn (q) : 0 ≤ profile 1 a q := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have hs : Summable F := summable_mul_of_summable_norm (f := fun p => ‖a p‖) (g := profile 1 a) (by simpa only [norm_norm] using ha)
    (by simpa only [Real.norm_of_nonneg (nn _)] using hd)
  let G (x : Lattice × Lattice) := F (routes x)
  have sums := (summable_prod_of_nonneg (f := G) (fun x => mul_nonneg (norm_nonneg _) (nn _))).mp
    (routes.summable_iff.mpr hs)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ sums.2
  intro k
  have row := sums.1 k
  have abs := Summable.of_nonneg_of_le (fun p => norm_nonneg _) (term_norm a k) row
  exact (norm_tsum_le_tsum_norm abs).trans (abs.tsum_le_tsum (term_norm a k) row)

private theorem gradient_norm (a : Coeffs) (k : Lattice) :
    length k * ‖pressure a k‖ ≤ ‖raw a k‖ := by
  by_cases zero : k=0
  · subst k
    simp [mean_zero]
  · have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap zero)
    have read := norm_inner_le_norm (𝕜 := ℂ) (freq k) (raw a k)
    rw [freq_norm] at read
    rw [pressure,norm_mul,norm_neg,norm_I,one_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg pos.le]
    rw [←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos pos)]
    nlinarith only [mul_le_mul_of_nonneg_left read pos.le]

theorem summable_pressure {a : Coeffs} (legal : admissible a) (reg : regular 5 a) :
    Summable (fun k => ‖pressure a k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_raw legal reg)
  intro k
  by_cases zero : k=0
  · simp [zero,mean_zero]
  · exact (le_mul_of_one_le_left (norm_nonneg _) (frequency_gap zero)).trans (gradient_norm a k)

theorem summable_pressure_one {a : Coeffs} (legal : admissible a) (reg : regular 5 a) :
    Summable (fun k => length k * ‖pressure a k‖) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (gradient_norm a)
    (summable_raw legal reg)

theorem summable_gradient {a : Coeffs} (legal : admissible a) (reg : regular 5 a) (j : Fin 3) :
    Summable (fun k => ‖symbol j k * pressure a k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_pressure_one legal reg)
  intro k
  simp only [norm_mul,symbol,norm_I,one_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (vector k) j) (norm_nonneg _)

theorem physical_gradient {a : Coeffs} (legal : admissible a) (reg : regular 5 a) (j : Fin 3) (x : Point) :
    dx j (series (pressure a)) x = series (fun k => symbol j k*pressure a k) x :=
  derivative j (summable_pressure legal reg) (summable_gradient legal reg j) x

private theorem inner_conj (k : Lattice) (z : CVec) :
    inner ℂ (freq k) (conjVec z) = star (inner ℂ (freq k) z) := by
  simp [PiLp.inner_apply,freq,conjVec,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]

/-- Conjugate partners remain present through the ordered convolution. -/
theorem raw_neg {a : Coeffs} (legal : admissible a) (reg : regular 5 a) (k : Lattice) :
    raw a (-k) = conjVec (raw a k) := by
  have conv := convolution_converges (lower_order legal.1 (by decide : 0 ≤ 5) reg)
    (lower_order legal.1 (by decide : 1 ≤ 5) reg)
  have key (p : Lattice) (j : Fin 3) : advectTerm a a (-k) (-p) j = star (advectTerm a a k p j) := by
    have neg : -k - -p = -(k-p) := by abel
    simp only [advectTerm,neg,legal.2.1,freq_neg,inner_neg_left,inner_conj]
    change (-I * -star _) * star (a (k-p) j) = star ((-I*_) * a (k-p) j)
    simp
  ext j
  let proj := PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : Fin 3 => ℂ) j
  change proj (∑' p, advectTerm a a (-k) p) = star (proj (∑' p, advectTerm a a k p))
  rw [proj.map_tsum (conv (-k)),proj.map_tsum (conv k),tsum_star]
  have reorder := (Equiv.neg Lattice).tsum_eq (fun p => proj (advectTerm a a (-k) p))
  exact reorder.symm.trans (tsum_congr (fun p => key p j))

theorem pressure_neg {a : Coeffs} (legal : admissible a) (reg : regular 5 a) (k : Lattice) :
    pressure a (-k) = star (pressure a k) := by
  have len : length (-k) = length k := by
    have eq : vector (-k) = -vector k := by ext j; fin_cases j <;> simp [vector]
    rw [length,eq,norm_neg]; rfl
  simp [pressure,len,raw_neg legal reg,freq_neg,inner_neg_left,inner_conj,neg_div]

theorem pressure_real {a : Coeffs} (legal : admissible a) (reg : regular 5 a) (x : Point) :
    (series (pressure a) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (∑' k, character k x * pressure a k) = _
  rw [tsum_star]
  calc _ = ∑' k, character (-k) x * pressure a (-k) := by
          apply tsum_congr
          intro k
          rw [character_neg,pressure_neg legal reg,star_mul,mul_comm]
       _ = _ := (Equiv.neg Lattice).tsum_eq (fun k => character k x*pressure a k)

end
end Toromi.TorusPressure
