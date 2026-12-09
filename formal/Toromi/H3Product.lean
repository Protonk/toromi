import Toromi.H3Heat

namespace Toromi.LocalH3
open Sobolev PeriodicStability Finset Complex
open scoped InnerProductSpace
noncomputable section

def envelope (a b : Coeffs) (k : Lattice) := ∑' p, ‖a p‖*‖b (k-p)‖

private theorem abs_sum {a b : Coeffs} (ha : regular 0 a) (hb : regular 0 b) (k : Lattice) :
    Summable (fun p => ‖a p‖*‖b (k-p)‖) := by
  have a2 : Summable (fun p => ‖a p‖^2) := by simpa [regular,profile] using ha
  have b2 : Summable (fun p => ‖b (k-p)‖^2) := by
    simpa [Function.comp_def,regular,profile] using (Equiv.subLeft k).summable_iff.mpr hb
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (a2.add b2)
  intro p
  nlinarith [sq_nonneg (‖a p‖-‖b (k-p)‖),sq_nonneg ‖a p‖,sq_nonneg ‖b (k-p)‖]

private theorem tensor (a b : Coeffs) (z : Lattice → ℝ) (a0 : a 0 = 0) (b0 : b 0 = 0)
    (ha : regular 3 a) (hb : regular 3 b) (hz : Summable (fun k => z k^2)) (pos : ∀ k, 0 ≤ z k) :
    let f := fun x : Lattice × Lattice => length (x.1+x.2)^3 * (‖a x.1‖ * ‖b x.2‖ * z (x.1+x.2))
    Summable f ∧ (∑' x, f x) ≤ 64*sizeAt 3 a*sizeAt 3 b*totalSize z := by
  have nonneg (v : Coeffs) k : 0 ≤ profile 3 v k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have h := transfer_series (profile 3 a) (profile 3 b) z (nonneg _) (nonneg _) pos ha hb hz
  have eq (x : Lattice × Lattice) :
      transfer x.1 x.2 * (profile 3 a x.1 * profile 3 b x.2 * z (x.1+x.2)) =
      length (x.1+x.2)^3 * (‖a x.1‖*‖b x.2‖*z (x.1+x.2)) := by
    rcases x with ⟨p,q⟩
    by_cases hp : p=0
    · simp [hp,a0,profile]
    by_cases hq : q=0
    · simp [hq,b0,profile]
    have p' := (zero_lt_one.trans_le (frequency_gap hp)).ne'
    have q' := (zero_lt_one.trans_le (frequency_gap hq)).ne'
    dsimp only [transfer,profile]
    field_simp
  simpa only [eq,sizeAt] using h

private def route : (Lattice × Lattice) ≃ (Lattice × Lattice) where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem envelope_dual (a b : Coeffs) (z : Lattice → ℝ) (a0 : a 0 = 0) (b0 : b 0 = 0)
    (ha : regular 3 a) (hb : regular 3 b) (hz : Summable (fun k => z k^2)) (pos : ∀ k, 0 ≤ z k) :
    (∑' k, (length k^3 * envelope a b k)*z k) ≤ 64*sizeAt 3 a*sizeAt 3 b*totalSize z := by
  let f (x : Lattice × Lattice) := length (x.1+x.2)^3 * (‖a x.1‖ * ‖b x.2‖ * z (x.1+x.2))
  obtain ⟨summ,est⟩ := tensor a b z a0 b0 ha hb hz pos
  have regroup : Summable (fun x => f (route x)) := route.summable_iff.mpr summ
  have line (k : Lattice) : (length k^3 * envelope a b k)*z k = ∑' p : Lattice, f (route (k,p)) := by
    rw [envelope,←tsum_mul_left,←tsum_mul_right]
    apply tsum_congr
    intro p
    simp [f,route,mul_assoc]
  simpa only [line] using (regroup.tsum_prod.symm.trans (route.tsum_eq f)).le.trans est

theorem projection_norm (k : Lattice) (v : CVec) : ‖projection k v‖ ≤ ‖v‖ := by
  let c := inner ℂ (freq k) v / (length k : ℂ)^2
  have ortho : inner ℂ (c • freq k) (projection k v) = 0 := by rw [inner_smul_left,projected_transverse,mul_zero]
  have eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • freq k) (projection k v) ortho
  have decomp : c • freq k + projection k v = v := by dsimp [c,projection]; abel
  rw [decomp] at eq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖c • freq k‖])

theorem pointwise {a b : Coeffs} (ha : regular 0 a) (hb : regular 0 b)
    (sol : ∀ p, inner ℂ (freq p) (a p) = 0) (k : Lattice) :
    ‖bilinear a b k‖ ≤ length k * envelope a b k := by
  have freqSub (p : Lattice) : freq (k-p) = freq k - freq p := by
    ext j
    fin_cases j <;> simp [freq]
  have bound (p : Lattice) : ‖advectTerm a b k p‖ ≤ length k * (‖a p‖*‖b (k-p)‖) := by
    rw [advectTerm, freqSub, inner_sub_left, sol p,sub_zero,norm_smul,norm_mul,norm_neg,norm_I,one_mul]
    have freqNorm : ‖freq k‖ = length k := by
      simp [length,EuclideanSpace.norm_eq,vector,freq,Fin.sum_univ_three,Complex.norm_intCast]
    exact ((mul_le_mul_of_nonneg_right (norm_inner_le_norm (freq k) (a p)) (norm_nonneg _))).trans_eq
      (by rw [freqNorm,mul_assoc])
  have major := (abs_sum ha hb k).mul_left (length k)
  have sum := Summable.of_nonneg_of_le (fun p => norm_nonneg _) bound major
  apply (projection_norm k _).trans ((norm_tsum_le_tsum_norm sum).trans _)
  simpa [envelope,tsum_mul_left] using sum.tsum_le_tsum bound major

/-- Divergence-free advection costs one derivative, with the same normalized product
constant as the scalar H³ multiplier. Every signed Fourier mode participates. -/
theorem bilinear_h2 {a b : Coeffs} (a0 : a 0 = 0) (b0 : b 0 = 0)
    (perp : ∀ p, inner ℂ (freq p) (a p) = 0) (ha : regular 3 a) (hb : regular 3 b) :
    regular 2 (bilinear a b) ∧ sizeAt 2 (bilinear a b) ≤ 64*sizeAt 3 a*sizeAt 3 b := by
  classical
  let C := 64*sizeAt 3 a*sizeAt 3 b
  let g := profile 2 (bilinear a b)
  have pos k : 0 ≤ g k := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have C0 : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have per (k : Lattice) : g k ≤ length k^3 * envelope a b k := by
    apply (mul_le_mul_of_nonneg_left (pointwise (lower_order a0 (by decide) ha)
      (lower_order b0 (by decide) hb) perp k) (sq_nonneg (length k))).trans_eq
    ring
  have patch (S : Finset Lattice) : (∑ k ∈ S, g k^2) ≤ C^2 := by
    let z (k : Lattice) := if k ∈ S then g k else 0
    have z0 k : 0 ≤ z k := by by_cases h : k ∈ S <;> simp [z,h,pos]
    have z2 : Summable (fun k => z k^2) := summable_of_ne_finset_zero (s := S) (fun k hk => by simp [z,hk])
    have hz : (∑' k, z k^2) = ∑ k ∈ S, g k^2 := by
      rw [tsum_eq_sum (s := S) (fun k hk => by simp [z,hk])]
      exact sum_congr rfl (fun k hk => by simp [z,hk])
    have h := envelope_dual a b z a0 b0 ha hb z2 z0
    rw [tsum_eq_sum (s := S) (fun k hk => by simp [z,hk]),totalSize,hz] at h
    let A := ∑ k ∈ S, g k^2
    have test : A ≤ C*Real.sqrt A := by
      apply (Finset.sum_le_sum _).trans h
      intro k hk
      simpa only [z,if_pos hk,sq] using mul_le_mul_of_nonneg_right (per k) (pos k)
    have root := Real.sq_sqrt (show 0 ≤ A from sum_nonneg (fun k _ => sq_nonneg _))
    by_cases zero : Real.sqrt A = 0
    · nlinarith [sq_nonneg C]
    · have small : Real.sqrt A ≤ C := (mul_le_mul_iff_left₀ ((Real.sqrt_nonneg _).lt_of_ne' zero)).mp
            (by nlinarith)
      exact root.symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) small 2)
  exact ⟨summable_of_sum_le (fun k => sq_nonneg (g k)) patch,
    Real.sqrt_le_iff.mpr ⟨C0,Real.tsum_le_of_sum_le (fun k => sq_nonneg (g k)) patch⟩⟩

def heat (t : ℝ) (v : Coeffs) (k : Lattice) := heatFactor t k • v k

theorem gain_modes {t : ℝ} (ht : 0 < t) {v : Coeffs} (hv : regular 2 v) (k : Lattice) :
    gainMap t (pack 2 v hv) k = weighted 3 (heat t v) k := by
  change (if 0 < t then length k * heatFactor t k else 0) • (length k^2 • v k) =
    length k^3 • (heatFactor t k • v k)
  rw [if_pos ht,smul_smul,smul_smul]
  congr 1
  ring

theorem heat_smoothing {t : ℝ} (ht : 0 < t) {v : Coeffs} (hv : regular 2 v) :
    regular 3 (heat t v) ∧ sizeAt 3 (heat t v) ≤ (1/(2*Real.sqrt t))*sizeAt 2 v := by
  let A := pack 2 v hv
  let H := gainMap t A
  have mode (k : Lattice) : H k = weighted 3 (heat t v) k := gain_modes ht hv k
  have hs : Summable (fun k => ‖H k‖^2) := by
    simpa using (lp.memℓp H).summable (by norm_num : 0 < (2:ENNReal).toReal)
  have d := (gainMap t).le_of_opNorm_le (gainMap_bound ht) A
  rw [←weighted_norm H mode, ←weighted_norm A (fun _ => rfl : ∀ k, A k = weighted 2 v k)]
  exact ⟨by simpa only [mode, norm_weighted,regular] using hs, d⟩

theorem smoothed_bilinear {a b : Coeffs} {t : ℝ} (ht : 0 < t)
    (a0 : a 0 = 0) (b0 : b 0 = 0) (perp : ∀ p, inner ℂ (freq p) (a p) = 0)
    (ha : regular 3 a) (hb : regular 3 b) :
    regular 3 (heat t (bilinear a b)) ∧
    sizeAt 3 (heat t (bilinear a b)) ≤ (32/Real.sqrt t)*sizeAt 3 a*sizeAt 3 b := by
  obtain ⟨reg,est⟩ := bilinear_h2 a0 b0 perp ha hb
  obtain ⟨sm,heatEst⟩ := heat_smoothing ht reg
  exact ⟨sm,heatEst.trans ((mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ 1/(2*Real.sqrt t))).trans_eq
    (by ring))⟩

end
end Toromi.LocalH3
