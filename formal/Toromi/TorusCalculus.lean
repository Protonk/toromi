import Toromi.TorusSeries
import Toromi.OpeningWeightBase

namespace Toromi.TorusCalculus
open Sobolev PeriodicStability TorusSeries Complex Finset
open scoped InnerProductSpace
noncomputable section

theorem conjugate_series (a : Lattice → ℂ) (reality : ∀ k, a (-k) = star (a k)) (x : Point) :
    star (series a x) = series a x := by
  change star (∑' k, character k x * a k) = _
  rw [tsum_star]
  have conjugate (k : Lattice) : star (character k x * a k) = character (-k) x * a (-k) := by
    rw [character_neg,reality,star_mul,mul_comm]
  exact (tsum_congr conjugate).trans ((Equiv.neg Lattice).tsum_eq (fun k => character k x*a k))

theorem real_velocity (a : Coeffs) (legal : admissible a) (j : Fin 3) (x : Point) :
    (velocity a j x).im = 0 := by
  have z := conjugate_series (fun k => a k j) (fun k => by rw [legal.2.1]; rfl) x
  have im := congrArg Complex.im z
  change -(velocity a j x).im = (velocity a j x).im at im
  linarith

theorem series_sum (a : Fin 3 → Lattice → ℂ) (h : ∀ i, Summable (fun k => ‖a i k‖)) (x : Point) :
    series (fun k => ∑ i, a i k) x = ∑ i, series (a i) x := by
  simp only [series,mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => absolute (h i) x)

theorem series_sub {a b : Lattice → ℂ} (ha : Summable (fun k => ‖a k‖))
    (hb : Summable (fun k => ‖b k‖)) (x : Point) :
    series (fun k => a k - b k) x = series a x - series b x := by
  simpa only [series,mul_sub] using (absolute ha x).tsum_sub (absolute hb x)

theorem series_add {a b : Lattice → ℂ} (ha : Summable (fun k => ‖a k‖))
    (hb : Summable (fun k => ‖b k‖)) (x : Point) :
    series (fun k => a k + b k) x = series a x + series b x := by
  simpa only [series,mul_add] using (absolute ha x).tsum_add (absolute hb x)

private theorem dot_identity (k : Lattice) (v : CVec) :
    ∑ i, symbol i k*v i = I * inner ℂ (freq k) v := by
  simp [symbol,freq,vector,Fin.sum_univ_three,Matrix.cons_val_two,PiLp.inner_apply,RCLike.inner_apply]
  ring

theorem divergence (a : Coeffs) (legal : admissible a) (reg : regular 5 a) (x : Point) :
    ∑ i, dx i (velocity a i) x = 0 := by
  have s (n : ℕ) (h : n+2 ≤ 5) := (OpeningWeight.sobolev_fourier n a legal.1 (lower_order legal.1 h reg)).1
  simp_rw [velocity_partial a _ _ (s 0 (by decide)) (s 1 (by decide))]
  rw [←series_sum (fun i k => symbol i k * a k i) (fun i => first a i i (s 1 (by decide))) x]
  simp only [dot_identity,legal.2.2,mul_zero,series,tsum_zero]

theorem laplacian (a : Coeffs) (j : Fin 3) (legal : admissible a) (reg : regular 5 a) (x : Point) :
    ∑ i, dx i (dx i (velocity a j)) x = velocity (PeriodicStability.laplacian a) j x := by
  have s (n : ℕ) (h : n+2 ≤ 5) := (OpeningWeight.sobolev_fourier n a legal.1 (lower_order legal.1 h reg)).1
  have two (i : Fin 3) : Summable (fun k => ‖symbol i k*(symbol i k*a k j)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (s 2 (by decide))
    intro k
    have coord := PiLp.norm_apply_le (vector k) i
    have comp := PiLp.norm_apply_le (a k) j
    simpa only [norm_mul,symbol,Complex.norm_I,one_mul,mul_one,Complex.norm_real,profile,pow_two,length,←mul_assoc] using
      mul_le_mul (mul_self_le_mul_self (norm_nonneg _) coord) comp (norm_nonneg _) (mul_self_nonneg _)
  have step (i : Fin 3) : dx i (velocity a j) = series (fun k => symbol i k*a k j) :=
    funext (velocity_partial a i j (s 0 (by decide)) (s 1 (by decide)))
  simp_rw [step,derivative _ (first a _ j (s 1 (by decide))) (two _) x]
  rw [←series_sum _ two x]
  apply congrArg (fun f => series f x)
  funext k
  change _ = (-(length k)^2 : ℝ) • (a k j)
  rw [length,EuclideanSpace.real_norm_sq_eq]
  change _ = (((-(∑ i, (vector k i)^2) : ℝ) : ℂ) * a k j)
  push_cast
  simp only [symbol,Fin.sum_univ_three]
  linear_combination ((vector k 0:ℂ)^2+(vector k 1:ℂ)^2+(vector k 2:ℂ)^2)*(a k j) * Complex.I_sq

private def productRow (a b : Coeffs) (i j : Fin 3) (k p : Lattice) :=
  a p i * (symbol i (k-p) * b (k-p) j)

private theorem product_norm (a b : Coeffs) (i j : Fin 3) (a0 : Summable (profile 0 a))
    (b1 : Summable (profile 1 b)) : Summable (fun z : Lattice × Lattice => ‖productRow a b i j z.1 z.2‖) :=
  routes.summable_iff.mpr (Summable.mul_norm (f := fun p => a p i) (g := fun q => symbol i q*b q j)
    (component a i a0) (first b i j b1))

/-- The negative raw advection, before pressure, is precisely the pointwise
transport of the synthesized velocity. Both spatial series are absolutely convergent. -/
theorem transport (a b : Coeffs) (j : Fin 3) (la : admissible a) (lb : admissible b)
    (ra : regular 5 a) (rb : regular 5 b) (x : Point) :
    series (fun k => (∑' p, advectTerm a b k p) j) x = -∑ i, velocity a i x * dx i (velocity b j) x := by
  have a0 := (OpeningWeight.sobolev_fourier 0 a la.1 (lower_order la.1 (by decide) ra)).1
  have b0 := (OpeningWeight.sobolev_fourier 0 b lb.1 (lower_order lb.1 (by decide) rb)).1
  have b1 := (OpeningWeight.sobolev_fourier 1 b lb.1 (lower_order lb.1 (by decide) rb)).1
  have prodNorm i := product_norm a b i j a0 b1
  have fiber i k : Summable (fun p => ‖productRow a b i j k p‖) := (prodNorm i).prod_factor k
  have absRow i : Summable (fun k => ‖∑' p, productRow a b i j k p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_tsum_le_tsum_norm (fiber i k)) (prodNorm i).prod
  have point (k p : Lattice) : advectTerm a b k p j = -∑ i, productRow a b i j k p := by
    simp only [productRow,←mul_assoc]
    have D := dot_identity (k-p) (a p)
    change (-I * inner ℂ (freq (k-p)) (a p)) * b (k-p) j = _
    simp only [neg_mul,←D,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have rawRow (k : Lattice) : (∑' p, advectTerm a b k p) j = -(∑ i, ∑' p, productRow a b i j k p) := by
    have proj := (EuclideanSpace.proj (𝕜 := ℂ) j).map_tsum
      (convolution_converges (lower_order la.1 (by decide) ra) (lower_order lb.1 (by decide) rb) k)
    change (∑' p, advectTerm a b k p) j = ∑' p, advectTerm a b k p j at proj
    rw [proj]
    simp_rw [point,tsum_neg,Summable.tsum_finsetSum (fun i _ => (fiber i k).of_norm)]
  have prod (i : Fin 3) : velocity a i x * dx i (velocity b j) x =
      series (fun k => ∑' p, productRow a b i j k p) x := by
    rw [velocity_partial b i j b0 b1]
    exact multiply _ _ (component a i a0) (first b i j b1) x
  simp_rw [prod,rawRow]
  rw [← series_sum _ absRow x]
  simp [series,tsum_neg]

end
end Toromi.TorusCalculus
