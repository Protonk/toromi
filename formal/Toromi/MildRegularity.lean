import Toromi.MildEquation
import Toromi.SuccessorStrong

namespace Toromi.MildRegularity
open Sobolev PeriodicStability MildState MildEquation SuccessorStrong Filter Set
open scoped Topology InnerProductSpace
noncomputable section

private theorem norm_sq_modes (A : Hilbert) : ‖A‖^2 = ∑' k, ‖A k‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) A

theorem raw_sub (a b : State) : raw (a-b) = raw a - raw b := by
  funext k
  exact smul_sub ..

private theorem pack_sub {s : ℕ} {a b : Coeffs} (ha : regular s a) (hb : regular s b) :
    pack s (a-b) (regular_sub ha hb) = pack s a ha - pack s b hb := by
  apply lp.ext
  funext k
  exact smul_sub ..

/-- Interpolation uses a single lattice Hilbert pairing with weights 3 and 5,
so the coefficient multiplicities agree on its two sides. -/
theorem interpolation {a : Coeffs} (a0 : a 0=0) (a5 : regular 5 a) :
    sizeAt 4 a ^ 2 ≤ sizeAt 3 a * sizeAt 5 a := by
  have a3 := lower_order a0 (by decide : 3 ≤ 5) a5
  have a4 := lower_order a0 (by decide : 4 ≤ 5) a5
  let X := pack 3 a a3
  let Y := pack 4 a a4
  let Z := pack 5 a a5
  have h (k : Lattice) : (inner ℂ (X k) (Z k)).re = ‖Y k‖^2 := by
    change (inner ℂ (((length k^3 : ℝ):ℂ) • a k) (((length k^5 : ℝ):ℂ) • a k)).re = ‖weighted 4 a k‖^2
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      show (inner ℂ (a k) (a k)).re = ‖a k‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) (a k),norm_weighted]
    unfold profile
    ring
  have sum : (inner ℂ X Z).re = ‖Y‖^2 := by
    change (∑' k, inner ℂ (X k) (Z k)).re = _
    rw [Complex.re_tsum (lp.summable_inner X Z),norm_sq_modes]
    exact tsum_congr h
  rw [← weighted_norm X (fun _ => rfl),← weighted_norm Y (fun _ => rfl),← weighted_norm Z (fun _ => rfl),←sum]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem order_le {a : Coeffs} (a0 : a 0=0) {n m : ℕ} (nm : n ≤ m) (hm : regular m a) :
    sizeAt n a ≤ sizeAt m a := by
  apply Real.sqrt_le_sqrt
  apply (lower_order a0 nm hm).tsum_le_tsum _ hm
  intro k
  by_cases hk : k=0
  · simp [hk,profile,a0]
  · have p : length k ^ n ≤ length k ^ m := pow_le_pow_right₀ (frequency_gap hk) nm
    unfold profile
    gcongr
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

private theorem raw_sub_regular (x y : State) (x5 : regular 5 (raw x)) (y5 : regular 5 (raw y)) :
    regular 5 (raw (x-y)) := by rw [raw_sub]; exact regular_sub x5 y5

private theorem raw_sub_five (x y : State) (x5 : regular 5 (raw x)) (y5 : regular 5 (raw y)) :
    sizeAt 5 (raw (x-y)) ≤ sizeAt 5 (raw x) + sizeAt 5 (raw y) := by
  rw [raw_sub, ← weighted_norm (pack 5 _ (regular_sub x5 y5)) (fun _ => rfl),pack_sub,
    ← weighted_norm (pack 5 _ x5) (fun _ => rfl),← weighted_norm (pack 5 _ y5) (fun _ => rfl)]
  exact norm_sub_le ..

def nonlinear (x y : State) (h : regular 4 (raw y)) : Hilbert :=
  pack 3 (bilinear (raw x) (raw y)) (bilinear_regular
    (raw_admissible x).1 (raw_admissible y).1 (raw_regular x) h)

theorem nonlinear_mode (x y : State) (h : regular 4 (raw y)) (k : Lattice) :
    nonlinear x y h k = length k • evaluation k (product x y) := by
  change length k^3 • bilinear (raw x) (raw y) k =
    length k • (length k^2 • bilinear (raw x) (raw y) k)
  rw [smul_smul]
  congr 1
  ring

theorem nonlinear_bound (x y : State) (h : regular 4 (raw y)) :
    ‖nonlinear x y h‖ ≤ 64*‖x‖*sizeAt 4 (raw y) := by
  let b := bilinear (raw x) (raw y)
  let B := nonlinear x y h
  have x0 := (raw_admissible x).1
  have y0 := (raw_admissible y).1
  have b3 := bilinear_regular x0 y0 (raw_regular x) h
  have m : ∀ k, B k=weighted 3 b k := fun _ => rfl
  have innerEq := projected_work _ _ b x0 y0 (fun k => projected_transverse k _)
    (raw_regular x) h b3 (raw_converges x y) B B m m
  have hB := (le_abs_self _).trans (product_work (raw x) (raw y) b x0 y0 (raw_regular x) h b3).2
  rw [←innerEq,show (inner ℂ B B).re = ‖B‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,←weighted_norm B m,raw_size] at hB
  by_cases zero : ‖B‖=0
  · change ‖B‖ ≤ _
    rw [zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (Real.sqrt_nonneg _)
  · change ‖B‖ ≤ _
    apply (mul_le_mul_iff_left₀ ((norm_nonneg B).lt_of_ne' zero)).mp
    exact (pow_two ‖B‖).symm.le.trans hB

theorem nonlinear_difference (a b : State) (a4 : regular 4 (raw a)) (b4 : regular 4 (raw b)) :
    ‖nonlinear a a a4 - nonlinear b b b4‖ ≤
      64*‖a-b‖*sizeAt 4 (raw a) + 64*‖b‖*sizeAt 4 (raw (a-b)) := by
  have d4 : regular 4 (raw (a-b)) := by rw [raw_sub]; exact regular_sub a4 b4
  have eq : nonlinear a a a4 - nonlinear b b b4 = nonlinear (a-b) a a4 + nonlinear b (a-b) d4 := by
    apply lp.ext
    funext k
    change nonlinear a a a4 k - nonlinear b b b4 k = nonlinear (a-b) a a4 k + nonlinear b (a-b) d4 k
    have left : product (a-b) a=product a a-product b a := bounded_product.map_sub_left
    have right : product b (a-b)=product b a-product b b := bounded_product.map_sub_right
    simp only [nonlinear_mode,left,right,map_sub,smul_sub]
    abel
  rw [eq]
  exact (norm_add_le ..).trans (add_le_add (nonlinear_bound ..) (nonlinear_bound ..))

set_option maxHeartbeats 900000 in
theorem fourth_continuous {u : ℝ → State} (hu : Continuous u) {C : ℝ}
    (high : ∀ t, regular 5 (raw (u t)) ∧ sizeAt 5 (raw (u t)) ≤ C) (t : ℝ) :
    Tendsto (fun s => sizeAt 4 (raw (u s-u t))) (𝓝 t) (𝓝 0) := by
  have hi (s) := raw_sub_regular (u s) (u t) (high s).1 (high t).1
  have est (s : ℝ) : sizeAt 4 (raw (u s-u t)) ≤ Real.sqrt (‖u s-u t‖*(2*C)) := by
    apply (Real.le_sqrt (Real.sqrt_nonneg _ : 0 ≤ sizeAt 4 (raw (u s - u t)))
      (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) ((Real.sqrt_nonneg _ : 0 ≤ sizeAt 5 (raw (u t))).trans (high t).2)))).mpr
    apply (interpolation (raw_admissible _).1 (hi s)).trans
    rw [raw_size]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (raw_sub_five _ _ (high s).1 (high t).1).trans (by linarith [(high s).2,(high t).2])
  have upper : Continuous (fun s => Real.sqrt (‖u s-u t‖*(2*C))) := by fun_prop
  apply squeeze_zero (fun s => Real.sqrt_nonneg _) est
  simpa using upper.tendsto t

set_option maxHeartbeats 900000 in
theorem continuous_nonlinear {u : ℝ → State} (hu : Continuous u) {C : ℝ}
    (high : ∀ t, regular 5 (raw (u t)) ∧ sizeAt 5 (raw (u t)) ≤ C) :
    Continuous (fun t => nonlinear (u t) (u t) (lower_order (raw_admissible _).1 (by decide) (high t).1)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_sub_nhds_zero_iff.mp
  have van : Tendsto (fun s => ‖u s-u t‖) (𝓝 t) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto t)
  have f4 := fourth_continuous hu high t
  have lim := ((tendsto_const_nhds (x := (64:ℝ))).mul van |>.mul (tendsto_const_nhds (x := C))).add
    ((tendsto_const_nhds (x := 64*‖u t‖)).mul f4)
  apply squeeze_zero_norm (a := fun s => 64*‖u s-u t‖*C + 64*‖u t‖*sizeAt 4 (raw (u s-u t))) _ (by simpa using lim)
  intro s
  apply (nonlinear_difference _ _ _ _).trans
  gcongr
  exact (order_le (raw_admissible _).1 (by decide : 4 ≤ 5) (high s).1).trans (high s).2

end
end Toromi.MildRegularity
