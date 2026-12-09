import Toromi.SobolevSeries

namespace Toromi.FixedReceiver
open Toromi.Sobolev Finset Complex
open scoped InnerProductSpace
noncomputable section

abbrev Field := Lattice → CVec
def key : Lattice := (1,2,2)
def produced : Lattice := (1,1,2)
def test : CVec := WithLp.toLp 2 ![0,I,-I]
def read (z : CVec) : ℝ := (z 1 - z 2).im
def l2 (u : Field) := totalSize (fun k => ‖u k‖)
def squareSummable (u : Field) := Summable (fun k => ‖u k‖^2)

theorem read_inner (z : CVec) : (inner ℂ test z).re = read z := by
  simp [test, read, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, Complex.mul_re, sub_eq_add_neg]

theorem test_transverse : inner ℂ test (freq key) = 0 := by
  norm_num [key, test, freq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, Matrix.cons_val_two]

theorem pressure (z : CVec) : read (projection key z) = read z := by
  rw [← read_inner, pressure_pair key z test test_transverse, read_inner]

theorem geometry : length key = 3 ∧ ‖test‖ ≤ 3/2 := by
  constructor
  · norm_num [length,key,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three, Matrix.cons_val_two]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  · simp [test,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    apply Real.sqrt_le_iff.mpr
    norm_num

/-- On the summation fiber the differentiated wavevector can be replaced by the
output wavevector, by transversality of the first input. -/
theorem on_fiber (p : Lattice) (a b : CVec) (div : inner ℂ (freq p) a = 0) :
    work (key-p) a b test = work key a b test := by
  have eq : freq (key-p) = freq key - freq p := by
    ext j
    fin_cases j <;> simp [freq,key]
  simp [work,eq,inner_sub_left,div]

def term (a b : CVec) := work key a b test
def reading (a b : Field) := ∑' p, term (a p) (b (key-p))

theorem term_bound (a b : CVec) : |term a b| ≤ (9/2)*‖a‖*‖b‖ := by
  have h := work_bound key a b test
  rw [geometry.1] at h
  apply h.trans
  nlinarith [mul_le_mul_of_nonneg_left geometry.2 (mul_nonneg (norm_nonneg a) (norm_nonneg b))]

def modeSum (k : Lattice) (w : CVec) (a b : Field) :=
  ∑' p, work k (a p) (b (k-p)) w

private theorem bounded_term (k : Lattice) (w : CVec) {C : ℝ} (price : length k * ‖w‖ ≤ C) (a b : CVec) :
    |work k a b w| ≤ C*‖a‖*‖b‖ := by
  calc _ ≤ length k * ‖a‖ * ‖b‖ * ‖w‖ := work_bound k a b w
       _ = (length k * ‖w‖)*‖a‖*‖b‖ := by ring
       _ ≤ _ := by gcongr

private theorem finite_bound (k : Lattice) (w : CVec) {C : ℝ} (price : length k * ‖w‖ ≤ C)
    (a b : Field) (ha : squareSummable a) (hb : squareSummable b)
    (S : Finset Lattice) :
    (∑ p ∈ S, |work k (a p) (b (k-p)) w|) ≤ C*l2 a*l2 b := by
  have lo : Real.sqrt (∑ p ∈ S, ‖a p‖^2) ≤ l2 a :=
    Real.sqrt_le_sqrt (ha.sum_le_tsum S (fun p _ => sq_nonneg ‖a p‖))
  have reindex : (∑ p ∈ S, ‖b (k-p)‖^2) =
      ∑ p ∈ S.image (fun j => k-j), ‖b p‖^2 := by
    rw [Finset.sum_image]
    intro i _ j _ eq
    exact sub_right_injective eq
  have hi : Real.sqrt (∑ p ∈ S, ‖b (k-p)‖^2) ≤ l2 b := by
    rw [reindex]
    exact Real.sqrt_le_sqrt (hb.sum_le_tsum _ (fun p _ => sq_nonneg ‖b p‖))
  calc
    _ ≤ ∑ p ∈ S, C*(‖a p‖*‖b (k-p)‖) := sum_le_sum (fun p _ => by
      simpa only [mul_assoc] using bounded_term k w price (a p) (b (k-p)))
    _ = C* ∑ p ∈ S, ‖a p‖*‖b (k-p)‖ := (mul_sum ..).symm
    _ ≤ C*(l2 a*l2 b) := by
      apply mul_le_mul_of_nonneg_left _ ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans price)
      exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans
        (mul_le_mul lo hi (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

theorem mode_absolute (k : Lattice) (w : CVec) {C : ℝ} (price : length k * ‖w‖ ≤ C)
    (a b : Field) (ha : squareSummable a) (hb : squareSummable b) :
    Summable (fun p => |work k (a p) (b (k-p)) w|) ∧
    |modeSum k w a b| ≤ C*l2 a*l2 b := by
  have bound := finite_bound k w price a b ha hb
  have hs := summable_of_sum_le (fun p => abs_nonneg (work k (a p) (b (k-p)) w)) bound
  refine ⟨hs, ?_⟩
  have h := norm_tsum_le_tsum_norm (f := fun p => work k (a p) (b (k-p)) w)
    (by simpa only [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at h
  exact h.trans (Real.tsum_le_of_sum_le (fun p => abs_nonneg _) bound)

private theorem work_delta (k : Lattice) (w a b c d : CVec) :
    work k a b w - work k c d w = work k (a-c) b w + work k c (b-d) w := by
  simp only [work,inner_sub_right,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.sub_im]
  ring


theorem fixed_price : length key * ‖test‖ ≤ 9/2 := by
  rw [geometry.1]
  linarith [geometry.2]

theorem absolute (a b : Field) (ha : squareSummable a) (hb : squareSummable b) :
    Summable (fun p => |term (a p) (b (key-p))|) ∧
    |reading a b| ≤ (9/2)*l2 a*l2 b := mode_absolute key test fixed_price a b ha hb

private theorem term_delta (a b c d : CVec) :
    term a b - term c d = term (a-c) b + term c (b-d) := work_delta key test a b c d

theorem difference (u v : Field) (hu : squareSummable u) (hv : squareSummable v)
    (he : squareSummable (u-v)) :
    |reading u u - reading v v| ≤ (9/2)*(l2 u+l2 v)*l2 (u-v) := by
  have summ (a b : Field) (a' : squareSummable a) (b' : squareSummable b) :
      Summable (fun p => term (a p) (b (key-p))) := (absolute a b a' b').1.of_abs
  have split : reading u u - reading v v = reading (u-v) u + reading v (u-v) := by
    simp only [reading, ← (summ u u hu hu).tsum_sub (summ v v hv hv),
      ← (summ (u-v) u he hu).tsum_add (summ v (u-v) hv he)]
    exact tsum_congr (fun _ => term_delta ..)
  rw [split]
  exact (abs_add_le ..).trans ((add_le_add (absolute _ _ he hu).2
    (absolute _ _ hv he).2).trans (le_of_eq (by ring)))

/-- A centered bound avoids reconstructing the norm of the exact solution. -/
theorem mode_centered (k : Lattice) (w : CVec) {C : ℝ} (price : length k * ‖w‖ ≤ C)
    (u v : Field) (hu : squareSummable u) (hv : squareSummable v)
    (he : squareSummable (u-v)) :
    |modeSum k w u u - modeSum k w v v| ≤ C*(2*l2 v+l2 (u-v))*l2 (u-v) := by
  let e := u-v
  have summ (a b : Field) (a' : squareSummable a) (b' : squareSummable b) :
      Summable (fun p => work k (a p) (b (k-p)) w) := (mode_absolute k w price a b a' b').1.of_abs
  have split : modeSum k w u u - modeSum k w v v = modeSum k w e e + modeSum k w e v + modeSum k w v e := by
    simp only [modeSum, ← (summ u u hu hu).tsum_sub (summ v v hv hv),
      ← (summ e e he he).tsum_add (summ e v he hv),
      ← ((summ e e he he).add (summ e v he hv)).tsum_add (summ v e hv he)]
    apply tsum_congr
    intro p
    simp only [e,Pi.sub_apply,work,inner_sub_right,Complex.sub_re,
      Complex.mul_re,Complex.mul_im,Complex.sub_im]
    ring
  rw [split]
  apply (abs_add_le ..).trans
  have one := (abs_add_le (modeSum k w e e) (modeSum k w e v)).trans
    (add_le_add (mode_absolute k w price _ _ he he).2 (mode_absolute k w price _ _ he hv).2)
  exact (add_le_add one (mode_absolute k w price _ _ hv he).2).trans (le_of_eq (by ring))


theorem centered_difference (u v : Field) (hu : squareSummable u) (hv : squareSummable v)
    (he : squareSummable (u-v)) :
    |reading u u - reading v v| ≤ (9/2)*(2*l2 v+l2 (u-v))*l2 (u-v) :=
  mode_centered key test fixed_price u v hu hv he

theorem coefficient_le (u : Field) (hu : squareSummable u) (k : Lattice) : ‖u k‖ ≤ l2 u := by
  have le := hu.sum_le_tsum {k} (fun i _ => sq_nonneg ‖u i‖)
  simpa only [l2,totalSize,sum_singleton,Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt le

/-- Four ordered pairs can contain one of ±K at this output. The two partners
are b = ℓ−K and c = ℓ+K. This local expression also applies to infinite fields. -/
def pairReading (u : Field) :=
  term (u produced) (u (key-produced)) + term (u (key-produced)) (u produced) +
  (term (u (-produced)) (u (key+produced)) + term (u (key+produced)) (u (-produced)))

abbrev touches (p : Lattice) : Prop :=
  p = produced ∨ p = -produced ∨ key-p = produced ∨ key-p = -produced

/-- Masking the full ordered sum by membership of either input gives precisely
the four entries used to attribute part of the receiver to the produced pair. -/
theorem pair_sum (u : Field) :
    (∑' p, if touches p then term (u p) (u (key-p)) else 0) = pairReading u := by
  classical
  let S : Finset Lattice := {produced, key-produced, -produced, key+produced}
  have iff_mem (p : Lattice) : touches p ↔ p ∈ S := by
    simp only [touches,S,mem_insert,mem_singleton]
    constructor
    · rintro (h|h|h|h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (by rw [← h]; abel))
      · exact Or.inr (Or.inr (Or.inr (by rw [← neg_eq_iff_eq_neg.mpr h]; abel)))
    · rintro (h|h|h|h) <;> subst p <;> simp [sub_sub_cancel]
  rw [tsum_eq_sum (s := S) (fun p hp => if_neg (fun h => hp ((iff_mem p).mp h)))]
  rw [Finset.sum_congr rfl (fun p hp => if_pos ((iff_mem p).mpr hp))]
  simp [S, key, produced, pairReading, Finset.sum_insert, Prod.ext_iff, add_assoc]

private theorem two_order_error (a b c d : CVec) {E A B : ℝ}
    (ha : ‖a-c‖ ≤ E) (hb : ‖b-d‖ ≤ E) (hc : ‖c‖ ≤ A) (hd : ‖d‖ ≤ B) :
    |(term a b + term b a) - (term c d + term d c)| ≤ 9*(A+B+E)*E := by
  have ab : ‖a‖ ≤ A+E := (norm_le_insert' a c).trans (add_le_add hc ha)
  have bb : ‖b‖ ≤ B+E := (norm_le_insert' b d).trans (add_le_add hd hb)
  have bound (x y : CVec) {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
      |term x y| ≤ (9/2)*X*Y :=
    (term_bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy
      (norm_nonneg _) (by have := (norm_nonneg _).trans hx; positivity))
  rw [show (term a b+term b a)-(term c d+term d c) =
    (term (a-c) b+term c (b-d))+(term (b-d) a+term d (a-c)) by
      rw [←term_delta,←term_delta]; ring]
  apply (abs_add_le ..).trans
  have one := (abs_add_le ..).trans (add_le_add (bound _ _ ha bb) (bound _ _ hc hb))
  have two := (abs_add_le ..).trans (add_le_add (bound _ _ hb ab) (bound _ _ hd ha))
  linarith [add_le_add one two]

theorem pair_difference (u v : Field) {E h : ℝ}
    (close : ∀ k, ‖u k - v k‖ ≤ E)
    (pos : ‖v produced‖ ≤ h) (neg : ‖v (-produced)‖ ≤ h)
    (axis : ‖v (key-produced)‖ ≤ 1/2) (far : v (key+produced) = 0) :
    |pairReading u - pairReading v| ≤ 9*(1/2+2*h+2*E)*E := by
  have first := two_order_error _ _ _ _ (close produced) (close _) pos axis
  have second := two_order_error _ _ _ _ (close (-produced)) (close _) neg
    (by rw [far,norm_zero] : ‖v (key+produced)‖ ≤ 0)
  unfold pairReading
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add first second).trans (le_of_eq (by ring)))

end
end Toromi.FixedReceiver
