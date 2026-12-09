import Toromi.SignedObservable
import Toromi.TorusExtraction
import Toromi.TorusCalculus

namespace Toromi.ObservablePairing
open Sobolev PeriodicStability TorusSeries TorusExtraction TorusCalculus SignedObservable FixedReceiver
noncomputable section

def mean (f : Point → ℂ) := (Interpretation.fourierCoeff (fun x y z => f (point x y z)) (EndpointConversion.wave 0)).re
def waveTest (k : Lattice) (w : ℂ) (x : Point) : ℂ := ((w*character k x).re : ℝ)

private def shift (k : Lattice) (c : ℂ) (a : Lattice → ℂ) (p : Lattice) := c*a (p-k)

private theorem shift_sum (k : Lattice) (c : ℂ) (a : Lattice → ℂ) (ha : Summable (fun p => ‖a p‖)) :
    Summable (fun p => ‖shift k c a p‖) := by
  have trans := (Equiv.addRight (-k)).summable_iff.mpr ha
  simpa [shift,norm_mul,Function.comp_def,sub_eq_add_neg] using trans.mul_left ‖c‖

private theorem synth_shift (k : Lattice) (c : ℂ) (a : Lattice → ℂ) (x : Point) :
    series (shift k c a) x = c*character k x*series a x := by
  change (∑' p, character p x * (c*a (p-k))) = _
  rw [←(Equiv.addRight k).tsum_eq (fun p => character p x * (c*a (p-k)))]
  change (∑' p, character (p+k) x * (c*a (p+k-k))) = _
  simp only [add_sub_cancel_right,character_add,series,←tsum_mul_left]
  apply tsum_congr
  intro p
  ring

private def paired (k : Lattice) (w : ℂ) (a : Lattice → ℂ) :=
  fun p => shift k (w/2) a p + shift (-k) (star w/2) a p

private theorem paired_sum (k : Lattice) (w : ℂ) (a : Lattice → ℂ) (ha : Summable (fun p => ‖a p‖)) :
    Summable (fun p => ‖paired k w a p‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le ..)
    ((shift_sum k _ a ha).add (shift_sum (-k) _ a ha))

private theorem product_series (k : Lattice) (w : ℂ) (a : Lattice → ℂ)
    (ha : Summable (fun p => ‖a p‖)) (x : Point) :
    series a x * waveTest k w x = series (paired k w a) x := by
  change _ = series (fun p => shift k (w/2) a p + shift (-k) (star w/2) a p) x
  rw [series_add (shift_sum k _ a ha) (shift_sum (-k) _ a ha),synth_shift,synth_shift,character_neg]
  have re (z : ℂ) : ((z.re : ℝ) : ℂ) = (z+star z)/2 := by apply Complex.ext <;> simp
  simp only [waveTest,re,star_mul]
  ring

private theorem zeroth (k : Lattice) (w : ℂ) (a : Lattice → ℂ) (sym : ∀ p, a (-p) = star (a p)) :
    (paired k w a 0).re = (star w*a k).re := by
  simp [paired,shift,sym,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem scalar_pair (k : Lattice) (w : ℂ) (a : Lattice → ℂ) (sym : ∀ p, a (-p) = star (a p))
    (ha : Summable (fun p => ‖a p‖)) :
    mean (fun x => series a x * waveTest k w x) = (star w*a k).re := by
  unfold mean
  simp_rw [product_series k w a ha]
  rw [extract _ (paired_sum k w a ha)]
  exact zeroth k w a sym

/-- Normalized spatial integration against Re(w exp(ik·x)) equals the actual signed
coefficient, with both real partners and their normalization accounted for. -/
theorem spatial_pair (k : Lattice) (w : CVec) (a : Coeffs)
    (sym : ∀ p, a (-p) = conjVec (a p)) (ha : Summable (profile 0 a)) :
    mean (fun x => ∑ j, velocity a j x * waveTest k (w j) x) = quadrature w (a k) := by
  let v (j : Fin 3) := paired k (w j) (fun p => a p j)
  have sum j := paired_sum k (w j) (fun p => a p j) (component a j ha)
  have total : Summable (fun p => ‖∑ j, v j p‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_sum_le _ _) (summable_sum (fun j _ => sum j))
  have eq (x : Point) : (∑ j, velocity a j x * waveTest k (w j) x) = series (fun p => ∑ j, v j p) x := by
    rw [series_sum v sum]
    exact Finset.sum_congr rfl fun j _ => product_series k _ _ (component a j ha) x
  unfold mean
  simp_rw [eq]
  rw [extract _ total]
  change (∑ j, v j 0).re = (inner ℂ w (a k)).re
  simp only [PiLp.inner_apply,RCLike.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (a k j)]
  exact zeroth k (w j) (fun p => a p j) (fun p => by rw [sym]; rfl)

theorem sine_test (x : Point) :
    waveTest key (test 0) x = 0 ∧ waveTest key (test 1) x = -(Real.sin (angle key x) : ℂ) ∧
    waveTest key (test 2) x = (Real.sin (angle key x) : ℂ) := by
  have sine : (character key x).im = Real.sin (angle key x) := by
    rw [character,mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_im _
  simp [waveTest,test,Complex.mul_re,sine]

private def linear (c : Fin 3 → ℝ) (a : Coeffs) (p : Lattice) := ∑ j, (c j : ℂ)*a p j

private theorem linear_abs (c : Fin 3 → ℝ) (a : Coeffs) (ha : Summable (profile 0 a)) :
    Summable (fun p => ‖linear c a p‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  apply summable_sum
  intro i _
  simpa only [norm_mul] using (component a i ha).mul_left ‖(c i : ℂ)‖

private theorem linear_synth (c : Fin 3 → ℝ) (a : Coeffs) (ha : Summable (profile 0 a)) (x : Point) :
    series (linear c a) x = ∑ j, (c j : ℂ)*velocity a j x := by
  change series (fun p => ∑ j, (c j : ℂ)*a p j) x = _
  rw [series_sum]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [velocity,series,←tsum_mul_left]
    exact tsum_congr (fun _ => by ring)
  · intro j
    simpa only [norm_mul] using (component a j ha).mul_left ‖(c j : ℂ)‖

/-- The weak nonlinear work. The integrand is (ℓ·u)(u_z−u_y) cos(ℓ·x),
the contraction of u ⊗ u against the gradient of the stated sine test. -/
theorem weak_work (a : Coeffs) (legal : admissible a) (ha : Summable (profile 0 a))
    (conv : Summable (advectTerm a a key)) :
    mean (fun x => (velocity a 0 x+2*velocity a 1 x+2*velocity a 2 x)*
      (velocity a 2 x-velocity a 1 x)*(Real.cos (angle key x):ℂ)) = read (bilinear a a key) := by
  let c : Fin 3 → ℝ := ![1,2,2]
  let e : Fin 3 → ℝ := ![0,-1,1]
  let P := linear c a
  let Z := linear e a
  let f (k : Lattice) := ∑' p, P p * Z (k-p)
  have pabs := linear_abs c a ha
  have zabs := linear_abs e a ha
  have zsum : Summable (fun x : Lattice × Lattice => ‖P x.2 * Z (x.1-x.2)‖) :=
    routes.summable_iff.mpr (Summable.mul_norm pabs zabs)
  have fabs : Summable (fun k => ‖f k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_tsum_le_tsum_norm (zsum.prod_factor k)) zsum.prod
  have sym (v : Fin 3 → ℝ) (p : Lattice) : linear v a (-p) = star (linear v a p) := by
    simp [linear,legal.2.1,conjVec,star_sum]
  have fsym (k : Lattice) : f (-k) = star (f k) := by
    unfold f
    rw [tsum_star,←(Equiv.neg Lattice).tsum_eq (fun p => P p * Z (-k-p))]
    apply tsum_congr
    intro p
    change P (-p)*Z (-k- -p) = _
    rw [show -k- -p = -(k-p) by abel]
    change linear c a (-p)*linear e a (-(k-p)) = star (P p*Z (k-p))
    rw [sym,sym,star_mul,mul_comm]
  have synth (x : Point) : (velocity a 0 x+2*velocity a 1 x+2*velocity a 2 x)*
      (velocity a 2 x-velocity a 1 x)*(Real.cos (angle key x):ℂ) = series f x*waveTest key 1 x := by
    rw [show series f x = series P x * series Z x from (multiply _ _ pabs zabs x).symm]
    rw [show series P x = _ from linear_synth c a ha x,show series Z x = _ from linear_synth e a ha x]
    have cosine : (character key x).re = Real.cos (angle key x) := by
      rw [character,mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_re _
    simp [c,e,Fin.sum_univ_three,waveTest,cosine]
    ring_nf
    simp
  have eq := scalar_pair key 1 f fsym fabs
  simp_rw [synth]
  rw [eq,JoinedInteraction.read_bilinear a a legal.2.2 conv]
  simp only [star_one,one_mul,f,Complex.re_tsum (zsum.prod_factor key).of_norm,reading]
  apply tsum_congr
  intro p
  simp [P,Z,c,e,linear,FixedReceiver.term,work,key,test,freq,PiLp.inner_apply,RCLike.inner_apply,
    Fin.sum_univ_three,Complex.mul_re,Complex.mul_im]
  ring

end
end Toromi.ObservablePairing
